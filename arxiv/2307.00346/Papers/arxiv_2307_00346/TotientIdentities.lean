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

public import Papers.arxiv_2307_00346.Preliminaries

/-!
# Multi-Tuple Generalized Menon Identity, Totient Reciprocal Sum, and Weighted GCD Sums

This module formalizes the introductory multi-tuple Menon-type identity from Section 1 and the
first two preparatory lemmas of Section 3 from Arya Chandran and K Vishnu Namboothiri, *A
Menon-type Identity derived using Cohen-Ramanujan sum* (`arXiv:2307.00346v1`):

1. **Multi-tuple generalized Menon identity (Section 1)**: defines `menonTupleGenGcd` for the
   generalized greatest common divisor $(m_1 - a_1, \dots, m_k - a_k, b_1, \dots, b_r, n^s)_s$,
   proves its universal $s$-th power divisibility and `IsGreatest` characterizations, establishes
   the multi-tuple identity (`sum_menonTupleGenGcd_eq`, together with its $\mathcal{D}_s$ and
   $\mathbb{Z}$-power variants), deduces the single-variable Menon-type corollary
   $\sum_{1 \le m \le n^s,\, (m, n^s)_s = 1} (m - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$, and
   provides a concrete composite higher-power witness at $n = 6, s = 2, k = 2, r = 1, a = (1, 5)$.
2. **Reciprocal Klee-totient and squarefree Möbius sum (Section 3)**: proves
   $n^s / \Phi_s(n^s) = \sum_{d \mid n} \mu(d)^2 / \Phi_s(d^s)$ over any characteristic-zero field
   (`pow_div_kleeTotient_pow_eq_sum_moebius_sq`) and over $\mathbb{Q}$
   (`rat_pow_div_kleeTotient_pow_eq_sum_moebius_sq`).
3. **Weighted generalized GCD sum (Section 3)**: proves the repaired weighted identity
   $\sum_{k=1}^{n^s} \psi(k, n^s)\,(k, n^s)_s =
   \sum_{d^s \mid n^s} \Phi_s(d^s) \sum_{j=1}^{n^s / d^s} \psi(d^s j, n^s)$ across
   `powDivisorRoots`, `powDivisors`, and `Nat.divisors` indexings, together with
   standing-assumption counterexamples at $n = 6, s = 2$ to the printed factor $\Phi_s(n^s)$.

## Main declarations

- `Papers.arxiv_2307_00346.menonTupleGenGcd`,
  `Papers.arxiv_2307_00346.menonTupleGenGcd_def`,
  `Papers.arxiv_2307_00346.pow_dvd_menonTupleGenGcd_iff`,
  `Papers.arxiv_2307_00346.isGreatest_menonTupleGenGcd`: multi-tuple generalized greatest common
  divisor and its divisibility and order characterizations.
- `Papers.arxiv_2307_00346.sum_menonTupleGenGcd_eq`,
  `Papers.arxiv_2307_00346.sum_menonTupleGenGcd_eq_sum_powDivisors`,
  `Papers.arxiv_2307_00346.sum_menonTupleGenGcd_eq_zpow`,
  `Papers.arxiv_2307_00346.sum_genGcd_sub_one_of_menonTuple`,
  `Papers.arxiv_2307_00346.sum_intGenGcd_sub_one_of_menonTuple`,
  `Papers.arxiv_2307_00346.menonTuple_hypotheses_two_six`,
  `Papers.arxiv_2307_00346.sum_menonTupleGenGcd_two_six`: multi-tuple Menon-type identity,
  single-tuple corollary, and composite $s = 2, n = 6$ non-vacuity and evaluation witnesses.
- `Papers.arxiv_2307_00346.pow_div_kleeTotient_pow_eq_sum_moebius_sq`,
  `Papers.arxiv_2307_00346.rat_pow_div_kleeTotient_pow_eq_sum_moebius_sq`: Möbius-square divisor
  sum for $n^s / \Phi_s(n^s)$.
- `Papers.arxiv_2307_00346.sum_Icc_mul_genGcd_eq`,
  `Papers.arxiv_2307_00346.sum_Icc_mul_genGcd_eq_sum_powDivisors`,
  `Papers.arxiv_2307_00346.sum_Icc_mul_genGcd_eq_sum_divisors`,
  `Papers.arxiv_2307_00346.sum_Icc_mul_genGcd_ne_kleeTotient_pow_two_six`,
  `Papers.arxiv_2307_00346.not_forall_sum_Icc_mul_genGcd_eq_kleeTotient_pow`,
  `Papers.arxiv_2307_00346.not_forall_sum_Icc_mul_genGcd_eq_powDivisors_kleeTotient_pow`:
  repaired weighted generalized GCD identity and composite counterexamples to the printed
  $\Phi_s(n^s)$ factor.

## Source correspondence

- `main.tex` (`arXiv:2307.00346v1`):
  - Section 1, multi-tuple Menon-type identity (lines 63–69): `menonTupleGenGcd`,
    `menonTupleGenGcd_def`, `pow_dvd_menonTupleGenGcd_iff`, `isGreatest_menonTupleGenGcd`,
    `sum_menonTupleGenGcd_eq`, `sum_menonTupleGenGcd_eq_sum_powDivisors`,
    `sum_menonTupleGenGcd_eq_zpow`, `menonTuple_hypotheses_two_six`,
    `sum_menonTupleGenGcd_two_six`.
  - Section 1, eq. (2) (`\label{this-paper-idn}`, lines 72–74):
    `sum_genGcd_sub_one_of_menonTuple`, `sum_intGenGcd_sub_one_of_menonTuple`.
  - Section 3, `\label{lem1}` (lines 128–144):
    `pow_div_kleeTotient_pow_eq_sum_moebius_sq`,
    `rat_pow_div_kleeTotient_pow_eq_sum_moebius_sq`.
  - Section 3, `\label{lem2}` (lines 149–167):
    `sum_Icc_mul_genGcd_eq`, `sum_Icc_mul_genGcd_eq_sum_powDivisors`,
    `sum_Icc_mul_genGcd_eq_sum_divisors`,
    `sum_Icc_mul_genGcd_ne_kleeTotient_pow_two_six`,
    `not_forall_sum_Icc_mul_genGcd_eq_kleeTotient_pow`,
    `not_forall_sum_Icc_mul_genGcd_eq_powDivisors_kleeTotient_pow`.

## Formalization Notes

- **Section 3, `\label{lem2}` (line 150)**: the displayed lemma statement prints $\Phi_s(n^s)$ on
  the right-hand side (and lists the bound summation variable $k$ among the free parameters),
  whereas the proof on lines 163–165 and the application on line 178 use the repaired factor
  $\Phi_s(d^s)$ (`sum_Icc_mul_genGcd_eq`). At $s = 2, n = 6$ with $\psi \equiv 1$, the left-hand
  side equals $119$ while the printed right-hand side equals $1200$
  (`sum_Icc_mul_genGcd_ne_kleeTotient_pow_two_six`,
  `not_forall_sum_Icc_mul_genGcd_eq_kleeTotient_pow`,
  `not_forall_sum_Icc_mul_genGcd_eq_powDivisors_kleeTotient_pow`).
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open PaperLib

namespace Papers.arxiv_2307_00346

/-! ### Multi-tuple generalized greatest common divisor and Menon-type identity -/

/-- Multi-tuple generalized greatest common divisor
$(m_1 - a_1, \dots, m_k - a_k, b_1, \dots, b_r, n^s)_s \in \mathbb{N}$ of the integer family
consisting of $m_i - a_i$ ($i \in \mathrm{Fin}\,k$), $b_j$ ($j \in \mathrm{Fin}\,r$), and $n^s$. -/
def menonTupleGenGcd {k r : ℕ} (s n : ℕ) (a : Fin k → ℤ)
    (m : Fin k → ℕ) (b : Fin r → ℕ) : ℕ :=
  finsetGenGcd s Finset.univ
    (Sum.elim (Sum.elim (fun i ↦ (m i : ℤ) - a i) (fun j ↦ (b j : ℤ)))
      (fun _ : Unit ↦ (n ^ s : ℤ)))

/-- Definitional unfolding of `menonTupleGenGcd`. -/
theorem menonTupleGenGcd_def {k r : ℕ} (s n : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ)
    (b : Fin r → ℕ) :
    menonTupleGenGcd s n a m b =
      finsetGenGcd s Finset.univ
        (Sum.elim (Sum.elim (fun i ↦ (m i : ℤ) - a i) (fun j ↦ (b j : ℤ)))
          (fun _ : Unit ↦ (n ^ s : ℤ))) := by rfl

/-- Universal $s$-th power divisibility characterization of `menonTupleGenGcd`: for $s \ge 1$ and
$d \in \mathbb{Z}$, $d^s$ divides $(m_1 - a_1, \dots, m_k - a_k, b_1, \dots, b_r, n^s)_s$ if and
only if $d^s$ divides every $m_i - a_i$, every $b_j$, and $n^s$. -/
theorem pow_dvd_menonTupleGenGcd_iff {k r s n : ℕ} (hs : 0 < s) {a : Fin k → ℤ}
    {m : Fin k → ℕ} {b : Fin r → ℕ} {d : ℤ} :
    d ^ s ∣ (menonTupleGenGcd s n a m b : ℤ) ↔
      (∀ i, d ^ s ∣ (m i : ℤ) - a i) ∧ (∀ j, d ^ s ∣ (b j : ℤ)) ∧ d ^ s ∣ (n ^ s : ℤ) := by
  rw [menonTupleGenGcd_def, pow_dvd_finsetGenGcd_iff hs]
  simp only [Finset.mem_univ, Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff, and_assoc]

/-- For $s \ge 1$ and $n \ge 1$, `menonTupleGenGcd s n a m b` is the greatest positive $s$-th power
dividing every $m_i - a_i$ ($i \in \mathrm{Fin}\,k$), every $b_j$ ($j \in \mathrm{Fin}\,r$), and
$n^s$. -/
theorem isGreatest_menonTupleGenGcd {k r s n : ℕ} (hs : 0 < s) (hn : 0 < n) (a : Fin k → ℤ)
    (m : Fin k → ℕ) (b : Fin r → ℕ) :
    IsGreatest
      {M : ℕ | (∃ l : ℕ, 0 < l ∧ M = l ^ s) ∧
        (∀ i, (M : ℤ) ∣ (m i : ℤ) - a i) ∧ (∀ j, (M : ℤ) ∣ (b j : ℤ)) ∧ (M : ℤ) ∣ (n ^ s : ℤ)}
      (menonTupleGenGcd s n a m b) := by
  let f : (Fin k ⊕ Fin r) ⊕ Unit → ℤ :=
    Sum.elim (Sum.elim (fun i ↦ (m i : ℤ) - a i) (fun j ↦ (b j : ℤ)))
      (fun _ : Unit ↦ (n ^ s : ℤ))
  have hne : ∃ x ∈ (Finset.univ : Finset ((Fin k ⊕ Fin r) ⊕ Unit)), f x ≠ 0 :=
    ⟨Sum.inr (), Finset.mem_univ _, pow_ne_zero s (Nat.cast_ne_zero.mpr hn.ne')⟩
  have hset :
      {M : ℕ | (∃ l : ℕ, 0 < l ∧ M = l ^ s) ∧
          (∀ i, (M : ℤ) ∣ (m i : ℤ) - a i) ∧ (∀ j, (M : ℤ) ∣ (b j : ℤ)) ∧ (M : ℤ) ∣ (n ^ s : ℤ)} =
        {M : ℕ | (∃ l : ℕ, 0 < l ∧ M = l ^ s) ∧ ∀ x ∈ Finset.univ, (M : ℤ) ∣ f x} := by
    ext M
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Unique.forall_iff, f, and_assoc]
  rw [hset, menonTupleGenGcd_def]
  exact isGreatest_finsetGenGcd hs hne

private lemma menonTupleGenGcd_eq_sum_divisors {n s k r : ℕ} (hn : 0 < n) (hs : 0 < s)
    (a : Fin k → ℤ) (m : Fin k → ℕ) (b : Fin r → ℕ) :
    menonTupleGenGcd s n a m b =
      ∑ e ∈ n.divisors,
        if (∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]) ∧ (∀ j, e ^ s ∣ b j) then
          ArithmeticFunction.kleeTotient s (e ^ s)
        else 0 := by
  let f : (Fin k ⊕ Fin r) ⊕ Unit → ℤ :=
    Sum.elim (Sum.elim (fun i ↦ (m i : ℤ) - a i) (fun j ↦ (b j : ℤ)))
      (fun _ : Unit ↦ (n ^ s : ℤ))
  have hne : ∃ x ∈ (Finset.univ : Finset ((Fin k ⊕ Fin r) ⊕ Unit)), f x ≠ 0 :=
    ⟨Sum.inr (), Finset.mem_univ _, pow_ne_zero s (Nat.cast_ne_zero.mpr hn.ne')⟩
  have hg_pos : 0 < (Finset.univ.gcd f).natAbs :=
    Int.natAbs_pos.mpr (Finset.gcd_ne_zero_iff.mpr hne)
  set L := nthRootPart s (Finset.univ.gcd f).natAbs
  have hL_pos : 0 < L := nthRootPart_pos hs hg_pos
  have hG : menonTupleGenGcd s n a m b = L ^ s := by
    rw [menonTupleGenGcd_def, finsetGenGcd_eq_nthRootPart_gcd_pow hs]
  have hdiv :
      L.divisors =
        n.divisors.filter
          (fun e : ℕ ↦ (∀ i, (m i : ℤ) ≡ a i [ZMOD (e : ℤ) ^ s]) ∧ (∀ j, e ^ s ∣ b j)) := by
    ext e
    rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
    have hev : (e ∣ L ∧ L ≠ 0) ↔ (e : ℤ) ^ s ∣ (menonTupleGenGcd s n a m b : ℤ) := by
      rw [and_iff_left hL_pos.ne', ← Nat.pow_dvd_pow_iff hs.ne', ← hG, ← Int.ofNat_dvd,
        Nat.cast_pow]
    rw [hev, pow_dvd_menonTupleGenGcd_iff hs]
    have h1 : (∀ i, (e : ℤ) ^ s ∣ (m i : ℤ) - a i) ↔
        ∀ i, (m i : ℤ) ≡ a i [ZMOD (e : ℤ) ^ s] :=
      forall_congr' fun i ↦ by rw [Int.modEq_iff_dvd, dvd_sub_comm]
    have h2 : (∀ j, (e : ℤ) ^ s ∣ (b j : ℤ)) ↔ ∀ j, e ^ s ∣ b j :=
      forall_congr' fun j ↦ by rw [← Nat.cast_pow, Int.ofNat_dvd]
    have h3 : (e : ℤ) ^ s ∣ (n ^ s : ℤ) ↔ e ∣ n ∧ n ≠ 0 := by
      rw [and_iff_left hn.ne', ← Nat.pow_dvd_pow_iff hs.ne', ← Nat.cast_pow, ← Nat.cast_pow,
        Int.ofNat_dvd]
    rw [h1, h2, h3]
    tauto
  rw [hG, ← ArithmeticFunction.sum_divisors_kleeTotient_pow hs hL_pos, hdiv, Finset.sum_filter]

private lemma sum_menonTupleGenGcd_nat_eq {n s k r : ℕ} (hn : 0 < n) (hs : 0 < s)
    {a : Fin k → ℤ} (ha : ∀ i, intGenGcd s (a i) (n ^ s : ℤ) = 1) :
    (∑ m ∈ Fintype.piFinset (fun _ : Fin k ↦
          (Finset.Icc 1 (n ^ s)).filter (fun x ↦ Nat.genGcd s x (n ^ s) = 1)),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 (n ^ s)),
          menonTupleGenGcd s n a m b) =
      ∑ e ∈ n.divisors,
        ArithmeticFunction.kleeTotient s (e ^ s) *
          (ArithmeticFunction.kleeTotient s (n ^ s) /
            ArithmeticFunction.kleeTotient s (e ^ s)) ^ k *
          (n ^ s / e ^ s) ^ r := by
  let M := Fintype.piFinset (fun _ : Fin k ↦
    (Finset.Icc 1 (n ^ s)).filter (fun x ↦ Nat.genGcd s x (n ^ s) = 1))
  let B := Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 (n ^ s))
  change (∑ m ∈ M, ∑ b ∈ B, menonTupleGenGcd s n a m b) = _
  simp_rw [menonTupleGenGcd_eq_sum_divisors hn hs a]
  conv_lhs =>
    arg 2
    ext m
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_dvd : e ∣ n := Nat.dvd_of_mem_divisors he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  have hinner :
      (∑ m ∈ M, ∑ b ∈ B,
          if (∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]) ∧ (∀ j, e ^ s ∣ b j) then
            ArithmeticFunction.kleeTotient s (e ^ s)
          else 0) =
        ArithmeticFunction.kleeTotient s (e ^ s) *
          (M.filter fun m ↦ ∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]).card *
          (B.filter fun b ↦ ∀ j, e ^ s ∣ b j).card := by
    have hsplit : ∀ m : Fin k → ℕ,
        (∑ b ∈ B,
            if (∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]) ∧ (∀ j, e ^ s ∣ b j) then
              ArithmeticFunction.kleeTotient s (e ^ s)
            else 0) =
          if ∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)] then
            (B.filter fun b ↦ ∀ j, e ^ s ∣ b j).card * ArithmeticFunction.kleeTotient s (e ^ s)
          else 0 := fun m ↦ by
      by_cases hm : ∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]
      · simp [hm, ← Finset.sum_filter]
      · simp [hm]
    simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    ring
  have hM_filt :
      (M.filter fun m ↦ ∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]) =
        Fintype.piFinset (fun i : Fin k ↦
          (Finset.Icc 1 (n ^ s)).filter
            (fun x ↦ Nat.genGcd s x (n ^ s) = 1 ∧ (x : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)])) := by
    ext m
    simp only [M, Finset.mem_filter, Fintype.mem_piFinset, forall_and, and_assoc]
  have hcardM :
      (M.filter fun m ↦ ∀ i, (m i : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)]).card =
        (ArithmeticFunction.kleeTotient s (n ^ s) /
          ArithmeticFunction.kleeTotient s (e ^ s)) ^ k := by
    rw [hM_filt, Fintype.card_piFinset]
    have hfac : ∀ i : Fin k,
        ((Finset.Icc 1 (n ^ s)).filter
            (fun x ↦ Nat.genGcd s x (n ^ s) = 1 ∧ (x : ℤ) ≡ a i [ZMOD (e ^ s : ℤ)])).card =
          ArithmeticFunction.kleeTotient s (n ^ s) /
            ArithmeticFunction.kleeTotient s (e ^ s) := fun i ↦
      card_filter_genGcd_eq_one_and_modEq_of_intGenGcd_pow hs hn he_dvd (ha i)
    simp [hfac]
  have hB_filt :
      (B.filter fun b ↦ ∀ j, e ^ s ∣ b j) =
        Fintype.piFinset (fun _ : Fin r ↦ (Finset.Icc 1 (n ^ s)).filter (fun y ↦ e ^ s ∣ y)) := by
    ext b
    simp only [B, Finset.mem_filter, Fintype.mem_piFinset, forall_and]
  have hcardB : (B.filter fun b ↦ ∀ j, e ^ s ∣ b j).card = (n ^ s / e ^ s) ^ r := by
    rw [hB_filt, Fintype.card_piFinset]
    simp [Nat.card_Icc_dvd (pow_pos he_pos s)]
  rw [hinner, hcardM, hcardB]

/-- Multi-tuple generalized Menon identity in $\mathbb{Z}$-power form (valid for all $k, r \in
\mathbb{N}$, including $k = 0$): for $n, s \ge 1$ and $a : \mathrm{Fin}\,k \to \mathbb{Z}$ with
$(a_i, n^s)_s = 1$ for every $i$,
$\sum_{m, b} (m_1 - a_1, \dots, m_k - a_k, b_1, \dots, b_r, n^s)_s =
\Phi_s(n^s)^k \sum_{d \in \mathcal{R}_s(n^s)} (d^s)^r / \Phi_s(n^s / d^s)^{k - 1}$. -/
theorem sum_menonTupleGenGcd_eq_zpow {n s k r : ℕ} (hn : 0 < n) (hs : 0 < s)
    {a : Fin k → ℤ} (ha : ∀ i, intGenGcd s (a i) (n ^ s : ℤ) = 1) :
    ((∑ m ∈ Fintype.piFinset (fun _ : Fin k ↦
          (Finset.Icc 1 (n ^ s)).filter (fun x ↦ Nat.genGcd s x (n ^ s) = 1)),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 (n ^ s)),
          menonTupleGenGcd s n a m b : ℕ) : ℚ) =
      (ArithmeticFunction.kleeTotient s (n ^ s) : ℚ) ^ k *
        ∑ d ∈ powDivisorRoots s (n ^ s),
          ((d ^ s : ℕ) : ℚ) ^ r /
            (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℚ) ^ ((k : ℤ) - 1) := by
  rw [sum_menonTupleGenGcd_nat_eq hn hs ha, powDivisorRoots_pow hs n, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun e _ ↦ n / e) ?_ ?_ ?_ ?_
  · intro e he
    have he_dvd : e ∣ n := Nat.dvd_of_mem_divisors he
    have hmul : (n / e) * e = n := Nat.div_mul_cancel he_dvd
    exact Nat.mem_divisors.mpr ⟨⟨e, hmul.symm⟩, hn.ne'⟩
  · intro e₁ he₁ e₂ he₂ h
    have hm₁ : (n / e₁) * e₁ = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he₁)
    have hm₂ : (n / e₂) * e₂ = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he₂)
    have hq_pos : 0 < n / e₁ := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hm₁, h0, zero_mul])
    exact Nat.eq_of_mul_eq_mul_left hq_pos (by rw [hm₁, h, hm₂])
  · intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hq_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hmul, h0, mul_zero])
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨⟨d, by rw [mul_comm, hmul]⟩, hn.ne'⟩, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left hq_pos
      (by rw [Nat.mul_div_cancel' ⟨d, by rw [mul_comm, hmul]⟩, mul_comm, hmul])
  · intro e he
    have he_dvd : e ∣ n := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    set d := n / e
    have hmul : d * e = n := Nat.div_mul_cancel he_dvd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hmul, h0, zero_mul])
    have hpow_mul : d ^ s * e ^ s = n ^ s := by rw [← mul_pow, hmul]
    have hdiv_d : n ^ s / d ^ s = e ^ s := by
      rw [← hpow_mul, Nat.mul_div_cancel_left _ (pow_pos hd_pos s)]
    have hdiv_e : n ^ s / e ^ s = d ^ s := by
      rw [← hpow_mul, Nat.mul_div_cancel _ (pow_pos he_pos s)]
    have htot_dvd :
        ArithmeticFunction.kleeTotient s (e ^ s) ∣ ArithmeticFunction.kleeTotient s (n ^ s) :=
      kleeTotient_pow_dvd_of_dvd hs he_dvd
    have htot_ne : (ArithmeticFunction.kleeTotient s (e ^ s) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ArithmeticFunction.kleeTotient_pos hs (pow_pos he_pos s)).ne'
    rw [hdiv_d, hdiv_e, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_div htot_dvd htot_ne, div_pow, zpow_sub₀ htot_ne, zpow_natCast, zpow_one]
    field_simp

/-- Multi-tuple generalized Menon identity: for $n, s, k \ge 1$, any $r \in \mathbb{N}$, and
$a : \mathrm{Fin}\,k \to \mathbb{Z}$ satisfying $(a_i, n^s)_s = 1$ for every $i$,
$\sum_{m, b} (m_1 - a_1, \dots, m_k - a_k, b_1, \dots, b_r, n^s)_s =
\Phi_s(n^s)^k \sum_{d \in \mathcal{R}_s(n^s)} (d^s)^r / \Phi_s(n^s / d^s)^{k - 1}$. -/
theorem sum_menonTupleGenGcd_eq {n s k r : ℕ} (hn : 0 < n) (hs : 0 < s) (hk : 0 < k)
    {a : Fin k → ℤ} (ha : ∀ i, intGenGcd s (a i) (n ^ s : ℤ) = 1) :
    ((∑ m ∈ Fintype.piFinset (fun _ : Fin k ↦
          (Finset.Icc 1 (n ^ s)).filter (fun x ↦ Nat.genGcd s x (n ^ s) = 1)),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 (n ^ s)),
          menonTupleGenGcd s n a m b : ℕ) : ℚ) =
      (ArithmeticFunction.kleeTotient s (n ^ s) : ℚ) ^ k *
        ∑ d ∈ powDivisorRoots s (n ^ s),
          ((d ^ s : ℕ) : ℚ) ^ r /
            (ArithmeticFunction.kleeTotient s (n ^ s / d ^ s) : ℚ) ^ (k - 1) := by
  rw [sum_menonTupleGenGcd_eq_zpow hn hs ha]
  have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  simp_rw [hsub, zpow_natCast]

/-- Variant of `sum_menonTupleGenGcd_eq` with the right-hand sum indexed directly over the $s$-th
power divisor set $\mathcal{D}_s(n^s)$. -/
theorem sum_menonTupleGenGcd_eq_sum_powDivisors {n s k r : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hk : 0 < k) {a : Fin k → ℤ} (ha : ∀ i, intGenGcd s (a i) (n ^ s : ℤ) = 1) :
    ((∑ m ∈ Fintype.piFinset (fun _ : Fin k ↦
          (Finset.Icc 1 (n ^ s)).filter (fun x ↦ Nat.genGcd s x (n ^ s) = 1)),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 (n ^ s)),
          menonTupleGenGcd s n a m b : ℕ) : ℚ) =
      (ArithmeticFunction.kleeTotient s (n ^ s) : ℚ) ^ k *
        ∑ M ∈ powDivisors s (n ^ s),
          (M : ℚ) ^ r / (ArithmeticFunction.kleeTotient s (n ^ s / M) : ℚ) ^ (k - 1) := by
  rw [sum_menonTupleGenGcd_eq hn hs hk ha, ← image_pow_powDivisorRoots hs (n ^ s),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_left_injective hs.ne' h)]

private lemma menonTupleGenGcd_one_zero {s n : ℕ} (hs : 0 < s) (a : Fin 1 → ℤ) (m : Fin 1 → ℕ)
    (b : Fin 0 → ℕ) :
    menonTupleGenGcd s n a m b = intGenGcd s ((m 0 : ℤ) - a 0) (n ^ s : ℤ) := by
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, menonTupleGenGcd s n a m b = L₁ ^ s :=
    ⟨_, by rw [menonTupleGenGcd_def, finsetGenGcd_eq_nthRootPart_gcd_pow hs]⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℕ, intGenGcd s ((m 0 : ℤ) - a 0) (n ^ s : ℤ) = L₂ ^ s :=
    ⟨_, intGenGcd_eq_nthRootPart_gcd_pow hs _ _⟩
  have hdvd : ∀ d : ℕ,
      (d : ℤ) ^ s ∣ (menonTupleGenGcd s n a m b : ℤ) ↔
        (d : ℤ) ^ s ∣ (intGenGcd s ((m 0 : ℤ) - a 0) (n ^ s : ℤ) : ℤ) := fun d ↦ by
    rw [pow_dvd_menonTupleGenGcd_iff hs, pow_dvd_intGenGcd_iff hs]
    simp [Fin.forall_fin_one]
  apply Nat.dvd_antisymm
  · have h := (hdvd L₁).mp (by rw [hL₁, Nat.cast_pow])
    rwa [hL₁, ← Int.ofNat_dvd, Nat.cast_pow]
  · have h := (hdvd L₂).mpr (by rw [hL₂, Nat.cast_pow])
    rwa [hL₂, ← Int.ofNat_dvd, Nat.cast_pow]

/-- Single-variable Menon-type identity deduced as the $k = 1, r = 0, a = (1)$ specialization of
`sum_menonTupleGenGcd_eq`: for $n, s \ge 1$,
$\sum_{1 \le m \le n^s,\, (m, n^s)_s = 1} (m - 1, n^s)_s = \Phi_s(n^s)\,\tau_s(n^s)$. -/
theorem sum_genGcd_sub_one_of_menonTuple {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ∑ m ∈ (Finset.Icc 1 (n ^ s)).filter (fun m ↦ Nat.genGcd s m (n ^ s) = 1),
      Nat.genGcd s (m - 1) (n ^ s) =
      ArithmeticFunction.kleeTotient s (n ^ s) *
        ArithmeticFunction.powDivisorCount s (n ^ s) := by
  have ha : ∀ _ : Fin 1, intGenGcd s (1 : ℤ) (n ^ s : ℤ) = 1 := fun _ ↦ by
    rw [intGenGcd_eq_nthRootPart_gcd_pow hs, Int.gcd_one_left, nthRootPart_one_right hs, one_pow]
  have hspec := sum_menonTupleGenGcd_eq hn hs zero_lt_one (r := 0) (a := fun _ ↦ (1 : ℤ)) ha
  set S := (Finset.Icc 1 (n ^ s)).filter (fun m ↦ Nat.genGcd s m (n ^ s) = 1)
  have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.Icc 1 (n ^ s)) = {Fin.elim0} := by
    ext b
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim b Fin.elim0, fun _ i ↦ i.elim0⟩
  have hlhs :
      (∑ m ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S),
          ∑ b ∈ Fintype.piFinset (fun _ : Fin 0 ↦ Finset.Icc 1 (n ^ s)),
            menonTupleGenGcd s n (fun _ ↦ (1 : ℤ)) m b) =
        ∑ x ∈ S, Nat.genGcd s (x - 1) (n ^ s) := by
    rw [hpi0]
    simp only [Finset.sum_singleton, menonTupleGenGcd_one_zero hs]
    refine (Finset.sum_bij (fun x _ ↦ fun _ : Fin 1 ↦ x) ?_ ?_ ?_ ?_).symm
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun _ ↦ hx
    · intro x₁ _ x₂ _ h
      exact congrFun h 0
    · intro m hm
      refine ⟨m 0, Fintype.mem_piFinset.mp hm 0, ?_⟩
      ext i
      rw [Fin.eq_zero i]
    · intro x hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
      rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega, ← Nat.cast_pow, intGenGcd_natCast]
  rw [hlhs] at hspec
  simp only [Nat.sub_self, pow_one, pow_zero, div_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← powDivisorCount_eq_card_powDivisorRoots hs, ← Nat.cast_mul] at hspec
  exact Nat.cast_injective hspec

/-- Integer-subtraction variant of `sum_genGcd_sub_one_of_menonTuple` for $n, s \ge 1$. -/
theorem sum_intGenGcd_sub_one_of_menonTuple {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ∑ m ∈ (Finset.Icc 1 (n ^ s)).filter (fun m ↦ Nat.genGcd s m (n ^ s) = 1),
      intGenGcd s ((m : ℤ) - 1) (n ^ s : ℤ) =
      ArithmeticFunction.kleeTotient s (n ^ s) *
        ArithmeticFunction.powDivisorCount s (n ^ s) := by
  rw [← sum_genGcd_sub_one_of_menonTuple hn hs]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, ← Nat.cast_pow, intGenGcd_natCast]

/-- Joint non-vacuity witness for the hypotheses of `sum_menonTupleGenGcd_eq` at composite base
$n = 6$, higher exponent $s = 2$, tuple lengths $k = 2, r = 1$, and shift tuple $a = (1, 5)$. -/
theorem menonTuple_hypotheses_two_six :
    0 < 6 ∧ 0 < 2 ∧ 0 < 2 ∧ ∀ i : Fin 2, intGenGcd 2 (![1, 5] i) ((6 : ℕ) ^ 2 : ℤ) = 1 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    intGenGcd_two_eq_one_iff_squarefree]
  have h0 : Int.gcd 1 ((6 : ℕ) ^ 2 : ℤ) = 1 := by decide
  have h1 : Int.gcd 5 ((6 : ℕ) ^ 2 : ℤ) = 1 := by decide
  rw [h0, h1]
  exact ⟨squarefree_one, squarefree_one⟩

private lemma kleeTotient_two_nine : ArithmeticFunction.kleeTotient 2 9 = 8 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
    kleeTotient_apply_prime_pow zero_lt_two Nat.prime_three]
  norm_num

/-- Concrete composite evaluation of `sum_menonTupleGenGcd_eq` at $n = 6, s = 2, k = 2, r = 1$
and $a = (1, 5)$, summing over all $24^2 \cdot 36 = 20736$ tuples to obtain $22776$. -/
theorem sum_menonTupleGenGcd_two_six :
    (∑ m ∈ Fintype.piFinset (fun _ : Fin 2 ↦
          (Finset.Icc 1 (6 ^ 2)).filter (fun x ↦ Nat.genGcd 2 x (6 ^ 2) = 1)),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 (6 ^ 2)),
          menonTupleGenGcd 2 6 ![1, 5] m b) = 22776 := by
  obtain ⟨hn, hs, hk, ha⟩ := menonTuple_hypotheses_two_six
  apply Nat.cast_injective (R := ℚ)
  rw [sum_menonTupleGenGcd_eq hn hs hk ha, powDivisorRoots_pow hs 6,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    show ({1, 2, 3, 6} : Finset ℕ) = insert 1 (insert 2 (insert 3 {6})) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [show 6 ^ 2 = 36 by norm_num, show 2 - 1 = 1 by omega, pow_one,
    show 1 ^ 2 = 1 by norm_num, show 2 ^ 2 = 4 by norm_num, show 3 ^ 2 = 9 by norm_num,
    show 36 / 1 = 36 by norm_num, show 36 / 4 = 9 by norm_num, show 36 / 9 = 4 by norm_num,
    show 36 / 36 = 1 by norm_num, kleeTotient_two_thirty_six, kleeTotient_two_nine,
    ArithmeticFunction.kleeTotient_two_four, ArithmeticFunction.kleeTotient_one_right one_le_two]
  norm_num

/-! ### Reciprocal Klee-totient and squarefree Möbius divisor identity -/

/-- Over any field $K$ of characteristic zero, for positive integers $n, s \ge 1$,
$n^s / \Phi_s(n^s) = \sum_{d \mid n} \mu(d)^2 / \Phi_s(d^s)$. -/
theorem pow_div_kleeTotient_pow_eq_sum_moebius_sq {K : Type*} [Field K] [CharZero K]
    {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ((n ^ s : ℕ) : K) / (ArithmeticFunction.kleeTotient s (n ^ s) : K) =
      ∑ d ∈ n.divisors, (μ d : K) ^ 2 / (ArithmeticFunction.kleeTotient s (d ^ s) : K) := by
  let F : ArithmeticFunction K :=
    ⟨fun m ↦
      if m = 0 then 0 else ((m ^ s : ℕ) : K) / (ArithmeticFunction.kleeTotient s (m ^ s) : K),
      rfl⟩
  let g : ArithmeticFunction K :=
    ⟨fun d ↦ if d = 0 then 0 else (μ d : K) ^ 2 / (ArithmeticFunction.kleeTotient s (d ^ s) : K),
      rfl⟩
  have hF_one : F 1 = 1 := by
    dsimp only [F, ArithmeticFunction.coe_mk]
    rw [ite_eq_right one_ne_zero, one_pow, ArithmeticFunction.kleeTotient_one_right hs,
      Nat.cast_one, div_one]
  have hg_one : g 1 = 1 := by
    dsimp only [g, ArithmeticFunction.coe_mk]
    rw [ite_eq_right one_ne_zero, one_pow, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.kleeTotient_one_right hs]
    simp
  have hF_mult : F.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨hF_one, fun {m₁ m₂} hm₁ hm₂ hcop ↦ ?_⟩
    simp only [F, ArithmeticFunction.coe_mk, mul_ne_zero hm₁ hm₂, hm₁, hm₂, ↓reduceIte, mul_pow,
      (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime (hcop.pow s s),
      Nat.cast_mul, div_mul_div_comm]
  have hg_mult : g.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨hg_one, fun {d₁ d₂} hd₁ hd₂ hcop ↦ ?_⟩
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero hd₁ hd₂, hd₁, hd₂, ↓reduceIte, mul_pow,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime (hcop.pow s s),
      Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
  have hzeta_mult : (ζ : ArithmeticFunction K).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have heq : F = g * (ζ : ArithmeticFunction K) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers F hF_mult _
      (hg_mult.mul hzeta_mult)]
    intro p k hp
    rcases eq_or_ne k 0 with rfl | hk
    · rw [pow_zero, hF_mult.map_one, (hg_mult.mul hzeta_mult).map_one]
    · rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one, hg_one]
        have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        have hp1_le : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
        have hp_ne1 : p ^ s ≠ 1 := (one_lt_pow₀ hp.one_lt hs.ne').ne'
        have hp_sub_ne : (p : K) ^ s - 1 ≠ 0 := by
          intro hsub0
          exact hp_ne1 (by exact_mod_cast sub_eq_zero.mp hsub0)
        have hp_pow_ne : (p : K) ^ (s * (k - 1)) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hks : k * s = s * (k - 1) + s := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          change (m + 1) * s = s * m + s
          ring
        have hFk : F (p ^ k) =
            ((p : K) ^ (s * (k - 1)) * (p : K) ^ s) /
              ((p : K) ^ (s * (k - 1)) * ((p : K) ^ s - 1)) := by
          dsimp only [F, ArithmeticFunction.coe_mk]
          rw [ite_eq_right hpk_ne, ← cohenTotient_eq_kleeTotient_pow,
            cohenTotient_apply_prime_pow hs hp hk, ← pow_mul, hks, pow_add, Nat.cast_mul,
            Nat.cast_mul, Nat.cast_sub hp1_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
        have hgp : g p = 1 / ((p : K) ^ s - 1) := by
          have hp_tot : ArithmeticFunction.kleeTotient s (p ^ s) = p ^ s - 1 := by
            rw [← cohenTotient_eq_kleeTotient_pow, ← pow_one p,
              cohenTotient_apply_prime_pow hs hp one_ne_zero, pow_one]
            simp
          dsimp only [g, ArithmeticFunction.coe_mk]
          rw [ite_eq_right hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp, hp_tot,
            Nat.cast_sub hp1_le, Nat.cast_pow, Nat.cast_one]
          simp
        rw [hFk, hgp]
        field_simp
        ring
      · intro j _ hj01
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj01
        have hpj_ne : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
        dsimp only [g, ArithmeticFunction.coe_mk]
        rw [ite_eq_right hpj_ne, ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
          ite_eq_right (by omega)]
        simp
  have hn_eval := DFunLike.congr_fun heq n
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hn_eval
  have hlhs : F n = ((n ^ s : ℕ) : K) / (ArithmeticFunction.kleeTotient s (n ^ s) : K) := by
    dsimp only [F, ArithmeticFunction.coe_mk]
    rw [ite_eq_right hn.ne']
  have hrhs : ∑ d ∈ n.divisors, g d =
      ∑ d ∈ n.divisors, (μ d : K) ^ 2 / (ArithmeticFunction.kleeTotient s (d ^ s) : K) :=
    Finset.sum_congr rfl fun d hd ↦ by
      dsimp only [g, ArithmeticFunction.coe_mk]
      rw [ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
  rwa [hlhs, hrhs] at hn_eval

/-- Specialization of `pow_div_kleeTotient_pow_eq_sum_moebius_sq` to $\mathbb{Q}$: for positive
integers $n, s \ge 1$, $n^s / \Phi_s(n^s) = \sum_{d \mid n} \mu(d)^2 / \Phi_s(d^s)$. -/
theorem rat_pow_div_kleeTotient_pow_eq_sum_moebius_sq {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ((n ^ s : ℕ) : ℚ) / (ArithmeticFunction.kleeTotient s (n ^ s) : ℚ) =
      ∑ d ∈ n.divisors, (μ d : ℚ) ^ 2 / (ArithmeticFunction.kleeTotient s (d ^ s) : ℚ) :=
  pow_div_kleeTotient_pow_eq_sum_moebius_sq hn hs

/-! ### Weighted generalized GCD sum and composite counterexample -/

/-- Repaired weighted generalized GCD sum identity: for any $\psi : \mathbb{N} \times \mathbb{N}
\to \mathbb{C}$ and positive integers $n, s \ge 1$,
$\sum_{k=1}^{n^s} \psi(k, n^s)\,(k, n^s)_s =
\sum_{d \in \mathcal{R}_s(n^s)} \Phi_s(d^s) \sum_{j=1}^{n^s / d^s} \psi(d^s j, n^s)$. -/
theorem sum_Icc_mul_genGcd_eq (ψ : ℕ × ℕ → ℂ) {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    ∑ k ∈ Finset.Icc 1 (n ^ s), ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
      ∑ d ∈ powDivisorRoots s (n ^ s),
        (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (n ^ s / d ^ s), ψ (d ^ s * j, n ^ s) := by
  have hterm : ∀ k ∈ Finset.Icc 1 (n ^ s),
      ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
        ∑ d ∈ powDivisorRoots s (n ^ s),
          if d ^ s ∣ k then
            (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) * ψ (k, n ^ s)
          else 0 := by
    intro k _
    set L := nthRootPart s (k.gcd (n ^ s))
    have hL_pos : 0 < L := nthRootPart_pos hs (Nat.gcd_pos_of_pos_right k (pow_pos hn s))
    have hdiv : L.divisors = (powDivisorRoots s (n ^ s)).filter (fun d ↦ d ^ s ∣ k) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, mem_powDivisorRoots_iff, Nat.mem_divisors,
        ← pow_dvd_iff_dvd_nthRootPart hs, Nat.dvd_gcd_iff]
      refine ⟨fun ⟨hd, _⟩ ↦ ⟨⟨⟨?_, (pow_pos hn s).ne'⟩, hd.2⟩, hd.1⟩,
        fun ⟨⟨_, hdn⟩, hdk⟩ ↦ ⟨⟨hdk, hdn⟩, hL_pos.ne'⟩⟩
      exact dvd_trans (dvd_pow_self d hs.ne') hd.2
    rw [natGenGcd_eq_nthRootPart_gcd_pow hs,
      ← ArithmeticFunction.sum_divisors_kleeTotient_pow hs hL_pos, hdiv, Finset.sum_filter,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors (mem_powDivisorRoots_iff.mp hd).1
  have hds_pos : 0 < d ^ s := pow_pos hd_pos s
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine (Finset.sum_bij (fun j _ ↦ d ^ s * j) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_mul_of_one_le_of_le hds_pos hj.1,
      (Nat.mul_le_mul_left (d ^ s) hj.2).trans (Nat.mul_div_le (n ^ s) (d ^ s))⟩,
      dvd_mul_right (d ^ s) j⟩
  · intro j₁ _ j₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hds_pos h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ := hk.2
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp at hk
      · omega
    · exact (Nat.le_div_iff_mul_le hds_pos).mpr (by simpa [mul_comm] using hk.1.2)

/-- Variant of `sum_Icc_mul_genGcd_eq` indexed over the $s$-th power divisor set
$\mathcal{D}_s(n^s)$. -/
theorem sum_Icc_mul_genGcd_eq_sum_powDivisors (ψ : ℕ × ℕ → ℂ) {n s : ℕ} (hn : 0 < n)
    (hs : 0 < s) :
    ∑ k ∈ Finset.Icc 1 (n ^ s), ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
      ∑ m ∈ powDivisors s (n ^ s),
        (ArithmeticFunction.kleeTotient s m : ℂ) *
          ∑ j ∈ Finset.Icc 1 (n ^ s / m), ψ (m * j, n ^ s) := by
  rw [sum_Icc_mul_genGcd_eq ψ hn hs, ← image_pow_powDivisorRoots hs (n ^ s),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_left_injective hs.ne' h)]

/-- Variant of `sum_Icc_mul_genGcd_eq` indexed over $d \in \mathcal{D}(n)$. -/
theorem sum_Icc_mul_genGcd_eq_sum_divisors (ψ : ℕ × ℕ → ℂ) {n s : ℕ} (hn : 0 < n)
    (hs : 0 < s) :
    ∑ k ∈ Finset.Icc 1 (n ^ s), ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (n ^ s / d ^ s), ψ (d ^ s * j, n ^ s) := by
  rw [← powDivisorRoots_pow hs n]
  exact sum_Icc_mul_genGcd_eq ψ hn hs

/-- At composite $n = 6$, $s = 2$, and $\psi = 1$, the weighted generalized GCD sum equals $119$,
whereas replacing $\Phi_2(d^2)$ by $\Phi_2(6^2) = 24$ yields $1200 \neq 119$. -/
theorem sum_Icc_mul_genGcd_ne_kleeTotient_pow_two_six :
    ∑ k ∈ Finset.Icc 1 (6 ^ 2),
        (Function.const (ℕ × ℕ) (1 : ℂ)) (k, 6 ^ 2) * (Nat.genGcd 2 k (6 ^ 2) : ℂ) ≠
      ∑ d ∈ powDivisorRoots 2 (6 ^ 2),
        (ArithmeticFunction.kleeTotient 2 (6 ^ 2) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (6 ^ 2 / d ^ 2),
            (Function.const (ℕ × ℕ) (1 : ℂ)) (d ^ 2 * j, 6 ^ 2) := by
  rw [sum_Icc_mul_genGcd_eq_sum_divisors (Function.const (ℕ × ℕ) (1 : ℂ)) (by omega) (by omega),
    powDivisorRoots_pow zero_lt_two 6, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    show ({1, 2, 3, 6} : Finset ℕ) = insert 1 (insert 2 (insert 3 {6})) from rfl]
  simp only [Function.const_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton,
    show 6 ^ 2 = 36 by norm_num, show 1 ^ 2 = 1 by norm_num, show 2 ^ 2 = 4 by norm_num,
    show 3 ^ 2 = 9 by norm_num, show 36 / 1 = 36 by norm_num, show 36 / 4 = 9 by norm_num,
    show 36 / 9 = 4 by norm_num, show 36 / 36 = 1 by norm_num, kleeTotient_two_thirty_six,
    kleeTotient_two_nine, ArithmeticFunction.kleeTotient_two_four,
    ArithmeticFunction.kleeTotient_one_right one_le_two]
  norm_num

/-- It is not true for all $\psi : \mathbb{N} \times \mathbb{N} \to \mathbb{C}$ and positive
integers $n, s$ that $\sum_{k=1}^{n^s} \psi(k, n^s)\,(k, n^s)_s$ equals
$\sum_{d \in \mathcal{R}_s(n^s)} \Phi_s(n^s) \sum_{j=1}^{n^s / d^s} \psi(d^s j, n^s)$. -/
theorem not_forall_sum_Icc_mul_genGcd_eq_kleeTotient_pow :
    ¬ ∀ (ψ : ℕ × ℕ → ℂ) (n s : ℕ), 0 < n → 0 < s →
      ∑ k ∈ Finset.Icc 1 (n ^ s), ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
        ∑ d ∈ powDivisorRoots s (n ^ s),
          (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (n ^ s / d ^ s), ψ (d ^ s * j, n ^ s) :=
  fun h ↦ sum_Icc_mul_genGcd_ne_kleeTotient_pow_two_six
    (h (Function.const (ℕ × ℕ) (1 : ℂ)) 6 2 (by omega) (by omega))

/-- It is not true for all $\psi : \mathbb{N} \times \mathbb{N} \to \mathbb{C}$ and positive
integers $n, s$ that $\sum_{k=1}^{n^s} \psi(k, n^s)\,(k, n^s)_s$ equals
$\sum_{m \in \mathcal{D}_s(n^s)} \Phi_s(n^s) \sum_{j=1}^{n^s / m} \psi(m j, n^s)$. -/
theorem not_forall_sum_Icc_mul_genGcd_eq_powDivisors_kleeTotient_pow :
    ¬ ∀ (ψ : ℕ × ℕ → ℂ) (n s : ℕ), 0 < n → 0 < s →
      ∑ k ∈ Finset.Icc 1 (n ^ s), ψ (k, n ^ s) * (Nat.genGcd s k (n ^ s) : ℂ) =
        ∑ m ∈ powDivisors s (n ^ s),
          (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (n ^ s / m), ψ (m * j, n ^ s) := by
  intro h
  refine not_forall_sum_Icc_mul_genGcd_eq_kleeTotient_pow fun ψ n s hn hs ↦ ?_
  rw [h ψ n s hn hs, ← image_pow_powDivisorRoots hs (n ^ s),
    Finset.sum_image (fun _ _ _ _ heq ↦ Nat.pow_left_injective hs.ne' heq)]

end Papers.arxiv_2307_00346

end
