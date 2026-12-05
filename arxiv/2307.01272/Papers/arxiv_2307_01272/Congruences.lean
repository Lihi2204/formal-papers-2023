module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James A. Sellers,
"An Elementary Proof of a Conjecture of Saikia on Congruences for t-Colored Overpartitions",
arXiv:2307.01272 (v1), https://arxiv.org/abs/2307.01272v1 (published in Boletin de la Sociedad
Matematica Mexicana 30 (2024), Article 2). Original paper copyright (c) 2023 James A. Sellers,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2307_01272.Defs
public import Papers.arxiv_2307_01272.OctadicDissection

/-!
# Congruences Modulo Powers of $2$ for $t$-Colored Overpartitions

Octadic prefix-tail factorizations of the generating series
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n$, $2$-adic congruences modulo $2, 4, 8, 32$ across the
arithmetic progressions $8n + r$ ($1 \le r \le 7$), unconditional resolution of Saikia's
prime-parameter congruence family, global characterizations of $\overline{p}_{-t}(n)$ modulo $2$
and modulo $4$, and concrete sharpness witnesses.

## Main declarations

- `ColoredOverpartition.generatingSeries_eq_thetaOctadicPrefix_pow_mul_tail`,
  `ColoredOverpartition.generatingSeries_eq_thetaOctadicPrefix_pow_mul_expand_eight`,
  `ColoredOverpartition.hasOctadicWeights_generatingSeries_of_odd`,
  `ColoredOverpartition.hasOctadicWeights_generatingSeries_of_pos`,
  `ColoredOverpartition.exists_octadic_decomposition_generatingSeries_of_odd`,
  `ColoredOverpartition.exists_octadic_decomposition_generatingSeries_of_pos`: octadic prefix-tail
  factorizations and $8$-dissection weight bounds for `generatingSeries ℤ t`.
- `ColoredOverpartition.dvd_count_eight_mul_add_of_pos`,
  `ColoredOverpartition.dvd_count_eight_mul_add_of_odd`,
  `ColoredOverpartition.two_dvd_count_eight_mul_add_one_of_odd`,
  `ColoredOverpartition.four_dvd_count_eight_mul_add_two_of_odd`,
  `ColoredOverpartition.eight_dvd_count_eight_mul_add_three_of_odd`,
  `ColoredOverpartition.two_dvd_count_eight_mul_add_four_of_odd`,
  `ColoredOverpartition.eight_dvd_count_eight_mul_add_five_of_odd`,
  `ColoredOverpartition.eight_dvd_count_eight_mul_add_six_of_odd`,
  `ColoredOverpartition.thirty_two_dvd_count_eight_mul_add_seven_of_odd`: divisibility of
  $\overline{p}_{-t}(8n + r)$ by $[1, 2, 4, 8, 2, 8, 8, 32]$.
- `ColoredOverpartition.count_eight_mul_add_modEq_of_pos`,
  `ColoredOverpartition.count_eight_mul_add_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_one_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_two_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_three_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_four_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_five_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_six_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_seven_modEq_of_odd`,
  `ColoredOverpartition.saikia_prime_modEq`: seven-congruence octadic family for positive, odd, and
  prime color parameters $t$.
- `ColoredOverpartition.generatingSeries_zmod_two_eq_one`,
  `ColoredOverpartition.count_modEq_zero_two`,
  `ColoredOverpartition.even_count_of_pos`,
  `ColoredOverpartition.not_count_zero_modEq_zero_two`: global parity characterization
  $\overline{p}_{-t}(n) \equiv 0 \pmod{2}$ for $n \ge 1$ and $n = 0$ obstruction.
- `ColoredOverpartition.generatingSeries_zmod_four_of_odd`,
  `ColoredOverpartition.count_modEq_four_of_odd`,
  `ColoredOverpartition.count_zero_modEq_one_four`,
  `ColoredOverpartition.count_modEq_two_four_of_odd_of_isSquare`,
  `ColoredOverpartition.count_modEq_zero_four_of_odd_of_not_isSquare`: global modulo-$4$
  characterization of $\overline{p}_{-t}(n)$ for odd $t$.
- `ColoredOverpartition.not_count_two_one_modEq_two_four`,
  `ColoredOverpartition.not_four_dvd_count_three_one`,
  `ColoredOverpartition.not_eight_dvd_count_one_two`,
  `ColoredOverpartition.not_eight_dvd_count_five_two`,
  `ColoredOverpartition.not_sixteen_dvd_count_one_three`,
  `ColoredOverpartition.not_four_dvd_count_three_four`,
  `ColoredOverpartition.not_sixteen_dvd_count_one_five`,
  `ColoredOverpartition.not_sixteen_dvd_count_one_six`,
  `ColoredOverpartition.not_twice_octadicModulus_dvd_count_five`,
  `ColoredOverpartition.count_three_four_intended_domain_witness`: concrete sharpness and
  non-vacuity witnesses.

## Source correspondence

Formalizes the main congruence theorems and global characterizations of `arXiv:2307.01272v1`
(`main.tex`):

- Section 1 (`main.tex`, Conjecture 1.1 lines 111–122 and `\label{mainthm}` lines 127–139):
  `ColoredOverpartition.saikia_prime_modEq`,
  `ColoredOverpartition.count_eight_mul_add_modEq_of_odd`,
  `ColoredOverpartition.count_eight_mul_add_one_modEq_of_odd` through
  `ColoredOverpartition.count_eight_mul_add_seven_modEq_of_odd`,
  `ColoredOverpartition.dvd_count_eight_mul_add_of_odd`, and
  `ColoredOverpartition.count_eight_mul_add_modEq_of_pos`.
- Section 2 (`main.tex`, octadic prefix-tail splitting lines 208–215 and proof of `\label{mainthm}`
  lines 602–624): `ColoredOverpartition.generatingSeries_eq_thetaOctadicPrefix_pow_mul_tail`,
  `ColoredOverpartition.generatingSeries_eq_thetaOctadicPrefix_pow_mul_expand_eight`,
  `ColoredOverpartition.hasOctadicWeights_generatingSeries_of_odd`,
  `ColoredOverpartition.hasOctadicWeights_generatingSeries_of_pos`, and
  `ColoredOverpartition.exists_octadic_decomposition_generatingSeries_of_odd`.
- Section 3 (`main.tex`, `\label{characterization_mod2}` lines 648–667 and
  `\label{characterization_mod4}` lines 670–701):
  `ColoredOverpartition.generatingSeries_zmod_two_eq_one`,
  `ColoredOverpartition.count_modEq_zero_two`,
  `ColoredOverpartition.even_count_of_pos`,
  `ColoredOverpartition.not_count_zero_modEq_zero_two`,
  `ColoredOverpartition.generatingSeries_zmod_four_of_odd`,
  `ColoredOverpartition.count_modEq_four_of_odd`,
  `ColoredOverpartition.count_zero_modEq_one_four`,
  `ColoredOverpartition.count_modEq_two_four_of_odd_of_isSquare`, and
  `ColoredOverpartition.count_modEq_zero_four_of_odd_of_not_isSquare`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01272

namespace ColoredOverpartition

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Octadic Prefix–Tail Splitting and $8$-Dissection Weights of `generatingSeries` -/

/-- Octadic prefix-tail factorization of the `t`-colored overpartition generating series:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n =
\bigl(\varphi(X)\varphi(X^2)^2\varphi(X^4)^4\bigr)^t
\bigl(\prod_{j = 0}^{\infty} \varphi(X^{2^{j + 3}})^{2^{j + 3}}\bigr)^t$
in `PowerSeries.WithPiTopology` over any Hausdorff topological commutative ring `R`. -/
theorem generatingSeries_eq_thetaOctadicPrefix_pow_mul_tail (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (t : ℕ) :
    generatingSeries R t =
      thetaOctadicPrefix R ^ t *
        (∏' j : ℕ, PowerSeries.dyadicRamanujanPhiFactor R (j + 3)) ^ t := by
  rw [generatingSeries_eq_prod_range_pow_mul_tprod_add_pow R t 3,
    prod_range_three_dyadicRamanujanPhiFactor]

private theorem expand_congr_left {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (hp : p ≠ 0) (hq : q ≠ 0 := by omega) (f : R⟦X⟧) :
    PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst h; rfl

/-- Topology-free octadic prefix-tail factorization over any commutative ring `R`:
$\sum_{n \ge 0} \overline{p}_{-t}(n) X^n =
\bigl(\varphi(X)\varphi(X^2)^2\varphi(X^4)^4\bigr)^t \cdot
\bigl(\sum_{m \ge 0} \overline{p}_{-8t}(m) X^{8m}\bigr)$ in $R[\![X]\!]$. -/
theorem generatingSeries_eq_thetaOctadicPrefix_pow_mul_expand_eight (R : Type*) [CommRing R]
    (t : ℕ) :
    generatingSeries R t =
      thetaOctadicPrefix R ^ t *
        PowerSeries.expand 8 (NeZero.ne 8) (generatingSeries R (8 * t)) := by
  rw [generatingSeries_eq_prod_range_pow_mul_expand R t 3,
    prod_range_three_dyadicRamanujanPhiFactor, show 2 ^ 3 * t = 8 * t by omega,
    expand_congr_left (show 2 ^ 3 = 8 from rfl)]

/-- For every odd natural number `t`, the integer generating series `generatingSeries ℤ t`
satisfies `HasOctadicWeights octadicModulus`. -/
theorem hasOctadicWeights_generatingSeries_of_odd {t : ℕ} (ht : Odd t) :
    HasOctadicWeights octadicModulus (generatingSeries ℤ t) := by
  rw [generatingSeries_eq_thetaOctadicPrefix_pow_mul_expand_eight ℤ t]
  exact (hasOctadicWeights_thetaOctadicPrefix_pow_of_odd ht).mul_expand_eight _

/-- For every integer `t ≥ 1`, the integer generating series `generatingSeries ℤ t` satisfies
`HasOctadicWeights octadicModulus`. -/
theorem hasOctadicWeights_generatingSeries_of_pos {t : ℕ} (ht : 1 ≤ t) :
    HasOctadicWeights octadicModulus (generatingSeries ℤ t) := by
  rw [generatingSeries_eq_thetaOctadicPrefix_pow_mul_expand_eight ℤ t]
  exact (hasOctadicWeights_thetaOctadicPrefix_pow_of_pos ht).mul_expand_eight _

/-- For every integer `t ≥ 1`, `generatingSeries ℤ t` admits an $8$-dissection
$\sum_{j = 0}^{7} a_j X^j G_j(X^8)$ over $\mathbb{Z}[\![X]\!]$ whose scalar factors $a_1, \dots,
a_7$ satisfy the congruences modulo $2, 4, 8, 2, 8, 8, 32$. -/
theorem exists_octadic_decomposition_generatingSeries_of_pos {t : ℕ} (ht : 1 ≤ t) :
    ∃ (a : Fin 8 → ℤ) (G : Fin 8 → ℤ⟦X⟧),
      generatingSeries ℤ t =
        ∑ j : Fin 8,
          PowerSeries.C (a j) * PowerSeries.X ^ (j : ℕ) *
            PowerSeries.expand 8 (NeZero.ne 8) (G j) ∧
      a 1 ≡ 0 [ZMOD 2] ∧
      a 2 ≡ 0 [ZMOD 4] ∧
      a 3 ≡ 0 [ZMOD 8] ∧
      a 4 ≡ 0 [ZMOD 2] ∧
      a 5 ≡ 0 [ZMOD 8] ∧
      a 6 ≡ 0 [ZMOD 8] ∧
      a 7 ≡ 0 [ZMOD 32] :=
  ⟨fun j ↦ (octadicModulus j : ℤ), octadicNormalizedDissect (generatingSeries ℤ t),
    (hasOctadicWeights_generatingSeries_of_pos
      ht).eq_sum_octadicModulus_mul_octadicNormalizedDissect,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- For every odd natural number `t`, `generatingSeries ℤ t` admits an $8$-dissection
$\sum_{j = 0}^{7} a_j X^j G_j(X^8)$ over $\mathbb{Z}[\![X]\!]$ whose scalar factors $a_1, \dots,
a_7$ satisfy the congruences modulo $2, 4, 8, 2, 8, 8, 32$. -/
theorem exists_octadic_decomposition_generatingSeries_of_odd {t : ℕ} (ht : Odd t) :
    ∃ (a : Fin 8 → ℤ) (G : Fin 8 → ℤ⟦X⟧),
      generatingSeries ℤ t =
        ∑ j : Fin 8,
          PowerSeries.C (a j) * PowerSeries.X ^ (j : ℕ) *
            PowerSeries.expand 8 (NeZero.ne 8) (G j) ∧
      a 1 ≡ 0 [ZMOD 2] ∧
      a 2 ≡ 0 [ZMOD 4] ∧
      a 3 ≡ 0 [ZMOD 8] ∧
      a 4 ≡ 0 [ZMOD 2] ∧
      a 5 ≡ 0 [ZMOD 8] ∧
      a 6 ≡ 0 [ZMOD 8] ∧
      a 7 ≡ 0 [ZMOD 32] :=
  exists_octadic_decomposition_generatingSeries_of_pos ht.pos

/-! ### Octadic Congruences for $\overline{p}_{-t}(8n + r)$ and Saikia's Prime-Parameter Family -/

/-- For every integer `t ≥ 1`, residue index `j : Fin 8`, and `n : ℕ`, `octadicModulus j` divides
$\overline{p}_{-t}(8n + j)$. -/
theorem dvd_count_eight_mul_add_of_pos {t : ℕ} (ht : 1 ≤ t) (j : Fin 8) (n : ℕ) :
    octadicModulus j ∣ count t (8 * n + j.1) := by
  have hdvd := (hasOctadicWeights_iff_dvd_coeff_dissect_eight octadicModulus
    (generatingSeries ℤ t)).mp (hasOctadicWeights_generatingSeries_of_pos ht) j n
  rw [PowerSeries.coeff_dissect, coeff_generatingSeries] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- For every odd natural number `t`, residue index `j : Fin 8`, and `n : ℕ`, `octadicModulus j`
divides $\overline{p}_{-t}(8n + j)$. -/
theorem dvd_count_eight_mul_add_of_odd {t : ℕ} (ht : Odd t) (j : Fin 8) (n : ℕ) :
    octadicModulus j ∣ count t (8 * n + j.1) := by
  have hdvd := (hasOctadicWeights_iff_dvd_coeff_dissect_eight octadicModulus
    (generatingSeries ℤ t)).mp (hasOctadicWeights_generatingSeries_of_odd ht) j n
  rw [PowerSeries.coeff_dissect, coeff_generatingSeries] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- For every odd natural number `t` and `n : ℕ`, $2 \mid \overline{p}_{-t}(8n + 1)$. -/
theorem two_dvd_count_eight_mul_add_one_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    2 ∣ count t (8 * n + 1) :=
  dvd_count_eight_mul_add_of_odd ht 1 n

/-- For every odd natural number `t` and `n : ℕ`, $4 \mid \overline{p}_{-t}(8n + 2)$. -/
theorem four_dvd_count_eight_mul_add_two_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    4 ∣ count t (8 * n + 2) :=
  dvd_count_eight_mul_add_of_odd ht 2 n

/-- For every odd natural number `t` and `n : ℕ`, $8 \mid \overline{p}_{-t}(8n + 3)$. -/
theorem eight_dvd_count_eight_mul_add_three_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    8 ∣ count t (8 * n + 3) :=
  dvd_count_eight_mul_add_of_odd ht 3 n

/-- For every odd natural number `t` and `n : ℕ`, $2 \mid \overline{p}_{-t}(8n + 4)$. -/
theorem two_dvd_count_eight_mul_add_four_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    2 ∣ count t (8 * n + 4) :=
  dvd_count_eight_mul_add_of_odd ht 4 n

/-- For every odd natural number `t` and `n : ℕ`, $8 \mid \overline{p}_{-t}(8n + 5)$. -/
theorem eight_dvd_count_eight_mul_add_five_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    8 ∣ count t (8 * n + 5) :=
  dvd_count_eight_mul_add_of_odd ht 5 n

/-- For every odd natural number `t` and `n : ℕ`, $8 \mid \overline{p}_{-t}(8n + 6)$. -/
theorem eight_dvd_count_eight_mul_add_six_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    8 ∣ count t (8 * n + 6) :=
  dvd_count_eight_mul_add_of_odd ht 6 n

/-- For every odd natural number `t` and `n : ℕ`, $32 \mid \overline{p}_{-t}(8n + 7)$. -/
theorem thirty_two_dvd_count_eight_mul_add_seven_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    32 ∣ count t (8 * n + 7) :=
  dvd_count_eight_mul_add_of_odd ht 7 n

/-- Unified seven-congruence octadic family for every integer `t ≥ 1` and `n : ℕ`:
$\overline{p}_{-t}(8n + r)$ is congruent to $0$ modulo $2, 4, 8, 2, 8, 8, 32$ for
$r = 1, 2, 3, 4, 5, 6, 7$, respectively. -/
theorem count_eight_mul_add_modEq_of_pos {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    count t (8 * n + 1) ≡ 0 [MOD 2] ∧
    count t (8 * n + 2) ≡ 0 [MOD 4] ∧
    count t (8 * n + 3) ≡ 0 [MOD 8] ∧
    count t (8 * n + 4) ≡ 0 [MOD 2] ∧
    count t (8 * n + 5) ≡ 0 [MOD 8] ∧
    count t (8 * n + 6) ≡ 0 [MOD 8] ∧
    count t (8 * n + 7) ≡ 0 [MOD 32] :=
  ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 1 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 2 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 3 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 4 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 5 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 6 n),
    Nat.modEq_zero_iff_dvd.mpr (dvd_count_eight_mul_add_of_pos ht 7 n)⟩

/-- Sellers's octadic congruence family for odd color parameters: for every odd natural number `t`
and every `n : ℕ`, $\overline{p}_{-t}(8n + r)$ is congruent to $0$ modulo $2, 4, 8, 2, 8, 8, 32$
for $r = 1, 2, 3, 4, 5, 6, 7$, respectively. -/
theorem count_eight_mul_add_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 1) ≡ 0 [MOD 2] ∧
    count t (8 * n + 2) ≡ 0 [MOD 4] ∧
    count t (8 * n + 3) ≡ 0 [MOD 8] ∧
    count t (8 * n + 4) ≡ 0 [MOD 2] ∧
    count t (8 * n + 5) ≡ 0 [MOD 8] ∧
    count t (8 * n + 6) ≡ 0 [MOD 8] ∧
    count t (8 * n + 7) ≡ 0 [MOD 32] :=
  ⟨Nat.modEq_zero_iff_dvd.mpr (two_dvd_count_eight_mul_add_one_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (four_dvd_count_eight_mul_add_two_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (eight_dvd_count_eight_mul_add_three_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (two_dvd_count_eight_mul_add_four_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (eight_dvd_count_eight_mul_add_five_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (eight_dvd_count_eight_mul_add_six_of_odd ht n),
    Nat.modEq_zero_iff_dvd.mpr (thirty_two_dvd_count_eight_mul_add_seven_of_odd ht n)⟩

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 1) \equiv 0 \pmod{2}$. -/
theorem count_eight_mul_add_one_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 1) ≡ 0 [MOD 2] :=
  (count_eight_mul_add_modEq_of_odd ht n).1

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 2) \equiv 0 \pmod{4}$. -/
theorem count_eight_mul_add_two_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 2) ≡ 0 [MOD 4] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.1

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 3) \equiv 0 \pmod{8}$. -/
theorem count_eight_mul_add_three_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 3) ≡ 0 [MOD 8] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.2.1

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 4) \equiv 0 \pmod{2}$. -/
theorem count_eight_mul_add_four_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 4) ≡ 0 [MOD 2] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.2.2.1

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 5) \equiv 0 \pmod{8}$. -/
theorem count_eight_mul_add_five_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 5) ≡ 0 [MOD 8] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.2.2.2.1

/-- For every odd natural number `t` and `n : ℕ`, $\overline{p}_{-t}(8n + 6) \equiv 0 \pmod{8}$. -/
theorem count_eight_mul_add_six_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 6) ≡ 0 [MOD 8] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.2.2.2.2.1

/-- For every odd natural number `t` and `n : ℕ`,
$\overline{p}_{-t}(8n + 7) \equiv 0 \pmod{32}$. -/
theorem count_eight_mul_add_seven_modEq_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t (8 * n + 7) ≡ 0 [MOD 32] :=
  (count_eight_mul_add_modEq_of_odd ht n).2.2.2.2.2.2

/-- Saikia's prime-parameter octadic congruences: for every prime number `t` (including `t = 2` and
all odd primes) and every `n : ℕ`, $\overline{p}_{-t}(8n + r)$ is congruent to $0$ modulo
$2, 4, 8, 2, 8, 8, 32$ for $r = 1, 2, 3, 4, 5, 6, 7$, respectively. -/
theorem saikia_prime_modEq {t : ℕ} (ht : Nat.Prime t) (n : ℕ) :
    count t (8 * n + 1) ≡ 0 [MOD 2] ∧
    count t (8 * n + 2) ≡ 0 [MOD 4] ∧
    count t (8 * n + 3) ≡ 0 [MOD 8] ∧
    count t (8 * n + 4) ≡ 0 [MOD 2] ∧
    count t (8 * n + 5) ≡ 0 [MOD 8] ∧
    count t (8 * n + 6) ≡ 0 [MOD 8] ∧
    count t (8 * n + 7) ≡ 0 [MOD 32] :=
  count_eight_mul_add_modEq_of_pos ht.one_lt.le n

/-! ### Global Characterizations Modulo $2$ and Modulo $4$ -/

private theorem ramanujanPhi_zmod_two : PowerSeries.ramanujanPhi (ZMod 2) = 1 := by
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries, h2, zero_mul, add_zero]

private theorem dyadicRamanujanPhiFactor_zmod_two (i : ℕ) :
    PowerSeries.dyadicRamanujanPhiFactor (ZMod 2) i = 1 := by
  induction i with
  | zero => rw [PowerSeries.dyadicRamanujanPhiFactor_zero, ramanujanPhi_zmod_two]
  | succ i ih => rw [PowerSeries.dyadicRamanujanPhiFactor_succ, ih, map_one, one_pow]

/-- Over `ZMod 2`, the generating series $\sum_{n \ge 0} \overline{p}_{-t}(n) X^n$ collapses to the
constant series `1` for every `t : ℕ`. -/
theorem generatingSeries_zmod_two_eq_one (t : ℕ) :
    generatingSeries (ZMod 2) t = 1 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  rw [generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow (ZMod 2) t]
  simp only [dyadicRamanujanPhiFactor_zmod_two, tprod_one, one_pow]

/-- Global parity congruence: for every `t : ℕ` and every `n ≥ 1`,
$\overline{p}_{-t}(n) \equiv 0 \pmod{2}$. -/
theorem count_modEq_zero_two (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    count t n ≡ 0 [MOD 2] := by
  have h := congrArg (PowerSeries.coeff n) (generatingSeries_zmod_two_eq_one t)
  rw [coeff_generatingSeries, PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0)] at h
  exact (ZMod.natCast_eq_natCast_iff (count t n) 0 2).mp (by simpa using h)

/-- Global parity of positive-index colored overpartition counts: for every `t : ℕ` and `0 < n`,
$\overline{p}_{-t}(n)$ is even. -/
theorem even_count_of_pos (t : ℕ) {n : ℕ} (hn : 0 < n) :
    Even (count t n) :=
  even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp (count_modEq_zero_two t hn))

/-- Sharpness of `1 ≤ n` in `count_modEq_zero_two`: for every `t : ℕ`,
$\overline{p}_{-t}(0) = 1 \not\equiv 0 \pmod{2}$. -/
theorem not_count_zero_modEq_zero_two (t : ℕ) :
    ¬ count t 0 ≡ 0 [MOD 2] := by
  rw [count_zero]
  decide

private theorem one_add_two_mul_sq_zmod_four (g : (ZMod 4)⟦X⟧) :
    (1 + 2 * g) ^ 2 = 1 := by
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 4, show (4 : ZMod 4) = 0 by decide, map_zero]
  calc (1 + 2 * g) ^ 2
      = 1 + (4 : (ZMod 4)⟦X⟧) * (g + g ^ 2) := by ring
    _ = 1 := by rw [h4, zero_mul, add_zero]

private theorem dyadicRamanujanPhiFactor_succ_zmod_four (j : ℕ) :
    PowerSeries.dyadicRamanujanPhiFactor (ZMod 4) (j + 1) = 1 := by
  induction j with
  | zero =>
    rw [PowerSeries.dyadicRamanujanPhiFactor_succ, PowerSeries.dyadicRamanujanPhiFactor_zero,
      PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries, map_add, map_one, map_mul,
      map_ofNat]
    exact one_add_two_mul_sq_zmod_four _
  | succ j ih =>
    rw [PowerSeries.dyadicRamanujanPhiFactor_succ, ih, map_one, one_pow]

/-- Over `ZMod 4`, for every odd natural number `t`, the generating series of `t`-colored
overpartitions reduces to $1 + 2 \sum_{k \ge 1} X^{k^2}$. -/
theorem generatingSeries_zmod_four_of_odd {t : ℕ} (ht : Odd t) :
    generatingSeries (ZMod 4) t = 1 + 2 * PowerSeries.positiveSquareSeries (ZMod 4) := by
  let : TopologicalSpace (ZMod 4) := ⊥
  have : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  have htprod : (∏' i : ℕ, PowerSeries.dyadicRamanujanPhiFactor (ZMod 4) i) =
      1 + 2 * PowerSeries.positiveSquareSeries (ZMod 4) := by
    rw [PowerSeries.tprod_dyadicRamanujanPhiFactor_eq_prod_range_mul (ZMod 4) 1,
      Finset.prod_range_one, PowerSeries.dyadicRamanujanPhiFactor_zero,
      PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries]
    simp only [dyadicRamanujanPhiFactor_succ_zmod_four, tprod_one, mul_one]
  obtain ⟨k, rfl⟩ := ht
  rw [generatingSeries_eq_tprod_dyadicRamanujanPhiFactor_pow (ZMod 4), htprod, pow_add, pow_mul,
    pow_one, one_add_two_mul_sq_zmod_four, one_pow, one_mul]

/-- Global characterization of $\overline{p}_{-t}(n)$ modulo $4$ for odd `t`:
$\overline{p}_{-t}(0) \equiv 1 \pmod{4}$, $\overline{p}_{-t}(n) \equiv 2 \pmod{4}$ when $n$ is a
positive square, and $\overline{p}_{-t}(n) \equiv 0 \pmod{4}$ otherwise. -/
theorem count_modEq_four_of_odd {t : ℕ} (ht : Odd t) (n : ℕ) :
    count t n ≡ (if n = 0 then 1 else if IsSquare n then 2 else 0) [MOD 4] := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left rfl, count_zero]
  · have h := congrArg (PowerSeries.coeff n) (generatingSeries_zmod_four_of_odd ht)
    rw [coeff_generatingSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul] at h
    simp only [hn0, ↓reduceIte, zero_add] at h ⊢
    by_cases hsq : IsSquare n
    · simp only [hsq, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hsq
      have hm : m ≠ 0 := fun hm0 ↦ hn0 (by simp [hm0])
      rw [← sq, PowerSeries.coeff_positiveSquareSeries_sq (ZMod 4) hm, mul_one] at h
      exact (ZMod.natCast_eq_natCast_iff _ 2 4).mp (by simpa [sq] using h)
    · simp only [hsq, ↓reduceIte]
      rw [PowerSeries.coeff_positiveSquareSeries_eq_zero (ZMod 4) hsq, mul_zero] at h
      exact (ZMod.natCast_eq_natCast_iff (count t n) 0 4).mp (by simpa using h)

/-- Constant-term branch modulo `4`: for every `t : ℕ`, $\overline{p}_{-t}(0) \equiv 1 \pmod{4}$.
-/
theorem count_zero_modEq_one_four (t : ℕ) :
    count t 0 ≡ 1 [MOD 4] := by
  rw [count_zero]

/-- Positive-square branch modulo `4`: for every odd `t` and every positive square `n`,
$\overline{p}_{-t}(n) \equiv 2 \pmod{4}$. -/
theorem count_modEq_two_four_of_odd_of_isSquare {t : ℕ} (ht : Odd t) {n : ℕ} (hn : 0 < n)
    (hsq : IsSquare n) :
    count t n ≡ 2 [MOD 4] := by
  have h := count_modEq_four_of_odd ht n
  rwa [ite_eq_right (Nat.ne_of_gt hn), ite_eq_left hsq] at h

/-- Non-square branch modulo `4`: for every odd `t` and every nonzero non-square `n`,
$\overline{p}_{-t}(n) \equiv 0 \pmod{4}$. -/
theorem count_modEq_zero_four_of_odd_of_not_isSquare {t : ℕ} (ht : Odd t) {n : ℕ} (hn : n ≠ 0)
    (hsq : ¬ IsSquare n) :
    count t n ≡ 0 [MOD 4] := by
  have h := count_modEq_four_of_odd ht n
  rwa [ite_eq_right hn, ite_eq_right hsq] at h

/-! ### Concrete Sharpness and Intended-Domain Non-Vacuity Witnesses -/

/-- Sharpness of the `Odd t` hypothesis in `count_modEq_two_four_of_odd_of_isSquare`: at the even
parameter `t = 2` and the positive square `n = 1`, $\overline{p}_{-2}(1) = 4 \not\equiv 2
\pmod{4}$. -/
theorem not_count_two_one_modEq_two_four :
    ¬ count 2 1 ≡ 2 [MOD 4] := by
  rw [count_two_one]
  decide

/-- Sharpness of modulus `2` on `8n + 1`: at the odd prime `t = 3` and `n = 0`,
$\overline{p}_{-3}(1) = 6$ is not divisible by `4`. -/
theorem not_four_dvd_count_three_one :
    ¬ 4 ∣ count 3 1 := by
  rw [count_three_one]
  decide

/-- Sharpness of modulus `4` on `8n + 2`: at odd `t = 1` and `n = 0`,
$\overline{p}_{-1}(2) = 4$ is not divisible by `8`. -/
theorem not_eight_dvd_count_one_two :
    ¬ 8 ∣ count 1 2 := by
  rw [count_one, Nat.Partition.overpartitionCount_two]
  decide

private theorem count_four_vals :
    count 4 1 = 8 ∧ count 4 2 = 40 ∧ count 4 3 = 160 ∧ count 4 4 = 552 ∧
      count 4 5 = 1712 ∧ count 4 6 = 4896 := by
  simp only [count_succ_range 3, Finset.sum_range_succ, Finset.sum_range_zero, tsub_zero,
    Nat.reduceSub, count_zero, count_three_one, count_three_two, count_three_three,
    count_three_four, count_three_five, count_three_six, Nat.Partition.overpartitionCount_zero,
    Nat.Partition.overpartitionCount_one, Nat.Partition.overpartitionCount_two,
    Nat.Partition.overpartitionCount_three, overpartitionCount_four, overpartitionCount_five,
    overpartitionCount_six]
  decide

private theorem count_five_vals :
    count 5 1 = 10 ∧ count 5 2 = 60 ∧ count 5 3 = 280 ∧ count 5 5 = 3912 ∧ count 5 6 = 12600 := by
  rcases count_four_vals with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [count_succ_range 4, Finset.sum_range_succ, Finset.sum_range_zero, tsub_zero,
    Nat.reduceSub, count_zero, h1, h2, h3, h4, h5, h6, Nat.Partition.overpartitionCount_zero,
    Nat.Partition.overpartitionCount_one, Nat.Partition.overpartitionCount_two,
    Nat.Partition.overpartitionCount_three, overpartitionCount_four, overpartitionCount_five,
    overpartitionCount_six]
  decide

/-- Sharpness of modulus `4` on `8n + 2` at an odd prime parameter: for `t = 5` and `n = 0`,
$\overline{p}_{-5}(2) = 60$ is not divisible by `8`. -/
theorem not_eight_dvd_count_five_two :
    ¬ 8 ∣ count 5 2 := by
  rw [count_five_vals.2.1]
  decide

/-- Sharpness of modulus `8` on `8n + 3`: at odd `t = 1` and `n = 0`,
$\overline{p}_{-1}(3) = 8$ is not divisible by `16`. -/
theorem not_sixteen_dvd_count_one_three :
    ¬ 16 ∣ count 1 3 := by
  rw [count_one, Nat.Partition.overpartitionCount_three]
  decide

/-- Sharpness of modulus `2` on `8n + 4`: at the odd prime `t = 3` and `n = 0`,
$\overline{p}_{-3}(4) = 234$ is not divisible by `4`. -/
theorem not_four_dvd_count_three_four :
    ¬ 4 ∣ count 3 4 := by
  rw [count_three_four]
  decide

/-- Sharpness of modulus `8` on `8n + 5`: at odd `t = 1` and `n = 0`,
$\overline{p}_{-1}(5) = 24$ is not divisible by `16`. -/
theorem not_sixteen_dvd_count_one_five :
    ¬ 16 ∣ count 1 5 := by
  rw [count_one, overpartitionCount_five]
  decide

/-- Sharpness of modulus `8` on `8n + 6`: at odd `t = 1` and `n = 0`,
$\overline{p}_{-1}(6) = 40$ is not divisible by `16`. -/
theorem not_sixteen_dvd_count_one_six :
    ¬ 16 ∣ count 1 6 := by
  rw [count_one, overpartitionCount_six]
  decide

/-- Simultaneous sharpness of the six moduli `2, 4, 8, 2, 8, 8` on residue classes
`r = 1, 2, 3, 4, 5, 6` at the single odd prime `t = 5` and `n = 0`. -/
theorem not_twice_octadicModulus_dvd_count_five :
    Odd 5 ∧ Nat.Prime 5 ∧
    ¬ 4 ∣ count 5 1 ∧
    ¬ 8 ∣ count 5 2 ∧
    ¬ 16 ∣ count 5 3 ∧
    ¬ 4 ∣ count 5 4 ∧
    ¬ 16 ∣ count 5 5 ∧
    ¬ 16 ∣ count 5 6 := by
  rcases count_five_vals with ⟨h1, h2, h3, h5, h6⟩
  have h4mod : count 5 4 ≡ 2 [MOD 4] :=
    count_modEq_two_four_of_odd_of_isSquare (by decide) (by decide) ⟨2, rfl⟩
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · intro hdvd
    have h0 : count 5 4 ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr hdvd
    exact absurd (h4mod.symm.trans h0) (by decide)
  · rw [h5]; decide
  · rw [h6]; decide

/-- Intended-domain non-vacuity and sharpness witness at the odd prime `t = 3` and positive square
`n = 4`: `3` is an odd prime, $\overline{p}_{-3}(4) = 234 > 0$, $4 \nmid \overline{p}_{-3}(4)$, and
$\overline{p}_{-3}(4) \equiv 2 \pmod{4}$. -/
theorem count_three_four_intended_domain_witness :
    Odd 3 ∧ Nat.Prime 3 ∧ 0 < count 3 4 ∧ ¬ 4 ∣ count 3 4 ∧ count 3 4 ≡ 2 [MOD 4] := by
  refine ⟨by decide, by decide, ?_, not_four_dvd_count_three_four,
    count_modEq_two_four_of_odd_of_isSquare (by decide) (by decide) ⟨2, rfl⟩⟩
  rw [count_three_four]
  decide

end ColoredOverpartition

end Papers.arxiv_2307_01272
