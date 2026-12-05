module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Hiroto Sekido, Kiyoto Yoshino,
   "Regular graphs to induce even periodic Grover walks", arXiv:2307.13227,
   https://arxiv.org/abs/2307.13227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.CosineOrbits

/-!
# Cyclotomic Galois Orbits and Power Sums for Even-Periodic Grover Walks

Formalizes the cyclotomic field, Galois orbit, power-sum, and divisor/totient infrastructure
used in the classification of $2l$-periodic regular graphs ($l$ odd). Builds directly on
`PaperLib.NumberTheory.Cyclotomic.CosineOrbits` without duplicating Layer 3 Galois orbit,
Ramanujan sum, or cyclotomic cosine machinery.

## Main declarations

- **Finite complex power sums** (`Complex`):
  - `Complex.finsetPowSum`, `Complex.finsetPowSum_def`, `Complex.finsetPowSum_empty`,
    `Complex.finsetPowSum_singleton`, `Complex.finsetPowSum_one`.
  - `Complex.finsetSum`, `Complex.finsetSum_def`, `Complex.finsetSum_empty`,
    `Complex.finsetSum_singleton`, `Complex.finsetSum_eq_sum`.
- **Galois conjugacy and automorphism enumeration** (`Complex`):
  - `Complex.exists_cyclotomicAut_eq_iff_minpoly_eq`,
    `Complex.cyclotomicGal_eq_range_cyclotomicSubfieldAut`.
- **Divisor reduction, $2$-to-$1$ real projection, and orbit sums** (`Complex`):
  - `Complex.cyclotomicGalOrbit_dvd_eq`,
    `Complex.re_eq_add_inv_div_two_of_mem_cyclotomicGalOrbit_zeta`,
    `Complex.card_filter_cyclotomicGalOrbit_zeta_re_eq_two`,
    `Complex.card_cyclotomicGalOrbit_cos_dvd_eq_totient_div_two`,
    `Complex.card_cyclotomicGalOrbit_cos_dvd_nat`.
  - `Complex.finsetSum_cyclotomicGalOrbit_zeta`,
    `Complex.finsetSum_cyclotomicGalOrbit_zeta_sq_of_odd`,
    `Complex.finsetSum_cyclotomicGalOrbit_zeta_sq_of_even`,
    `Complex.finsetPowSum_cyclotomicGalOrbit_zeta_zpow_neg`,
    `Complex.finsetPowSum_cyclotomicGalOrbit_cos_two_mul_of_odd`.
- **Positive divisor sets, disjointness, and Galois cosine partition** (`Nat`, `Complex`):
  - `Nat.posDivisors`, `Nat.posDivisors_def`, `Nat.mem_posDivisors_iff`,
    `Nat.map_divisors_eq_posDivisors` (using Mathlib's `Nat.totient_two_mul_of_odd`).
  - `Nat.divisors_two_mul_of_odd`, `Nat.disjoint_divisors_two_mul_image`,
    `Nat.two_le_totient_of_three_le`, `Nat.four_le_totient_of_odd_five_le`.
  - `Complex.disjoint_cyclotomicGalOrbit_zeta_pow_of_mem_posDivisors`,
    `Complex.disjoint_cyclotomicGalOrbit_cos_of_mem_posDivisors`,
    `Complex.cyclotomicCos_mem_cyclotomicGalOrbit_gcd`, `Complex.cyclotomicGalOrbit_cos_self`,
    `Complex.cyclotomicGalOrbit_cos_two_mul_half`,
    `Complex.mem_real_of_mem_cyclotomicGalOrbit_cos`,
    `Complex.card_image_re_cyclotomicGalOrbit_cos_dvd`,
    `Complex.real_sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd`,
    `Complex.real_sum_sq_cyclotomicGalOrbit_cos_of_odd`.

## Source correspondence

Corresponds to `main.tex`:
- Definition 2.4 (lines 267–274): `Complex.finsetPowSum`, `Complex.finsetSum` and API.
- Lemma 4.1 (lines 410–416) & Galois group description (line 429):
  `Complex.exists_cyclotomicAut_eq_iff_minpoly_eq`,
  `Complex.cyclotomicGal_eq_range_cyclotomicSubfieldAut`.
- Lemma 4.2 (lines 462–474): `Complex.cyclotomicGalOrbit_dvd_eq`.
- Equation (3) (lines 489–492): Mathlib's `Nat.totient_two_mul_of_odd`.
- Lemma 4.3 (lines 494–507):
  `Complex.re_eq_add_inv_div_two_of_mem_cyclotomicGalOrbit_zeta`,
  `Complex.card_filter_cyclotomicGalOrbit_zeta_re_eq_two`,
  `Complex.card_cyclotomicGalOrbit_cos_dvd_eq_totient_div_two`,
  `Complex.card_cyclotomicGalOrbit_cos_dvd_nat`.
- Definition 4.4 ($D(n)$, lines 549–554) & Lemma 4.5 (lines 557–560):
  `Nat.posDivisors`, `Complex.disjoint_cyclotomicGalOrbit_zeta_pow_of_mem_posDivisors`,
  `Complex.disjoint_cyclotomicGalOrbit_cos_of_mem_posDivisors`.
- Lemma 4.6 (lines 581–586): `Complex.finsetSum_cyclotomicGalOrbit_zeta`.
- Lemma 4.7 (lines 591–601):
  `Complex.finsetSum_cyclotomicGalOrbit_zeta_sq_of_odd`,
  `Complex.finsetSum_cyclotomicGalOrbit_zeta_sq_of_even`.
- Lemma 4.8 (lines 621–626): `Complex.finsetPowSum_cyclotomicGalOrbit_zeta_zpow_neg`.
- Corollary 4.9 (lines 635–640):
  `Complex.finsetPowSum_cyclotomicGalOrbit_cos_two_mul_of_odd`.
-/

@[expose] public section

open scoped Finset Real ArithmeticFunction.Moebius

namespace Papers.arxiv_2307_13227

namespace Nat

open _root_.Nat

/-- The finite set of positive divisors of $n$ viewed in $\mathbb{Z}$. -/
def posDivisors (n : ℕ) : Finset ℤ :=
  n.divisors.map Nat.castEmbedding

/-- Definitional unfolding of `Nat.posDivisors`. -/
lemma posDivisors_def (n : ℕ) : posDivisors n = n.divisors.map Nat.castEmbedding := rfl

/-- Characterization of `Nat.posDivisors` as the map of `n.divisors` into $\mathbb{Z}$. -/
lemma map_divisors_eq_posDivisors (n : ℕ) :
    n.divisors.map Nat.castEmbedding = posDivisors n := rfl

/-- For $n > 0$, an integer $m$ lies in `Nat.posDivisors n` iff $0 < m$ and
$m \mid (n : \mathbb{Z})$. -/
@[simp, grind =]
theorem mem_posDivisors_iff {n : ℕ} (hn : 0 < n) (m : ℤ) :
    m ∈ posDivisors n ↔ 0 < m ∧ m ∣ (n : ℤ) := by
  rw [posDivisors_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    exact ⟨Nat.cast_pos.mpr hd_pos, Int.ofNat_dvd.mpr (Nat.dvd_of_mem_divisors hd)⟩
  · rintro ⟨hm_pos, hm_dvd⟩
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
    refine ⟨d, Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp hm_dvd, hn.ne'⟩, rfl⟩

/-- For an odd natural number $l$, the divisors of $2l$ decompose as the divisors of $l$ together
with their doubles $2d$. -/
theorem divisors_two_mul_of_odd {l : ℕ} (hl : Odd l) :
    (2 * l).divisors = l.divisors ∪ l.divisors.image (2 * ·) := by
  have hl0 : l ≠ 0 := hl.pos.ne'
  have h2l0 : 2 * l ≠ 0 := by omega
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  refine ⟨fun ⟨hd, _⟩ ↦ ?_, ?_⟩
  · by_cases hd2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := hd2
      refine Or.inr ⟨k, ⟨(Nat.mul_dvd_mul_iff_left two_pos).mp hd, hl0⟩, rfl⟩
    · have hcop : d.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd2 |>.symm
      exact Or.inl ⟨hcop.dvd_of_dvd_mul_left hd, hl0⟩
  · rintro (⟨hd, -⟩ | ⟨k, ⟨hk, -⟩, rfl⟩)
    · exact ⟨hd.trans (dvd_mul_left l 2), h2l0⟩
    · exact ⟨Nat.mul_dvd_mul_left 2 hk, h2l0⟩

/-- For an odd natural number $l$, `l.divisors` and `l.divisors.image (2 * ·)` are disjoint. -/
theorem disjoint_divisors_two_mul_image {l : ℕ} (hl : Odd l) :
    Disjoint l.divisors (l.divisors.image (2 * ·)) := by
  refine Finset.disjoint_left.mpr fun d hd1 hd2 ↦ ?_
  rw [Finset.mem_image] at hd2
  obtain ⟨k, -, rfl⟩ := hd2
  have h2l : 2 ∣ l := (dvd_mul_right 2 k).trans (Nat.dvd_of_mem_divisors hd1)
  exact (Nat.not_even_iff_odd.mpr hl) (even_iff_two_dvd.mpr h2l)

/-- For $q \ge 3$, Euler's totient satisfies $2 \le \varphi(q)$. -/
theorem two_le_totient_of_three_le {q : ℕ} (hq : 3 ≤ q) : 2 ≤ q.totient := by
  have heven := Nat.totient_even (by omega : 2 < q)
  have hpos := Nat.totient_pos.mpr (by omega : 0 < q)
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven
  omega

/-- For odd $q \ge 5$, Euler's totient satisfies $4 \le \varphi(q)$. -/
theorem four_le_totient_of_odd_five_le {q : ℕ} (hodd : Odd q) (hq : 5 ≤ q) :
    4 ≤ q.totient := by
  have hq0 : q ≠ 0 := by omega
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  by_cases hm : ordCompl[3] q = 1
  · have hpow : q = 3 ^ (q.factorization 3) := by
      have h := Nat.ordProj_mul_ordCompl_eq_self q 3
      rw [hm, mul_one] at h
      exact h.symm
    set k := q.factorization 3
    have hk : 2 ≤ k := by
      by_contra hklt
      have hk_le : k ≤ 1 := by omega
      have hpow_le : 3 ^ k ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hk_le
      omega
    have htot : q.totient = 3 ^ (k - 1) * (3 - 1) := by
      rw [hpow, Nat.totient_prime_pow Nat.prime_three (by omega)]
    have hpow3 : 3 ≤ 3 ^ (k - 1) := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · set m := ordCompl[3] q
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm
    have hpq : p ∣ q := (Nat.minFac_dvd m).trans (Nat.ordCompl_dvd q 3)
    have hp2 : p ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hpq))
    have hp3 : p ≠ 3 := fun h3 ↦ by
      have hpm : p ∣ m := Nat.minFac_dvd m
      rw [h3] at hpm
      exact Nat.not_dvd_ordCompl Nat.prime_three hq0 hpm
    have hp4 : p ≠ 4 := fun h4 ↦ by
      rw [h4] at hp
      exact absurd hp (by decide)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hdvd_tot : p - 1 ∣ q.totient := by
      rw [← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd hpq
    exact (by omega : 4 ≤ p - 1).trans (Nat.le_of_dvd htot_pos hdvd_tot)

end Nat

namespace Complex

open _root_.Complex

section FinsetSums

/-- The $n$-th power sum $S^n(A) = \sum_{a \in A} a^n$ of a finite subset
$A \subseteq \mathbb{C}$. -/
def finsetPowSum (A : Finset ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ A, a ^ n

/-- Definitional unfolding of `Complex.finsetPowSum`. -/
lemma finsetPowSum_def (A : Finset ℂ) (n : ℕ) :
    finsetPowSum A n = ∑ a ∈ A, a ^ n := rfl

/-- On the empty set, `Complex.finsetPowSum ∅ n = 0`. -/
@[simp, grind =]
theorem finsetPowSum_empty (n : ℕ) : finsetPowSum ∅ n = 0 := by
  simp [finsetPowSum_def]

/-- On a singleton, `Complex.finsetPowSum {a} n = a ^ n`. -/
@[simp, grind =]
theorem finsetPowSum_singleton (a : ℂ) (n : ℕ) : finsetPowSum {a} n = a ^ n := by
  simp [finsetPowSum_def]

/-- At exponent $1$, `Complex.finsetPowSum A 1 = ∑ a ∈ A, a`. -/
theorem finsetPowSum_one (A : Finset ℂ) : finsetPowSum A 1 = ∑ a ∈ A, a := by
  simp [finsetPowSum_def]

/-- The element sum $S(A) = S^1(A) = \sum_{a \in A} a$ of a finite subset
$A \subseteq \mathbb{C}$. -/
def finsetSum (A : Finset ℂ) : ℂ :=
  finsetPowSum A 1

/-- Definitional unfolding of `Complex.finsetSum`. -/
lemma finsetSum_def (A : Finset ℂ) : finsetSum A = finsetPowSum A 1 := rfl

/-- On the empty set, `Complex.finsetSum ∅ = 0`. -/
@[simp, grind =]
theorem finsetSum_empty : finsetSum ∅ = 0 := by
  simp [finsetSum_def]

/-- On a singleton, `Complex.finsetSum {a} = a`. -/
@[simp, grind =]
theorem finsetSum_singleton (a : ℂ) : finsetSum {a} = a := by
  simp [finsetSum_def]

/-- Expansion of `Complex.finsetSum` as a `Finset.sum`. -/
theorem finsetSum_eq_sum (A : Finset ℂ) : finsetSum A = ∑ a ∈ A, a :=
  (finsetSum_def A).trans (finsetPowSum_one A)

end FinsetSums

section CyclotomicOrbits

/-- For $n \ne 0$ and $\alpha \in \mathbb{Q}(\zeta_n)$, an element $\beta \in \mathbb{C}$ is a
$\mathbb{Q}$-conjugate of $\alpha$ in $\mathbb{Q}(\zeta_n)$ iff $\beta = f(\alpha)$ for some
$f \in \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$. -/
theorem exists_cyclotomicAut_eq_iff_minpoly_eq {n : ℕ} (hn : n ≠ 0) {α β : ℂ}
    (hα : α ∈ cyclotomicIntermediateField n) :
    (β ∈ cyclotomicIntermediateField n ∧ minpoly ℚ β = minpoly ℚ α) ↔
      ∃ f : Gal(cyclotomicIntermediateField n/ℚ), (f ⟨α, hα⟩ : ℂ) = β :=
  (mem_cyclotomicGalOrbit_iff_minpoly_eq hn hα).symm.trans
    (mem_cyclotomicGalOrbit_iff_of_mem hn hα)

/-- Every automorphism of $\mathbb{Q}(\zeta_n)/\mathbb{Q}$ ($n \ne 0$) arises as
`Complex.cyclotomicSubfieldAut n u` for some $u \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem cyclotomicGal_eq_range_cyclotomicSubfieldAut {n : ℕ} [NeZero n] :
    Set.range (cyclotomicSubfieldAut n) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun f ↦
    ⟨cyclotomicGalEquivUnitsZMod n f, cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod n f⟩

/-- Divisor reduction for primitive-root orbits, cosine orbits, and orbit sums: for $n > 0$ and a
positive divisor $m \mid n$, the $n$-level orbits and orbit sums of $\zeta_n^m$ and
$\alpha_m^{(n)}$ agree with the $(n/m)$-level orbits and orbit sums of $\zeta_{n/m}$ and
$\alpha_1^{(n/m)}$. -/
theorem cyclotomicGalOrbit_dvd_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : m ∣ n) :
    cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m) =
        cyclotomicGalOrbit (n / m) (exp (2 * π * I / ↑(n / m))) ∧
      cyclotomicGalOrbit n (cyclotomicCos n m : ℂ) =
        cyclotomicGalOrbit (n / m) (cyclotomicCos (n / m) 1 : ℂ) ∧
      finsetSum (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m)) =
        finsetSum (cyclotomicGalOrbit (n / m) (exp (2 * π * I / ↑(n / m)))) := by
  have h1 := cyclotomicGalOrbit_zeta_pow_dvd hn.ne' hd hm.ne'
  have h2 := cyclotomicGalOrbit_cos_dvd hn.ne' hd hm.ne'
  exact ⟨h1, h2, congrArg finsetSum h1⟩

/-- Every $z \in \mathcal{O}_n(e^{2\pi i / n})$ ($n \ne 0$) lies on the unit circle, so its real
part equals $(z + z^{-1}) / 2$. -/
theorem re_eq_add_inv_div_two_of_mem_cyclotomicGalOrbit_zeta {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : z ∈ cyclotomicGalOrbit n (exp (2 * π * I / n))) :
    (z.re : ℂ) = (z + z⁻¹) / 2 := by
  have hprim : IsPrimitiveRoot z n := (mem_cyclotomicGalOrbit_zeta_iff hn).mp hz
  have hnorm_pow : ‖z‖ ^ n = 1 := by rw [← norm_pow, hprim.pow_eq_one, norm_one]
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).mp hnorm_pow
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hinv : z⁻¹ = starRingEnd ℂ z := inv_eq_of_mul_eq_one_right hmul
  rw [hinv, Complex.add_conj]
  push_cast
  ring

/-- For $n \ge 3$ and any $\alpha \in \mathcal{O}_n(\cos(2\pi/n))$, exactly two elements of
$\mathcal{O}_n(e^{2\pi i / n})$ have real part equal to $\alpha$. -/
theorem card_filter_cyclotomicGalOrbit_zeta_re_eq_two {n : ℕ} (hn : 3 ≤ n) {α : ℂ}
    (hα : α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ)) :
    ((cyclotomicGalOrbit n (exp (2 * π * I / n))).filter
      (fun z ↦ (z.re : ℂ) = α)).card = 2 := by
  have hn0 : n ≠ 0 := by omega
  have hfilt :
      (cyclotomicGalOrbit n (exp (2 * π * I / n))).filter (fun z ↦ (z.re : ℂ) = α) =
        (cyclotomicGalOrbit n (exp (2 * π * I / n))).filter
          (fun z ↦ (z + z⁻¹) / 2 = α) := by
    refine Finset.filter_congr fun z hz ↦ ?_
    rw [re_eq_add_inv_div_two_of_mem_cyclotomicGalOrbit_zeta hn0 hz]
  rw [hfilt]
  exact card_filter_cyclotomicGalOrbit_zeta_eq_two hn hα

/-- For $n > 0$ and $m \mid n$ with $m \ge 3$, the cardinality of
$\mathcal{O}_n(\cos(2\pi / m))$ in $\mathbb{Q}$ equals $\varphi(m) / 2$. -/
theorem card_cyclotomicGalOrbit_cos_dvd_eq_totient_div_two {n m : ℕ} (hn : 0 < n) (hm : 3 ≤ m)
    (hd : m ∣ n) :
    ((cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ)).card : ℚ) = (m.totient : ℚ) / 2 := by
  have h := two_mul_card_cyclotomicGalOrbit_cos_dvd hn.ne' hm hd
  have hQ : (2 : ℚ) * ((cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ)).card : ℚ) =
      (m.totient : ℚ) := by exact_mod_cast h
  linarith

/-- For $n > 0$ and $m \mid n$ with $m \ge 3$, the cardinality of
$\mathcal{O}_n(\cos(2\pi / m))$ in $\mathbb{N}$ equals $\varphi(m) / 2$. -/
theorem card_cyclotomicGalOrbit_cos_dvd_nat {n m : ℕ} (hn : 0 < n) (hm : 3 ≤ m) (hd : m ∣ n) :
    (cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ)).card = m.totient / 2 := by
  have h := two_mul_card_cyclotomicGalOrbit_cos_dvd hn.ne' hm hd
  omega

/-- For $n > 0$, the sum of all primitive $n$-th roots of unity equals $\mu(n)$. -/
theorem finsetSum_cyclotomicGalOrbit_zeta {n : ℕ} (hn : 0 < n) :
    finsetSum (cyclotomicGalOrbit n (exp (2 * π * I / n))) = (μ n : ℂ) := by
  rw [finsetSum_eq_sum, sum_cyclotomicGalOrbit_zeta hn.ne']

/-- For odd $n > 0$, $S(\mathcal{O}_n(\zeta_n^2)) = S(\mathcal{O}_n(\zeta_n))$. -/
theorem finsetSum_cyclotomicGalOrbit_zeta_sq_of_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    finsetSum (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2)) =
      finsetSum (cyclotomicGalOrbit n (exp (2 * π * I / n))) := by
  rw [cyclotomicGalOrbit_zeta_sq_of_odd hn.ne' hodd]

/-- For even $n > 0$, $S(\mathcal{O}_n(\zeta_n^2)) = S(\mathcal{O}_{n/2}(\zeta_{n/2}))$. -/
theorem finsetSum_cyclotomicGalOrbit_zeta_sq_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    finsetSum (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ 2)) =
      finsetSum (cyclotomicGalOrbit (n / 2) (exp (2 * π * I / ↑(n / 2)))) := by
  rw [cyclotomicGalOrbit_zeta_sq_of_even hn.ne' heven]

/-- For $n > 0$ and $m \in \mathbb{Z}$,
$S^2(\mathcal{O}_n(\zeta_n^m)) = S^2(\mathcal{O}_n(\zeta_n^{-m}))$. -/
theorem finsetPowSum_cyclotomicGalOrbit_zeta_zpow_neg {n : ℕ} (hn : 0 < n) (m : ℤ) :
    finsetPowSum (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ m)) 2 =
      finsetPowSum (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ (-m))) 2 := by
  rw [cyclotomicGalOrbit_zeta_zpow_neg hn.ne' m]

/-- For odd $l \ge 3$,
$S^2(\mathcal{O}_{2l}(\cos(\pi / l))) =
\frac{1}{4}(S(\mathcal{O}_{2l}(\zeta_{2l}^2)) + \varphi(2l))$. -/
theorem finsetPowSum_cyclotomicGalOrbit_cos_two_mul_of_odd {l : ℕ} (hl_odd : Odd l)
    (hl : 3 ≤ l) :
    finsetPowSum (cyclotomicGalOrbit (2 * l) (cyclotomicCos (2 * l) 1 : ℂ)) 2 =
      (1 / 4 : ℂ) * (finsetSum (cyclotomicGalOrbit (2 * l) (exp (2 * π * I / ↑(2 * l)) ^ 2)) +
        ((2 * l).totient : ℂ)) := by
  have hnot4 : ¬ 4 ∣ 2 * l := fun ⟨k, hk⟩ ↦
    (Nat.not_even_iff_odd.mpr hl_odd) (even_iff_two_dvd.mpr ⟨k, by omega⟩)
  rw [finsetPowSum_def, finsetSum_eq_sum]
  exact sum_sq_cyclotomicGalOrbit_cos_of_not_four_dvd (by omega) hnot4

/-- For $n > 0$ and distinct $i, j \in \mathrm{posDivisors}(n)$, the Galois orbits of
$\zeta_n^i$ and $\zeta_n^j$ at level $n$ are disjoint. -/
theorem disjoint_cyclotomicGalOrbit_zeta_pow_of_mem_posDivisors {n i j : ℕ} (hn : 0 < n)
    (hi : (i : ℤ) ∈ Nat.posDivisors n) (hj : (j : ℤ) ∈ Nat.posDivisors n) (hij : i ≠ j) :
    Disjoint (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ i))
      (cyclotomicGalOrbit n (exp (2 * π * I / n) ^ j)) := by
  have hi_dvd : i ∣ n := Int.ofNat_dvd.mp ((Nat.mem_posDivisors_iff hn (i : ℤ)).mp hi).2
  have hj_dvd : j ∣ n := Int.ofNat_dvd.mp ((Nat.mem_posDivisors_iff hn (j : ℤ)).mp hj).2
  exact disjoint_cyclotomicGalOrbit_zeta_pow hn.ne' hi_dvd hj_dvd hij

/-- For $n > 0$ and distinct $i, j \in \mathrm{posDivisors}(n)$, the cosine Galois orbits of
$\cos(2\pi i / n)$ and $\cos(2\pi j / n)$ at level $n$ are disjoint. -/
theorem disjoint_cyclotomicGalOrbit_cos_of_mem_posDivisors {n i j : ℕ} (hn : 0 < n)
    (hi : (i : ℤ) ∈ Nat.posDivisors n) (hj : (j : ℤ) ∈ Nat.posDivisors n) (hij : i ≠ j) :
    Disjoint (cyclotomicGalOrbit n (cyclotomicCos n i : ℂ))
      (cyclotomicGalOrbit n (cyclotomicCos n j : ℂ)) := by
  have hi_dvd : i ∣ n := Int.ofNat_dvd.mp ((Nat.mem_posDivisors_iff hn (i : ℤ)).mp hi).2
  have hj_dvd : j ∣ n := Int.ofNat_dvd.mp ((Nat.mem_posDivisors_iff hn (j : ℤ)).mp hj).2
  exact disjoint_cyclotomicGalOrbit_cos hn.ne' hi_dvd hj_dvd hij

/-- For $n > 0$ and $j \in \mathbb{N}$, $\cos(2\pi j / n)$ lies in the $n$-level Galois orbit of
$\cos(2\pi \gcd(j, n) / n)$. -/
theorem cyclotomicCos_mem_cyclotomicGalOrbit_gcd {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (cyclotomicCos n j : ℂ) ∈ cyclotomicGalOrbit n (cyclotomicCos n (Nat.gcd j n) : ℂ) := by
  set g := Nat.gcd j n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right j hn
  have hgj : g ∣ j := Nat.gcd_dvd_left j n
  have hgn : g ∣ n := Nat.gcd_dvd_right j n
  set m := n / g
  set k := j / g
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hgn) hg_pos
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hcop : k.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    change (j / g).gcd (n / g) = 1
    rw [Nat.gcd_div hgj hgn, Nat.div_self hg_pos]
  have hcos_eq : cyclotomicCos n j = cyclotomicCos m k := by
    have hgj_eq : (j : ℝ) = (g : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgj).symm
    have hgn_eq : (n : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgn).symm
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [cyclotomicCos_def, cyclotomicCos_def]
    congr 1
    push_cast
    rw [hgj_eq, hgn_eq]
    field_simp [hgR, hmR]
  have hprim : IsPrimitiveRoot (exp (2 * π * I / m)) m := Complex.isPrimitiveRoot_exp m hm0
  have hz_mem : exp (2 * π * I / m) ^ k ∈ cyclotomicGalOrbit m (exp (2 * π * I / m)) :=
    (mem_cyclotomicGalOrbit_zeta_iff hm0).mpr (hprim.pow_of_coprime k hcop)
  have him :
      (exp (2 * π * I / m) ^ k + (exp (2 * π * I / m) ^ k)⁻¹) / 2 ∈
        cyclotomicGalOrbit m (cyclotomicCos m 1 : ℂ) := by
    rw [← image_cos_cyclotomicGalOrbit_zeta hm0]
    exact Finset.mem_image_of_mem _ hz_mem
  have hmk :
      (exp (2 * π * I / m) ^ k + (exp (2 * π * I / m) ^ k)⁻¹) / 2 =
        (cyclotomicCos m k : ℂ) := by
    simpa [zpow_neg, zpow_natCast] using (ofReal_cyclotomicCos hm0 k).symm
  rw [hmk] at him
  rw [hcos_eq, cyclotomicGalOrbit_cos_dvd hn.ne' hgn hg_pos.ne']
  exact him

/-- For $n \ne 0$, the $n$-level Galois orbit of $\cos(2\pi n / n) = 1$ is $\{1\}$. -/
theorem cyclotomicGalOrbit_cos_self {n : ℕ} (hn : n ≠ 0) :
    cyclotomicGalOrbit n (cyclotomicCos n n : ℂ) = {1} := by
  simpa [cyclotomicCos_self] using cyclotomicGalOrbit_ratCast hn 1

/-- For $l > 0$, the $2l$-level Galois orbit of $\cos(2\pi l / (2l)) = -1$ is $\{-1\}$. -/
theorem cyclotomicGalOrbit_cos_two_mul_half {l : ℕ} (hl : 0 < l) :
    cyclotomicGalOrbit (2 * l) (cyclotomicCos (2 * l) l : ℂ) = {-1} := by
  rw [cyclotomicGalOrbit_cos_dvd (by omega) (dvd_mul_left l 2) hl.ne',
    Nat.mul_div_left 2 hl, cyclotomicGalOrbit_cos_two_one]

/-- Every element of a divisor cosine orbit $\mathcal{O}_n(\cos(2\pi d / n))$ ($d \mid n$,
$d, n \ne 0$) is real. -/
theorem mem_real_of_mem_cyclotomicGalOrbit_cos {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hd0 : d ≠ 0) {α : ℂ} (hα : α ∈ cyclotomicGalOrbit n (cyclotomicCos n d : ℂ)) :
    (α.re : ℂ) = α := by
  rw [cyclotomicGalOrbit_cos_dvd hn hd hd0] at hα
  have hm0 : n / d ≠ 0 := by
    have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    exact (Nat.div_pos hd_le (Nat.pos_of_ne_zero hd0)).ne'
  rw [← image_cos_cyclotomicGalOrbit_zeta hm0] at hα
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hα
  have hzre : (z.re : ℂ) = (z + z⁻¹) / 2 :=
    re_eq_add_inv_div_two_of_mem_cyclotomicGalOrbit_zeta hm0 hz
  rw [← hzre, Complex.ofReal_re]

/-- For $n > 0$ and $m \mid n$ with $m \ge 3$, twice the cardinality of the real-part image of
$\mathcal{O}_n(\cos(2\pi / m))$ equals $\varphi(m)$. -/
theorem card_image_re_cyclotomicGalOrbit_cos_dvd {n m : ℕ} (hn : 0 < n) (hm : 3 ≤ m)
    (hd : m ∣ n) :
    2 * ((cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ)).image Complex.re).card =
      m.totient := by
  have hd_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hd
  have hd0 : n / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)).ne'
  have hinj :
      Set.InjOn Complex.re (cyclotomicGalOrbit n (cyclotomicCos n ↑(n / m) : ℂ) : Set ℂ) := by
    intro α hα β hβ hre
    have hα_re := mem_real_of_mem_cyclotomicGalOrbit_cos hn.ne' hd_dvd hd0 hα
    have hβ_re := mem_real_of_mem_cyclotomicGalOrbit_cos hn.ne' hd_dvd hd0 hβ
    rw [← hα_re, ← hβ_re, hre]
  rw [Finset.card_image_of_injOn hinj]
  exact two_mul_card_cyclotomicGalOrbit_cos_dvd hn.ne' hm hd

private lemma ofReal_sum_sq_image_re {n : ℕ} (hn : n ≠ 0) :
    ∑ r ∈ (cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ)).image Complex.re, (r : ℂ) ^ 2 =
      ∑ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), α ^ 2 := by
  have h1_dvd : 1 ∣ n := one_dvd n
  have hreal :
      ∀ α ∈ cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ), (α.re : ℂ) = α := by
    intro α hα
    exact mem_real_of_mem_cyclotomicGalOrbit_cos hn h1_dvd one_ne_zero (by simpa using hα)
  have hinj :
      Set.InjOn Complex.re (cyclotomicGalOrbit n (cyclotomicCos n 1 : ℂ) : Set ℂ) := by
    intro α hα β hβ hre
    rw [← hreal α hα, ← hreal β hβ, hre]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [hreal α hα]

/-- Real square-sum identity on the real-part image of $\mathcal{O}_{2q}(\cos(\pi/q))$ for odd
$q \ge 3$: $4 \sum r^2 = \mu(q) + \varphi(q)$. -/
theorem real_sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd {q : ℕ} (hq_odd : Odd q)
    (hq : 3 ≤ q) :
    4 * ∑ r ∈ (cyclotomicGalOrbit (2 * q) (cyclotomicCos (2 * q) 1 : ℂ)).image Complex.re,
      r ^ 2 = (μ q : ℝ) + (q.totient : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_sum_sq_image_re (by omega), sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd hq hq_odd]
  ring

/-- Real square-sum identity on the real-part image of $\mathcal{O}_q(\cos(2\pi/q))$ for odd
$q \ge 3$: $4 \sum r^2 = \mu(q) + \varphi(q)$. -/
theorem real_sum_sq_cyclotomicGalOrbit_cos_of_odd {q : ℕ} (hq_odd : Odd q) (hq : 3 ≤ q) :
    4 * ∑ r ∈ (cyclotomicGalOrbit q (cyclotomicCos q 1 : ℂ)).image Complex.re, r ^ 2 =
      (μ q : ℝ) + (q.totient : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_sum_sq_image_re (by omega), sum_sq_cyclotomicGalOrbit_cos_of_odd hq hq_odd]
  ring

end CyclotomicOrbits

end Complex

end Papers.arxiv_2307_13227
