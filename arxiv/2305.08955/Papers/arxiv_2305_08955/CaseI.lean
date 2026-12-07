module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex J. Best, Christopher Birkbeck,
   Riccardo Brasca, Eric Rodriguez Boidi, "Fermat's Last Theorem for regular primes",
   arXiv:2305.08955 (v2), https://arxiv.org/abs/2305.08955v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.FLT.Four
public import Mathlib.NumberTheory.FLT.Three
public import Papers.arxiv_2305_08955.Units
import Papers.arxiv_2305_08955.CaseIFactors
import Papers.arxiv_2305_08955.Cyclotomic

/-!
# Case I of Fermat's Last Theorem for Regular Primes

This module formalizes Section 1 (Theorem 2, reduction of Fermat's Last
Theorem to odd prime exponents, and the $p = 3$ case) and Section 3 (Listing 6 `caseI`) of Best,
Birkbeck, Brasca, and Rodriguez Boidi, *Fermat's Last Theorem for regular primes (short paper)*
(`arXiv:2305.08955v2`).

## Main declarations

- `Papers.arxiv_2305_08955.fermatLastTheorem_iff_odd_primes`: Fermat's Last Theorem holds for all
  exponents $n \ge 3$ if and only if `FermatLastTheoremFor p` holds for every odd prime $p$.
- `Papers.arxiv_2305_08955.fermatLastTheoremThree` / `fermatLastTheoremThree_int`: Fermat's Last
  Theorem for exponent $3$ over $\mathbb{N}$ and $\mathbb{Z}$.
- `Papers.arxiv_2305_08955.exists_real_unit_mul_zeta_pow_mul_pow_of_caseI`: cyclotomic
  factorization $a + \zeta b = x \zeta^k \alpha^p$ with a real unit $x$.
- `Papers.arxiv_2305_08955.zmodCast_eq_of_real_unit_mul_zeta_pow_mul_pow` /
  `zmodCast_eq_of_caseI_coprime`: Kummer congruence $a \equiv b \pmod{p}$ in Case I.
- `Papers.arxiv_2305_08955.caseI_coprime_of_five_le`, `caseI`: Case I for regular primes.
- `Papers.arxiv_2305_08955.case_one`: Case I for regular odd primes with $\gcd(xyz, p) = 1$.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v2`):

- Section 1, Introduction prose (line 107) and $p = 3$ remark (lines 79, 210):
  `fermatLastTheoremThree`, `fermatLastTheoremThree_int`, `fermatLastTheorem_iff_odd_primes`.
- Section 1, Theorem 2 (lines 118–120):
  `case_one`.
- Section 3, Listing 6 (`caseI`, lines 205–209):
  `exists_real_unit_mul_zeta_pow_mul_pow_of_caseI`,
  `zmodCast_eq_of_real_unit_mul_zeta_pow_mul_pow`, `zmodCast_eq_of_caseI_coprime`,
  `caseI_coprime_of_five_le`, `caseI`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open scoped NumberField

/-! ### 1. Reduction of Fermat's Last Theorem to Odd Prime Exponents and $p = 3$ -/

/-- Fermat's Last Theorem for exponent $p = 3$ over $\mathbb{N}$. -/
theorem fermatLastTheoremThree : FermatLastTheoremFor 3 :=
  _root_.fermatLastTheoremThree

/-- Fermat's Last Theorem for exponent $p = 3$ over $\mathbb{Z}$: there are no solutions to
$x^3 + y^3 = z^3$ with $x, y, z \in \mathbb{Z}$ and $x y z \neq 0$. -/
theorem fermatLastTheoremThree_int {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 :=
  (fermatLastTheoremFor_iff_int.mp _root_.fermatLastTheoremThree) x y z hx hy hz

/-- Fermat's Last Theorem holds for all integers $n \ge 3$ if and only if
`FermatLastTheoremFor p` holds for every odd prime $p$. -/
theorem fermatLastTheorem_iff_odd_primes :
    FermatLastTheorem ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → FermatLastTheoremFor p := by
  refine ⟨fun h p hp hp2 ↦ h p (lt_of_le_of_ne hp.two_le hp2.symm), fun h ↦ ?_⟩
  exact FermatLastTheorem.of_odd_primes fun p hp hp_odd ↦
    h p hp (by rintro rfl; exact (by decide : ¬ Odd 2) hp_odd)

/-! ### 2. Unit Decomposition and Congruence Modulo $p$ in Case I -/

private lemma zpow_eq_pow_emod_toNat {G : Type*} [Group G] {p : ℕ} (hp : 0 < p)
    {g : G} (hg : g ^ p = 1) (n : ℤ) :
    g ^ n = g ^ (n % (p : ℤ)).toNat := by
  have h2 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by omega)
  have hto : ((n % (p : ℤ)).toNat : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg h2
  have hn_mod : n = (p : ℤ) * (n / (p : ℤ)) + ((n % (p : ℤ)).toNat : ℤ) := by
    have hdiv := (Int.mul_ediv_add_emod n (p : ℤ)).symm
    omega
  calc g ^ n
      = g ^ ((p : ℤ) * (n / (p : ℤ)) + ((n % (p : ℤ)).toNat : ℤ)) := by rw [← hn_mod]
    _ = (g ^ (p : ℤ)) ^ (n / (p : ℤ)) * g ^ ((n % (p : ℤ)).toNat : ℤ) := by
        rw [zpow_add, zpow_mul]
    _ = g ^ (n % (p : ℤ)).toNat := by
        rw [zpow_natCast, hg, one_zpow, one_mul, zpow_natCast]

/-- Ideal-factorization and unit-decomposition step of Case I: if $p \ge 5$ is coprime to
$|\mathrm{Cl}(\mathcal{O}_K)|$ and $a, b, c \in \mathbb{Z}$ satisfy $\mathrm{IsCoprime}\ a\ b$,
$\neg (p : \mathbb{Z}) \mid c$, and $a^p + b^p = c^p$, then there exist a real unit
$x \in (\mathcal{O}_K)^\times$, an exponent $k < p$, and $\alpha \in \mathcal{O}_K$ such that
$(a : \mathcal{O}_K) + \zeta (b : \mathcal{O}_K) = x \zeta^k \alpha^p$. -/
theorem exists_real_unit_mul_zeta_pow_mul_pow_of_caseI {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hreg : p.Coprime (Fintype.card (ClassGroup (𝓞 K))))
    {a b c : ℤ} (hab : IsCoprime a b) (hpc : ¬ (p : ℤ) ∣ c) (hF : a ^ p + b ^ p = c ^ p) :
    ∃ (x : (𝓞 K)ˣ) (k : ℕ) (α : 𝓞 K),
      k < p ∧ IsGalConjReal K p ((x : 𝓞 K) : K) ∧
        (a : 𝓞 K) + hζ.toInteger * (b : 𝓞 K) =
          (x : 𝓞 K) * hζ.toInteger ^ k * α ^ p := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hpab : ¬ (p : ℤ) ∣ a + b := by
    intro hdvd
    have h0 : ((a + b : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hF_mod := congrArg (Int.cast : ℤ → ZMod p) hF
    push_cast at hF_mod h0
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card, h0] at hF_mod
    exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hF_mod.symm)
  set η : 𝓞 K := hζ.toInteger
  have hprod_el :
      ∏ i ∈ Finset.range p, ((a : 𝓞 K) + η ^ i * (b : 𝓞 K)) = (c : 𝓞 K) ^ p := by
    rw [← pow_add_pow_eq_prod_add_zeta_pow_mul hp_odd hζ.toInteger_isPrimitiveRoot]
    have hF_OK := congrArg (Int.cast : ℤ → 𝓞 K) hF
    simpa only [Int.cast_add, Int.cast_pow] using hF_OK
  have h1_mem : (1 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  obtain ⟨u, α, hu⟩ := exists_unit_mul_pow_of_prod_eq_pow_of_coprime hreg h1_mem
    (fun j hj hj1 ↦
      isCoprime_add_zeta_pow_mul hζ hab hpab (by omega) (Finset.mem_range.mp hj) hj1.symm)
    hprod_el
  obtain ⟨x, n, hx_real, hux⟩ := unit_lemma_gal_conj_nat (by omega : p ≠ 2) hζ u
  set k : ℕ := (n % (p : ℤ)).toNat
  have hk_lt : k < p := by
    have h1 : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (by omega)
    have h2 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by omega)
    omega
  have hζ_pow_eq : primitiveRootUnit' hζ ^ n = primitiveRootUnit' hζ ^ k :=
    zpow_eq_pow_emod_toNat hp.out.pos (primitiveRootUnit'_pow hζ) n
  refine ⟨x, k, α, hk_lt, hx_real, ?_⟩
  calc (a : 𝓞 K) + η * (b : 𝓞 K)
      = (a : 𝓞 K) + η ^ 1 * (b : 𝓞 K) := by rw [pow_one]
    _ = (u : 𝓞 K) * α ^ p := hu
    _ = (x : 𝓞 K) * η ^ k * α ^ p := by
        rw [hux, hζ_pow_eq, Units.val_pow_eq_pow_val, coe_primitiveRootUnit']

/-- Congruence and power-basis step of Case I: if $p \ge 5$, $p \nmid a$, $p \nmid b$, and
$(a : \mathcal{O}_K) + \zeta (b : \mathcal{O}_K) = x \zeta^k \alpha^p$ for a real unit
$x \in (\mathcal{O}_K)^\times$, $k < p$, and $\alpha \in \mathcal{O}_K$, then
$(a : \mathrm{ZMod}\ p) = (b : \mathrm{ZMod}\ p)$. -/
theorem zmodCast_eq_of_real_unit_mul_zeta_pow_mul_pow {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : ℤ} (hpa : ¬ (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b)
    {x : (𝓞 K)ˣ} {k : ℕ} {α : 𝓞 K} (hk_lt : k < p)
    (hx_real : IsGalConjReal K p ((x : 𝓞 K) : K))
    (hab_eq : (a : 𝓞 K) + hζ.toInteger * (b : 𝓞 K) =
      (x : 𝓞 K) * hζ.toInteger ^ k * α ^ p) :
    (a : ZMod p) = (b : ZMod p) := by
  set η : 𝓞 K := hζ.toInteger
  obtain ⟨m, hm_dvd⟩ := exists_int_prime_dvd_pow_sub hζ α
  have hη_cancel : η ^ (p - k) * η ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk_lt.le, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
  have hcong1 :
      (p : 𝓞 K) ∣ η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K) := by
    have hrew :
        η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K) =
          (x : 𝓞 K) * (α ^ p - (m : 𝓞 K)) := by
      calc η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)
          = (x : 𝓞 K) * (η ^ (p - k) * η ^ k) * α ^ p - (x : 𝓞 K) * (m : 𝓞 K) := by
            rw [hab_eq]; ring
        _ = (x : 𝓞 K) * (α ^ p - (m : 𝓞 K)) := by rw [hη_cancel]; ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hm_dvd (x : 𝓞 K)
  set τO : 𝓞 K ≃+* 𝓞 K := galConjRingOfIntegers K p
  have hτ_x : τO (x : 𝓞 K) = (x : 𝓞 K) :=
    RingOfIntegers.coe_injective
      ((coe_galConjRingOfIntegers_apply K p (x : 𝓞 K)).trans
        ((isGalConjReal_iff K p ((x : 𝓞 K) : K)).mp hx_real))
  have hτ_η_mul : τO η * η = 1 := by
    have h1 := congrArg Units.val (galConjRingOfIntegers_primitiveRootUnit' hζ)
    change τO ↑(primitiveRootUnit' hζ) = ↑(primitiveRootUnit' hζ)⁻¹ at h1
    rw [coe_primitiveRootUnit'] at h1
    rw [h1]
    dsimp only [η]
    rw [← coe_primitiveRootUnit' hζ, Units.inv_mul]
  have hη_pm1_mul : η ^ (p - 1) * η = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
  have hτ_η : τO η = η ^ (p - 1) := by
    linear_combination hτ_η_mul * η ^ (p - 1) - τO η * hη_pm1_mul
  have hcong2 :
      (p : 𝓞 K) ∣
        η ^ k * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K) := by
    obtain ⟨w, hw⟩ := hcong1
    have hτw := congrArg τO hw
    have hτ_lhs :
        τO (η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)) =
          η ^ k * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K) := by
      have hτ_pow : τO (η ^ (p - k)) = η ^ k := by
        have hmul_one : τO (η ^ (p - k)) * τO (η ^ k) = 1 := by
          rw [← map_mul, hη_cancel, map_one]
        have hτ_pow_k : τO (η ^ k) * η ^ k = 1 := by
          rw [map_pow, ← mul_pow, hτ_η_mul, one_pow]
        linear_combination hmul_one * η ^ k - τO (η ^ (p - k)) * hτ_pow_k
      rw [map_sub, map_mul, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast,
        hτ_pow, hτ_η, hτ_x]
    have hτ_rhs : τO ((p : 𝓞 K) * w) = (p : 𝓞 K) * τO w := by
      rw [map_mul, map_natCast]
    rw [hτ_lhs, hτ_rhs] at hτw
    exact ⟨τO w, hτw⟩
  have hcong_diff :
      (p : 𝓞 K) ∣
        η ^ (k + 1) *
          ((η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)) -
            (η ^ k * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K))) :=
    dvd_mul_of_dvd_right (dvd_sub hcong1 hcong2) (η ^ (k + 1))
  set s : ℕ := (2 * k) % p
  set r : ℕ := (2 * k + 1) % p
  have hs_lt : s < p := Nat.mod_lt _ hp.out.pos
  have hr_lt : r < p := Nat.mod_lt _ hp.out.pos
  have hη_mod : ∀ t : ℕ, η ^ t = η ^ (t % p) := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t p]
    rw [pow_add, pow_mul, hζ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, one_mul]
  have hdiff_simp :
      η ^ (k + 1) *
        ((η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)) -
          (η ^ k * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K))) =
        (a : 𝓞 K) * η ^ 1 + (b : 𝓞 K) * η ^ 2 - (a : 𝓞 K) * η ^ r - (b : 𝓞 K) * η ^ s := by
    have h1 : η ^ (k + 1) * η ^ (p - k) = η := by
      calc η ^ (k + 1) * η ^ (p - k)
          = (η ^ (p - k) * η ^ k) * η := by ring
        _ = η := by rw [hη_cancel, one_mul]
    have h2 : η ^ (k + 1) * η ^ k = η ^ r := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, hη_mod (2 * k + 1)]
    have h2k : η ^ (k + 1) * η ^ k = η ^ (2 * k) * η := by
      rw [← pow_add, ← pow_succ, show k + 1 + k = 2 * k + 1 by omega]
    have h3 : η ^ r * η ^ (p - 1) = η ^ s := by
      rw [← h2, h2k]
      calc (η ^ (2 * k) * η) * η ^ (p - 1)
          = η ^ (2 * k) * (η ^ (p - 1) * η) := by ring
        _ = η ^ s := by rw [hη_pm1_mul, mul_one, hη_mod (2 * k)]
    calc η ^ (k + 1) *
          ((η ^ (p - k) * ((a : 𝓞 K) + η * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)) -
            (η ^ k * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) - (x : 𝓞 K) * (m : 𝓞 K)))
        = (η ^ (k + 1) * η ^ (p - k)) * ((a : 𝓞 K) + η * (b : 𝓞 K)) -
            (η ^ (k + 1) * η ^ k) * ((a : 𝓞 K) + η ^ (p - 1) * (b : 𝓞 K)) := by ring
      _ = η * ((a : 𝓞 K) + η * (b : 𝓞 K)) -
            (a : 𝓞 K) * η ^ r - (b : 𝓞 K) * (η ^ r * η ^ (p - 1)) := by
          rw [h1, h2]; ring
      _ = (a : 𝓞 K) * η ^ 1 + (b : 𝓞 K) * η ^ 2 - (a : 𝓞 K) * η ^ r - (b : 𝓞 K) * η ^ s := by
          rw [h3]; ring
  rw [hdiff_simp] at hcong_diff
  set coeff : ℕ → ℤ := fun i ↦
    (if i = 1 then a else 0) + (if i = 2 then b else 0) -
      (if i = r then a else 0) - (if i = s then b else 0)
  have hsum_coeff :
      ∑ i ∈ Finset.range p, (coeff i : 𝓞 K) * η ^ i =
        (a : 𝓞 K) * η ^ 1 + (b : 𝓞 K) * η ^ 2 - (a : 𝓞 K) * η ^ r - (b : 𝓞 K) * η ^ s := by
    have hite : ∀ (t : ℕ) (ht : t < p) (v : ℤ),
        ∑ i ∈ Finset.range p, ((if i = t then v else 0 : ℤ) : 𝓞 K) * η ^ i =
          (v : 𝓞 K) * η ^ t := by
      intro t ht v
      have hcongr :
          ∑ i ∈ Finset.range p, ((if i = t then v else 0 : ℤ) : 𝓞 K) * η ^ i =
            ∑ i ∈ Finset.range p, if i = t then (v : 𝓞 K) * η ^ i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq' (Finset.range p) t (fun i ↦ (v : 𝓞 K) * η ^ i),
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_range.mpr ht)).elim]
    have hexpand :
        ∑ i ∈ Finset.range p, (coeff i : 𝓞 K) * η ^ i =
          (∑ i ∈ Finset.range p, ((if i = 1 then a else 0 : ℤ) : 𝓞 K) * η ^ i) +
            (∑ i ∈ Finset.range p, ((if i = 2 then b else 0 : ℤ) : 𝓞 K) * η ^ i) -
            (∑ i ∈ Finset.range p, ((if i = r then a else 0 : ℤ) : 𝓞 K) * η ^ i) -
            (∑ i ∈ Finset.range p, ((if i = s then b else 0 : ℤ) : 𝓞 K) * η ^ i) := by
      simp only [coeff, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexpand, hite 1 (by omega) a, hite 2 (by omega) b, hite r hr_lt a, hite s hs_lt b]
  rw [← hsum_coeff] at hcong_diff
  have hex_zero : ∃ i₀ < p, coeff i₀ = 0 := by
    let S : Finset ℕ := {1, 2, r, s}
    have hS_card : S.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
      refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
      simp
    have hlt_card : (Finset.range p ∩ S).card < (Finset.range p).card := by
      calc (Finset.range p ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ 4 := hS_card
        _ < p := by omega
        _ = (Finset.range p).card := (Finset.card_range p).symm
    obtain ⟨i₀, hi₀_range, hi₀_not⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hi₀_notS : i₀ ∉ S := fun hS ↦ hi₀_not (Finset.mem_inter.mpr ⟨hi₀_range, hS⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi₀_notS
    rcases hi₀_notS with ⟨hne1, hne2, hner, hnes⟩
    refine ⟨i₀, Finset.mem_range.mp hi₀_range, ?_⟩
    simp [coeff, hne1, hne2, hner, hnes]
  obtain ⟨i₀, hi₀_lt, hi₀_zero⟩ := hex_zero
  have hcoeff_zero : ∀ i < p, (coeff i : ZMod p) = 0 := by
    intro i hi
    rw [zmodCast_eq_of_prime_dvd_sum_zeta_pow hζ coeff hcong_diff hi hi₀_lt,
      hi₀_zero, Int.cast_zero]
  have h1_zero := hcoeff_zero 1 (by omega)
  have h2_zero := hcoeff_zero 2 (by omega)
  by_cases hr1 : 1 = r
  · have hs0 : s = 0 := by
      have hdiv := Nat.div_add_mod (2 * k + 1) p
      have hr_eq : (2 * k + 1) % p = 1 := hr1.symm
      rw [hr_eq] at hdiv
      have hmul : 2 * k = p * ((2 * k + 1) / p) := by linarith
      dsimp [s]
      rw [hmul, Nat.mul_mod_right]
    have h2_val : coeff 2 = b := by
      dsimp [coeff]
      split_ifs <;> omega
    rw [h2_val] at h2_zero
    exfalso
    exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h2_zero)
  · by_cases hs1 : 1 = s
    · have h1_val : coeff 1 = a - b := by
        dsimp [coeff]
        split_ifs; omega
      rw [h1_val, Int.cast_sub, sub_eq_zero] at h1_zero
      exact h1_zero
    · have h1_val : coeff 1 = a := by
        dsimp [coeff]
        split_ifs; omega
      rw [h1_val] at h1_zero
      exfalso
      exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h1_zero)

/-- Core congruence of Kummer's Case I proof for primes $p \ge 5$: if $p$ is a regular prime with
$p \ge 5$ and $a, b, c \in \mathbb{Z}$ satisfy $\mathrm{IsCoprime}\ a\ b$, $\neg (p : \mathbb{Z})
\mid a b c$, and $a^p + b^p = c^p$, then $(a : \mathrm{ZMod}\ p) = (b : \mathrm{ZMod}\ p)$. -/
theorem zmodCast_eq_of_caseI_coprime {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hreg : IsRegularPrime p) {a b c : ℤ} (hab : IsCoprime a b)
    (habc : ¬ (p : ℤ) ∣ a * b * c) (hF : a ^ p + b ^ p = c ^ p) :
    (a : ZMod p) = (b : ZMod p) := by
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ habc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ habc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
  have hpc : ¬ (p : ℤ) ∣ c := fun h ↦ habc (dvd_mul_of_dvd_right h (a * b))
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := zeta_spec p ℚ (CyclotomicField p ℚ)
  have hreg' := (isRegularPrime_iff_coprime_card_classGroup p).mp hreg
  obtain ⟨x, k, α, hk_lt, hx_real, hab_eq⟩ :=
    exists_real_unit_mul_zeta_pow_mul_pow_of_caseI hp5 hζ hreg' hab hpc hF
  exact zmodCast_eq_of_real_unit_mul_zeta_pow_mul_pow hp5 hζ hpa hpb hk_lt hx_real hab_eq

/-! ### 3. Main Theorems: `caseI` and `case_one` -/

/-- Case I of Fermat's Last Theorem for coprime integers $a, b, c \in \mathbb{Z}$ and regular
primes $p \ge 5$. -/
theorem caseI_coprime_of_five_le {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hreg : IsRegularPrime p) {a b c : ℤ} (hab : IsCoprime a b)
    (habc : ¬ (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  intro hF
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ habc (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
  have hab_mod : (a : ZMod p) = (b : ZMod p) :=
    zmodCast_eq_of_caseI_coprime hp5 hreg hab habc hF
  have hF' : a ^ p + (-c) ^ p = (-b) ^ p := by
    rw [hp_odd.neg_pow, hp_odd.neg_pow]
    linarith
  have hac_cop : IsCoprime a (-c) := by
    rw [IsCoprime.neg_right_iff]
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_int : (q : ℤ) ∣ (a.gcd c : ℤ) := Int.natCast_dvd_natCast.mpr hqd
    have hqa : (q : ℤ) ∣ a := dvd_trans hq_int (Int.gcd_dvd_left a c)
    have hqc : (q : ℤ) ∣ c := dvd_trans hq_int (Int.gcd_dvd_right a c)
    have hq_bp : (q : ℤ) ∣ b ^ p := by
      have hsub : b ^ p = c ^ p - a ^ p := by linarith
      rw [hsub]
      exact dvd_sub (dvd_pow hqc hp.out.ne_zero) (dvd_pow hqa hp.out.ne_zero)
    have hqb : (q : ℤ) ∣ b := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hq_bp
    exact (Nat.prime_iff_prime_int.mp hq).not_isUnit (hab.isUnit_of_dvd' hqa hqb)
  have habc' : ¬ (p : ℤ) ∣ a * (-c) * (-b) := by
    intro hdvd
    apply habc
    convert hdvd using 1
    ring
  have hac_mod : (a : ZMod p) = ((-c : ℤ) : ZMod p) :=
    zmodCast_eq_of_caseI_coprime hp5 hreg hac_cop habc' hF'
  have hF_mod := congrArg (Int.cast : ℤ → ZMod p) hF
  push_cast at hF_mod hac_mod
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card, ← hab_mod] at hF_mod
  have h3a : (3 : ZMod p) * (a : ZMod p) = 0 := by
    linear_combination hF_mod + hac_mod
  rcases mul_eq_zero.mp h3a with h3 | ha0
  · have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    omega
  · exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0)

private lemma caseI_of_odd {a b c : ℤ} {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (h : IsRegularPrime p) (hndvd : ¬ (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  rcases eq_or_ne p 3 with rfl | hp3
  · have ha0 : a ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
    have hc0 : c ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
    exact fermatLastTheoremThree_int ha0 hb0 hc0
  have hp5 : 5 ≤ p := by
    have hp2_le : 2 ≤ p := hp.out.two_le
    by_contra hlt5
    have h4 : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hp.out)
  intro hF
  have ha0 : a ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
  have hgcd_ne0 : a.gcd b ≠ 0 := Int.gcd_ne_zero_left ha0
  set d : ℤ := (a.gcd b : ℤ)
  have hd_ne0 : d ≠ 0 := Nat.cast_ne_zero.mpr hgcd_ne0
  obtain ⟨a₀, ha₀⟩ : d ∣ a := Int.gcd_dvd_left a b
  obtain ⟨b₀, hb₀⟩ : d ∣ b := Int.gcd_dvd_right a b
  have hdp_dvd_cp : d ^ p ∣ c ^ p := by
    refine ⟨a₀ ^ p + b₀ ^ p, ?_⟩
    calc c ^ p = a ^ p + b ^ p := hF.symm
      _ = (d * a₀) ^ p + (d * b₀) ^ p := by rw [← ha₀, ← hb₀]
      _ = d ^ p * (a₀ ^ p + b₀ ^ p) := by ring
  have hd_dvd_c : d ∣ c := by
    rw [← Int.natAbs_dvd_natAbs] at hdp_dvd_cp ⊢
    rw [Int.natAbs_pow, Int.natAbs_pow] at hdp_dvd_cp
    exact (Nat.pow_dvd_pow_iff hp.out.ne_zero).mp hdp_dvd_cp
  obtain ⟨c₀, hc₀⟩ := hd_dvd_c
  have hF₀ : a₀ ^ p + b₀ ^ p = c₀ ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero p hd_ne0)
    calc d ^ p * (a₀ ^ p + b₀ ^ p)
        = (d * a₀) ^ p + (d * b₀) ^ p := by ring
      _ = a ^ p + b ^ p := by rw [ha₀, hb₀]
      _ = c ^ p := hF
      _ = (d * c₀) ^ p := by rw [hc₀]
      _ = d ^ p * c₀ ^ p := by ring
  have hcop₀ : IsCoprime a₀ b₀ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hmul_gcd : a.gcd b * a₀.gcd b₀ = a.gcd b := by
      have h1 : (d * a₀).gcd (d * b₀) = d.natAbs * a₀.gcd b₀ := Int.gcd_mul_left d a₀ b₀
      rw [← ha₀, ← hb₀] at h1
      have hd_nat : d.natAbs = a.gcd b := Int.natAbs_natCast (a.gcd b)
      rw [hd_nat] at h1
      exact h1.symm
    have hpos : 0 < a.gcd b := Nat.pos_of_ne_zero hgcd_ne0
    nlinarith
  have habc₀ : ¬ (p : ℤ) ∣ a₀ * b₀ * c₀ := by
    intro hdvd
    apply hndvd
    have hmul : a * b * c = d ^ 3 * (a₀ * b₀ * c₀) := by
      rw [ha₀, hb₀, hc₀]
      ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd (d ^ 3)
  exact caseI_coprime_of_five_le hp5 h hcop₀ habc₀ hF₀

/-- Case I of Fermat's Last Theorem for regular primes: if $p$ is a regular prime and
$a, b, c \in \mathbb{Z}$ satisfy $\neg (p : \mathbb{Z}) \mid a b c$, then $a^p + b^p \neq c^p$. -/
theorem caseI {a b c : ℤ} {p : ℕ} [hp : Fact p.Prime] (h : IsRegularPrime p)
    (caseI : ¬ (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · intro hF
    have hpa : ¬ (2 : ℤ) ∣ a := fun hd ↦ caseI (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd b) c)
    have hpb : ¬ (2 : ℤ) ∣ b := fun hd ↦ caseI (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd a) c)
    have hpc : ¬ (2 : ℤ) ∣ c := fun hd ↦ caseI (dvd_mul_of_dvd_right hd (a * b))
    have ha_odd : Odd a := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hpa)
    have hb_odd : Odd b := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hpb)
    have h2_dvd_cp : (2 : ℤ) ∣ c ^ 2 := by
      rw [← hF, ← even_iff_two_dvd]
      exact (ha_odd.pow).add_odd (hb_odd.pow)
    exact hpc (Int.prime_two.dvd_of_dvd_pow h2_dvd_cp)
  · exact caseI_of_odd hp2 h caseI

/-- Case I of Fermat's Last Theorem for odd regular primes: for any regular odd prime $p$ and
integers $x, y, z \in \mathbb{Z}$ with $\gcd(xyz, p) = 1$, we have $x^p + y^p \neq z^p$. -/
theorem case_one {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2) (hreg : IsRegularPrime p)
    {x y z : ℤ} (hgcd : (x * y * z).gcd (p : ℤ) = 1) :
    x ^ p + y ^ p ≠ z ^ p := by
  refine caseI_of_odd hp_odd hreg fun hdvd ↦ ?_
  have hp_dvd_gcd : (p : ℤ) ∣ ((x * y * z).gcd (p : ℤ) : ℤ) :=
    Int.dvd_coe_gcd hdvd dvd_rfl
  rw [hgcd, Nat.cast_one] at hp_dvd_gcd
  exact (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one hp_dvd_gcd

end Papers.arxiv_2305_08955
