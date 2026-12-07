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
public import Papers.arxiv_2305_08955.Units
import Papers.arxiv_2305_08955.CaseI
import Papers.arxiv_2305_08955.CaseIFactors
import Papers.arxiv_2305_08955.CaseIIDescent
import Papers.arxiv_2305_08955.KummersLemma

/-!
# Case II and Kummer's Theorem for Regular Primes

This module formalizes Section 1 (Case II of Fermat's Last Theorem for regular primes, line 122,
and Theorem 1, lines 109–111) of Best, Birkbeck, Brasca, and Rodriguez Boidi, *Fermat's Last
Theorem for regular primes (short paper)* (`arXiv:2305.08955v2`).

## Main declarations

- `Papers.arxiv_2305_08955.caseII_cyclotomic_descent_step` / `caseII_cyclotomic_descent`:
  cyclotomic infinite descent in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ showing no solution exists
  to $\alpha^p + \beta^p = u (\pi^m \gamma)^p$ with $m \ge 1$, $\mathrm{IsCoprime}\ \alpha\ \beta$,
  $\pi \nmid \gamma$, $\gamma \neq 0$, and $u \in (\mathcal{O}_{\mathbb{Q}(\zeta_p)})^\times$.
- `Papers.arxiv_2305_08955.caseII_coprime_dvd_right`, `caseII_coprime`, `caseII`, and
  `case_two`: Case II of Fermat's Last Theorem for an odd regular prime $p$ over $\mathbb{Z}$
  (both in divisibility form $(p : \mathbb{Z}) \mid abc$ and in gcd form $\gcd(xyz, p) = p$).
- `Papers.arxiv_2305_08955.kummer_theorem`: Fermat's Last Theorem over $\mathbb{Z}$ for any odd
  regular prime $p$, proved directly by combining `case_one` and `case_two`.
- `Papers.arxiv_2305_08955.fermatLastTheoremFor_of_isRegularPrime`: `FermatLastTheoremFor p`
  over $\mathbb{N}$ for any odd regular prime $p$.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v2`):

- Section 1, Case II (line 122):
  `caseII_cyclotomic_descent_step`, `caseII_cyclotomic_descent`, `caseII_coprime_dvd_right`,
  `caseII_coprime`, `caseII`, `case_two`.
- Section 1, Theorem 1 (lines 109–111):
  `kummer_theorem`, `fermatLastTheoremFor_of_isRegularPrime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open scoped NumberField

/-! ### 1. Cyclotomic Infinite Descent for Case II -/

/-- Single descent step for Case II: if $p \neq 2$ is an odd regular prime and there is a
solution in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ to
$\alpha^p + \beta^p = (u : \mathcal{O}_{\mathbb{Q}(\zeta_p)}) (\pi^m \gamma)^p$ with $m \ge 1$,
$\mathrm{IsCoprime}\ \alpha\ \beta$, $\pi \nmid \gamma$, and $\gamma \neq 0$, then $m \ge 2$ and
there is a solution of the same form with exponent $m - 1$. -/
theorem caseII_cyclotomic_descent_step {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hreg : IsRegularPrime p)
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    {m : ℕ} (hm : 1 ≤ m) {α β γ : 𝓞 (CyclotomicField p ℚ)} {u : (𝓞 (CyclotomicField p ℚ))ˣ}
    (hcop : IsCoprime α β)
    (hπγ : ¬ (hζ.toInteger - 1) ∣ γ) (hγ0 : γ ≠ 0)
    (heqn : α ^ p + β ^ p = (u : 𝓞 (CyclotomicField p ℚ)) * ((hζ.toInteger - 1) ^ m * γ) ^ p) :
    2 ≤ m ∧ ∃ (α' β' γ' : 𝓞 (CyclotomicField p ℚ)) (u' : (𝓞 (CyclotomicField p ℚ))ˣ),
      IsCoprime α' β' ∧
      ¬ (hζ.toInteger - 1) ∣ γ' ∧
      γ' ≠ 0 ∧
      α' ^ p + β' ^ p =
        (u' : 𝓞 (CyclotomicField p ℚ)) * ((hζ.toInteger - 1) ^ (m - 1) * γ') ^ p := by
  classical
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  have hπ_prime : Prime π := hζ.zeta_sub_one_prime'
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  -- Step 1: Shift `β` so `π^2 ∣ α + β₁`, and extract pairwise coprime quotients
  -- `q 0, ..., q (p - 1)`.
  obtain ⟨β₁, hcop₁, hπβ₁, hπsq, heqn₁⟩ :=
    exists_shift_zeta_pow_sq_dvd_add hp2 hζ hm hcop heqn
  obtain ⟨q, hq, hπ_q0, hnot_dvd_qj, hcop_pair, hprod_q⟩ :=
    exists_quotients_pairwise_coprime hp2 hζ hm hcop₁ hπβ₁ hπsq heqn₁
  -- Step 2: Deduce `2 ≤ m` from `π ∣ q 0 ∣ ∏ j < p, q j`.
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
  have h1_mem : 1 ∈ Finset.range p := Finset.mem_range.mpr hp.out.one_lt
  have h2_mem : 2 ∈ Finset.range p := Finset.mem_range.mpr hp3
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    have hm1 : m = 1 := by omega
    have hπ_dvd_prod : π ∣ (u : 𝓞 K) * (π ^ (m - 1) * γ) ^ p :=
      hprod_q ▸ dvd_trans hπ_q0 (Finset.dvd_prod_of_mem q h0_mem)
    rw [hm1, Nat.sub_self, pow_zero, one_mul] at hπ_dvd_prod
    rcases hπ_prime.dvd_or_dvd hπ_dvd_prod with hπu | hπγp
    · exact hπ_prime.not_isUnit (isUnit_of_dvd_unit hπu u.isUnit)
    · exact hπγ (hπ_prime.dvd_of_dvd_pow hπγp)
  -- Step 3: Apply `exists_unit_mul_pow_of_prod_eq_pow_of_coprime` to `q` (absorbing `u⁻¹` at `0`).
  have hreg' : p.Coprime (Fintype.card (ClassGroup (𝓞 K))) :=
    (isRegularPrime_iff_coprime_card_classGroup p).mp hreg
  let q' : ℕ → 𝓞 K := fun j ↦ if j = 0 then (↑u⁻¹ : 𝓞 K) * q 0 else q j
  have hcop_q' : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j →
      IsCoprime (q' i) (q' j) := by
    intro i hi j hj hij
    dsimp [q']
    split_ifs with hi0 hj0 hj0
    · exact absurd (hi0.trans hj0.symm) hij
    · subst hi0
      exact (isCoprime_mul_unit_left_left (u⁻¹).isUnit (q 0) (q j)).mpr
        (hcop_pair 0 h0_mem j hj hij)
    · subst hj0
      exact (isCoprime_mul_unit_left_right (u⁻¹).isUnit (q i) (q 0)).mpr
        (hcop_pair i hi 0 h0_mem hij)
    · exact hcop_pair i hi j hj hij
  have hprod_q' : ∏ j ∈ Finset.range p, q' j = (π ^ (m - 1) * γ) ^ p := by
    rw [← Finset.mul_prod_erase (Finset.range p) q' h0_mem]
    have hq'0 : q' 0 = (↑u⁻¹ : 𝓞 K) * q 0 := by simp [q']
    have hrest : ∏ j ∈ (Finset.range p).erase 0, q' j =
        ∏ j ∈ (Finset.range p).erase 0, q j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      simp [q', hj0]
    rw [hq'0, hrest, mul_assoc, Finset.mul_prod_erase (Finset.range p) q h0_mem,
      hprod_q, ← mul_assoc, Units.inv_mul, one_mul]
  have hex_q : ∀ j ∈ Finset.range p, ∃ (v : (𝓞 K)ˣ) (δ : 𝓞 K), q j = (v : 𝓞 K) * δ ^ p := by
    intro j hj
    obtain ⟨w, δ, hwδ⟩ :=
      exists_unit_mul_pow_of_prod_eq_pow_of_coprime hreg' hj
        (fun k hk hkj ↦ hcop_q' j hj k hk hkj.symm) hprod_q'
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨u * w, δ, ?_⟩
      have hq'0 : (↑u⁻¹ : 𝓞 K) * q 0 = (w : 𝓞 K) * δ ^ p := by
        simpa [q'] using hwδ
      calc q 0 = (u : 𝓞 K) * ((↑u⁻¹ : 𝓞 K) * q 0) := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
        _ = ((u * w : (𝓞 K)ˣ) : 𝓞 K) * δ ^ p := by rw [hq'0, Units.val_mul, mul_assoc]
    · refine ⟨w, δ, ?_⟩
      simpa [q', hj0] using hwδ
  obtain ⟨v₀, δ₀, hq0⟩ := hex_q 0 h0_mem
  obtain ⟨v₁, δ₁, hq1⟩ := hex_q 1 h1_mem
  obtain ⟨v₂, δ₂, hq2⟩ := hex_q 2 h2_mem
  -- Step 4: Show `δ₀ = π^(m - 1) * γ'` with `γ' ≠ 0` and `¬ π ∣ γ'`.
  let R : 𝓞 K := ∏ j ∈ (Finset.range p).erase 0, q j
  have hπ_not_dvd_R : ¬ π ∣ R := by
    intro hdvd
    obtain ⟨j, hj_mem, hj_dvd⟩ := Prime.exists_mem_finset_dvd hπ_prime hdvd
    exact hnot_dvd_qj j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj_mem))
      (Finset.ne_of_mem_erase hj_mem) hj_dvd
  have hπ_not_dvd_v0R : ¬ π ∣ (v₀ : 𝓞 K) * R := by
    intro hdvd
    rcases hπ_prime.dvd_or_dvd hdvd with hv0 | hR
    · exact hπ_prime.not_isUnit (isUnit_of_dvd_unit hv0 v₀.isUnit)
    · exact hπ_not_dvd_R hR
  have hmul_R : δ₀ ^ p * ((v₀ : 𝓞 K) * R) = π ^ ((m - 1) * p) * ((u : 𝓞 K) * γ ^ p) := by
    calc δ₀ ^ p * ((v₀ : 𝓞 K) * R)
        = ((v₀ : 𝓞 K) * δ₀ ^ p) * R := by ring
      _ = q 0 * R := by rw [← hq0]
      _ = ∏ j ∈ Finset.range p, q j := Finset.mul_prod_erase (Finset.range p) q h0_mem
      _ = (u : 𝓞 K) * (π ^ (m - 1) * γ) ^ p := hprod_q
      _ = π ^ ((m - 1) * p) * ((u : 𝓞 K) * γ ^ p) := by rw [mul_pow, ← pow_mul]; ring
  have hπ_dvd_δ0p : π ^ ((m - 1) * p) ∣ δ₀ ^ p :=
    prime_pow_dvd_of_dvd_mul_left hπ_prime hπ_not_dvd_v0R ((m - 1) * p)
      ⟨(u : 𝓞 K) * γ ^ p, hmul_R⟩
  have hπ_dvd_δ0 : π ^ (m - 1) ∣ δ₀ :=
    prime_pow_dvd_of_pow_mul_dvd_pow hπ_prime hp.out.pos (m - 1) hπ_dvd_δ0p
  obtain ⟨γ', hδ0⟩ := hπ_dvd_δ0
  have hγ'_eq : γ' ^ p * ((v₀ : 𝓞 K) * R) = (u : 𝓞 K) * γ ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero ((m - 1) * p) hπ_prime.ne_zero)
    calc π ^ ((m - 1) * p) * (γ' ^ p * ((v₀ : 𝓞 K) * R))
        = (π ^ (m - 1) * γ') ^ p * ((v₀ : 𝓞 K) * R) := by rw [mul_pow, ← pow_mul]; ring
      _ = δ₀ ^ p * ((v₀ : 𝓞 K) * R) := by rw [← hδ0]
      _ = π ^ ((m - 1) * p) * ((u : 𝓞 K) * γ ^ p) := hmul_R
  have hγ'0 : γ' ≠ 0 := by
    intro h0
    have hzero : (u : 𝓞 K) * γ ^ p = 0 := by
      rw [← hγ'_eq, h0, zero_pow hp.out.ne_zero, zero_mul]
    rcases mul_eq_zero.mp hzero with hu0 | hγp0
    · exact u.ne_zero hu0
    · exact pow_ne_zero p hγ0 hγp0
  have hπγ' : ¬ π ∣ γ' := by
    intro hdvd
    have hπ_dvd_rhs : π ∣ (u : 𝓞 K) * γ ^ p := by
      rw [← hγ'_eq]
      exact dvd_mul_of_dvd_left (dvd_trans hdvd (dvd_pow_self γ' hp.out.ne_zero)) _
    rcases hπ_prime.dvd_or_dvd hπ_dvd_rhs with hπu | hπγp
    · exact hπ_prime.not_isUnit (isUnit_of_dvd_unit hπu u.isUnit)
    · exact hπγ (hπ_prime.dvd_of_dvd_pow hπγp)
  -- Step 5: Linear relation `(1 + η) * q 1 - q 2 = η * q 0`.
  have hlin_q : (1 + η) * q 1 - q 2 = η * q 0 := by
    apply mul_left_cancel₀ hπ_prime.ne_zero
    calc π * ((1 + η) * q 1 - q 2)
        = (1 + η) * (π * q 1) - π * q 2 := by ring
      _ = (1 + η) * (α + η ^ 1 * β₁) - (α + η ^ 2 * β₁) := by rw [← hq 1, ← hq 2]
      _ = η * (α + η ^ 0 * β₁) := by simp; ring
      _ = η * (π * q 0) := by rw [hq 0]
      _ = π * (η * q 0) := by ring
  let u1_add : (𝓞 K)ˣ := (isUnit_one_add_zeta_toInteger hp2 hζ).unit
  have hu1_add : (u1_add : 𝓞 K) = 1 + η := IsUnit.unit_spec _
  let ηu : (𝓞 K)ˣ := primitiveRootUnit' hζ
  have hηu : (ηu : 𝓞 K) = η := coe_primitiveRootUnit' hζ
  let U₁ : (𝓞 K)ˣ := u1_add * v₁
  let U₂ : (𝓞 K)ˣ := -(U₁⁻¹ * v₂)
  let U₀ : (𝓞 K)ˣ := U₁⁻¹ * ηu * v₀
  have hU_rel : δ₁ ^ p + (U₂ : 𝓞 K) * δ₂ ^ p = (U₀ : 𝓞 K) * (π ^ (m - 1) * γ') ^ p := by
    apply mul_left_cancel₀ U₁.ne_zero
    have h1 : (U₁ : 𝓞 K) * (δ₁ ^ p + (U₂ : 𝓞 K) * δ₂ ^ p) =
        (1 + η) * q 1 - q 2 := by
      have hU12 : (U₁ : 𝓞 K) * (U₂ : 𝓞 K) = -(v₂ : 𝓞 K) := by
        simp only [U₂, Units.val_neg, Units.val_mul]
        rw [← mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
      calc (U₁ : 𝓞 K) * (δ₁ ^ p + (U₂ : 𝓞 K) * δ₂ ^ p)
          = (U₁ : 𝓞 K) * δ₁ ^ p + ((U₁ : 𝓞 K) * (U₂ : 𝓞 K)) * δ₂ ^ p := by ring
        _ = (1 + η) * q 1 - q 2 := by
            rw [hU12]
            simp only [U₁, Units.val_mul, hu1_add, hq1, hq2]
            ring
    have h2 : (U₁ : 𝓞 K) * ((U₀ : 𝓞 K) * (π ^ (m - 1) * γ') ^ p) = η * q 0 := by
      have hU10 : (U₁ : 𝓞 K) * (U₀ : 𝓞 K) = η * (v₀ : 𝓞 K) := by
        simp only [U₀, Units.val_mul, hηu]
        calc (U₁ : 𝓞 K) * ((↑U₁⁻¹ : 𝓞 K) * η * (v₀ : 𝓞 K))
            = ((U₁ : 𝓞 K) * (↑U₁⁻¹ : 𝓞 K)) * (η * (v₀ : 𝓞 K)) := by ring
          _ = η * (v₀ : 𝓞 K) := by rw [Units.mul_inv, one_mul]
      calc (U₁ : 𝓞 K) * ((U₀ : 𝓞 K) * (π ^ (m - 1) * γ') ^ p)
          = ((U₁ : 𝓞 K) * (U₀ : 𝓞 K)) * (π ^ (m - 1) * γ') ^ p := by ring
        _ = η * q 0 := by rw [hU10, hq0, hδ0]; ring
    rw [h1, h2, hlin_q]
  -- Step 6: Show `U₂` is congruent to a rational integer modulo `p` and apply `kummers_lemma`.
  have hp_dvd_rhs : (p : 𝓞 K) ∣ δ₁ ^ p + (U₂ : 𝓞 K) * δ₂ ^ p := by
    rw [hU_rel, mul_pow, ← pow_mul]
    have hp_dvd_πp1 : (p : 𝓞 K) ∣ π ^ (p - 1) :=
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).symm.dvd
    have hle : p - 1 ≤ (m - 1) * p := by
      calc p - 1 ≤ 1 * p := by omega
        _ ≤ (m - 1) * p := Nat.mul_le_mul_right p (by omega)
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_trans hp_dvd_πp1 (pow_dvd_pow π hle)) _) _
  obtain ⟨n₁, hn₁⟩ := exists_int_zeta_sub_one_dvd_sub hζ δ₁
  obtain ⟨n₂, hn₂⟩ := exists_int_zeta_sub_one_dvd_sub hζ δ₂
  have hp_δ₁ : (p : 𝓞 K) ∣ δ₁ ^ p - ((n₁ ^ p : ℤ) : 𝓞 K) :=
    prime_dvd_pow_sub_intCast_pow_of_zeta_sub_one_dvd hζ hn₁
  have hp_δ₂ : (p : 𝓞 K) ∣ δ₂ ^ p - ((n₂ ^ p : ℤ) : 𝓞 K) :=
    prime_dvd_pow_sub_intCast_pow_of_zeta_sub_one_dvd hζ hn₂
  have hπδ₂ : ¬ π ∣ δ₂ := by
    intro hdvd
    apply hnot_dvd_qj 2 hp3 (by decide)
    rw [hq2]
    exact dvd_mul_of_dvd_right (dvd_trans hdvd (dvd_pow_self δ₂ hp.out.ne_zero)) _
  have hpn₂ : ¬ (p : ℤ) ∣ n₂ := by
    intro hdvd
    apply hπδ₂
    have hπ_n2 : π ∣ (n₂ : 𝓞 K) := by
      obtain ⟨k, rfl⟩ := hdvd
      push_cast
      exact dvd_mul_of_dvd_left hζ.toInteger_sub_one_dvd_prime' _
    have heq : δ₂ = (δ₂ - (n₂ : 𝓞 K)) + (n₂ : 𝓞 K) := by ring
    rw [heq]
    exact dvd_add hn₂ hπ_n2
  have hcop_n2p : IsCoprime (n₂ ^ p) (p : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hpn₂).symm.pow_left
  obtain ⟨s, t, hst⟩ := hcop_n2p
  have hp_sδ₂ : (p : 𝓞 K) ∣ (s : 𝓞 K) * δ₂ ^ p - 1 := by
    have h1 : (p : 𝓞 K) ∣ (s : 𝓞 K) * (δ₂ ^ p - ((n₂ ^ p : ℤ) : 𝓞 K)) :=
      dvd_mul_of_dvd_right hp_δ₂ _
    have h2 : (p : 𝓞 K) ∣ (s : 𝓞 K) * ((n₂ ^ p : ℤ) : 𝓞 K) - 1 := by
      refine ⟨-(t : 𝓞 K), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → 𝓞 K) hst
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at hcast
      push_cast
      linear_combination hcast
    have heq : (s : 𝓞 K) * δ₂ ^ p - 1 =
        (s : 𝓞 K) * (δ₂ ^ p - ((n₂ ^ p : ℤ) : 𝓞 K)) +
          ((s : 𝓞 K) * ((n₂ ^ p : ℤ) : 𝓞 K) - 1) := by ring
    rw [heq]
    exact dvd_add h1 h2
  have hcong_U₂ : ∃ a : ℤ, (p : 𝓞 K) ∣ (U₂ : 𝓞 K) - (a : 𝓞 K) := by
    refine ⟨-s * n₁ ^ p, ?_⟩
    have heq : (U₂ : 𝓞 K) - ((-s * n₁ ^ p : ℤ) : 𝓞 K) =
        (s : 𝓞 K) * (δ₁ ^ p + (U₂ : 𝓞 K) * δ₂ ^ p) -
          (s : 𝓞 K) * (δ₁ ^ p - ((n₁ ^ p : ℤ) : 𝓞 K)) -
          (U₂ : 𝓞 K) * ((s : 𝓞 K) * δ₂ ^ p - 1) := by
      push_cast
      ring
    rw [heq]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp_dvd_rhs _)
      (dvd_mul_of_dvd_right hp_δ₁ _)) (dvd_mul_of_dvd_right hp_sδ₂ _)
  obtain ⟨w, hw⟩ := kummers_lemma hp2 hζ hreg hcong_U₂
  -- Step 7: Construct `(α', β', γ', u') = (δ₁, (w : 𝓞 K) * δ₂, γ', U₀)`.
  refine ⟨hm2, δ₁, (w : 𝓞 K) * δ₂, γ', U₀, ?_, hπγ', hγ'0, ?_⟩
  · have hcop_q12 : IsCoprime (q 1) (q 2) := hcop_pair 1 h1_mem 2 h2_mem (by decide)
    rw [hq1, hq2] at hcop_q12
    have hcop_pow : IsCoprime (δ₁ ^ p) (δ₂ ^ p) :=
      ((isCoprime_mul_unit_left_left v₁.isUnit _ _).mp
        ((isCoprime_mul_unit_left_right v₂.isUnit _ _).mp hcop_q12))
    have hcop_δ : IsCoprime δ₁ δ₂ :=
      (IsCoprime.pow_iff hp.out.pos hp.out.pos).mp hcop_pow
    exact (isCoprime_mul_unit_left_right w.isUnit δ₁ δ₂).mpr hcop_δ
  · rw [mul_pow, ← Units.val_pow_eq_pow_val, ← hw, hU_rel]

/-- Cyclotomic infinite descent for Case II: for any odd regular prime $p \neq 2$, there is no
solution in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ to
$\alpha^p + \beta^p = (u : \mathcal{O}_{\mathbb{Q}(\zeta_p)}) (\pi^m \gamma)^p$ with
$m \ge 1$, $\mathrm{IsCoprime}\ \alpha\ \beta$, $\pi \nmid \gamma$, and $\gamma \neq 0$. -/
theorem caseII_cyclotomic_descent {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hreg : IsRegularPrime p)
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    1 ≤ m →
    ∀ (α β γ : 𝓞 (CyclotomicField p ℚ)) (u : (𝓞 (CyclotomicField p ℚ))ˣ),
      IsCoprime α β →
      ¬ (hζ.toInteger - 1) ∣ γ →
      γ ≠ 0 →
      α ^ p + β ^ p ≠ (u : 𝓞 (CyclotomicField p ℚ)) * ((hζ.toInteger - 1) ^ m * γ) ^ p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm α β γ u hcop hπγ hγ0 heqn
      obtain ⟨hm2, α', β', γ', u', hcop', hπγ', hγ0', heqn'⟩ :=
        caseII_cyclotomic_descent_step hp2 hreg hζ hm hcop hπγ hγ0 heqn
      exact ih (m - 1) (by omega) (by omega) α' β' γ' u' hcop' hπγ' hγ0' heqn'

/-! ### 2. Case II over $\mathbb{Z}$ and Kummer's Theorem -/

/-- Case II of Fermat's Last Theorem for an odd regular prime $p$ when $\mathrm{IsCoprime}\ a\ b$
and $(p : \mathbb{Z}) \mid c$ with $c \neq 0$. -/
theorem caseII_coprime_dvd_right {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hreg : IsRegularPrime p) {a b c : ℤ} (hc0 : c ≠ 0)
    (hcop : IsCoprime a b) (hpc : (p : ℤ) ∣ c) :
    a ^ p + b ^ p ≠ c ^ p := by
  intro hF
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  set π : 𝓞 K := hζ.toInteger - 1
  have hπ_prime : Prime π := hζ.zeta_sub_one_prime'
  have hcop_OK : IsCoprime (a : 𝓞 K) (b : 𝓞 K) := hcop.map (Int.castRingHom (𝓞 K))
  -- Factor `(c : 𝓞 K) = π^m * γ` with `m ≥ 1`, `γ ≠ 0`, `¬ π ∣ γ`.
  have hc_OK_ne0 : (c : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hc0
  obtain ⟨m, γ, hγ0, hπγ, hc_fac⟩ :=
    exists_eq_pow_mul_not_dvd hπ_prime.not_isUnit (c : 𝓞 K) hc_OK_ne0
  have hπ_dvd_c : π ∣ (c : 𝓞 K) := by
    obtain ⟨k, rfl⟩ := hpc
    push_cast
    exact dvd_mul_of_dvd_left hζ.toInteger_sub_one_dvd_prime' _
  have hm1 : 1 ≤ m := by
    by_contra hlt1
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero, one_mul] at hc_fac
    exact hπγ (hc_fac ▸ hπ_dvd_c)
  -- Apply `caseII_cyclotomic_descent`.
  have heqn : (a : 𝓞 K) ^ p + (b : 𝓞 K) ^ p =
      ((1 : (𝓞 K)ˣ) : 𝓞 K) * (π ^ m * γ) ^ p := by
    rw [Units.val_one, one_mul, ← hc_fac]
    have hcast := congrArg (Int.cast : ℤ → 𝓞 K) hF
    simpa only [Int.cast_add, Int.cast_pow] using hcast
  exact caseII_cyclotomic_descent hp2 hreg hζ m hm1
    (a : 𝓞 K) (b : 𝓞 K) γ 1 hcop_OK hπγ hγ0 heqn

/-- Case II of Fermat's Last Theorem for an odd regular prime $p$ and coprime nonzero integers
$a, b, c \in \mathbb{Z}$ with $(p : \mathbb{Z}) \mid a b c$. -/
theorem caseII_coprime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hreg : IsRegularPrime p) {a b c : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcop : IsCoprime a b) (habc : (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  intro hF
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  rcases hp_int.dvd_or_dvd habc with hab | hpc
  · rcases hp_int.dvd_or_dvd hab with hpa | hpb
    · -- Subcase `p ∣ a`: rewrite as `(-c)^p + b^p = (-a)^p`.
      have hF' : (-c) ^ p + b ^ p = (-a) ^ p := by
        rw [hp_odd.neg_pow, hp_odd.neg_pow]
        linarith
      have hcop' : IsCoprime (-c) b := by
        obtain ⟨s, t, hst⟩ := hcop.pow (m := p) (n := p)
        refine ⟨-s * c ^ (p - 1), (t - s) * b ^ (p - 1), ?_⟩
        have hcp : c ^ (p - 1) * c = c ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        have hbp : b ^ (p - 1) * b = b ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc -s * c ^ (p - 1) * -c + (t - s) * b ^ (p - 1) * b
            = s * (c ^ (p - 1) * c - b ^ (p - 1) * b) + t * (b ^ (p - 1) * b) := by ring
          _ = s * (c ^ p - b ^ p) + t * b ^ p := by rw [hcp, hbp]
          _ = s * a ^ p + t * b ^ p := by rw [← hF, add_sub_cancel_right]
          _ = 1 := hst
      exact caseII_coprime_dvd_right hp2 hreg (neg_ne_zero.mpr ha0) hcop' (dvd_neg.mpr hpa) hF'
    · -- Subcase `p ∣ b`: rewrite as `a^p + (-c)^p = (-b)^p`.
      have hF' : a ^ p + (-c) ^ p = (-b) ^ p := by
        rw [hp_odd.neg_pow, hp_odd.neg_pow]
        linarith
      have hcop' : IsCoprime a (-c) := by
        obtain ⟨s, t, hst⟩ := hcop.pow (m := p) (n := p)
        refine ⟨(s - t) * a ^ (p - 1), -t * c ^ (p - 1), ?_⟩
        have hap : a ^ (p - 1) * a = a ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        have hcp : c ^ (p - 1) * c = c ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc (s - t) * a ^ (p - 1) * a + -t * c ^ (p - 1) * -c
            = s * (a ^ (p - 1) * a) + t * (c ^ (p - 1) * c - a ^ (p - 1) * a) := by ring
          _ = s * a ^ p + t * (c ^ p - a ^ p) := by rw [hap, hcp]
          _ = s * a ^ p + t * b ^ p := by rw [← hF, add_sub_cancel_left]
          _ = 1 := hst
      exact caseII_coprime_dvd_right hp2 hreg (neg_ne_zero.mpr hb0) hcop' (dvd_neg.mpr hpb) hF'
  · -- Subcase `p ∣ c`: apply `caseII_coprime_dvd_right` directly.
    exact caseII_coprime_dvd_right hp2 hreg hc0 hcop hpc hF

/-- Case II of Fermat's Last Theorem for an odd regular prime $p$: for nonzero integers
$a, b, c \in \mathbb{Z}$ with $(p : \mathbb{Z}) \mid a b c$, we have $a^p + b^p \neq c^p$. -/
theorem caseII {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hreg : IsRegularPrime p)
    {a b c : ℤ} (habc0 : a * b * c ≠ 0) (hp_dvd : (p : ℤ) ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  intro hF
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul habc0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul habc0)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul habc0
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
  have ha₀0 : a₀ ≠ 0 := right_ne_zero_of_mul (ha₀ ▸ ha0)
  have hb₀0 : b₀ ≠ 0 := right_ne_zero_of_mul (hb₀ ▸ hb0)
  have hc₀0 : c₀ ≠ 0 := right_ne_zero_of_mul (hc₀ ▸ hc0)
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
  by_cases hp_d : (p : ℤ) ∣ d
  · by_cases hdvd : (p : ℤ) ∣ a₀ * b₀ * c₀
    · exact caseII_coprime hp2 hreg ha₀0 hb₀0 hc₀0 hcop₀ hdvd hF₀
    · exact caseI hreg hdvd hF₀
  · have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hmul : a * b * c = d ^ 3 * (a₀ * b₀ * c₀) := by
      rw [ha₀, hb₀, hc₀]
      ring
    rw [hmul] at hp_dvd
    have hdvd : (p : ℤ) ∣ a₀ * b₀ * c₀ :=
      (hp_int.dvd_or_dvd hp_dvd).resolve_left fun hd3 ↦ hp_d (hp_int.dvd_of_dvd_pow hd3)
    exact caseII_coprime hp2 hreg ha₀0 hb₀0 hc₀0 hcop₀ hdvd hF₀

/-- Case II of Fermat's Last Theorem for an odd regular prime $p$ in the gcd formulation: for
integers $x, y, z \in \mathbb{Z}$ with $x y z \neq 0$ and $\gcd(xyz, p) = p$, we have
$x^p + y^p \neq z^p$. -/
theorem case_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hreg : IsRegularPrime p)
    {x y z : ℤ} (hxyz : x * y * z ≠ 0) (hgcd : (x * y * z).gcd (p : ℤ) = p) :
    x ^ p + y ^ p ≠ z ^ p := by
  refine caseII hp2 hreg hxyz ?_
  have hp_dvd : ((x * y * z).gcd (p : ℤ) : ℤ) ∣ x * y * z := Int.gcd_dvd_left _ _
  rwa [hgcd] at hp_dvd

/-- **Kummer's theorem**: let $p$ be an odd regular prime. Then $x^p + y^p = z^p$ has no solutions
with $x, y, z \in \mathbb{Z}$ and $x y z \neq 0$. -/
theorem kummer_theorem {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hreg : IsRegularPrime p)
    {x y z : ℤ} (hxyz : x * y * z ≠ 0) :
    x ^ p + y ^ p ≠ z ^ p := by
  have hg_dvd : (x * y * z).gcd (p : ℤ) ∣ p := by
    have h := Int.gcd_dvd_right (x * y * z) (p : ℤ)
    exact Int.natCast_dvd_natCast.mp (by simpa using h)
  rcases hp.out.eq_one_or_self_of_dvd _ hg_dvd with hgcd1 | hgcdp
  · exact case_one hp2 hreg hgcd1
  · exact case_two hp2 hreg hxyz hgcdp

/-- **Fermat's Last Theorem for odd regular primes** (`FermatLastTheoremFor p`): for any odd
regular prime $p$, `FermatLastTheoremFor p` holds. -/
theorem fermatLastTheoremFor_of_isRegularPrime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hreg : IsRegularPrime p) :
    FermatLastTheoremFor p := by
  intro a b c ha hb hc hF
  have hcast : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by
    exact_mod_cast hF
  have habc : (a : ℤ) * (b : ℤ) * (c : ℤ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero ha hb) hc
  exact kummer_theorem hp2 hreg habc hcast

end Papers.arxiv_2305_08955
