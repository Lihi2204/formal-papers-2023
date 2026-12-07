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

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Papers.arxiv_2305_08955.CaseIFactors
import Papers.arxiv_2305_08955.Cyclotomic
import Papers.arxiv_2305_08955.Units

/-!
# Cyclotomic Descent Helpers for Case II

This module provides the congruence, divisibility, and quotient-factorization machinery in
$\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ underlying the Case II infinite descent of Theorem 1 (Section 1,
line 122) of Best, Birkbeck, Brasca, and Rodriguez Boidi, *Fermat's Last Theorem for regular primes
(short paper)* (`arXiv:2305.08955v2`).

## Main declarations

- `Papers.arxiv_2305_08955.exists_int_zeta_sub_one_dvd_sub`: every $x \in \mathcal{O}_K$ is
  congruent to a rational integer modulo $\zeta - 1$.
- `Papers.arxiv_2305_08955.prime_dvd_pow_sub_intCast_pow_of_zeta_sub_one_dvd`: congruence
  $x \equiv n \pmod{\zeta - 1}$ implies $x^p \equiv n^p \pmod{p}$.
- `Papers.arxiv_2305_08955.isUnit_one_add_zeta_toInteger`: $1 + \zeta$ is a unit in
  $\mathcal{O}_K$ for odd primes $p \neq 2$.
- `Papers.arxiv_2305_08955.exists_shift_zeta_pow_sq_dvd_add`: shifting $\beta$ by $\zeta^{j_0}$
  forces $(\zeta - 1)^2 \mid \alpha + \beta_1$.
- `Papers.arxiv_2305_08955.exists_quotients_pairwise_coprime`: extracting pairwise coprime
  quotients $q_j = (\alpha + \zeta^j \beta) / (\zeta - 1)$ with product $u (\pi^{m-1} \gamma)^p$.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v2`):

- Section 1, Case II descent preliminaries (line 122): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open scoped NumberField

/-! ### 1. Congruence and Divisibility Helpers in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ -/

/-- Every integer $x \in \mathcal{O}_K$ of a $\{p\}$-cyclotomic extension $K / \mathbb{Q}$ is
congruent modulo $\zeta - 1$ to a rational integer $n \in \mathbb{Z}$. -/
theorem exists_int_zeta_sub_one_dvd_sub {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (x : 𝓞 K) :
    ∃ n : ℤ, hζ.toInteger - 1 ∣ x - (n : 𝓞 K) := by
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  have hmem : x ∈ Algebra.adjoin ℤ ({η} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ rfl
    exact ⟨1, by simp [π]⟩
  · intro r
    exact ⟨r, by simp⟩
  · rintro x₁ x₂ _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    have heq : x₁ + x₂ - ((n₁ + n₂ : ℤ) : 𝓞 K) =
        (x₁ - (n₁ : 𝓞 K)) + (x₂ - (n₂ : 𝓞 K)) := by
      push_cast
      ring
    rw [heq]
    exact dvd_add hn₁ hn₂
  · rintro x₁ x₂ _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨n₁ * n₂, ?_⟩
    have heq : x₁ * x₂ - ((n₁ * n₂ : ℤ) : 𝓞 K) =
        (x₁ - (n₁ : 𝓞 K)) * x₂ + (n₁ : 𝓞 K) * (x₂ - (n₂ : 𝓞 K)) := by
      push_cast
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hn₁ _) (dvd_mul_of_dvd_right hn₂ _)

/-- If $\zeta - 1 \mid x - (n : \mathcal{O}_K)$ for $x \in \mathcal{O}_K$ and $n \in \mathbb{Z}$,
then $(p : \mathcal{O}_K) \mid x^p - (n^p : \mathbb{Z})$. -/
theorem prime_dvd_pow_sub_intCast_pow_of_zeta_sub_one_dvd {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : 𝓞 K} {n : ℤ}
    (hxn : hζ.toInteger - 1 ∣ x - (n : 𝓞 K)) :
    (p : 𝓞 K) ∣ x ^ p - ((n ^ p : ℤ) : 𝓞 K) := by
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  have hη : IsPrimitiveRoot η p := hζ.toInteger_isPrimitiveRoot
  have hfac : x ^ p - (n : 𝓞 K) ^ p =
      ∏ j ∈ Finset.range p, (x - η ^ j * (n : 𝓞 K)) :=
    pow_sub_pow_eq_prod_sub_zeta_pow_mul hp.out.pos hη x (n : 𝓞 K)
  have hdvd_each : ∀ j ∈ Finset.range p, π ∣ x - η ^ j * (n : 𝓞 K) := by
    intro j _
    have heq : x - η ^ j * (n : 𝓞 K) = (x - (n : 𝓞 K)) - (η ^ j - 1) * (n : 𝓞 K) := by ring
    rw [heq]
    refine dvd_sub hxn (dvd_mul_of_dvd_left ?_ _)
    simpa only [one_pow] using sub_dvd_pow_sub_pow η 1 j
  have hπp_dvd : π ^ p ∣ x ^ p - (n : 𝓞 K) ^ p := by
    rw [hfac]
    have hprod :=
      Finset.prod_dvd_prod_of_dvd (fun _ ↦ π) (fun j ↦ x - η ^ j * (n : 𝓞 K)) hdvd_each
    simpa [Finset.prod_const, Finset.card_range] using hprod
  have hp_dvd_πp : (p : 𝓞 K) ∣ π ^ p := by
    have hp_dvd_πp1 : (p : 𝓞 K) ∣ π ^ (p - 1) :=
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).symm.dvd
    exact dvd_trans hp_dvd_πp1 (pow_dvd_pow π (Nat.sub_le p 1))
  have hres := dvd_trans hp_dvd_πp hπp_dvd
  simpa only [Int.cast_pow] using hres

/-- If a prime element $\pi$ of an integral domain $R$ does not divide $y$ and $\pi^n \mid x y$,
then $\pi^n \mid x$. -/
theorem prime_pow_dvd_of_dvd_mul_left {R : Type*} [CommRing R] [IsDomain R]
    {π x y : R} (hπ : Prime π) (hy : ¬ π ∣ y) :
    ∀ n : ℕ, π ^ n ∣ x * y → π ^ n ∣ x
  | 0, _ => by simp
  | n + 1, hdvd => by
      have hπ_dvd_xy : π ∣ x * y :=
        dvd_trans (by simp [pow_succ'] : π ∣ π ^ (n + 1)) hdvd
      have hπ_dvd_x : π ∣ x := (hπ.dvd_or_dvd hπ_dvd_xy).resolve_right hy
      obtain ⟨x', rfl⟩ := hπ_dvd_x
      obtain ⟨c, hc⟩ := hdvd
      have hc' : π * (x' * y) = π * (π ^ n * c) := by
        calc π * (x' * y) = (π * x') * y := by ring
          _ = π ^ (n + 1) * c := hc
          _ = π * (π ^ n * c) := by rw [pow_succ']; ring
      have hdvd' : π ^ n ∣ x' * y := ⟨c, mul_left_cancel₀ hπ.ne_zero hc'⟩
      simpa only [pow_succ'] using
        mul_dvd_mul_left π (prime_pow_dvd_of_dvd_mul_left hπ hy n hdvd')

/-- If $\pi$ is prime in an integral domain $R$ and $p > 0$, then $\pi^{kp} \mid x^p$ implies
$\pi^k \mid x$. -/
theorem prime_pow_dvd_of_pow_mul_dvd_pow {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ : Prime π) {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) {x : R}, π ^ (k * p) ∣ x ^ p → π ^ k ∣ x
  | 0, x, _ => by simp
  | k + 1, x, hdvd => by
      have h1 : π ∣ π ^ ((k + 1) * p) := by
        refine dvd_pow_self π ?_
        positivity
      have hπ_dvd_x : π ∣ x := hπ.dvd_of_dvd_pow (dvd_trans h1 hdvd)
      obtain ⟨x', rfl⟩ := hπ_dvd_x
      obtain ⟨c, hc⟩ := hdvd
      have hc' : π ^ p * x' ^ p = π ^ p * (π ^ (k * p) * c) := by
        calc π ^ p * x' ^ p = (π * x') ^ p := (mul_pow π x' p).symm
          _ = π ^ ((k + 1) * p) * c := hc
          _ = π ^ p * (π ^ (k * p) * c) := by rw [add_mul, one_mul, pow_add]; ring
      have hdvd' : π ^ (k * p) ∣ x' ^ p :=
        ⟨c, mul_left_cancel₀ (pow_ne_zero p hπ.ne_zero) hc'⟩
      have hih := prime_pow_dvd_of_pow_mul_dvd_pow hπ hp k hdvd'
      simpa only [pow_succ'] using mul_dvd_mul_left π hih

/-- Every nonzero element $x$ of a Noetherian integral domain $R$ factors as $x = \pi^m \gamma$
with $\pi \nmid \gamma$ and $\gamma \neq 0$, whenever $\pi \in R$ is not a unit. -/
theorem exists_eq_pow_mul_not_dvd {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {π : R} (hπ : ¬ IsUnit π) :
    ∀ (x : R), x ≠ 0 → ∃ (m : ℕ) (γ : R), γ ≠ 0 ∧ ¬ π ∣ γ ∧ x = π ^ m * γ := by
  intro x
  refine (wellFounded_dvdNotUnit (α := R)).induction
    (C := fun y ↦ y ≠ 0 → ∃ (m : ℕ) (γ : R), γ ≠ 0 ∧ ¬ π ∣ γ ∧ y = π ^ m * γ)
    x fun y ih hy0 ↦ ?_
  by_cases hdiv : π ∣ y
  · obtain ⟨z, rfl⟩ := hdiv
    have hz0 : z ≠ 0 := right_ne_zero_of_mul hy0
    have hdnu : DvdNotUnit z (π * z) := ⟨hz0, π, hπ, mul_comm π z⟩
    obtain ⟨m, γ, hγ0, hπγ, rfl⟩ := ih z hdnu hz0
    exact ⟨m + 1, γ, hγ0, hπγ, by rw [pow_succ']; ring⟩
  · exact ⟨0, y, hy0, hdiv, by simp⟩

/-- In a $\{p\}$-cyclotomic extension $K / \mathbb{Q}$ for an odd prime $p \neq 2$, the element
$1 + \zeta \in \mathcal{O}_K$ is a unit. -/
theorem isUnit_one_add_zeta_toInteger {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    IsUnit (1 + hζ.toInteger : 𝓞 K) := by
  set η : 𝓞 K := hζ.toInteger
  have hcop2 : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hdvd).symm
  obtain ⟨u, hu⟩ :=
    hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime hcop2
  have hmul : (η - 1) * (u : 𝓞 K) = (η - 1) * (1 + η) := by
    calc (η - 1) * (u : 𝓞 K) = η ^ 2 - 1 := hu
      _ = (η - 1) * (1 + η) := by ring
  have heq : (u : 𝓞 K) = 1 + η :=
    mul_left_cancel₀ hζ.zeta_sub_one_prime'.ne_zero hmul
  exact heq ▸ u.isUnit

/-! ### 2. Shifting and Pairwise-Coprime Quotient Factorization -/

/-- Shifting $\beta$ by a power of $\eta = \zeta_p$: for any odd prime $p$ and any solution to
$\alpha^p + \beta^p = (u : \mathcal{O}_K) (\pi^m \gamma)^p$ with $m \ge 1$ and
$\mathrm{IsCoprime}\ \alpha\ \beta$, there exists $\beta_1 = \eta^{j_0} \beta$ preserving the
equation and coprimality while ensuring $\pi \nmid \beta_1$ and $\pi^2 \mid \alpha + \beta_1$. -/
theorem exists_shift_zeta_pow_sq_dvd_add {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {m : ℕ} (hm : 1 ≤ m) {α β γ : 𝓞 K} {u : (𝓞 K)ˣ}
    (hcop : IsCoprime α β)
    (heqn : α ^ p + β ^ p = (u : 𝓞 K) * ((hζ.toInteger - 1) ^ m * γ) ^ p) :
    ∃ β₁ : 𝓞 K,
      IsCoprime α β₁ ∧
      ¬ (hζ.toInteger - 1) ∣ β₁ ∧
      (hζ.toInteger - 1) ^ 2 ∣ α + β₁ ∧
      α ^ p + β₁ ^ p = (u : 𝓞 K) * ((hζ.toInteger - 1) ^ m * γ) ^ p := by
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  have hη : IsPrimitiveRoot η p := hζ.toInteger_isPrimitiveRoot
  have hπ_prime : Prime π := hζ.zeta_sub_one_prime'
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  -- Step 1: `π` divides `∏ j < p, (α + η^j β)`, hence divides `α + β`, so `¬ π ∣ β`.
  have hprod : ∏ j ∈ Finset.range p, (α + η ^ j * β) =
      (u : 𝓞 K) * (π ^ m * γ) ^ p := by
    rw [← pow_add_pow_eq_prod_add_zeta_pow_mul hp_odd hη α β, heqn]
  have hπ_dvd_prod : π ∣ ∏ j ∈ Finset.range p, (α + η ^ j * β) := by
    rw [hprod, mul_pow, ← pow_mul]
    have hmp_pos : 0 < m * p := Nat.mul_pos (by omega) hp.out.pos
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self π hmp_pos.ne') _) _
  obtain ⟨j₁, _, hj₁⟩ := Prime.exists_mem_finset_dvd hπ_prime hπ_dvd_prod
  have hπ_dvd_add : π ∣ α + β := by
    have heq : α + β = (α + η ^ j₁ * β) - (η ^ j₁ - 1) * β := by ring
    rw [heq]
    refine dvd_sub hj₁ (dvd_mul_of_dvd_left ?_ _)
    simpa only [one_pow] using sub_dvd_pow_sub_pow η 1 j₁
  have hπβ : ¬ π ∣ β := by
    intro hdvd
    have hπα : π ∣ α := by
      have heq : α = (α + β) - β := by ring
      rw [heq]
      exact dvd_sub hπ_dvd_add hdvd
    exact hπ_prime.not_isUnit (hcop.isUnit_of_dvd' hπα hdvd)
  obtain ⟨q₀, hq₀⟩ := hπ_dvd_add
  -- Step 2: Find `a₀, b₀ ∈ ℤ` with `π ∣ q₀ - a₀` and `π ∣ β - b₀`.
  obtain ⟨a₀, ha₀⟩ := exists_int_zeta_sub_one_dvd_sub hζ q₀
  obtain ⟨b₀, hb₀⟩ := exists_int_zeta_sub_one_dvd_sub hζ β
  have hpb₀ : ¬ (p : ℤ) ∣ b₀ := by
    intro hdvd
    apply hπβ
    have hπ_dvd_p : π ∣ (p : 𝓞 K) := hζ.toInteger_sub_one_dvd_prime'
    have hπ_dvd_b₀ : π ∣ (b₀ : 𝓞 K) := by
      obtain ⟨k, rfl⟩ := hdvd
      push_cast
      exact dvd_mul_of_dvd_left hπ_dvd_p _
    have heq : β = (β - (b₀ : 𝓞 K)) + (b₀ : 𝓞 K) := by ring
    rw [heq]
    exact dvd_add hb₀ hπ_dvd_b₀
  have hb₀_zmod : (b₀ : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd b₀ p).not.mpr hpb₀
  let j₀ : ℕ := (- (a₀ : ZMod p) * (b₀ : ZMod p)⁻¹).val
  have hj₀_zmod : ((a₀ + (j₀ : ℤ) * b₀ : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc,
       inv_mul_cancel₀ hb₀_zmod, mul_one, add_neg_cancel]
  have hp_dvd_lin : (p : ℤ) ∣ a₀ + (j₀ : ℤ) * b₀ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hj₀_zmod
  have hπ_dvd_lin : π ∣ (a₀ : 𝓞 K) + (j₀ : 𝓞 K) * (b₀ : 𝓞 K) := by
    obtain ⟨k, hk⟩ := hp_dvd_lin
    have hcast := congrArg (Int.cast : ℤ → 𝓞 K) hk
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
    rw [hcast]
    exact dvd_mul_of_dvd_left hζ.toInteger_sub_one_dvd_prime' _
  -- Step 3: Show `π^2 ∣ α + η^j₀ * β`.
  have hgeom : ∃ s : 𝓞 K, η ^ j₀ - 1 = π * ((j₀ : 𝓞 K) + π * s) := by
    induction j₀ with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        obtain ⟨s, hs⟩ := ih
        refine ⟨(k : 𝓞 K) + (1 + π) * s, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        calc η ^ (k + 1) - 1
            = (1 + π) * (η ^ k - 1) + π := by dsimp [π]; ring
          _ = (1 + π) * (π * ((k : 𝓞 K) + π * s)) + π := by rw [hs]
          _ = π * ((k : 𝓞 K) + 1 + π * ((k : 𝓞 K) + (1 + π) * s)) := by ring
  obtain ⟨s, hs⟩ := hgeom
  refine ⟨η ^ j₀ * β, ?_, ?_, ?_, ?_⟩
  · have hunit : IsUnit (η ^ j₀) := (hη.isUnit hp.out.ne_zero).pow j₀
    exact (isCoprime_mul_unit_left_right hunit α β).mpr hcop
  · intro hdvd
    apply hπβ
    let w : (𝓞 K)ˣ := (primitiveRootUnit' hζ) ^ j₀
    have hw : (w : 𝓞 K) = η ^ j₀ := by simp [w, coe_primitiveRootUnit', η]
    have hmul : β = (↑w⁻¹ : 𝓞 K) * (η ^ j₀ * β) := by
      rw [← mul_assoc, ← hw, Units.inv_mul, one_mul]
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd _
  · have hdecomp : α + η ^ j₀ * β =
        π * ((q₀ - (a₀ : 𝓞 K)) + (j₀ : 𝓞 K) * (β - (b₀ : 𝓞 K)) +
          ((a₀ : 𝓞 K) + (j₀ : 𝓞 K) * (b₀ : 𝓞 K)) + π * s * β) := by
      calc α + η ^ j₀ * β
          = (α + β) + (η ^ j₀ - 1) * β := by ring
        _ = π * q₀ + (π * ((j₀ : 𝓞 K) + π * s)) * β := by rw [hq₀, hs]
        _ = π * ((q₀ - (a₀ : 𝓞 K)) + (j₀ : 𝓞 K) * (β - (b₀ : 𝓞 K)) +
              ((a₀ : 𝓞 K) + (j₀ : 𝓞 K) * (b₀ : 𝓞 K)) + π * s * β) := by ring
    rw [hdecomp, sq]
    refine mul_dvd_mul_left π ?_
    refine dvd_add (dvd_add (dvd_add ha₀ (dvd_mul_of_dvd_right hb₀ _)) hπ_dvd_lin) ?_
    exact ⟨s * β, by ring⟩
  · have hpow : (η ^ j₀ * β) ^ p = β ^ p := by
      rw [mul_pow, ← pow_mul, mul_comm j₀ p, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    rw [hpow, heqn]

/-- When $\pi^2 \mid \alpha + \beta$, $\pi \nmid \beta$, $\mathrm{IsCoprime}\ \alpha\ \beta$, and
$\alpha^p + \beta^p = (u : \mathcal{O}_K) (\pi^m \gamma)^p$ with $m \ge 1$, there exist
quotients $q_0, \dots, q_{p-1} \in \mathcal{O}_K$ satisfying $\alpha + \eta^j \beta = \pi q_j$,
$\pi \mid q_0$, $\pi \nmid q_j$ for $1 \le j < p$, pairwise coprimality, and
$\prod_{j < p} q_j = (u : \mathcal{O}_K) (\pi^{m-1} \gamma)^p$. -/
theorem exists_quotients_pairwise_coprime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {m : ℕ} (hm : 1 ≤ m) {α β γ : 𝓞 K} {u : (𝓞 K)ˣ}
    (hcop : IsCoprime α β) (hπβ : ¬ (hζ.toInteger - 1) ∣ β)
    (hπsq : (hζ.toInteger - 1) ^ 2 ∣ α + β)
    (heqn : α ^ p + β ^ p = (u : 𝓞 K) * ((hζ.toInteger - 1) ^ m * γ) ^ p) :
    ∃ q : ℕ → 𝓞 K,
      (∀ j, α + hζ.toInteger ^ j * β = (hζ.toInteger - 1) * q j) ∧
      (hζ.toInteger - 1) ∣ q 0 ∧
      (∀ j < p, j ≠ 0 → ¬ (hζ.toInteger - 1) ∣ q j) ∧
      (∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j → IsCoprime (q i) (q j)) ∧
      ∏ j ∈ Finset.range p, q j = (u : 𝓞 K) * ((hζ.toInteger - 1) ^ (m - 1) * γ) ^ p := by
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  have hη : IsPrimitiveRoot η p := hζ.toInteger_isPrimitiveRoot
  have hπ_prime : Prime π := hζ.zeta_sub_one_prime'
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hdvd_each : ∀ j : ℕ, π ∣ α + η ^ j * β := by
    intro j
    have hπ_dvd_add : π ∣ α + β := dvd_trans (dvd_pow_self π (by decide : 2 ≠ 0)) hπsq
    have heq : α + η ^ j * β = (α + β) + (η ^ j - 1) * β := by ring
    rw [heq]
    refine dvd_add hπ_dvd_add (dvd_mul_of_dvd_left ?_ _)
    simpa only [one_pow] using sub_dvd_pow_sub_pow η 1 j
  choose q hq using hdvd_each
  have hπ_q0 : π ∣ q 0 := by
    obtain ⟨c, hc⟩ := hπsq
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hπ_prime.ne_zero
    calc π * q 0 = α + η ^ 0 * β := (hq 0).symm
      _ = α + β := by simp
      _ = π ^ 2 * c := hc
      _ = π * (π * c) := by ring
  -- Linear relations between `q i` and `q j` for `i < j < p`.
  have hrel_lt : ∀ {i j : ℕ}, i < j → j < p →
      ∃ (u₁ u₂ : (𝓞 K)ˣ),
        q j - q i = (u₁ : 𝓞 K) * β ∧
        q j - η ^ (j - i) * q i = (u₂ : 𝓞 K) * α := by
    intro i j hij hjp
    have hji_pos : 0 < j - i := by omega
    have hji_lt : j - i < p := by omega
    have hcop_ji : (j - i).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hji_pos hji_lt)).symm
    obtain ⟨w, hw⟩ :=
      hη.associated_sub_one_pow_sub_one_of_coprime hcop_ji
    let ηu : (𝓞 K)ˣ := primitiveRootUnit' hζ
    have hηu_val : (ηu : 𝓞 K) = η := coe_primitiveRootUnit' hζ
    have hpow_add : η ^ i * η ^ (j - i) = η ^ j := by
      rw [← pow_add, Nat.add_sub_of_le hij.le]
    refine ⟨ηu ^ i * w, -w, ?_, ?_⟩
    · apply mul_left_cancel₀ hπ_prime.ne_zero
      calc π * (q j - q i)
          = π * q j - π * q i := by ring
        _ = (α + η ^ j * β) - (α + η ^ i * β) := by rw [← hq j, ← hq i]
        _ = η ^ i * (η ^ (j - i) - 1) * β := by
            calc (α + η ^ j * β) - (α + η ^ i * β)
                = (η ^ j - η ^ i) * β := by ring
              _ = (η ^ i * η ^ (j - i) - η ^ i) * β := by rw [hpow_add]
              _ = η ^ i * (η ^ (j - i) - 1) * β := by ring
        _ = η ^ i * (π * (w : 𝓞 K)) * β := by rw [← hw]
        _ = π * (((ηu ^ i * w : (𝓞 K)ˣ) : 𝓞 K) * β) := by
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, hηu_val]
            ring
    · apply mul_left_cancel₀ hπ_prime.ne_zero
      calc π * (q j - η ^ (j - i) * q i)
          = π * q j - η ^ (j - i) * (π * q i) := by ring
        _ = (α + η ^ j * β) - η ^ (j - i) * (α + η ^ i * β) := by rw [← hq j, ← hq i]
        _ = - (η ^ (j - i) - 1) * α := by
            calc (α + η ^ j * β) - η ^ (j - i) * (α + η ^ i * β)
                = - (η ^ (j - i) - 1) * α + (η ^ j - η ^ i * η ^ (j - i)) * β := by ring
              _ = - (η ^ (j - i) - 1) * α := by rw [hpow_add, sub_self, zero_mul, add_zero]
        _ = - (π * (w : 𝓞 K)) * α := by rw [← hw]
        _ = π * (((-w : (𝓞 K)ˣ) : 𝓞 K) * α) := by
            simp only [Units.val_neg]
            ring
  have hnot_dvd_qj : ∀ j < p, j ≠ 0 → ¬ π ∣ q j := by
    intro j hjp hj0 hdvd
    obtain ⟨u₁, -, hu₁, -⟩ := hrel_lt (Nat.pos_of_ne_zero hj0) hjp
    apply hπβ
    have hπ_dvd_diff : π ∣ (u₁ : 𝓞 K) * β := hu₁ ▸ dvd_sub hdvd hπ_q0
    have heq : β = (↑u₁⁻¹ : 𝓞 K) * ((u₁ : 𝓞 K) * β) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [heq]
    exact dvd_mul_of_dvd_right hπ_dvd_diff _
  have hcop_lt : ∀ {i j : ℕ}, i < j → j < p → IsCoprime (q i) (q j) := by
    intro i j hij hjp
    obtain ⟨u₁, u₂, hu₁, hu₂⟩ := hrel_lt hij hjp
    obtain ⟨s, t, hst⟩ := hcop
    have hα_eq : α = (↑u₂⁻¹ : 𝓞 K) * (q j - η ^ (j - i) * q i) := by
      rw [hu₂, ← mul_assoc, Units.inv_mul, one_mul]
    have hβ_eq : β = (↑u₁⁻¹ : 𝓞 K) * (q j - q i) := by
      rw [hu₁, ← mul_assoc, Units.inv_mul, one_mul]
    refine ⟨-(s * (↑u₂⁻¹ : 𝓞 K) * η ^ (j - i) + t * (↑u₁⁻¹ : 𝓞 K)),
      s * (↑u₂⁻¹ : 𝓞 K) + t * (↑u₁⁻¹ : 𝓞 K), ?_⟩
    calc -(s * (↑u₂⁻¹ : 𝓞 K) * η ^ (j - i) + t * (↑u₁⁻¹ : 𝓞 K)) * q i +
          (s * (↑u₂⁻¹ : 𝓞 K) + t * (↑u₁⁻¹ : 𝓞 K)) * q j
        = s * ((↑u₂⁻¹ : 𝓞 K) * (q j - η ^ (j - i) * q i)) +
            t * ((↑u₁⁻¹ : 𝓞 K) * (q j - q i)) := by ring
      _ = s * α + t * β := by rw [← hα_eq, ← hβ_eq]
      _ = 1 := hst
  have hcop_pair : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j →
      IsCoprime (q i) (q j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcop_lt hlt hj
    · exact (hcop_lt hgt hi).symm
  have hprod_q : ∏ j ∈ Finset.range p, q j =
      (u : 𝓞 K) * (π ^ (m - 1) * γ) ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero p hπ_prime.ne_zero)
    have h1 : π ^ p * ∏ j ∈ Finset.range p, q j =
        ∏ j ∈ Finset.range p, (π * q j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h2 : ∏ j ∈ Finset.range p, (π * q j) =
        ∏ j ∈ Finset.range p, (α + η ^ j * β) :=
      Finset.prod_congr rfl fun j _ ↦ (hq j).symm
    have h3 : ∏ j ∈ Finset.range p, (α + η ^ j * β) =
        (u : 𝓞 K) * (π ^ m * γ) ^ p := by
      rw [← pow_add_pow_eq_prod_add_zeta_pow_mul hp_odd hη α β, heqn]
    have hm_split : π ^ m = π * π ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    calc π ^ p * ∏ j ∈ Finset.range p, q j
        = (u : 𝓞 K) * (π ^ m * γ) ^ p := by rw [h1, h2, h3]
      _ = (u : 𝓞 K) * (π * (π ^ (m - 1) * γ)) ^ p := by rw [hm_split, mul_assoc]
      _ = π ^ p * ((u : 𝓞 K) * (π ^ (m - 1) * γ) ^ p) := by rw [mul_pow]; ring
  exact ⟨q, hq, hπ_q0, hnot_dvd_qj, hcop_pair, hprod_q⟩

end Papers.arxiv_2305_08955
