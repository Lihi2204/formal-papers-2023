module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis H. Gallardo, Olivier Rahavandrainy,
   "On odd perfect numbers of special forms", arXiv:2304.04109v1,
   https://arxiv.org/abs/2304.04109. Original paper copyright (c) 2023 Luis H. Gallardo,
   Olivier Rahavandrainy, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Iterated $\Phi_3$ Prime Divisors, Good Primes, and Small-Prime Verification

Formalizes the definitions, elementary claim, examples, open conjecture, and computational
proposition from Section 1 of L. H. Gallardo and O. Rahavandrainy, *On odd perfect numbers of
special forms*, `arXiv:2304.04109v1` (*Aportaciones Matemáticas Investigación* 20, 2011, 109–115),
stated directly on the canonical carriers of
`PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree`.

## Main declarations

- `Papers.arxiv_2304_04109.InSigmaSet`: the target residue set
  $\Sigma = \{p \text{ prime} : p \equiv 2 \text{ or } 4 \pmod 7\}$.
- `Papers.arxiv_2304_04109.primeStep`, `Papers.arxiv_2304_04109.iterPrimeSet`,
  `Papers.arxiv_2304_04109.IsGoodPrime`, `Papers.arxiv_2304_04109.AllPrimesGtSevenGood`:
  paper-scoped abbreviations and equivalences matching `Nat.cyclotomicThreePrimeStep`,
  `Nat.cyclotomicThreeIter`, `Nat.IsCyclotomicThreeGood`, and `Nat.CyclotomicThreeGoodConjecture`.
- `Papers.arxiv_2304_04109.claim_1_3_not_cyclotomicThree_eq_three_pow`,
  `Papers.arxiv_2304_04109.primeStep_nonempty_of_prime`: Section 1 claim that
  $\Phi_3(x) \ne 3^m$ for primes $x$ and hence $T(x) \ne \emptyset$.
- `Papers.arxiv_2304_04109.isGoodPrime_thirty_one`,
  `Papers.arxiv_2304_04109.isGoodPrime_thirteen`: explicit step chains for $31$ and $13$.
- `Papers.arxiv_2304_04109.proposition_1_3`: Proposition 1.3, proving
  unconditionally that every prime $p$ with $7 < p < 160$ is good.

## Source correspondence

- `main.tex` (`arXiv:2304.04109v1`):
  - Section 1 definitions (`\label{intro}`, lines 218–224): `InSigmaSet`, `primeStep`,
    `iterPrimeSet`, `IsGoodPrime`
  - Claim (`\label{1.3}`, lines 225–230): `claim_1_3_not_cyclotomicThree_eq_three_pow`,
    `primeStep_nonempty_of_prime`
  - Section 1 examples (lines 232–248): `isGoodPrime_thirty_one`, `isGoodPrime_thirteen`
  - Proposition (`\label{P1.5}`, lines 278–284): `proposition_1_3`
  - Conjecture (`\label{C1.6}`, lines 286–289): `AllPrimesGtSevenGood`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_04109

/-- The target residue class set $\Sigma = \{p \text{ prime} : p \bmod 7 \in \{2, 4\}\}$. -/
def InSigmaSet (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 2 ∨ p % 7 = 4)

/-- Definitional unfolding of `InSigmaSet`. -/
theorem inSigmaSet_def (p : ℕ) : InSigmaSet p = (p.Prime ∧ (p % 7 = 2 ∨ p % 7 = 4)) :=
  rfl

@[simp, grind =]
theorem inSigmaSet_iff {p : ℕ} : InSigmaSet p ↔ p.Prime ∧ (p % 7 = 2 ∨ p % 7 = 4) :=
  Iff.rfl

/-- The one-step $\Phi_3$ prime-divisor operator $T(x) = \{q \text{ prime} : q \ne 3 \land
q \mid \Phi_3(x)\}$, identified with `Nat.cyclotomicThreePrimeStep`. -/
noncomputable abbrev primeStep (x : ℕ) : Finset ℕ :=
  PaperLib.Nat.cyclotomicThreePrimeStep x

/-- The cumulative $n$-step $\Phi_3$ prime-divisor set $S_n(p)$, identified with
`PaperLib.Nat.cyclotomicThreeIter`. -/
noncomputable abbrev iterPrimeSet (n p : ℕ) : Finset ℕ :=
  PaperLib.Nat.cyclotomicThreeIter n p

/-- Gallardo–Rahavandrainy good-prime predicate: a prime $p > 7$ is *good* if some iterate
$S_n(p)$ meets $\Sigma$. Identified with `PaperLib.Nat.IsCyclotomicThreeGood`. -/
abbrev IsGoodPrime (p : ℕ) : Prop :=
  PaperLib.Nat.IsCyclotomicThreeGood p

/-- Conjecture: every prime number $p > 7$ is good. Identified with
`PaperLib.Nat.CyclotomicThreeGoodConjecture`. -/
abbrev AllPrimesGtSevenGood : Prop :=
  PaperLib.Nat.CyclotomicThreeGoodConjecture

/-- Equivalence between `IsGoodPrime p` and the set-intersection formulation
$p.\mathrm{Prime} \land 7 < p \land \exists n, \exists q \in S_n(p), q \in \Sigma$. -/
theorem isGoodPrime_iff_exists_mem_sigmaSet {p : ℕ} :
    IsGoodPrime p ↔
      p.Prime ∧ 7 < p ∧ ∃ n : ℕ, ∃ q ∈ iterPrimeSet n p, InSigmaSet q := by
  rw [IsGoodPrime, PaperLib.Nat.isCyclotomicThreeGood_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨n, q, hq, hmod⟩
    exact ⟨n, q, hq, PaperLib.Nat.prime_of_mem_cyclotomicThreeIter hp hq, hmod⟩
  · rintro ⟨n, q, hq, _, hmod⟩
    exact ⟨n, q, hq, hmod⟩

/-- Section 1 Claim: there exists no prime number $x$ and integer $m$
such that $\Phi_3(x) = 3^m$ (generalizing $m > 0$ to all $m \in \mathbb{N}$). -/
theorem claim_1_3_not_cyclotomicThree_eq_three_pow {x m : ℕ} (hx : x.Prime) :
    Nat.cyclotomicEval 3 x ≠ 3 ^ m :=
  PaperLib.Nat.Prime.cyclotomicEval_three_ne_three_pow hx

/-- Consequence of Claim: for every prime $x$, the set $T(x)$ of prime divisors
$q \ne 3$ of $\Phi_3(x)$ is nonempty. -/
theorem primeStep_nonempty_of_prime {x : ℕ} (hx : x.Prime) : (primeStep x).Nonempty :=
  PaperLib.Nat.cyclotomicThreePrimeStep_nonempty hx.two_le

private def fastModPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, m => acc % m
  | fuel + 1, acc, a, e, m =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * a) % m else acc % m
      fastModPowAux fuel acc' ((a * a) % m) (e / 2) m

private lemma natCast_fastModPowAux {fuel acc a e m : ℕ} (he : e < 2 ^ fuel) :
    ((fastModPowAux fuel acc a e m : ℕ) : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing acc a e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [fastModPowAux]
  | succ fuel ih =>
    simp only [fastModPowAux]
    split_ifs with he0 hodd
    · subst he0
      simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have hk : 2 * (e / 2) + 1 = e := by omega
      rw [ih hlt]
      simp only [ZMod.natCast_mod]
      push_cast
      calc
        ((acc : ZMod m) * (a : ZMod m)) * ((a : ZMod m) * (a : ZMod m)) ^ (e / 2)
            = (acc : ZMod m) * ((a : ZMod m) * ((a : ZMod m) ^ 2) ^ (e / 2)) := by ring
        _ = (acc : ZMod m) * ((a : ZMod m) * (a : ZMod m) ^ (2 * (e / 2))) := by rw [← pow_mul]
        _ = (acc : ZMod m) * (a : ZMod m) ^ (2 * (e / 2) + 1) := by rw [← pow_succ']
        _ = (acc : ZMod m) * (a : ZMod m) ^ e := by rw [hk]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have hk : 2 * (e / 2) = e := by omega
      rw [ih hlt]
      simp only [ZMod.natCast_mod]
      push_cast
      calc
        (acc : ZMod m) * ((a : ZMod m) * (a : ZMod m)) ^ (e / 2)
            = (acc : ZMod m) * ((a : ZMod m) ^ 2) ^ (e / 2) := by ring
        _ = (acc : ZMod m) * (a : ZMod m) ^ (2 * (e / 2)) := by rw [← pow_mul]
        _ = (acc : ZMod m) * (a : ZMod m) ^ e := by rw [hk]

private lemma natCast_pow_eq_fastModPowAux (a e m : ℕ) (he : e < 2 ^ 45) :
    ((a : ℕ) : ZMod m) ^ e = ((fastModPowAux 45 1 a e m : ℕ) : ZMod m) := by
  simpa using (natCast_fastModPowAux (acc := 1) he).symm

private lemma natCast_zmod_eq_one_iff {x m : ℕ} (hm : 1 < m) :
    ((x : ℕ) : ZMod m) = 1 ↔ x % m = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm]

private lemma natCast_zmod_ne_one_iff {x m : ℕ} (hm : 1 < m) :
    ((x : ℕ) : ZMod m) ≠ 1 ↔ x % m ≠ 1 :=
  not_iff_not.mpr (natCast_zmod_eq_one_iff hm)

private lemma prime_3348577 : Nat.Prime 3348577 := by
  refine lucas_primality 3348577 ((13 : ℕ) : ZMod 3348577) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 3348577 - 1 = 2 ^ 5 * 3 ^ 2 * 7 * 11 * 151 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 7, 11, 151} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h151
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h11
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h7
          · rcases hq.dvd_mul.mp hdvd3 with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
              simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h151
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_3737657091169 : Nat.Prime 3737657091169 := by
  refine lucas_primality 3737657091169 ((37 : ℕ) : ZMod 3737657091169) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 3737657091169 - 1 = 2 ^ 5 * 3 ^ 2 * 7 * 11 * 13 * 19 * 151 * 4519 := by
      norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 7, 11, 13, 19, 151, 4519} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h4519
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h151
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h19
          · rcases hq.dvd_mul.mp hdvd3 with hdvd4 | h13
            · rcases hq.dvd_mul.mp hdvd4 with hdvd5 | h11
              · rcases hq.dvd_mul.mp hdvd5 with hdvd6 | h7
                · rcases hq.dvd_mul.mp hdvd6 with h2 | h3
                  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
                    simp [this]
                  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
                    simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
                simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h151
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4519
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_1674289 : Nat.Prime 1674289 := by
  refine lucas_primality 1674289 ((26 : ℕ) : ZMod 1674289) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 1674289 - 1 = 2 ^ 4 * 3 ^ 2 * 7 * 11 * 151 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 7, 11, 151} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h151
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h11
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h7
          · rcases hq.dvd_mul.mp hdvd3 with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
              simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h151
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_934415109937 : Nat.Prime 934415109937 := by
  refine lucas_primality 934415109937 ((15 : ℕ) : ZMod 934415109937) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 934415109937 - 1 = 2 ^ 4 * 3 ^ 2 * 7 * 11 * 43 * 151 * 12979 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 7, 11, 43, 151, 12979} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h12979
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h151
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h43
          · rcases hq.dvd_mul.mp hdvd3 with hdvd4 | h11
            · rcases hq.dvd_mul.mp hdvd4 with hdvd5 | h7
              · rcases hq.dvd_mul.mp hdvd5 with h2 | h3
                · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
                  simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
                simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h43
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h151
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h12979
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma good_of_mod_seven {p : ℕ} (hp : p.Prime) (h7 : 7 < p)
    (hmod : p % 7 = 2 ∨ p % 7 = 4) : IsGoodPrime p :=
  PaperLib.Nat.isCyclotomicThreeGood_of_mod_seven hp h7 hmod

private lemma step_of_dvd {x q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hdvd : q ∣ x ^ 2 + x + 1) : q ∈ primeStep x := by
  rw [primeStep, PaperLib.Nat.mem_cyclotomicThreePrimeStep_iff, PaperLib.Nat.cyclotomicEval_three]
  exact ⟨hq, hq3, hdvd⟩

private lemma good_of_step_good {p q : ℕ} (hp : p.Prime) (h7 : 7 < p) (hq : q.Prime)
    (hq3 : q ≠ 3) (hdvd : q ∣ p ^ 2 + p + 1) (hgood : IsGoodPrime q) : IsGoodPrime p :=
  PaperLib.Nat.isCyclotomicThreeGood_of_mem_step hp h7 (step_of_dvd hq hq3 hdvd) hgood

/-- Example in Section 1: $31$ is good since $331 \in T(31)$ and $331 \equiv 2 \pmod 7$. -/
theorem isGoodPrime_thirty_one : IsGoodPrime 31 :=
  PaperLib.Nat.isCyclotomicThreeGood_thirty_one

/-- Example in Section 1: $13$ is good via the explicit $7$-step chain
$13 \to 61 \to 97 \to 3169 \to 3348577 \to 3737657091169 \to 181 \to 79$ with
$79 \equiv 2 \pmod 7$. -/
theorem isGoodPrime_thirteen : IsGoodPrime 13 := by
  have h13 : Nat.Prime 13 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  have h3169 : Nat.Prime 3169 := by norm_num
  have h181 : Nat.Prime 181 := by norm_num
  have h79 : Nat.Prime 79 := by norm_num
  have g79 : IsGoodPrime 79 := good_of_mod_seven h79 (by decide) (Or.inl (by decide))
  have g181 : IsGoodPrime 181 :=
    good_of_step_good h181 (by decide) h79 (by decide) (by norm_num) g79
  have g3737657091169 : IsGoodPrime 3737657091169 :=
    good_of_step_good prime_3737657091169 (by decide) h181 (by decide) (by norm_num) g181
  have g3348577 : IsGoodPrime 3348577 :=
    good_of_step_good prime_3348577 (by decide) prime_3737657091169 (by decide) (by norm_num)
      g3737657091169
  have g3169 : IsGoodPrime 3169 :=
    good_of_step_good h3169 (by decide) prime_3348577 (by decide) (by norm_num) g3348577
  have g97 : IsGoodPrime 97 :=
    good_of_step_good h97 (by decide) h3169 (by decide) (by norm_num) g3169
  have g61 : IsGoodPrime 61 :=
    good_of_step_good h61 (by decide) h97 (by decide) (by norm_num) g97
  exact good_of_step_good h13 (by decide) h61 (by decide) (by norm_num) g61

/-- Along the $13$-step chain $13 \to 61 \to 97 \to 3169 \to 3348577 \to 3737657091169 \to 181 \to
79 \to 7$, if $13 \mid n$ and every prime factor $q \ne p$ of $n$ satisfies $q^2 + q + 1 \mid n$
(with $p \% 4 = 1$), then either $p$ lies in the chain or $7 \mid n$. -/
theorem thirteen_chain_mem_or_seven_dvd {n p : ℕ} (hp4 : p % 4 = 1)
    (h13 : 13 ∣ n)
    (hstep : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n) :
    p ∈ ({13, 61, 97, 3169, 3348577, 3737657091169, 181} : Finset ℕ) ∨ 7 ∣ n := by
  by_cases hp13 : p = 13
  · left; simp [hp13]
  have h61 : 61 ∣ n := (show 61 ∣ 13 ^ 2 + 13 + 1 by norm_num).trans
    (hstep 13 (by norm_num) h13 (Ne.symm hp13))
  by_cases hp61 : p = 61
  · left; simp [hp61]
  have h97 : 97 ∣ n := (show 97 ∣ 61 ^ 2 + 61 + 1 by norm_num).trans
    (hstep 61 (by norm_num) h61 (Ne.symm hp61))
  by_cases hp97 : p = 97
  · left; simp [hp97]
  have h3169 : 3169 ∣ n := (show 3169 ∣ 97 ^ 2 + 97 + 1 by norm_num).trans
    (hstep 97 (by norm_num) h97 (Ne.symm hp97))
  by_cases hp3169 : p = 3169
  · left; simp [hp3169]
  have h3348577 : 3348577 ∣ n := (show 3348577 ∣ 3169 ^ 2 + 3169 + 1 by norm_num).trans
    (hstep 3169 (by norm_num) h3169 (Ne.symm hp3169))
  by_cases hp3348577 : p = 3348577
  · left; simp [hp3348577]
  have h3737657091169 : 3737657091169 ∣ n :=
    (show 3737657091169 ∣ 3348577 ^ 2 + 3348577 + 1 by norm_num).trans
      (hstep 3348577 prime_3348577 h3348577 (Ne.symm hp3348577))
  by_cases hp3737657091169 : p = 3737657091169
  · left; simp [hp3737657091169]
  have h181 : 181 ∣ n :=
    (show 181 ∣ 3737657091169 ^ 2 + 3737657091169 + 1 by norm_num).trans
      (hstep 3737657091169 prime_3737657091169 h3737657091169 (Ne.symm hp3737657091169))
  by_cases hp181 : p = 181
  · left; simp [hp181]
  have h79 : 79 ∣ n := (show 79 ∣ 181 ^ 2 + 181 + 1 by norm_num).trans
    (hstep 181 (by norm_num) h181 (Ne.symm hp181))
  have hp79 : 79 ≠ p := by
    intro h
    rw [← h] at hp4
    norm_num at hp4
  right
  exact (show 7 ∣ 79 ^ 2 + 79 + 1 by norm_num).trans (hstep 79 (by norm_num) h79 hp79)

/-- If $p$ belongs to the $13$-step chain $\{13, 61, 97, 3169, 3348577, 3737657091169, 181\}$,
$(p + 1) / 2 \mid n$, and every prime divisor $q \ne p$ of $n$ satisfies $q^2 + q + 1 \mid n$,
then $7 \mid n$. -/
theorem thirteen_chain_imp_seven_dvd {n p : ℕ}
    (hp_mem : p ∈ ({13, 61, 97, 3169, 3348577, 3737657091169, 181} : Finset ℕ))
    (hp1_dvd : (p + 1) / 2 ∣ n)
    (hstep : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n) :
    7 ∣ n := by
  have h31_to_7 : 31 ∣ n → p ≠ 31 → 7 ∣ n := by
    intro h31 hp31
    have h331 : 331 ∣ n := (show 331 ∣ 31 ^ 2 + 31 + 1 by norm_num).trans
      (hstep 31 (by norm_num) h31 hp31.symm)
    have hp331 : 331 ≠ p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (show 7 ∣ 331 ^ 2 + 331 + 1 by norm_num).trans (hstep 331 (by norm_num) h331 hp331)
  have h5_to_7 : 5 ∣ n → p ≠ 5 → 7 ∣ n := by
    intro h5 hp5
    have h31 : 31 ∣ n := (show 31 ∣ 5 ^ 2 + 5 + 1 by norm_num).trans
      (hstep 5 (by norm_num) h5 hp5.symm)
    have hp31 : p ≠ 31 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact h31_to_7 h31 hp31
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp1_dvd
    exact hp1_dvd
  · norm_num at hp1_dvd
    exact h31_to_7 hp1_dvd (by decide)
  · norm_num at hp1_dvd
    exact (show 7 ∣ 49 by decide).trans hp1_dvd
  · norm_num at hp1_dvd
    exact h5_to_7 ((show 5 ∣ 1585 by decide).trans hp1_dvd) (by decide)
  · norm_num at hp1_dvd
    have h934 : 934415109937 ∣ n :=
      (show 934415109937 ∣ 1674289 ^ 2 + 1674289 + 1 by norm_num).trans
        (hstep 1674289 prime_1674289 hp1_dvd (by decide))
    have h79 : 79 ∣ n :=
      (show 79 ∣ 934415109937 ^ 2 + 934415109937 + 1 by norm_num).trans
        (hstep 934415109937 prime_934415109937 h934 (by decide))
    exact (show 7 ∣ 79 ^ 2 + 79 + 1 by norm_num).trans (hstep 79 (by norm_num) h79 (by decide))
  · norm_num at hp1_dvd
    exact h5_to_7 ((show 5 ∣ 1868828545585 by decide).trans hp1_dvd) (by decide)
  · norm_num at hp1_dvd
    exact (show 7 ∣ 91 by decide).trans hp1_dvd

private lemma prime_147739 : Nat.Prime 147739 := by
  refine lucas_primality 147739 ((7 : ℕ) : ZMod 147739) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 147739 - 1 = 2 * 3 * 24623 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 24623} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h24623
      · rcases hq.dvd_mul.mp hdvd1 with h2 | h3
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h24623
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_990151 : Nat.Prime 990151 := by
  refine lucas_primality 990151 ((12 : ℕ) : ZMod 990151) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 990151 - 1 = 2 * 3 * 5 ^ 2 * 7 * 23 * 41 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 5, 7, 23, 41} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h41
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h23
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h7
          · rcases hq.dvd_mul.mp hdvd3 with hdvd4 | h5
            · rcases hq.dvd_mul.mp hdvd4 with h2 | h3
              · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
                simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
                simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h5)
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h23
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h41
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_8715961 : Nat.Prime 8715961 := by
  refine lucas_primality 8715961 ((17 : ℕ) : ZMod 8715961) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 8715961 - 1 = 2 ^ 3 * 3 ^ 2 * 5 * 11 * 31 * 71 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 5, 11, 31, 71} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h71
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h31
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h11
          · rcases hq.dvd_mul.mp hdvd3 with hdvd4 | h5
            · rcases hq.dvd_mul.mp hdvd4 with h2 | h3
              · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
                simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
                simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h31
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h71
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma prime_29701387 : Nat.Prime 29701387 := by
  refine lucas_primality 29701387 ((2 : ℕ) : ZMod 29701387) ?_ ?_
  · rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_eq_one_iff (by decide)]
    decide
  · intro q hq hdvd
    have hfac : 29701387 - 1 = 2 * 3 ^ 2 * 11 ^ 2 * 13 * 1049 := by norm_num
    rw [hfac] at hdvd
    have hmem : q ∈ ({2, 3, 11, 13, 1049} : Finset ℕ) := by
      rcases hq.dvd_mul.mp hdvd with hdvd1 | h1049
      · rcases hq.dvd_mul.mp hdvd1 with hdvd2 | h13
        · rcases hq.dvd_mul.mp hdvd2 with hdvd3 | h11
          · rcases hq.dvd_mul.mp hdvd3 with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
              simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
              simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h11)
            simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h13
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1049
        simp [this]
    fin_cases hmem <;>
      rw [natCast_pow_eq_fastModPowAux _ _ _ (by decide), natCast_zmod_ne_one_iff (by decide)] <;>
      decide

private lemma isGoodPrime_thirty_seven : IsGoodPrime 37 :=
  good_of_mod_seven (by norm_num) (by decide) (Or.inl (by decide))

private lemma isGoodPrime_forty_seven : IsGoodPrime 47 :=
  good_of_step_good (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_thirty_seven

private lemma isGoodPrime_seventy_three : IsGoodPrime 73 :=
  good_of_step_good (by norm_num) (by decide) (q := 1801) (by norm_num) (by decide) (by norm_num)
    (good_of_mod_seven (by norm_num) (by decide) (Or.inl (by decide)))

private lemma isGoodPrime_one_hundred_fifty_seven : IsGoodPrime 157 :=
  good_of_step_good (by norm_num) (by decide) (q := 8269) (by norm_num) (by decide) (by norm_num)
    (good_of_mod_seven (by norm_num) (by decide) (Or.inl (by decide)))

private lemma isGoodPrime_one_hundred_one : IsGoodPrime 101 := by
  have h10303 : Nat.Prime 10303 := by norm_num
  have h6073 : Nat.Prime 6073 := by norm_num
  have g6073 : IsGoodPrime 6073 := good_of_mod_seven h6073 (by decide) (Or.inr (by decide))
  have g10303 : IsGoodPrime 10303 :=
    good_of_step_good h10303 (by decide) h6073 (by decide) (by norm_num) g6073
  exact good_of_step_good (by norm_num) (by decide) h10303 (by decide) (by norm_num) g10303

private lemma isGoodPrime_seventy_one : IsGoodPrime 71 := by
  have h5113 : Nat.Prime 5113 := by norm_num
  have g8715961 : IsGoodPrime 8715961 :=
    good_of_mod_seven prime_8715961 (by decide) (Or.inl (by decide))
  have g5113 : IsGoodPrime 5113 :=
    good_of_step_good h5113 (by decide) prime_8715961 (by decide) (by norm_num) g8715961
  exact good_of_step_good (by norm_num) (by decide) h5113 (by decide) (by norm_num) g5113

private lemma isGoodPrime_forty_three : IsGoodPrime 43 := by
  have h631 : Nat.Prime 631 := by norm_num
  have h433 : Nat.Prime 433 := by norm_num
  have g433 : IsGoodPrime 433 :=
    good_of_step_good h433 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirty_seven
  have g631 : IsGoodPrime 631 :=
    good_of_step_good h631 (by decide) h433 (by decide) (by norm_num) g433
  exact good_of_step_good (by norm_num) (by decide) h631 (by decide) (by norm_num) g631

private lemma isGoodPrime_forty_one : IsGoodPrime 41 := by
  have h1723 : Nat.Prime 1723 := by norm_num
  have g147739 : IsGoodPrime 147739 :=
    good_of_mod_seven prime_147739 (by decide) (Or.inr (by decide))
  have g990151 : IsGoodPrime 990151 :=
    good_of_step_good prime_990151 (by decide) prime_147739 (by decide) (by norm_num) g147739
  have g1723 : IsGoodPrime 1723 :=
    good_of_step_good h1723 (by decide) prime_990151 (by decide) (by norm_num) g990151
  exact good_of_step_good (by norm_num) (by decide) h1723 (by decide) (by norm_num) g1723

private lemma isGoodPrime_seventeen : IsGoodPrime 17 := by
  have h307 : Nat.Prime 307 := by norm_num
  have h733 : Nat.Prime 733 := by norm_num
  have h9439 : Nat.Prime 9439 := by norm_num
  have g29701387 : IsGoodPrime 29701387 :=
    good_of_mod_seven prime_29701387 (by decide) (Or.inl (by decide))
  have g9439 : IsGoodPrime 9439 :=
    good_of_step_good h9439 (by decide) prime_29701387 (by decide) (by norm_num) g29701387
  have g733 : IsGoodPrime 733 :=
    good_of_step_good h733 (by decide) h9439 (by decide) (by norm_num) g9439
  have g307 : IsGoodPrime 307 :=
    good_of_step_good h307 (by decide) h733 (by decide) (by norm_num) g733
  exact good_of_step_good (by norm_num) (by decide) h307 (by decide) (by norm_num) g307

private lemma isGoodPrime_nineteen : IsGoodPrime 19 := by
  have h127 : Nat.Prime 127 := by norm_num
  have h5419 : Nat.Prime 5419 := by norm_num
  have g5419 : IsGoodPrime 5419 :=
    good_of_step_good h5419 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirty_one
  have g127 : IsGoodPrime 127 :=
    good_of_step_good h127 (by decide) h5419 (by decide) (by norm_num) g5419
  exact good_of_step_good (by norm_num) (by decide) h127 (by decide) (by norm_num) g127

private lemma isGoodPrime_fifty_nine : IsGoodPrime 59 := by
  have h3541 : Nat.Prime 3541 := by norm_num
  have g3541 : IsGoodPrime 3541 :=
    good_of_step_good h3541 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_nineteen
  exact good_of_step_good (by norm_num) (by decide) h3541 (by decide) (by norm_num) g3541

private lemma isGoodPrime_eighty_nine : IsGoodPrime 89 := by
  have h8011 : Nat.Prime 8011 := by norm_num
  have g8011 : IsGoodPrime 8011 :=
    good_of_step_good h8011 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirteen
  exact good_of_step_good (by norm_num) (by decide) h8011 (by decide) (by norm_num) g8011

private lemma isGoodPrime_one_hundred_three : IsGoodPrime 103 := by
  have h3571 : Nat.Prime 3571 := by norm_num
  have g3571 : IsGoodPrime 3571 :=
    good_of_step_good h3571 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirteen
  exact good_of_step_good (by norm_num) (by decide) h3571 (by decide) (by norm_num) g3571

private lemma isGoodPrime_one_hundred_thirty_one : IsGoodPrime 131 := by
  have h17293 : Nat.Prime 17293 := by norm_num
  have g17293 : IsGoodPrime 17293 :=
    good_of_step_good h17293 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirteen
  exact good_of_step_good (by norm_num) (by decide) h17293 (by decide) (by norm_num) g17293

private lemma isGoodPrime_eighty_three : IsGoodPrime 83 :=
  good_of_step_good (by norm_num) (by decide) (q := 19) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_nineteen

private lemma isGoodPrime_ninety_seven : IsGoodPrime 97 := by
  have h3169 : Nat.Prime 3169 := by norm_num
  have h181 : Nat.Prime 181 := by norm_num
  have h79 : Nat.Prime 79 := by norm_num
  have g79 : IsGoodPrime 79 := good_of_mod_seven h79 (by decide) (Or.inl (by decide))
  have g181 : IsGoodPrime 181 :=
    good_of_step_good h181 (by decide) h79 (by decide) (by norm_num) g79
  have g3737657091169 : IsGoodPrime 3737657091169 :=
    good_of_step_good prime_3737657091169 (by decide) h181 (by decide) (by norm_num) g181
  have g3348577 : IsGoodPrime 3348577 :=
    good_of_step_good prime_3348577 (by decide) prime_3737657091169 (by decide) (by norm_num)
      g3737657091169
  have g3169 : IsGoodPrime 3169 :=
    good_of_step_good h3169 (by decide) prime_3348577 (by decide) (by norm_num) g3348577
  exact good_of_step_good (by norm_num) (by decide) h3169 (by decide) (by norm_num) g3169

private lemma isGoodPrime_one_hundred_twenty_seven : IsGoodPrime 127 := by
  have h5419 : Nat.Prime 5419 := by norm_num
  have g5419 : IsGoodPrime 5419 :=
    good_of_step_good h5419 (by decide) (by norm_num) (by decide) (by norm_num)
      isGoodPrime_thirty_one
  exact good_of_step_good (by norm_num) (by decide) h5419 (by decide) (by norm_num) g5419

private lemma isGoodPrime_twenty_nine : IsGoodPrime 29 :=
  good_of_step_good (by norm_num) (by decide) (q := 13) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_thirteen

private lemma isGoodPrime_sixty_one : IsGoodPrime 61 :=
  good_of_step_good (by norm_num) (by decide) (q := 13) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_thirteen

private lemma isGoodPrime_one_hundred_thirteen : IsGoodPrime 113 :=
  good_of_step_good (by norm_num) (by decide) (q := 13) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_thirteen

private lemma isGoodPrime_one_hundred_thirty_nine : IsGoodPrime 139 :=
  good_of_step_good (by norm_num) (by decide) (q := 13) (by norm_num) (by decide) (by norm_num)
    isGoodPrime_thirteen

private def checkGoodCandidateRange : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let p := k + 1
    (if 7 < p ∧ p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧
        ¬ (p % 7 = 2 ∨ p % 7 = 4) then
      p ∈ ([13, 17, 19, 29, 31, 41, 43, 47, 59, 61, 71, 73, 83, 89, 97,
        101, 103, 113, 127, 131, 139, 157] : List ℕ)
    else true) && checkGoodCandidateRange k

private lemma mem_goodCandidates_of_checkRange {N p : ℕ} (h : checkGoodCandidateRange N = true)
    (hpN : p ≤ N) (h7 : 7 < p) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0) (hp5 : p % 5 ≠ 0)
    (hp7 : p % 7 ≠ 0) (hp11 : p % 11 ≠ 0) (hmod : ¬ (p % 7 = 2 ∨ p % 7 = 4)) :
    p ∈ ([13, 17, 19, 29, 31, 41, 43, 47, 59, 61, 71, 73, 83, 89, 97,
      101, 103, 113, 127, 131, 139, 157] : List ℕ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [checkGoodCandidateRange, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hpN with hle | rfl
    · exact ih h.2 hle
    · have h1 := h.1
      split_ifs at h1 with hcond
      · exact decide_eq_true_eq.mp h1
      · exact absurd ⟨h7, hp2, hp3, hp5, hp7, hp11, hmod⟩ hcond

/-- Proposition 1.3: every prime number $p$ with $7 < p < 160$ is good. -/
theorem proposition_1_3 {p : ℕ} (hp : p.Prime) (h7 : 7 < p) (h160 : p < 160) :
    IsGoodPrime p := by
  by_cases hmod : p % 7 = 2 ∨ p % 7 = 4
  · exact good_of_mod_seven hp h7 hmod
  · have hp2 : p % 2 ≠ 0 := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp3 : p % 3 ≠ 0 := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp5 : p % 5 ≠ 0 := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp7 : p % 7 ≠ 0 := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_seven hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hp11 : p % 11 ≠ 0 := fun h ↦ by
      have :=
        (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hmem : p ∈ ({13, 17, 19, 29, 31, 41, 43, 47, 59, 61, 71, 73, 83, 89, 97,
        101, 103, 113, 127, 131, 139, 157} : Finset ℕ) := by
      have hl := mem_goodCandidates_of_checkRange (N := 159) (by decide) (by omega)
        h7 hp2 hp3 hp5 hp7 hp11 hmod
      simpa using hl
    fin_cases hmem
    · exact isGoodPrime_thirteen
    · exact isGoodPrime_seventeen
    · exact isGoodPrime_nineteen
    · exact isGoodPrime_twenty_nine
    · exact isGoodPrime_thirty_one
    · exact isGoodPrime_forty_one
    · exact isGoodPrime_forty_three
    · exact isGoodPrime_forty_seven
    · exact isGoodPrime_fifty_nine
    · exact isGoodPrime_sixty_one
    · exact isGoodPrime_seventy_one
    · exact isGoodPrime_seventy_three
    · exact isGoodPrime_eighty_three
    · exact isGoodPrime_eighty_nine
    · exact isGoodPrime_ninety_seven
    · exact isGoodPrime_one_hundred_one
    · exact isGoodPrime_one_hundred_three
    · exact isGoodPrime_one_hundred_thirteen
    · exact isGoodPrime_one_hundred_twenty_seven
    · exact isGoodPrime_one_hundred_thirty_one
    · exact isGoodPrime_one_hundred_thirty_nine
    · exact isGoodPrime_one_hundred_fifty_seven

end Papers.arxiv_2304_04109
