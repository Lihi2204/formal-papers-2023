module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.NumberTheory.Chebyshev
/-!
# Sieve of Eratosthenes in `ComputableInPolyTime` for Sergeev's Explicit $B_k$-Sequence

This module formalizes the polynomial-time multi-stack Turing machine (`Turing.FinTM2` via
`Computability.ComputableInPolyTime`) implementation of the Sieve of Eratosthenes underlying the
explicitness proof in Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`).

## Main declarations

- `eratosthenesSieve`: Sieve of Eratosthenes on `{0, ..., M}` via nested `iterUnary` / `List.set`.
- `length_eratosthenesSieve`, `eratosthenesSieve_getD_eq_prime`,
  `computableInPolyTime_eratosthenesSieve`: length, primality correctness, and polynomial-time
  computability of `eratosthenesSieve`.
- `nth_prime_le_two_mul_add_two`: explicit upper bound $p_n \le 2n(n+2)$ for $n \ge 1$ via
  Chebyshev's $\pi(x)$ lower bound.
- `sieveOddPrimesList`, `sieveOddPrimesList_eq`, `length_sieveOddPrimesList`: extraction of the
  first $n$ odd primes from `eratosthenesSieve (2 * n * (n + 2))`.
- `nthOddPrimeSieve`, `nthOddPrimeSieve_zero`, `nthOddPrimeSieve_eq`, `nthOddPrimeSieve_of_gt`,
  `computableInPolyTime_nthOddPrimeSieve`, `nthOddPrimeSieve_three_witness`: polynomial-time
  extraction of the $i$-th odd prime ($1 \le i \le n$).

## Source correspondence

- `main.tex` (`arXiv:2304.03988`, Section "Construction"):
  explicit $(n + k)^{O(1)}$-time generation of the first $n$ odd primes via the Sieve of
  Eratosthenes.
-/
public section

namespace Papers.arxiv_2304_03988

open Computability

/-! ### Local `ComputableInPolyTime` combinator helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-! ### Sieve of Eratosthenes in `ComputableInPolyTime` -/

private lemma getD_list_set {α : Type*} (L : List α) (i j : ℕ) (a d : α) (hj : j < L.length) :
    (L.set i a).getD j d = if j = i then a else L.getD j d := by
  by_cases hij : j = i
  · subst hij; simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, hij, Ne.symm hij]

/-- Sieve of Eratosthenes on `{0, ..., M}` implemented via nested `iterUnary` and `List.set`. -/
@[expose] def eratosthenesSieve (M : ℕ) : List Bool :=
  iterUnary (fun p ↦ iterUnary
    (fun q ↦ if decide (2 ≤ q.1.1.1.2) then q.2.set ((q.1.2 + 2) * q.1.1.1.2) false else q.2)
    Prod.snd p p.1.1) (fun m ↦ (List.range (m + 1)).map (fun i ↦ decide (2 ≤ i))) M (M + 1)

private abbrev sieveInit : ℕ → List Bool :=
  fun m ↦ (List.range (m + 1)).map (fun i ↦ decide (2 ≤ i))

private abbrev sieveInnerStep : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
  fun q ↦ if decide (2 ≤ q.1.1.1.2) then q.2.set ((q.1.2 + 2) * q.1.1.1.2) false else q.2

private abbrev sieveOuterStep : (ℕ × ℕ) × List Bool → List Bool :=
  fun p ↦ iterUnary sieveInnerStep Prod.snd p p.1.1

private lemma length_sieveInner (p : (ℕ × ℕ) × List Bool) (t : ℕ) :
    (iterUnary sieveInnerStep Prod.snd p t).length = p.2.length := by
  induction t with | zero => rw [iterUnary_zero] | succ _ ih =>
    rw [iterUnary_succ]; dsimp only [sieveInnerStep]; split_ifs <;> simp [ih]

private lemma length_sieveOuter (M D : ℕ) :
    (iterUnary sieveOuterStep sieveInit M D).length = M + 1 := by
  induction D with | zero => rw [iterUnary_zero]; simp [sieveInit] | succ _ ih =>
    rw [iterUnary_succ]; dsimp only [sieveOuterStep]; rw [length_sieveInner, ih]

/-- Length of `eratosthenesSieve M`: always `M + 1`. -/
@[simp, grind =] theorem length_eratosthenesSieve (M : ℕ) :
    (eratosthenesSieve M).length = M + 1 := length_sieveOuter M (M + 1)

private lemma sieveInner_getD (M d : ℕ) (L : List Bool) (hL : L.length = M + 1) (t m : ℕ)
    (hm : m ≤ M) : (iterUnary sieveInnerStep Prod.snd ((M, d), L) t).getD m false =
      (L.getD m false && !(decide (2 ≤ d ∧ ∃ k < t, m = (k + 2) * d))) := by
  classical
  induction t with | zero => rw [iterUnary_zero]; simp | succ t ih =>
    rw [iterUnary_succ]; dsimp only [sieveInnerStep]
    have hlt : m < (iterUnary sieveInnerStep Prod.snd ((M, d), L) t).length := by
      rw [length_sieveInner, hL]; omega
    by_cases hd : 2 ≤ d
    · rw [ite_eq_left (decide_eq_true hd), getD_list_set _ _ _ _ _ hlt, ih]
      by_cases hmeq : m = (t + 2) * d
      · subst hmeq
        rw [decide_eq_true (⟨hd, t, Nat.lt_succ_self t, rfl⟩ :
          2 ≤ d ∧ ∃ k < t + 1, (t + 2) * d = (k + 2) * d)]; simp
      · have hex : (∃ k < t + 1, m = (k + 2) * d) ↔ ∃ k < t, m = (k + 2) * d :=
          ⟨fun ⟨k, hk, hmk⟩ ↦ ⟨k, by
            cases Nat.lt_succ_iff_lt_or_eq.mp hk with
            | inl h1 => exact h1 | inr h2 => subst h2; exact (hmeq hmk).elim, hmk⟩,
           fun ⟨k, hk, hmk⟩ ↦ ⟨k, hk.trans (Nat.lt_succ_self t), hmk⟩⟩
        rw [ite_eq_right hmeq]; congr 2; rw [decide_eq_decide]
        exact and_congr_right fun _ ↦ hex.symm
    · rw [ite_eq_right (by simp [hd]), ih]; simp [hd]

private lemma sieveOuter_getD (M D m : ℕ) (hm : m ≤ M) :
    (iterUnary sieveOuterStep sieveInit M D).getD m false =
      decide (2 ≤ m ∧ ∀ d < D, 2 ≤ d → ∀ j < M + 1, 2 ≤ j → m ≠ j * d) := by
  classical
  induction D with
  | zero =>
    rw [iterUnary_zero]; simp [sieveInit, List.getD_eq_getElem?_getD, show m < M + 1 by omega]
  | succ D ih =>
    rw [iterUnary_succ]; dsimp only [sieveOuterStep]
    rw [sieveInner_getD M D _ (length_sieveOuter M D) M m hm, ih, Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_exists]
    refine ⟨fun ⟨⟨hm2, hprev⟩, hD⟩ ↦ ⟨hm2, fun d hd hd2 j hjM hj2 hmul ↦ ?_⟩, fun ⟨hm2, hall⟩ ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · exact hprev d hlt hd2 j hjM hj2 hmul
      · have : 2 * j ≤ j * d := by nlinarith
        exact hD hd2 (j - 2) (by omega) (by rw [show j - 2 + 2 = j by omega]; exact hmul)
    · refine ⟨⟨hm2, fun d hd ↦ hall d (hd.trans (Nat.lt_succ_self D))⟩, fun hd2 k _ hmul ↦
        hall D (Nat.lt_succ_self D) hd2 (k + 2) (by nlinarith) (by omega) hmul⟩

/-- For every `m ≤ M`, `(eratosthenesSieve M).getD m false = decide (Nat.Prime m)`. -/
@[grind =] theorem eratosthenesSieve_getD_eq_prime (M m : ℕ) (hm : m ≤ M) :
    (eratosthenesSieve M).getD m false = decide (Nat.Prime m) := by
  classical
  change (iterUnary sieveOuterStep sieveInit M (M + 1)).getD m false = _
  rw [sieveOuter_getD M (M + 1) m hm, decide_eq_decide, Nat.prime_iff_not_exists_mul_eq]
  refine and_congr_right fun hm2 ↦ ⟨fun h ⟨a, b, ha, hb, hab⟩ ↦ ?_, fun h d _ hd2 j _ hj2 hmul ↦ ?_⟩
  · have ha2 : 2 ≤ a := by
      rcases a with _ | _ | a <;> [(simp at hab; omega); (simp at hab; omega); omega]
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b <;> [(simp at hab; omega); (simp at hab; omega); omega]
    exact h b (hb.trans_le (by omega)) hb2 a (ha.trans_le (by omega)) ha2 hab.symm
  · exact h ⟨j, d, by nlinarith, by nlinarith, hmul.symm⟩

private lemma computableInPolyTime_sieveOuterStep :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) id)
      (id : List Bool → List Bool) sieveOuterStep := by
  let encP := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  have hd : ComputableInPolyTime (encodeProdList (encodeProdList encP unaryUnit) id) unaryUnit
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hstep : ComputableInPolyTime _ (id : List Bool → List Bool) sieveInnerStep :=
    ComputableInPolyTime.ite (ple (pconst 2) hd)
      (((psnd.prodMk (pmul (padd (pfst.comp psnd) (pconst 2)) hd)).prodMk (pconst false)).comp
        computableInPolyTime_list_set) psnd
  refine ((pfst.comp pfst).iterate_unary psnd hstep Polynomial.X fun _ _ _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [length_sieveInner, length_encodeProdList, length_encodeProdList, length_unaryUnit,
    length_unaryUnit, id_eq, Polynomial.eval_X]; omega

/-- `eratosthenesSieve` is computable in polynomial time on `Turing.FinTM2`. -/
theorem computableInPolyTime_eratosthenesSieve :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) eratosthenesSieve := by
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) sieveInit :=
    (computableInPolyTime_succ_unary.build_bool_list (ple (pconst 2) psnd)).of_eq fun _ ↦ rfl
  refine (computableInPolyTime_succ_unary.iterate_unary hinit computableInPolyTime_sieveOuterStep
    (Polynomial.X + Polynomial.C 1) fun M j _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [length_sieveOuter, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    length_unaryUnit]

private lemma two_mul_sq_le_two_pow (n : ℕ) (hn : 3 ≤ n) : 2 * (n + 2) ^ 2 ≤ 2 ^ (2 * n) := by
  induction n, hn using Nat.le_induction with | base => decide | succ k _ ih =>
    have hsq : (k + 1 + 2) ^ 2 ≤ 4 * (k + 2) ^ 2 := by nlinarith
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, show 2 ^ 2 = 4 by rfl]; nlinarith

/-- Every odd prime index `n ≥ 1` satisfies `Nat.nth Nat.Prime n ≤ 2 * n * (n + 2)`. -/
theorem nth_prime_le_two_mul_add_two (n : ℕ) (hn : 1 ≤ n) :
    Nat.nth Nat.Prime n ≤ 2 * n * (n + 2) := by
  by_cases hn1 : n = 1; · subst hn1; rw [Nat.nth_prime_one_eq_three]; decide
  by_cases hn2 : n = 2; · subst hn2; rw [Nat.nth_prime_two_eq_five]; decide
  have hn3 : 3 ≤ n := by omega
  set M : ℕ := 2 * n * (n + 2)
  have hM4 : 4 ≤ M := by
    have : 30 ≤ 2 * n * (n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn3) (Nat.add_le_add_right hn3 2)
    omega
  have hMlt : M ≤ 2 ^ (2 * n) :=
    (show M ≤ 2 * (n + 2) ^ 2 by dsimp only [M]; nlinarith).trans (two_mul_sq_le_two_pow n hn3)
  have hpow : M ^ (n + 1) ≤ 2 ^ M := calc
    M ^ (n + 1) ≤ (2 ^ (2 * n)) ^ (n + 1) := Nat.pow_le_pow_left hMlt (n + 1)
    _ = 2 ^ (2 * n * (n + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 * n * (n + 2)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have hlogM : (n + 1 : ℝ) * Real.log M ≤ (M : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (pow_pos (by positivity) (n + 1))
      (by exact_mod_cast hpow : (M : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ M)
    rwa [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hpi : (n + 1 : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
    have hpos : (0 : ℝ) < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    exact ((le_div_iff₀ hpos).mpr hlogM).trans (Chebyshev.pi_ge_of_four_le hM4)
  have hpiNat : n + 1 ≤ Nat.primeCounting M := by exact_mod_cast hpi
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'] at hpiNat
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (Nat.lt_of_succ_le hpiNat))

/-- First `n` odd primes extracted from `eratosthenesSieve (2 * n * (n + 2))`. -/
@[expose] def sieveOddPrimesList (n : ℕ) : List ℕ :=
  let M := 2 * n * (n + 2)
  ((List.range (M + 1)).filter fun m ↦ decide (3 ≤ m) && (eratosthenesSieve M).getD m false).take n

private lemma filter_oddPrimes_range (N : ℕ) :
    ((List.range N).filter fun m ↦ decide (3 ≤ m) && decide (Nat.Prime m)) =
      (List.range (Nat.count Nat.Prime N - 1)).map (fun i ↦ Nat.nth Nat.Prime (i + 1)) := by
  induction N with | zero => simp | succ N ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ih]
    by_cases hN : Nat.Prime N
    · rcases show 3 ≤ N ∨ N = 2 from by have := hN.two_le; omega with h3 | rfl
      · have hc : 1 ≤ Nat.count Nat.Prime N := by
          have := Nat.count_monotone Nat.Prime h3
          rwa [show Nat.count Nat.Prime 3 = 1 by decide] at this
        have hpred : (decide (3 ≤ N) && decide (Nat.Prime N)) = true := by simp [h3, hN]
        rw [ite_eq_left hpred, Nat.count_succ, ite_eq_left hN,
          show Nat.count Nat.Prime N + 1 - 1 = (Nat.count Nat.Prime N - 1) + 1 by omega,
          List.range_succ, List.map_append, List.map_cons, List.map_nil,
          show (Nat.count Nat.Prime N - 1) + 1 = Nat.count Nat.Prime N by omega, Nat.nth_count hN]
      · simp [Nat.prime_two, show Nat.count Nat.Prime 2 = 0 by decide,
          show Nat.count Nat.Prime 3 = 1 by decide]
    · simp [hN, Nat.count_succ]

/-- `sieveOddPrimesList n` equals `(List.range n).map (fun i ↦ Nat.nth Nat.Prime (i + 1))`. -/
theorem sieveOddPrimesList_eq (n : ℕ) :
    sieveOddPrimesList n = (List.range n).map (fun i ↦ Nat.nth Nat.Prime (i + 1)) := by
  dsimp only [sieveOddPrimesList]; set M := 2 * n * (n + 2)
  have hflt : ((List.range (M + 1)).filter fun m ↦
      decide (3 ≤ m) && (eratosthenesSieve M).getD m false) =
      ((List.range (M + 1)).filter fun m ↦ decide (3 ≤ m) && decide (Nat.Prime m)) :=
    List.filter_congr fun m hm ↦ by
      rw [eratosthenesSieve_getD_eq_prime M m (by rw [List.mem_range] at hm; omega)]
  rw [hflt, filter_oddPrimes_range, ← List.map_take]
  cases n with | zero => simp | succ n' =>
    have hle := nth_prime_le_two_mul_add_two (n' + 1) (by omega)
    have h2 := Nat.count_monotone Nat.Prime (by omega : Nat.nth Nat.Prime (n' + 1) + 1 ≤ M + 1)
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at h2
    rw [List.take_range, Nat.min_eq_left (by omega)]

/-- Length of `sieveOddPrimesList n`: always `n`. -/
@[simp, grind =] theorem length_sieveOddPrimesList (n : ℕ) :
    (sieveOddPrimesList n).length = n := by simp [sieveOddPrimesList_eq]

/-- The `i`-th odd prime (`1`-indexed for `1 ≤ i ≤ n`, `0` otherwise) via `sieveOddPrimesList`. -/
@[expose] def nthOddPrimeSieve (n i : ℕ) : ℕ :=
  if i = 0 then 0 else (sieveOddPrimesList n).getD (i - 1) 0

/-- Base value of `nthOddPrimeSieve` at index `0`. -/
@[simp, grind =] lemma nthOddPrimeSieve_zero (n : ℕ) : nthOddPrimeSieve n 0 = 0 := by
  simp [nthOddPrimeSieve]

/-- For `1 ≤ i ≤ n`, `nthOddPrimeSieve n i` equals `Nat.nth Nat.Prime i`. -/
theorem nthOddPrimeSieve_eq (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    nthOddPrimeSieve n i = Nat.nth Nat.Prime i := by
  rw [nthOddPrimeSieve, ite_eq_right (by omega), sieveOddPrimesList_eq,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [show i - 1 + 1 = i by omega]

/-- For `n < i`, `nthOddPrimeSieve n i` defaults to `0`. -/
theorem nthOddPrimeSieve_of_gt {n i : ℕ} (hi : n < i) : nthOddPrimeSieve n i = 0 := by
  rw [nthOddPrimeSieve, ite_eq_right (by omega), sieveOddPrimesList_eq,
    List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private def oddPrimeCount (sv : List Bool) (m : ℕ) : ℕ :=
  ((List.range (m + 1)).filter fun j ↦ decide (3 ≤ j) && sv.getD j false).length

private lemma oddPrimeCount_eq_count_prime (n m : ℕ) (hm : m ≤ 2 * n * (n + 2)) :
    oddPrimeCount (eratosthenesSieve (2 * n * (n + 2))) m = Nat.count Nat.Prime (m + 1) - 1 := by
  set M := 2 * n * (n + 2)
  have hflt : ((List.range (m + 1)).filter fun j ↦
      decide (3 ≤ j) && (eratosthenesSieve M).getD j false) =
      ((List.range (m + 1)).filter fun j ↦ decide (3 ≤ j) && decide (Nat.Prime j)) :=
    List.filter_congr fun j hj ↦ by
      rw [eratosthenesSieve_getD_eq_prime M j (by rw [List.mem_range] at hj; omega)]
  rw [oddPrimeCount, hflt, filter_oddPrimes_range, List.length_map, List.length_range]

/-- Computing `(n, i) ↦ nthOddPrimeSieve n i` in unary is polynomial-time computable. -/
theorem computableInPolyTime_nthOddPrimeSieve :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ nthOddPrimeSieve p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let encF := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hP : ComputableInPolyTime encF encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ decide (3 ≤ q.2) && q.1.1.getD q.2 false) :=
    (ple (pconst 3) psnd).and (pgetD (pfst.comp pfst) psnd)
  have hodd : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ oddPrimeCount p.1 p.2) :=
    ((psnd.comp computableInPolyTime_succ_unary).count_lt hP).of_eq fun _ ↦ rfl
  have hM : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ 2 * p.1 * (p.1 + 2) + 1) :=
    padd (pmul (pmul (pconst 2) pfst) (padd pfst (pconst 2))) (pconst 1)
  have hsv : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ eratosthenesSieve (2 * p.1 * (p.1 + 2))) :=
    (pmul (pmul (pconst 2) pfst) (padd pfst (pconst 2))).comp
      computableInPolyTime_eratosthenesSieve
  have hcnt := plt (((pfst.comp hsv).prodMk psnd).comp hodd) (pfst.comp psnd)
  have h1c : ComputableInPolyTime enc encodeBool (fun p : ℕ × ℕ ↦ decide (1 ≤ p.2)) :=
    ple (pconst 1) psnd
  have h2c : ComputableInPolyTime enc encodeBool (fun p : ℕ × ℕ ↦ decide (p.2 ≤ p.1)) :=
    ple psnd pfst
  refine (ComputableInPolyTime.ite (h1c.and h2c) (hM.count_lt hcnt) (pconst 0)).of_eq
    fun ⟨n, i⟩ ↦ ?_
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · rw [ite_eq_left (by simp [hi.1, hi.2]), nthOddPrimeSieve_eq n i hi.1 hi.2]
    set M := 2 * n * (n + 2); set p := Nat.nth Nat.Prime i
    have hpM : p ≤ M := (Nat.nth_monotone Nat.infinite_setOfPred_prime hi.2).trans
      (nth_prime_le_two_mul_add_two n (by omega))
    have hsub : List.range (M + 1) = List.range p ++ (List.range (M + 1 - p)).map (p + ·) := by
      have hsum : p + (M + 1 - p) = M + 1 := by omega
      conv_lhs => rw [← hsum]
      clear hsum; induction (M + 1 - p) with | zero => simp | succ k ih =>
        rw [show p + (k + 1) = (p + k) + 1 by omega, List.range_succ, ih, List.range_succ,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    have h1 : (List.range p).filter (fun m ↦ decide (oddPrimeCount (eratosthenesSieve M) m < i)) =
        List.range p := by
      rw [List.filter_eq_self]; intro m hm
      rw [oddPrimeCount_eq_count_prime n m (by rw [List.mem_range] at hm; omega), decide_eq_true_eq]
      have hcm := Nat.count_monotone Nat.Prime (by rw [List.mem_range] at hm; omega : m + 1 ≤ p)
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcm; omega
    have h2 : ((List.range (M + 1 - p)).map (p + ·)).filter
        (fun m ↦ decide (oddPrimeCount (eratosthenesSieve M) m < i)) = [] := by
      rw [List.filter_eq_nil_iff]; intro m hm; rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      rw [oddPrimeCount_eq_count_prime n (p + k) (by rw [List.mem_range] at hk; omega)]
      simp only [decide_eq_true_eq]
      have hc := Nat.count_monotone Nat.Prime (by omega : p + 1 ≤ p + k + 1)
      rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime] at hc; omega
    dsimp only [Function.comp_apply]
    rw [hsub, List.filter_append, h1, h2, List.append_nil, List.length_range]
  · have hcf : (decide (1 ≤ i) && decide (i ≤ n)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hcf]; decide)]
    rcases Nat.eq_zero_or_pos i with rfl | _
    · simp
    · exact (nthOddPrimeSieve_of_gt (by omega)).symm

/-- Concrete witness verifying `sieveOddPrimesList 3 = [3, 5, 7]` and `nthOddPrimeSieve 3 3 = 7`. -/
theorem nthOddPrimeSieve_three_witness :
    sieveOddPrimesList 3 = [3, 5, 7] ∧ nthOddPrimeSieve 3 3 = 7 := by
  have hp3 : Nat.nth Nat.Prime 3 = 7 := by
    have h := Nat.nth_count (by decide : Nat.Prime 7)
    rwa [show Nat.count Nat.Prime 7 = 3 by decide] at h
  refine ⟨?_, ?_⟩
  · rw [sieveOddPrimesList_eq, show List.range 3 = [0, 1, 2] by decide]
    simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, hp3]
  · rw [nthOddPrimeSieve_eq 3 3 (by decide) (by decide), hp3]

end Papers.arxiv_2304_03988
