module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie De Koninck, William Verreault,
   "On the tower factorization of integers", arXiv:2308.09149, https://arxiv.org/abs/2308.09149v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tower Factorization, Height, and Characteristic Arithmetic Functions

This module formalizes the foundational definitions and algebraic properties from Sections 1–5 of
Jean-Marie De Koninck and William Verreault, *On the tower factorization of integers*
(`arXiv:2308.09149`):
- the tower height `towerHeight` ($h(n)$) measuring the number of floors in the iterated
  prime-power factorization of a positive integer $n$;
- the explicit rooted tree representation `TowerFactorization` and its uniqueness for every
  integer $n \ge 1$;
- the level sets `towerHeightSetEq k` ($D_k$) and `towerHeightSetLe k` ($C_k$), the natural
  density predicate `HasNatDensity`, and the additive relation $c_k = d_1 + \cdots + d_k$;
- the characteristic arithmetic functions `towerIndicator k` ($\lambda_k$), their identity
  $\lambda_1 = \mu^2$, the recursive exponent product $\lambda_k(n) = \prod_{p \mid n}
  \lambda_{k-1}(v_p(n))$, and multiplicativity.

## Main declarations

- `towerHeight`, `towerHeight_of_two_le`, `towerHeight_eq_zero_iff`, `towerHeight_eq_one_iff`,
  `towerHeight_prime`, `towerHeight_prime_pow`, `towerHeight_coprime_mul`.
- `TowerFactorization`, `TowerFactorization.IsValid`, `TowerFactorization.eval`,
  `TowerFactorization.height`, `existsUnique_towerFactorization`.
- `towerHeightSetEq`, `towerHeightSetLe`, `HasNatDensity`,
  `hasNatDensity_towerHeightSetLe_of_sum`, `hasNatDensity_towerHeightSetEq_of_sub`.
- `towerIndicator`, `towerIndicator_one_eq_moebius_sq`, `towerIndicator_recur`,
  `towerIndicator_isMultiplicative`, `towerIndicator_prime_pow`.

## Source correspondence

- `main.tex`: canonical prime factorization and
  tower factorization uniqueness (`TowerFactorization`, `existsUnique_towerFactorization`).
- `main.tex`: level sets $D_k, C_k$ and
  natural density additivity (`towerHeightSetEq`, `towerHeightSetLe`, `HasNatDensity`).
- `main.tex`: characteristic arithmetic functions $\lambda_k$, recurrence, and
  multiplicativity (`towerIndicator`, `towerIndicator_recur`, `towerIndicator_isMultiplicative`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Nat
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2308_09149

/-! ### Tower height of positive integers -/

/-- The tower height `h(n)` of a natural number `n`, measuring the number of floors in the
iterated prime-power tower factorization of `n` (with `towerHeight 0 = 0`, `towerHeight 1 = 0`, and
`towerHeight n = 1 + sup_{p ∣ n} towerHeight (v_p(n))` for `n ≥ 2`). -/
def towerHeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    1 + (n + 2).primeFactors.attach.sup fun p ↦
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hlt : (n + 2).factorization p.1 < n + 2 :=
        (Nat.lt_pow_self hp.one_lt).trans_le
          (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) p.1))
      towerHeight ((n + 2).factorization p.1)

@[simp]
theorem towerHeight_zero : towerHeight 0 = 0 := by simp [towerHeight]

@[simp]
theorem towerHeight_one : towerHeight 1 = 0 := by simp [towerHeight]

/-- Unfolding formula for `towerHeight n` when `n ≥ 2`. -/
theorem towerHeight_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    towerHeight n = 1 + n.primeFactors.sup fun p ↦ towerHeight (n.factorization p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 m, towerHeight]
  congr 1
  exact Finset.sup_attach (m + 2).primeFactors fun p ↦ towerHeight ((m + 2).factorization p)

/-- `towerHeight n = 0` if and only if `n ≤ 1`. -/
theorem towerHeight_eq_zero_iff {n : ℕ} : towerHeight n = 0 ↔ n ≤ 1 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [towerHeight_of_two_le (by omega)]
    omega

/-- `1 ≤ towerHeight n` if and only if `2 ≤ n`. -/
theorem towerHeight_pos_iff {n : ℕ} : 1 ≤ towerHeight n ↔ 2 ≤ n := by
  have := towerHeight_eq_zero_iff (n := n)
  omega

/-- For `n ≥ 2`, `towerHeight n = 1` if and only if `n` is square-free. -/
theorem towerHeight_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    towerHeight n = 1 ↔ Squarefree n := by
  rw [towerHeight_of_two_le hn, Nat.squarefree_iff_factorization_le_one (by omega)]
  simp only [Nat.add_eq_left]
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · by_cases hpn : p ∣ n
    · by_cases hp : p.Prime
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
        have hle : towerHeight (n.factorization p) ≤ 0 :=
          h ▸ Finset.le_sup (f := fun q ↦ towerHeight (n.factorization q)) hmem
        exact towerHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
      · simp [Nat.factorization_eq_zero_of_not_prime n hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun p _ ↦ ?_
    exact Nat.le_of_eq (towerHeight_eq_zero_iff.mpr (h p))

/-- For positive `n`, `towerHeight n ≤ 1` if and only if `n` is square-free. -/
theorem towerHeight_le_one_iff {n : ℕ} (hn : 1 ≤ n) :
    towerHeight n ≤ 1 ↔ Squarefree n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hgt2 : 2 ≤ n := hgt
    have hpos : 1 ≤ towerHeight n := towerHeight_pos_iff.mpr hgt2
    have heq : towerHeight n = 1 ↔ Squarefree n := towerHeight_eq_one_iff hgt2
    constructor
    · intro hle
      exact heq.mp (le_antisymm hle hpos)
    · intro hsq
      exact le_of_eq (heq.mpr hsq)

/-- Every prime has tower height `1`. -/
theorem towerHeight_prime {p : ℕ} (hp : p.Prime) : towerHeight p = 1 :=
  (towerHeight_eq_one_iff hp.two_le).mpr hp.squarefree

/-- For any prime `p` and positive exponent `r`, `towerHeight (p ^ r) = 1 + towerHeight r`. -/
theorem towerHeight_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    towerHeight (p ^ r) = 1 + towerHeight r := by
  have htwo : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  rw [towerHeight_of_two_le htwo, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.sup_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- For every prime `p`, `towerHeight (p ^ 2) = 2`. -/
theorem towerHeight_prime_sq {p : ℕ} (hp : p.Prime) : towerHeight (p ^ 2) = 2 := by
  rw [towerHeight_prime_pow hp (by omega), (towerHeight_eq_one_iff (by omega)).mpr
    Nat.prime_two.squarefree]

/-- For coprime integers `m, n ≥ 2`, the tower height of `m * n` is `max (towerHeight m)
(towerHeight n)`. -/
theorem towerHeight_coprime_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n) :
    towerHeight (m * n) = max (towerHeight m) (towerHeight n) := by
  have hmn : 2 ≤ m * n := by nlinarith
  rw [towerHeight_of_two_le hmn, towerHeight_of_two_le hm, towerHeight_of_two_le hn,
    hcop.primeFactors_mul, Finset.sup_union, Nat.factorization_mul (by omega) (by omega)]
  have h1 : m.primeFactors.sup (fun p ↦ towerHeight ((m.factorization + n.factorization) p)) =
      m.primeFactors.sup (fun p ↦ towerHeight (m.factorization p)) := by
    refine Finset.sup_congr rfl fun p hp ↦ ?_
    have hndvd : ¬p ∣ n := fun h ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
    simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
  have h2 : n.primeFactors.sup (fun p ↦ towerHeight ((m.factorization + n.factorization) p)) =
      n.primeFactors.sup (fun p ↦ towerHeight (n.factorization p)) := by
    refine Finset.sup_congr rfl fun p hp ↦ ?_
    have hndvd : ¬p ∣ m := fun h ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
  rw [h1, h2]
  omega

/-- Section 1 numerical example: `towerHeight 65536 = 4` (`65536 = 2 ^ (2 ^ (2 ^ 2))`). -/
theorem towerHeight_65536 : towerHeight 65536 = 4 := by
  have h : (65536 : ℕ) = 2 ^ (2 ^ (2 ^ 2)) := by norm_num
  rw [h, towerHeight_prime_pow Nat.prime_two (by norm_num),
    towerHeight_prime_pow Nat.prime_two (by norm_num), towerHeight_prime_sq Nat.prime_two]

/-- Section 1 numerical example: `towerHeight 2715939072 = 3` (`2^8 * 3^9 * 7^2 * 11`). -/
theorem towerHeight_2715939072 : towerHeight 2715939072 = 3 := by
  have h1 : towerHeight (2 ^ 8) = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, towerHeight_prime_pow Nat.prime_two (by norm_num),
      towerHeight_prime_pow Nat.prime_two (by norm_num), towerHeight_prime (by decide)]
  have h2 : towerHeight (3 ^ 9) = 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, towerHeight_prime_pow (by decide) (by norm_num),
      towerHeight_prime_sq (by decide)]
  have h3 : towerHeight (7 ^ 2) = 2 := towerHeight_prime_sq (by decide)
  have h4 : towerHeight 11 = 1 := towerHeight_prime (by decide)
  have h12 : towerHeight (2 ^ 8 * 3 ^ 9) = 3 := by
    rw [towerHeight_coprime_mul (by norm_num) (by norm_num) (by decide), h1, h2]
    rfl
  have h123 : towerHeight (2 ^ 8 * 3 ^ 9 * 7 ^ 2) = 3 := by
    rw [towerHeight_coprime_mul (by norm_num) (by norm_num) (by decide), h12, h3]
    rfl
  have h1234 : towerHeight (2 ^ 8 * 3 ^ 9 * 7 ^ 2 * 11) = 3 := by
    rw [towerHeight_coprime_mul (by norm_num) (by norm_num) (by decide), h123, h4]
    rfl
  simpa only [show (2 : ℕ) ^ 8 * 3 ^ 9 * 7 ^ 2 * 11 = 2715939072 by norm_num] using h1234

/-! ### Explicit tower factorization trees and uniqueness -/

/-- A rooted prime-power tower factorization tree, representing a positive integer as a sorted
list of prime bases paired with tower factorizations of their positive exponents. -/
inductive TowerFactorization : Type where
  | mk (branches : List (ℕ × TowerFactorization)) : TowerFactorization

namespace TowerFactorization

/-- Evaluate a `TowerFactorization` tree back to its positive integer product. -/
def eval : TowerFactorization → ℕ
  | mk branches => evalList branches
where
  /-- Product of prime powers over a list of `(prime, exponentTree)` pairs. -/
  evalList : List (ℕ × TowerFactorization) → ℕ
    | [] => 1
    | (p, e) :: rest => p ^ eval e * evalList rest

/-- Number of floors (depth) of a `TowerFactorization` tree. -/
def height : TowerFactorization → ℕ
  | mk [] => 0
  | mk (pe :: rest) => 1 + heightList (pe :: rest)
where
  /-- Maximum exponent height over a list of `(prime, exponentTree)` pairs. -/
  heightList : List (ℕ × TowerFactorization) → ℕ
    | [] => 0
    | (_, e) :: rest => max (height e) (heightList rest)

mutual

/-- Canonical well-formedness predicate for a `TowerFactorization`: strictly increasing prime
bases at every level and recursively well-formed exponent trees. -/
def IsValid : TowerFactorization → Prop
  | mk branches => IsValidList branches

/-- Well-formedness of a strictly increasing prime-power branch list. -/
def IsValidList : List (ℕ × TowerFactorization) → Prop
  | [] => True
  | (p, e) :: rest => p.Prime ∧ IsValid e ∧ (∀ qf ∈ rest, p < qf.1) ∧ IsValidList rest

end

end TowerFactorization

private theorem evalList_pos :
    ∀ l : List (ℕ × TowerFactorization), TowerFactorization.IsValidList l →
      1 ≤ TowerFactorization.eval.evalList l
  | [], _ => le_rfl
  | (p, e) :: rest, ⟨hp, _, _, hrest⟩ => by
    simp only [TowerFactorization.eval.evalList]
    exact Nat.mul_pos (pow_pos hp.pos _) (evalList_pos rest hrest)

/-- Every valid `TowerFactorization` evaluates to a positive integer. -/
theorem TowerFactorization.eval_pos :
    ∀ t : TowerFactorization, t.IsValid → 1 ≤ t.eval
  | .mk branches, h => evalList_pos branches h

private theorem evalList_coprime_of_lt :
    ∀ (p : ℕ), p.Prime → ∀ (l : List (ℕ × TowerFactorization)),
      TowerFactorization.IsValidList l → (∀ qf ∈ l, p < qf.1) →
      Nat.Coprime p (TowerFactorization.eval.evalList l)
  | _, _, [], _, _ => Nat.coprime_one_right _
  | p, hp, (q, e) :: rest, ⟨hq, _, _, hrest⟩, hlt => by
    simp only [TowerFactorization.eval.evalList]
    have hpq : Nat.Coprime p q :=
      (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hp.pos (hlt (q, e) (by simp)))).symm
    exact (hpq.pow_right _).mul_right
      (evalList_coprime_of_lt p hp rest hrest fun y hy ↦ hlt y (by simp [hy]))

private theorem primeFactors_evalList :
    ∀ l : List (ℕ × TowerFactorization), TowerFactorization.IsValidList l →
      (TowerFactorization.eval.evalList l).primeFactors = (l.map Prod.fst).toFinset
  | [], _ => by simp [TowerFactorization.eval.evalList]
  | (p, e) :: rest, ⟨hp, he, hlt, hrest⟩ => by
    simp only [TowerFactorization.eval.evalList, List.map_cons, List.toFinset_cons]
    have hcop : Nat.Coprime (p ^ e.eval) (TowerFactorization.eval.evalList rest) :=
      (evalList_coprime_of_lt p hp rest hrest hlt).pow_left _
    have hepos : e.eval ≠ 0 := by have := TowerFactorization.eval_pos e he; omega
    rw [hcop.primeFactors_mul, Nat.primeFactors_pow p hepos, hp.primeFactors,
      primeFactors_evalList rest hrest]
    ext q
    simp

private theorem factorization_evalList_of_mem :
    ∀ (l : List (ℕ × TowerFactorization)), TowerFactorization.IsValidList l →
      ∀ pe ∈ l, (TowerFactorization.eval.evalList l).factorization pe.1 = pe.2.eval
  | [], _, _, h => by simp at h
  | (p, e) :: rest, ⟨hp, he, hlt, hrest⟩, qf, hmem => by
    simp only [TowerFactorization.eval.evalList]
    have hcop : Nat.Coprime (p ^ e.eval) (TowerFactorization.eval.evalList rest) :=
      (evalList_coprime_of_lt p hp rest hrest hlt).pow_left _
    have h1 : p ^ e.eval ≠ 0 := (pow_pos hp.pos _).ne'
    have h2 : TowerFactorization.eval.evalList rest ≠ 0 := by
      have := evalList_pos rest hrest; omega
    rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · have hndvd : ¬p ∣ TowerFactorization.eval.evalList rest := fun hdvd ↦ by
        have hepos : e.eval ≠ 0 := by have := TowerFactorization.eval_pos e he; omega
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p hepos) hdvd)
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
    · have hpne : p ≠ qf.1 := (hlt qf hmem).ne
      simp [hpne, factorization_evalList_of_mem rest hrest qf hmem]

private theorem heightList_eq_foldr :
    ∀ l : List (ℕ × TowerFactorization),
      (∀ pe ∈ l, pe.2.height = towerHeight pe.2.eval) →
      TowerFactorization.height.heightList l =
        (l.map fun pe ↦ towerHeight pe.2.eval).foldr max 0
  | [], _ => by simp [TowerFactorization.height.heightList]
  | (p, e) :: rest, ih => by
    simp only [TowerFactorization.height.heightList, List.map_cons, List.foldr_cons]
    rw [ih (p, e) (by simp), heightList_eq_foldr rest fun y hy ↦ ih y (by simp [hy])]

private theorem mem_le_foldr_max :
    ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: rest, x, h => by
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (mem_le_foldr_max h).trans (Nat.le_max_right _ _)

private theorem foldr_max_le :
    ∀ {l : List ℕ} {m : ℕ}, (∀ x ∈ l, x ≤ m) → l.foldr max 0 ≤ m
  | [], _, _ => Nat.zero_le _
  | a :: rest, m, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le fun x hx ↦ h x (by simp [hx]))

private theorem sup_primeFactors_eq_foldr {n : ℕ} {l : List (ℕ × TowerFactorization)}
    (hpf : n.primeFactors = (l.map Prod.fst).toFinset)
    (hfac : ∀ pe ∈ l, n.factorization pe.1 = pe.2.eval) :
    (n.primeFactors.sup fun p ↦ towerHeight (n.factorization p)) =
      (l.map fun pe ↦ towerHeight pe.2.eval).foldr max 0 := by
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [hpf, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    rw [hfac pe hpe]
    exact mem_le_foldr_max (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
  · refine foldr_max_le fun y hy ↦ ?_
    rw [List.mem_map] at hy
    obtain ⟨pe, hpe, rfl⟩ := hy
    have hmem : pe.1 ∈ n.primeFactors := by
      rw [hpf, List.mem_toFinset]
      exact List.mem_map.mpr ⟨pe, hpe, rfl⟩
    rw [← hfac pe hpe]
    exact Finset.le_sup (f := fun p ↦ towerHeight (n.factorization p)) hmem

/-- The tree height of any valid `TowerFactorization` equals `towerHeight` of its evaluated
integer. -/
theorem TowerFactorization.height_eq_towerHeight :
    ∀ t : TowerFactorization, t.IsValid → t.height = towerHeight t.eval
  | .mk [], _ => by
    simp [TowerFactorization.height, TowerFactorization.eval, TowerFactorization.eval.evalList]
  | .mk ((p, e) :: rest), ⟨hp, he, hlt, hrest⟩ => by
    have ih_head : e.height = towerHeight e.eval := height_eq_towerHeight e he
    have ih_rest : ∀ qf ∈ rest, qf.2.height = towerHeight qf.2.eval := by
      have : ∀ l : List (ℕ × TowerFactorization),
          (∀ x ∈ l, x ∈ rest) → IsValidList l →
          ∀ qf ∈ l, qf.2.height = towerHeight qf.2.eval := by
        intro l hsub hl
        induction l with
        | nil => intro _ hm; simp at hm
        | cons z zs ihl =>
          rcases z with ⟨z1, z2⟩
          simp only [IsValidList] at hl
          intro qf hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · have hmem_r : (z1, z2) ∈ rest := hsub (z1, z2) (by simp)
            have hsz : sizeOf z2 < sizeOf rest := by
              have h1 := List.sizeOf_lt_of_mem hmem_r
              have h2 : sizeOf z2 < sizeOf (z1, z2) := by simp
              omega
            exact height_eq_towerHeight z2 hl.2.1
          · exact ihl (fun x hx ↦ hsub x (by simp [hx])) hl.2.2.2 qf hm
      exact this rest (fun _ hx ↦ hx) hrest
    have hepos : e.eval ≠ 0 := by have := TowerFactorization.eval_pos e he; omega
    have hprime_pow : 2 ≤ p ^ e.eval := le_trans hp.two_le (Nat.le_self_pow hepos p)
    have htwo : 2 ≤ TowerFactorization.eval (.mk ((p, e) :: rest)) := by
      simp only [TowerFactorization.eval, TowerFactorization.eval.evalList]
      exact le_mul_of_le_of_one_le hprime_pow (evalList_pos rest hrest)
    have hvalid_cons : IsValidList ((p, e) :: rest) := by
      simp only [IsValidList]
      exact ⟨hp, he, hlt, hrest⟩
    rw [TowerFactorization.height, towerHeight_of_two_le htwo,
      heightList_eq_foldr ((p, e) :: rest) (by
        intro qf hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ih_head
        · exact ih_rest qf hmem)]
    simp only [TowerFactorization.eval]
    congr 1
    exact (sup_primeFactors_eq_foldr (primeFactors_evalList _ hvalid_cons)
      (factorization_evalList_of_mem _ hvalid_cons)).symm

private theorem towerFactorization_eq_aux :
    ∀ t₁ : TowerFactorization, t₁.IsValid →
      ∀ t₂ : TowerFactorization, t₂.IsValid → t₁.eval = t₂.eval → t₁ = t₂
  | .mk l₁, h₁, .mk l₂, h₂, heq => by
    congr 1
    have hlist :
        ∀ (a : List (ℕ × TowerFactorization)),
          TowerFactorization.IsValidList a →
          (∀ pe ∈ a, ∀ u : TowerFactorization, u.IsValid → pe.2.eval = u.eval → pe.2 = u) →
          ∀ (b : List (ℕ × TowerFactorization)),
            TowerFactorization.IsValidList b →
            TowerFactorization.eval.evalList a = TowerFactorization.eval.evalList b → a = b := by
      intro a
      induction a with
      | nil =>
        intro _ _ b hb heab
        cases b with
        | nil => rfl
        | cons qf bs =>
          rcases qf with ⟨q, e₂⟩
          simp only [TowerFactorization.IsValidList] at hb
          obtain ⟨hq, heq_v, _, hbs⟩ := hb
          simp only [TowerFactorization.eval.evalList] at heab
          have hqpos : e₂.eval ≠ 0 := by have := TowerFactorization.eval_pos e₂ heq_v; omega
          have hq2 : 2 ≤ q ^ e₂.eval := le_trans hq.two_le (Nat.le_self_pow hqpos q)
          have hpos : 1 ≤ TowerFactorization.eval.evalList bs := evalList_pos bs hbs
          nlinarith
      | cons pe as iha =>
        intro ha ih_a b hb heab
        rcases pe with ⟨p, e₁⟩
        have ha' : TowerFactorization.IsValidList ((p, e₁) :: as) := ha
        simp only [TowerFactorization.IsValidList] at ha
        obtain ⟨hp, he_v, hlt_a, has⟩ := ha
        cases b with
        | nil =>
          simp only [TowerFactorization.eval.evalList] at heab
          have hppos : e₁.eval ≠ 0 := by have := TowerFactorization.eval_pos e₁ he_v; omega
          have hp2 : 2 ≤ p ^ e₁.eval := le_trans hp.two_le (Nat.le_self_pow hppos p)
          have hpos : 1 ≤ TowerFactorization.eval.evalList as := evalList_pos as has
          nlinarith
        | cons qf bs =>
          rcases qf with ⟨q, e₂⟩
          have hb' : TowerFactorization.IsValidList ((q, e₂) :: bs) := hb
          simp only [TowerFactorization.IsValidList] at hb
          obtain ⟨_, hqf_v, hlt_b, hbs⟩ := hb
          have hpf1 := primeFactors_evalList ((p, e₁) :: as) ha'
          have hpf2 := primeFactors_evalList ((q, e₂) :: bs) hb'
          rw [heab] at hpf1
          have hsets := hpf1.symm.trans hpf2
          have hp_mem : p ∈ (((q, e₂) :: bs).map Prod.fst).toFinset := hsets ▸ (by simp)
          have hq_mem : q ∈ (((p, e₁) :: as).map Prod.fst).toFinset := hsets.symm ▸ (by simp)
          simp only [List.mem_toFinset, List.mem_map, List.mem_cons] at hp_mem hq_mem
          have hpq : p = q := by
            rcases hp_mem with ⟨x, rfl | hx, hxp⟩ <;> rcases hq_mem with ⟨y, rfl | hy, hyq⟩
            · exact hxp.symm
            · exact hxp.symm
            · exact hyq
            · have := hlt_b x hx
              have := hlt_a y hy
              omega
          have hfac1 := factorization_evalList_of_mem ((p, e₁) :: as) ha' (p, e₁) (by simp)
          have hfac2 := factorization_evalList_of_mem ((q, e₂) :: bs) hb' (q, e₂) (by simp)
          rw [heab, hpq] at hfac1
          have he_eq : e₁ = e₂ := ih_a (p, e₁) (by simp) e₂ hqf_v (hfac1.symm.trans hfac2)
          subst hpq
          subst he_eq
          simp only [TowerFactorization.eval.evalList] at heab
          have hr_eval : TowerFactorization.eval.evalList as =
              TowerFactorization.eval.evalList bs :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heab
          rw [iha has (fun z hz ↦ ih_a z (by simp [hz])) bs hbs hr_eval]
    refine hlist l₁ h₁ ?_ l₂ h₂ heq
    have hrec : ∀ (l : List (ℕ × TowerFactorization)),
        (∀ x ∈ l, x ∈ l₁) →
        TowerFactorization.IsValidList l →
        ∀ pe ∈ l, ∀ u : TowerFactorization, u.IsValid → pe.2.eval = u.eval → pe.2 = u := by
      intro l hsub hl
      induction l with
      | nil => intro _ hm; simp at hm
      | cons z zs ihl =>
        rcases z with ⟨z1, z2⟩
        simp only [TowerFactorization.IsValidList] at hl
        intro pe hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · have hmem_l₁ : (z1, z2) ∈ l₁ := hsub (z1, z2) (by simp)
          have hsz : sizeOf z2 < sizeOf l₁ := by
            have h1 := List.sizeOf_lt_of_mem hmem_l₁
            have h2 : sizeOf z2 < sizeOf (z1, z2) := by simp
            omega
          exact towerFactorization_eq_aux z2 hl.2.1
        · exact ihl (fun x hx ↦ hsub x (by simp [hx])) hl.2.2.2 pe hm
    exact hrec l₁ (fun _ hx ↦ hx) h₁
  termination_by t₁ => sizeOf t₁

/-- Two valid `TowerFactorization` trees with the same evaluated integer are identical. -/
theorem TowerFactorization.eq_of_eval_eq {t₁ t₂ : TowerFactorization}
    (h₁ : t₁.IsValid) (h₂ : t₂.IsValid) (heq : t₁.eval = t₂.eval) : t₁ = t₂ :=
  towerFactorization_eq_aux t₁ h₁ t₂ h₂ heq

/-- Construct the canonical valid `TowerFactorization` of any positive integer `n ≥ 1`. -/
def towerFactorize : ℕ → TowerFactorization
  | 0 => .mk []
  | 1 => .mk []
  | n + 2 =>
    let ps : List ℕ := (n + 2).primeFactors.sort (· ≤ ·)
    .mk (ps.attach.map fun p : {x // x ∈ ps} ↦
      have hp : p.1.Prime :=
        Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp p.2)
      have hlt : (n + 2).factorization p.1 < n + 2 :=
        (Nat.lt_pow_self hp.one_lt).trans_le
          (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) p.1))
      (p.1, towerFactorize ((n + 2).factorization p.1)))

private theorem towerFactorize_spec :
    ∀ n : ℕ, 1 ≤ n → (towerFactorize n).IsValid ∧ (towerFactorize n).eval = n
  | 0, h => by omega
  | 1, _ => by
    simp [towerFactorize, TowerFactorization.IsValid, TowerFactorization.IsValidList,
      TowerFactorization.eval, TowerFactorization.eval.evalList]
  | n + 2, _ => by
    let ps : List ℕ := (n + 2).primeFactors.sort (· ≤ ·)
    have hsort : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have hstrict : ps.Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsort i j hi hj hij) fun h ↦ by
          have hij_fin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.mp hnodup h
          exact hij.ne (congrArg Fin.val hij_fin)
    have hbranch_valid :
        ∀ l : List {x // x ∈ ps},
          l.Pairwise (fun a b ↦ a.1 < b.1) →
          TowerFactorization.IsValidList
            (l.map fun p : {x // x ∈ ps} ↦
              have hp : p.1.Prime :=
                Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp p.2)
              have hlt : (n + 2).factorization p.1 < n + 2 :=
                (Nat.lt_pow_self hp.one_lt).trans_le
                  (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) p.1))
              (p.1, towerFactorize ((n + 2).factorization p.1))) := by
      intro l hl
      induction l with
      | nil => simp [TowerFactorization.IsValidList]
      | cons a rest ihl =>
        rw [List.pairwise_cons] at hl
        have ha_mem : a.1 ∈ (n + 2).primeFactors := (Finset.mem_sort (· ≤ ·)).mp a.2
        have ha_prime : a.1.Prime := Nat.prime_of_mem_primeFactors ha_mem
        have ha_fac_pos : 1 ≤ (n + 2).factorization a.1 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_mem)
        have ha_lt : (n + 2).factorization a.1 < n + 2 :=
          (Nat.lt_pow_self ha_prime.one_lt).trans_le
            (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) a.1))
        simp only [List.map_cons, TowerFactorization.IsValidList]
        refine ⟨ha_prime, (towerFactorize_spec _ ha_fac_pos).1, ?_, ihl hl.2⟩
        intro qf hqf
        rw [List.mem_map] at hqf
        obtain ⟨b, hb, rfl⟩ := hqf
        exact hl.1 b hb
    have hbranch_eval :
        ∀ l : List {x // x ∈ ps},
          TowerFactorization.eval.evalList
            (l.map fun p : {x // x ∈ ps} ↦
              have hp : p.1.Prime :=
                Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp p.2)
              have hlt : (n + 2).factorization p.1 < n + 2 :=
                (Nat.lt_pow_self hp.one_lt).trans_le
                  (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) p.1))
              (p.1, towerFactorize ((n + 2).factorization p.1))) =
          (l.map fun p : {x // x ∈ ps} ↦ p.1 ^ (n + 2).factorization p.1).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ihl =>
        have ha_mem : a.1 ∈ (n + 2).primeFactors := (Finset.mem_sort (· ≤ ·)).mp a.2
        have ha_prime : a.1.Prime := Nat.prime_of_mem_primeFactors ha_mem
        have ha_fac_pos : 1 ≤ (n + 2).factorization a.1 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_mem)
        have ha_lt : (n + 2).factorization a.1 < n + 2 :=
          (Nat.lt_pow_self ha_prime.one_lt).trans_le
            (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) a.1))
        simp only [List.map_cons, TowerFactorization.eval.evalList, List.prod_cons]
        rw [(towerFactorize_spec _ ha_fac_pos).2, ihl]
    have hattach_pw : ps.attach.Pairwise (fun a b ↦ a.1 < b.1) := by
      rw [← List.pairwise_map]
      simpa using hstrict
    refine ⟨?_, ?_⟩
    · rw [towerFactorize, TowerFactorization.IsValid]
      exact hbranch_valid ps.attach hattach_pw
    · rw [towerFactorize, TowerFactorization.eval, hbranch_eval ps.attach]
      have hmap : (ps.attach.map fun p : {x // x ∈ ps} ↦ p.1 ^ (n + 2).factorization p.1) =
          ps.map (fun p ↦ p ^ (n + 2).factorization p) := by
        simp
      rw [hmap, ((Finset.sort_perm_toList (n + 2).primeFactors (· ≤ ·)).map _).prod_eq,
        Finset.prod_map_toList, ← Nat.support_factorization]
      change (n + 2).factorization.prod (fun x1 x2 ↦ x1 ^ x2) = n + 2
      have hne : ((n + 2).factorization.prod fun x1 x2 ↦ x1 ^ x2) ≠ 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors
            (Nat.support_factorization (n + 2) ▸ hp)).ne_zero
      have hpos : n + 2 ≠ 0 := by omega
      have hfac := Nat.factorization_prod_pow_eq_self fun p hp ↦
        Nat.prime_of_mem_primeFactors (Nat.support_factorization (n + 2) ▸ hp)
      exact Nat.factorization_inj hne hpos hfac

/-- **Existence and uniqueness of the tower factorization** (Section 1): every integer `n ≥ 1`
admits a unique valid prime-power tower factorization tree evaluating to `n`. -/
theorem existsUnique_towerFactorization {n : ℕ} (hn : 1 ≤ n) :
    ∃! t : TowerFactorization, t.IsValid ∧ t.eval = n :=
  ⟨towerFactorize n, towerFactorize_spec n hn,
    fun _ ht ↦ TowerFactorization.eq_of_eval_eq ht.1 (towerFactorize_spec n hn).1
      (ht.2.trans (towerFactorize_spec n hn).2.symm)⟩

/-! ### Level sets `D_k`, `C_k`, natural density, and characteristic functions `λ_k` -/

/-- The set `D_k` of positive integers `n` whose tower factorization has height `k`. -/
def towerHeightSetEq (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ towerHeight n = k}

@[simp]
theorem mem_towerHeightSetEq {k n : ℕ} :
    n ∈ towerHeightSetEq k ↔ 1 ≤ n ∧ towerHeight n = k :=
  Iff.rfl

/-- The set `C_k` of positive integers `n` whose tower factorization has height at most `k`. -/
def towerHeightSetLe (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ towerHeight n ≤ k}

@[simp]
theorem mem_towerHeightSetLe {k n : ℕ} :
    n ∈ towerHeightSetLe k ↔ 1 ≤ n ∧ towerHeight n ≤ k :=
  Iff.rfl

/-- Natural (asymptotic) density of a set `S : Set ℕ`: the limit as `N → ∞` of
`#{n ∈ [1, N] : n ∈ S} / N`. -/
def HasNatDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((S ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) atTop (𝓝 d)

theorem hasNatDensity_iff {S : Set ℕ} {d : ℝ} :
    HasNatDensity S d ↔
      Tendsto (fun N : ℕ ↦ ((S ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- Natural density of a set of natural numbers is unique when it exists. -/
theorem HasNatDensity.unique {S : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasNatDensity S d₁) (h₂ : HasNatDensity S d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `D_0 = {1}` is the singleton set of `1`. -/
theorem towerHeightSetEq_zero : towerHeightSetEq 0 = {1} := by
  ext n
  simp only [towerHeightSetEq, Set.mem_ofPred_eq, towerHeight_eq_zero_iff, Set.mem_singleton_iff]
  omega

/-- `D_0 = {1}` has natural density `0`. -/
theorem hasNatDensity_towerHeightSetEq_zero : HasNatDensity (towerHeightSetEq 0) 0 := by
  rw [HasNatDensity, towerHeightSetEq_zero]
  refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hinter : ({1} : Set ℕ) ∩ Set.Icc 1 N = {1} :=
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ⟨le_rfl, hN⟩)
  rw [Function.comp_apply, hinter, Set.ncard_singleton, Nat.cast_one, one_div]

/-- `C_k` is the disjoint union `D_0 ∪ D_1 ∪ ⋯ ∪ D_k` (where `D_0 = {1}`). -/
theorem towerHeightSetLe_eq_biUnion (k : ℕ) :
    towerHeightSetLe k = ⋃ i ∈ Finset.Icc 0 k, towerHeightSetEq i := by
  ext n
  simp only [towerHeightSetLe, towerHeightSetEq, Set.mem_ofPred_eq, Set.mem_iUnion,
    Finset.mem_Icc, exists_prop]
  refine ⟨fun ⟨hn, hle⟩ ↦ ⟨towerHeight n, ⟨Nat.zero_le _, hle⟩, hn, rfl⟩,
    fun ⟨i, ⟨_, hik⟩, hn, hi⟩ ↦ ⟨hn, hi ▸ hik⟩⟩

/-- If each `D_i` (`1 ≤ i ≤ k`) has natural density `d i`, then `C_k` has natural density
`∑ i ∈ Icc 1 k, d i`. -/
theorem hasNatDensity_towerHeightSetLe_of_sum {k : ℕ} {d : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, HasNatDensity (towerHeightSetEq i) (d i)) :
    HasNatDensity (towerHeightSetLe k) (∑ i ∈ Finset.Icc 1 k, d i) := by
  classical
  let d0 : ℕ → ℝ := fun i ↦ if i = 0 then 0 else d i
  have hd0 : ∀ i ∈ Finset.Icc 0 k, HasNatDensity (towerHeightSetEq i) (d0 i) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [d0] using hasNatDensity_towerHeightSetEq_zero
    · simp only [d0, hi0, ↓reduceIte]
      rw [Finset.mem_Icc] at hi
      exact hd i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
  have hsum_eq : ∑ i ∈ Finset.Icc 0 k, d0 i = ∑ i ∈ Finset.Icc 1 k, d i := by
    have hinsert : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hinsert, Finset.sum_insert (by simp)]
    simp only [d0, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
  rw [HasNatDensity, ← hsum_eq]
  have hsum : Tendsto (fun N : ℕ ↦
      ∑ i ∈ Finset.Icc 0 k, ((towerHeightSetEq i ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ))
      atTop (𝓝 (∑ i ∈ Finset.Icc 0 k, d0 i)) :=
    tendsto_finsetSum (Finset.Icc 0 k) fun i hi ↦ hd0 i hi
  refine hsum.congr fun N ↦ ?_
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have htoFinset (S : Set ℕ) :
      (S ∩ Set.Icc 1 N).ncard = ((Finset.Icc 1 N).filter (fun x ↦ x ∈ S)).card := by
    rw [Set.ncard_eq_toFinset_card _ ((Set.finite_Icc 1 N).inter_of_right _)]
    congr 1
    ext x
    simp [and_comm]
  rw [htoFinset]
  simp_rw [htoFinset]
  have hpart : (Finset.Icc 1 N).filter (fun x ↦ x ∈ towerHeightSetLe k) =
      (Finset.Icc 0 k).biUnion fun i ↦
        (Finset.Icc 1 N).filter (fun x ↦ x ∈ towerHeightSetEq i) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion]
    simp only [towerHeightSetLe, towerHeightSetEq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, _, hle⟩
      exact ⟨towerHeight n, ⟨Nat.zero_le _, hle⟩, ⟨hn1, hnN⟩, hn1, rfl⟩
    · rintro ⟨i, ⟨_, hik⟩, ⟨hn1, hnN⟩, _, hi⟩
      exact ⟨⟨hn1, hnN⟩, hn1, hi ▸ hik⟩
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hni hnj
  rw [Finset.mem_filter] at hni hnj
  simp only [towerHeightSetEq, Set.mem_ofPred_eq] at hni hnj
  exact hij (hni.2.2.symm.trans hnj.2.2)

/-- For `k ≥ 2`, if `C_k` has density `c_k` and `C_{k-1}` has density `c_{k-1}`, then `D_k` has
density `c_k - c_{k-1}`. -/
theorem hasNatDensity_towerHeightSetEq_of_sub {k : ℕ} (hk : 2 ≤ k) {c_k c_prev : ℝ}
    (hck : HasNatDensity (towerHeightSetLe k) c_k)
    (hcprev : HasNatDensity (towerHeightSetLe (k - 1)) c_prev) :
    HasNatDensity (towerHeightSetEq k) (c_k - c_prev) := by
  rw [HasNatDensity]
  refine (hck.sub hcprev).congr fun N ↦ ?_
  rw [← sub_div]
  congr 1
  have hsub : towerHeightSetLe (k - 1) ∩ Set.Icc 1 N ⊆ towerHeightSetLe k ∩ Set.Icc 1 N := by
    rintro n ⟨⟨hn, hle⟩, hIcc⟩
    exact ⟨⟨hn, by omega⟩, hIcc⟩
  have hsdiff : (towerHeightSetLe k ∩ Set.Icc 1 N) \ (towerHeightSetLe (k - 1) ∩ Set.Icc 1 N) =
      towerHeightSetEq k ∩ Set.Icc 1 N := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_inter_iff, towerHeightSetLe, towerHeightSetEq,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hn, hle⟩, hIcc⟩, hnot⟩
      refine ⟨⟨hn, ?_⟩, hIcc⟩
      by_contra hne
      exact hnot ⟨⟨hn, by omega⟩, hIcc⟩
    · rintro ⟨⟨hn, heq⟩, hIcc⟩
      exact ⟨⟨⟨hn, by omega⟩, hIcc⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩
  rw [← hsdiff, Set.ncard_sdiff hsub ((Set.finite_Icc 1 N).inter_of_right _),
    Nat.cast_sub (Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).inter_of_right _))]

/-- The characteristic arithmetic function `λ_k` of `C_k`, mapping `n ≥ 1` to `1` if `h(n) ≤ k`
and `0` if `h(n) ≥ k + 1` (and `0` at `n = 0`). -/
def towerIndicator (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else if towerHeight n ≤ k then 1 else 0
  map_zero' := rfl

@[simp]
theorem towerIndicator_zero (k : ℕ) : towerIndicator k 0 = 0 := rfl

theorem towerIndicator_apply_of_pos {k n : ℕ} (hn : 1 ≤ n) :
    towerIndicator k n = if towerHeight n ≤ k then 1 else 0 := by
  have hne : n ≠ 0 := by omega
  simp [towerIndicator, hne]

@[simp]
theorem towerIndicator_one_apply (k : ℕ) : towerIndicator k 1 = 1 := by
  simp [towerIndicator]

/-- `λ_k(n)` takes values in `{0, 1}`. -/
theorem towerIndicator_nonneg (k n : ℕ) : 0 ≤ towerIndicator k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [towerIndicator_apply_of_pos (Nat.one_le_iff_ne_zero.mpr hn)]
    split_ifs <;> norm_num

theorem towerIndicator_le_one (k n : ℕ) : towerIndicator k n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [towerIndicator_apply_of_pos (Nat.one_le_iff_ne_zero.mpr hn)]
    split_ifs <;> norm_num

/-- `λ_1(n) = μ(n)^2` for all `n : ℕ`. -/
theorem towerIndicator_one_eq_moebius_sq (n : ℕ) :
    towerIndicator 1 n = ((ArithmeticFunction.moebius n : ℝ)) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [towerIndicator_apply_of_pos hpos]
    by_cases hsq : Squarefree n
    · have hle : towerHeight n ≤ 1 := (towerHeight_le_one_iff hpos).mpr hsq
      simp only [hle, ↓reduceIte]
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    · have hnot : ¬towerHeight n ≤ 1 := mt (towerHeight_le_one_iff hpos).mp hsq
      simp only [hnot, ↓reduceIte]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp

/-- General recurrence `λ_{k+1}(n) = ∏_{p ∣ n} λ_k(v_p(n))` for `n ≥ 1`. -/
theorem towerIndicator_recur {k n : ℕ} (hn : 1 ≤ n) :
    towerIndicator (k + 1) n =
      ∏ p ∈ n.primeFactors, towerIndicator k (n.factorization p) := by
  rcases eq_or_lt_of_le hn with rfl | htwo
  · simp
  · rw [towerIndicator_apply_of_pos hn, towerHeight_of_two_le htwo]
    have hmem_pos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    by_cases hle :
        (n.primeFactors.sup fun p ↦ towerHeight (n.factorization p)) ≤ k
    · have hle' : 1 + (n.primeFactors.sup fun p ↦ towerHeight (n.factorization p)) ≤ k + 1 := by
        omega
      rw [eq_comm]
      simp only [hle', ↓reduceIte]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hp_le : towerHeight (n.factorization p) ≤ k := (Finset.le_sup hp).trans hle
      rw [towerIndicator_apply_of_pos (hmem_pos p hp)]
      simp only [hp_le, ↓reduceIte]
    · have hnot : ¬1 + (n.primeFactors.sup fun p ↦ towerHeight (n.factorization p)) ≤ k + 1 := by
        omega
      rw [eq_comm]
      simp only [hnot, ↓reduceIte]
      push Not at hle
      have hne : n.primeFactors.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hle
      obtain ⟨p₀, hp₀, hgt⟩ : ∃ p ∈ n.primeFactors, k < towerHeight (n.factorization p) := by
        by_contra hall
        push Not at hall
        exact (Finset.sup_le hall).not_gt hle
      refine Finset.prod_eq_zero hp₀ ?_
      have hp_not : ¬towerHeight (n.factorization p₀) ≤ k := by omega
      rw [towerIndicator_apply_of_pos (hmem_pos p₀ hp₀)]
      simp only [hp_not, ↓reduceIte]

/-- For every `k ≥ 1`, `λ_k` is a multiplicative arithmetic function. -/
theorem towerIndicator_isMultiplicative {k : ℕ} (hk : 1 ≤ k) :
    (towerIndicator k).IsMultiplicative := by
  refine ⟨towerIndicator_one_apply k, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [towerIndicator_one_eq_moebius_sq]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [towerIndicator_recur hmn, towerIndicator_recur hm, towerIndicator_recur hn,
      hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors,
      Nat.factorization_mul hm0 hn0]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hndvd : ¬p ∣ n := fun h ↦
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hndvd : ¬p ∣ m := fun h ↦
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hcop ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]

/-- For every `k ≥ 1`, prime `p`, and exponent `r ≥ 1`, `λ_{k+1}(p^r) = λ_k(r)`. -/
theorem towerIndicator_prime_pow {k p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    towerIndicator (k + 1) (p ^ r) = towerIndicator k r := by
  rw [towerIndicator_recur (pow_pos hp.pos r), Nat.primeFactors_pow p (by omega),
    hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Special case `k = 2`: `λ_2(p^r) = μ(r)^2` for all primes `p` and `r ≥ 1`. -/
theorem towerIndicator_two_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    towerIndicator 2 (p ^ r) = ((ArithmeticFunction.moebius r : ℝ)) ^ 2 := by
  rw [towerIndicator_prime_pow hp hr, towerIndicator_one_eq_moebius_sq]

end Papers.arxiv_2308_09149
