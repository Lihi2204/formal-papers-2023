module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Landau's Function `F(n)`

This module defines Landau's function `F(n)` (Section 2 of `arXiv:2307.16700`, lines 365–393)
as the maximum least common multiple of positive integers summing to `n`, proves its equivalence
with the maximum product of powers of distinct primes summing to at most `n`, proves
`Nat.Coprime n (landau n)` for every prime `n > 4` (used in `thÑLnF(n)-lowerbound`), and
evaluates `landau 12 = 60` and `landau 13 = 60`.

## Main definitions

- `landau`: Landau's function `F(n) = max { lcm(λ₁, ..., λᵣ) | λᵢ > 0, ∑ λᵢ = n }`.
- `primePowSum`: the sum `∑ p ∈ m.primeFactors, p ^ (m.factorization p)` of maximal prime-power
  divisors of `m`.

## Main results

- `lcm_le_landau`: any list of positive integers with sum `≤ n` has `lcm ≤ landau n`.
- `sum_primePow_landau_le`: the maximal prime-power factors of `landau n` sum to at most `n`.
- `landau_eq_sSup_primePow`: prime-power characterization of `landau n`.
- `coprime_landau_of_prime`: `Nat.Coprime n (landau n)` for every prime `n > 4`.
- `landau_twelve` and `landau_thirteen`: `landau 12 = 60` and `landau 13 = 60`.
-/

public section

namespace Papers.arxiv_2307_16700

/-- The set of least common multiples of lists of positive integers summing to `n`. -/
def landauSet (n : ℕ) : Set ℕ :=
  { m | ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = n ∧ m = L.foldr Nat.lcm 1 }

/-- Landau's function `F(n) = max { lcm(λ₁, ..., λᵣ) | λᵢ > 0, λ₁ + ... + λᵣ = n }`. -/
noncomputable def landau (n : ℕ) : ℕ :=
  sSup (landauSet n)

/-- Sum of the maximal prime-power divisors of `m`: `∑ p ∈ m.primeFactors, p ^ (m.factorization p)`.
For `m = p₁^{k₁} ⋯ pᵣ^{kᵣ}`, this equals `p₁^{k₁} + ⋯ + pᵣ^{kᵣ}`. -/
def primePowSum (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, p ^ (m.factorization p)

theorem primePowSum_eq (m : ℕ) :
    primePowSum m = ∑ p ∈ m.primeFactors, p ^ (m.factorization p) := by
  unfold primePowSum; rfl

private lemma list_foldr_lcm_pos : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → 0 < L.foldr Nat.lcm 1
  | [], _ => Nat.zero_lt_one
  | x :: xs, h => by
    simp only [List.foldr_cons]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (Nat.ne_of_gt (h x List.mem_cons_self))
      (Nat.ne_of_gt (list_foldr_lcm_pos xs (fun y hy => h y (List.mem_cons_of_mem x hy)))))

private lemma list_foldr_lcm_le_prod : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) →
    L.foldr Nat.lcm 1 ≤ L.prod
  | [], _ => le_rfl
  | x :: xs, h => by
    simp only [List.foldr_cons, List.prod_cons]
    have hx : 0 < x := h x List.mem_cons_self
    have hxs := list_foldr_lcm_le_prod xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hlcm : Nat.lcm x (xs.foldr Nat.lcm 1) ≤ x * xs.foldr Nat.lcm 1 := by
      have hpos : 0 < Nat.gcd x (xs.foldr Nat.lcm 1) :=
        Nat.gcd_pos_of_pos_left _ hx
      have hmul := Nat.gcd_mul_lcm x (xs.foldr Nat.lcm 1)
      nlinarith
    exact le_trans hlcm (Nat.mul_le_mul_left x hxs)

private lemma list_prod_le_pow_sum : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) →
    L.prod ≤ (L.sum + 1) ^ L.length
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.prod_cons, List.sum_cons, List.length_cons, pow_succ']
    have hx_le : x ≤ x + xs.sum + 1 := by omega
    have ih := list_prod_le_pow_sum xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hpow : (xs.sum + 1) ^ xs.length ≤ (x + xs.sum + 1) ^ xs.length :=
      Nat.pow_le_pow_left (by omega) _
    exact Nat.mul_le_mul hx_le (le_trans ih hpow)

private lemma list_length_le_sum : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → L.length ≤ L.sum
  | [], _ => le_rfl
  | x :: xs, h => by
    have hx : 1 ≤ x := h x List.mem_cons_self
    have ih := list_length_le_sum xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma landauSet_bddAbove (n : ℕ) : BddAbove (landauSet n) := by
  refine ⟨(n + 1) ^ n, ?_⟩
  rintro m ⟨L, hpos, hsum, rfl⟩
  have h1 := list_foldr_lcm_le_prod L hpos
  have h2 := list_prod_le_pow_sum L hpos
  have h3 := list_length_le_sum L hpos
  rw [hsum] at h2 h3
  exact le_trans (le_trans h1 h2) (Nat.pow_le_pow_right (Nat.succ_pos n) h3)

private lemma one_mem_landauSet (n : ℕ) : 1 ∈ landauSet n := by
  refine ⟨List.replicate n 1, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_replicate] at hx
    omega
  · simp
  · induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.foldr_cons, Nat.lcm_one_left]
      exact ih

theorem landauSet_nonempty (n : ℕ) : (landauSet n).Nonempty :=
  ⟨1, one_mem_landauSet n⟩

/-- `landau n` is achieved by some partition of `n` into positive integers. -/
theorem exists_partition_landau (n : ℕ) :
    ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = n ∧ L.foldr Nat.lcm 1 = landau n := by
  have hmem : landau n ∈ landauSet n :=
    Nat.sSup_mem (landauSet_nonempty n) (landauSet_bddAbove n)
  rcases hmem with ⟨L, hpos, hsum, heq⟩
  exact ⟨L, hpos, hsum, heq.symm⟩

/-- Every list of positive integers with sum `= n` has `lcm ≤ landau n`. -/
theorem lcm_le_landau_of_sum_eq {n : ℕ} {L : List ℕ}
    (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    L.foldr Nat.lcm 1 ≤ landau n :=
  le_csSup (landauSet_bddAbove n) ⟨L, hpos, hsum, rfl⟩

private lemma foldr_lcm_append_replicate_one (L : List ℕ) (k : ℕ) :
    (L ++ List.replicate k 1).foldr Nat.lcm 1 = L.foldr Nat.lcm 1 := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.foldr_nil]
    induction k with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  | cons x xs ih =>
    simp [List.cons_append, ih]

/-- Every list of positive integers with sum `≤ n` has `lcm ≤ landau n`. -/
theorem lcm_le_landau {n : ℕ} {L : List ℕ}
    (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum ≤ n) :
    L.foldr Nat.lcm 1 ≤ landau n := by
  have h1 : (L ++ List.replicate (n - L.sum) 1).foldr Nat.lcm 1 ≤ landau n := by
    apply lcm_le_landau_of_sum_eq
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpos x hx
      · rw [List.mem_replicate] at hx; omega
    · simp; omega
  rwa [foldr_lcm_append_replicate_one] at h1

theorem landau_pos (n : ℕ) : 0 < landau n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_csSup (landauSet_bddAbove n) (one_mem_landauSet n))

theorem landau_mono {m n : ℕ} (hmn : m ≤ n) : landau m ≤ landau n := by
  obtain ⟨L, hpos, hsum, hlcm⟩ := exists_partition_landau m
  rw [← hlcm]
  exact lcm_le_landau hpos (by omega)

theorem le_landau {n : ℕ} (hn : 0 < n) : n ≤ landau n := by
  have h := lcm_le_landau (n := n) (L := [n]) (by simpa using hn) (by simp)
  simpa using h

private lemma primePow_dvd_list_foldr_lcm {p k : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, p ^ k ∣ L.foldr Nat.lcm 1 → k = 0 ∨ ∃ x ∈ L, p ^ k ∣ x
  | [], hdvd => by
    left
    simp only [List.foldr_nil] at hdvd
    have h1 : p ^ k = 1 := Nat.eq_one_of_dvd_one hdvd
    by_contra hk
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
    omega
  | x :: xs, hdvd => by
    simp only [List.foldr_cons] at hdvd
    by_cases hk : k = 0
    · exact Or.inl hk
    · have hprime_or : p ^ k ∣ x ∨ p ^ k ∣ xs.foldr Nat.lcm 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2⟩ := hnot
        -- Compare p-adic valuations
        by_cases hx0 : x = 0
        · exact h1 (hx0 ▸ dvd_zero _)
        by_cases hy0 : xs.foldr Nat.lcm 1 = 0
        · exact h2 (hy0 ▸ dvd_zero _)
        have hlt1 : x.factorization p < k := by
          by_contra hge
          push Not at hge
          exact h1 (dvd_trans (pow_dvd_pow p hge) (Nat.ordProj_dvd x p))
        have hlt2 : (xs.foldr Nat.lcm 1).factorization p < k := by
          by_contra hge
          push Not at hge
          exact h2 (dvd_trans (pow_dvd_pow p hge) (Nat.ordProj_dvd _ p))
        have hmax : (Nat.lcm x (xs.foldr Nat.lcm 1)).factorization p =
            max (x.factorization p) ((xs.foldr Nat.lcm 1).factorization p) := by
          rw [Nat.factorization_lcm hx0 hy0, Finsupp.sup_apply]
        have hge_lcm : k ≤ (Nat.lcm x (xs.foldr Nat.lcm 1)).factorization p := by
          have hlne : Nat.lcm x (xs.foldr Nat.lcm 1) ≠ 0 := Nat.lcm_ne_zero hx0 hy0
          exact (hp.pow_dvd_iff_le_factorization hlne).mp hdvd
        omega
      rcases hprime_or with hx | hxs
      · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
      · rcases primePow_dvd_list_foldr_lcm hp xs hxs with hk0 | ⟨y, hy, hdy⟩
        · exact Or.inl hk0
        · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hdy⟩

private lemma sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 2 ≤ f i) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb⟩ := hs
      have hb2 : 2 ≤ f b := hf b (Finset.mem_insert_of_mem hb)
      have hprod2 : 2 ≤ ∏ i ∈ s, f i := by
        calc 2 ≤ f b := hb2
          _ ≤ ∑ i ∈ s, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
          _ ≤ ∏ i ∈ s, f i := ih'
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

private lemma coprime_finset_prod_right {ι : Type*} {a : ℕ} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul_right
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- For any finite set of distinct primes `S` and exponents `e`, if every `p ^ (e p)` divides `x`
with `x > 0` and `e p ≥ 1`, then `∑ p ∈ S, p ^ (e p) ≤ x`. -/
private lemma sum_primePow_le_of_forall_dvd {S : Finset ℕ} {e : ℕ → ℕ} {x : ℕ}
    (hx : 0 < x) (hprime : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (hdvd : ∀ p ∈ S, p ^ (e p) ∣ x) :
    ∑ p ∈ S, p ^ (e p) ≤ x := by
  classical
  have h1 : ∑ p ∈ S, p ^ (e p) ≤ ∏ p ∈ S, p ^ (e p) := by
    apply sum_le_prod_of_two_le
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have he1 : 1 ≤ e p := he p hp
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e p) := Nat.pow_le_pow_right (by omega) he1
  have hprod_dvd : ∏ p ∈ S, p ^ (e p) ∣ x := by
    clear h1 he
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_prime := hprime a (Finset.mem_insert_self a s)
      have ha_dvd := hdvd a (Finset.mem_insert_self a s)
      have hs_dvd := ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
        apply coprime_finset_prod_right
        intro p hp
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (ha_prime.coprime_iff_not_dvd.mpr fun h =>
          hne ((Nat.prime_dvd_prime_iff_eq ha_prime
            (hprime p (Finset.mem_insert_of_mem hp))).mp h)).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  exact le_trans h1 (Nat.le_of_dvd hx hprod_dvd)

private lemma list_sum_eq_fin_sum (L : List ℕ) : L.sum = ∑ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ, ih]
    simp

/-- The sum of the maximal prime-power divisors of `L.foldr Nat.lcm 1` is at most `L.sum`. -/
theorem primePowSum_foldr_lcm_le {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) :
    primePowSum (L.foldr Nat.lcm 1) ≤ L.sum := by
  classical
  by_cases hnil : L = []
  · subst hnil; simp [primePowSum]
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hnil
  let m := L.foldr Nat.lcm 1
  have hm : 0 < m := list_foldr_lcm_pos L hpos
  have hassign : ∀ p ∈ m.primeFactors, ∃ i : Fin L.length, p ^ (m.factorization p) ∣ L[i] := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfac_pos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    rcases primePow_dvd_list_foldr_lcm hpr L hdvd with h0 | ⟨x, hx, hdx⟩
    · omega
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hi⟩, hdx⟩
  choose f hf using fun p : {p // p ∈ m.primeFactors} => hassign p.1 p.2
  have hsum_eq : primePowSum m =
      ∑ i : Fin L.length,
        ∑ p ∈ m.primeFactors.filter (fun p => ∃ h : p ∈ m.primeFactors, f ⟨p, h⟩ = i),
          p ^ (m.factorization p) := by
    unfold primePowSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => if h : p ∈ m.primeFactors then
      f ⟨p, h⟩ else ⟨0, hLpos⟩) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, heq⟩
      exact ⟨hp, hp, by simpa [hp] using heq⟩
    · rintro ⟨hp, hp', heq⟩
      exact ⟨hp, by simpa [hp] using heq⟩
  rw [hsum_eq, list_sum_eq_fin_sum L]
  apply Finset.sum_le_sum
  intro i _
  apply sum_primePow_le_of_forall_dvd (hpos L[i] (List.getElem_mem _))
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · intro p hp
    have hpm := (Finset.mem_filter.mp hp).1
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hm.ne'
      (Nat.dvd_of_mem_primeFactors hpm)
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpm, rfl⟩
    exact hf ⟨p, hpm⟩

/-- Key property of Landau's function (line 680 of `arXiv:2307.16700`):
if `F(n) = p₁^{k₁} ⋯ pᵣ^{kᵣ}`, then `p₁^{k₁} + ⋯ + pᵣ^{kᵣ} ≤ n`. -/
theorem primePowSum_landau_le (n : ℕ) : primePowSum (landau n) ≤ n := by
  obtain ⟨L, hpos, hsum, hlcm⟩ := exists_partition_landau n
  rw [← hlcm, ← hsum]
  exact primePowSum_foldr_lcm_le hpos

private lemma coprime_list_prod_right {a : ℕ} : ∀ l : List ℕ,
    (∀ b ∈ l, Nat.Coprime a b) → Nat.Coprime a l.prod
  | [], _ => Nat.coprime_one_right a
  | b :: bs, h => by
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right
      (coprime_list_prod_right bs (fun x hx => h x (List.mem_cons_of_mem b hx)))

/-- Any product of pairwise coprime positive integers summing to at most `n` is `≤ landau n`. -/
theorem prod_le_landau_of_pairwise_coprime {n : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hpos : ∀ p ∈ S, 0 < f p)
    (hcop : (S : Set ℕ).Pairwise fun p q => Nat.Coprime (f p) (f q))
    (hsum : ∑ p ∈ S, f p ≤ n) :
    ∏ p ∈ S, f p ≤ landau n := by
  classical
  let L := S.toList.map f
  have hLpos : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp only [L, List.mem_map, Finset.mem_toList] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact hpos p hp
  have hLsum : L.sum ≤ n := by
    have : L.sum = ∑ p ∈ S, f p := by simp [L]
    omega
  have hLlcm : L.foldr Nat.lcm 1 = ∏ p ∈ S, f p := by
    have hnodup : S.toList.Nodup := Finset.nodup_toList S
    have haux : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p ∈ S) →
        (l.map f).foldr Nat.lcm 1 = (l.map f).prod := by
      intro l hl hsub
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.foldr_cons, List.prod_cons]
        rw [ih hl.2 (fun p hp => hsub p (List.mem_cons_of_mem a hp))]
        apply Nat.Coprime.lcm_eq_mul
        apply coprime_list_prod_right
        intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨q, hq, rfl⟩
        have hne : a ≠ q := fun h => hl.1 (h ▸ hq)
        exact hcop (hsub a List.mem_cons_self) (hsub q (List.mem_cons_of_mem a hq)) hne
    rw [haux S.toList hnodup (fun p hp => Finset.mem_toList.mp hp)]
    simp
  rw [← hLlcm]
  exact lcm_le_landau hLpos hLsum

/-- Prime-power characterization of Landau's function (Section 2, lines 384–393):
`landau n` is the maximum product of powers of distinct primes whose sum is `≤ n`. -/
theorem landau_eq_sSup_primePow (n : ℕ) :
    landau n =
      sSup { m : ℕ | ∃ (S : Finset ℕ) (k : ℕ → ℕ),
        (∀ p ∈ S, p.Prime ∧ 0 < k p) ∧
        (∑ p ∈ S, p ^ (k p) ≤ n) ∧
        m = ∏ p ∈ S, p ^ (k p) } := by
  let P := { m : ℕ | ∃ (S : Finset ℕ) (k : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 0 < k p) ∧
    (∑ p ∈ S, p ^ (k p) ≤ n) ∧
    m = ∏ p ∈ S, p ^ (k p) }
  have hsub : ∀ m ∈ P, m ≤ landau n := by
    rintro m ⟨S, k, hpk, hsum, rfl⟩
    apply prod_le_landau_of_pairwise_coprime
    · intro p hp; exact pow_pos (hpk p hp).1.pos _
    · intro p hp q hq hpq
      exact (((hpk p hp).1.coprime_iff_not_dvd.mpr fun h =>
        hpq ((Nat.prime_dvd_prime_iff_eq (hpk p hp).1 (hpk q hq).1).mp h))).pow _ _
    · exact hsum
  have hmem : landau n ∈ P := by
    refine ⟨(landau n).primeFactors, fun p => (landau n).factorization p, ?_, ?_, ?_⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact ⟨hpr, Nat.Prime.factorization_pos_of_dvd hpr (landau_pos n).ne'
        (Nat.dvd_of_mem_primeFactors hp)⟩
    · exact primePowSum_landau_le n
    · exact (Nat.prod_factorization_pow_eq_self (landau_pos n).ne').symm
  exact le_antisymm (le_csSup ⟨landau n, hsub⟩ hmem) (csSup_le ⟨landau n, hmem⟩ hsub)

/-- For every prime `n > 4`, `n` and `landau n` are coprime (proof of `thÑLnF(n)-lowerbound`,
lines 824–831 of `arXiv:2307.16700`). -/
theorem coprime_landau_of_prime {n : ℕ} (hp : n.Prime) (hn : 4 < n) :
    Nat.Coprime n (landau n) := by
  have hodd : ¬ 2 ∣ n := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    omega
  have hcop2 : Nat.Coprime 2 (n - 2) := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    apply hodd
    have : n = (n - 2) + 2 := by omega
    rw [this]
    exact dvd_add h2 dvd_rfl
  have hgt : n < landau n := by
    have hlcm : [2, n - 2].foldr Nat.lcm 1 ≤ landau n :=
      lcm_le_landau (by intro x hx; simp at hx; omega) (by simp; omega)
    simp only [List.foldr_cons, List.foldr_nil, Nat.lcm_one_right] at hlcm
    rw [hcop2.lcm_eq_mul] at hlcm
    omega
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hmem : n ∈ (landau n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, (landau_pos n).ne'⟩
  have hle_sum : primePowSum (landau n) ≤ n := primePowSum_landau_le n
  have hfac_pos : 1 ≤ (landau n).factorization n :=
    Nat.Prime.factorization_pos_of_dvd hp (landau_pos n).ne' hdvd
  have hpow_ge : n ≤ n ^ ((landau n).factorization n) :=
    Nat.le_self_pow (by omega) n
  have hsingle : n ^ ((landau n).factorization n) ≤ primePowSum (landau n) :=
    Finset.single_le_sum (f := fun p => p ^ ((landau n).factorization p))
      (fun _ _ => Nat.zero_le _) hmem
  have hpow_eq : n ^ ((landau n).factorization n) = n := by omega
  have hothers_zero :
      ∑ p ∈ (landau n).primeFactors.erase n, p ^ ((landau n).factorization p) = 0 := by
    have hsplit := Finset.add_sum_erase (landau n).primeFactors
      (fun p => p ^ ((landau n).factorization p)) hmem
    unfold primePowSum at hle_sum
    omega
  have herase_empty : (landau n).primeFactors.erase n = ∅ := by
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp'
    have hle0 := Finset.single_le_sum (f := fun q => q ^ ((landau n).factorization q))
      (fun _ _ => Nat.zero_le _) hp'
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp')
    have hpos_p : 0 < p ^ ((landau n).factorization p) := pow_pos hp_prime.pos _
    omega
  have hpf_eq : (landau n).primeFactors = {n} := by
    ext p
    by_cases hpn : p = n
    · simp [hpn, hmem]
    · simp only [Finset.mem_singleton, hpn, iff_false]
      intro hp_in
      have : p ∈ (landau n).primeFactors.erase n := Finset.mem_erase.mpr ⟨hpn, hp_in⟩
      rw [herase_empty] at this
      exact Finset.notMem_empty p this
  have hprod := Nat.prod_factorization_pow_eq_self (landau_pos n).ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors, hpf_eq, Finset.prod_singleton, hpow_eq] at hprod
  omega

/-- Concrete upper bound helper: any natural number `m > 0` with `primePowSum m ≤ 13` satisfies
`m ≤ 60`. -/
private theorem le_sixty_of_primePowSum_le_thirteen {m : ℕ} (hm : 0 < m)
    (hsum : primePowSum m ≤ 13) : m ≤ 60 := by
  have hsub : m.primeFactors ⊆ {2, 3, 5, 7, 11, 13} := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfp : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hp_le : p ≤ 13 := by
      have hsingle : p ^ (m.factorization p) ≤ primePowSum m :=
        Finset.single_le_sum (f := fun q => q ^ (m.factorization q))
          (fun _ _ => Nat.zero_le _) hp
      exact le_trans (Nat.le_self_pow (by omega) p) (le_trans hsingle hsum)
    have hp2 := hpr.two_le
    have hnot2 : p ≠ 2 → ¬ 2 ∣ p := fun hne h =>
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h).symm
    have hnot3 : p ≠ 3 → ¬ 3 ∣ p := fun hne h =>
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h).symm
    interval_cases p <;>
      first
      | (simp; done)
      | exact absurd (by decide) (hnot2 (by omega))
      | exact absurd (by decide) (hnot3 (by omega))
  let e2 := m.factorization 2
  let e3 := m.factorization 3
  let e5 := m.factorization 5
  let e7 := m.factorization 7
  let e11 := m.factorization 11
  let e13 := m.factorization 13
  let c (p e : ℕ) : ℕ := if e = 0 then 0 else p ^ e
  have hterm : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ),
      (if p ∈ m.primeFactors then p ^ (m.factorization p) else 0) = c p (m.factorization p) := by
    intro p _
    by_cases hp : p ∈ m.primeFactors
    · have hne : m.factorization p ≠ 0 :=
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp)).ne'
      simp [hp, c, hne]
    · have heq : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hp, c, heq]
  have hsum_eq : primePowSum m =
      c 2 e2 + c 3 e3 + c 5 e5 + c 7 e7 + c 11 e11 + c 13 e13 := by
    unfold primePowSum
    have hfilt :
        m.primeFactors = ({2, 3, 5, 7, 11, 13} : Finset ℕ).filter (· ∈ m.primeFactors) := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun hp => ⟨hsub hp, hp⟩, fun h => h.2⟩
    rw [hfilt, Finset.sum_filter, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff]
    dsimp only [e2, e3, e5, e7, e11, e13]
    ring
  have hprod_eq : m = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 := by
    have h1 := (Nat.prod_factorization_pow_eq_self hm.ne').symm
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h1
    rw [h1, Finset.prod_subset hsub (fun p _ hp => by
      have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [this])]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      or_self, not_false_eq_true, Finset.prod_singleton, Nat.reduceEqDiff]
    dsimp only [e2, e3, e5, e7, e11, e13]
    ring
  rw [hsum_eq] at hsum
  have he2 : e2 ≤ 3 := by
    by_contra hgt
    have : 16 ≤ 2 ^ e2 :=
      le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 2 e2 = 2 ^ e2 := by simp [c, show e2 ≠ 0 by omega]
    omega
  have he3 : e3 ≤ 2 := by
    by_contra hgt
    have : 27 ≤ 3 ^ e3 :=
      le_trans (by norm_num : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 3 e3 = 3 ^ e3 := by simp [c, show e3 ≠ 0 by omega]
    omega
  have he5 : e5 ≤ 1 := by
    by_contra hgt
    have : 25 ≤ 5 ^ e5 :=
      le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 5 e5 = 5 ^ e5 := by simp [c, show e5 ≠ 0 by omega]
    omega
  have he7 : e7 ≤ 1 := by
    by_contra hgt
    have : 49 ≤ 7 ^ e7 :=
      le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 7 e7 = 7 ^ e7 := by simp [c, show e7 ≠ 0 by omega]
    omega
  have he11 : e11 ≤ 1 := by
    by_contra hgt
    have : 121 ≤ 11 ^ e11 :=
      le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 11 e11 = 11 ^ e11 := by simp [c, show e11 ≠ 0 by omega]
    omega
  have he13 : e13 ≤ 1 := by
    by_contra hgt
    have : 169 ≤ 13 ^ e13 :=
      le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hc : c 13 e13 = 13 ^ e13 := by simp [c, show e13 ≠ 0 by omega]
    omega
  rw [hprod_eq]
  interval_cases e13 <;> interval_cases e11 <;> interval_cases e7 <;>
    interval_cases e5 <;> interval_cases e3 <;> interval_cases e2 <;>
    simp only [c, ↓reduceIte, Nat.reduceEqDiff] at hsum <;> omega

/-- Exact value `F(13) = 60` (used in the counterexample to Corollary 1 / `cor:Lnl-upperbound3`). -/
theorem landau_thirteen : landau 13 = 60 := by
  apply le_antisymm
  · exact le_sixty_of_primePowSum_le_thirteen (landau_pos 13) (primePowSum_landau_le 13)
  · have h := lcm_le_landau (n := 13) (L := [3, 4, 5]) (by simp) (by simp)
    have h60 : ([3, 4, 5] : List ℕ).foldr Nat.lcm 1 = 60 := by decide
    omega

/-- Exact value `F(12) = 60` (used in the counterexample to Corollary 3 / `cor:Jnl-LF`). -/
theorem landau_twelve : landau 12 = 60 := by
  apply le_antisymm
  · exact le_trans (landau_mono (by omega : 12 ≤ 13)) (le_of_eq landau_thirteen)
  · have h := lcm_le_landau (n := 12) (L := [3, 4, 5]) (by simp) (by simp)
    have h60 : ([3, 4, 5] : List ℕ).foldr Nat.lcm 1 = 60 := by decide
    omega

end Papers.arxiv_2307_16700
