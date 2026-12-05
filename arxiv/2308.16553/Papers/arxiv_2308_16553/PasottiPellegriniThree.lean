module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16553.KingPrime

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Three-Length Case $S = \{1, 2, t\}$ of the Pasotti–Pellegrini Theorem

This module formalizes in Lean with standard axioms the three-length odd-order results cited in
the introduction of Meszka, Pasotti, and Pellegrini (`main.tex` lines 133–142, Theorem
`\label{thm:MPP}` part (2) and the threshold theorem $a + b \ge \lfloor (t - 1) / 2 \rfloor$):

- **Linear threshold theorem** (`exists_isNearOneFactor_one_two_of_le`): whenever
  $3 \le t \le n$, $a, b, c \ge 1$, $a + b + c = n$, and $a + b \ge \lfloor (t - 1) / 2 \rfloor$,
  the multiset $\{1^a, 2^b, t^c\}$ is realized by a near $1$-factor of $K_{2n+1}$ (even in linear
  distance).
- **Non-coprime three-length sufficiency** (`exists_isNearOneFactor_one_two_not_coprime`): whenever
  $3 \le t \le n$, $a, b, c \ge 1$, $a + b + c = n$, $\gcd(t, 2n + 1) > 1$, and
  `PasottiPellegriniDivisorCond n {1^a, 2^b, t^c}` holds, $\{1^a, 2^b, t^c\}$ is realized by a
  near $1$-factor of $K_{2n+1}$. When $a + b < \lfloor (t - 1) / 2 \rfloor$, the divisor
  condition at $d = \gcd(t, 2n + 1) \ge 3$ ensures $\lfloor d / 2 \rfloor \le a + b$ and $M =
  (2n + 1) / d \ge 5$, allowing a two-dimensional grid matching on $(\mathbb{Z}/d\mathbb{Z}) \times
  (\mathbb{Z}/M\mathbb{Z})$.
- **Theorem `\label{thm:MPP}` (2)** (`pasottiPellegriniConjectureFor_of_one_two_not_coprime`):
  when $t \ge 3$ is not coprime to $2n + 1$ and `L.toFinset = {1, 2, t}`, `L` is realized by a
  near $1$-factor of $K_{2n+1}$ if and only if `PasottiPellegriniDivisorCond n L` holds.

## Main declarations

- `Papers.«arxiv-2308.16553».exists_isNearOneFactor_one_two_of_le`
- `Papers.«arxiv-2308.16553».exists_isNearOneFactor_one_two_not_coprime`
- `Papers.«arxiv-2308.16553».pasottiPellegriniConjectureFor_of_one_two_not_coprime`

## Source correspondence

- Introduction, Theorem `\label{thm:MPP}` (2) and the $a + b \ge \lfloor (t - 1)/2 \rfloor$
  theorem (`main.tex` lines 133–142):
  `exists_isNearOneFactor_one_two_of_le`, `exists_isNearOneFactor_one_two_not_coprime`,
  `pasottiPellegriniConjectureFor_of_one_two_not_coprime`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. List-Based Near-1-Factor Bridge and Shared Interval Matchings -/

private theorem ofList_append {α : Type*} (s t : List α) :
    Multiset.ofList (s ++ t) = Multiset.ofList s + Multiset.ofList t :=
  (Multiset.coe_add s t).symm

private theorem map_const_range {α β : Type*} (m : ℕ) (f : ℕ → α) (g : α → β) (c : β)
    (h : ∀ j, g (f j) = c) :
    ((List.range m).map f).map g = List.replicate m c :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [h]

private theorem injective_sumElim_of_avoiding_surj {n : ℕ} (king : Fin (2 * n + 1))
    {u w : Fin n → Fin (2 * n + 1)}
    (havoid : ∀ x, Sum.elim u w x ≠ king)
    (hsurj : ∀ z : Fin (2 * n + 1), z ≠ king → z ∈ Set.range (Sum.elim u w)) :
    Function.Injective (Sum.elim u w) := by
  let T : Finset (Fin (2 * n + 1)) := Finset.univ.erase king
  let f : Fin n ⊕ Fin n → T := fun x ↦
    ⟨Sum.elim u w x, Finset.mem_erase.mpr ⟨havoid x, Finset.mem_univ _⟩⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    rcases hsurj z (Finset.mem_erase.mp hz).1 with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Fintype.card T := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ king), Finset.card_univ, Fintype.card_fin]
    omega
  intro x y hxy
  exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard⟩).1 (Subtype.ext hxy)

private theorem multiset_map_fin_eq_ofList {α β : Type*} (E : List α) {n : ℕ}
    (hlen : E.length = n) (f : Fin n → β) (g : α → β)
    (hfg : ∀ i : Fin n, f i = g (E[i.val]'(hlen ▸ i.isLt))) :
    (Finset.univ : Finset (Fin n)).val.map f = Multiset.ofList (E.map g) := by
  subst hlen
  rw [Fin.univ_def]
  change Multiset.ofList ((List.finRange E.length).map f) = Multiset.ofList (E.map g)
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
  exact hfg ⟨i, by simpa using h₁⟩

private theorem sum_multiset_ofList_flatMap {α : Type*} (P : ℕ) (f : ℕ → List α) (g : α → ℕ) :
    Multiset.ofList (((List.range P).flatMap f).map g) =
      ∑ l ∈ Finset.range P, Multiset.ofList ((f l).map g) := by
  induction P with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, ofList_append, ih,
      Finset.sum_range_succ]
    simp

private theorem sum_replicate_finset' {α β : Type*} (s : Finset α) (f : α → ℕ) (a : β) :
    ∑ x ∈ s, Multiset.replicate (f x) a = Multiset.replicate (∑ x ∈ s, f x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx, Multiset.replicate_add, ih]

private theorem exists_isNearOneFactor_of_linearPairs {n king : ℕ}
    (E : List (ℕ × ℕ)) (hlen : E.length = n) (hking : king < 2 * n + 1)
    (hbound : ∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * n + 1)
    (hdiff : ∀ p ∈ E, p.2 - p.1 ≤ n)
    (havoid : ∀ p ∈ E, p.1 ≠ king ∧ p.2 ≠ king)
    (hcov : ∀ z < 2 * n + 1, z ≠ king → ∃ p ∈ E, p.1 = z ∨ p.2 = z) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.ofList (E.map fun p ↦ p.2 - p.1) := by
  have hi : ∀ i : Fin n, i.val < E.length := fun i ↦ hlen ▸ i.isLt
  let u : Fin n → Fin (2 * n + 1) := fun i ↦
    ⟨E[i.val].1, by have := hbound _ (List.getElem_mem (hi i)); omega⟩
  let w : Fin n → Fin (2 * n + 1) := fun i ↦
    ⟨E[i.val].2, (hbound _ (List.getElem_mem (hi i))).2⟩
  have hinj : Function.Injective (Sum.elim u w) := by
    refine injective_sumElim_of_avoiding_surj ⟨king, hking⟩ (fun x heq ↦ ?_) (fun z hz ↦ ?_)
    · rcases x with i | i
      · exact (havoid _ (List.getElem_mem (hi i))).1 (congrArg Fin.val heq)
      · exact (havoid _ (List.getElem_mem (hi i))).2 (congrArg Fin.val heq)
    · rcases hcov z.val z.isLt (fun hval ↦ hz (Fin.ext hval)) with ⟨p, hp, hzp | hzp⟩
      · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hpk⟩
        exact ⟨.inl ⟨k, hlen ▸ hk⟩, Fin.ext (by dsimp [u]; rw [hpk]; exact hzp)⟩
      · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hpk⟩
        exact ⟨.inr ⟨k, hlen ▸ hk⟩, Fin.ext (by dsimp [w]; rw [hpk]; exact hzp)⟩
  refine ⟨subgraphOfDisjointPairs u w hinj,
    isNearOneFactor_subgraphOfDisjointPairs u w hinj (Fintype.card_fin n), ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs]
  refine multiset_map_fin_eq_ofList E hlen _ _ fun i ↦ ?_
  have hp := hbound _ (List.getElem_mem (hi i))
  have hd := hdiff _ (List.getElem_mem (hi i))
  have hlin : linearDist (u i) (w i) =
      (E[i.val]'(hi i)).2 - (E[i.val]'(hi i)).1 :=
    linearDist_eq_sub_of_le hp.1
  rw [circDist_eq_linearDist_of_le (by rw [hlin]; omega), hlin]

private def matchIntervalEven (s n1 n2 : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n2 / 2)).flatMap fun j ↦
      [(s + 4 * j, s + 4 * j + 2), (s + 4 * j + 1, s + 4 * j + 3)]) ++
    ((List.range n1).map fun j ↦
      (s + 2 * n2 + 2 * j, s + 2 * n2 + 2 * j + 1))

private theorem length_matchIntervalEven {s n1 n2 : ℕ} (hn2 : n2 % 2 = 0) :
    (matchIntervalEven s n1 n2).length = n1 + n2 := by
  simp only [matchIntervalEven, List.length_append, List.length_map, List.length_range]
  have hflat : ∀ m : ℕ, ((List.range m).flatMap fun j ↦
      [(s + 4 * j, s + 4 * j + 2), (s + 4 * j + 1, s + 4 * j + 3)]).length = 2 * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
  rw [hflat (n2 / 2)]; omega

private theorem mem_matchIntervalEven_spec {s n1 n2 : ℕ} (hn2 : n2 % 2 = 0) {p : ℕ × ℕ}
    (hp : p ∈ matchIntervalEven s n1 n2) :
    s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < s + 2 * (n1 + n2) ∧ (p.2 - p.1 = 1 ∨ p.2 - p.1 = 2) := by
  simp only [matchIntervalEven, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
  rcases hp with ⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> omega

private theorem cover_matchIntervalEven (s n1 n2 z : ℕ) (hn2 : n2 % 2 = 0)
    (hz1 : s ≤ z) (hz2 : z < s + 2 * (n1 + n2)) :
    ∃ p ∈ matchIntervalEven s n1 n2, p.1 = z ∨ p.2 = z := by
  simp only [matchIntervalEven, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  by_cases hlt : z < s + 2 * n2
  · let j := (z - s) / 4
    have hj : j < n2 / 2 := by omega
    rcases (by omega : (z - s) % 4 = 0 ∨ (z - s) % 4 = 1 ∨
        (z - s) % 4 = 2 ∨ (z - s) % 4 = 3) with h | h | h | h
    · exact ⟨_, Or.inl ⟨j, hj, Or.inl rfl⟩, Or.inl (by omega)⟩
    · exact ⟨_, Or.inl ⟨j, hj, Or.inr rfl⟩, Or.inl (by omega)⟩
    · exact ⟨_, Or.inl ⟨j, hj, Or.inl rfl⟩, Or.inr (by omega)⟩
    · exact ⟨_, Or.inl ⟨j, hj, Or.inr rfl⟩, Or.inr (by omega)⟩
  · let j := (z - (s + 2 * n2)) / 2
    have hj : j < n1 := by omega
    refine ⟨_, Or.inr ⟨j, hj, rfl⟩, ?_⟩
    rcases (by omega : (z - (s + 2 * n2)) % 2 = 0 ∨ (z - (s + 2 * n2)) % 2 = 1) with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem multiset_matchIntervalEven {s n1 n2 : ℕ} (hn2 : n2 % 2 = 0) :
    Multiset.ofList ((matchIntervalEven s n1 n2).map fun p ↦ p.2 - p.1) =
      Multiset.replicate n1 1 + Multiset.replicate n2 2 := by
  rw [matchIntervalEven, List.map_append, ofList_append]
  have hb2 : ∀ m : ℕ, ((List.range m).flatMap fun j ↦
      [(s + 4 * j, s + 4 * j + 2), (s + 4 * j + 1, s + 4 * j + 3)]).map
        (fun p ↦ p.2 - p.1) = List.replicate (2 * m) 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, ih,
        show 2 * (m + 1) = 2 * m + 2 by omega, List.replicate_add]
      simp
  have hb1 := map_const_range n1 (fun j ↦ (s + 2 * n2 + 2 * j, s + 2 * n2 + 2 * j + 1))
    (fun p ↦ p.2 - p.1) 1 (fun j ↦ by omega)
  rw [hb2 (n2 / 2), hb1, show 2 * (n2 / 2) = n2 by omega,
    Multiset.coe_replicate, Multiset.coe_replicate, add_comm]

private def matchIntervalOdd (s n1 n2 : ℕ) : List (ℕ × ℕ) :=
  if n2 % 2 = 0 then matchIntervalEven s n1 n2
  else
    matchIntervalEven s 0 (n2 - 1) ++
      [(s + 2 * (n2 - 1), s + 2 * (n2 - 1) + 2)] ++
      matchIntervalEven (s + 2 * n2 + 1) n1 0

private def matchIntervalOddKing (s n1 n2 : ℕ) : ℕ :=
  if n2 % 2 = 0 then s + 2 * (n1 + n2) else s + 2 * (n2 - 1) + 1

private theorem matchIntervalOdd_even {s n1 n2 : ℕ} (h : n2 % 2 = 0) :
    matchIntervalOdd s n1 n2 = matchIntervalEven s n1 n2 := by simp [matchIntervalOdd, h]

private theorem matchIntervalOdd_odd {s n1 n2 : ℕ} (h : n2 % 2 ≠ 0) :
    matchIntervalOdd s n1 n2 = matchIntervalEven s 0 (n2 - 1) ++
      [(s + 2 * (n2 - 1), s + 2 * (n2 - 1) + 2)] ++
      matchIntervalEven (s + 2 * n2 + 1) n1 0 := by simp [matchIntervalOdd, h]

private theorem matchIntervalOddKing_even {s n1 n2 : ℕ} (h : n2 % 2 = 0) :
    matchIntervalOddKing s n1 n2 = s + 2 * (n1 + n2) := by simp [matchIntervalOddKing, h]

private theorem matchIntervalOddKing_odd {s n1 n2 : ℕ} (h : n2 % 2 ≠ 0) :
    matchIntervalOddKing s n1 n2 = s + 2 * (n2 - 1) + 1 := by simp [matchIntervalOddKing, h]

private theorem matchIntervalOddKing_bounds (s n1 n2 : ℕ) :
    s ≤ matchIntervalOddKing s n1 n2 ∧ matchIntervalOddKing s n1 n2 ≤ s + 2 * (n1 + n2) := by
  simp only [matchIntervalOddKing]; split_ifs <;> omega

private theorem length_matchIntervalOdd (s n1 n2 : ℕ) :
    (matchIntervalOdd s n1 n2).length = n1 + n2 := by
  by_cases h : n2 % 2 = 0
  · rw [matchIntervalOdd_even h, length_matchIntervalEven h]
  · rw [matchIntervalOdd_odd h, List.length_append, List.length_append,
      length_matchIntervalEven (by omega), length_matchIntervalEven rfl]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem mem_matchIntervalOdd_spec {s n1 n2 : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ matchIntervalOdd s n1 n2) :
    s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ s + 2 * (n1 + n2) ∧
      p.1 ≠ matchIntervalOddKing s n1 n2 ∧ p.2 ≠ matchIntervalOddKing s n1 n2 ∧
      (p.2 - p.1 = 1 ∨ p.2 - p.1 = 2) := by
  by_cases h : n2 % 2 = 0
  · rw [matchIntervalOdd_even h] at hp
    rw [matchIntervalOddKing_even h]
    have hm := mem_matchIntervalEven_spec h hp; omega
  · rw [matchIntervalOdd_odd h] at hp
    rw [matchIntervalOddKing_odd h]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | rfl) | hp
    · have hm := mem_matchIntervalEven_spec (by omega : (n2 - 1) % 2 = 0) hp; omega
    · omega
    · have hm := mem_matchIntervalEven_spec (n2 := 0) rfl hp; omega

private theorem cover_matchIntervalOdd (s n1 n2 z : ℕ)
    (hz1 : s ≤ z) (hz2 : z ≤ s + 2 * (n1 + n2)) (hz_ne : z ≠ matchIntervalOddKing s n1 n2) :
    ∃ p ∈ matchIntervalOdd s n1 n2, p.1 = z ∨ p.2 = z := by
  by_cases h : n2 % 2 = 0
  · rw [matchIntervalOdd_even h]
    rw [matchIntervalOddKing_even h] at hz_ne
    exact cover_matchIntervalEven s n1 n2 z h hz1 (by omega)
  · rw [matchIntervalOdd_odd h]
    rw [matchIntervalOddKing_odd h] at hz_ne
    have hn2 : 1 ≤ n2 := by omega
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hlt1 : z < s + 2 * (n2 - 1)
    · rcases cover_matchIntervalEven s 0 (n2 - 1) z (by omega) hz1 (by omega) with ⟨p, hp, hzp⟩
      exact ⟨p, Or.inl (Or.inl hp), hzp⟩
    · by_cases h0 : z = s + 2 * (n2 - 1)
      · exact ⟨_, Or.inl (Or.inr rfl), Or.inl h0.symm⟩
      · by_cases h2 : z = s + 2 * (n2 - 1) + 2
        · exact ⟨_, Or.inl (Or.inr rfl), Or.inr h2.symm⟩
        · rcases cover_matchIntervalEven (s + 2 * n2 + 1) n1 0 z rfl (by omega) (by omega) with
            ⟨p, hp, hzp⟩
          exact ⟨p, Or.inr hp, hzp⟩

private theorem multiset_matchIntervalOdd (s n1 n2 : ℕ) :
    Multiset.ofList ((matchIntervalOdd s n1 n2).map fun p ↦ p.2 - p.1) =
      Multiset.replicate n1 1 + Multiset.replicate n2 2 := by
  by_cases h : n2 % 2 = 0
  · rw [matchIntervalOdd_even h]; exact multiset_matchIntervalEven h
  · rw [matchIntervalOdd_odd h, List.map_append, List.map_append, ofList_append, ofList_append,
      multiset_matchIntervalEven (by omega : (n2 - 1) % 2 = 0),
      multiset_matchIntervalEven (n2 := 0) rfl]
    have hsingle : Multiset.ofList ([(s + 2 * (n2 - 1), s + 2 * (n2 - 1) + 2)].map
        fun p ↦ p.2 - p.1) = Multiset.replicate 1 2 := by simp
    rw [hsingle]
    simp only [Multiset.replicate_zero, zero_add, add_zero]
    rw [← Multiset.replicate_add, show n2 - 1 + 1 = n2 by omega, add_comm]

/-! ### 2. Linear Construction for $a + b \ge \lfloor (t - 1) / 2 \rfloor$ -/

private def tailTBlocks (base q t : ℕ) : List (ℕ × ℕ) :=
  (List.range q).flatMap fun j ↦
    (List.range t).map fun i ↦ (base + 2 * t * j + i, base + 2 * t * j + i + t)

private theorem length_tailTBlocks (base q t : ℕ) :
    (tailTBlocks base q t).length = q * t := by
  induction q with
  | zero => simp [tailTBlocks]
  | succ k ih =>
    simp only [tailTBlocks, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp [Nat.add_mul]

private theorem mem_tailTBlocks_spec {base q t : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ tailTBlocks base q t) :
    base ≤ p.1 ∧ p.2 - p.1 = t ∧ p.2 < base + 2 * t * q ∧ p.1 ≤ p.2 := by
  simp only [tailTBlocks, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  rcases hp with ⟨j, hj, i, hi, rfl⟩
  have hle : 2 * t * j + 2 * t ≤ 2 * t * q := by
    calc 2 * t * j + 2 * t = 2 * t * (j + 1) := by ring
      _ ≤ 2 * t * q := Nat.mul_le_mul_left _ hj
  omega

private theorem cover_tailTBlocks {base q t z : ℕ} (ht : 1 ≤ t)
    (hz1 : base ≤ z) (hz2 : z < base + 2 * t * q) :
    ∃ p ∈ tailTBlocks base q t, p.1 = z ∨ p.2 = z := by
  simp only [tailTBlocks, List.mem_flatMap, List.mem_range, List.mem_map]
  let j := (z - base) / (2 * t)
  have hj : j < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : q * (2 * t) = 2 * t * q := by ring
    omega
  let rem := (z - base) % (2 * t)
  have hrem_lt : rem < 2 * t := Nat.mod_lt _ (by omega)
  have hdiv : 2 * t * j + rem = z - base := Nat.div_add_mod (z - base) (2 * t)
  by_cases hrem : rem < t
  · exact ⟨_, ⟨j, hj, rem, hrem, rfl⟩, Or.inl (by omega)⟩
  · exact ⟨_, ⟨j, hj, rem - t, by omega, rfl⟩, Or.inr (by omega)⟩

private theorem multiset_tailTBlocks (base q t : ℕ) :
    Multiset.ofList ((tailTBlocks base q t).map fun p ↦ p.2 - p.1) =
      Multiset.replicate (q * t) t := by
  induction q with
  | zero => simp [tailTBlocks]
  | succ k ih =>
    rw [tailTBlocks, List.range_succ, List.flatMap_append, List.map_append, ofList_append]
    change Multiset.ofList ((tailTBlocks base k t).map fun p ↦ p.2 - p.1) +
        Multiset.ofList (((List.flatMap (fun j ↦ (List.range t).map fun i ↦
          (base + 2 * t * j + i, base + 2 * t * j + i + t)) [k])).map fun p ↦ p.2 - p.1) =
      Multiset.replicate ((k + 1) * t) t
    rw [ih]
    have hblk := map_const_range t (fun i ↦ (base + 2 * t * k + i, base + 2 * t * k + i + t))
      (fun p ↦ p.2 - p.1) t (fun i ↦ by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hblk,
      Multiset.coe_replicate, ← Multiset.replicate_add]
    congr 1; ring

private theorem exists_linearPrefix_general (t a b r : ℕ)
    (ht3 : 3 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r) (hrt : r < t)
    (hle : (t - 1) / 2 ≤ a + b) (hgen : b % 2 = 0 ∨ (t - r ≠ 1 ∧ 2 * (a + b) + 1 - (t - r) ≠ 1)) :
    ∃ (E : List (ℕ × ℕ)) (king : ℕ),
      E.length = a + b + r ∧
      king < 2 * (a + b + r) + 1 ∧
      (∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * (a + b + r) + 1 ∧
        p.2 - p.1 ≤ t ∧ p.1 ≠ king ∧ p.2 ≠ king) ∧
      (∀ z < 2 * (a + b + r) + 1, z ≠ king → ∃ p ∈ E, p.1 = z ∨ p.2 = z) ∧
      Multiset.ofList (E.map fun p ↦ p.2 - p.1) =
        Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate r t := by
  let L1 := t - r
  let rt := (List.range r).map fun i ↦ (i, i + t)
  have hrt_len : rt.length = r := by simp [rt]
  have hrt_ms : Multiset.ofList (rt.map fun p ↦ p.2 - p.1) = Multiset.replicate r t := by
    rw [show rt.map (fun p ↦ p.2 - p.1) = List.replicate r t from
      map_const_range r (fun i ↦ (i, i + t)) (fun p ↦ p.2 - p.1) t (fun i ↦ by omega),
      Multiset.coe_replicate]
  by_cases hL1_odd : L1 % 2 = 1
  · let k := (L1 - 1) / 2
    let lo := b - k
    let b2 := if lo % 2 = 0 then lo else lo + 1
    have hb2_even : b2 % 2 = 0 := by dsimp [b2]; split_ifs <;> omega
    have hb2_le_b : b2 ≤ b := by
      dsimp [b2, lo]
      rcases hgen with hb0 | ⟨hL1_ne1, _⟩ <;> split_ifs <;> omega
    have hb2_le_rem : b2 ≤ a + b - k := by dsimp [b2, lo]; split_ifs <;> omega
    let b1 := b - b2
    let a1 := k - b1
    let a2 := a - a1
    have hcounts : a1 + a2 = a ∧ b1 + b2 = b ∧ a1 + b1 = k ∧ a2 + b2 = a + b - k := by
      dsimp [a1, a2, b1, b2, lo]; split_ifs <;> omega
    let E := rt ++ matchIntervalOdd r a1 b1 ++ matchIntervalEven (r + t) a2 b2
    have hlen_E : E.length = a + b + r := by
      simp only [E, List.length_append, hrt_len, length_matchIntervalOdd,
        length_matchIntervalEven hb2_even]
      omega
    have hking_lt : matchIntervalOddKing r a1 b1 < 2 * (a + b + r) + 1 := by
      have := matchIntervalOddKing_bounds r a1 b1; omega
    have hspec_E : ∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * (a + b + r) + 1 ∧
        p.2 - p.1 ≤ t ∧ p.1 ≠ matchIntervalOddKing r a1 b1 ∧
        p.2 ≠ matchIntervalOddKing r a1 b1 := by
      intro p hp
      simp only [E, List.mem_append, rt, List.mem_map, List.mem_range] at hp
      have hk := matchIntervalOddKing_bounds r a1 b1
      rcases hp with (⟨i, hi, rfl⟩ | hm) | hm
      · omega
      · have hs := mem_matchIntervalOdd_spec hm; omega
      · have hs := mem_matchIntervalEven_spec hb2_even hm; omega
    have hcov_E : ∀ z < 2 * (a + b + r) + 1, z ≠ matchIntervalOddKing r a1 b1 →
        ∃ p ∈ E, p.1 = z ∨ p.2 = z := by
      intro z hz hzne
      simp only [E, List.mem_append, rt, List.mem_map, List.mem_range]
      by_cases hzr : z < r
      · exact ⟨_, Or.inl (Or.inl ⟨z, hzr, rfl⟩), Or.inl rfl⟩
      · by_cases hzt : z < t
        · have hz_le : z ≤ r + 2 * (a1 + b1) := by omega
          rcases cover_matchIntervalOdd r a1 b1 z (by omega) hz_le hzne with ⟨p, hp, hzp⟩
          exact ⟨p, Or.inl (Or.inr hp), hzp⟩
        · by_cases hzrt : z < r + t
          · exact ⟨_, Or.inl (Or.inl ⟨z - t, by omega, rfl⟩), Or.inr (by omega)⟩
          · have hz_lt2 : z < r + t + 2 * (a2 + b2) := by omega
            rcases cover_matchIntervalEven (r + t) a2 b2 z hb2_even (by omega) hz_lt2 with
              ⟨p, hp, hzp⟩
            exact ⟨p, Or.inr hp, hzp⟩
    have hms_E : Multiset.ofList (E.map fun p ↦ p.2 - p.1) =
        Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate r t := by
      rw [show E = rt ++ matchIntervalOdd r a1 b1 ++ matchIntervalEven (r + t) a2 b2 from rfl,
        List.map_append, List.map_append, ofList_append, ofList_append,
        hrt_ms, multiset_matchIntervalOdd, multiset_matchIntervalEven hb2_even,
        ← hcounts.1, ← hcounts.2.1]
      simp only [Multiset.replicate_add]
      ac_rfl
    exact ⟨E, matchIntervalOddKing r a1 b1, hlen_E, hking_lt, hspec_E, hcov_E, hms_E⟩
  · let k := L1 / 2
    let lo := k - a
    let b1 := if lo % 2 = 0 then lo else lo + 1
    have hb1_even : b1 % 2 = 0 := by dsimp [b1]; split_ifs <;> omega
    have hb1_le_b : b1 ≤ b := by
      dsimp [b1, lo]
      rcases hgen with hb0 | ⟨_, hL2_ne1⟩ <;> split_ifs <;> omega
    have hb1_le_k : b1 ≤ k := by dsimp [b1, lo]; split_ifs <;> omega
    let a1 := k - b1
    let b2 := b - b1
    let a2 := a - a1
    have hcounts : a1 + a2 = a ∧ b1 + b2 = b ∧ a1 + b1 = k ∧ a2 + b2 = a + b - k := by
      dsimp [a1, a2, b2, b1, lo]; split_ifs <;> omega
    let E := rt ++ matchIntervalEven r a1 b1 ++ matchIntervalOdd (r + t) a2 b2
    have hlen_E : E.length = a + b + r := by
      simp only [E, List.length_append, hrt_len, length_matchIntervalEven hb1_even,
        length_matchIntervalOdd]
      omega
    have hking_lt : matchIntervalOddKing (r + t) a2 b2 < 2 * (a + b + r) + 1 := by
      have := matchIntervalOddKing_bounds (r + t) a2 b2; omega
    have hspec_E : ∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * (a + b + r) + 1 ∧
        p.2 - p.1 ≤ t ∧ p.1 ≠ matchIntervalOddKing (r + t) a2 b2 ∧
        p.2 ≠ matchIntervalOddKing (r + t) a2 b2 := by
      intro p hp
      simp only [E, List.mem_append, rt, List.mem_map, List.mem_range] at hp
      have hk := matchIntervalOddKing_bounds (r + t) a2 b2
      rcases hp with (⟨i, hi, rfl⟩ | hm) | hm
      · omega
      · have hs := mem_matchIntervalEven_spec hb1_even hm; omega
      · have hs := mem_matchIntervalOdd_spec hm; omega
    have hcov_E : ∀ z < 2 * (a + b + r) + 1, z ≠ matchIntervalOddKing (r + t) a2 b2 →
        ∃ p ∈ E, p.1 = z ∨ p.2 = z := by
      intro z hz hzne
      simp only [E, List.mem_append, rt, List.mem_map, List.mem_range]
      by_cases hzr : z < r
      · exact ⟨_, Or.inl (Or.inl ⟨z, hzr, rfl⟩), Or.inl rfl⟩
      · by_cases hzt : z < t
        · have hz_lt1 : z < r + 2 * (a1 + b1) := by omega
          rcases cover_matchIntervalEven r a1 b1 z hb1_even (by omega) hz_lt1 with ⟨p, hp, hzp⟩
          exact ⟨p, Or.inl (Or.inr hp), hzp⟩
        · by_cases hzrt : z < r + t
          · exact ⟨_, Or.inl (Or.inl ⟨z - t, by omega, rfl⟩), Or.inr (by omega)⟩
          · have hz_le2 : z ≤ (r + t) + 2 * (a2 + b2) := by omega
            rcases cover_matchIntervalOdd (r + t) a2 b2 z (by omega) hz_le2 hzne with
              ⟨p, hp, hzp⟩
            exact ⟨p, Or.inr hp, hzp⟩
    have hms_E : Multiset.ofList (E.map fun p ↦ p.2 - p.1) =
        Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate r t := by
      rw [show E = rt ++ matchIntervalEven r a1 b1 ++ matchIntervalOdd (r + t) a2 b2 from rfl,
        List.map_append, List.map_append, ofList_append, ofList_append,
        hrt_ms, multiset_matchIntervalEven hb1_even, multiset_matchIntervalOdd,
        ← hcounts.1, ← hcounts.2.1]
      simp only [Multiset.replicate_add]
      ac_rfl
    exact ⟨E, matchIntervalOddKing (r + t) a2 b2, hlen_E, hking_lt, hspec_E, hcov_E, hms_E⟩

private theorem exists_linearPrefix (t a b r : ℕ)
    (ht3 : 3 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r < t) (hle : (t - 1) / 2 ≤ a + b) :
    ∃ (E : List (ℕ × ℕ)) (king : ℕ),
      E.length = a + b + r ∧
      king < 2 * (a + b + r) + 1 ∧
      (∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * (a + b + r) + 1 ∧
        p.2 - p.1 ≤ t ∧ p.1 ≠ king ∧ p.2 ≠ king) ∧
      (∀ z < 2 * (a + b + r) + 1, z ≠ king → ∃ p ∈ E, p.1 = z ∨ p.2 = z) ∧
      Multiset.ofList (E.map fun p ↦ p.2 - p.1) =
        Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate r t := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨matchIntervalOdd 0 a b, matchIntervalOddKing 0 a b,
      by simp [length_matchIntervalOdd],
      by have := (matchIntervalOddKing_bounds 0 a b).2; omega,
      fun p hp ↦ by have hm := mem_matchIntervalOdd_spec hp; omega,
      fun z hz hzne ↦ cover_matchIntervalOdd 0 a b z (Nat.zero_le z) (by omega) hzne,
      by rw [multiset_matchIntervalOdd, Multiset.replicate_zero, add_zero]⟩
  · let L1 := t - r
    let L2 := 2 * (a + b) + 1 - L1
    have hL12 : L1 ≤ 2 * (a + b) + 1 ∧ 1 ≤ L1 := by omega
    by_cases hsc1 : b % 2 = 1 ∧ L1 = 1
    · rcases hsc1 with ⟨hb_odd, hL1_eq⟩
      have hb_even : (b - 1) % 2 = 0 := by omega
      let E := [(0, 1), (2, 4), (3, 3 + t)] ++
        ((List.range (t - 2)).map fun j ↦ (5 + j, 5 + j + t)) ++
        matchIntervalEven (2 * t + 3) (a - 1) (b - 1)
      refine ⟨E, t + 4, ?_, by omega, ?_, ?_, ?_⟩
      · simp only [E, List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range, length_matchIntervalEven hb_even]
        omega
      · intro p hp
        simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hp
        rcases hp with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | hm
        · omega
        · omega
        · omega
        · omega
        · have hs := mem_matchIntervalEven_spec hb_even hm; omega
      · intro z hz hzne
        simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range]
        by_cases h0 : z = 0
        · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), Or.inl h0.symm⟩
        · by_cases h1 : z = 1
          · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), Or.inr h1.symm⟩
          · by_cases h2 : z = 2
            · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl rfl))), Or.inl h2.symm⟩
            · by_cases h3 : z = 3
              · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr rfl))), Or.inl h3.symm⟩
              · by_cases h4 : z = 4
                · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl rfl))), Or.inr h4.symm⟩
                · by_cases ht2 : z ≤ t + 2
                  · exact ⟨_, Or.inl (Or.inr ⟨z - 5, by omega, rfl⟩), Or.inl (by omega)⟩
                  · by_cases ht3' : z = t + 3
                    · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr rfl))), Or.inr (by omega)⟩
                    · by_cases h2t2 : z ≤ 2 * t + 2
                      · exact ⟨_, Or.inl (Or.inr ⟨z - t - 5, by omega, rfl⟩), Or.inr (by omega)⟩
                      · rcases cover_matchIntervalEven (2 * t + 3) (a - 1) (b - 1) z
                          hb_even (by omega) (by omega) with ⟨p, hp, hzp⟩
                        exact ⟨p, Or.inr hp, hzp⟩
      · rw [show E = [(0, 1), (2, 4), (3, 3 + t)] ++
          ((List.range (t - 2)).map fun j ↦ (5 + j, 5 + j + t)) ++
          matchIntervalEven (2 * t + 3) (a - 1) (b - 1) from rfl]
        rw [List.map_append, List.map_append, ofList_append, ofList_append]
        have hhead : Multiset.ofList (([(0, 1), (2, 4), (3, 3 + t)] : List (ℕ × ℕ)).map
            fun p ↦ p.2 - p.1) =
            Multiset.replicate 1 1 + Multiset.replicate 1 2 + Multiset.replicate 1 t := by
          simp; rfl
        have hmid := map_const_range (t - 2) (fun j ↦ (5 + j, 5 + j + t))
          (fun p ↦ p.2 - p.1) t (fun j ↦ by omega)
        rw [hhead, hmid, Multiset.coe_replicate, multiset_matchIntervalEven hb_even,
          show a = 1 + (a - 1) by omega, show b = 1 + (b - 1) by omega,
          show r = 1 + (t - 2) by omega]
        simp only [Multiset.replicate_add]
        have ha1 : 1 + (a - 1) - 1 = a - 1 := by omega
        have hb1 : 1 + (b - 1) - 1 = b - 1 := by omega
        rw [ha1, hb1]
        ac_rfl
    · by_cases hsc2 : b % 2 = 1 ∧ L2 = 1
      · rcases hsc2 with ⟨hb_odd, hL2_eq⟩
        have hb_even : (b - 1) % 2 = 0 := by omega
        have hr12 : r = 1 ∨ r = 2 := by omega
        rcases hr12 with rfl | rfl
        · let E := [(0, 2), (1, 1 + t)] ++ matchIntervalOdd 3 a (b - 1)
          refine ⟨E, matchIntervalOddKing 3 a (b - 1), ?_,
            by have := (matchIntervalOddKing_bounds 3 a (b - 1)).2; omega, ?_, ?_, ?_⟩
          · simp only [E, List.length_append, List.length_cons, List.length_nil,
              length_matchIntervalOdd]
            omega
          · intro p hp
            simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            have hkb := matchIntervalOddKing_bounds 3 a (b - 1)
            rcases hp with (rfl | rfl) | hm
            · omega
            · omega
            · have hs := mem_matchIntervalOdd_spec hm; omega
          · intro z hz hzne
            simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            by_cases h0 : z = 0
            · exact ⟨_, Or.inl (Or.inl rfl), Or.inl h0.symm⟩
            · by_cases h1 : z = 1
              · exact ⟨_, Or.inl (Or.inr rfl), Or.inl h1.symm⟩
              · by_cases h2 : z = 2
                · exact ⟨_, Or.inl (Or.inl rfl), Or.inr h2.symm⟩
                · by_cases ht1 : z = 1 + t
                  · exact ⟨_, Or.inl (Or.inr rfl), Or.inr ht1.symm⟩
                  · rcases cover_matchIntervalOdd 3 a (b - 1) z
                      (by omega) (by omega) hzne with ⟨p, hp, hzp⟩
                    exact ⟨p, Or.inr hp, hzp⟩
          · rw [show E = [(0, 2), (1, 1 + t)] ++ matchIntervalOdd 3 a (b - 1) from rfl,
              List.map_append, ofList_append, multiset_matchIntervalOdd]
            have hhead : Multiset.ofList (([(0, 2), (1, 1 + t)] : List (ℕ × ℕ)).map
                fun p ↦ p.2 - p.1) = Multiset.replicate 1 2 + Multiset.replicate 1 t := by
              simp; rfl
            rw [hhead, show b = 1 + (b - 1) by omega, Multiset.replicate_add,
              show 1 + (b - 1) - 1 = b - 1 by omega]
            ac_rfl
        · let E := [(0, t), (1, 3), (2, 2 + t)] ++ matchIntervalEven 4 a (b - 1)
          refine ⟨E, t + 1, ?_, by omega, ?_, ?_, ?_⟩
          · simp only [E, List.length_append, List.length_cons, List.length_nil,
              length_matchIntervalEven hb_even]
            omega
          · intro p hp
            simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with (rfl | rfl | rfl) | hm
            · omega
            · omega
            · omega
            · have hs := mem_matchIntervalEven_spec hb_even hm; omega
          · intro z hz hzne
            simp only [E, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            by_cases h0 : z = 0
            · exact ⟨_, Or.inl (Or.inl rfl), Or.inl h0.symm⟩
            · by_cases h1 : z = 1
              · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), Or.inl h1.symm⟩
              · by_cases h2 : z = 2
                · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), Or.inl h2.symm⟩
                · by_cases h3 : z = 3
                  · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), Or.inr h3.symm⟩
                  · by_cases ht0 : z = t
                    · exact ⟨_, Or.inl (Or.inl rfl), Or.inr ht0.symm⟩
                    · by_cases ht2 : z = 2 + t
                      · exact ⟨_, Or.inl (Or.inr (Or.inr rfl)), Or.inr ht2.symm⟩
                      · rcases cover_matchIntervalEven 4 a (b - 1) z
                          hb_even (by omega) (by omega) with ⟨p, hp, hzp⟩
                        exact ⟨p, Or.inr hp, hzp⟩
          · rw [show E = [(0, t), (1, 3), (2, 2 + t)] ++ matchIntervalEven 4 a (b - 1) from rfl,
              List.map_append, ofList_append, multiset_matchIntervalEven hb_even]
            have hhead : Multiset.ofList (([(0, t), (1, 3), (2, 2 + t)] : List (ℕ × ℕ)).map
                fun p ↦ p.2 - p.1) = Multiset.replicate 1 2 + Multiset.replicate 2 t := by
              ext x
              simp only [List.map_cons, List.map_nil, tsub_zero, Nat.reduceSub,
                add_tsub_cancel_left, Multiset.count_add, Multiset.count_replicate]
              change Multiset.count x (t ::ₘ 2 ::ₘ t ::ₘ 0) =
                (if 2 = x then 1 else 0) + (if t = x then 2 else 0)
              simp only [Multiset.count_cons, Multiset.count_zero]
              split_ifs <;> omega
            rw [hhead, show b = 1 + (b - 1) by omega, Multiset.replicate_add,
              show 1 + (b - 1) - 1 = b - 1 by omega]
            ac_rfl
      · exact exists_linearPrefix_general t a b r ht3 ha hb (by omega) hr hle (by omega)

/-- Whenever $3 \le t \le n$, $a, b, c \ge 1$, $a + b + c = n$, and
$a + b \ge \lfloor (t - 1) / 2 \rfloor$, there exists a near $1$-factor $F$ of $K_{2n+1}$
realizing $\{1^a, 2^b, t^c\}$. -/
theorem exists_isNearOneFactor_one_two_of_le {n t a b c : ℕ}
    (ht3 : 3 ≤ t) (htn : t ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c)
    (hsum : a + b + c = n) (hle : (t - 1) / 2 ≤ a + b) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F =
          Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c t := by
  let q := c / t
  let r := c % t
  have hr_lt : r < t := Nat.mod_lt c (by omega)
  have hcrq : q * t + r = c := by rw [mul_comm q t]; exact Nat.div_add_mod c t
  obtain ⟨E₁, king, hlen₁, hking₁, hspec₁, hcov₁, hms₁⟩ :=
    exists_linearPrefix t a b r ht3 ha hb hr_lt hle
  let base := 2 * (a + b + r) + 1
  let E := E₁ ++ tailTBlocks base q t
  have h2tq : 2 * t * q = 2 * (q * t) := by ring
  have hn_eq : base + 2 * t * q = 2 * n + 1 := by dsimp [base]; omega
  have hlen : E.length = n := by
    simp only [E, List.length_append, hlen₁, length_tailTBlocks]; omega
  have hbound : ∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 < 2 * n + 1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · have := hspec₁ p hp₁; omega
    · have := mem_tailTBlocks_spec hp₂; omega
  have hdiff : ∀ p ∈ E, p.2 - p.1 ≤ n := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · have := hspec₁ p hp₁; omega
    · have := mem_tailTBlocks_spec hp₂; omega
  have havoid : ∀ p ∈ E, p.1 ≠ king ∧ p.2 ≠ king := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · have := hspec₁ p hp₁; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    · have := mem_tailTBlocks_spec hp₂; omega
  have hcov : ∀ z < 2 * n + 1, z ≠ king → ∃ p ∈ E, p.1 = z ∨ p.2 = z := fun z hz hzne ↦ by
    by_cases hzb : z < base
    · rcases hcov₁ z hzb hzne with ⟨p, hp, hzp⟩
      exact ⟨p, List.mem_append.mpr (Or.inl hp), hzp⟩
    · rcases cover_tailTBlocks (by omega : 1 ≤ t) (by omega) (by omega : z < base + 2 * t * q) with
        ⟨p, hp, hzp⟩
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hzp⟩
  obtain ⟨F, hF, hFL⟩ := exists_isNearOneFactor_of_linearPairs E hlen (by omega)
    hbound hdiff havoid hcov
  refine ⟨F, hF, hFL.trans ?_⟩
  rw [show E = E₁ ++ tailTBlocks base q t from rfl, List.map_append, ofList_append,
    hms₁, multiset_tailTBlocks, ← hcrq, show q * t + r = r + q * t by omega, Multiset.replicate_add]
  ac_rfl

/-! ### 3. Grid Construction for $a + b < \lfloor (t - 1) / 2 \rfloor$ and $\gcd(t, 2n + 1) > 1$ -/

private theorem coprime_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  let d := Nat.gcd a b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  let g := Nat.gcd (a / d) (b / d)
  have hga : d * g ∣ a :=
    dvd_trans (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left _ _))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).dvd
  have hgb : d * g ∣ b :=
    dvd_trans (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).dvd
  have hgd : d * g ∣ d * 1 := by rw [mul_one]; exact Nat.dvd_gcd hga hgb
  exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hd).mp hgd)

private def gridPt {d M v : ℕ} (t : ℕ) (hv : 0 < v) (r : Fin d) (c : Fin M) : Fin v :=
  ⟨(r.val + c.val * t) % v, Nat.mod_lt _ hv⟩

private theorem bijective_gridPt {d M v : ℕ} (t : ℕ) (hd : 0 < d) (hv_pos : 0 < v)
    (hv : d * M = v) (hd_t : d ∣ t) (hcop : Nat.Coprime (t / d) M) :
    Function.Bijective (fun x : Fin d × Fin M ↦ gridPt t hv_pos x.1 x.2) := by
  have hinj : Function.Injective (fun x : Fin d × Fin M ↦ gridPt t hv_pos x.1 x.2) := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    have hmod : (r₁.val + c₁.val * t) % v = (r₂.val + c₂.val * t) % v := congrArg Fin.val h
    have hdv : d ∣ v := ⟨M, hv.symm⟩
    have hr_mod : (r₁.val + c₁.val * t) % d = (r₂.val + c₂.val * t) % d := by
      rw [← Nat.mod_mod_of_dvd _ hdv, hmod, Nat.mod_mod_of_dvd _ hdv]
    rcases hd_t with ⟨q, hq⟩
    have hr1 : (r₁.val + c₁.val * t) % d = r₁.val := by
      rw [hq, show c₁.val * (d * q) = d * (c₁.val * q) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt r₁.isLt]
    have hr2 : (r₂.val + c₂.val * t) % d = r₂.val := by
      rw [hq, show c₂.val * (d * q) = d * (c₂.val * q) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt r₂.isLt]
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    subst hr_eq
    have hc_eq : c₁ = c₂ := by
      suffices ∀ x y : Fin M, (r₁.val + x.val * t) % v = (r₁.val + y.val * t) % v →
          x.val ≤ y.val → x = y by
        rcases le_total c₁.val c₂.val with hle | hle
        · exact this c₁ c₂ hmod hle
        · exact (this c₂ c₁ hmod.symm hle).symm
      intro x y hxy hle
      have hq_le : r₁.val + x.val * t ≤ r₁.val + y.val * t :=
        Nat.add_le_add_left (Nat.mul_le_mul_right t hle) _
      have hdvd_v : v ∣ (y.val - x.val) * t := by
        have hsub : (r₁.val + y.val * t) - (r₁.val + x.val * t) = (y.val - x.val) * t := by
          rw [Nat.sub_mul]; omega
        rw [← hsub]
        exact (Nat.modEq_iff_dvd' hq_le).mp hxy
      have htd : t / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
      have hdvd_m : d * M ∣ d * ((y.val - x.val) * (t / d)) := by
        rw [hv, htd, show d * ((y.val - x.val) * q) = (y.val - x.val) * (d * q) by ring, ← hq]
        exact hdvd_v
      have hdvd_M : M ∣ (y.val - x.val) * (t / d) := (Nat.mul_dvd_mul_iff_left hd).mp hdvd_m
      have hdvd_sub : M ∣ y.val - x.val := hcop.symm.dvd_of_dvd_mul_right hdvd_M
      have hzero : y.val - x.val = 0 := by
        by_contra hne
        have hle_M := Nat.le_of_dvd (by omega) hdvd_sub
        have hy2 := y.isLt
        omega
      exact Fin.ext (by omega)
    exact Prod.ext rfl hc_eq
  have hcard : Fintype.card (Fin d × Fin M) = Fintype.card (Fin v) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hv]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private def gridEdgeLen (t : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  if e.1.2 = e.2.2 then e.2.1 - e.1.1 else t

private theorem exists_isNearOneFactor_of_gridPairs {n d M t kr kc : ℕ}
    (hd : 3 ≤ d) (hM : 3 ≤ M) (hv : d * M = 2 * n + 1) (htn : t ≤ n)
    (hd_t : d ∣ t) (hcop : Nat.Coprime (t / d) M)
    (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (hlen : E.length = n)
    (hkr : kr < d) (hkc : kc < M)
    (hspec : ∀ e ∈ E,
      (e.1.1 < d ∧ e.1.2 < M ∧ e.2.1 < d ∧ e.2.2 < M) ∧
      ((e.1.2 = e.2.2 ∧ e.1.1 ≤ e.2.1 ∧ (e.2.1 - e.1.1 = 1 ∨ e.2.1 - e.1.1 = 2)) ∨
        (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2 + 1)) ∧
      (e.1 ≠ (kr, kc) ∧ e.2 ≠ (kr, kc)))
    (hcov : ∀ r c, r < d → c < M → (r, c) ≠ (kr, kc) →
      ∃ e ∈ E, e.1 = (r, c) ∨ e.2 = (r, c)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.ofList (E.map (gridEdgeLen t)) := by
  have hv_pos : 0 < 2 * n + 1 := by omega
  have hbij := bijective_gridPt t (by omega : 0 < d) hv_pos hv hd_t hcop
  let pt : Fin d × Fin M → Fin (2 * n + 1) := fun x ↦ gridPt t hv_pos x.1 x.2
  have hi : ∀ i : Fin n, i.val < E.length := fun i ↦ hlen ▸ i.isLt
  let u : Fin n → Fin (2 * n + 1) := fun i ↦
    have hb := (hspec _ (List.getElem_mem (hi i))).1
    pt (⟨E[i.val].1.1, hb.1⟩, ⟨E[i.val].1.2, hb.2.1⟩)
  let w : Fin n → Fin (2 * n + 1) := fun i ↦
    have hb := (hspec _ (List.getElem_mem (hi i))).1
    pt (⟨E[i.val].2.1, hb.2.2.1⟩, ⟨E[i.val].2.2, hb.2.2.2⟩)
  have hinj : Function.Injective (Sum.elim u w) := by
    refine injective_sumElim_of_avoiding_surj (pt (⟨kr, hkr⟩, ⟨kc, hkc⟩))
      (fun x heq ↦ ?_) (fun z hz ↦ ?_)
    · rcases x with i | i
      · have hp := (hspec _ (List.getElem_mem (hi i))).2.2
        have h' := hbij.1 heq
        exact hp.1 (Prod.ext (congrArg (fun p ↦ p.1.val) h') (congrArg (fun p ↦ p.2.val) h'))
      · have hp := (hspec _ (List.getElem_mem (hi i))).2.2
        have h' := hbij.1 heq
        exact hp.2 (Prod.ext (congrArg (fun p ↦ p.1.val) h') (congrArg (fun p ↦ p.2.val) h'))
    · rcases hbij.2 z with ⟨⟨r, c⟩, rfl⟩
      have hne : (r.val, c.val) ≠ (kr, kc) := fun h ↦
        hz (congrArg pt (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))
      rcases hcov r.val c.val r.isLt c.isLt hne with ⟨e, he, hze | hze⟩
      · rcases List.mem_iff_getElem.mp he with ⟨k, hk, hpk⟩
        refine ⟨.inl ⟨k, hlen ▸ hk⟩, congrArg pt (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
        · change E[k].1.1 = r.val; rw [hpk, hze]
        · change E[k].1.2 = c.val; rw [hpk, hze]
      · rcases List.mem_iff_getElem.mp he with ⟨k, hk, hpk⟩
        refine ⟨.inr ⟨k, hlen ▸ hk⟩, congrArg pt (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
        · change E[k].2.1 = r.val; rw [hpk, hze]
        · change E[k].2.2 = c.val; rw [hpk, hze]
  refine ⟨subgraphOfDisjointPairs u w hinj,
    isNearOneFactor_subgraphOfDisjointPairs u w hinj (Fintype.card_fin n), ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs]
  refine multiset_map_fin_eq_ofList E hlen _ _ fun i ↦ ?_
  let e := E[i.val]'(hi i)
  have hst := (hspec e (List.getElem_mem (hi i))).2.1
  have hn2 : 2 ≤ n := by nlinarith
  rcases hst with ⟨hc, _, h12⟩ | ⟨hr, hc⟩
  · have hlen_eq : gridEdgeLen t e = e.2.1 - e.1.1 := by simp [gridEdgeLen, hc]
    rw [hlen_eq]
    have hu_eq : u i = ⟨(e.1.1 + e.1.2 * t) % (2 * n + 1), Nat.mod_lt _ hv_pos⟩ := rfl
    have hw_eq : w i = ⟨((e.1.1 + e.1.2 * t) + (e.2.1 - e.1.1)) % (2 * n + 1),
        Nat.mod_lt _ hv_pos⟩ := by
      apply Fin.ext; change (e.2.1 + e.2.2 * t) % (2 * n + 1) = _; rw [← hc]; congr 1; omega
    rw [hu_eq, hw_eq]
    exact circDist_mod_add (e.1.1 + e.1.2 * t) (by omega)
  · have hc_ne : e.1.2 ≠ e.2.2 := by omega
    have hlen_eq : gridEdgeLen t e = t := by simp [gridEdgeLen, hc_ne]
    rw [hlen_eq]
    have hu_eq : u i = ⟨(e.1.1 + e.1.2 * t) % (2 * n + 1), Nat.mod_lt _ hv_pos⟩ := rfl
    have hw_eq : w i = ⟨((e.1.1 + e.1.2 * t) + t) % (2 * n + 1), Nat.mod_lt _ hv_pos⟩ := by
      apply Fin.ext; change (e.2.1 + e.2.2 * t) % (2 * n + 1) = _; rw [← hr, hc]; congr 1; ring
    rw [hu_eq, hw_eq]
    exact circDist_mod_add (e.1.1 + e.1.2 * t) (by omega)

private def gridColPair (d c₁ c₂ n1 n2 : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let s := n1 + n2
  let kg := matchIntervalOddKing 0 n1 n2
  ((matchIntervalOdd 0 n1 n2).map fun p ↦ ((p.1, c₁), (p.2, c₁))) ++
    ((matchIntervalOdd 0 n1 n2).map fun p ↦ ((p.1, c₂), (p.2, c₂))) ++
    [((kg, c₁), (kg, c₂))] ++
    ((List.range (d - (2 * s + 1))).map fun j ↦ ((2 * s + 1 + j, c₁), (2 * s + 1 + j, c₂)))

private theorem length_gridColPair {d c₁ c₂ n1 n2 : ℕ} (hs : 2 * (n1 + n2) + 1 ≤ d) :
    (gridColPair d c₁ c₂ n1 n2).length = d := by
  simp only [gridColPair, List.length_append, List.length_map, length_matchIntervalOdd,
    List.length_cons, List.length_nil, List.length_range]
  omega

private theorem mem_gridColPair_spec {d c₁ c₂ n1 n2 : ℕ} (hs : 2 * (n1 + n2) + 1 ≤ d)
    (hc₂ : c₂ = c₁ + 1) {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ gridColPair d c₁ c₂ n1 n2) :
    (e.1.1 < d ∧ (e.1.2 = c₁ ∨ e.1.2 = c₂) ∧ e.2.1 < d ∧ (e.2.2 = c₁ ∨ e.2.2 = c₂)) ∧
      ((e.1.2 = e.2.2 ∧ e.1.1 ≤ e.2.1 ∧ (e.2.1 - e.1.1 = 1 ∨ e.2.1 - e.1.1 = 2)) ∨
        (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2 + 1)) := by
  simp only [gridColPair, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range] at he
  have hkb := matchIntervalOddKing_bounds 0 n1 n2
  rcases he with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | rfl) | ⟨j, hj, rfl⟩)
  · have hm := mem_matchIntervalOdd_spec hp
    refine ⟨⟨by dsimp; omega, Or.inl rfl, by dsimp; omega, Or.inl rfl⟩,
      Or.inl ⟨rfl, by dsimp; omega, hm.2.2.2.2.2⟩⟩
  · have hm := mem_matchIntervalOdd_spec hp
    refine ⟨⟨by dsimp; omega, Or.inr rfl, by dsimp; omega, Or.inr rfl⟩,
      Or.inl ⟨rfl, by dsimp; omega, hm.2.2.2.2.2⟩⟩
  · refine ⟨⟨by dsimp; omega, Or.inl rfl, by dsimp; omega, Or.inr rfl⟩, Or.inr ⟨rfl, hc₂⟩⟩
  · refine ⟨⟨by dsimp; omega, Or.inl rfl, by dsimp; omega, Or.inr rfl⟩, Or.inr ⟨rfl, hc₂⟩⟩

private theorem cover_gridColPair {d c₁ c₂ n1 n2 r c : ℕ} (hs : 2 * (n1 + n2) + 1 ≤ d)
    (hr : r < d) (hc : c = c₁ ∨ c = c₂) :
    ∃ e ∈ gridColPair d c₁ c₂ n1 n2, e.1 = (r, c) ∨ e.2 = (r, c) := by
  simp only [gridColPair, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range]
  by_cases hr_le : r ≤ 2 * (n1 + n2)
  · by_cases hr_kg : r = matchIntervalOddKing 0 n1 n2
    · subst hr_kg
      rcases hc with rfl | rfl
      · exact ⟨_, Or.inl (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨_, Or.inl (Or.inr rfl), Or.inr rfl⟩
    · rcases cover_matchIntervalOdd 0 n1 n2 r (Nat.zero_le r) (by omega) hr_kg with ⟨p, hp, hpr⟩
      rcases hc with rfl | rfl
      · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)), by rcases hpr with h | h <;> simp [h]⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)), by rcases hpr with h | h <;> simp [h]⟩
  · rcases hc with rfl | rfl
    · exact ⟨_, Or.inr ⟨r - (2 * (n1 + n2) + 1), by omega, rfl⟩,
        Or.inl (Prod.ext (by dsimp; omega) rfl)⟩
    · exact ⟨_, Or.inr ⟨r - (2 * (n1 + n2) + 1), by omega, rfl⟩,
        Or.inr (Prod.ext (by dsimp; omega) rfl)⟩

private theorem multiset_gridColPair {d c₁ c₂ n1 n2 t : ℕ} (hc : c₁ ≠ c₂)
    (hs : 2 * (n1 + n2) + 1 ≤ d) :
    Multiset.ofList ((gridColPair d c₁ c₂ n1 n2).map (gridEdgeLen t)) =
      Multiset.replicate (2 * n1) 1 + Multiset.replicate (2 * n2) 2 +
        Multiset.replicate (d - 2 * (n1 + n2)) t := by
  rw [gridColPair, List.map_append, List.map_append, List.map_append,
    ofList_append, ofList_append, ofList_append]
  have hcol1 : (((matchIntervalOdd 0 n1 n2).map fun p ↦ ((p.1, c₁), (p.2, c₁))).map
      (gridEdgeLen t)) = (matchIntervalOdd 0 n1 n2).map fun p ↦ p.2 - p.1 := by
    rw [List.map_map]; exact List.map_congr_left fun p _ ↦ by simp [gridEdgeLen]
  have hcol2 : (((matchIntervalOdd 0 n1 n2).map fun p ↦ ((p.1, c₂), (p.2, c₂))).map
      (gridEdgeLen t)) = (matchIntervalOdd 0 n1 n2).map fun p ↦ p.2 - p.1 := by
    rw [List.map_map]; exact List.map_congr_left fun p _ ↦ by simp [gridEdgeLen]
  have hhkg : ([((matchIntervalOddKing 0 n1 n2, c₁), (matchIntervalOddKing 0 n1 n2, c₂))].map
      (gridEdgeLen t)) = [t] := by simp [gridEdgeLen, hc]
  have hhrem := map_const_range (d - (2 * (n1 + n2) + 1))
    (fun j ↦ ((2 * (n1 + n2) + 1 + j, c₁), (2 * (n1 + n2) + 1 + j, c₂)))
    (gridEdgeLen t) t (fun j ↦ by simp [gridEdgeLen, hc])
  rw [hcol1, hcol2, hhkg, hhrem, multiset_matchIntervalOdd, Multiset.coe_replicate]
  have hsum : Multiset.ofList [t] + Multiset.replicate (d - (2 * (n1 + n2) + 1)) t =
      Multiset.replicate (d - 2 * (n1 + n2)) t := by
    rw [show d - 2 * (n1 + n2) = 1 + (d - (2 * (n1 + n2) + 1)) by omega, Multiset.replicate_add]
    simp
  rw [add_assoc _ (Multiset.ofList [t]), hsum, show 2 * n1 = n1 + n1 by omega,
    show 2 * n2 = n2 + n2 by omega, Multiset.replicate_add, Multiset.replicate_add]
  ac_rfl

private theorem allocBuckets_sum_eq (P h tot : ℕ) (h_pos : 1 ≤ h) (htot : tot ≤ P * h) :
    (∑ l ∈ Finset.range P,
      if l < tot / h then h else if l = tot / h then tot % h else 0) = tot := by
  have hd_tot := Nat.div_add_mod tot h
  have hmod_lt := Nat.mod_lt tot h_pos
  by_cases hfull : tot = P * h
  · subst hfull
    rw [Nat.mul_div_cancel P h_pos, Nat.mul_mod_left]
    have hcongr : (∑ l ∈ Finset.range P, if l < P then h else if l = P then 0 else 0) =
        ∑ _l ∈ Finset.range P, h :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Finset.mem_range.mp hl)))]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · have hlt_div : tot / h < P := (Nat.div_lt_iff_lt_mul h_pos).mpr (by omega)
    have hsplit : (∑ l ∈ Finset.range P,
        if l < tot / h then h else if l = tot / h then tot % h else 0) =
        (∑ l ∈ Finset.range P, if l < tot / h then h else 0) +
          ∑ l ∈ Finset.range P, if l = tot / h then tot % h else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> omega
    have h1 : (∑ l ∈ Finset.range P, if l < tot / h then h else 0) = (tot / h) * h := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hflt : Finset.filter (fun l ↦ l < tot / h) (Finset.range P) =
          Finset.range (tot / h) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, hl⟩ ↦ hl, fun hl ↦ ⟨hl.trans hlt_div, hl⟩⟩
      rw [hflt, Finset.card_range, mul_comm]
    have h2 : (∑ l ∈ Finset.range P, if l = tot / h then tot % h else 0) = tot % h := by
      rw [Finset.sum_ite_eq']
      exact ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Finset.mem_range.mpr hlt_div)))
    rw [hsplit, h1, h2]; nlinarith

private theorem allocBuckets_spec {P h pa pb : ℕ} (h_pos : 1 ≤ h) (hle : pa + pb ≤ P * h) :
    let q := (pa + pb) / h
    let rem := (pa + pb) % h
    let s := fun l ↦ if l < q then h else if l = q then rem else 0
    let qa := pa / h
    let ra := pa % h
    let n1 := fun l ↦ if l < qa then h else if l = qa then ra else 0
    let n2 := fun l ↦ s l - n1 l
    (∀ l, n1 l ≤ s l ∧ s l ≤ h) ∧
      (∑ l ∈ Finset.range P, n1 l = pa) ∧
      (∑ l ∈ Finset.range P, n2 l = pb) := by
  intro q rem s qa ra n1 n2
  have hdiv_sum : h * q + rem = pa + pb := Nat.div_add_mod (pa + pb) h
  have hdiv_a : h * qa + ra = pa := Nat.div_add_mod pa h
  have hrem_lt : rem < h := Nat.mod_lt _ h_pos
  have hra_lt : ra < h := Nat.mod_lt _ h_pos
  have hq_le : qa ≤ q := Nat.div_le_div_right (Nat.le_add_right pa pb)
  have hle_pt : ∀ l, n1 l ≤ s l ∧ s l ≤ h := fun l ↦ by
    dsimp [n1, s]
    have hqa_rem : qa = q → ra ≤ rem := fun heq ↦ by rw [heq] at hdiv_a; omega
    split_ifs <;> omega
  have hs_sum : ∑ l ∈ Finset.range P, s l = pa + pb :=
    allocBuckets_sum_eq P h (pa + pb) h_pos hle
  have hn1_sum : ∑ l ∈ Finset.range P, n1 l = pa :=
    allocBuckets_sum_eq P h pa h_pos (by omega)
  have hn2_sum : ∑ l ∈ Finset.range P, n2 l = pb := by
    have hadd : (∑ l ∈ Finset.range P, n1 l) + ∑ l ∈ Finset.range P, n2 l =
        ∑ l ∈ Finset.range P, s l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have := (hle_pt l).1; dsimp [n2]; omega
    omega
  exact ⟨hle_pt, hn1_sum, hn2_sum⟩

private def gridTailPairs (d startCol P : ℕ) (n1 n2 : ℕ → ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range P).flatMap fun l ↦
    gridColPair d (startCol + 2 * l) (startCol + 2 * l + 1) (n1 l) (n2 l)

private theorem exists_gridPrefix (d a b : ℕ) (hd : 3 ≤ d) (hd_odd : d % 2 = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hle : (d - 1) / 2 ≤ a + b) :
    ∃ (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (startCol kr kc pa pb a0 b0 t0 : ℕ),
      (startCol = 1 ∨ startCol = 3) ∧
      kr < d ∧ kc < startCol ∧
      E.length = a0 + b0 + t0 ∧
      a0 + 2 * pa = a ∧ b0 + 2 * pb = b ∧
      a0 + b0 = (d - 1) / 2 + (startCol - 1) / 2 ∧
      t0 = (startCol - 1) * ((d - 1) / 2) ∧
      (∀ e ∈ E,
        (e.1.1 < d ∧ e.1.2 < startCol ∧ e.2.1 < d ∧ e.2.2 < startCol) ∧
        ((e.1.2 = e.2.2 ∧ e.1.1 ≤ e.2.1 ∧ (e.2.1 - e.1.1 = 1 ∨ e.2.1 - e.1.1 = 2)) ∨
          (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2 + 1)) ∧
        (e.1 ≠ (kr, kc) ∧ e.2 ≠ (kr, kc))) ∧
      (∀ r c, r < d → c < startCol → (r, c) ≠ (kr, kc) →
        ∃ e ∈ E, e.1 = (r, c) ∨ e.2 = (r, c)) ∧
      ∀ t : ℕ, Multiset.ofList (E.map (gridEdgeLen t)) =
        Multiset.replicate a0 1 + Multiset.replicate b0 2 + Multiset.replicate t0 t := by
  let h := (d - 1) / 2
  have hh_eq : 2 * h + 1 = d := by omega
  have hh : 1 ≤ h := by omega
  by_cases hk_even : (a + b - h) % 2 = 0
  · let b0 := if b ≤ h then b else if b % 2 = h % 2 then h else h - 1
    let a0 := h - b0
    have ha0b0 : a0 + b0 = h ∧ a0 ≤ a ∧ b0 ≤ b ∧ (a - a0) % 2 = 0 ∧ (b - b0) % 2 = 0 := by
      dsimp [a0, b0]; split_ifs <;> omega
    let E := (matchIntervalOdd 0 a0 b0).map fun p ↦ ((p.1, 0), (p.2, 0))
    let kr := matchIntervalOddKing 0 a0 b0
    refine ⟨E, 1, kr, 0, (a - a0) / 2, (b - b0) / 2, a0, b0, 0, Or.inl rfl,
      by have := (matchIntervalOddKing_bounds 0 a0 b0).2; omega, by omega,
      by simp [E, length_matchIntervalOdd], by omega, by omega,
      by omega, by omega, ?_, ?_, ?_⟩
    · intro e he
      simp only [E, List.mem_map] at he
      rcases he with ⟨p, hp, rfl⟩
      have hm := mem_matchIntervalOdd_spec hp
      exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
        Or.inl ⟨rfl, by dsimp; omega, hm.2.2.2.2.2⟩,
        ⟨fun h1 ↦ hm.2.2.2.1 (congrArg Prod.fst h1),
          fun h2 ↦ hm.2.2.2.2.1 (congrArg Prod.fst h2)⟩⟩
    · intro r c hr hc hne
      have hc0 : c = 0 := by omega
      subst hc0
      rcases cover_matchIntervalOdd 0 a0 b0 r
        (Nat.zero_le r) (by omega) (fun h1 ↦ hne (Prod.ext h1 rfl)) with ⟨p, hp, hpr⟩
      exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by rcases hpr with h1 | h1 <;> simp [h1]⟩
    · intro t
      have hmap : E.map (gridEdgeLen t) = (matchIntervalOdd 0 a0 b0).map fun p ↦ p.2 - p.1 := by
        simp only [E, List.map_map]
        exact List.map_congr_left fun p _ ↦ by simp [gridEdgeLen]
      rw [hmap, multiset_matchIntervalOdd, Multiset.replicate_zero, add_zero]
  · let maxEvenB := 2 * (h / 2)
    by_cases hb_even : b % 2 = 0
    · let b0 := min b maxEvenB
      let a0 := h - b0
      have ha0_le : a0 + 1 ≤ a := by
        dsimp [a0, b0, maxEvenB]
        by_cases ha1 : a = 1
        · subst ha1; omega
        · omega
      have ha0b0 : a0 + b0 = h ∧ a0 + 1 ≤ a ∧ b0 ≤ b ∧ b0 % 2 = 0 ∧
          (a - (a0 + 1)) % 2 = 0 ∧ (b - b0) % 2 = 0 := by
        dsimp [a0, b0, maxEvenB]
        exact ⟨by omega, ha0_le, by omega, by omega, by omega, by omega⟩
      let E0 := (matchIntervalEven 1 a0 b0).map fun p ↦ ((p.1, 0), (p.2, 0))
      let E1 := [((0, 2), (1, 2)), ((0, 0), (0, 1))] ++
        ((List.range (d - 2)).map fun j ↦ ((2 + j, 1), (2 + j, 2)))
      let E := E0 ++ E1
      refine ⟨E, 3, 1, 1, (a - (a0 + 1)) / 2, (b - b0) / 2, a0 + 1, b0, d - 1,
        Or.inr rfl, by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simp only [E, E0, E1, List.length_append, List.length_map,
          length_matchIntervalEven ha0b0.2.2.2.1, List.length_cons, List.length_nil,
          List.length_range]
        omega
      · intro e he
        simp only [E, E0, E1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_range] at he
        rcases he with ⟨p, hp, rfl⟩ | ((rfl | rfl) | ⟨j, hj, rfl⟩)
        · have hm := mem_matchIntervalEven_spec ha0b0.2.2.2.1 hp
          refine ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inl ⟨rfl, by dsimp; omega, hm.2.2.2⟩, ?_⟩
          simp [Prod.ext_iff]
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inl ⟨rfl, by dsimp; omega, Or.inl rfl⟩, by simp [Prod.ext_iff]⟩
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inr ⟨rfl, rfl⟩, by simp [Prod.ext_iff]⟩
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inr ⟨rfl, rfl⟩, by simp [Prod.ext_iff]; omega⟩
      · intro r c hr hc hne
        simp only [E, E0, E1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_range]
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inr rfl)), Or.inl rfl⟩
          · rcases cover_matchIntervalEven 1 a0 b0 r ha0b0.2.2.2.1 (by omega) (by omega) with
              ⟨p, hp, hpr⟩
            exact ⟨_, Or.inl ⟨p, hp, rfl⟩, by rcases hpr with h1 | h1 <;> simp [h1]⟩
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inr rfl)), Or.inr rfl⟩
          · have hr2 : 2 ≤ r := by by_contra hlt; exact hne (Prod.ext (by omega) rfl)
            exact ⟨_, Or.inr (Or.inr ⟨r - 2, by omega, rfl⟩),
              Or.inl (Prod.ext (by dsimp; omega) rfl)⟩
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inl rfl)), Or.inl rfl⟩
          · by_cases hr1 : r = 1
            · subst hr1; exact ⟨_, Or.inr (Or.inl (Or.inl rfl)), Or.inr rfl⟩
            · exact ⟨_, Or.inr (Or.inr ⟨r - 2, by omega, rfl⟩),
                Or.inr (Prod.ext (by dsimp; omega) rfl)⟩
      · intro t
        rw [show E = E0 ++ E1 from rfl, show E1 = [((0, 2), (1, 2)), ((0, 0), (0, 1))] ++
          ((List.range (d - 2)).map fun j ↦ ((2 + j, 1), (2 + j, 2))) from rfl]
        rw [List.map_append, List.map_append, ofList_append, ofList_append]
        have hE0 : E0.map (gridEdgeLen t) = (matchIntervalEven 1 a0 b0).map fun p ↦ p.2 - p.1 := by
          simp only [E0, List.map_map]; exact List.map_congr_left fun p _ ↦ by simp [gridEdgeLen]
        have hE1_head : Multiset.ofList ([((0, 2), (1, 2)), ((0, 0), (0, 1))].map
            (gridEdgeLen t)) = Multiset.replicate 1 1 + Multiset.replicate 1 t := by
          simp [gridEdgeLen]; rfl
        have hE1_tail := map_const_range (d - 2) (fun j ↦ ((2 + j, 1), (2 + j, 2)))
          (gridEdgeLen t) t (fun j ↦ by simp [gridEdgeLen])
        rw [hE0, multiset_matchIntervalEven ha0b0.2.2.2.1, hE1_head, hE1_tail,
          Multiset.coe_replicate, Multiset.replicate_add a0 1,
          show d - 1 = 1 + (d - 2) by omega, Multiset.replicate_add 1 (d - 2)]
        ac_rfl
    · let b0 := min (b - 1) maxEvenB
      let a0 := h - b0
      have ha0b0 : a0 + b0 = h ∧ a0 ≤ a ∧ b0 + 1 ≤ b ∧ b0 % 2 = 0 ∧
          (a - a0) % 2 = 0 ∧ (b - (b0 + 1)) % 2 = 0 := by
        dsimp [a0, b0, maxEvenB]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      let E0 := (matchIntervalEven 1 a0 b0).map fun p ↦ ((p.1, 0), (p.2, 0))
      let E1 := [((0, 2), (2, 2)), ((0, 0), (0, 1)), ((1, 1), (1, 2))] ++
        ((List.range (d - 3)).map fun j ↦ ((3 + j, 1), (3 + j, 2)))
      let E := E0 ++ E1
      refine ⟨E, 3, 2, 1, (a - a0) / 2, (b - (b0 + 1)) / 2, a0, b0 + 1, d - 1,
        Or.inr rfl, by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simp only [E, E0, E1, List.length_append, List.length_map,
          length_matchIntervalEven ha0b0.2.2.2.1, List.length_cons, List.length_nil,
          List.length_range]
        omega
      · intro e he
        simp only [E, E0, E1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_range] at he
        rcases he with ⟨p, hp, rfl⟩ | ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩)
        · have hm := mem_matchIntervalEven_spec ha0b0.2.2.2.1 hp
          refine ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inl ⟨rfl, by dsimp; omega, hm.2.2.2⟩, ?_⟩
          simp [Prod.ext_iff]
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inl ⟨rfl, by dsimp; omega, Or.inr rfl⟩, by simp [Prod.ext_iff]⟩
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inr ⟨rfl, rfl⟩, by simp [Prod.ext_iff]⟩
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inr ⟨rfl, rfl⟩, by simp [Prod.ext_iff]⟩
        · exact ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
            Or.inr ⟨rfl, rfl⟩, by simp [Prod.ext_iff]; omega⟩
      · intro r c hr hc hne
        simp only [E, E0, E1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_range]
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inr (Or.inl rfl))), Or.inl rfl⟩
          · rcases cover_matchIntervalEven 1 a0 b0 r ha0b0.2.2.2.1 (by omega) (by omega) with
              ⟨p, hp, hpr⟩
            exact ⟨_, Or.inl ⟨p, hp, rfl⟩, by rcases hpr with h1 | h1 <;> simp [h1]⟩
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inr (Or.inl rfl))), Or.inr rfl⟩
          · by_cases hr1 : r = 1
            · subst hr1; exact ⟨_, Or.inr (Or.inl (Or.inr (Or.inr rfl))), Or.inl rfl⟩
            · have hr3 : 3 ≤ r := by by_contra hlt; exact hne (Prod.ext (by omega) rfl)
              exact ⟨_, Or.inr (Or.inr ⟨r - 3, by omega, rfl⟩),
                Or.inl (Prod.ext (by dsimp; omega) rfl)⟩
        · by_cases hr0 : r = 0
          · subst hr0; exact ⟨_, Or.inr (Or.inl (Or.inl rfl)), Or.inl rfl⟩
          · by_cases hr1 : r = 1
            · subst hr1; exact ⟨_, Or.inr (Or.inl (Or.inr (Or.inr rfl))), Or.inr rfl⟩
            · by_cases hr2 : r = 2
              · subst hr2; exact ⟨_, Or.inr (Or.inl (Or.inl rfl)), Or.inr rfl⟩
              · exact ⟨_, Or.inr (Or.inr ⟨r - 3, by omega, rfl⟩),
                  Or.inr (Prod.ext (by dsimp; omega) rfl)⟩
      · intro t
        rw [show E = E0 ++ E1 from rfl,
          show E1 = [((0, 2), (2, 2)), ((0, 0), (0, 1)), ((1, 1), (1, 2))] ++
            ((List.range (d - 3)).map fun j ↦ ((3 + j, 1), (3 + j, 2))) from rfl]
        rw [List.map_append, List.map_append, ofList_append, ofList_append]
        have hE0 : E0.map (gridEdgeLen t) = (matchIntervalEven 1 a0 b0).map fun p ↦ p.2 - p.1 := by
          simp only [E0, List.map_map]; exact List.map_congr_left fun p _ ↦ by simp [gridEdgeLen]
        have hE1_head : Multiset.ofList ([((0, 2), (2, 2)), ((0, 0), (0, 1)), ((1, 1), (1, 2))].map
            (gridEdgeLen t)) = Multiset.replicate 1 2 + Multiset.replicate 2 t := by
          ext x
          simp only [List.map_cons, List.map_nil, gridEdgeLen, ↓reduceIte, tsub_zero,
            zero_ne_one, Multiset.count_add, Multiset.count_replicate]
          have h12 : (1 : ℕ) ≠ 2 := by decide
          simp only [h12, ↓reduceIte]
          change Multiset.count x (2 ::ₘ t ::ₘ t ::ₘ 0) =
            (if 2 = x then 1 else 0) + (if t = x then 2 else 0)
          simp only [Multiset.count_cons, Multiset.count_zero]
          split_ifs <;> omega
        have hE1_tail := map_const_range (d - 3) (fun j ↦ ((3 + j, 1), (3 + j, 2)))
          (gridEdgeLen t) t (fun j ↦ by simp [gridEdgeLen])
        rw [hE0, multiset_matchIntervalEven ha0b0.2.2.2.1, hE1_head, hE1_tail,
          Multiset.coe_replicate, Multiset.replicate_add b0 1,
          show d - 1 = 2 + (d - 3) by omega, Multiset.replicate_add 2 (d - 3)]
        ac_rfl

private theorem grid_pair_bound (n t a b d M h pa pb startCol a0 b0 : ℕ)
    (htn : t ≤ n) (hlin : a + b < (t - 1) / 2) (hd_eq : d = 2 * h + 1)
    (hh : 1 ≤ h) (hM5 : 5 ≤ M) (hM_odd : M % 2 = 1) (hmul : d * M = 2 * n + 1)
    (hsc : startCol = 1 ∨ startCol = 3)
    (ha0b0 : a0 + b0 = h + (startCol - 1) / 2)
    (hpab : 2 * (pa + pb) + a0 + b0 = a + b) :
    pa + pb ≤ ((M - startCol) / 2) * h := by
  have h1 : 2 * (a + b) + 2 ≤ t := by omega
  have h2 : 4 * (a + b) + 7 ≤ d * M := by omega
  have hd_le : 2 * h + 1 = d := hd_eq.symm
  rcases hsc with rfl | rfl
  · have ha' : a0 + b0 = h := by simpa using ha0b0
    have hM' : 2 * ((M - 1) / 2) + 1 = M := by omega
    nlinarith
  · have ha' : a0 + b0 = h + 1 := by simpa using ha0b0
    have hM' : 2 * ((M - 3) / 2) + 3 = M := by omega
    nlinarith

private theorem grid_len_eq (n d M h startCol P a0 b0 t0 : ℕ)
    (hmul : d * M = 2 * n + 1) (hd_eq : 2 * h + 1 = d)
    (hsc : startCol = 1 ∨ startCol = 3) (hP : startCol + 2 * P = M)
    (hs : a0 + b0 = h + (startCol - 1) / 2) (ht : t0 = (startCol - 1) * h) :
    a0 + b0 + t0 + P * d = n := by
  rcases hsc with rfl | rfl
  · have h1 : a0 + b0 + t0 = h := by omega
    nlinarith
  · have h1 : a0 + b0 + t0 = 3 * h + 1 := by omega
    nlinarith

/-- Whenever $3 \le t \le n$, $a, b, c \ge 1$, $a + b + c = n$, $\gcd(t, 2n + 1) > 1$, and
`PasottiPellegriniDivisorCond n {1^a, 2^b, t^c}` holds, there exists a near $1$-factor $F$ of
$K_{2n+1}$ realizing $\{1^a, 2^b, t^c\}$. -/
theorem exists_isNearOneFactor_one_two_not_coprime {n t a b c : ℕ}
    (ht3 : 3 ≤ t) (htn : t ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hsum : a + b + c = n) (hncop : ¬ Nat.Coprime t (2 * n + 1))
    (hcond : PasottiPellegriniDivisorCond n
      (Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c t)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F =
          Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c t := by
  by_cases hlin : (t - 1) / 2 ≤ a + b
  · exact exists_isNearOneFactor_one_two_of_le ht3 htn ha hb hc hsum hlin
  · push Not at hlin
    let v := 2 * n + 1
    let d := Nat.gcd t v
    have hdv : d ∣ v := Nat.gcd_dvd_right t v
    have hdt : d ∣ t := Nat.gcd_dvd_left t v
    have hd_ne1 : d ≠ 1 := hncop
    have hd_odd : d % 2 = 1 := by
      rcases hdv with ⟨m, hm⟩
      by_contra h0
      have hm2 : d % 2 = 0 := by omega
      have hdm : (d * m) % 2 = 0 := by simp [Nat.mul_mod, hm2]
      rw [← hm] at hdm
      change (2 * n + 1) % 2 = 0 at hdm
      omega
    have hd3 : 3 ≤ d := by
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right t (by omega)
      omega
    let M := v / d
    have hM_mul : d * M = v := Nat.mul_div_cancel' hdv
    have hM_odd : M % 2 = 1 := by
      have : (d * M) % 2 = 1 := by rw [hM_mul]; omega
      rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
      · exfalso; rw [Nat.mul_mod, hM0, mul_zero] at this; omega
      · exact hM1
    let h := (d - 1) / 2
    have hh_pos : 1 ≤ h := by omega
    have hnot1 : ¬ d ∣ 1 := fun h1 ↦ hd_ne1 (Nat.eq_one_of_dvd_one h1)
    have hnot2 : ¬ d ∣ 2 := fun h2 ↦ by have := Nat.le_of_dvd (by omega) h2; omega
    have hflt1 : (Multiset.replicate a 1).filter (d ∣ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx hdx ↦ hnot1 (Multiset.eq_of_mem_replicate hx ▸ hdx)
    have hflt2 : (Multiset.replicate b 2).filter (d ∣ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx hdx ↦ hnot2 (Multiset.eq_of_mem_replicate hx ▸ hdx)
    have hfltt : (Multiset.replicate c t).filter (d ∣ ·) = Multiset.replicate c t :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hdt
    have hflt : ((Multiset.replicate a 1 + Multiset.replicate b 2 +
        Multiset.replicate c t).filter (d ∣ ·)) = Multiset.replicate c t := by
      rw [Multiset.filter_add, Multiset.filter_add, hflt1, hflt2, hfltt, zero_add, zero_add]
    have hcond_d := (pasottiPellegriniDivisorCond_iff.mp hcond) d hdv
    rw [hflt, Multiset.card_replicate] at hcond_d
    have hvh : (v - d) / 2 = n - h := by
      have hdv_le : d ≤ v := Nat.le_of_dvd (by omega) hdv
      omega
    have hle_ab : h ≤ a + b := by omega
    have hM_pos : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by omega)
    have hM_ne1 : M ≠ 1 := by
      intro hM1; rw [hM1, mul_one] at hM_mul
      have hdv_le : d ≤ t := Nat.le_of_dvd (by omega) hdt
      omega
    have hM_ne3 : M ≠ 3 := by
      intro hM3
      have hv3 : d * 3 = v := hM3 ▸ hM_mul
      rcases hdt with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq_eq : q = 0 := by omega
        rw [hq_eq, mul_zero] at hq
        omega
      have hq1 : q = 1 := by
        by_contra hq_gt
        have hq2 : 2 ≤ q := by omega
        have h2d : 2 * d ≤ t := by nlinarith
        omega
      rw [hq1, mul_one] at hq
      omega
    have hM5 : 5 ≤ M := by omega
    have hcop_td : Nat.Coprime (t / d) M := by
      simpa [d, M] using coprime_div_gcd (by omega : 0 < t)
    obtain ⟨E₀, startCol, kr, kc, pa, pb, a0, b0, t0, hsc, hkr, hkc, hlen₀, ha_eq, hb_eq,
      hsum₀, ht0_eq, hspec₀, hcov₀, hms₀⟩ :=
      exists_gridPrefix d a b hd3 hd_odd ha hb hle_ab
    have hbound_pairs : pa + pb ≤ ((M - startCol) / 2) * h :=
      grid_pair_bound n t a b d M h pa pb startCol a0 b0 htn hlin (by omega) hh_pos hM5 hM_odd
        hM_mul hsc hsum₀ (by omega)
    let P := (M - startCol) / 2
    have hP_eq : startCol + 2 * P = M := by rcases hsc with rfl | rfl <;> omega
    let q := (pa + pb) / h
    let rem := (pa + pb) % h
    let sFn := fun l ↦ if l < q then h else if l = q then rem else 0
    let qa := pa / h
    let ra := pa % h
    let n1 := fun l ↦ if l < qa then h else if l = qa then ra else 0
    let n2 := fun l ↦ sFn l - n1 l
    obtain ⟨halloc_le, hn1_sum, hn2_sum⟩ := allocBuckets_spec hh_pos hbound_pairs
    have halloc_d : ∀ l, 2 * (n1 l + n2 l) + 1 ≤ d := fun l ↦ by
      have hle := halloc_le l
      have hsub : n1 l + (sFn l - n1 l) = sFn l := Nat.add_sub_cancel' hle.1
      change 2 * (n1 l + (sFn l - n1 l)) + 1 ≤ d
      rw [hsub]
      have hd_eq : 2 * h + 1 = d := by omega
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle.2) 1) hd_eq.le
    let E₁ := gridTailPairs d startCol P n1 n2
    let E := E₀ ++ E₁
    have hlen₁ : E₁.length = P * d := by
      have aux : ∀ k : ℕ, ((List.range k).flatMap fun l ↦
          gridColPair d (startCol + 2 * l) (startCol + 2 * l + 1) (n1 l) (n2 l)).length =
          k * d := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [length_gridColPair (halloc_d m)]; ring
      exact aux P
    have hlen_E : E.length = n := by
      rw [List.length_append, hlen₀, hlen₁]
      exact grid_len_eq n d M h startCol P a0 b0 t0 hM_mul (by omega) hsc hP_eq hsum₀ ht0_eq
    have hspec_E : ∀ e ∈ E,
        (e.1.1 < d ∧ e.1.2 < M ∧ e.2.1 < d ∧ e.2.2 < M) ∧
        ((e.1.2 = e.2.2 ∧ e.1.1 ≤ e.2.1 ∧ (e.2.1 - e.1.1 = 1 ∨ e.2.1 - e.1.1 = 2)) ∨
          (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2 + 1)) ∧
        (e.1 ≠ (kr, kc) ∧ e.2 ≠ (kr, kc)) := by
      intro e he
      rcases List.mem_append.mp he with he₀ | he₁
      · have hs := hspec₀ e he₀
        exact ⟨⟨hs.1.1, by omega, hs.1.2.2.1, by omega⟩, hs.2.1, hs.2.2⟩
      · simp only [E₁, gridTailPairs, List.mem_flatMap, List.mem_range] at he₁
        rcases he₁ with ⟨l, hl, hmem⟩
        have hm := mem_gridColPair_spec (d := d) (c₁ := startCol + 2 * l)
          (c₂ := startCol + 2 * l + 1) (n1 := n1 l) (n2 := n2 l) (halloc_d l) rfl hmem
        refine ⟨⟨hm.1.1, ?_, hm.1.2.2.1, ?_⟩, hm.2, ?_⟩
        · rcases hm.1.2.1 with h1 | h1 <;> omega
        · rcases hm.1.2.2.2 with h2 | h2 <;> omega
        · constructor <;> intro h1 <;> have := congrArg Prod.snd h1
          · rcases hm.1.2.1 with h2 | h2 <;> omega
          · rcases hm.1.2.2.2 with h2 | h2 <;> omega
    have hcov_E : ∀ r c, r < d → c < M → (r, c) ≠ (kr, kc) →
        ∃ e ∈ E, e.1 = (r, c) ∨ e.2 = (r, c) := by
      intro r c hr hc hne
      by_cases hc_lt : c < startCol
      · rcases hcov₀ r c hr hc_lt hne with ⟨e, he, hre⟩
        exact ⟨e, List.mem_append.mpr (Or.inl he), hre⟩
      · let l := (c - startCol) / 2
        have hl : l < P := by omega
        have hc_or : c = startCol + 2 * l ∨ c = startCol + 2 * l + 1 := by omega
        rcases cover_gridColPair (d := d) (c₁ := startCol + 2 * l) (c₂ := startCol + 2 * l + 1)
          (n1 := n1 l) (n2 := n2 l) (halloc_d l) hr hc_or with ⟨e, he, hre⟩
        refine ⟨e, List.mem_append.mpr (Or.inr ?_), hre⟩
        simp only [E₁, gridTailPairs, List.mem_flatMap, List.mem_range]
        exact ⟨l, hl, he⟩
    obtain ⟨F, hF, hFL⟩ := exists_isNearOneFactor_of_gridPairs hd3 (by omega) hM_mul htn
      hdt hcop_td E hlen_E hkr (by omega) hspec_E hcov_E
    refine ⟨F, hF, hFL.trans ?_⟩
    rw [show E = E₀ ++ E₁ from rfl, List.map_append, ofList_append, hms₀ t]
    have hms₁ : Multiset.ofList (E₁.map (gridEdgeLen t)) =
        Multiset.replicate (2 * pa) 1 + Multiset.replicate (2 * pb) 2 +
          Multiset.replicate (P * d - 2 * (pa + pb)) t := by
      simp only [E₁, gridTailPairs]
      rw [sum_multiset_ofList_flatMap P _ (gridEdgeLen t)]
      have hterm : ∀ l ∈ Finset.range P,
          Multiset.ofList ((gridColPair d (startCol + 2 * l) (startCol + 2 * l + 1)
            (n1 l) (n2 l)).map (gridEdgeLen t)) =
          Multiset.replicate (2 * n1 l) 1 + Multiset.replicate (2 * n2 l) 2 +
            Multiset.replicate (d - 2 * (n1 l + n2 l)) t := fun l _ ↦
        multiset_gridColPair (by omega) (halloc_d l)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_replicate_finset', sum_replicate_finset', sum_replicate_finset']
      have h1 : ∑ l ∈ Finset.range P, 2 * n1 l = 2 * pa := by
        simp_rw [two_mul]; rw [Finset.sum_add_distrib, hn1_sum]
      have h2 : ∑ l ∈ Finset.range P, 2 * n2 l = 2 * pb := by
        simp_rw [two_mul]; rw [Finset.sum_add_distrib, hn2_sum]
      have h3 : ∑ l ∈ Finset.range P, (d - 2 * (n1 l + n2 l)) = P * d - 2 * (pa + pb) := by
        have hadd : (∑ l ∈ Finset.range P, (d - 2 * (n1 l + n2 l))) +
            ∑ l ∈ Finset.range P, 2 * (n1 l + n2 l) = ∑ _l ∈ Finset.range P, d := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have := halloc_d l; omega
        have hsum_2 : ∑ l ∈ Finset.range P, 2 * (n1 l + n2 l) = 2 * (pa + pb) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, h1, h2]
        have hsum_d : ∑ _l ∈ Finset.range P, d = P * d := by simp
        omega
      rw [h1, h2, h3]
    rw [hms₁]
    have hpd_ge : 2 * (pa + pb) ≤ P * d := by
      have : 2 * h ≤ d := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hbound_pairs)
        (by rw [← mul_assoc, mul_comm 2 P, mul_assoc]; exact Nat.mul_le_mul_left P this)
    have hlen_sum : a0 + b0 + t0 + P * d = n := by
      rw [← hlen₀, ← hlen₁, ← List.length_append]; exact hlen_E
    have hc_eq : t0 + (P * d - 2 * (pa + pb)) = c := by omega
    have heq_a : Multiset.replicate a0 1 + Multiset.replicate (2 * pa) 1 =
        Multiset.replicate a 1 := by rw [← Multiset.replicate_add, ha_eq]
    have heq_b : Multiset.replicate b0 2 + Multiset.replicate (2 * pb) 2 =
        Multiset.replicate b 2 := by rw [← Multiset.replicate_add, hb_eq]
    have heq_c : Multiset.replicate t0 t + Multiset.replicate (P * d - 2 * (pa + pb)) t =
        Multiset.replicate c t := by rw [← Multiset.replicate_add, hc_eq]
    calc
      Multiset.replicate a0 1 + Multiset.replicate b0 2 + Multiset.replicate t0 t +
          (Multiset.replicate (2 * pa) 1 + Multiset.replicate (2 * pb) 2 +
            Multiset.replicate (P * d - 2 * (pa + pb)) t)
        = (Multiset.replicate a0 1 + Multiset.replicate (2 * pa) 1) +
            (Multiset.replicate b0 2 + Multiset.replicate (2 * pb) 2) +
            (Multiset.replicate t0 t + Multiset.replicate (P * d - 2 * (pa + pb)) t) := by ac_rfl
      _ = Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c t := by
          rw [heq_a, heq_b, heq_c]

/-- Theorem `\label{thm:MPP}` (2): whenever $t \ge 3$ is not coprime to $2n + 1$ and $L$ is a
multiset of $n$ integers in $[1, n]$ with underlying set `L.toFinset = {1, 2, t}`, $L$ is realized
by a near $1$-factor of $K_{2n+1}$ if and only if `PasottiPellegriniDivisorCond n L` holds. -/
theorem pasottiPellegriniConjectureFor_of_one_two_not_coprime {n t : ℕ}
    (ht3 : 3 ≤ t) (hncop : ¬ Nat.Coprime t (2 * n + 1)) {L : Multiset ℕ}
    (hcard : L.card = n) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hsupp : L.toFinset = {1, 2, t}) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
        IsNearOneFactor F ∧ edgeLengths F = L) ↔
      PasottiPellegriniDivisorCond n L := by
  refine ⟨fun ⟨F, hF, hFL⟩ ↦ pasottiPellegriniDivisorCond_of_isNearOneFactor hF hFL,
    fun hcond ↦ ?_⟩
  let a := L.count 1
  let b := L.count 2
  let c := L.count t
  have ha : 1 ≤ a := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hsupp ▸ by simp))
  have hb : 1 ≤ b := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hsupp ▸ by simp))
  have hc : 1 ≤ c := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hsupp ▸ by simp))
  have htn : t ≤ n := (hL t (Multiset.mem_toFinset.mp (hsupp ▸ by simp))).2
  have ht1 : t ≠ 1 := by omega
  have ht2 : t ≠ 2 := by omega
  have hL_eq : L = Multiset.replicate a 1 + Multiset.replicate b 2 + Multiset.replicate c t := by
    ext x
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp [a, ht1]
    · by_cases hx2 : x = 2
      · subst hx2; simp [b, ht2]
      · by_cases hxt : x = t
        · rw [hxt]
          simp [c, ht1.symm, ht2.symm]
        · have hx_not : x ∉ L := fun hmem ↦ by
            have hm : x ∈ ({1, 2, t} : Finset ℕ) := hsupp ▸ Multiset.mem_toFinset.mpr hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> contradiction
          simp [Multiset.count_eq_zero.mpr hx_not, Ne.symm hx1, Ne.symm hx2, Ne.symm hxt]
  have hsum : a + b + c = n := by
    have hcard' := congrArg Multiset.card hL_eq
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard'
    omega
  rw [hL_eq] at hcond ⊢
  exact exists_isNearOneFactor_one_two_not_coprime ht3 htn ha hb hc hsum hncop hcond

end Papers.arxiv_2308_16553
