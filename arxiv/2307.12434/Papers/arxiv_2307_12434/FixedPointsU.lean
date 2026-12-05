module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12434.PermutationU

/-!
# Fixed Points of the Permutation U and the Padovan Recurrence

Characterization and enumeration of the fixed points $C^U(n)$ of the first composition permutation
$U : C(n) \to C(n)$, following Section 3 (Proposition 3.3 and Tables 4--5) of Brian Hopkins and
Aram Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`):

- **Shape characterization**: `IsUFixedShape` and `permU_eq_self_iff` prove that `permU n c = c`
  iff every odd-indexed block equals `1` and every even-indexed block is even.
- **Padovan bijection and recurrence**: `uFixedEquiv` establishes the explicit combinatorial
  bijection $C^U(n) \simeq C^U(n - 2) \oplus C^U(n - 3)$ for `4 ≤ n`, yielding
  `card_uFixedFinset_rec` and the initial counts `card_uFixedFinset_one`, `card_uFixedFinset_two`,
  and `card_uFixedFinset_three`.
- **Concrete checks**: verifies `#(uFixedFinset 10) = 5` from Table 4 together with positive and
  negative witnesses.

## Main declarations

- `Papers.arxiv_2307_12434.IsUFixedShape`,
  `Papers.arxiv_2307_12434.isUFixedShape_iff_evenPaddedPairs`,
  `Papers.arxiv_2307_12434.uFixedFinset`, `Papers.arxiv_2307_12434.permU_eq_self_iff`.
- `Papers.arxiv_2307_12434.uFixedEquiv`,
  `Papers.arxiv_2307_12434.blocks_uFixedEquiv_symm_inr`,
  `Papers.arxiv_2307_12434.card_uFixedFinset_rec`,
  `Papers.arxiv_2307_12434.card_uFixedFinset_one`,
  `Papers.arxiv_2307_12434.card_uFixedFinset_two`,
  `Papers.arxiv_2307_12434.card_uFixedFinset_three`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 3, Proposition 3.3 (, `main.tex:255-291`): `IsUFixedShape`,
  `uFixedFinset`, `permU_eq_self_iff`, `uFixedEquiv`, `blocks_uFixedEquiv_symm_inr`,
  `card_uFixedFinset_rec`, `card_uFixedFinset_one`, `card_uFixedFinset_two`,
  `card_uFixedFinset_three`.
- Section 3, Table 4 (, `main.tex:262-279`): `card_uFixedFinset_ten`,
  `exists_uFixed_ten`, `not_uFixed_three_two_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Shape characterization of $U$-fixed compositions -/

/-- A composition `c : Composition n` has the $U$-fixed shape when every odd-indexed block
`c.blocks[2 * i]` equals `1` and every even-indexed block `c.blocks[2 * i + 1]` is even. -/
def IsUFixedShape {n : ℕ} (c : Composition n) : Prop :=
  (∀ i (h : 2 * i < c.length), c.blocks[2 * i] = 1) ∧
    (∀ i (h : 2 * i + 1 < c.length), Even c.blocks[2 * i + 1])

theorem isUFixedShape_def {n : ℕ} (c : Composition n) :
    IsUFixedShape c ↔
      (∀ i (h : 2 * i < c.length), c.blocks[2 * i] = 1) ∧
        (∀ i (h : 2 * i + 1 < c.length), Even c.blocks[2 * i + 1]) := by rfl

private lemma isUFixedShape_list_iff_evenPairs {l : List ℕ} :
    ((∀ i (h : 2 * i < l.length), l[2 * i] = 1) ∧
        (∀ i (h : 2 * i + 1 < l.length), Even l[2 * i + 1])) ↔
      ∀ p ∈ evenPairs l, p.1 = 1 ∧ Even p.2 := by
  match l with
  | [] => simp
  | [a] =>
    simp only [List.length_singleton, evenPairs_singleton, List.mem_singleton, forall_eq,
      Even.zero]
    refine ⟨fun h ↦ by simpa using h.1 0 (by omega), fun ha ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ by omega⟩⟩
    obtain rfl : i = 0 := by omega
    simpa using ha
  | a :: b :: rest =>
    rw [evenPairs_cons_cons, List.forall_mem_cons, ← isUFixedShape_list_iff_evenPairs (l := rest)]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by simpa using h1 0 (by simp), by simpa using h2 0 (by simp)⟩,
      ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩,
      fun ⟨⟨ha, hb⟩, h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · simpa [Nat.mul_succ] using h1 (i + 1) (by simp; omega)
    · simpa [Nat.mul_succ] using h2 (i + 1) (by simp; omega)
    · cases i with
      | zero => simpa using ha
      | succ j => simpa [Nat.mul_succ] using h1 j (by simp at hi; omega)
    · cases i with
      | zero => simpa using hb
      | succ j => simpa [Nat.mul_succ] using h2 j (by simp at hi; omega)

/-- Characterization of `IsUFixedShape` via `evenPaddedPairs`: `c` has the $U$-fixed shape iff
every pair `p ∈ evenPaddedPairs c` satisfies `p.1 = 1` and `Even p.2`. -/
theorem isUFixedShape_iff_evenPaddedPairs {n : ℕ} {c : Composition n} :
    IsUFixedShape c ↔ ∀ p ∈ evenPaddedPairs c, p.1 = 1 ∧ Even p.2 := by
  rw [isUFixedShape_def, evenPaddedPairs_def]
  exact isUFixedShape_list_iff_evenPairs

/-- Decidability of `IsUFixedShape`. -/
instance instDecidablePredIsUFixedShape (n : ℕ) : DecidablePred (@IsUFixedShape n) :=
  fun c ↦ decidable_of_iff (∀ p ∈ evenPaddedPairs c, p.1 = 1 ∧ Even p.2)
    isUFixedShape_iff_evenPaddedPairs.symm

/-- The finite set $C^U(n)$ of compositions of `n` fixed by `permU n`. -/
def uFixedFinset (n : ℕ) : Finset (Composition n) :=
  {c : Composition n | permU n c = c}

theorem uFixedFinset_def (n : ℕ) :
    uFixedFinset n = ({c : Composition n | permU n c = c} : Finset (Composition n)) := by rfl

@[simp, grind =] theorem mem_uFixedFinset {n : ℕ} {c : Composition n} :
    c ∈ uFixedFinset n ↔ permU n c = c := by
  simp [uFixedFinset_def]

private lemma replicate_append_eq_cons_cons_iff {j ℓ a b : ℕ} {tail₁ tail₂ : List ℕ}
    (hb : 0 < b) (hjℓ : j + ℓ = a + b) (hpair : (j, ℓ) = permUPair (a, b)) :
    List.replicate j 1 ++ (ℓ :: tail₁) = a :: b :: tail₂ ↔
      a = 1 ∧ Even b ∧ tail₁ = tail₂ := by
  constructor
  · intro heq
    match j with
    | 0 =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
      omega
    | 1 =>
      simp only [List.replicate_one, List.singleton_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hℓb, rfl⟩
      refine ⟨rfl, ?_, rfl⟩
      have hnotlt : ¬b < 1 := by omega
      rw [permUPair_of_le (Nat.le_of_not_lt hnotlt)] at hpair
      have hℓ : ℓ = 2 * ((b - 1) / 2 + 1) := congrArg Prod.snd hpair
      rw [← hℓb, hℓ]
      exact ⟨(b - 1) / 2 + 1, by omega⟩
    | j' + 2 =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq2⟩
      rw [List.cons.injEq] at heq2
      rcases heq2 with ⟨rfl, _⟩
      rw [permUPair_of_le le_rfl] at hpair
      simp only [Nat.sub_self, Nat.zero_div, zero_add, mul_one, Nat.reduceAdd,
        Prod.mk.injEq] at hpair
      omega
  · rintro ⟨rfl, ⟨m, hm⟩, rfl⟩
    have hnotlt : ¬b < 1 := by omega
    rw [permUPair_of_le (Nat.le_of_not_lt hnotlt)] at hpair
    have hj_eq : j = 1 := by
      have := congrArg Prod.fst hpair
      omega
    have hℓ_eq : ℓ = b := by
      have := congrArg Prod.snd hpair
      omega
    subst hj_eq hℓ_eq
    simp

private lemma expandRuns_map_permUPair_eq_unpadPairs_iff {ps : List (ℕ × ℕ)}
    (hps : IsValidPairList ps) :
    expandRuns (ps.map permUPair) = unpadPairs ps ↔ ∀ p ∈ ps, p.1 = 1 ∧ Even p.2 := by
  match ps with
  | [] => simp
  | [(a, b)] =>
    rw [isValidPairList_singleton_iff] at hps
    dsimp at hps
    simp only [List.mem_singleton, forall_eq]
    by_cases hb : b = 0
    · subst hb
      rw [List.map_singleton, expandRuns_cons, expandRuns_nil, List.append_nil,
        unpadPairs_singleton_zero, permUPair_of_lt hps, expandRun_of_ne_zero (by omega)]
      simp only [mul_zero, zero_add, Nat.sub_zero]
      constructor
      · intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        exact ⟨by omega, Even.zero⟩
      · rintro ⟨rfl, _⟩
        simp
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      rw [List.map_singleton, expandRuns_cons, expandRuns_nil, List.append_nil,
        unpadPairs_singleton_of_ne_zero hb,
        expandRun_of_ne_zero (Nat.ne_of_gt (one_le_snd_permUPair (a, b)))]
      have hpair : ((permUPair (a, b)).1, (permUPair (a, b)).2) = permUPair (a, b) := rfl
      simpa using replicate_append_eq_cons_cons_iff (tail₁ := []) (tail₂ := []) hbpos
        (sum_permUPair hps) hpair
  | (a, b) :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    dsimp at hps
    rw [List.map_cons, expandRuns_cons, unpadPairs_cons_cons, List.forall_mem_cons,
      expandRun_of_ne_zero (Nat.ne_of_gt (one_le_snd_permUPair (a, b))), List.append_assoc,
      List.singleton_append]
    have hpair : ((permUPair (a, b)).1, (permUPair (a, b)).2) = permUPair (a, b) := rfl
    rw [replicate_append_eq_cons_cons_iff hps.2.1 (sum_permUPair hps.1) hpair,
      expandRuns_map_permUPair_eq_unpadPairs_iff hps.2.2]
    dsimp
    rw [and_assoc]

/-- A composition `c : Composition n` is fixed by `permU n` iff it has the $U$-fixed shape. -/
theorem permU_eq_self_iff {n : ℕ} {c : Composition n} : permU n c = c ↔ IsUFixedShape c := by
  rw [Composition.ext_iff, blocks_permU_apply, isUFixedShape_iff_evenPaddedPairs]
  conv_lhs => rhs; rw [← unpadPairs_evenPaddedPairs c]
  exact expandRuns_map_permUPair_eq_unpadPairs_iff (isValidPairList_evenPaddedPairs c)

/-! ### Explicit combinatorial bijection for the Padovan recurrence -/

private def IsUFixedPairs (ps : List (ℕ × ℕ)) : Prop :=
  IsValidPairList ps ∧ ∀ p ∈ ps, p.1 = 1 ∧ Even p.2

private lemma isUFixedPairs_singleton_iff (p : ℕ × ℕ) :
    IsUFixedPairs [p] ↔ p.1 = 1 ∧ Even p.2 := by
  simp only [IsUFixedPairs, isValidPairList_singleton_iff, List.mem_singleton, forall_eq]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hp.1 ▸ Nat.zero_lt_one, hp⟩⟩

private lemma isUFixedPairs_cons_iff (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsUFixedPairs (p :: rest) ↔
      p.1 = 1 ∧ Even p.2 ∧ (rest = [] ∨ 0 < p.2) ∧ IsUFixedPairs rest := by
  simp only [IsUFixedPairs, isValidPairList_cons_iff, List.forall_mem_cons]
  exact ⟨fun ⟨⟨_, hp2, hvalid⟩, hp1, hrest⟩ ↦ ⟨hp1.1, hp1.2, hp2, hvalid, hrest⟩,
    fun ⟨hp1, hpe, hp2, hvalid, hrest⟩ ↦ ⟨⟨hp1 ▸ Nat.zero_lt_one, hp2, hvalid⟩, ⟨hp1, hpe⟩, hrest⟩⟩

private def insertOneTwo : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, 2)]
  | [p] => if p.2 = 0 then [(1, 2), p] else [p, (1, 2)]
  | p :: q :: rest => p :: insertOneTwo (q :: rest)

private def incLastSnd : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [p] => [(p.1, p.2 + 2)]
  | [p, q] => if q.2 = 0 then [(p.1, p.2 + 2), q] else [p, (q.1, q.2 + 2)]
  | p :: q :: r :: rest => p :: incLastSnd (q :: r :: rest)

private def splitUFixedPairs : List (ℕ × ℕ) → List (ℕ × ℕ) ⊕ List (ℕ × ℕ)
  | [] => Sum.inl []
  | [p] => Sum.inl [(p.1, p.2 - 2)]
  | [p, q] =>
    if q.2 = 0 then
      if p.2 = 2 then Sum.inr [q] else Sum.inl [(p.1, p.2 - 2), q]
    else
      if q.2 = 2 then Sum.inr [p] else Sum.inl [p, (q.1, q.2 - 2)]
  | p :: q :: r :: rest =>
    match splitUFixedPairs (q :: r :: rest) with
    | Sum.inl tail => Sum.inl (p :: tail)
    | Sum.inr tail => Sum.inr (p :: tail)

private lemma insertOneTwo_ne_nil (ps : List (ℕ × ℕ)) : insertOneTwo ps ≠ [] := by
  cases ps with
  | nil => simp [insertOneTwo]
  | cons p rest =>
    cases rest with
    | nil => by_cases hp : p.2 = 0 <;> simp [insertOneTwo, hp]
    | cons q tail => simp [insertOneTwo]

private lemma length_insertOneTwo {ps : List (ℕ × ℕ)} (hne : ps ≠ []) :
    (insertOneTwo ps).length = ps.length + 1 := by
  match ps with
  | [] => contradiction
  | [p] => by_cases hp : p.2 = 0 <;> simp [insertOneTwo, hp]
  | p :: q :: rest =>
    rw [insertOneTwo, List.length_cons, length_insertOneTwo (by simp)]
    simp only [List.length_cons]

private lemma insertOneTwo_cons_of_ne_nil (p : ℕ × ℕ) {tail : List (ℕ × ℕ)} (htail : tail ≠ []) :
    insertOneTwo (p :: tail) = p :: insertOneTwo tail := by
  cases tail with | nil => contradiction | cons q rest => rfl

private lemma length_incLastSnd (ps : List (ℕ × ℕ)) : (incLastSnd ps).length = ps.length := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | [_, q] => by_cases hq : q.2 = 0 <;> simp [incLastSnd, hq]
  | _ :: q :: r :: rest =>
    simp only [incLastSnd, List.length_cons, length_incLastSnd (q :: r :: rest)]

private lemma incLastSnd_cons_of_ne_nil_ne_zero (p : ℕ × ℕ) {tail : List (ℕ × ℕ)}
    (htail : tail ≠ []) (hns : ∀ a, tail ≠ [(a, 0)]) :
    incLastSnd (p :: tail) = p :: incLastSnd tail := by
  match tail with
  | [] => contradiction
  | [q] =>
    have hq2 : q.2 ≠ 0 := fun h ↦ hns q.1 (congrArg (fun x ↦ [x]) (Prod.ext rfl h))
    rw [incLastSnd, incLastSnd]
    simp only [hq2, ↓reduceIte]
  | q :: r :: rest => rfl

private lemma four_le_sum_of_isUFixedPairs_length_ge_two {p q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hps : IsUFixedPairs (p :: q :: rest)) :
    4 ≤ ((p :: q :: rest).map fun x ↦ x.1 + x.2).sum := by
  rw [isUFixedPairs_cons_iff] at hps
  rcases hps with ⟨hp1, ⟨m, hm⟩, hpos, htail⟩
  have hp2 : 0 < p.2 := hpos.elim (fun h ↦ by simp at h) id
  rw [isUFixedPairs_cons_iff] at htail
  simp only [List.map_cons, List.sum_cons]
  omega

private lemma isUFixedPairs_insertOneTwo {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hne : ps ≠ []) : IsUFixedPairs (insertOneTwo ps) := by
  match ps with
  | [] => contradiction
  | [p] =>
    rw [isUFixedPairs_singleton_iff] at hps
    by_cases hp0 : p.2 = 0
    · simp only [insertOneTwo, hp0, ↓reduceIte]
      rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
      exact ⟨rfl, ⟨1, rfl⟩, Or.inr (by omega), hps⟩
    · simp only [insertOneTwo, hp0, ↓reduceIte]
      rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
      exact ⟨hps.1, hps.2, Or.inr (Nat.pos_of_ne_zero hp0), rfl, ⟨1, rfl⟩⟩
  | p :: q :: rest =>
    rw [isUFixedPairs_cons_iff] at hps
    rw [insertOneTwo, isUFixedPairs_cons_iff]
    exact ⟨hps.1, hps.2.1, Or.inr (hps.2.2.1.elim (fun h ↦ by simp at h) id),
      isUFixedPairs_insertOneTwo hps.2.2.2 (by simp)⟩

private lemma sum_insertOneTwo {ps : List (ℕ × ℕ)} (hne : ps ≠ []) :
    ((insertOneTwo ps).map fun p ↦ p.1 + p.2).sum = (ps.map fun p ↦ p.1 + p.2).sum + 3 := by
  match ps with
  | [] => contradiction
  | [p] =>
    by_cases hp : p.2 = 0
    · simp [insertOneTwo, hp]; omega
    · simp [insertOneTwo, hp]
  | p :: q :: rest =>
    rw [insertOneTwo, List.map_cons, List.sum_cons, sum_insertOneTwo (by simp)]
    simp; omega

private lemma splitUFixedPairs_insertOneTwo {ps : List (ℕ × ℕ)} (hne : ps ≠ []) :
    splitUFixedPairs (insertOneTwo ps) = Sum.inr ps := by
  match ps with
  | [] => contradiction
  | [p] => by_cases hp : p.2 = 0 <;> simp [insertOneTwo, hp, splitUFixedPairs]
  | p :: q :: rest =>
    have hlen : 2 ≤ (insertOneTwo (q :: rest)).length := by
      rw [length_insertOneTwo (by simp)]; simp
    cases hres : insertOneTwo (q :: rest) with
    | nil => simp [hres] at hlen
    | cons s ss =>
      cases ss with
      | nil => simp [hres] at hlen
      | cons t ts =>
        rw [insertOneTwo, hres, splitUFixedPairs, ← hres,
          splitUFixedPairs_insertOneTwo (ps := q :: rest) (by simp)]

private lemma isUFixedPairs_incLastSnd {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hne : ps ≠ []) (hns : ∀ a, ps ≠ [(a, 0)]) : IsUFixedPairs (incLastSnd ps) := by
  match ps with
  | [] => contradiction
  | [p] =>
    rw [isUFixedPairs_singleton_iff] at hps
    rcases hps.2 with ⟨m, hm⟩
    rw [incLastSnd, isUFixedPairs_singleton_iff]
    exact ⟨hps.1, ⟨m + 1, by omega⟩⟩
  | [p, q] =>
    rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff] at hps
    rcases hps with ⟨hp1, ⟨mp, hmp⟩, hp2, hq1, ⟨mq, hmq⟩⟩
    have hp_pos : 0 < p.2 := hp2.elim (fun h ↦ by simp at h) id
    by_cases hq0 : q.2 = 0
    · simp only [incLastSnd, hq0, ↓reduceIte]
      rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
      exact ⟨hp1, ⟨mp + 1, by omega⟩, Or.inr (by omega), hq1, ⟨mq, hmq⟩⟩
    · simp only [incLastSnd, hq0, ↓reduceIte]
      rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
      exact ⟨hp1, ⟨mp, hmp⟩, Or.inr hp_pos, hq1, ⟨mq + 1, by omega⟩⟩
  | p :: q :: r :: rest =>
    rw [isUFixedPairs_cons_iff] at hps
    have hp_pos : 0 < p.2 := hps.2.2.1.elim (fun h ↦ by simp at h) id
    have ih := isUFixedPairs_incLastSnd hps.2.2.2 (by simp) (by simp)
    rw [incLastSnd, isUFixedPairs_cons_iff]
    exact ⟨hps.1, hps.2.1, Or.inr hp_pos, ih⟩

private lemma sum_incLastSnd {ps : List (ℕ × ℕ)} (hne : ps ≠ []) :
    ((incLastSnd ps).map fun p ↦ p.1 + p.2).sum = (ps.map fun p ↦ p.1 + p.2).sum + 2 := by
  match ps with
  | [] => contradiction
  | [p] => simp [incLastSnd]; omega
  | [p, q] => by_cases hq : q.2 = 0 <;> simp [incLastSnd, hq] <;> omega
  | p :: q :: r :: rest =>
    rw [incLastSnd, List.map_cons, List.sum_cons, sum_incLastSnd (ps := q :: r :: rest) (by simp)]
    simp; omega

private lemma splitUFixedPairs_incLastSnd {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hne : ps ≠ []) (hns : ∀ a, ps ≠ [(a, 0)]) :
    splitUFixedPairs (incLastSnd ps) = Sum.inl ps := by
  match ps with
  | [] => contradiction
  | [p] =>
    rcases p with ⟨pa, pb⟩
    have hpb : pb ≠ 0 := fun h ↦ hns pa (congrArg (fun x ↦ [x]) (Prod.ext rfl h))
    simp [incLastSnd, splitUFixedPairs]
  | [p, q] =>
    rw [isUFixedPairs_cons_iff] at hps
    have hp2 : p.2 ≠ 0 := Nat.ne_of_gt (hps.2.2.1.elim (fun h ↦ by simp at h) id)
    by_cases hq0 : q.2 = 0
    · simp [incLastSnd, hq0, splitUFixedPairs, hp2]
    · simp [incLastSnd, hq0, splitUFixedPairs]
  | p :: q :: r :: rest =>
    have hlen : 2 ≤ (incLastSnd (q :: r :: rest)).length := by
      rw [length_incLastSnd]; simp
    cases hres : incLastSnd (q :: r :: rest) with
    | nil => simp [hres] at hlen
    | cons s ss =>
      cases ss with
      | nil => simp [hres] at hlen
      | cons t ts =>
        rw [isUFixedPairs_cons_iff] at hps
        rw [incLastSnd, hres, splitUFixedPairs, ← hres,
          splitUFixedPairs_incLastSnd hps.2.2.2 (by simp) (by simp)]

private lemma splitUFixedPairs_spec {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hsum : 4 ≤ (ps.map fun p ↦ p.1 + p.2).sum) :
    match splitUFixedPairs ps with
    | Sum.inl qs =>
        IsUFixedPairs qs ∧ (qs.map fun p ↦ p.1 + p.2).sum + 2 = (ps.map fun p ↦ p.1 + p.2).sum ∧
          incLastSnd qs = ps
    | Sum.inr qs =>
        IsUFixedPairs qs ∧ (qs.map fun p ↦ p.1 + p.2).sum + 3 = (ps.map fun p ↦ p.1 + p.2).sum ∧
          insertOneTwo qs = ps := by
  match ps with
  | [] => simp at hsum
  | [p] =>
    rw [isUFixedPairs_singleton_iff] at hps
    rcases hps.2 with ⟨m, hm⟩
    simp only [List.map_singleton, List.sum_singleton] at hsum
    rw [splitUFixedPairs]
    refine ⟨?_, ?_, ?_⟩
    · rw [isUFixedPairs_singleton_iff]; exact ⟨hps.1, ⟨m - 1, by omega⟩⟩
    · simp; omega
    · simp only [incLastSnd, List.cons.injEq, and_true]; ext <;> omega
  | [p, q] =>
    rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff] at hps
    rcases hps with ⟨hp1, ⟨mp, hmp⟩, hp2, hq1, ⟨mq, hmq⟩⟩
    have hp_pos : 0 < p.2 := hp2.elim (fun h ↦ by simp at h) id
    rw [splitUFixedPairs]
    by_cases hq0 : q.2 = 0
    · simp only [hq0, ↓reduceIte]
      by_cases hp2eq : p.2 = 2
      · simp only [hp2eq, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [isUFixedPairs_singleton_iff]; exact ⟨hq1, ⟨mq, hmq⟩⟩
        · simp; omega
        · simp only [insertOneTwo, hq0, ↓reduceIte, List.cons.injEq, and_true]
          ext <;> dsimp <;> omega
      · simp only [hp2eq, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
          exact ⟨hp1, ⟨mp - 1, by omega⟩, Or.inr (by omega), hq1, ⟨mq, hmq⟩⟩
        · simp; omega
        · simp only [incLastSnd, hq0, ↓reduceIte, List.cons.injEq, and_true]
          ext <;> omega
    · simp only [hq0, ↓reduceIte]
      by_cases hq2eq : q.2 = 2
      · simp only [hq2eq, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [isUFixedPairs_singleton_iff]; exact ⟨hp1, ⟨mp, hmp⟩⟩
        · simp; omega
        · have hp_ne : p.2 ≠ 0 := Nat.ne_of_gt hp_pos
          simp only [insertOneTwo, hp_ne, ↓reduceIte, List.cons.injEq, true_and, and_true]
          ext <;> dsimp <;> omega
      · simp only [hq2eq, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [isUFixedPairs_cons_iff, isUFixedPairs_singleton_iff]
          exact ⟨hp1, ⟨mp, hmp⟩, Or.inr hp_pos, hq1, ⟨mq - 1, by omega⟩⟩
        · simp; omega
        · have hq_sub : q.2 - 2 ≠ 0 := by omega
          simp only [incLastSnd, hq_sub, ↓reduceIte, List.cons.injEq, true_and, and_true]
          ext <;> omega
  | p :: q :: r :: rest =>
    rw [isUFixedPairs_cons_iff] at hps
    have hp_pos : 0 < p.2 := hps.2.2.1.elim (fun h ↦ by simp at h) id
    have hsum_sub := four_le_sum_of_isUFixedPairs_length_ge_two hps.2.2.2
    have ih := splitUFixedPairs_spec hps.2.2.2 hsum_sub
    rw [splitUFixedPairs]
    cases hres : splitUFixedPairs (q :: r :: rest) with
    | inl tail =>
      rw [hres] at ih
      rcases ih with ⟨htail, htsum, hteq⟩
      have hne : tail ≠ [] := by
        rintro rfl
        simp only [List.map_nil, List.sum_nil, zero_add] at htsum
        omega
      have hns : ∀ a, tail ≠ [(a, 0)] := by
        intro a h; subst h
        have ha := (isUFixedPairs_singleton_iff (a, 0)).mp htail
        simp only [List.map_singleton, List.sum_singleton] at htsum
        have ha1 : a = 1 := ha.1
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [isUFixedPairs_cons_iff]; exact ⟨hps.1, hps.2.1, Or.inr hp_pos, htail⟩
      · simp only [List.map_cons, List.sum_cons] at htsum ⊢; omega
      · rw [incLastSnd_cons_of_ne_nil_ne_zero p hne hns, hteq]
    | inr tail =>
      rw [hres] at ih
      rcases ih with ⟨htail, htsum, hteq⟩
      have hne : tail ≠ [] := by
        rintro rfl
        simp only [List.map_nil, List.sum_nil, zero_add] at htsum
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [isUFixedPairs_cons_iff]; exact ⟨hps.1, hps.2.1, Or.inr hp_pos, htail⟩
      · simp only [List.map_cons, List.sum_cons] at htsum ⊢; omega
      · rw [insertOneTwo_cons_of_ne_nil p hne, hteq]

private lemma isUFixedPairs_of_permU_eq_self {n : ℕ} {c : Composition n}
    (hc : permU n c = c) : IsUFixedPairs (evenPaddedPairs c) :=
  ⟨isValidPairList_evenPaddedPairs c,
    isUFixedShape_iff_evenPaddedPairs.mp (permU_eq_self_iff.mp hc)⟩

private lemma permU_ofValidPairList_eq_self {n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : IsUFixedPairs ps) (hsum : (ps.map fun p ↦ p.1 + p.2).sum = n) :
    permU n (ofValidPairList ps hps.1 hsum) = ofValidPairList ps hps.1 hsum := by
  rw [permU_eq_self_iff, isUFixedShape_iff_evenPaddedPairs, evenPaddedPairs_ofValidPairList]
  exact hps.2

private lemma ne_singleton_zero_of_isUFixedPairs {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hsum : 2 ≤ (ps.map fun p ↦ p.1 + p.2).sum) (a : ℕ) : ps ≠ [(a, 0)] := by
  intro h; subst h
  have ha : a = 1 := ((isUFixedPairs_singleton_iff (a, 0)).mp hps).1
  simp only [List.map_singleton, List.sum_singleton, ha] at hsum
  omega

private def uFixedForward {n : ℕ} (hn : 4 ≤ n)
    (c : {c : Composition n // permU n c = c}) :
    {c : Composition (n - 2) // permU (n - 2) c = c} ⊕
      {c : Composition (n - 3) // permU (n - 3) c = c} :=
  have hps : IsUFixedPairs (evenPaddedPairs c.1) := isUFixedPairs_of_permU_eq_self c.2
  have hsum : 4 ≤ ((evenPaddedPairs c.1).map fun p ↦ p.1 + p.2).sum := by
    rw [sum_evenPaddedPairs c.1]; exact hn
  match hres : splitUFixedPairs (evenPaddedPairs c.1) with
  | Sum.inl qs =>
    have hspec : IsUFixedPairs qs ∧ (qs.map fun p ↦ p.1 + p.2).sum + 2 =
        ((evenPaddedPairs c.1).map fun p ↦ p.1 + p.2).sum ∧
        incLastSnd qs = evenPaddedPairs c.1 := by
      have := splitUFixedPairs_spec hps hsum; rwa [hres] at this
    have hqsum : (qs.map fun p ↦ p.1 + p.2).sum = n - 2 := by
      have := sum_evenPaddedPairs c.1; omega
    Sum.inl ⟨ofValidPairList qs hspec.1.1 hqsum, permU_ofValidPairList_eq_self hspec.1 hqsum⟩
  | Sum.inr qs =>
    have hspec : IsUFixedPairs qs ∧ (qs.map fun p ↦ p.1 + p.2).sum + 3 =
        ((evenPaddedPairs c.1).map fun p ↦ p.1 + p.2).sum ∧
        insertOneTwo qs = evenPaddedPairs c.1 := by
      have := splitUFixedPairs_spec hps hsum; rwa [hres] at this
    have hqsum : (qs.map fun p ↦ p.1 + p.2).sum = n - 3 := by
      have := sum_evenPaddedPairs c.1; omega
    Sum.inr ⟨ofValidPairList qs hspec.1.1 hqsum, permU_ofValidPairList_eq_self hspec.1 hqsum⟩

private def uFixedBackward {n : ℕ} (hn : 4 ≤ n)
    (x : {c : Composition (n - 2) // permU (n - 2) c = c} ⊕
      {c : Composition (n - 3) // permU (n - 3) c = c}) :
    {c : Composition n // permU n c = c} :=
  match x with
  | Sum.inl d =>
    have hd : IsUFixedPairs (evenPaddedPairs d.1) := isUFixedPairs_of_permU_eq_self d.2
    have hne : evenPaddedPairs d.1 ≠ [] := evenPaddedPairs_ne_nil_of_pos (by omega)
    have hns : ∀ a, evenPaddedPairs d.1 ≠ [(a, 0)] :=
      ne_singleton_zero_of_isUFixedPairs hd (by rw [sum_evenPaddedPairs d.1]; omega)
    have hps := isUFixedPairs_incLastSnd hd hne hns
    have hsum : ((incLastSnd (evenPaddedPairs d.1)).map fun p ↦ p.1 + p.2).sum = n := by
      rw [sum_incLastSnd hne, sum_evenPaddedPairs d.1]; omega
    ⟨ofValidPairList (incLastSnd (evenPaddedPairs d.1)) hps.1 hsum,
      permU_ofValidPairList_eq_self hps hsum⟩
  | Sum.inr d =>
    have hd : IsUFixedPairs (evenPaddedPairs d.1) := isUFixedPairs_of_permU_eq_self d.2
    have hne : evenPaddedPairs d.1 ≠ [] := evenPaddedPairs_ne_nil_of_pos (by omega)
    have hps := isUFixedPairs_insertOneTwo hd hne
    have hsum : ((insertOneTwo (evenPaddedPairs d.1)).map fun p ↦ p.1 + p.2).sum = n := by
      rw [sum_insertOneTwo hne, sum_evenPaddedPairs d.1]; omega
    ⟨ofValidPairList (insertOneTwo (evenPaddedPairs d.1)) hps.1 hsum,
      permU_ofValidPairList_eq_self hps hsum⟩

/-- Explicit combinatorial bijection $C^U(n) \simeq C^U(n - 2) \oplus C^U(n - 3)$ for `4 ≤ n`. -/
def uFixedEquiv {n : ℕ} (hn : 4 ≤ n) :
    {c : Composition n // permU n c = c} ≃
      {c : Composition (n - 2) // permU (n - 2) c = c} ⊕
        {c : Composition (n - 3) // permU (n - 3) c = c} where
  toFun := uFixedForward hn
  invFun := uFixedBackward hn
  left_inv c := by
    rcases c with ⟨c, hc⟩
    dsimp [uFixedForward]
    have hps := isUFixedPairs_of_permU_eq_self hc
    have hsum : 4 ≤ ((evenPaddedPairs c).map fun p ↦ p.1 + p.2).sum := by
      rw [sum_evenPaddedPairs c]; exact hn
    split <;>
    · rename_i qs hqs
      have hspec := splitUFixedPairs_spec hps hsum
      rw [hqs] at hspec
      dsimp only at hspec
      ext1; dsimp [uFixedBackward]; apply evenPaddedPairs_injective
      rw [evenPaddedPairs_ofValidPairList, evenPaddedPairs_ofValidPairList, hspec.2.2]
  right_inv x := by
    rcases x with ⟨d, hd⟩ | ⟨d, hd⟩ <;> dsimp [uFixedBackward, uFixedForward]
    · have hdp := isUFixedPairs_of_permU_eq_self hd
      have hne : evenPaddedPairs d ≠ [] := evenPaddedPairs_ne_nil_of_pos (by omega)
      have hns := ne_singleton_zero_of_isUFixedPairs hdp (by rw [sum_evenPaddedPairs d]; omega)
      have hsplit := splitUFixedPairs_incLastSnd hdp hne hns
      split
      · rename_i qs hqs
        rw [evenPaddedPairs_ofValidPairList, hsplit] at hqs; cases hqs
        congr 1; ext1; apply evenPaddedPairs_injective; rw [evenPaddedPairs_ofValidPairList]
      · rename_i qs hqs
        rw [evenPaddedPairs_ofValidPairList, hsplit] at hqs; cases hqs
    · have hne : evenPaddedPairs d ≠ [] := evenPaddedPairs_ne_nil_of_pos (by omega)
      have hsplit := splitUFixedPairs_insertOneTwo hne
      split
      · rename_i qs hqs
        rw [evenPaddedPairs_ofValidPairList, hsplit] at hqs; cases hqs
      · rename_i qs hqs
        rw [evenPaddedPairs_ofValidPairList, hsplit] at hqs; cases hqs
        congr 1; ext1; apply evenPaddedPairs_injective; rw [evenPaddedPairs_ofValidPairList]

private lemma unpadPairs_insertOneTwo_of_forall_ne_zero {ps : List (ℕ × ℕ)} (hne : ps ≠ [])
    (hpos : ∀ p ∈ ps, p.2 ≠ 0) :
    unpadPairs (insertOneTwo ps) = unpadPairs ps ++ [1, 2] := by
  match ps with
  | [] => contradiction
  | [p] =>
    have hp2 : p.2 ≠ 0 := hpos p (by simp)
    simp only [insertOneTwo, hp2, ↓reduceIte, unpadPairs_cons_cons,
      unpadPairs_singleton_of_ne_zero (p := (1, 2)) (by omega)]
    rw [unpadPairs_singleton_of_ne_zero hp2]; rfl
  | p :: q :: rest =>
    rw [insertOneTwo, unpadPairs_cons_cons, unpadPairs_cons,
      unpadPairs_insertOneTwo_of_forall_ne_zero (by simp) fun x hx ↦ hpos x (by simp [hx])]
    simp [insertOneTwo_ne_nil]

private lemma unpadPairs_insertOneTwo_of_exists_zero {ps : List (ℕ × ℕ)} (hps : IsUFixedPairs ps)
    (hz : ∃ p ∈ ps, p.2 = 0) :
    unpadPairs (insertOneTwo ps) = unpadPairs ps ++ [2, 1] := by
  match ps with
  | [] => simp at hz
  | [p] =>
    rcases hz with ⟨z, hzmem, hz0⟩
    rw [List.mem_singleton] at hzmem
    rcases p with ⟨pa, pb⟩
    have hp1 : pa = 1 := ((isUFixedPairs_singleton_iff (pa, pb)).mp hps).1
    have hzb : pb = 0 := by cases hzmem; exact hz0
    subst hp1 hzb; simp [insertOneTwo]
  | p :: q :: rest =>
    rw [isUFixedPairs_cons_iff] at hps
    have hp2 : p.2 ≠ 0 := Nat.ne_of_gt (hps.2.2.1.elim (fun h ↦ by simp at h) id)
    rcases hz with ⟨z, hzmem, hz0⟩
    rw [List.mem_cons] at hzmem
    have hz_tail : ∃ z ∈ q :: rest, z.2 = 0 :=
      hzmem.elim (fun h ↦ absurd (h ▸ hz0) hp2) (fun h ↦ ⟨z, h, hz0⟩)
    rw [insertOneTwo, unpadPairs_cons_cons, unpadPairs_cons,
      unpadPairs_insertOneTwo_of_exists_zero hps.2.2.2 hz_tail]
    simp [insertOneTwo_ne_nil]

/-- Action of `(uFixedEquiv hn).symm` on `Sum.inr d` in terms of `d.1.blocks`: appends `[1, 2]`
when `d.1.length` is even and `[2, 1]` when `d.1.length` is odd. -/
theorem blocks_uFixedEquiv_symm_inr {n : ℕ} (hn : 4 ≤ n)
    (d : {c : Composition (n - 3) // permU (n - 3) c = c}) :
    ((uFixedEquiv hn).symm (Sum.inr d) : Composition n).blocks =
      if Even d.1.length then d.1.blocks ++ [1, 2] else d.1.blocks ++ [2, 1] := by
  dsimp [uFixedEquiv, uFixedBackward]
  rw [blocks_ofValidPairList]
  by_cases heven : Even d.1.length
  · simp only [heven, ↓reduceIte]
    rw [unpadPairs_insertOneTwo_of_forall_ne_zero (evenPaddedPairs_ne_nil_of_pos (by omega))
        (even_length_iff_evenPaddedPairs.mp heven), unpadPairs_evenPaddedPairs]
  · simp only [heven, ↓reduceIte]
    rw [unpadPairs_insertOneTwo_of_exists_zero (isUFixedPairs_of_permU_eq_self d.2)
        (odd_length_iff_evenPaddedPairs.mp (Nat.not_even_iff_odd.mp heven)),
      unpadPairs_evenPaddedPairs]

/-- Padovan recurrence for the number of $U$-fixed compositions:
`#(uFixedFinset n) = #(uFixedFinset (n - 2)) + #(uFixedFinset (n - 3))` for `4 ≤ n`. -/
theorem card_uFixedFinset_rec {n : ℕ} (hn : 4 ≤ n) :
    #(uFixedFinset n) = #(uFixedFinset (n - 2)) + #(uFixedFinset (n - 3)) := by
  have hcard : ∀ m, #(uFixedFinset m) = Fintype.card {c : Composition m // permU m c = c} := by
    intro m
    rw [← Fintype.card_coe (uFixedFinset m)]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ mem_uFixedFinset)
  rw [hcard n, hcard (n - 2), hcard (n - 3), ← Fintype.card_sum]
  exact Fintype.card_congr (uFixedEquiv hn)

private lemma evenPaddedPairs_singleton_of_uFixed_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    {c : Composition n} (hc : permU n c = c) :
    ∃ p, evenPaddedPairs c = [p] ∧ p.1 = 1 ∧ Even p.2 := by
  have hup := isUFixedPairs_of_permU_eq_self hc
  have hne := evenPaddedPairs_ne_nil_of_pos (c := c) hn1
  have hsum := sum_evenPaddedPairs c
  cases h : evenPaddedPairs c with
  | nil => exact absurd h hne
  | cons p rest =>
    cases rest with
    | nil =>
      rw [h] at hup
      have hp := (isUFixedPairs_singleton_iff p).mp hup
      exact ⟨p, rfl, hp.1, hp.2⟩
    | cons q tail =>
      rw [h] at hup hsum
      have h4 := four_le_sum_of_isUFixedPairs_length_ge_two hup
      omega

/-- Initial value $c^U(1) = 1$. -/
theorem card_uFixedFinset_one : #(uFixedFinset 1) = 1 := by
  have hset : uFixedFinset 1 = {ones 1} := by
    ext c
    simp only [mem_uFixedFinset, permU_eq_self_iff, Finset.mem_singleton]
    constructor
    · intro _
      ext1
      have hlen : c.blocks.length = 1 :=
        Nat.le_antisymm c.length_le (c.length_pos_of_pos Nat.zero_lt_one)
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      have hsum := c.blocks_sum
      rw [ha, List.sum_singleton] at hsum
      subst hsum; simp [ha]
    · rintro rfl
      rw [isUFixedShape_def]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [ones_length] at hi
        obtain rfl : i = 0 := by omega
        simp
      · simp only [ones_length] at hi; omega
  rw [hset, Finset.card_singleton]

/-- Initial value $c^U(2) = 0$. -/
theorem card_uFixedFinset_two : #(uFixedFinset 2) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨p, hp, h1, ⟨m, hm⟩⟩ :=
    evenPaddedPairs_singleton_of_uFixed_le_three (by omega) (by omega) (mem_uFixedFinset.mp hc)
  have hsum := sum_evenPaddedPairs c
  rw [hp] at hsum; simp at hsum; omega

/-- Initial value $c^U(3) = 1$. -/
theorem card_uFixedFinset_three : #(uFixedFinset 3) = 1 := by
  have hvp3 : IsValidPairList [(1, 2)] := by rw [isValidPairList_singleton_iff]; omega
  have hsum3 : ([(1, 2)].map fun p ↦ p.1 + p.2).sum = 3 := by simp
  have hset : uFixedFinset 3 = {ofValidPairList [(1, 2)] hvp3 hsum3} := by
    ext c
    simp only [mem_uFixedFinset, Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨p, hp, h1, _⟩ :=
        evenPaddedPairs_singleton_of_uFixed_le_three (by omega) (by omega) hc
      have hsum := sum_evenPaddedPairs c
      rw [hp] at hsum; simp at hsum
      apply evenPaddedPairs_injective
      rw [hp, evenPaddedPairs_ofValidPairList]
      simp only [List.cons.injEq, and_true]; ext <;> omega
    · rintro rfl
      rw [permU_eq_self_iff, isUFixedShape_iff_evenPaddedPairs, evenPaddedPairs_ofValidPairList]
      simp only [List.mem_singleton, forall_eq]; exact ⟨trivial, ⟨1, rfl⟩⟩
  rw [hset, Finset.card_singleton]

/-! ### Table 4 benchmarks -/

/-- Table 4 benchmark: there are `5` compositions of `10` fixed by `permU 10`. -/
theorem card_uFixedFinset_ten : #(uFixedFinset 10) = 5 := by
  have h4 : #(uFixedFinset 4) = 1 := by
    rw [card_uFixedFinset_rec (by omega), card_uFixedFinset_two, card_uFixedFinset_one]
  have h5 : #(uFixedFinset 5) = 1 := by
    rw [card_uFixedFinset_rec (by omega), card_uFixedFinset_three, card_uFixedFinset_two]
  have h6 : #(uFixedFinset 6) = 2 := by
    rw [card_uFixedFinset_rec (by omega), h4, card_uFixedFinset_three]
  have h7 : #(uFixedFinset 7) = 2 := by
    rw [card_uFixedFinset_rec (by omega), h5, h4]
  have h8 : #(uFixedFinset 8) = 3 := by
    rw [card_uFixedFinset_rec (by omega), h6, h5]
  rw [card_uFixedFinset_rec (by omega), h8, h7]

/-- Non-vacuity witness for Table 4: `[1, 4, 1, 4]` is fixed by `permU 10`. -/
theorem exists_uFixed_ten :
    ∃ c : Composition 10, c.blocks = [1, 4, 1, 4] ∧ permU 10 c = c := by
  refine ⟨⟨[1, 4, 1, 4], by decide, by decide⟩, rfl, ?_⟩
  rw [permU_eq_self_iff, isUFixedShape_iff_evenPaddedPairs, evenPaddedPairs_def]
  simp only [evenPairs_cons_cons, evenPairs_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl) <;> exact ⟨rfl, ⟨2, rfl⟩⟩

/-- Negative Table 4 check: `[2, 1]` is a composition of `3` not fixed by `permU 3`. -/
theorem not_uFixed_three_two_one :
    ∃ c : Composition 3, c.blocks = [2, 1] ∧ permU 3 c ≠ c := by
  refine ⟨⟨[2, 1], by decide, by decide⟩, rfl, ?_⟩
  rw [ne_eq, permU_eq_self_iff, isUFixedShape_iff_evenPaddedPairs, evenPaddedPairs_def]
  simp

end Papers.arxiv_2307_12434
