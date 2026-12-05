module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08391.Defs

/-!
# Numerical Semigroup Partitions by Genus

This module formalizes Section 3 (`sec:genus`) of `main.tex`,
computing `PG n g` (partitions of `n` corresponding to numerical semigroups of genus `g`) in terms
of `partCount`, `bCount`, and `pBar`.

## Main declarations

- `Papers.arxiv_2302_08391.pg_eq_partCount`: `PG n g = partCount (n - g)` for `0 < n`,
  `2 * n ≤ 3 * g`, and `g ≤ n`.
- `Papers.arxiv_2302_08391.pg_three_mul_sub_one`, `pg_three_mul_sub_two`,
  `pg_three_mul_sub_three`: evaluations of `PG (3 * n - i) (2 * n - i)` for `n ≥ 3`, `i ∈ {1,2,3}`.
- `Papers.arxiv_2302_08391.bCount_eq_partCount_sub_four`: `bCount n = partCount (n + 2) - 4`
  (`4 ≤ n`).
- `Papers.arxiv_2302_08391.pg_three_mul_add_two_sub`, `pg_three_mul_add_two_sub_eq_partCount`:
  repaired `PG (3 * n + 2 - k) (2 * n - k) = bCount n - k = partCount (n + 2) - 4 - k` (`4 ≤ n`,
  `k ≤ 2`).
- `Papers.arxiv_2302_08391.pg_recurrence`, `Papers.arxiv_2302_08391.pg_recurrence_add`:
  `PG (3 * n + 2 - j) (2 * n - j) - PG (3 * (n - 1) + 2 - j) (2 * (n - 1) - j) = pBar (n + 2)`
  for `j + 5 ≤ n`.
- `Papers.arxiv_2302_08391.erratum_thm3_counterexample`,
  `Papers.arxiv_2302_08391.erratum_cor4_counterexample`: counterexamples at `n = 4, k = 0`
  documenting the discrepancies in Theorem `GenusBoxedPartitions` and its corollary.

## Source correspondence

- `main.tex` (`sec:genus`): `GenusPartitionNumbers`,
  `thm:PNG_large` (`pg_three_mul_sub_{one,two,three}`), `GenusBoxedPartitions` and corollary
  (repaired: `bCount_eq_partCount_sub_four`, `pg_three_mul_add_two_sub`,
  `pg_three_mul_add_two_sub_eq_partCount`), and `genusRecurrence` (`pg_recurrence`,
  `pg_recurrence_add`).

## Formalization Notes

- In `main.tex`, Theorem `GenusBoxedPartitions` states
  `PG(3n + 2 - k, 2n - k) = b(n) - (k + 2)` and its corollary states `PG(3n + 2 - k, 2n - k) =
  p(n + 2) - 6 - k` for `n ≥ 4`, `k ∈ {0, 1, 2}`. In the proof, the two excluded partitions
  `{n + 3, 1^{2n-k-1}}` and `{n + 2, 2, 1^{2n-k-2}}` were removed before counting exceptions in
  `B(n)` and not added back; when both belong to `PG(3n + 2 - k, 2n - k)` (e.g. `n = 4, k = 0`),
  the true count is `b(n) - k = p(n + 2) - 4 - k` (`erratum_thm3_counterexample`,
  `erratum_cor4_counterexample`). Moreover, at `n = 4, k = 1, 2` and `n = 5, k = 2`, one excluded
  partition fails to correspond to a numerical semigroup while one listed exception in `E(n, k)` has
  largest part `> n` outside `B(n)`; and at `k = 1`, `{2, 2, 1^{n-2}}` fails (`2m = 2n` is a gap)
  whereas `{3, 1^{n-1}}` corresponds to a numerical semigroup.
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Part 1: Shift-up / shift-down bijection and general counting reduction -/

private theorem sum_map_add_one (s : Multiset ℕ) : (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero]; rfl
  | @cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega

private theorem filter_eq_replicate_count {s : Multiset ℕ} {p : ℕ → Prop} [DecidablePred p]
    {a : ℕ} (h : ∀ x ∈ s, p x ↔ x = a) : s.filter p = Multiset.replicate (s.count a) a := by
  ext k; rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases hm : k ∈ s
  · by_cases hk : k = a
    · subst hk; simp only [(h k hm).mpr rfl, ↓reduceIte]
    · simp only [show ¬ p k from fun hp ↦ hk ((h k hm).mp hp), ↓reduceIte, Ne.symm hk]
  · by_cases hk : k = a
    · subst hk; simp [hm]
    · simp [hm, Ne.symm hk]

private theorem count_two_rep_two_one {b c : ℕ} :
    (Multiset.replicate b 2 + Multiset.replicate c 1).count 2 = b := by
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate,
    ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

private def shiftUpParts (g : ℕ) (parts : Multiset ℕ) : Multiset ℕ :=
  parts.map (· + 1) + Multiset.replicate (g - parts.card) 1

private theorem pos_of_mem_shiftUpParts {g : ℕ} {parts : Multiset ℕ} {x : ℕ}
    (hx : x ∈ shiftUpParts g parts) : 0 < x := by
  rw [shiftUpParts, Multiset.mem_add] at hx
  rcases hx with hx | hx
  · rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩; omega
  · rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.one_pos

private theorem sum_shiftUpParts {g : ℕ} {parts : Multiset ℕ} (hcard : parts.card ≤ g) :
    (shiftUpParts g parts).sum = parts.sum + g := by
  rw [shiftUpParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
    sum_map_add_one]; omega

private theorem card_shiftUpParts {g : ℕ} {parts : Multiset ℕ} (hcard : parts.card ≤ g) :
    (shiftUpParts g parts).card = g := by
  rw [shiftUpParts, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega

private theorem count_one_shiftUpParts {g : ℕ} {parts : Multiset ℕ}
    (hpos : ∀ x ∈ parts, 0 < x) : (shiftUpParts g parts).count 1 = g - parts.card := by
  rw [shiftUpParts, Multiset.count_add, Multiset.count_replicate, ite_eq_left_iff.mpr (by omega)]
  have h0 : (parts.map (· + 1)).count 1 = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]; rintro ⟨y, hy, hy1⟩; have := hpos y hy; omega
  omega

private theorem filter_one_lt_shiftUpParts {g : ℕ} {parts : Multiset ℕ}
    (hpos : ∀ x ∈ parts, 0 < x) : (shiftUpParts g parts).filter (1 < ·) = parts.map (· + 1) := by
  rw [shiftUpParts, Multiset.filter_add, Multiset.filter_eq_self.mpr (fun _ hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega),
    Multiset.filter_eq_nil.mpr (fun _ hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega),
    add_zero]

private def shiftUp (n g : ℕ) {m : ℕ} (μ : m.Partition) (hmg : m + g = n)
    (hcard : μ.parts.card ≤ g) : n.Partition :=
  Nat.Partition.ofSums n (shiftUpParts g μ.parts) (by rw [sum_shiftUpParts hcard, μ.parts_sum, hmg])

private theorem shiftUp_parts (n g : ℕ) {m : ℕ} (μ : m.Partition) (hmg : m + g = n)
    (hcard : μ.parts.card ≤ g) : (shiftUp n g μ hmg hcard).parts = shiftUpParts g μ.parts :=
  (Nat.Partition.ofSums_parts _ _ _).trans (Multiset.filter_eq_self.mpr fun _ hx ↦
    (pos_of_mem_shiftUpParts hx).ne')

private theorem genus_shiftUp (n g : ℕ) {m : ℕ} (μ : m.Partition) (hmg : m + g = n)
    (hcard : μ.parts.card ≤ g) : genus (shiftUp n g μ hmg hcard) = g := by
  rw [genus_def, shiftUp_parts, card_shiftUpParts hcard]

private theorem mult_shiftUp (n g : ℕ) {m : ℕ} (μ : m.Partition) (hmg : m + g = n)
    (hcard : μ.parts.card ≤ g) : mult (shiftUp n g μ hmg hcard) = g - μ.parts.card + 1 := by
  rw [mult_def, shiftUp_parts, count_one_shiftUpParts (fun _ hx ↦ μ.parts_pos hx)]

private theorem largestPart_shiftUp {n g m : ℕ} (hg : 0 < g) (μ : m.Partition)
    (hmg : m + g = n) (hcard : μ.parts.card ≤ g) :
    (shiftUp n g μ hmg hcard).largestPart = μ.largestPart + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hparts0 : μ.parts = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp μ.card_parts_le)
    rw [Nat.Partition.largestPart_zero, zero_add, Nat.Partition.largestPart_eq_iff Nat.one_pos,
      shiftUp_parts, hparts0, shiftUpParts, Multiset.map_zero, zero_add, Multiset.card_zero,
      Nat.sub_zero]
    exact ⟨Multiset.mem_replicate.mpr ⟨hg.ne', rfl⟩,
      fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]⟩
  · rw [Nat.Partition.largestPart_eq_iff (Nat.succ_pos _), shiftUp_parts]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [shiftUpParts, Multiset.mem_add]
      exact Or.inl (Multiset.mem_map.mpr ⟨μ.largestPart, μ.largestPart_mem_parts hm, rfl⟩)
    · rw [shiftUpParts, Multiset.mem_add] at ha; rcases ha with ha | ha
      · rcases Multiset.mem_map.mp ha with ⟨y, hy, rfl⟩
        exact Nat.add_le_add_right (μ.le_largestPart_of_mem hy) 1
      · rw [(Multiset.mem_replicate.mp ha).2]; exact Nat.le_add_left 1 _

private theorem frob_shiftUp {n g m : ℕ} (hg : 0 < g) (μ : m.Partition)
    (hmg : m + g = n) (hcard : μ.parts.card ≤ g) :
    frob (shiftUp n g μ hmg hcard) = μ.largestPart + g := by
  rw [frob_eq_largestPart_add_card_sub_one (by omega), largestPart_shiftUp hg,
    ← genus_def, genus_shiftUp]; omega

private def shiftDownParts (parts : Multiset ℕ) : Multiset ℕ := (parts.filter (1 < ·)).map (· - 1)

private theorem pos_of_mem_shiftDownParts {parts : Multiset ℕ} {x : ℕ}
    (hx : x ∈ shiftDownParts parts) : 0 < x := by
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩; have := (Multiset.mem_filter.mp hy).2; omega

private theorem sum_shiftDownParts {parts : Multiset ℕ} (hpos : ∀ x ∈ parts, 0 < x) :
    (shiftDownParts parts).sum + parts.card = parts.sum := by
  rw [shiftDownParts]; induction parts using Multiset.induction_on with
  | empty => rfl
  | @cons a s ih =>
    have := hpos a (Multiset.mem_cons_self a s)
    have := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.filter_cons, Multiset.sum_cons, Multiset.card_cons]; split_ifs
    · rw [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons]; omega
    · rw [Multiset.zero_add]; omega

private theorem filter_not_one_lt_eq_replicate {parts : Multiset ℕ} (hpos : ∀ x ∈ parts, 0 < x) :
    parts.filter (¬ 1 < ·) = Multiset.replicate (parts.count 1) 1 :=
  filter_eq_replicate_count fun x hx ↦ by have := hpos x hx; omega

private theorem card_shiftDownParts {parts : Multiset ℕ} (hpos : ∀ x ∈ parts, 0 < x) :
    (shiftDownParts parts).card + parts.count 1 = parts.card := by
  rw [shiftDownParts, Multiset.card_map]
  have hs := congrArg Multiset.card (Multiset.filter_add_not (1 < ·) parts)
  rwa [Multiset.card_add, filter_not_one_lt_eq_replicate hpos, Multiset.card_replicate] at hs

private def shiftDown (m : ℕ) {n : ℕ} (p : n.Partition) (hm : n - p.parts.card = m) :
    m.Partition :=
  Nat.Partition.ofSums m (shiftDownParts p.parts) (by
    have hsum := sum_shiftDownParts (fun _ hx ↦ p.parts_pos hx)
    have hle := p.card_parts_le; rw [p.parts_sum] at hsum; omega)

private theorem shiftDown_parts (m : ℕ) {n : ℕ} (p : n.Partition) (hm : n - p.parts.card = m) :
    (shiftDown m p hm).parts = shiftDownParts p.parts :=
  (Nat.Partition.ofSums_parts _ _ _).trans (Multiset.filter_eq_self.mpr fun _ hx ↦
    (pos_of_mem_shiftDownParts hx).ne')

private theorem shiftDown_shiftUp {n g m : ℕ} (μ : m.Partition) (hmg : m + g = n)
    (hcard : μ.parts.card ≤ g) (hm : n - (shiftUp n g μ hmg hcard).parts.card = m) :
    shiftDown m (shiftUp n g μ hmg hcard) hm = μ := by
  apply Nat.Partition.ext; rw [shiftDown_parts, shiftUp_parts, shiftDownParts,
    filter_one_lt_shiftUpParts (fun _ hx ↦ μ.parts_pos hx), Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ.parts]
  exact Multiset.map_congr rfl fun _ _ ↦ by dsimp only [Function.comp_apply, id_eq]; omega

private theorem shiftUp_shiftDown {n g m : ℕ} (p : n.Partition) (hg : p.parts.card = g)
    (hmg : m + g = n) (hm : n - p.parts.card = m)
    (hcard : (shiftDown m p hm).parts.card ≤ g) : shiftUp n g (shiftDown m p hm) hmg hcard = p := by
  apply Nat.Partition.ext; rw [shiftUp_parts, shiftDown_parts, shiftUpParts, shiftDownParts]
  have hmap : ((p.parts.filter (1 < ·)).map (· - 1)).map (· + 1) = p.parts.filter (1 < ·) := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id (p.parts.filter (1 < ·))]
    exact Multiset.map_congr rfl fun x hx ↦ by
      have := (Multiset.mem_filter.mp hx).2; dsimp only [Function.comp_apply, id_eq]; omega
  have hcnt : g - ((p.parts.filter (1 < ·)).map (· - 1)).card = p.parts.count 1 := by
    have hcs := card_shiftDownParts (fun _ hx ↦ p.parts_pos hx)
    rw [shiftDownParts, hg] at hcs; omega
  rw [hmap, hcnt, ← filter_not_one_lt_eq_replicate (fun _ hx ↦ p.parts_pos hx),
    Multiset.filter_add_not]

private theorem largestPart_add_card_parts_le {m : ℕ} (μ : m.Partition) :
    μ.largestPart + μ.parts.card ≤ m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.Partition.largestPart_zero, Nat.le_zero.mp μ.card_parts_le]; omega
  · have hsp := Multiset.cons_erase (μ.largestPart_mem_parts hm)
    have hs := congrArg Multiset.sum hsp; rw [Multiset.sum_cons, μ.parts_sum] at hs
    have hc := congrArg Multiset.card hsp; rw [Multiset.card_cons] at hc
    have hle : (μ.parts.erase μ.largestPart).card ≤ (μ.parts.erase μ.largestPart).sum := by
      simpa only [smul_eq_mul, mul_one] using (μ.parts.erase μ.largestPart).card_nsmul_le_sum
        (a := 1) fun _ hx ↦ μ.parts_pos (Multiset.mem_of_mem_erase hx)
    omega

private theorem pg_eq_card_filter_shiftUp {n g m : ℕ} (hmg : m + g = n) (hm : m ≤ g)
    [DecidablePred fun μ : m.Partition ↦
      IsNumSemigroupPartition (shiftUp n g μ hmg (μ.card_parts_le.trans hm))] :
    PG n g = (Finset.univ.filter fun μ : m.Partition ↦
      IsNumSemigroupPartition (shiftUp n g μ hmg (μ.card_parts_le.trans hm))).card := by
  rw [PG_def]; refine Finset.card_bij (fun (p : n.Partition) hp ↦ shiftDown m p (by
    have h := mem_PGSet.mp hp; rw [genus_def] at h; omega)) ?_ ?_ ?_
  · intro p hp; rcases mem_PGSet.mp hp with ⟨hns, hgen⟩; rw [genus_def] at hgen
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [shiftUp_shiftDown p hgen hmg (by rw [hgen]; omega)
      ((shiftDown m p (by rw [hgen]; omega)).card_parts_le.trans hm)]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := mem_PGSet.mp hp₁; have h2 := mem_PGSet.mp hp₂; rw [genus_def] at h1 h2
    have heq' := congrArg (fun μ : m.Partition ↦
      shiftUp n g μ hmg (μ.card_parts_le.trans hm)) heq
    rwa [shiftUp_shiftDown p₁ h1.2 hmg _ _, shiftUp_shiftDown p₂ h2.2 hmg _ _] at heq'
  · intro μ hμ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    exact ⟨shiftUp n g μ hmg (μ.card_parts_le.trans hm),
      mem_PGSet.mpr ⟨hμ, genus_shiftUp n g μ hmg _⟩, shiftDown_shiftUp μ hmg _ _⟩

private theorem card_filter_eq_partCount_sub {m c : ℕ} {P : m.Partition → Prop} [DecidablePred P]
    (hc : (Finset.univ.filter fun μ : m.Partition ↦ ¬ P μ).card = c) :
    (Finset.univ.filter P).card = partCount m - c := by
  have htot := Finset.card_filter_add_card_filter_not P (s := (Finset.univ : Finset m.Partition))
  rw [Finset.card_univ, ← partCount_def, hc] at htot; omega

private theorem card_insert_of_card_lt {m : ℕ} {p : m.Partition} {S : Finset m.Partition}
    (hlt : ∀ q ∈ S, q.parts.card < p.parts.card) : (insert p S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun h ↦ Nat.lt_irrefl _ (hlt p h)

private theorem card_four_of_lt {m : ℕ} {a b c d : m.Partition}
    (h1 : a.parts.card < b.parts.card) (h2 : b.parts.card < c.parts.card)
    (h3 : c.parts.card < d.parts.card) : ({d, c, b, a} : Finset m.Partition).card = 4 := by
  rw [card_insert_of_card_lt (fun q hq ↦ by
      rcases by simpa using hq with rfl | rfl | rfl <;> omega),
    card_insert_of_card_lt (fun q hq ↦ by rcases by simpa using hq with rfl | rfl <;> omega),
    card_insert_of_card_lt (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; omega),
    Finset.card_singleton]

private theorem card_five_of_lt {m : ℕ} {a b c d e : m.Partition}
    (h1 : a.parts.card < b.parts.card) (h2 : b.parts.card < c.parts.card)
    (h3 : c.parts.card < d.parts.card) (h4 : d.parts.card < e.parts.card) :
    ({e, d, c, b, a} : Finset m.Partition).card = 5 := by
  rw [card_insert_of_card_lt (fun q hq ↦ by
    rcases by simpa using hq with rfl | rfl | rfl | rfl <;> omega), card_four_of_lt h1 h2 h3]

private theorem card_six_of_lt {m : ℕ} {a b c d e f : m.Partition}
    (h1 : a.parts.card < b.parts.card) (h2 : b.parts.card < c.parts.card)
    (h3 : c.parts.card < d.parts.card) (h4 : d.parts.card < e.parts.card)
    (h5 : e.parts.card < f.parts.card) :
    ({f, e, d, c, b, a} : Finset m.Partition).card = 6 := by
  rw [card_insert_of_card_lt (fun q hq ↦ by
    rcases by simpa using hq with rfl | rfl | rfl | rfl | rfl <;> omega),
    card_five_of_lt h1 h2 h3 h4]

/-! ### Part 2: `betaSet` structural decomposition, semigroup criteria, and small classifications -/

private theorem parts_decomp_count {m : ℕ} (μ : m.Partition) :
    (μ.parts.filter (2 < ·)).card + μ.parts.count 2 + μ.parts.count 1 = μ.parts.card := by
  have hs1 := congrArg Multiset.card (Multiset.filter_add_not (2 < ·) μ.parts)
  have hs2 := congrArg Multiset.card (Multiset.filter_add_not (1 < ·) (μ.parts.filter (¬ 2 < ·)))
  rw [Multiset.filter_filter, Multiset.filter_filter,
    filter_eq_replicate_count (p := fun x ↦ 1 < x ∧ ¬ 2 < x) (a := 2) (fun _ _ ↦ by omega),
    filter_eq_replicate_count (p := fun x ↦ ¬ 1 < x ∧ ¬ 2 < x) (a := 1)
      (fun x hx ↦ by have := μ.parts_pos hx; omega),
    Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hs2
  rw [Multiset.card_add, ← hs2] at hs1; omega

private theorem sum_decomp_bound {m : ℕ} (μ : m.Partition) :
    (μ.parts.filter (2 < ·)).sum + 2 * μ.parts.count 2 + μ.parts.count 1 = m ∧
    3 * (μ.parts.filter (2 < ·)).card ≤ (μ.parts.filter (2 < ·)).sum ∧
    ((0 : ℕ) < (μ.parts.filter (2 < ·)).card →
      μ.largestPart + 3 * ((μ.parts.filter (2 < ·)).card - 1) ≤ (μ.parts.filter (2 < ·)).sum) ∧
    ((μ.parts.filter (2 < ·)).card = 0 → μ.largestPart ≤ 2) := by
  have hs1 := congrArg Multiset.sum (Multiset.filter_add_not (2 < ·) μ.parts)
  have hs2 := congrArg Multiset.sum (Multiset.filter_add_not (1 < ·) (μ.parts.filter (¬ 2 < ·)))
  rw [Multiset.filter_filter, Multiset.filter_filter,
    filter_eq_replicate_count (p := fun x ↦ 1 < x ∧ ¬ 2 < x) (a := 2) (fun _ _ ↦ by omega),
    filter_eq_replicate_count (p := fun x ↦ ¬ 1 < x ∧ ¬ 2 < x) (a := 1)
      (fun x hx ↦ by have := μ.parts_pos hx; omega),
    Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul,
    mul_one] at hs2
  rw [Multiset.sum_add, μ.parts_sum, ← hs2] at hs1
  have hsum_eq : (μ.parts.filter (LT.lt 2)).sum + 2 * μ.parts.count 2 + μ.parts.count 1 = m := by
    change (μ.parts.filter (fun x ↦ 2 < x)).sum + _ + _ = m; omega
  refine ⟨hsum_eq, ?_, ?_, ?_⟩
  · have hmul : (μ.parts.filter (LT.lt 2)).card * 3 ≤ (μ.parts.filter (LT.lt 2)).sum :=
      (μ.parts.filter (LT.lt 2)).card_nsmul_le_sum (a := 3) fun x hx ↦
        (Multiset.mem_filter.mp hx).2
    change 3 * (μ.parts.filter (LT.lt 2)).card ≤ (μ.parts.filter (LT.lt 2)).sum; omega
  · intro ha; obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp ha
    have hm_pos : 0 < m := (μ.parts_pos (Multiset.mem_of_mem_filter hx)).trans_le
      (μ.le_of_mem_parts (Multiset.mem_of_mem_filter hx))
    have hsplit := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨μ.largestPart_mem_parts hm_pos,
      (Multiset.mem_filter.mp hx).2.trans_le
        (μ.le_largestPart_of_mem (Multiset.mem_of_mem_filter hx))⟩)
    have hsum_lar := congrArg Multiset.sum hsplit; rw [Multiset.sum_cons] at hsum_lar
    have hcard_lar := congrArg Multiset.card hsplit; rw [Multiset.card_cons] at hcard_lar
    have h3 : ((μ.parts.filter (LT.lt 2)).erase μ.largestPart).card * 3 ≤
        ((μ.parts.filter (LT.lt 2)).erase μ.largestPart).sum :=
      ((μ.parts.filter (LT.lt 2)).erase μ.largestPart).card_nsmul_le_sum (a := 3)
        fun y hy ↦ (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy)).2
    change μ.largestPart + 3 * ((μ.parts.filter (LT.lt 2)).card - 1) ≤
      (μ.parts.filter (LT.lt 2)).sum
    omega
  · intro ha0; rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.Partition.largestPart_zero]; omega
    · by_contra! hgt
      have hpos : 0 < (μ.parts.filter (2 < ·)).card := Multiset.card_pos_iff_exists_mem.mpr
        ⟨_, Multiset.mem_filter.mpr ⟨μ.largestPart_mem_parts hm, hgt⟩⟩
      omega

private theorem rowLen_cases_of_partition {m : ℕ} (μ : m.Partition) (i : ℕ) :
    let a := (μ.parts.filter (2 < ·)).card; let b := μ.parts.count 2
    (i < a → 3 ≤ (YoungDiagram.ofPartition μ).rowLen i) ∧
    (a ≤ i → i < a + b → (YoungDiagram.ofPartition μ).rowLen i = 2) ∧
    (a + b ≤ i → i < μ.parts.card → (YoungDiagram.ofPartition μ).rowLen i = 1) := by
  intro a b; have htot := parts_decomp_count μ
  have hcol2 : (YoungDiagram.ofPartition μ).colLen 2 = a := YoungDiagram.colLen_ofPartition μ 2
  have hcol1 : (YoungDiagram.ofPartition μ).colLen 1 = a + b := by
    rw [YoungDiagram.colLen_ofPartition]
    have hs := congrArg Multiset.card (Multiset.filter_add_not (2 < ·) (μ.parts.filter (1 < ·)))
    rw [Multiset.filter_filter, Multiset.filter_filter, Multiset.card_add,
      Multiset.filter_congr (p := fun x ↦ 2 < x ∧ 1 < x) (q := (2 < ·))
        (fun _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩),
      filter_eq_replicate_count (p := fun x ↦ ¬ 2 < x ∧ 1 < x) (a := 2) (fun _ _ ↦ by omega),
      Multiset.card_replicate] at hs; exact hs.symm
  have hcol0 := YoungDiagram.colLen_zero_ofPartition μ
  refine ⟨fun hi ↦ ?_, fun ha hi ↦ ?_, fun hab hi ↦ ?_⟩
  · rw [← hcol2] at hi
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  · have hlt2 : 1 < (YoungDiagram.ofPartition μ).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hle2 : ¬ 2 < (YoungDiagram.ofPartition μ).rowLen i := fun h ↦ by
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
    omega
  · have hlt1 : 0 < (YoungDiagram.ofPartition μ).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hle1 : ¬ 1 < (YoungDiagram.ofPartition μ).rowLen i := fun h ↦ by
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
    omega

private theorem mem_betaSet_between_mult_and_k {m : ℕ} (μ : m.Partition) {z : ℕ}
    (hz1 : mult μ < z) (hz2 : z ≤ mult μ + μ.parts.count 2) : z ∈ μ.betaSet := by
  have htot := parts_decomp_count μ; rw [mult_def] at hz1 hz2
  let i := μ.parts.card + 1 - z
  have hi0 : i < (YoungDiagram.ofPartition μ).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; omega
  have hrow := (rowLen_cases_of_partition μ i).2.1 (by omega) (by omega)
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
  exact ⟨i, hi0, by
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi0, YoungDiagram.colLen_zero_ofPartition, hrow]
    omega⟩

private theorem notMem_betaSet_of_one_gt_two {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (ha : (p.parts.filter (2 < ·)).card ≤ 1) {z : ℕ}
    (hz1 : mult p + p.parts.count 2 < z) (hz2 : z ≠ frob p) : z ∉ p.betaSet := by
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]; rintro ⟨i, hi, heq⟩
  have hi_card : i < p.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
  rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition] at heq
  have htot := parts_decomp_count p
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · apply hz2
    rw [frob_eq_largestPart_add_card_sub_one hn, Nat.Partition.largestPart_eq_rowLen_zero]; omega
  · rcases Nat.lt_or_ge i ((p.parts.filter (2 < ·)).card + p.parts.count 2) with hab | hab
    · have hrow := (rowLen_cases_of_partition p i).2.1 (by omega) hab
      rw [hrow] at heq; rw [mult_def] at hz1; omega
    · have hrow := (rowLen_cases_of_partition p i).2.2 hab hi_card
      rw [hrow] at heq; rw [mult_def] at hz1; omega

private theorem firstColHook_one_of_two_gt_two {n A B : ℕ} {rest : Multiset ℕ} {p : n.Partition}
    (hp : p.parts = A ::ₘ B ::ₘ rest) (hB : 3 ≤ B) (hBA : B ≤ A) (hrest : ∀ x ∈ rest, x ≤ 2) :
    (p.parts.filter (2 < ·)).card = 2 ∧ (YoungDiagram.ofPartition p).rowLen 1 = B ∧
    B + p.parts.card - 2 ∈ p.betaSet := by
  have ha : (p.parts.filter (2 < ·)).card = 2 := by
    rw [hp, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by have := hrest x hx; omega),
      Multiset.card_cons, Multiset.card_cons, Multiset.card_zero]
  have hrow1 : (YoungDiagram.ofPartition p).rowLen 1 = B := by
    have hlt : ∀ j, j < (YoungDiagram.ofPartition p).rowLen 1 ↔ j < B := fun j ↦ by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.colLen_ofPartition, hp]
      have hr0 : rest.filter (j < ·) = 0 ∨ j < B := or_iff_not_imp_right.mpr fun h ↦
        Multiset.filter_eq_nil.mpr fun x hx ↦ by have := hrest x hx; omega
      by_cases hj : j < B
      · rw [Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ hj,
          Multiset.card_cons, Multiset.card_cons]; exact iff_of_true (by omega) hj
      · rcases hr0.resolve_right hj with hr0; by_cases hjA : j < A
        · rw [Multiset.filter_cons_of_pos _ hjA, Multiset.filter_cons_of_neg _ hj, hr0,
            Multiset.card_cons, Multiset.card_zero]; exact iff_of_false (by omega) hj
        · rw [Multiset.filter_cons_of_neg _ hjA, Multiset.filter_cons_of_neg _ hj, hr0,
            Multiset.card_zero]; exact iff_of_false (by omega) hj
    exact le_antisymm (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mp h))
      (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mpr h))
  have hcard : 2 ≤ p.parts.card := by rw [hp, Multiset.card_cons, Multiset.card_cons]; omega
  have hi0 : 1 < (YoungDiagram.ofPartition p).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; omega
  refine ⟨ha, hrow1, Nat.Partition.betaSet_def p ▸ YoungDiagram.mem_betaSet_iff.mpr ⟨1, hi0, by
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi0, YoungDiagram.colLen_zero_ofPartition, hrow1]
    omega⟩⟩

private theorem notMem_betaSet_of_two_gt_two {n A B : ℕ} {rest : Multiset ℕ} {p : n.Partition}
    (hn : 0 < n) (hp : p.parts = A ::ₘ B ::ₘ rest) (hB : 3 ≤ B) (hBA : B ≤ A)
    (hrest : ∀ x ∈ rest, x ≤ 2) {z : ℕ} (hz1 : mult p + p.parts.count 2 < z) (hz2 : z ≠ frob p)
    (hz3 : z ≠ B + p.parts.card - 2) : z ∉ p.betaSet := by
  obtain ⟨ha, hrow1, _⟩ := firstColHook_one_of_two_gt_two hp hB hBA hrest
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]; rintro ⟨i, hi, heq⟩
  have hi_card : i < p.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
  rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition] at heq
  have htot := parts_decomp_count p; rw [ha] at htot
  have hcard : 2 ≤ p.parts.card := by rw [hp, Multiset.card_cons, Multiset.card_cons]; omega
  rcases i with _ | _ | i
  · exact hz2 (by rw [frob_eq_largestPart_add_card_sub_one hn,
      Nat.Partition.largestPart_eq_rowLen_zero]; omega)
  · exact hz3 (by rw [hrow1] at heq; omega)
  · rcases Nat.lt_or_ge (i + 2) (2 + p.parts.count 2) with hab | hab
    · have hrow := (rowLen_cases_of_partition p (i + 2)).2.1 (by omega) (by rw [ha]; exact hab)
      rw [hrow] at heq; rw [mult_def] at hz1; omega
    · have hrow := (rowLen_cases_of_partition p (i + 2)).2.2 (by rw [ha]; exact hab) hi_card
      rw [hrow] at heq; rw [mult_def] at hz1; omega

private theorem isNumSemigroupPartition_iff_two_mul_mult_notMem {n : ℕ} {p : n.Partition}
    (hk : ∃ k : ℕ, mult p < k ∧ (∀ z : ℕ, mult p < z → z < k → z ∈ p.betaSet) ∧
      frob p < mult p + k) : IsNumSemigroupPartition p ↔ 2 * mult p ∉ p.betaSet := by
  rcases hk with ⟨k, hmk, hgap, hfrob⟩
  constructor
  · intro hp hmem
    have hadd := hp (mult p) (mult_mem_numSet p) (mult p) (mult_mem_numSet p)
    rw [mem_numSet_iff, ← two_mul] at hadd; exact hadd hmem
  · intro hnot x hx y hy
    rcases Nat.eq_zero_or_pos x with rfl | hx0; · simpa only [zero_add] using hy
    rcases Nat.eq_zero_or_pos y with rfl | hy0; · simpa only [add_zero] using hx
    have hmx := mult_le_of_mem_numSet p hx0 hx
    have hmy := mult_le_of_mem_numSet p hy0 hy
    rcases eq_or_lt_of_le hmx with rfl | hlt_x
    · rcases eq_or_lt_of_le hmy with rfl | hlt_y
      · rw [← two_mul, mem_numSet_iff]; exact hnot
      · have hky : k ≤ y := by by_contra! hlt; exact hy (hgap y hlt_y hlt)
        exact mem_numSet_of_frob_lt p (by omega)
    · have hkx : k ≤ x := by by_contra! hlt; exact hx (hgap x hlt_x hlt)
      exact mem_numSet_of_frob_lt p (by omega)

private theorem two_mul_mult_mem_betaSet_not_isNumSemigroup {n : ℕ} {p : n.Partition}
    (hmem : 2 * mult p ∈ p.betaSet) : ¬ IsNumSemigroupPartition p := fun hp ↦ by
  have hadd := hp (mult p) (mult_mem_numSet p) (mult p) (mult_mem_numSet p)
  rw [mem_numSet_iff, ← two_mul] at hadd; exact hadd hmem

private theorem not_isNumSemigroup_of_frob_eq_two_mul_mult {n : ℕ} (hn : 0 < n)
    {p : n.Partition} (h : frob p = 2 * mult p) : ¬ IsNumSemigroupPartition p :=
  two_mul_mult_mem_betaSet_not_isNumSemigroup (h ▸ frob_mem_betaSet hn p)

private theorem ofSums_parts_eq {n : ℕ} {l : Multiset ℕ} {hsum : l.sum = n}
    (hpos : ∀ x ∈ l, 0 < x) : (Nat.Partition.ofSums n l hsum).parts = l :=
  (Nat.Partition.ofSums_parts _ _ _).trans (Multiset.filter_eq_self.mpr fun _ hx ↦ (hpos _ hx).ne')

private theorem pos_cons_rep {a r : ℕ} (ha : 0 < a) : ∀ x ∈ (a ::ₘ Multiset.replicate r 1), 0 < x :=
  fun _ hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ ha)
    (fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ Nat.one_pos)

private theorem pos_two_cons_rep {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ x ∈ (a ::ₘ b ::ₘ Multiset.replicate r 1), 0 < x := fun _ hx ↦
  (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (pos_cons_rep hb _)

private theorem pos_three_cons_rep {a b c r : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ x ∈ (a ::ₘ b ::ₘ c ::ₘ Multiset.replicate r 1), 0 < x := fun _ hx ↦
  (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (pos_two_cons_rep hb hc _)

private def part1 (n a r : ℕ) (_ha : 0 < a) (hsum : a + r = n) : n.Partition :=
  Nat.Partition.ofSums n (a ::ₘ Multiset.replicate r 1)
    (by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one, hsum])

private theorem part1_parts {n a r : ℕ} {ha : 0 < a} {hsum : a + r = n} :
    (part1 n a r ha hsum).parts = a ::ₘ Multiset.replicate r 1 := ofSums_parts_eq (pos_cons_rep ha)

private theorem part1_card {n a r : ℕ} {ha : 0 < a} {hsum : a + r = n} :
    (part1 n a r ha hsum).parts.card = r + 1 := by
  rw [part1_parts, Multiset.card_cons, Multiset.card_replicate]

private theorem part1_largestPart {n a r : ℕ} {ha : 1 ≤ a} {hsum : a + r = n} :
    (part1 n a r ha hsum).largestPart = a := by
  rw [Nat.Partition.largestPart_eq_iff ha, part1_parts]
  exact ⟨Multiset.mem_cons_self _ _, fun _ hx ↦ (Multiset.mem_cons.mp hx).elim
    (fun h ↦ h ▸ le_rfl) (fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ ha)⟩

private def part2 (n a b r : ℕ) (_ha : 0 < a) (_hb : 0 < b) (hsum : a + b + r = n) : n.Partition :=
  Nat.Partition.ofSums n (a ::ₘ b ::ₘ Multiset.replicate r 1)
    (by rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega)

private theorem part2_parts {n a b r : ℕ} {ha : 0 < a} {hb : 0 < b} {hsum : a + b + r = n} :
    (part2 n a b r ha hb hsum).parts = a ::ₘ b ::ₘ Multiset.replicate r 1 :=
  ofSums_parts_eq (pos_two_cons_rep ha hb)

private theorem part2_card {n a b r : ℕ} {ha : 0 < a} {hb : 0 < b} {hsum : a + b + r = n} :
    (part2 n a b r ha hb hsum).parts.card = r + 2 := by
  rw [part2_parts, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate]

private theorem part2_largestPart {n a b r : ℕ} {ha : 0 < a} {hb : 1 ≤ b} (hab : b ≤ a)
    {hsum : a + b + r = n} : (part2 n a b r ha hb hsum).largestPart = a := by
  rw [Nat.Partition.largestPart_eq_iff ha, part2_parts]
  refine ⟨Multiset.mem_cons_self _ _, fun _ hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ le_rfl)
    fun h ↦ (Multiset.mem_cons.mp h).elim (· ▸ hab) fun h' ↦ by
      rw [(Multiset.mem_replicate.mp h').2]; omega⟩

private theorem parts_eq_zero_of_sum_zero (q : Nat.Partition 0) : q.parts = 0 :=
  Multiset.card_eq_zero.mp (Nat.le_zero.mp q.card_parts_le)

private theorem parts_eq_singleton_one_of_sum_one (q : Nat.Partition 1) : q.parts = {1} := by
  have hp : ∀ x ∈ q.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ q.parts_pos (by simpa using hx)
  have hsum : (q.parts.sort (· ≥ ·)).sum = 1 := q.sum_sort_parts
  rw [← Multiset.sort_eq q.parts (· ≥ ·)]; generalize q.parts.sort (· ≥ ·) = w at hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all; omega

private theorem parts_eq_of_sum_two (q : Nat.Partition 2) : q.parts = {2} ∨ q.parts = {1, 1} := by
  have hp : ∀ x ∈ q.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ q.parts_pos (by simpa using hx)
  have hsum : (q.parts.sort (· ≥ ·)).sum = 2 := q.sum_sort_parts
  rw [← Multiset.sort_eq q.parts (· ≥ ·)]; generalize q.parts.sort (· ≥ ·) = w at hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp only [List.sum_nil] at hsum; omega
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; left; rfl
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, List.sum_nil, add_zero] at hp hsum
    right; rw [show a = 1 by omega, show b = 1 by omega]; rfl
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at hp hsum; omega

private theorem parts_eq_of_sum_three (q : Nat.Partition 3) :
    q.parts = {3} ∨ q.parts = {2, 1} ∨ q.parts = {1, 1, 1} := by
  have hp : ∀ x ∈ q.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ q.parts_pos (by simpa using hx)
  have hsum : (q.parts.sort (· ≥ ·)).sum = 3 := q.sum_sort_parts
  rw [← Multiset.sort_eq q.parts (· ≥ ·)]; generalize q.parts.sort (· ≥ ·) = w at hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp only [List.sum_nil] at hsum; omega
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; left; rfl
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, List.sum_nil, add_zero] at hp hsum
    right; left
    rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.pair_comm 1 2
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, List.sum_nil, add_zero] at hp hsum
    right; right; rw [show a = 1 by omega, show b = 1 by omega, show c = 1 by omega]; rfl
  · simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at hp hsum; omega

private theorem parts_eq_replicate_one_of_card {m : ℕ} {μ : m.Partition}
    (hcard : μ.parts.card = m) : μ.parts = Multiset.replicate m 1 := by
  have hs0 : (shiftDown 0 μ (by omega)).parts = 0 := parts_eq_zero_of_sum_zero _
  have hback := shiftUp_shiftDown μ hcard (Nat.zero_add m) (by omega)
    (by rw [hs0, Multiset.card_zero]; exact Nat.zero_le _)
  rw [← hback, shiftUp_parts, hs0, shiftUpParts, Multiset.map_zero, zero_add,
    Multiset.card_zero, Nat.sub_zero]

private theorem parts_eq_two_cons_replicate_one {m : ℕ} {μ : m.Partition}
    (hcard : μ.parts.card + 1 = m) : 2 ≤ m ∧ μ.parts = 2 ::ₘ Multiset.replicate (m - 2) 1 := by
  have hm2 : 2 ≤ m := by
    by_contra! h; have hc0 : μ.parts.card = 0 := by have := μ.card_parts_le; omega
    have := μ.parts_sum; rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at this; omega
  have hs1 : (shiftDown 1 μ (by omega)).parts = {1} := parts_eq_singleton_one_of_sum_one _
  have hback := shiftUp_shiftDown μ rfl (by omega : 1 + μ.parts.card = m) (by omega)
    (by rw [hs1, Multiset.card_singleton]; omega)
  refine ⟨hm2, ?_⟩
  rw [← hback, shiftUp_parts, hs1, shiftUpParts, Multiset.map_singleton, Multiset.card_singleton,
    Multiset.singleton_add, show μ.parts.card - 1 = m - 2 by omega]

private theorem parts_eq_of_card_add_two {m : ℕ} {μ : m.Partition} (hcard : μ.parts.card + 2 = m) :
    (3 ≤ m ∧ μ.parts = 3 ::ₘ Multiset.replicate (m - 3) 1) ∨
    (4 ≤ m ∧ μ.parts = 2 ::ₘ 2 ::ₘ Multiset.replicate (m - 4) 1) := by
  have hcs : (shiftDown 2 μ (by omega)).parts.card ≤ μ.parts.card := by
    rw [shiftDown_parts]; have := card_shiftDownParts (fun _ hx ↦ μ.parts_pos hx); omega
  have hback := shiftUp_shiftDown μ rfl (by omega : 2 + μ.parts.card = m) (by omega) hcs
  rcases parts_eq_of_sum_two (shiftDown 2 μ (by omega)) with h2 | h11
  · have h1 : 1 ≤ μ.parts.card := by rw [h2, Multiset.card_singleton] at hcs; exact hcs
    exact Or.inl ⟨by omega, by
      rw [← hback, shiftUp_parts, h2, shiftUpParts, Multiset.map_singleton, Multiset.card_singleton,
        Multiset.singleton_add, show μ.parts.card - 1 = m - 3 by omega]⟩
  · have h2' : 2 ≤ μ.parts.card := by
      rw [h11, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hcs
      exact hcs
    exact Or.inr ⟨by omega, by
      rw [← hback, shiftUp_parts, h11, shiftUpParts, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.card_cons, Multiset.card_singleton, Multiset.cons_add,
        Multiset.singleton_add, show μ.parts.card - 2 = m - 4 by omega]⟩

private theorem parts_eq_of_card_add_three {m : ℕ} {μ : m.Partition}
    (hcard : μ.parts.card + 3 = m) :
    (4 ≤ m ∧ μ.parts = 4 ::ₘ Multiset.replicate (m - 4) 1) ∨
    (5 ≤ m ∧ μ.parts = 3 ::ₘ 2 ::ₘ Multiset.replicate (m - 5) 1) ∨
    (6 ≤ m ∧ μ.parts = 2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (m - 6) 1) := by
  have hcs : (shiftDown 3 μ (by omega)).parts.card ≤ μ.parts.card := by
    rw [shiftDown_parts]; have := card_shiftDownParts (fun _ hx ↦ μ.parts_pos hx); omega
  have hback := shiftUp_shiftDown μ rfl (by omega : 3 + μ.parts.card = m) (by omega) hcs
  rcases parts_eq_of_sum_three (shiftDown 3 μ (by omega)) with h3 | h21 | h111
  · have h1 : 1 ≤ μ.parts.card := by rw [h3, Multiset.card_singleton] at hcs; exact hcs
    exact Or.inl ⟨by omega, by
      rw [← hback, shiftUp_parts, h3, shiftUpParts, Multiset.map_singleton, Multiset.card_singleton,
        Multiset.singleton_add, show μ.parts.card - 1 = m - 4 by omega]⟩
  · have h2 : 2 ≤ μ.parts.card := by
      rw [h21, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hcs
      exact hcs
    exact Or.inr (Or.inl ⟨by omega, by
      rw [← hback, shiftUp_parts, h21, shiftUpParts, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.card_cons, Multiset.card_singleton, Multiset.cons_add,
        Multiset.singleton_add, show μ.parts.card - 2 = m - 5 by omega]⟩)
  · have h3' : 3 ≤ μ.parts.card := by
      rw [h111, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.card_cons,
        Multiset.card_cons, Multiset.card_singleton] at hcs; exact hcs
    exact Or.inr (Or.inr ⟨by omega, by
      rw [← hback, shiftUp_parts, h111, shiftUpParts, Multiset.insert_eq_cons,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.card_cons, Multiset.card_cons, Multiset.card_singleton, Multiset.cons_add,
        Multiset.cons_add, Multiset.singleton_add, show μ.parts.card - 3 = m - 6 by omega]⟩)

private theorem exists_erase_largestPart {m : ℕ} (hm : 0 < m) (μ : m.Partition) :
    ∃ rest : Multiset ℕ, (∀ x ∈ rest, 0 < x) ∧ rest.sum = m - μ.largestPart ∧
      rest.card = μ.parts.card - 1 ∧ μ.parts = μ.largestPart ::ₘ rest := by
  have hsplit := Multiset.cons_erase (μ.largestPart_mem_parts hm)
  have hs := congrArg Multiset.sum hsplit; rw [Multiset.sum_cons, μ.parts_sum] at hs
  have hc := congrArg Multiset.card hsplit; rw [Multiset.card_cons] at hc
  exact ⟨μ.parts.erase μ.largestPart, fun _ hx ↦ μ.parts_pos (Multiset.mem_of_mem_erase hx),
    by omega, by omega, hsplit.symm⟩

private theorem parts_eq_of_largestPart_eq_sub_card_add_one {m : ℕ} (hm : 0 < m)
    {μ : m.Partition} (hl : μ.largestPart + μ.parts.card = m + 1) :
    μ.parts = μ.largestPart ::ₘ Multiset.replicate (μ.parts.card - 1) 1 := by
  obtain ⟨rest, hpos, hsum, hcard, hsplit⟩ := exists_erase_largestPart hm μ
  let q : (m - μ.largestPart).Partition := Nat.Partition.ofSums _ rest hsum
  have hq : q.parts = rest := ofSums_parts_eq hpos
  have hrep := parts_eq_replicate_one_of_card (by rw [hq, hcard]; omega : q.parts.card = _)
  rw [hq] at hrep; nth_rw 1 [hsplit]; rw [hrep, show m - μ.largestPart = μ.parts.card - 1 by omega]

private theorem parts_eq_of_card_add_four_of_four_le_largestPart {m : ℕ} {μ : m.Partition}
    (hcard : μ.parts.card + 4 = m) (hl : 4 ≤ μ.largestPart) :
    (μ.parts = 5 ::ₘ Multiset.replicate (μ.parts.card - 1) 1) ∨
    (2 ≤ μ.parts.card ∧ μ.parts = 4 ::ₘ 2 ::ₘ Multiset.replicate (μ.parts.card - 2) 1) := by
  have hm : 0 < m := by omega
  have hle := largestPart_add_card_parts_le μ
  rcases (by omega : μ.largestPart = 5 ∨ μ.largestPart = 4) with h5 | h4
  · left; simpa [h5] using parts_eq_of_largestPart_eq_sub_card_add_one hm (μ := μ) (by omega)
  · right
    have hcp : 1 ≤ μ.parts.card := by
      by_contra! h0; have hc0 : μ.parts.card = 0 := by omega
      have := μ.parts_sum; rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at this; omega
    obtain ⟨rest, hpos, hsum, hrcard, hsplit⟩ := exists_erase_largestPart hm μ
    let q : (m - μ.largestPart).Partition := Nat.Partition.ofSums _ rest hsum
    have hq : q.parts = rest := ofSums_parts_eq hpos
    have hrest := parts_eq_two_cons_replicate_one (by rw [hq, hrcard, h4]; omega :
      q.parts.card + 1 = m - μ.largestPart)
    rw [hq, h4] at hrest; refine ⟨by omega, ?_⟩
    nth_rw 1 [hsplit]; rw [h4, hrest.2, show m - 4 - 2 = μ.parts.card - 2 by omega]

/-! ### Part 3: Theorem 1 (`pg_eq_partCount`) -/

/-- For any positive integer `n` and `g` with `2 * n ≤ 3 * g` and `g ≤ n`, every partition of
`n - g` shifts up to a unique numerical semigroup partition of `n` of genus `g`, giving
`PG n g = partCount (n - g)`. -/
theorem pg_eq_partCount (n g : ℕ) (hn : 0 < n) (hg : 2 * n ≤ 3 * g) (hgn : g ≤ n) :
    PG n g = partCount (n - g) := by
  classical
  have hgpos : 0 < g := by omega
  have hm : n - g ≤ g := by omega
  rw [pg_eq_card_filter_shiftUp (Nat.sub_add_cancel hgn) hm]
  have hall : (Finset.univ.filter fun μ : (n - g).Partition ↦
      IsNumSemigroupPartition (shiftUp n g μ (Nat.sub_add_cancel hgn)
        (μ.card_parts_le.trans hm))) = Finset.univ := by
    rw [Finset.filter_eq_self]; intro μ _
    apply isNumSemigroupPartition_of_frob_lt_two_mul_mult; rw [frob_shiftUp hgpos, mult_shiftUp]
    have hle1 := largestPart_add_card_parts_le μ; have hle2 := μ.card_parts_le; omega
  rw [hall, Finset.card_univ, partCount_def]

/-! ### Part 4: Shift-up semigroup helpers & `PG (3n - i) (2n - i)` -/

private theorem isNumSemigroup_shiftUp_congr {n g m : ℕ} {μ₁ μ₂ : m.Partition} {hmg : m + g = n}
    {hc₁ : μ₁.parts.card ≤ g} {hc₂ : μ₂.parts.card ≤ g}
    (h : IsNumSemigroupPartition (shiftUp n g μ₂ hmg hc₂)) (heq : μ₁.parts = μ₂.parts) :
    IsNumSemigroupPartition (shiftUp n g μ₁ hmg hc₁) := by
  rwa [show shiftUp n g μ₁ hmg hc₁ = shiftUp n g μ₂ hmg hc₂ from
    Nat.Partition.ext (by rw [shiftUp_parts, shiftUp_parts, heq])]

private theorem not_isNumSemigroup_shiftUp_ones {N G M : ℕ} (hMG : M + G = N) (hM : M ≤ G)
    (h1 : G - M + 1 < 2 * (G - M + 1)) (h2 : 2 * (G - M + 1) ≤ (G - M + 1) + M) :
    ¬ IsNumSemigroupPartition (shiftUp N G (TauCeti.Nat.Partition.ones M) hMG
      (by rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; exact hM)) := by
  set p := shiftUp N G (TauCeti.Nat.Partition.ones M) hMG
    (by rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; exact hM)
  apply two_mul_mult_mem_betaSet_not_isNumSemigroup
  have hm : mult p = G - M + 1 := by
    rw [mult_shiftUp, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  have hcnt2 : p.parts.count 2 = M := by
    rw [shiftUp_parts, shiftUpParts, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
      Multiset.card_replicate, count_two_rep_two_one]
  rw [hm]
  exact mem_betaSet_between_mult_and_k p (by rw [hm]; exact h1) (by rw [hm, hcnt2]; exact h2)

private theorem isNumSemigroup_shiftUp_part1 {N G M : ℕ} (a r : ℕ) (hMG : M + G = N) (hM : M ≤ G)
    (ha : 2 ≤ a) (hsum : a + r = M) (hG : 0 < G)
    (h_gap : G - (r + 1) + 1 + r < 2 * (G - (r + 1) + 1))
    (h_frob_lt : a + G < 2 * (G - (r + 1) + 1) + r + 1)
    (h_ne : 2 * (G - (r + 1) + 1) ≠ a + G) :
    IsNumSemigroupPartition (shiftUp N G (part1 M a r (by omega) hsum) hMG
      (by rw [part1_card]; omega)) := by
  set p := shiftUp N G (part1 M a r (by omega) hsum) hMG (by rw [part1_card]; omega)
  have hp : p.parts =
      (a + 1) ::ₘ (Multiset.replicate r 2 + Multiset.replicate (G - (r + 1)) 1) := by
    rw [shiftUp_parts, shiftUpParts, part1_parts, Multiset.card_cons, Multiset.card_replicate,
      Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add]
  have ha_cnt : (p.parts.filter (2 < ·)).card ≤ 1 := by
    rw [hp, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega),
      Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega),
      add_zero, Multiset.card_cons, Multiset.card_zero]
  have hcnt2 : p.parts.count 2 = r := by
    rw [hp, Multiset.count_cons_of_ne (by omega), count_two_rep_two_one]
  have hm : mult p = G - (r + 1) + 1 := by rw [mult_shiftUp, part1_card]
  have hf : frob p = a + G := by rw [frob_shiftUp hG, part1_largestPart (ha := by omega)]
  rw [isNumSemigroupPartition_iff_two_mul_mult_notMem]
  · exact notMem_betaSet_of_one_gt_two (by omega) ha_cnt (by rw [hm, hcnt2]; exact h_gap)
      (by rw [hm, hf]; exact h_ne)
  · exact ⟨mult p + r + 1, by omega,
      fun z hz1 hz2 ↦ mem_betaSet_between_mult_and_k p hz1 (by rw [hcnt2]; omega),
      by rw [hf, hm]; omega⟩

private theorem isNumSemigroup_shiftUp_part2 {N G M : ℕ} (a b r : ℕ) (hMG : M + G = N) (hM : M ≤ G)
    (hb : 2 ≤ b) (hab : b ≤ a) (hsum : a + b + r = M) (hG : 0 < G)
    (h_gap : G - (r + 2) + 1 + r < 2 * (G - (r + 2) + 1))
    (h_frob_lt : a + G < 2 * (G - (r + 2) + 1) + r + 1)
    (h_ne_a : 2 * (G - (r + 2) + 1) ≠ a + G)
    (h_ne_b : 2 * (G - (r + 2) + 1) ≠ (b + 1) + G - 2) :
    IsNumSemigroupPartition (shiftUp N G (part2 M a b r (by omega) (by omega) hsum) hMG
      (by rw [part2_card]; omega)) := by
  set p := shiftUp N G (part2 M a b r (by omega) (by omega) hsum) hMG (by rw [part2_card]; omega)
  have hp : p.parts = (a + 1) ::ₘ (b + 1) ::ₘ
      (Multiset.replicate r 2 + Multiset.replicate (G - (r + 2)) 1) := by
    rw [shiftUp_parts, shiftUpParts, part2_parts, Multiset.card_cons, Multiset.card_cons,
      Multiset.card_replicate, Multiset.map_cons, Multiset.map_cons, Multiset.map_replicate,
      Multiset.cons_add, Multiset.cons_add]
  have hrest : ∀ x ∈ (Multiset.replicate r 2 + Multiset.replicate (G - (r + 2)) 1), x ≤ 2 :=
    fun x hx ↦ Multiset.mem_add.mp hx |>.elim
      (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2])
      (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; omega)
  have hcnt2 : p.parts.count 2 = r := by
    rw [hp, Multiset.count_cons_of_ne (by omega), Multiset.count_cons_of_ne (by omega),
      count_two_rep_two_one]
  have hcard_p : p.parts.card = G := by rw [← genus_def, genus_shiftUp]
  have hm : mult p = G - (r + 2) + 1 := by rw [mult_shiftUp, part2_card]
  have hf : frob p = a + G := by rw [frob_shiftUp hG, part2_largestPart (hb := by omega) hab]
  rw [isNumSemigroupPartition_iff_two_mul_mult_notMem]
  · exact notMem_betaSet_of_two_gt_two (by omega) hp (by omega) (by omega) hrest
      (by rw [hm, hcnt2]; exact h_gap) (by rw [hm, hf]; exact h_ne_a)
      (by rw [hm, hcard_p]; exact h_ne_b)
  · exact ⟨mult p + r + 1, by omega,
      fun z hz1 hz2 ↦ mem_betaSet_between_mult_and_k p hz1 (by rw [hcnt2]; omega),
      by rw [hf, hm]; omega⟩

private theorem isNumSemigroup_shiftUp_two_cons_ones {n i : ℕ} (hn : 3 ≤ n) (hi : i = 1 ∨ i = 3) :
    IsNumSemigroupPartition (shiftUp (3 * n - i) (2 * n - i)
      (part1 n 2 (n - 2) (by omega) (by omega)) (by omega) (by rw [part1_card]; omega)) := by
  rcases hi with rfl | rfl
  · apply isNumSemigroupPartition_of_frob_lt_two_mul_mult
    rw [frob_shiftUp (by omega), mult_shiftUp, part1_largestPart (ha := by omega), part1_card]
    omega
  · exact isNumSemigroup_shiftUp_part1 2 (n - 2) (by omega) (by omega) le_rfl (by omega) (by omega)
      (by omega) (by omega) (by omega)

private theorem isNumSemigroup_shiftUp_frob_lt {n g m : ℕ} (hg : 0 < g) (hmg : m + g = n)
    (hm : m ≤ g) {μ : m.Partition} (hsm : μ.largestPart + μ.parts.card ≤ m + 1 →
      μ.largestPart + g < 2 * (g - μ.parts.card + 1)) :
    IsNumSemigroupPartition (shiftUp n g μ hmg (μ.card_parts_le.trans hm)) := by
  apply isNumSemigroupPartition_of_frob_lt_two_mul_mult
  rw [frob_shiftUp hg, mult_shiftUp]; exact hsm (largestPart_add_card_parts_le μ)

/-- For `n ≥ 3`, `PG (3 * n - 1) (2 * n - 1) = partCount n - 1`. -/
theorem pg_three_mul_sub_one (n : ℕ) (hn : 3 ≤ n) :
    PG (3 * n - 1) (2 * n - 1) = partCount n - 1 := by
  classical
  rw [pg_eq_card_filter_shiftUp (m := n) (by omega) (by omega)]
  apply card_filter_eq_partCount_sub
  have heq : (Finset.univ.filter fun μ : n.Partition ↦
      ¬ IsNumSemigroupPartition (shiftUp (3 * n - 1) (2 * n - 1) μ (by omega)
        (μ.card_parts_le.trans (by omega)))) = {TauCeti.Nat.Partition.ones n} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · have hle := μ.card_parts_le
      rcases (by omega : μ.parts.card = n ∨ μ.parts.card + 1 = n ∨ μ.parts.card + 2 ≤ n) with
          h0 | h1 | h2
      · exact Nat.Partition.ext (TauCeti.Nat.Partition.ones_parts (n := n) ▸
          parts_eq_replicate_one_of_card h0)
      · exact absurd (isNumSemigroup_shiftUp_congr (hc₂ := by rw [part1_card]; omega)
          (isNumSemigroup_shiftUp_two_cons_ones hn (Or.inl rfl))
          (by rw [(parts_eq_two_cons_replicate_one h1).2, part1_parts])) hnot
      · exact absurd (isNumSemigroup_shiftUp_frob_lt (by omega) _ (by omega)
          (fun _ ↦ by omega)) hnot
    · rintro rfl; exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
  rw [heq, Finset.card_singleton]

/-- For `n ≥ 3`, `PG (3 * n - 2) (2 * n - 2) = partCount n - 2`. -/
theorem pg_three_mul_sub_two (n : ℕ) (hn : 3 ≤ n) :
    PG (3 * n - 2) (2 * n - 2) = partCount n - 2 := by
  classical
  rw [pg_eq_card_filter_shiftUp (m := n) (by omega) (by omega)]
  apply card_filter_eq_partCount_sub
  let μ₁ := TauCeti.Nat.Partition.ones n
  let μ₂ := part1 n 2 (n - 2) (by omega) (by omega)
  have hne : μ₁ ≠ μ₂ := fun h ↦ by
    have hc := congrArg (fun p : n.Partition ↦ p.parts.card) h; dsimp only [μ₁, μ₂] at hc
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, part1_card] at hc; omega
  have heq : (Finset.univ.filter fun μ : n.Partition ↦
      ¬ IsNumSemigroupPartition (shiftUp (3 * n - 2) (2 * n - 2) μ (by omega)
        (μ.card_parts_le.trans (by omega)))) = {μ₁, μ₂} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · have hle := μ.card_parts_le
      rcases (by omega : μ.parts.card = n ∨ μ.parts.card + 1 = n ∨ μ.parts.card + 2 ≤ n) with
          h0 | h1 | h2
      · exact Or.inl (Nat.Partition.ext (TauCeti.Nat.Partition.ones_parts (n := n) ▸
          parts_eq_replicate_one_of_card h0))
      · exact Or.inr (Nat.Partition.ext
          (by rw [(parts_eq_two_cons_replicate_one h1).2, part1_parts]))
      · exact absurd (isNumSemigroup_shiftUp_frob_lt (by omega) _ (by omega)
          (fun _ ↦ by omega)) hnot
    · rintro (rfl | rfl)
      · exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
      · apply not_isNumSemigroup_of_frob_eq_two_mul_mult (by omega)
        rw [frob_shiftUp (by omega), mult_shiftUp, part1_largestPart (ha := by omega), part1_card]
        omega
  rw [heq, Finset.card_pair hne]

/-- For `n ≥ 3`, `PG (3 * n - 3) (2 * n - 3) = partCount n - 2`. -/
theorem pg_three_mul_sub_three (n : ℕ) (hn : 3 ≤ n) :
    PG (3 * n - 3) (2 * n - 3) = partCount n - 2 := by
  classical
  rw [pg_eq_card_filter_shiftUp (m := n) (by omega) (by omega)]
  apply card_filter_eq_partCount_sub
  let μ₁ := TauCeti.Nat.Partition.ones n
  let μ₃ := part1 n 3 (n - 3) (by omega) (by omega)
  have hne : μ₁ ≠ μ₃ := fun h ↦ by
    have hc := congrArg (fun p : n.Partition ↦ p.parts.card) h; dsimp only [μ₁, μ₃] at hc
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, part1_card] at hc; omega
  have heq : (Finset.univ.filter fun μ : n.Partition ↦
      ¬ IsNumSemigroupPartition (shiftUp (3 * n - 3) (2 * n - 3) μ (by omega)
        (μ.card_parts_le.trans (by omega)))) = {μ₁, μ₃} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · have hle := μ.card_parts_le
      rcases (by omega : μ.parts.card = n ∨ μ.parts.card + 1 = n ∨ μ.parts.card + 2 = n ∨
          μ.parts.card + 3 ≤ n) with h0 | h1 | h2 | h3
      · exact Or.inl (Nat.Partition.ext (TauCeti.Nat.Partition.ones_parts (n := n) ▸
          parts_eq_replicate_one_of_card h0))
      · exact absurd (isNumSemigroup_shiftUp_congr (hc₂ := by rw [part1_card]; omega)
          (isNumSemigroup_shiftUp_two_cons_ones hn (Or.inr rfl))
          (by rw [(parts_eq_two_cons_replicate_one h1).2, part1_parts])) hnot
      · rcases parts_eq_of_card_add_two h2 with ⟨_, h31⟩ | ⟨_, h22⟩
        · exact Or.inr (Nat.Partition.ext (by rw [h31, part1_parts]))
        · refine absurd (isNumSemigroup_shiftUp_congr (μ₂ := part2 n 2 2 (n - 4)
              (by omega) (by omega) (by omega)) (hc₂ := by rw [part2_card]; omega) ?_
              (by rw [h22, part2_parts])) hnot
          exact isNumSemigroup_shiftUp_frob_lt (by omega) _ (by omega) (fun _ ↦ by
            rw [part2_largestPart (hb := by omega) le_rfl, part2_card]; omega)
      · exact absurd (isNumSemigroup_shiftUp_frob_lt (by omega) _ (by omega)
          (fun _ ↦ by omega)) hnot
    · rintro (rfl | rfl)
      · exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
      · apply not_isNumSemigroup_of_frob_eq_two_mul_mult (by omega)
        rw [frob_shiftUp (by omega), mult_shiftUp, part1_largestPart (ha := by omega), part1_card]
        omega
  rw [heq, Finset.card_pair hne]

/-! ### Part 5: Repaired boxed-partition identities and errata counterexamples -/

private theorem add_two_card_gt_n {n : ℕ} {π : (n + 2).Partition} (h : n + 1 ≤ π.parts.card) :
    π.parts = (TauCeti.Nat.Partition.ones (n + 2)).parts ∨
    π.parts = (part1 (n + 2) 2 n (by omega) (by omega)).parts := by
  have hle := π.card_parts_le
  rcases (by omega : π.parts.card = n + 2 ∨ π.parts.card = n + 1) with h0 | h1
  · left; rw [TauCeti.Nat.Partition.ones_parts]; exact parts_eq_replicate_one_of_card h0
  · right; rw [(parts_eq_two_cons_replicate_one (by omega)).2, part1_parts]; rfl

/-- For `n ≥ 4`, the number of partitions of `n + 2` into at most `n` parts each at most `n`
satisfies `bCount n = partCount (n + 2) - 4`. -/
theorem bCount_eq_partCount_sub_four (n : ℕ) (hn : 4 ≤ n) :
    bCount n = partCount (n + 2) - 4 := by
  classical
  rw [bCount_def, show boxedSet n = Finset.univ.filter fun π : (n + 2).Partition ↦
      π.parts.card ≤ n ∧ ∀ x ∈ π.parts, x ≤ n from by ext π; simp [mem_boxedSet]]
  apply card_filter_eq_partCount_sub (m := n + 2)
  let π₁ := TauCeti.Nat.Partition.ones (n + 2); let π₂ := part1 (n + 2) 2 n (by omega) (by omega)
  let π₃ := TauCeti.Nat.Partition.singletonSecondRow n; let π₄ := Nat.Partition.indiscrete (n + 2)
  have hc₁ : π₁.parts.card = n + 2 := by
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  have hc₂ : π₂.parts.card = n + 1 := part1_card
  have hc₃ : π₃.parts.card = 2 := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons,
      Multiset.card_cons, Multiset.card_singleton]
  have hc₄ : π₄.parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
  have heq : (Finset.univ.filter fun π : (n + 2).Partition ↦
      ¬ (π.parts.card ≤ n ∧ ∀ x ∈ π.parts, x ≤ n)) = {π₁, π₂, π₃, π₄} := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_and, not_forall, not_le]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_cases hcard : n < π.parts.card
      · exact (add_two_card_gt_n hcard).elim (fun h ↦ Or.inl (Nat.Partition.ext h))
          (fun h ↦ Or.inr (Or.inl (Nat.Partition.ext h)))
      · obtain ⟨x, hx, hxn⟩ := hnot (not_lt.mp hcard)
        have hxle := π.le_largestPart_of_mem hx; have hlarle := π.largestPart_le
        obtain ⟨rest, hpos, hsum, _, hsplit⟩ := exists_erase_largestPart (by omega : 0 < n + 2) π
        rcases (by omega : π.largestPart = n + 2 ∨ π.largestPart = n + 1) with hl2 | hl1
        · have hrest0 : rest = 0 := Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
            have := hpos y hy; have := Multiset.le_sum_of_mem hy; omega
          exact Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by
            rw [hsplit, hl2, hrest0, Nat.Partition.indiscrete_parts (by omega)]; rfl))))
        · have hrest1 : rest = {1} :=
            (ofSums_parts_eq (hsum := (by omega : rest.sum = 1)) hpos).symm.trans
              (parts_eq_singleton_one_of_sum_one (Nat.Partition.ofSums 1 rest (by omega)))
          exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by
            rw [hsplit, hl1, hrest1, TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact fun h ↦ absurd h (by omega)
      · exact fun h ↦ absurd h (by omega)
      · exact fun _ ↦ ⟨n + 1, by
            rw [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons]
            exact Multiset.mem_cons_self _ _, by omega⟩
      · exact fun _ ↦ ⟨n + 2, by
            rw [Nat.Partition.indiscrete_parts (by omega)]; exact Multiset.mem_singleton_self _,
          by omega⟩
  rw [heq]; exact card_four_of_lt (by omega) (by omega) (by omega)

private theorem not_isNumSemigroup_shiftUp_add_two_two_ones {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) :
    let π := part1 (n + 2) 2 n (by omega) (by omega)
    ¬ IsNumSemigroupPartition (shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega)
      (by rw [part1_card]; omega)) := by
  intro π; set p := shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega) (by rw [part1_card]; omega)
  apply two_mul_mult_mem_betaSet_not_isNumSemigroup
  have hm : mult p = n - k := by rw [mult_shiftUp, part1_card]; omega
  have hcnt2 : p.parts.count 2 = n := by
    rw [shiftUp_parts, shiftUpParts, part1_parts, Multiset.card_cons, Multiset.card_replicate,
      Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add,
      Multiset.count_cons_of_ne (by omega), count_two_rep_two_one]
  rw [hm]; exact mem_betaSet_between_mult_and_k p (by rw [hm]; omega) (by rw [hm, hcnt2]; omega)

private theorem isNumSemigroup_shiftUp_add_two_of_frob_lt {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2)
    {π : (n + 2).Partition} (hsmall : π.largestPart + 2 * π.parts.card < 2 * n - k + 2) :
    IsNumSemigroupPartition (shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega)
      (π.card_parts_le.trans (by omega))) :=
  isNumSemigroup_shiftUp_frob_lt (by omega) _ (by omega) (fun _ ↦ by omega)

private theorem add_two_not_ns_of_frob {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2) {π : (n + 2).Partition}
    (h : π.largestPart + 2 * π.parts.card = 2 * n - k + 2) :
    ¬ IsNumSemigroupPartition (shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega)
      (π.card_parts_le.trans (by omega))) := by
  apply not_isNumSemigroup_of_frob_eq_two_mul_mult (by omega)
  rw [frob_shiftUp (by omega), mult_shiftUp]; omega

private theorem add_two_is_ns_part1 {n k : ℕ} (a r : ℕ) (hn : 4 ≤ n) (hk : k ≤ 2)
    (ha : k + 5 ≤ 2 * a) (hsum : a + r = n + 2) (hak : a ≤ k + 3)
    {π : (n + 2).Partition} (hp : π.parts = a ::ₘ Multiset.replicate r 1) :
    IsNumSemigroupPartition (shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega)
      (π.card_parts_le.trans (by omega))) :=
  isNumSemigroup_shiftUp_congr (hc₂ := by rw [part1_card]; omega)
    (isNumSemigroup_shiftUp_part1 a r (by omega) (by omega) (by omega) hsum
      (by omega) (by omega) (by omega) (by omega)) (by rw [hp, part1_parts])

private theorem add_two_is_ns_part2 {n k : ℕ} (a b r : ℕ) (hn : 4 ≤ n) (hk : k = 2)
    (hb : 2 ≤ b) (hab : b ≤ a) (hsum : a + b + r = n + 2) (hak : a + 1 ≤ k + 2)
    {π : (n + 2).Partition} (hp : π.parts = a ::ₘ b ::ₘ Multiset.replicate r 1) :
    IsNumSemigroupPartition (shiftUp (3 * n + 2 - k) (2 * n - k) π (by omega)
      (π.card_parts_le.trans (by omega))) :=
  isNumSemigroup_shiftUp_congr (hc₂ := by rw [part2_card]; omega)
    (isNumSemigroup_shiftUp_part2 a b r (by omega) (by omega) hb hab
      hsum (by omega) (by omega) (by omega) (by omega) (by omega)) (by rw [hp, part2_parts])

private def addTwo222 {n : ℕ} (hn : 4 ≤ n) : (n + 2).Partition :=
  Nat.Partition.ofSums (n + 2) (2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (n - 4) 1) (by
    rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul, mul_one]; omega)

private theorem addTwo222_parts {n : ℕ} (hn : 4 ≤ n) :
    (addTwo222 hn).parts = 2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (n - 4) 1 :=
  ofSums_parts_eq (pos_three_cons_rep (by omega) (by omega) (by omega))

private theorem addTwo222_card {n : ℕ} (hn : 4 ≤ n) : (addTwo222 hn).parts.card = n - 1 := by
  rw [addTwo222_parts, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons,
    Multiset.card_replicate]; omega

private theorem addTwo222_largestPart {n : ℕ} (hn : 4 ≤ n) : (addTwo222 hn).largestPart = 2 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega), addTwo222_parts]
  refine ⟨Multiset.mem_cons_self _ _, fun x hx ↦ ?_⟩
  rcases Multiset.mem_cons.mp hx with rfl | hx; · exact le_rfl
  rcases Multiset.mem_cons.mp hx with rfl | hx; · exact le_rfl
  rcases Multiset.mem_cons.mp hx with rfl | hx; · exact le_rfl
  · rw [(Multiset.mem_replicate.mp hx).2]; omega

private theorem add_two_card_gt_n_or {n : ℕ} {π π₁ π₂ : (n + 2).Partition}
    (h1 : π₁.parts = (TauCeti.Nat.Partition.ones (n + 2)).parts)
    (h2 : π₂.parts = (part1 (n + 2) 2 n (by omega) (by omega)).parts) (h : n + 1 ≤ π.parts.card) :
    π = π₁ ∨ π = π₂ :=
  (add_two_card_gt_n h).imp (fun e ↦ Nat.Partition.ext (e.trans h1.symm))
    (fun e ↦ Nat.Partition.ext (e.trans h2.symm))

/-- For `n ≥ 4` and `k ≤ 2`, `PG (3 * n + 2 - k) (2 * n - k) = partCount (n + 2) - 4 - k`. -/
theorem pg_three_mul_add_two_sub_eq_partCount (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ 2) :
    PG (3 * n + 2 - k) (2 * n - k) = partCount (n + 2) - 4 - k := by
  classical
  rw [pg_eq_card_filter_shiftUp (m := n + 2) (by omega) (by omega),
    show partCount (n + 2) - 4 - k = partCount (n + 2) - (k + 4) by omega]
  apply card_filter_eq_partCount_sub
  let π₁ := TauCeti.Nat.Partition.ones (n + 2); let π₂ := part1 (n + 2) 2 n (by omega) (by omega)
  have hc₁ : π₁.parts.card = n + 2 := by
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  have hc₂ : π₂.parts.card = n + 1 := part1_card
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · let π₃ := part1 (n + 2) 4 (n - 2) (by omega) (by omega)
    let π₄ := part2 (n + 2) 2 2 (n - 2) (by omega) (by omega) (by omega)
    have hc₃ : π₃.parts.card = n - 1 := by rw [part1_card]; omega
    have hc₄ : π₄.parts.card = n := by rw [part2_card]; omega
    have heq : (Finset.univ.filter fun π : (n + 2).Partition ↦
        ¬ IsNumSemigroupPartition (shiftUp (3 * n + 2 - 0) (2 * n - 0) π (by omega)
          (π.card_parts_le.trans (by omega)))) = {π₁, π₂, π₄, π₃} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · have hle1 := largestPart_add_card_parts_le π; have hle2 := π.card_parts_le
        rcases (by omega : n + 1 ≤ π.parts.card ∨ π.parts.card = n ∨ π.parts.card = n - 1 ∨
            π.largestPart + 2 * π.parts.card < 2 * n - 0 + 2) with h01 | h2 | h3 | hsm
        · exact (add_two_card_gt_n_or rfl rfl h01).imp id Or.inl
        · rcases parts_eq_of_card_add_two (by omega : π.parts.card + 2 = n + 2) with
              ⟨_, h31⟩ | ⟨_, h22⟩
          · exact absurd (add_two_is_ns_part1 3 (n - 1) hn (by omega) (by omega) (by omega)
              (by omega) h31) hnot
          · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [h22, part2_parts]; rfl))))
        · by_cases hlar : π.largestPart < 4
          · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) (by omega)) hnot
          · exact Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by
              rw [parts_eq_of_largestPart_eq_sub_card_add_one (by omega : 0 < n + 2) (by omega),
                show π.largestPart = 4 by omega, part1_parts,
                show π.parts.card - 1 = n - 2 by omega]))))
        · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) hsm) hnot
      · rintro (rfl | rfl | rfl | rfl)
        · exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
        · exact not_isNumSemigroup_shiftUp_add_two_two_ones hn (by omega)
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part2_largestPart (hb := by omega) le_rfl, hc₄]; omega)
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part1_largestPart (ha := by omega), hc₃]; omega)
    rw [heq]; exact card_four_of_lt (by omega) (by omega) (by omega)
  · let π₃ := part1 (n + 2) 5 (n - 3) (by omega) (by omega)
    let π₄ := part2 (n + 2) 3 2 (n - 3) (by omega) (by omega) (by omega)
    let π₅ := part2 (n + 2) 2 2 (n - 2) (by omega) (by omega) (by omega)
    have hc₃ : π₃.parts.card = n - 2 := by rw [part1_card]; omega
    have hc₄ : π₄.parts.card = n - 1 := by rw [part2_card]; omega
    have hc₅ : π₅.parts.card = n := by rw [part2_card]; omega
    have heq : (Finset.univ.filter fun π : (n + 2).Partition ↦
        ¬ IsNumSemigroupPartition (shiftUp (3 * n + 2 - 1) (2 * n - 1) π (by omega)
          (π.card_parts_le.trans (by omega)))) = {π₁, π₂, π₅, π₄, π₃} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · have hle1 := largestPart_add_card_parts_le π; have hle2 := π.card_parts_le
        rcases (by omega : n + 1 ≤ π.parts.card ∨ π.parts.card = n ∨ π.parts.card = n - 1 ∨
            π.parts.card = n - 2 ∨ π.largestPart + 2 * π.parts.card < 2 * n - 1 + 2) with
            h01 | h2 | h3 | h4 | hsm
        · exact (add_two_card_gt_n_or rfl rfl h01).imp id Or.inl
        · rcases parts_eq_of_card_add_two (by omega : π.parts.card + 2 = n + 2) with
              ⟨_, h31⟩ | ⟨_, h22⟩
          · exact absurd (add_two_is_ns_part1 3 (n - 1) hn (by omega) (by omega) (by omega)
              (by omega) h31) hnot
          · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [h22, part2_parts]; rfl))))
        · rcases parts_eq_of_card_add_three (by omega : π.parts.card + 3 = n + 2) with
              ⟨_, h41⟩ | ⟨_, h32⟩ | ⟨_, h222⟩
          · exact absurd (add_two_is_ns_part1 4 (n - 2) hn (by omega) (by omega) (by omega)
              (by omega) h41) hnot
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (Nat.Partition.ext (by rw [h32, part2_parts]; rfl)))))
          · refine absurd (isNumSemigroup_shiftUp_congr (μ₂ := addTwo222 hn)
              (hc₂ := by rw [addTwo222_card]; omega) ?_ (by rw [h222, addTwo222_parts]; rfl)) hnot
            apply isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega)
            rw [addTwo222_largestPart, addTwo222_card]; omega
        · by_cases hlar : π.largestPart < 5
          · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) (by omega)) hnot
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by
              rw [parts_eq_of_largestPart_eq_sub_card_add_one (by omega : 0 < n + 2) (by omega),
                show π.largestPart = 5 by omega, part1_parts,
                show π.parts.card - 1 = n - 3 by omega])))))
        · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) hsm) hnot
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
        · exact not_isNumSemigroup_shiftUp_add_two_two_ones hn (by omega)
        · apply two_mul_mult_mem_betaSet_not_isNumSemigroup
          set p₅ := shiftUp (3 * n + 2 - 1) (2 * n - 1) π₅ (by omega) (by rw [hc₅]; omega)
          have hp5 : p₅.parts = 3 ::ₘ 3 ::ₘ
              (Multiset.replicate (n - 2) 2 + Multiset.replicate (n - 1) 1) := by
            rw [shiftUp_parts, shiftUpParts, part2_parts, Multiset.card_cons, Multiset.card_cons,
              Multiset.card_replicate, show 2 * n - 1 - (n - 2 + 1 + 1) = n - 1 by omega,
              Multiset.map_cons, Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add,
              Multiset.cons_add]
          have hmem5 := (firstColHook_one_of_two_gt_two hp5 (by omega) le_rfl (fun x hx ↦
            Multiset.mem_add.mp hx |>.elim (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2])
              (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; omega))).2.2
          rw [show p₅.parts.card = 2 * n - 1 by rw [← genus_def, genus_shiftUp]] at hmem5
          rw [show mult p₅ = n by rw [mult_shiftUp, hc₅]; omega,
            show 2 * n = 3 + (2 * n - 1) - 2 by omega]; exact hmem5
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part2_largestPart (hb := by omega) (by omega), hc₄]; omega)
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part1_largestPart (ha := by omega), hc₃]; omega)
    rw [heq]; exact card_five_of_lt (by omega) (by omega) (by omega) (by omega)
  · let π₃ := part1 (n + 2) 6 (n - 4) (by omega) (by omega)
    let π₄ := part2 (n + 2) 4 2 (n - 4) (by omega) (by omega) (by omega)
    let π₅ := addTwo222 hn
    let π₆ := part1 (n + 2) 3 (n - 1) (by omega) (by omega)
    have hc₃ : π₃.parts.card = n - 3 := by rw [part1_card]; omega
    have hc₄ : π₄.parts.card = n - 2 := by rw [part2_card]; omega
    have hc₅ : π₅.parts.card = n - 1 := addTwo222_card hn
    have hc₆ : π₆.parts.card = n := by rw [part1_card]; omega
    have heq : (Finset.univ.filter fun π : (n + 2).Partition ↦
        ¬ IsNumSemigroupPartition (shiftUp (3 * n + 2 - 2) (2 * n - 2) π (by omega)
          (π.card_parts_le.trans (by omega)))) = {π₁, π₂, π₆, π₅, π₄, π₃} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · have hle1 := largestPart_add_card_parts_le π; have hle2 := π.card_parts_le
        rcases (by omega : n + 1 ≤ π.parts.card ∨ π.parts.card = n ∨ π.parts.card = n - 1 ∨
            π.parts.card = n - 2 ∨ π.parts.card = n - 3 ∨
            π.largestPart + 2 * π.parts.card < 2 * n - 2 + 2) with
            h01 | h2 | h3 | h4 | h5 | hsm
        · exact (add_two_card_gt_n_or rfl rfl h01).imp id Or.inl
        · rcases parts_eq_of_card_add_two (by omega : π.parts.card + 2 = n + 2) with
              ⟨_, h31⟩ | ⟨_, h22⟩
          · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [h31, part1_parts]; rfl))))
          · exact absurd (add_two_is_ns_part2 2 2 (n - 2) hn (by omega) le_rfl le_rfl (by omega)
              (by omega) h22) hnot
        · rcases parts_eq_of_card_add_three (by omega : π.parts.card + 3 = n + 2) with
              ⟨_, h41⟩ | ⟨_, h32⟩ | ⟨_, h222⟩
          · exact absurd (add_two_is_ns_part1 4 (n - 2) hn (by omega) (by omega) (by omega)
              (by omega) h41) hnot
          · exact absurd (add_two_is_ns_part2 3 2 (n - 3) hn (by omega) le_rfl (by omega)
              (by omega) (by omega) h32) hnot
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (Nat.Partition.ext (by rw [h222, addTwo222_parts]; rfl)))))
        · by_cases hlar : π.largestPart < 4
          · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) (by omega)) hnot
          · rcases parts_eq_of_card_add_four_of_four_le_largestPart
                (by omega : π.parts.card + 4 = n + 2) (not_lt.mp hlar) with h51 | ⟨_, h42⟩
            · exact absurd (add_two_is_ns_part1 5 (n - 3) hn (by omega) (by omega) (by omega)
                (by omega) (by rw [h51, show π.parts.card - 1 = n - 3 by omega])) hnot
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by
                rw [h42, part2_parts, show π.parts.card - 2 = n - 4 by omega]))))))
        · by_cases hlar : π.largestPart < 6
          · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) (by omega)) hnot
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by
              rw [parts_eq_of_largestPart_eq_sub_card_add_one (by omega : 0 < n + 2) (by omega),
                show π.largestPart = 6 by omega, part1_parts,
                show π.parts.card - 1 = n - 4 by omega]))))))
        · exact absurd (isNumSemigroup_shiftUp_add_two_of_frob_lt hn (by omega) hsm) hnot
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact not_isNumSemigroup_shiftUp_ones (by omega) (by omega) (by omega) (by omega)
        · exact not_isNumSemigroup_shiftUp_add_two_two_ones hn (by omega)
        · apply two_mul_mult_mem_betaSet_not_isNumSemigroup
          set p₆ := shiftUp (3 * n + 2 - 2) (2 * n - 2) π₆ (by omega) (by rw [hc₆]; omega)
          have hm6 : mult p₆ = n - 1 := by rw [mult_shiftUp, hc₆]; omega
          have hcnt2 : p₆.parts.count 2 = n - 1 := by
            rw [shiftUp_parts, shiftUpParts, part1_parts, Multiset.card_cons,
              Multiset.card_replicate, show 2 * n - 2 - (n - 1 + 1) = n - 2 by omega,
              Multiset.map_cons, Multiset.map_replicate, Multiset.cons_add,
              Multiset.count_cons_of_ne (by omega), count_two_rep_two_one]
          rw [hm6]
          exact mem_betaSet_between_mult_and_k p₆ (by rw [hm6]; omega) (by rw [hm6, hcnt2]; omega)
        · exact add_two_not_ns_of_frob hn (by omega) (by rw [addTwo222_largestPart, hc₅]; omega)
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part2_largestPart (hb := by omega) (by omega), hc₄]; omega)
        · exact add_two_not_ns_of_frob hn (by omega)
            (by rw [part1_largestPart (ha := by omega), hc₃]; omega)
    rw [heq]; exact card_six_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)

/-- For `n ≥ 4` and `k ≤ 2`, `PG (3 * n + 2 - k) (2 * n - k) = bCount n - k`. -/
theorem pg_three_mul_add_two_sub (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ 2) :
    PG (3 * n + 2 - k) (2 * n - k) = bCount n - k := by
  rw [pg_three_mul_add_two_sub_eq_partCount n k hn hk, bCount_eq_partCount_sub_four n hn]

/-- Counterexample witnessing `PG (3 * n + 2 - k) (2 * n - k) ≠ bCount n - (k + 2)` at `n = 4`,
`k = 0`, where both `(7, 1^7)` and `(6, 2, 1^6)` belong to `PGSet 14 8`. -/
theorem erratum_thm3_counterexample :
    PG (3 * 4 + 2 - 0) (2 * 4 - 0) ≠ bCount 4 - (0 + 2) ∧
    (∃ p₁ p₂ : (3 * 4 + 2 - 0).Partition, p₁ ≠ p₂ ∧ p₁.parts = 7 ::ₘ Multiset.replicate 7 1 ∧
      p₂.parts = 6 ::ₘ 2 ::ₘ Multiset.replicate 6 1 ∧
      p₁ ∈ PGSet (3 * 4 + 2 - 0) (2 * 4 - 0) ∧ p₂ ∈ PGSet (3 * 4 + 2 - 0) (2 * 4 - 0)) := by
  have hpg := pg_three_mul_add_two_sub 4 0 (by omega) (by omega)
  let π₀ := part2 (4 + 2) 2 2 2 (by omega) (by omega) (by omega)
  have hmem₀ : π₀ ∈ boxedSet 4 := by
    rw [mem_boxedSet, part2_parts]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx <;> [omega; skip]
    rcases Multiset.mem_cons.mp hx with rfl | hx <;> [omega; rw [(Multiset.mem_replicate.mp hx).2]]
    omega
  have hbpos : 0 < bCount 4 := Finset.card_pos.mpr ⟨π₀, hmem₀⟩
  refine ⟨by rw [hpg]; omega, ?_⟩
  let p₁ := part1 (3 * 4 + 2 - 0) 7 7 (by omega) (by omega)
  let p₂ := part2 (3 * 4 + 2 - 0) 6 2 6 (by omega) (by omega) (by omega)
  refine ⟨p₁, p₂, fun h ↦ ?_, part1_parts, part2_parts, ?_, ?_⟩
  · have hc := congrArg (fun p : (3 * 4 + 2 - 0).Partition ↦ p.parts.count 7) h
    simp only [p₁, p₂, part1_parts, part2_parts, Multiset.count_cons, Multiset.count_replicate]
      at hc; split_ifs at hc <;> omega
  · rw [mem_PGSet]; refine ⟨?_, by rw [genus_def, part1_card]⟩
    have hπ1 : p₁ = shiftUp 14 8 (Nat.Partition.indiscrete 6) (by omega)
        (by rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]; omega) :=
      Nat.Partition.ext (by
        rw [part1_parts, shiftUp_parts, shiftUpParts, Nat.Partition.indiscrete_parts (by omega)]
        simp only [Multiset.map_singleton, Multiset.card_singleton, Multiset.singleton_add])
    rw [hπ1]; exact isNumSemigroupPartition_of_frob_lt_two_mul_mult (by
      rw [frob_shiftUp (by omega), mult_shiftUp, Nat.Partition.indiscrete_parts (by omega),
        Multiset.card_singleton, Nat.Partition.largestPart_indiscrete]; omega)
  · rw [mem_PGSet]; refine ⟨?_, by rw [genus_def, part2_card]⟩
    have hπ2 : p₂ = shiftUp 14 8 (part1 (4 + 2) 5 1 (by omega) (by omega)) (by omega)
        (by rw [part1_card]; omega) := Nat.Partition.ext (by
      rw [part2_parts, shiftUp_parts, shiftUpParts, part1_parts, Multiset.card_cons,
        Multiset.card_replicate, Multiset.map_cons, Multiset.map_replicate,
        show Multiset.replicate 1 (1 + 1) = {2} from rfl, Multiset.cons_add,
        Multiset.singleton_add])
    rw [hπ2]; exact isNumSemigroup_shiftUp_part1 5 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Counterexample witnessing that `partCount (n + 2) - 6 - k` differs from
`PG (3 * n + 2 - k) (2 * n - k)` at `n = 4, k = 0`. -/
theorem erratum_cor4_counterexample :
    PG (3 * 4 + 2 - 0) (2 * 4 - 0) ≠ partCount (4 + 2) - 6 - 0 := by
  have := pg_three_mul_add_two_sub 4 0 (by omega) (by omega)
  have := bCount_eq_partCount_sub_four 4 (by omega)
  have := erratum_thm3_counterexample.1; omega

/-! ### Part 6: Difference recurrence for `PG` -/

private theorem cons_two_cons_one_counts {m m' : ℕ} {μ : m'.Partition} {p : m.Partition}
    (hp : p.parts = 2 ::ₘ 1 ::ₘ μ.parts) :
    (p.parts.filter (2 < ·)).card = (μ.parts.filter (2 < ·)).card ∧
    p.parts.count 2 = μ.parts.count 2 + 1 ∧ p.parts.count 1 = μ.parts.count 1 + 1 ∧
    p.parts.card = μ.parts.card + 2 :=
  ⟨by rw [hp, Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)],
    by rw [hp, Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega)],
    by rw [hp, Multiset.count_cons_of_ne (by omega), Multiset.count_cons_self],
    by rw [hp, Multiset.card_cons, Multiset.card_cons]⟩

private theorem hook_gt_idx_lt_two_card {m : ℕ} (q : m.Partition) {i : ℕ}
    (hi : i < (YoungDiagram.ofPartition q).colLen 0)
    (ht : mult q + q.parts.count 2 + 1 < (YoungDiagram.ofPartition q).rowLen i + q.parts.card - i) :
    i < (q.parts.filter (2 < ·)).card := by
  have hi_card : i < q.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
  have htot := parts_decomp_count q; rw [mult_def] at ht; by_contra! hge
  rcases Nat.lt_or_ge i ((q.parts.filter (2 < ·)).card + q.parts.count 2) with hab | hab
  · have := (rowLen_cases_of_partition q i).2.1 hge hab; omega
  · have := (rowLen_cases_of_partition q i).2.2 hab hi_card; omega

private theorem mem_betaSet_cons_two_cons_one_iff {m m' : ℕ} {μ : m'.Partition} {p : m.Partition}
    (hp : p.parts = 2 ::ₘ 1 ::ₘ μ.parts) {t : ℕ} (ht : mult μ + μ.parts.count 2 + 2 ≤ t) :
    t ∈ μ.betaSet ↔ t + 2 ∈ p.betaSet := by
  obtain ⟨ha_eq, _, hc_eq, hg_eq⟩ := cons_two_cons_one_counts hp
  have htot := parts_decomp_count μ; have htot_p := parts_decomp_count p
  have hcol_eq : ∀ j, 2 ≤ j → (YoungDiagram.ofPartition p).colLen j =
      (YoungDiagram.ofPartition μ).colLen j := fun j hj ↦ by
    rw [YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition, hp,
      Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
  have hrow_eq : ∀ i, i < (μ.parts.filter (2 < ·)).card →
      (YoungDiagram.ofPartition p).rowLen i = (YoungDiagram.ofPartition μ).rowLen i := fun i hi ↦ by
    have hrμ := (rowLen_cases_of_partition μ i).1 hi
    have hrp := (rowLen_cases_of_partition p i).1 (by rw [ha_eq]; exact hi)
    have hlt : ∀ j, j < (YoungDiagram.ofPartition p).rowLen i ↔
        j < (YoungDiagram.ofPartition μ).rowLen i := fun j ↦ by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · exact iff_of_true (by omega) (by omega)
      · rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hcol_eq j hj]
    exact le_antisymm (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mp h))
      (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mpr h))
  rw [Nat.Partition.betaSet_def, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff,
    YoungDiagram.mem_betaSet_iff]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
  · have hi_card : i < μ.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition] at heq
    have ha := hook_gt_idx_lt_two_card μ hi (by omega)
    have hip : i < (YoungDiagram.ofPartition p).colLen 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hg_eq]; omega
    exact ⟨i, hip, by rw [YoungDiagram.firstColHook_eq_rowLen_add hip,
      YoungDiagram.colLen_zero_ofPartition, hg_eq, hrow_eq i ha]; omega⟩
  · have hi_card : i < p.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
    rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition] at heq
    have hmp : mult p = mult μ + 1 := by rw [mult_def, mult_def, hc_eq]
    have ha : i < (μ.parts.filter (2 < ·)).card := by
      rw [← ha_eq]; exact hook_gt_idx_lt_two_card p hi (by omega)
    have hiμ : i < (YoungDiagram.ofPartition μ).colLen 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition]; omega
    exact ⟨i, hiμ, by rw [YoungDiagram.firstColHook_eq_rowLen_add hiμ,
      YoungDiagram.colLen_zero_ofPartition, ← hrow_eq i ha]; omega⟩

private theorem k_notMem_betaSet {m : ℕ} (μ : m.Partition) :
    mult μ + μ.parts.count 2 + 1 ∉ μ.betaSet := by
  rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]; rintro ⟨i, hi, heq⟩
  have hi_card : i < μ.parts.card := by rwa [← YoungDiagram.colLen_zero_ofPartition]
  rw [YoungDiagram.firstColHook_eq_rowLen_add hi, YoungDiagram.colLen_zero_ofPartition,
    mult_def] at heq
  have htot := parts_decomp_count μ
  rcases Nat.lt_or_ge i (μ.parts.filter (2 < ·)).card with ha | ha
  · have := (rowLen_cases_of_partition μ i).1 ha; omega
  · rcases Nat.lt_or_ge i ((μ.parts.filter (2 < ·)).card + μ.parts.count 2) with hab | hab
    · have := (rowLen_cases_of_partition μ i).2.1 ha hab; omega
    · have := (rowLen_cases_of_partition μ i).2.2 hab hi_card; omega

private theorem frob_lt_mult_add_k {m : ℕ} (hm : 0 < m) (q : m.Partition)
    (hm2 : m + 2 ≤ 2 * q.parts.card) : frob q < mult q + (mult q + q.parts.count 2 + 1) := by
  obtain ⟨_, _, hlar, hlar0⟩ := sum_decomp_bound q
  rw [frob_eq_largestPart_add_card_sub_one hm, mult_def]; have htot := parts_decomp_count q
  rcases Nat.eq_zero_or_pos (q.parts.filter (2 < ·)).card with ha0 | ha
  · have := hlar0 ha0; omega
  · have := hlar ha; omega

private theorem isNumSemigroupPartition_cons_two_cons_one_iff {j n : ℕ} (hn : j + 5 ≤ n)
    {μ : (3 * (n - 1) + 2 - j).Partition} {p : (3 * n + 2 - j).Partition}
    (hp : p.parts = 2 ::ₘ 1 ::ₘ μ.parts) (hcard : μ.parts.card = 2 * (n - 1) - j) :
    IsNumSemigroupPartition p ↔ IsNumSemigroupPartition μ := by
  obtain ⟨_, _, hc_eq, hg_eq⟩ := cons_two_cons_one_counts hp
  have htot := parts_decomp_count μ; have htot_p := parts_decomp_count p
  obtain ⟨hsum_μ, h3_μ, _, _⟩ := sum_decomp_bound μ
  by_cases hc0 : μ.parts.count 1 = 0
  · refine iff_of_false ?_ fun hns ↦ absurd (Multiset.count_pos.mpr
        (one_mem_parts_of_isNumSemigroupPartition (by omega) hns)) (by omega)
    apply two_mul_mult_mem_betaSet_not_isNumSemigroup
    have hm_p : mult p = 2 := by rw [mult_def, hc_eq, hc0]
    rw [hm_p]; exact mem_betaSet_between_mult_and_k p (by omega) (by omega)
  · have hc_pos : 1 ≤ μ.parts.count 1 := Nat.pos_of_ne_zero hc0
    rw [isNumSemigroupPartition_iff_two_mul_mult_notMem ⟨mult p + p.parts.count 2 + 1,
        by rw [mult_def]; omega, fun z hz1 hz2 ↦ mem_betaSet_between_mult_and_k p hz1 (by omega),
        frob_lt_mult_add_k (by omega) p (by omega)⟩,
      isNumSemigroupPartition_iff_two_mul_mult_notMem ⟨mult μ + μ.parts.count 2 + 1,
        by rw [mult_def]; omega, fun z hz1 hz2 ↦ mem_betaSet_between_mult_and_k μ hz1 (by omega),
        frob_lt_mult_add_k (by omega) μ (by omega)⟩]
    have hm_μ := mult_def μ; have hm_p : mult p = μ.parts.count 1 + 2 := by rw [mult_def, hc_eq]
    rcases lt_trichotomy (μ.parts.count 1) (μ.parts.count 2) with hlt | heq | hgt
    · exact iff_of_false (not_not.mpr (mem_betaSet_between_mult_and_k p (by omega) (by omega)))
        (not_not.mpr (mem_betaSet_between_mult_and_k μ (by omega) (by omega)))
    · have hnot_μ := k_notMem_betaSet μ; have hnot_p := k_notMem_betaSet p
      rw [show mult μ + μ.parts.count 2 + 1 = 2 * mult μ by omega] at hnot_μ
      rw [show mult p + p.parts.count 2 + 1 = 2 * mult p by omega] at hnot_p
      exact iff_of_true hnot_p hnot_μ
    · have hshift := mem_betaSet_cons_two_cons_one_iff hp (t := 2 * mult μ) (by omega)
      rw [show 2 * mult μ + 2 = 2 * mult p by omega] at hshift; exact not_congr hshift.symm

private theorem erase_two_one_parts {N N' : ℕ} (hN : N' + 3 = N) {p : N.Partition}
    (hns : IsNumSemigroupPartition p) (h2 : 2 ∈ p.parts) :
    1 ∈ p.parts.erase 2 ∧ ((p.parts.erase 2).erase 1).sum = N' ∧
      p.parts = 2 ::ₘ 1 ::ₘ ((p.parts.erase 2).erase 1) := by
  have h1e : 1 ∈ p.parts.erase 2 := (Multiset.mem_erase_of_ne (by omega)).mpr
    (one_mem_parts_of_isNumSemigroupPartition (by omega) hns)
  have hsp : p.parts = 2 ::ₘ 1 ::ₘ ((p.parts.erase 2).erase 1) := by
    rw [Multiset.cons_erase h1e, Multiset.cons_erase h2]
  have hs := congrArg Multiset.sum hsp
  rw [p.parts_sum, Multiset.sum_cons, Multiset.sum_cons] at hs
  exact ⟨h1e, by omega, hsp⟩

private theorem ofSums_erase_two_one_parts {N N' : ℕ} {p : N.Partition}
    (hsum : ((p.parts.erase 2).erase 1).sum = N') :
    (Nat.Partition.ofSums N' ((p.parts.erase 2).erase 1) hsum).parts = (p.parts.erase 2).erase 1 :=
  ofSums_parts_eq fun _ hx ↦ p.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))

/-- Addition form of the genus recurrence: for `j + 5 ≤ n`,
`PG (3 * n + 2 - j) (2 * n - j) = PG (3 * (n - 1) + 2 - j) (2 * (n - 1) - j) + pBar (n + 2)`. -/
theorem pg_recurrence_add (j n : ℕ) (hn : j + 5 ≤ n) :
    PG (3 * n + 2 - j) (2 * n - j) =
      PG (3 * (n - 1) + 2 - j) (2 * (n - 1) - j) + pBar (n + 2) := by
  classical
  let N := 3 * n + 2 - j; let G := 2 * n - j
  let N' := 3 * (n - 1) + 2 - j; let G' := 2 * (n - 1) - j
  have hNN' : N' + 3 = N := by dsimp only [N, N']; omega
  change PG N G = PG N' G' + pBar (n + 2)
  rw [PG_def, ← Finset.card_filter_add_card_filter_not (fun p : N.Partition ↦ (2 : ℕ) ∈ p.parts)
    (s := PGSet N G)]
  congr 1
  · rw [PG_def]
    refine Finset.card_bij (fun p hp ↦ Nat.Partition.ofSums N' ((p.parts.erase 2).erase 1)
        (erase_two_one_parts hNN' (mem_PGSet.mp (Finset.mem_filter.mp hp).1).1
          (Finset.mem_filter.mp hp).2).2.1) ?_ ?_ ?_
    · intro p hp; have hp_mem := mem_PGSet.mp (Finset.mem_filter.mp hp).1
      obtain ⟨_, hsum, hsp⟩ := erase_two_one_parts hNN' hp_mem.1 (Finset.mem_filter.mp hp).2
      let μ := Nat.Partition.ofSums N' ((p.parts.erase 2).erase 1) hsum
      have hμ_parts := ofSums_erase_two_one_parts hsum
      have hsplit : p.parts = 2 ::ₘ 1 ::ₘ μ.parts := by rw [hμ_parts]; exact hsp
      have hcard_μ : μ.parts.card = G' := by
        have hc := congrArg Multiset.card hsplit
        rw [← genus_def, hp_mem.2, Multiset.card_cons, Multiset.card_cons] at hc; omega
      exact mem_PGSet.mpr ⟨(isNumSemigroupPartition_cons_two_cons_one_iff hn hsplit hcard_μ).mp
        hp_mem.1, by rw [genus_def, hcard_μ]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := erase_two_one_parts hNN'
        (mem_PGSet.mp (Finset.mem_filter.mp hp₁).1).1 (Finset.mem_filter.mp hp₁).2
      have h2 := erase_two_one_parts hNN'
        (mem_PGSet.mp (Finset.mem_filter.mp hp₂).1).1 (Finset.mem_filter.mp hp₂).2
      have heq_parts := congrArg (fun μ : N'.Partition ↦ μ.parts) heq
      rw [ofSums_erase_two_one_parts h1.2.1, ofSums_erase_two_one_parts h2.2.1] at heq_parts
      exact Nat.Partition.ext (by rw [h1.2.2, h2.2.2, heq_parts])
    · intro μ hμ; rcases mem_PGSet.mp hμ with ⟨hns_μ, hgen_μ⟩; rw [genus_def] at hgen_μ
      let p : N.Partition := Nat.Partition.ofSums N (2 ::ₘ 1 ::ₘ μ.parts)
        (by rw [Multiset.sum_cons, Multiset.sum_cons, μ.parts_sum]; omega)
      have hp_parts : p.parts = 2 ::ₘ 1 ::ₘ μ.parts := ofSums_parts_eq fun x hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | hx; · exact Nat.zero_lt_succ 1
        rcases Multiset.mem_cons.mp hx with rfl | hx; · exact Nat.one_pos
        · exact μ.parts_pos hx
      refine ⟨p, Finset.mem_filter.mpr ⟨mem_PGSet.mpr
          ⟨(isNumSemigroupPartition_cons_two_cons_one_iff hn hp_parts hgen_μ).mpr hns_μ, by
            rw [genus_def, hp_parts, Multiset.card_cons, Multiset.card_cons, hgen_μ]; omega⟩,
          by rw [hp_parts]; exact Multiset.mem_cons_self _ _⟩,
        Nat.Partition.ext (by rw [ofSums_erase_two_one_parts, hp_parts]; simp)⟩
  · rw [pBar_def]
    refine Finset.card_bij (fun p hp ↦ shiftDown (n + 2) p (by
        have hmem := mem_PGSet.mp (Finset.mem_filter.mp hp).1
        rw [genus_def] at hmem; omega)) ?_ ?_ ?_
    · intro p hp; have hnot2 := (Finset.mem_filter.mp hp).2
      rw [mem_noOnesSet, shiftDown_parts, shiftDownParts, Multiset.mem_map]
      rintro ⟨y, hy, hy1⟩
      have hy_m := Multiset.mem_filter.mp hy; have : y ≠ 2 := fun h ↦ hnot2 (h ▸ hy_m.1); omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_PGSet.mp (Finset.mem_filter.mp hp₁).1
      have h2 := mem_PGSet.mp (Finset.mem_filter.mp hp₂).1; rw [genus_def] at h1 h2
      have heq' := congrArg (fun π : (n + 2).Partition ↦
        shiftUp N G π (by omega) (π.card_parts_le.trans (by omega))) heq
      rwa [shiftUp_shiftDown p₁ h1.2 (by omega) _ _, shiftUp_shiftDown p₂ h2.2 (by omega) _ _] at
        heq'
    · intro π hπ; rw [mem_noOnesSet] at hπ
      have h2ge : ∀ x ∈ π.parts, 2 ≤ x := fun x hx ↦ by
        have := π.parts_pos hx; have : x ≠ 1 := fun h1 ↦ hπ (h1 ▸ hx); omega
      have hcard_pos : 1 ≤ π.parts.card := by
        by_contra! h0; have hc0 : π.parts.card = 0 := by omega
        have := π.parts_sum; rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero] at this; omega
      have h2s : π.parts.card * 2 ≤ π.parts.sum := π.parts.card_nsmul_le_sum (a := 2) h2ge
      rw [π.parts_sum] at h2s
      let p : N.Partition := shiftUp N G π (by omega) (π.card_parts_le.trans (by omega))
      have hnot2 : 2 ∉ p.parts := by
        rw [shiftUp_parts, shiftUpParts, Multiset.mem_add]; rintro (h | h)
        · rcases Multiset.mem_map.mp h with ⟨y, hy, hy2⟩; have := h2ge y hy; omega
        · have := (Multiset.mem_replicate.mp h).2; omega
      have hlar_bound : π.largestPart + 2 * (π.parts.card - 1) ≤ n + 2 := by
        obtain ⟨rest, _, hsum, _, hsplit⟩ := exists_erase_largestPart (by omega : 0 < n + 2) π
        have h2r : rest.card * 2 ≤ rest.sum := rest.card_nsmul_le_sum (a := 2) fun x hx ↦
          h2ge x (by rw [hsplit]; exact Multiset.mem_cons_of_mem hx)
        have := π.largestPart_le; omega
      have hns : IsNumSemigroupPartition p := isNumSemigroupPartition_of_frob_lt_two_mul_mult
        (by rw [frob_shiftUp (by omega), mult_shiftUp]; omega)
      exact ⟨p, Finset.mem_filter.mpr ⟨mem_PGSet.mpr ⟨hns, genus_shiftUp N G π _ _⟩, hnot2⟩,
        shiftDown_shiftUp π (by omega) _ _⟩

/-- Difference form of the genus recurrence: for `j + 5 ≤ n`,
`PG (3 * n + 2 - j) (2 * n - j) - PG (3 * (n - 1) + 2 - j) (2 * (n - 1) - j) = pBar (n + 2)`. -/
theorem pg_recurrence (j n : ℕ) (hn : j + 5 ≤ n) :
    PG (3 * n + 2 - j) (2 * n - j) - PG (3 * (n - 1) + 2 - j) (2 * (n - 1) - j) = pBar (n + 2) := by
  rw [pg_recurrence_add j n hn]; exact Nat.add_sub_cancel_left _ _

end Papers.arxiv_2302_08391
