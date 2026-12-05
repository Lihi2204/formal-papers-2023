module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.GlaisherBijection

/-!
# Combinatorial Franklin Bijection and Partition Theorem

Explicit combinatorial bijection proving Franklin's partition theorem in
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li). Combining Glaisher's merge-split bijection
`glaisherContractParts` / `glaisherExpandParts` on $r$-regular and $r$-strict pieces with Euclidean
division of part multiplicities modulo $r$ yields `franklinEquiv` and
`card_distinctMultiplesParts_eq_card_distinctRepeatingParts`.

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Partition classes: `distinctMultiplesParts`, `distinctRepeatingParts`,
  `mem_distinctRepeatingParts_iff_exists`.
* Explicit Franklin bijection and theorem: `franklinForwardParts`, `franklinBackwardParts`,
  `franklinEquiv`, `card_distinctMultiplesParts_eq_card_distinctRepeatingParts`.
* Sharpness and benchmark witness: `franklinEquiv_example_eight_three_one`,
  `card_distinctMultiplesParts_ne_card_distinctRepeatingParts_zero`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, lines 134--136):
    `distinctMultiplesParts`, `distinctRepeatingParts`, `mem_distinctRepeatingParts_iff_exists`,
    `franklinEquiv`, `card_distinctMultiplesParts_eq_card_distinctRepeatingParts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators

/-! ### Section 1: Partition Classes and Multiset Helpers -/

private theorem multiset_sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ a ∈ s, f a).sum = ∑ a ∈ s, (f a).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

private theorem multiset_count_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ)
    (x : ℕ) : (∑ a ∈ s, f a).count x = ∑ a ∈ s, (f a).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

private theorem mem_finset_sum_multiset {α : Type*} {s : Finset α} {f : α → Multiset ℕ}
    {x : ℕ} : x ∈ ∑ a ∈ s, f a ↔ ∃ a ∈ s, x ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private theorem count_sum_replicate_of_inj (s : Finset ℕ) (c g : ℕ → ℕ)
    (hg : Function.Injective g) (a : ℕ) :
    (∑ t ∈ s, Multiset.replicate (c t) (g t)).count (g a) = if a ∈ s then c a else 0 := by
  rw [multiset_count_finset_sum]; split_ifs with ha
  · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Multiset.count_replicate, hg.ne hba])
      (fun hna ↦ absurd ha hna), Multiset.count_replicate_self]
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ a := fun hba ↦ ha (hba ▸ hb)
    simp [Multiset.count_replicate, hg.ne hne]

private theorem count_sum_toFinset_replicate (s : Multiset ℕ) (c : ℕ → ℕ)
    (hc : ∀ t, t ∉ s → c t = 0) (a : ℕ) :
    (∑ t ∈ s.toFinset, Multiset.replicate (c t) t).count a = c a := by
  rw [count_sum_replicate_of_inj s.toFinset c (fun x ↦ x) Function.injective_id a]
  by_cases ha : a ∈ s.toFinset
  · simp [ha]
  · simp [ha, hc a (Multiset.mem_toFinset.not.mp ha)]

/-- The finset of partitions of $n$ in which $j$ distinct part sizes are divisible by $r$. -/
def distinctMultiplesParts (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.toFinset.filter (r ∣ ·)).card = j

/-- Definitional unfolding of `distinctMultiplesParts`. -/
theorem distinctMultiplesParts_def (n r j : ℕ) : distinctMultiplesParts n r j =
    Finset.univ.filter fun p ↦ (p.parts.toFinset.filter (r ∣ ·)).card = j := by rfl

@[simp, grind =] theorem mem_distinctMultiplesParts {n r j : ℕ} {p : n.Partition} :
    p ∈ distinctMultiplesParts n r j ↔ (p.parts.toFinset.filter (r ∣ ·)).card = j := by
  simp [distinctMultiplesParts_def]

/-- The finset of partitions of $n$ in which $j$ distinct parts occur at least $r$ times each (and
all remaining integers occur fewer than $r$ times). -/
def distinctRepeatingParts (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).card = j

/-- Definitional unfolding of `distinctRepeatingParts`. -/
theorem distinctRepeatingParts_def (n r j : ℕ) : distinctRepeatingParts n r j =
    Finset.univ.filter fun p ↦
      (p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).card = j := by rfl

@[simp, grind =] theorem mem_distinctRepeatingParts {n r j : ℕ} {p : n.Partition} :
    p ∈ distinctRepeatingParts n r j ↔
      (p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).card = j := by
  simp [distinctRepeatingParts_def]

/-- Explicit subset characterization of `distinctRepeatingParts n r j` for $0 < r$: a partition $p$
belongs to `distinctRepeatingParts n r j` if and only if there is a $j$-element subset $S$ of its
distinct parts whose members each occur at least $r$ times while all integers outside $S$ occur at
most $r - 1$ times. -/
theorem mem_distinctRepeatingParts_iff_exists {n r j : ℕ} (hr : 0 < r) {p : n.Partition} :
    p ∈ distinctRepeatingParts n r j ↔
      ∃ S ⊆ p.parts.toFinset, S.card = j ∧
        (∀ t ∈ S, r ≤ p.parts.count t) ∧ ∀ t, t ∉ S → p.parts.count t ≤ r - 1 := by
  rw [mem_distinctRepeatingParts]; constructor
  · intro hcard
    refine ⟨p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t, Finset.filter_subset _ _, hcard,
      fun t ht ↦ (Finset.mem_filter.mp ht).2, fun t ht ↦ (Nat.le_sub_one_iff_lt hr).mpr ?_⟩
    by_cases hmem : t ∈ p.parts.toFinset
    · exact Nat.lt_of_not_ge fun hle ↦ ht (Finset.mem_filter.mpr ⟨hmem, hle⟩)
    · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hmem)]; exact hr
  · rintro ⟨S, hS_sub, rfl, hge, hle⟩
    suffices (p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t) = S by rw [this]
    ext t; rw [Finset.mem_filter]
    refine ⟨fun ⟨_, ht_ge⟩ ↦ ?_, fun htS ↦ ⟨hS_sub htS, hge t htS⟩⟩
    by_contra ht_not; have ht_lt := (Nat.le_sub_one_iff_lt hr).mp (hle t ht_not); omega

/-! ### Section 2: Explicit Franklin Forward and Inverse Maps -/

/-- Multiset-level forward Franklin map: applies `glaisherContractParts r` to `s.filter (¬ r ∣ ·)`
and replaces each multiple $r \cdot t$ in `s.filter (r ∣ ·)` by $r$ copies of $t$. -/
def franklinForwardParts (r : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  glaisherContractParts r (s.filter (¬ r ∣ ·)) +
    ((s.filter (r ∣ ·)).map (· / r)).bind (Multiset.replicate r)

/-- Definitional unfolding of `franklinForwardParts`. -/
theorem franklinForwardParts_def (r : ℕ) (s : Multiset ℕ) : franklinForwardParts r s =
    glaisherContractParts r (s.filter (¬ r ∣ ·)) +
      ((s.filter (r ∣ ·)).map (· / r)).bind (Multiset.replicate r) := by rfl

/-- Multiset-level inverse Franklin map: decomposes the multiplicity of each distinct part $t$ of
$v$ modulo $r$, applies `glaisherExpandParts r` to the remainder piece, and coalesces each group
of $r$ copies of $t$ into one part $r \cdot t$. -/
def franklinBackwardParts (r : ℕ) (v : Multiset ℕ) : Multiset ℕ :=
  glaisherExpandParts r (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t) +
    ∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t)

/-- Definitional unfolding of `franklinBackwardParts`. -/
theorem franklinBackwardParts_def (r : ℕ) (v : Multiset ℕ) : franklinBackwardParts r v =
    glaisherExpandParts r (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t) +
      ∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t) := by rfl

private theorem pos_of_mem_glaisherExpandParts {r : ℕ} (hr2 : 2 ≤ r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) {y : ℕ} (hy : y ∈ glaisherExpandParts r s) : 0 < y := by
  obtain ⟨x, hxs, rfl⟩ := (mem_glaisherExpandParts hr2).mp hy
  exact Nat.splitBase_snd_pos hr2 (hs x hxs)

private theorem not_dvd_of_mem_glaisherExpandParts {r : ℕ} (hr2 : 2 ≤ r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) {y : ℕ} (hy : y ∈ glaisherExpandParts r s) : ¬ r ∣ y := by
  obtain ⟨x, hxs, rfl⟩ := (mem_glaisherExpandParts hr2).mp hy
  exact Nat.not_dvd_splitBase_snd hr2 (hs x hxs)

private theorem card_toFinset_filter_ge_eq_card_filter_dvd {r : ℕ} (hr : 0 < r)
    {w u : Multiset ℕ} (hiff : ∀ t : ℕ, r ≤ w.count t ↔ r * t ∈ u) :
    (w.toFinset.filter fun t ↦ r ≤ w.count t).card = (u.toFinset.filter (r ∣ ·)).card := by
  refine Finset.card_bij (fun t _ ↦ r * t)
    (fun t ht ↦ Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((hiff t).mp (Finset.mem_filter.mp ht).2), dvd_mul_right r t⟩)
    (fun _ _ _ _ heq ↦ mul_right_injective₀ hr.ne' heq) fun x hx ↦ ?_
  obtain ⟨hx_fin, hx_dvd⟩ := Finset.mem_filter.mp hx
  let t := x / r; have hrt : r * t = x := Nat.mul_div_cancel' hx_dvd
  have hge : r ≤ w.count t := (hiff t).mpr (hrt.symm ▸ Multiset.mem_toFinset.mp hx_fin)
  exact ⟨t, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le hr hge)), hge⟩, hrt⟩

private theorem count_bind_replicate_div {r : ℕ} (hr : 0 < r) (u : Multiset ℕ)
    (hu : ∀ x ∈ u, r ∣ x) (t : ℕ) :
    ((u.map (· / r)).bind (Multiset.replicate r)).count t = r * u.count (r * t) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx_dvd : r ∣ x := hu x (Multiset.mem_cons_self x s)
    rw [Multiset.map_cons, Multiset.cons_bind, Multiset.count_add,
      ih (fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy)),
      Multiset.count_replicate, Multiset.count_cons]
    by_cases hxt : r * t = x
    · subst hxt; simp only [Nat.mul_div_right t hr, ↓reduceIte]; ring
    · have hdiv : x / r ≠ t := fun h ↦ hxt (by rw [← h, Nat.mul_div_cancel' hx_dvd])
      simp only [hdiv, hxt, ↓reduceIte]; ring

private theorem sum_franklinForwardParts (r : ℕ) (s : Multiset ℕ) :
    (franklinForwardParts r s).sum = s.sum := by
  have hgen : ∀ u : Multiset ℕ, (∀ x ∈ u, r ∣ x) →
      ((u.map (· / r)).bind (Multiset.replicate r)).sum = u.sum := fun u hu ↦ by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons x w ih =>
      rw [Multiset.map_cons, Multiset.cons_bind, Multiset.sum_add, Multiset.sum_replicate,
        smul_eq_mul, Nat.mul_div_cancel' (hu x (Multiset.mem_cons_self x w)),
        ih (fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy)), Multiset.sum_cons]
  rw [franklinForwardParts_def, Multiset.sum_add, sum_glaisherContractParts,
    hgen (s.filter (r ∣ ·)) (fun _ hx ↦ (Multiset.mem_filter.mp hx).2), add_comm,
    ← Multiset.sum_add, Multiset.filter_add_not]

private theorem pos_of_mem_franklinForwardParts {r y : ℕ} (hr : 0 < r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) (hy : y ∈ franklinForwardParts r s) : 0 < y := by
  rw [franklinForwardParts_def, Multiset.mem_add] at hy; rcases hy with hy₁ | hy₂
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · have h0 : s.filter (¬ 1 ∣ ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun x _ h ↦ h (one_dvd x)
      rw [h0, glaisherContractParts_def] at hy₁; simp at hy₁
    · exact pos_of_mem_glaisherContractParts hr2
        (fun _ hm ↦ hs _ (Multiset.mem_of_mem_filter hm)) hy₁
  · rw [Multiset.mem_bind] at hy₂; obtain ⟨t, ht_map, hyt⟩ := hy₂
    obtain ⟨x, hx_filt, rfl⟩ := Multiset.mem_map.mp ht_map
    exact (Multiset.mem_replicate.mp hyt).2 ▸ Nat.div_pos
      (Nat.le_of_dvd (hs x (Multiset.mem_of_mem_filter hx_filt))
        (Multiset.mem_filter.mp hx_filt).2) hr

private theorem count_franklinForwardParts_mod_and_div {r : ℕ} (hr : 0 < r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) (t : ℕ) :
    (franklinForwardParts r s).count t % r =
        (glaisherContractParts r (s.filter (¬ r ∣ ·))).count t ∧
      (franklinForwardParts r s).count t / r = s.count (r * t) := by
  have hcnt : (franklinForwardParts r s).count t =
      (glaisherContractParts r (s.filter (¬ r ∣ ·))).count t + r * s.count (r * t) := by
    rw [franklinForwardParts_def, Multiset.count_add,
      count_bind_replicate_div hr (s.filter (r ∣ ·)) (fun _ hx ↦ (Multiset.mem_filter.mp hx).2),
      Multiset.count_filter_of_pos (dvd_mul_right r t)]
  have hlt : (glaisherContractParts r (s.filter (¬ r ∣ ·))).count t < r := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · rw [Multiset.filter_eq_nil.mpr fun x _ h1 ↦ h1 (one_dvd x), glaisherContractParts_def]
      simp
    · exact count_glaisherContractParts_lt hr2
        (fun x hm ↦ ⟨hs x (Multiset.mem_of_mem_filter hm), (Multiset.mem_filter.mp hm).2⟩) t
  rw [hcnt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt hlt, zero_add]; exact ⟨rfl, rfl⟩

private theorem count_rem_piece (r : ℕ) (v : Multiset ℕ) (t : ℕ) :
    (∑ a ∈ v.toFinset, Multiset.replicate (v.count a % r) a).count t = v.count t % r :=
  count_sum_toFinset_replicate v (fun a ↦ v.count a % r)
    (fun _ h ↦ by simp [Multiset.count_eq_zero.mpr h]) t

private theorem count_quot_piece_mul {r : ℕ} (hr : 0 < r) (v : Multiset ℕ) (t : ℕ) :
    (∑ a ∈ v.toFinset, Multiset.replicate (v.count a / r) (r * a)).count (r * t) =
      v.count t / r := by
  rw [count_sum_replicate_of_inj v.toFinset (fun a ↦ v.count a / r) (r * ·)
    (mul_right_injective₀ hr.ne') t]
  by_cases ht : t ∈ v.toFinset
  · simp [ht]
  · simp [ht, Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ht)]

private theorem dvd_of_mem_quot_piece (r : ℕ) (v : Multiset ℕ) {x : ℕ}
    (hx : x ∈ ∑ a ∈ v.toFinset, Multiset.replicate (v.count a / r) (r * a)) : r ∣ x := by
  rw [mem_finset_sum_multiset] at hx; obtain ⟨a, _, hxa⟩ := hx
  exact (Multiset.mem_replicate.mp hxa).2 ▸ dvd_mul_right r a

private theorem sum_franklinBackwardParts {r : ℕ} (hr : 0 < r) (v : Multiset ℕ) :
    (franklinBackwardParts r v).sum = v.sum := by
  have hsum_rem_quot :
      (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t).sum +
        (∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t)).sum = v.sum := by
    rw [multiset_sum_finset_sum, multiset_sum_finset_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (by simpa only [smul_eq_mul] using (Finset.sum_multiset_count v).symm)
    rw [Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul,
      show v.count t % r * t + v.count t / r * (r * t) =
        (v.count t % r + r * (v.count t / r)) * t by ring, Nat.mod_add_div]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
  · have hrem0 : (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % 1) t) = 0 := by
      simp [Nat.mod_one]
    rw [franklinBackwardParts_def, Multiset.sum_add, hrem0, glaisherExpandParts_zero]
    simpa [hrem0] using hsum_rem_quot
  · rw [franklinBackwardParts_def, Multiset.sum_add, sum_glaisherExpandParts hr2]
    exact hsum_rem_quot

private theorem pos_of_mem_rem_piece {r y : ℕ} {v : Multiset ℕ} (hv : ∀ t ∈ v, 0 < t)
    (hy : y ∈ ∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t) : 0 < y := by
  rw [mem_finset_sum_multiset] at hy; obtain ⟨t, ht, hyt⟩ := hy
  exact (Multiset.mem_replicate.mp hyt).2 ▸ hv t (Multiset.mem_toFinset.mp ht)

private theorem pos_of_mem_franklinBackwardParts {r x : ℕ} (hr : 0 < r) {v : Multiset ℕ}
    (hv : ∀ t ∈ v, 0 < t) (hx : x ∈ franklinBackwardParts r v) : 0 < x := by
  rw [franklinBackwardParts_def, Multiset.mem_add] at hx; rcases hx with hx₁ | hx₂
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · simp [Nat.mod_one, glaisherExpandParts_zero] at hx₁
    · exact pos_of_mem_glaisherExpandParts hr2 (fun _ hy ↦ pos_of_mem_rem_piece hv hy) hx₁
  · rw [mem_finset_sum_multiset] at hx₂; obtain ⟨t, ht, hxt⟩ := hx₂
    exact (Multiset.mem_replicate.mp hxt).2 ▸ Nat.mul_pos hr (hv t (Multiset.mem_toFinset.mp ht))

private theorem filter_dvd_and_not_dvd_franklinBackwardParts {r : ℕ} (hr : 0 < r) {v : Multiset ℕ}
    (hv : ∀ t ∈ v, 0 < t) :
    (franklinBackwardParts r v).filter (r ∣ ·) =
        (∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t)) ∧
      (franklinBackwardParts r v).filter (¬ r ∣ ·) =
        glaisherExpandParts r (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t) := by
  have hndvd : ∀ x ∈ glaisherExpandParts r
      (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t), ¬ r ∣ x := fun x hx ↦ by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · simp [Nat.mod_one, glaisherExpandParts_zero] at hx
    · exact not_dvd_of_mem_glaisherExpandParts hr2 (fun _ hy ↦ pos_of_mem_rem_piece hv hy) hx
  exact ⟨by rw [franklinBackwardParts_def, Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun _ hx hd ↦ hndvd _ hx hd),
      Multiset.filter_eq_self.mpr (fun _ hx ↦ dvd_of_mem_quot_piece r v hx), zero_add],
    by rw [franklinBackwardParts_def, Multiset.filter_add, Multiset.filter_eq_self.mpr hndvd,
      Multiset.filter_eq_nil.mpr (fun _ hx hnd ↦ hnd (dvd_of_mem_quot_piece r v hx)), add_zero]⟩

private theorem franklinBackwardParts_franklinForwardParts {r : ℕ} (hr : 0 < r)
    {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    franklinBackwardParts r (franklinForwardParts r s) = s := by
  set v := franklinForwardParts r s
  have hrem_eq : (∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t) =
      glaisherContractParts r (s.filter (¬ r ∣ ·)) := by
    ext t; rw [count_rem_piece, (count_franklinForwardParts_mod_and_div hr hs t).1]
  have hsplit_eq : glaisherExpandParts r (glaisherContractParts r (s.filter (¬ r ∣ ·))) =
      s.filter (¬ r ∣ ·) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · rw [Multiset.filter_eq_nil.mpr fun x _ h1 ↦ h1 (one_dvd x), glaisherContractParts_def]
      simp [glaisherExpandParts_zero]
    · exact glaisherExpandParts_glaisherContractParts hr2
        (fun x hm ↦ ⟨hs x (Multiset.mem_of_mem_filter hm), (Multiset.mem_filter.mp hm).2⟩) rfl
  have hquot_eq : (∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t)) =
      s.filter (r ∣ ·) := by
    ext x; by_cases hdvd : r ∣ x
    · let t := x / r; have hrt : r * t = x := Nat.mul_div_cancel' hdvd
      rw [← hrt, count_quot_piece_mul hr v t, (count_franklinForwardParts_mod_and_div hr hs t).2,
        Multiset.count_filter_of_pos (dvd_mul_right r t)]
    · rw [Multiset.count_eq_zero.mpr fun hx ↦ hdvd (dvd_of_mem_quot_piece r v hx),
        Multiset.count_filter_of_neg hdvd]
  rw [franklinBackwardParts_def, hrem_eq, hsplit_eq, hquot_eq, add_comm, Multiset.filter_add_not]

private theorem franklinForwardParts_franklinBackwardParts {r : ℕ} (hr : 0 < r)
    {v : Multiset ℕ} (hv : ∀ t ∈ v, 0 < t) :
    franklinForwardParts r (franklinBackwardParts r v) = v := by
  obtain ⟨hdvd_eq, hndvd_eq⟩ := filter_dvd_and_not_dvd_franklinBackwardParts hr hv
  rw [franklinForwardParts_def, hndvd_eq, hdvd_eq]
  set v_rem := ∑ t ∈ v.toFinset, Multiset.replicate (v.count t % r) t
  set v_quot := ∑ t ∈ v.toFinset, Multiset.replicate (v.count t / r) (r * t)
  have hmerge_eq : glaisherContractParts r (glaisherExpandParts r v_rem) = v_rem := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · have hrem0 : v_rem = 0 := by simp [v_rem, Nat.mod_one]
      rw [hrem0, glaisherExpandParts_zero, glaisherContractParts_def]; simp
    · refine glaisherContractParts_glaisherExpandParts hr2
        (fun _ hy ↦ pos_of_mem_rem_piece hv hy) (fun t _ ↦ ?_) rfl
      rw [count_rem_piece]; exact Nat.mod_lt _ hr
  rw [hmerge_eq]; ext t
  rw [Multiset.count_add, count_rem_piece,
    count_bind_replicate_div hr v_quot (fun _ hx ↦ dvd_of_mem_quot_piece r v hx) t,
    count_quot_piece_mul hr v t, Nat.mod_add_div]

/-! ### Section 3: Bundled Franklin Equivalence, Theorem, and Sharpness -/

/-- **Franklin's explicit bijection**: for every $n, j \in \mathbb{N}$ and $0 < r$, an explicit
combinatorial equivalence between partitions of $n$ with $j$ distinct part sizes divisible by $r$
and partitions of $n$ in which $j$ distinct parts occur at least $r$ times each. -/
def franklinEquiv (n j : ℕ) {r : ℕ} (hr : 0 < r) :
    ↥(distinctMultiplesParts n r j) ≃ ↥(distinctRepeatingParts n r j) where
  toFun p :=
    ⟨{ parts := franklinForwardParts r p.1.parts
       parts_pos := fun hy ↦ pos_of_mem_franklinForwardParts hr (fun _ hx ↦ p.1.parts_pos hx) hy
       parts_sum := by rw [sum_franklinForwardParts, p.1.parts_sum] }, by
      rw [mem_distinctRepeatingParts]
      refine (card_toFinset_filter_ge_eq_card_filter_dvd hr fun t ↦ ?_).trans
        (mem_distinctMultiplesParts.mp p.2)
      rw [← Multiset.count_pos, ← (count_franklinForwardParts_mod_and_div hr
        (fun _ hx ↦ p.1.parts_pos hx) t).2, Nat.div_pos_iff, and_iff_right hr]⟩
  invFun q :=
    ⟨{ parts := franklinBackwardParts r q.1.parts
       parts_pos := fun hx ↦ pos_of_mem_franklinBackwardParts hr (fun _ ht ↦ q.1.parts_pos ht) hx
       parts_sum := by rw [sum_franklinBackwardParts hr, q.1.parts_sum] }, by
      rw [mem_distinctMultiplesParts]
      refine (card_toFinset_filter_ge_eq_card_filter_dvd hr fun t ↦ ?_).symm.trans
        (mem_distinctRepeatingParts.mp q.2)
      have hmem : r * t ∈ franklinBackwardParts r q.1.parts ↔
          r * t ∈ (franklinBackwardParts r q.1.parts).filter (r ∣ ·) :=
        ⟨fun h ↦ Multiset.mem_filter.mpr ⟨h, dvd_mul_right r t⟩, Multiset.mem_of_mem_filter⟩
      rw [hmem, (filter_dvd_and_not_dvd_franklinBackwardParts hr fun _ ht ↦ q.1.parts_pos ht).1,
        ← Multiset.count_pos, count_quot_piece_mul hr q.1.parts t, Nat.div_pos_iff,
        and_iff_right hr]⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <|
    franklinBackwardParts_franklinForwardParts hr fun _ hx ↦ p.1.parts_pos hx
  right_inv q := Subtype.ext <| Nat.Partition.ext <|
    franklinForwardParts_franklinBackwardParts hr fun _ ht ↦ q.1.parts_pos ht

@[simp] theorem franklinEquiv_apply_parts (n j : ℕ) {r : ℕ} (hr : 0 < r)
    (p : ↥(distinctMultiplesParts n r j)) :
    (franklinEquiv n j hr p).1.parts = franklinForwardParts r p.1.parts := by rfl

@[simp] theorem franklinEquiv_symm_apply_parts (n j : ℕ) {r : ℕ} (hr : 0 < r)
    (q : ↥(distinctRepeatingParts n r j)) :
    ((franklinEquiv n j hr).symm q).1.parts = franklinBackwardParts r q.1.parts := by rfl

/-- **Franklin's partition theorem** proved combinatorially via `franklinEquiv`: for every
$n, j \in \mathbb{N}$ and $0 < r$, the number of partitions of $n$ in which $j$ distinct part sizes
are divisible by $r$ equals the number of partitions of $n$ in which $j$ distinct parts occur at
least $r$ times each and all remaining parts appear at most $r - 1$ times. -/
theorem card_distinctMultiplesParts_eq_card_distinctRepeatingParts (n j : ℕ) {r : ℕ}
    (hr : 0 < r) : (distinctMultiplesParts n r j).card = (distinctRepeatingParts n r j).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (franklinEquiv n j hr)

/-- Concrete evaluation of `franklinEquiv` at $n = 8$, $r = 3$, $j = 1$: the partition
$(6, 1, 1)$ (with one distinct multiple of $3$, namely $6$) maps to $(2, 2, 2, 1, 1)$ (with one
$3$-repeating part, namely $2$). -/
theorem franklinEquiv_example_eight_three_one :
    ∃ (p : ↥(distinctMultiplesParts 8 3 1)) (q : ↥(distinctRepeatingParts 8 3 1)),
      p.1.parts = {6, 1, 1} ∧ q.1.parts = {2, 2, 2, 1, 1} ∧
      franklinEquiv 8 1 (by omega : 0 < 3) p = q ∧
      (franklinEquiv 8 1 (by omega : 0 < 3)).symm q = p := by
  let p₀ : (8 : ℕ).Partition := ⟨{6, 1, 1}, by decide, by decide⟩
  have hp₀ : p₀ ∈ distinctMultiplesParts 8 3 1 := by
    rw [mem_distinctMultiplesParts]
    change (({6, 1, 1} : Multiset ℕ).toFinset.filter (3 ∣ ·)).card = 1
    decide
  let q₀ : (8 : ℕ).Partition := ⟨{2, 2, 2, 1, 1}, by decide, by decide⟩
  have hq₀ : q₀ ∈ distinctRepeatingParts 8 3 1 := by
    rw [mem_distinctRepeatingParts]
    change (({2, 2, 2, 1, 1} : Multiset ℕ).toFinset.filter
      fun t ↦ 3 ≤ ({2, 2, 2, 1, 1} : Multiset ℕ).count t).card = 1
    decide
  have hback : franklinBackwardParts 3 {2, 2, 2, 1, 1} = ({6, 1, 1} : Multiset ℕ) := by
    have hrem : (∑ t ∈ ({2, 2, 2, 1, 1} : Multiset ℕ).toFinset,
        Multiset.replicate (({2, 2, 2, 1, 1} : Multiset ℕ).count t % 3) t) = {1, 1} := by decide
    have hquot : (∑ t ∈ ({2, 2, 2, 1, 1} : Multiset ℕ).toFinset,
        Multiset.replicate (({2, 2, 2, 1, 1} : Multiset ℕ).count t / 3) (3 * t)) = {6} := by decide
    have h1 : Nat.splitBase 3 1 = (0, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    rw [franklinBackwardParts_def, hrem, hquot,
      show ({1, 1} : Multiset ℕ) = 1 ::ₘ 1 ::ₘ 0 from rfl, glaisherExpandParts_cons,
      glaisherExpandParts_cons, glaisherExpandParts_zero, h1]
    decide
  have hsymm : (franklinEquiv 8 1 (by omega : 0 < 3)).symm ⟨q₀, hq₀⟩ = ⟨p₀, hp₀⟩ :=
    Subtype.ext (Nat.Partition.ext hback)
  exact ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, rfl, rfl, by rw [← hsymm, Equiv.apply_symm_apply], hsymm⟩

/-- Sharpness of the positivity guard $0 < r$ in Franklin's theorem: at $r = 0$, $n = 1$, and
$j = 0$, `distinctMultiplesParts 1 0 0` has cardinality $1$ whereas `distinctRepeatingParts 1 0 0`
is empty. -/
theorem card_distinctMultiplesParts_ne_card_distinctRepeatingParts_zero :
    (distinctMultiplesParts 1 0 0).card ≠ (distinctRepeatingParts 1 0 0).card := by
  have hmult : distinctMultiplesParts 1 0 0 = Finset.univ := by
    ext p; simp [distinctMultiplesParts_def]
  have hrep : distinctRepeatingParts 1 0 0 = ∅ := by ext p; simp [distinctRepeatingParts_def]
  rw [hmult, hrep, Finset.card_univ, Fintype.card_unique, Finset.card_empty]; exact one_ne_zero

end Papers.arxiv_2312_02620
