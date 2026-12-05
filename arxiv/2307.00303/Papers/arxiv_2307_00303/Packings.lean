module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Frank Niedermeyer, "Efficient Calculation the Number of Partitions of the
Set {1, 2, ..., 3n} into Subsets {x, y, z} Satisfying x + y = z", arXiv:2307.00303,
https://arxiv.org/abs/2307.00303 (DOI: 10.1142/S2811007224500056). Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_00303.Algorithms

/-!
# Six-Element Search Optimization and Disjoint Triple Packings (`arXiv:2307.00303`)

This module formalizes the Section 3 algorithmic optimization for partitioning `{1, ..., 3n}`—which
maintains the smallest-element-first invariant `Disjoint S (Finset.Icc 1 (n - S.card / 3))` and
replaces the recursive loop at `S.card = 6` (`m = 2`) with the `S₁ = S₂` check and the four
candidate partitions from Theorem 3—together with the Section 3 variation of Sedl\'{a}\v{c}ek and
Guy (OEIS A002849): the parity obstruction for `n ≡ 6, 9 (mod 12)`, the exact even-sum subproblem
decomposition, and Lean counterexamples disproving divisibility by `4` on `3k`-element subproblems.

## Main declarations (in `Papers.arxiv_2307_00303`)

* `countSixCases`, `countSixCases_eq`: exact 4-case evaluator for
  6-element subsets `S` of positive natural numbers satisfying `n - 1 ≤ b₁` and `b₆ ≤ 3n`.
* `countPartitionsIccAux`, `countPartitionsIccAux_eq`: recursive
  search on subsets `S ⊆ Finset.Icc 1 (3 * n)` maintaining `Disjoint S (Icc 1 (n - S.card / 3))`
  and invoking `countSixCases` at `S.card = 6`.
* `countPartitionsWithSixCheck`, `countPartitionsWithSixCheck_eq`:
  top-level counter on `Finset.Icc 1 (3 * n)` proved equal to
  `sumTriplePartitionCount (Finset.Icc 1 (3 * n))`.
* `IsDisjointSumTriplePacking`, `disjointSumTriplePackings`,
  `mem_disjointSumTriplePackings`: disjoint `k`-packings of sum-triples in a finset `S`.
* `not_exists_disjoint_sumTriples_card_div_three`: parity obstruction showing
  `Finset.Icc 1 n` has no `(n / 3)`-packing of disjoint sum-triples when `n ≡ 6, 9 (mod 12)`.
* `card_disjointSumTriplePackings_eq_sum_subproblems`: exact reduction of disjoint
  `k`-packings in `Finset.Icc 1 n` to sum-triple partitions of `3k`-element subsets with even sum.
* `exists_disjointSumTriplePacking_sum_mod_four_eq_two`: compiling counterexamples at
  `n = 3, k = 1` and `n = 7, k = 2` showing subproblem sums need not be divisible by `4`.

## Source correspondence

* Section 3, Theorem 3 algorithmic optimization (`main.tex` lines 256–283, Tables 1–2 row 4):
  `countSixCases`, `countSixCases_eq`,
  `countPartitionsIccAux`, `countPartitionsIccAux_eq`,
  `countPartitionsWithSixCheck`, `countPartitionsWithSixCheck_eq`.
* Section 3, Sedl\'{a}\v{c}ek–Guy variation (`main.tex` lines 243–254):
  `IsDisjointSumTriplePacking`, `disjointSumTriplePackings`,
  `not_exists_disjoint_sumTriples_card_div_three`,
  `card_disjointSumTriplePackings_eq_sum_subproblems`,
  `exists_disjointSumTriplePacking_sum_mod_four_eq_two`.

## Formalization notes

Section 3 (`main.tex` line 249) states that Sedl\'{a}\v{c}ek–Guy subproblems obtained by excluding
elements from `{1, ..., n}` must have sum divisible by `4`. In fact, a sum-triple partition only
requires `2 ∣ ∑ a ∈ T, a` (even sum); `card_disjointSumTriplePackings_eq_sum_subproblems`
proves the repaired `2 ∣` identity, and `exists_disjointSumTriplePacking_sum_mod_four_eq_two`
records compiling counterexamples at `n = 3, k = 1` (`{1, 2, 3}`, sum `6`) and `n = 7, k = 2`
(`{1, 3, 4, 5, 6, 7}`, sum `26`). See `README.md#formalization-notes`.
-/

open Finset

namespace Papers.arxiv_2307_00303

section SixElementSearch

/-- Build a 2-part `Finpartition S` from two disjoint 3-element subsets covering `S`. -/
private def mkTwoTriplePartition {S : Finset ℕ} {x1 y1 z1 x2 y2 z2 : ℕ}
    (hu : ({x1, y1, z1} : Finset ℕ) ∪ {x2, y2, z2} = S)
    (hd : Disjoint ({x1, y1, z1} : Finset ℕ) {x2, y2, z2}) : Finpartition S where
  parts := {{x1, y1, z1}, {x2, y2, z2}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro u hu' v hv' huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd rfl huv
    · exact hd
    · exact hd.symm
    · exact absurd rfl huv
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_singleton, id_eq]
    exact hu
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.bot_eq_empty, not_or]
    exact ⟨(Finset.insert_ne_empty _ _).symm, (Finset.insert_ne_empty _ _).symm⟩

private lemma mkTwoTriplePartition_isSumTriple {S : Finset ℕ} {x1 y1 z1 x2 y2 z2 : ℕ}
    (hpos : ∀ a ∈ S, 0 < a) (hx1 : x1 < y1) (hy1 : y1 < z1) (hx2 : x2 < y2) (hy2 : y2 < z2)
    (hu : ({x1, y1, z1} : Finset ℕ) ∪ {x2, y2, z2} = S)
    (hd : Disjoint ({x1, y1, z1} : Finset ℕ) {x2, y2, z2})
    (hs1 : x1 + y1 = z1) (hs2 : x2 + y2 = z2) :
    IsSumTriplePartition (mkTwoTriplePartition hu hd) := by
  intro t ht
  simp only [mkTwoTriplePartition, Finset.mem_insert, Finset.mem_singleton] at ht
  have hp1 : ∀ a ∈ ({x1, y1, z1} : Finset ℕ), 0 < a := fun a ha ↦
    hpos a (hu ▸ Finset.mem_union_left _ ha)
  have hp2 : ∀ a ∈ ({x2, y2, z2} : Finset ℕ), 0 < a := fun a ha ↦
    hpos a (hu ▸ Finset.mem_union_right _ ha)
  rcases ht with rfl | rfl
  · exact (isSumTriple_iff_exists_lt hp1).mpr ⟨x1, y1, z1, hx1, hy1, rfl, hs1⟩
  · exact (isSumTriple_iff_exists_lt hp2).mpr ⟨x2, y2, z2, hx2, hy2, rfl, hs2⟩

private lemma sum_eq_of_two_triple_parts {S : Finset ℕ} {x1 y1 z1 x2 y2 z2 : ℕ}
    {P : Finpartition S} (hP : IsSumTriplePartition P) (hpos : ∀ a ∈ S, 0 < a)
    (hx1 : x1 < y1) (hy1 : y1 < z1) (hx2 : x2 < y2) (hy2 : y2 < z2)
    (hparts : P.parts = {{x1, y1, z1}, {x2, y2, z2}}) :
    x1 + y1 = z1 ∧ x2 + y2 = z2 := by
  have hsingle : ∀ a c d : ℕ, a < c → c < d → ({a, c, d} : Finset ℕ) ∈ P.parts → a + c = d := by
    intro a c d hac hcd hmem
    have hp : ∀ u ∈ ({a, c, d} : Finset ℕ), 0 < u := fun u hu ↦ hpos u (P.le hmem hu)
    rcases (isSumTriple_iff_exists_lt hp).mp (hP _ hmem) with
      ⟨u, v, w, huv, hvw, heq, hsum⟩
    have hl := fun t (ht : t ∈ ({a, c, d} : Finset ℕ)) ↦ heq ▸ ht
    have hr := fun t (ht : t ∈ ({u, v, w} : Finset ℕ)) ↦ heq.symm ▸ ht
    have ha := hl a (by simp); have hc := hl c (by simp); have hd := hl d (by simp)
    have hu := hr u (by simp); have hv := hr v (by simp); have hw := hr w (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc hd hu hv hw
    omega
  exact ⟨hsingle x1 y1 z1 hx1 hy1 (by rw [hparts]; simp),
    hsingle x2 y2 z2 hx2 hy2 (by rw [hparts]; simp)⟩

private lemma disjoint_singleton_opt {S : Finset ℕ} {p q : Prop} [Decidable p] [Decidable q]
    {P : p → Finpartition S} {Q : q → Finpartition S}
    (hne : ∀ hp hq, (P hp).parts ≠ (Q hq).parts) :
    Disjoint (if hp : p then {P hp} else (∅ : Finset (Finpartition S)))
      (if hq : q then {Q hq} else (∅ : Finset (Finpartition S))) := by
  rw [Finset.disjoint_left]
  intro R hR1 hR2
  by_cases hp : p <;> by_cases hq : q
  · simp only [dite_eq_left_of_eq_true (eq_true hp), Finset.mem_singleton] at hR1
    simp only [dite_eq_left_of_eq_true (eq_true hq), Finset.mem_singleton] at hR2
    exact hne hp hq (by rw [← hR1, hR2])
  · simp [hq] at hR2
  · simp [hp] at hR1
  · simp [hp] at hR1

/-- Preserves the smallest-element-first search invariant `Disjoint S (Icc 1 (n - S.card / 3))`
upon removing a triple `{S.min' hne, y, S.min' hne + y}`. -/
private lemma disjoint_Icc_sdiff_min_triple {n : ℕ} {S : Finset ℕ} (hne : S.Nonempty)
    (hcard : S.card = 3 * (S.card / 3))
    (hsub : S ⊆ Finset.Icc 1 (3 * n))
    (hdisj : Disjoint S (Finset.Icc 1 (n - S.card / 3)))
    {y : ℕ} (hy : y ∈ validMinPartners S hne) :
    Disjoint (S \ {S.min' hne, y, S.min' hne + y})
      (Finset.Icc 1 (n - (S \ {S.min' hne, y, S.min' hne + y}).card / 3)) := by
  set b₁ := S.min' hne
  set m := S.card / 3
  have hm_pos : 0 < m := by
    have : 0 < S.card := Finset.card_pos.mpr hne
    omega
  have hby := (mem_validMinPartners.mp hy).2.1
  have hb₁_pos : 0 < b₁ := (Finset.mem_Icc.mp (hsub (Finset.min'_mem S hne))).1
  have hsub3 : ({b₁, y, b₁ + y} : Finset ℕ) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.min'_mem S hne
    · exact (mem_validMinPartners.mp hy).1
    · exact (mem_validMinPartners.mp hy).2.2
  have hcard3 : ({b₁, y, b₁ + y} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  have hcard_sdiff : (S \ {b₁, y, b₁ + y}).card = 3 * (m - 1) := by
    rw [Finset.card_sdiff_of_subset hsub3, hcard3, hcard]
    omega
  have hm_sdiff : (S \ {b₁, y, b₁ + y}).card / 3 = m - 1 := by
    rw [hcard_sdiff, Nat.mul_div_right _ (by omega)]
  rw [hm_sdiff, Finset.disjoint_left]
  intro a haS' haIcc
  rw [Finset.mem_sdiff] at haS'
  rw [Finset.mem_Icc] at haIcc
  have haS : a ∈ S := haS'.1
  have ha_ge_b1 : b₁ ≤ a := Finset.min'_le S a haS
  have ha_ne_b1 : a ≠ b₁ := fun h ↦ haS'.2 (by simp [h])
  have ha_gt_b1 : b₁ + 1 ≤ a := lt_of_le_of_ne ha_ge_b1 ha_ne_b1.symm
  have hb₁_ge := min_ge_sub_add_one_of_disjoint_Icc hcard hm_pos hsub hdisj
  have hb₁_eq : S.orderEmbOfFin hcard ⟨0, by omega⟩ = b₁ :=
    Finset.orderEmbOfFin_zero hcard (by omega)
  rw [hb₁_eq] at hb₁_ge
  omega

private lemma mk_pair_union_disjoint {S : Finset ℕ} {a b c d e f : ℕ}
    (hS : S = {a, b, c, d, e, f}) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) :
    (({a, b, e} : Finset ℕ) ∪ {c, d, f} = S ∧ Disjoint ({a, b, e} : Finset ℕ) {c, d, f}) ∧
    (({a, c, e} : Finset ℕ) ∪ {b, d, f} = S ∧ Disjoint ({a, c, e} : Finset ℕ) {b, d, f}) ∧
    (({a, d, e} : Finset ℕ) ∪ {b, c, f} = S ∧ Disjoint ({a, d, e} : Finset ℕ) {b, c, f}) ∧
    (({a, d, f} : Finset ℕ) ∪ {b, c, e} = S ∧ Disjoint ({a, d, f} : Finset ℕ) {b, c, e}) := by
  have hu : ∀ {u1 u2 u3 v1 v2 v3 : ℕ},
      ({u1, u2, u3, v1, v2, v3} : Finset ℕ) = {a, b, c, d, e, f} →
      ({u1, u2, u3} : Finset ℕ) ∪ {v1, v2, v3} = S := by
    intro u1 u2 u3 v1 v2 v3 h
    rw [hS, ← h]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨⟨hu (by ext x; simp; tauto), ?_⟩, ⟨hu (by ext x; simp; tauto), ?_⟩,
    ⟨hu (by ext x; simp; tauto), ?_⟩, ⟨hu (by ext x; simp; tauto), ?_⟩⟩ <;>
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega

private lemma four_two_triple_parts_pairwise_ne {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    let q1 : Finset (Finset ℕ) := {{a, b, e}, {c, d, f}}
    let q2 : Finset (Finset ℕ) := {{a, c, e}, {b, d, f}}
    let q3 : Finset (Finset ℕ) := {{a, d, e}, {b, c, f}}
    let q4 : Finset (Finset ℕ) := {{a, d, f}, {b, c, e}}
    q1 ≠ q2 ∧ q1 ≠ q3 ∧ q1 ≠ q4 ∧ q2 ≠ q3 ∧ q2 ≠ q4 ∧ q3 ≠ q4 := by
  intro q1 q2 q3 q4
  have hne : ∀ t₁ t₂ u₁ u₂ : Finset ℕ, t₁ ≠ u₁ → t₁ ≠ u₂ →
      ({t₁, t₂} : Finset (Finset ℕ)) ≠ {u₁, u₂} := fun t₁ t₂ u₁ u₂ h1 h2 hEq ↦ by
    have hm : t₁ ∈ ({u₁, u₂} : Finset (Finset ℕ)) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim h1 h2
  have hne3 : ∀ {x y z u v w : ℕ}, x ≠ u → x ≠ v → x ≠ w →
      ({x, y, z} : Finset ℕ) ≠ {u, v, w} := by
    intro x y z u v w h1 h2 h3 hEq
    have hm : x ∈ ({u, v, w} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  have hne3_mid : ∀ {x y z u v w : ℕ}, y ≠ u → y ≠ v → y ≠ w →
      ({x, y, z} : Finset ℕ) ≠ {u, v, w} := by
    intro x y z u v w h1 h2 h3 hEq
    have hm : y ∈ ({u, v, w} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  have hne3_end : ∀ {x y z u v w : ℕ}, z ≠ u → z ≠ v → z ≠ w →
      ({x, y, z} : Finset ℕ) ≠ {u, v, w} := by
    intro x y z u v w h1 h2 h3 hEq
    have hm : z ∈ ({u, v, w} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> contradiction
  refine ⟨hne _ _ _ _ (hne3_mid (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega)),
    hne _ _ _ _ (hne3_mid (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega)),
    hne _ _ _ _ (hne3_mid (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega)),
    hne _ _ _ _ (hne3_mid (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega)),
    hne _ _ _ _ (hne3_mid (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega)),
    hne _ _ _ _ (hne3_end (by omega) (by omega) (by omega))
      (hne3 (by omega) (by omega) (by omega))⟩

public section

/-- Direct 4-case evaluator for a 6-element set `S` of positive natural numbers: returns `0` if
`S₁ ≠ S₂`, and otherwise counts how many of the four canonical candidate two-triple partitions
(`b₁+b₂=b₅`, `b₁+b₃=b₅`, `b₁+b₄=b₅`, `b₁+b₄=b₆`) are valid sum-triple partitions. -/
def countSixCases (S : Finset ℕ) (hcard : S.card = 6) : ℕ :=
  if lowerTwoThirdsSum S ≠ upperOneThirdSum S then 0
  else
    let b := S.orderEmbOfFin hcard
    let b0 := b ⟨0, by omega⟩
    let b1 := b ⟨1, by omega⟩
    let b2 := b ⟨2, by omega⟩
    let b3 := b ⟨3, by omega⟩
    let b4 := b ⟨4, by omega⟩
    let b5 := b ⟨5, by omega⟩
    (if b0 + b1 = b4 ∧ b2 + b3 = b5 then 1 else 0) +
    (if b0 + b2 = b4 ∧ b1 + b3 = b5 then 1 else 0) +
    (if b0 + b3 = b4 ∧ b1 + b2 = b5 then 1 else 0) +
    (if b0 + b3 = b5 ∧ b1 + b2 = b4 then 1 else 0)

/-- Exactness of `countSixCases`: for any 6-element set `S` of positive natural numbers with
`n - 1 ≤ b₁` and `b₆ ≤ 3n`, `countSixCases S hcard = sumTriplePartitionCount S`. -/
theorem countSixCases_eq {n : ℕ} {S : Finset ℕ} (hcard : S.card = 6)
    (hpos : ∀ a ∈ S, 0 < a) (hmin : n - 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩)
    (hmax : S.orderEmbOfFin hcard ⟨5, by omega⟩ ≤ 3 * n) :
    countSixCases S hcard = sumTriplePartitionCount S := by
  unfold countSixCases
  by_cases hneq : lowerTwoThirdsSum S ≠ upperOneThirdSum S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneq h]
    symm
    rw [sumTriplePartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    exact hneq (IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_card_six
      (mem_sumTriplePartitions.mp hP) hcard hpos hmin hmax)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
    dsimp only
    let b := S.orderEmbOfFin hcard
    let b0 := b ⟨0, by omega⟩; let b1 := b ⟨1, by omega⟩; let b2 := b ⟨2, by omega⟩
    let b3 := b ⟨3, by omega⟩; let b4 := b ⟨4, by omega⟩; let b5 := b ⟨5, by omega⟩
    have h01 : b0 < b1 := b.strictMono (by simp [Fin.lt_def])
    have h12 : b1 < b2 := b.strictMono (by simp [Fin.lt_def])
    have h23 : b2 < b3 := b.strictMono (by simp [Fin.lt_def])
    have h34 : b3 < b4 := b.strictMono (by simp [Fin.lt_def])
    have h45 : b4 < b5 := b.strictMono (by simp [Fin.lt_def])
    have hS_eq : S = {b0, b1, b2, b3, b4, b5} := by
      rw [← Finset.image_orderEmbOfFin_univ S hcard]
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [b0, b1, b2, b3, b4, b5, b],
        fun h ↦ by
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · exact ⟨⟨3, by omega⟩, rfl⟩
          · exact ⟨⟨4, by omega⟩, rfl⟩
          · exact ⟨⟨5, by omega⟩, rfl⟩⟩
    rcases mk_pair_union_disjoint hS_eq h01 h12 h23 h34 h45 with
      ⟨⟨hu1, hd1⟩, ⟨hu2, hd2⟩, ⟨hu3, hd3⟩, ⟨hu4, hd4⟩⟩
    rcases four_two_triple_parts_pairwise_ne h01 h12 h23 h34 h45 with
      ⟨h12', h13', h14', h23', h24', h34'⟩
    let P1 : Finpartition S := mkTwoTriplePartition hu1 hd1
    let P2 : Finpartition S := mkTwoTriplePartition hu2 hd2
    let P3 : Finpartition S := mkTwoTriplePartition hu3 hd3
    let P4 : Finpartition S := mkTwoTriplePartition hu4 hd4
    let f1 : Finset (Finpartition S) := if _ : b0 + b1 = b4 ∧ b2 + b3 = b5 then {P1} else ∅
    let f2 : Finset (Finpartition S) := if _ : b0 + b2 = b4 ∧ b1 + b3 = b5 then {P2} else ∅
    let f3 : Finset (Finpartition S) := if _ : b0 + b3 = b4 ∧ b1 + b2 = b5 then {P3} else ∅
    let f4 : Finset (Finpartition S) := if _ : b0 + b3 = b5 ∧ b1 + b2 = b4 then {P4} else ∅
    have hUnion : sumTriplePartitions S = f1 ∪ f2 ∪ f3 ∪ f4 := by
      ext P
      simp only [mem_sumTriplePartitions, Finset.mem_union]
      constructor
      · intro hP
        rcases IsSumTriplePartition.parts_eq_four_cases_of_card_six
            hP hcard hpos hmin hmax with h | h | h | h
        · left; left; left
          have h' : P.parts = P1.parts := h
          have hs := sum_eq_of_two_triple_parts hP hpos h01 (by omega) h23 (by omega) h'
          simp only [f1, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton]
          exact Finpartition.ext h'
        · left; left; right
          have h' : P.parts = P2.parts := h
          have hs := sum_eq_of_two_triple_parts hP hpos (by omega) (by omega) (by omega)
            (by omega) h'
          simp only [f2, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton]
          exact Finpartition.ext h'
        · left; right
          have h' : P.parts = P3.parts := h
          have hs := sum_eq_of_two_triple_parts hP hpos (by omega) h34 h12 (by omega) h'
          simp only [f3, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton]
          exact Finpartition.ext h'
        · right
          have h' : P.parts = P4.parts := h
          have hs := sum_eq_of_two_triple_parts hP hpos (by omega) (by omega) h12 (by omega) h'
          simp only [f4, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton]
          exact Finpartition.ext h'
      · rintro (((h | h) | h) | h)
        · by_cases hs : b0 + b1 = b4 ∧ b2 + b3 = b5
          · simp only [f1, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton] at h
            exact h ▸ mkTwoTriplePartition_isSumTriple hpos h01 (by omega) h23 (by omega)
              hu1 hd1 hs.1 hs.2
          · simp [f1, hs] at h
        · by_cases hs : b0 + b2 = b4 ∧ b1 + b3 = b5
          · simp only [f2, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton] at h
            exact h ▸ mkTwoTriplePartition_isSumTriple hpos (by omega) (by omega) (by omega)
              (by omega) hu2 hd2 hs.1 hs.2
          · simp [f2, hs] at h
        · by_cases hs : b0 + b3 = b4 ∧ b1 + b2 = b5
          · simp only [f3, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton] at h
            exact h ▸ mkTwoTriplePartition_isSumTriple hpos (by omega) h34 h12 (by omega)
              hu3 hd3 hs.1 hs.2
          · simp [f3, hs] at h
        · by_cases hs : b0 + b3 = b5 ∧ b1 + b2 = b4
          · simp only [f4, dite_eq_left_of_eq_true (eq_true hs), Finset.mem_singleton] at h
            exact h ▸ mkTwoTriplePartition_isSumTriple hpos (by omega) (by omega) h12 (by omega)
              hu4 hd4 hs.1 hs.2
          · simp [f4, hs] at h
    have hd12 : Disjoint f1 f2 := disjoint_singleton_opt fun _ _ ↦ h12'
    have hd123 : Disjoint (f1 ∪ f2) f3 := Finset.disjoint_union_left.mpr
      ⟨disjoint_singleton_opt fun _ _ ↦ h13', disjoint_singleton_opt fun _ _ ↦ h23'⟩
    have hd1234 : Disjoint (f1 ∪ f2 ∪ f3) f4 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨disjoint_singleton_opt fun _ _ ↦ h14',
        disjoint_singleton_opt fun _ _ ↦ h24'⟩, disjoint_singleton_opt fun _ _ ↦ h34'⟩
    rw [sumTriplePartitionCount_def, hUnion, Finset.card_union_of_disjoint hd1234,
      Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hc1 : f1.card = if b0 + b1 = b4 ∧ b2 + b3 = b5 then 1 else 0 := by
      by_cases hs : b0 + b1 = b4 ∧ b2 + b3 = b5 <;> simp [f1, hs]
    have hc2 : f2.card = if b0 + b2 = b4 ∧ b1 + b3 = b5 then 1 else 0 := by
      by_cases hs : b0 + b2 = b4 ∧ b1 + b3 = b5 <;> simp [f2, hs]
    have hc3 : f3.card = if b0 + b3 = b4 ∧ b1 + b2 = b5 then 1 else 0 := by
      by_cases hs : b0 + b3 = b4 ∧ b1 + b2 = b5 <;> simp [f3, hs]
    have hc4 : f4.card = if b0 + b3 = b5 ∧ b1 + b2 = b4 then 1 else 0 := by
      by_cases hs : b0 + b3 = b5 ∧ b1 + b2 = b4 <;> simp [f4, hs]
    rw [hc1, hc2, hc3, hc4]

/-- Recursive counter for subsets `S ⊆ {1, ..., 3n}` incorporating `S₁ > S₂` pruning, the direct
four-case check `countSixCases` at `S.card = 6`, and the tight-sum reduced search when `S₁ = S₂`. -/
def countPartitionsIccAux (S : Finset ℕ) : ℕ :=
  if hne : S.Nonempty then
    if S.card = 3 * (S.card / 3) then
      if S.card = 3 then
        if lowerTwoThirdsSum S = upperOneThirdSum S then 1 else 0
      else if upperOneThirdSum S < lowerTwoThirdsSum S then 0
      else if h6 : S.card = 6 then
        countSixCases S h6
      else if lowerTwoThirdsSum S = upperOneThirdSum S then
        countPartitionsTight S
      else
        ∑ y ∈ validMinPartners S hne,
          countPartitionsIccAux (S \ {S.min' hne, y, S.min' hne + y})
    else 0
  else 1
termination_by S.card
decreasing_by exact card_sdiff_min_triple_lt hne y

/-- Recursive counter for sum-triple partitions of `{1, ..., 3n}` using the six-element four-case
check at `m = 2`. -/
def countPartitionsWithSixCheck (n : ℕ) : ℕ :=
  countPartitionsIccAux (Finset.Icc 1 (3 * n))

/-- Exactness of `countPartitionsIccAux` on every subset `S ⊆ {1, ..., 3n}` satisfying the
smallest-element-first search invariant `Disjoint S (Icc 1 (n - S.card / 3))`. -/
theorem countPartitionsIccAux_eq (n : ℕ) (S : Finset ℕ) (hsub : S ⊆ Finset.Icc 1 (3 * n))
    (hdisj : Disjoint S (Finset.Icc 1 (n - S.card / 3))) :
    countPartitionsIccAux S = sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have hpos : ∀ a ∈ S, 0 < a := fun a ha ↦ (Finset.mem_Icc.mp (hsub ha)).1
    rw [countPartitionsIccAux]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hcard : S.card = 3 * (S.card / 3)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
        by_cases h3 : S.card = 3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact (sumTriplePartitionCount_card_three h3 hpos).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          by_cases hgt : upperOneThirdSum S < lowerTwoThirdsSum S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
            symm
            rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hle := IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum
              (mem_sumTriplePartitions.mp hP) hpos
            omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
            by_cases h6 : S.card = 6
            · rw [dite_eq_left_of_eq_true (eq_true h6)]
              have hcard2 : S.card = 3 * 2 := h6
              have hm2 : S.card / 3 = 2 := by rw [h6]
              have hdisj2 : Disjoint S (Finset.Icc 1 (n - 2)) := hm2 ▸ hdisj
              have hmin := min_ge_sub_add_one_of_disjoint_Icc hcard2 (by omega) hsub hdisj2
              have hn2 : 2 ≤ n := by
                have hle6 : S.card ≤ (Finset.Icc 1 (3 * n)).card := Finset.card_le_card hsub
                rw [h6, Nat.card_Icc] at hle6
                omega
              have hmin' : n - 1 ≤ S.orderEmbOfFin h6 ⟨0, by omega⟩ := by
                have h1 : n - 2 + 1 = n - 1 := by omega
                have heq : S.orderEmbOfFin h6 ⟨0, by omega⟩ =
                    S.orderEmbOfFin hcard2 ⟨0, by omega⟩ := rfl
                omega
              have hmax' : S.orderEmbOfFin h6 ⟨5, by omega⟩ ≤ 3 * n :=
                (Finset.mem_Icc.mp (hsub (S.orderEmbOfFin_mem h6 _))).2
              exact countSixCases_eq h6 hpos hmin' hmax'
            · rw [dite_eq_right_of_eq_false (eq_false h6)]
              by_cases hS12 : lowerTwoThirdsSum S = upperOneThirdSum S
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS12 h]
                exact countPartitionsTight_eq S hpos hS12
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS12,
                  sumTriplePartitionCount_eq_sum_partners hne hpos]
                refine Finset.sum_congr rfl fun y hy ↦ ?_
                exact ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
                  (Finset.Subset.trans Finset.sdiff_subset hsub)
                  (disjoint_Icc_sdiff_min_triple hne hcard hsub hdisj hy) rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard]
        exact (sumTriplePartitionCount_eq_zero_of_not_dvd hcard).symm
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- Exactness of `countPartitionsWithSixCheck`: for every `n`, `countPartitionsWithSixCheck n`
equals `sumTriplePartitionCount (Finset.Icc 1 (3 * n))`. -/
theorem countPartitionsWithSixCheck_eq (n : ℕ) :
    countPartitionsWithSixCheck n = sumTriplePartitionCount (Finset.Icc 1 (3 * n)) := by
  apply countPartitionsIccAux_eq n (Finset.Icc 1 (3 * n)) Subset.rfl
  have hcard : (Finset.Icc 1 (3 * n)).card = 3 * n := by rw [Nat.card_Icc]; omega
  rw [hcard, Nat.mul_div_right _ (by omega), Nat.sub_self]
  simp

end

end SixElementSearch

section SedlacekGuy

@[expose] public section

/-- A finite family `ℱ` of subsets of `S` is a disjoint sum-triple packing of size `k` if
`ℱ.card = k`, its members are pairwise disjoint subsets of `S`, and every member of `ℱ` is a
sum-triple `{x, y, z}` with `x + y = z`. -/
def IsDisjointSumTriplePacking {α : Type*} [DecidableEq α] [Add α] (S : Finset α) (k : ℕ)
    (ℱ : Finset (Finset α)) : Prop :=
  ℱ.card = k ∧ (∀ t ∈ ℱ, t ⊆ S ∧ IsSumTriple t) ∧ (ℱ : Set (Finset α)).PairwiseDisjoint id

lemma isDisjointSumTriplePacking_def {α : Type*} [DecidableEq α] [Add α] (S : Finset α) (k : ℕ)
    (ℱ : Finset (Finset α)) :
    IsDisjointSumTriplePacking S k ℱ ↔
      ℱ.card = k ∧ (∀ t ∈ ℱ, t ⊆ S ∧ IsSumTriple t) ∧
        (ℱ : Set (Finset α)).PairwiseDisjoint id :=
  Iff.rfl

/-- The finite set of all disjoint `k`-packings of sum-triples in `S`. -/
noncomputable def disjointSumTriplePackings {α : Type*} [DecidableEq α] [Add α]
    (S : Finset α) (k : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact S.powerset.powerset.filter (IsDisjointSumTriplePacking S k)

/-- Membership criterion for `disjointSumTriplePackings S k`. -/
lemma mem_disjointSumTriplePackings {α : Type*} [DecidableEq α] [Add α]
    {S : Finset α} {k : ℕ} {ℱ : Finset (Finset α)} :
    ℱ ∈ disjointSumTriplePackings S k ↔ IsDisjointSumTriplePacking S k ℱ := by
  classical
  simp only [disjointSumTriplePackings, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun t ht ↦ Finset.mem_powerset.mpr (h.2.1 t ht).1, h⟩

/-- Parity obstruction for `{1, ..., n}`: whenever `n ≡ 6 (mod 12)` or `n ≡ 9 (mod 12)`,
`Finset.Icc 1 n` cannot contain `n / 3` pairwise disjoint sum-triples `{x, y, z}` with
`x + y = z`. -/
theorem not_exists_disjoint_sumTriples_card_div_three {n : ℕ}
    (hmod : n % 12 = 6 ∨ n % 12 = 9) :
    ¬ ∃ ℱ : Finset (Finset ℕ), IsDisjointSumTriplePacking (Finset.Icc 1 n) (n / 3) ℱ := by
  rintro ⟨ℱ, hcard, hmem, hdisj⟩
  have h3dvd : 3 * (n / 3) = n := by omega
  have hsub_u : ℱ.biUnion id ⊆ Finset.Icc 1 n := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨t, ht, hat⟩
    exact (hmem t ht).1 hat
  have hcard_u : (ℱ.biUnion id).card = n := by
    rw [Finset.card_biUnion (fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj ht₁ ht₂ hne)]
    have hsum : ∑ t ∈ ℱ, (id t).card = ∑ _t ∈ ℱ, 3 :=
      Finset.sum_congr rfl fun t ht ↦ (hmem t ht).2.1
    rw [hsum, Finset.sum_const_nat (fun _ _ ↦ rfl), hcard]
    omega
  have hu_eq : ℱ.biUnion id = Finset.Icc 1 (3 * (n / 3)) := by
    rw [h3dvd]
    apply Finset.eq_of_subset_of_card_le hsub_u
    rw [hcard_u, Nat.card_Icc]
    omega
  have hsup : ℱ.sup id = Finset.Icc 1 (3 * (n / 3)) := by
    rw [← hu_eq]
    ext a
    simp [Finset.mem_sup, Finset.mem_biUnion]
  let P : Finpartition (Finset.Icc 1 (3 * (n / 3))) :=
    { parts := ℱ
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj
      sup_parts := hsup
      bot_notMem := fun hbot ↦ by
        have h3 := (hmem ⊥ hbot).2.1
        simp at h3 }
  have hP : IsSumTriplePartition P := fun t ht ↦ (hmem t ht).2
  have hcong := IsSumTriplePartition.mod_four_eq_zero_or_one_Icc hP
  omega

/-- Subproblem reduction for disjoint sum-triple packings in `{1, ..., n}`: the number of
disjoint `k`-packings of sum-triples in `Finset.Icc 1 n` equals the sum of
`sumTriplePartitionCount T` over all `3k`-element subsets `T ⊆ Finset.Icc 1 n` whose sum
`∑ a ∈ T, a` is even (`2 ∣ ∑ a ∈ T, a`). -/
theorem card_disjointSumTriplePackings_eq_sum_subproblems (n k : ℕ) :
    (disjointSumTriplePackings (Finset.Icc 1 n) k).card =
      ∑ T ∈ ((Finset.Icc 1 n).powersetCard (3 * k)).filter (fun T ↦ 2 ∣ ∑ a ∈ T, a),
        sumTriplePartitionCount T := by
  let RHS_base := ((Finset.Icc 1 n).powersetCard (3 * k)).filter (fun T ↦ 2 ∣ ∑ a ∈ T, a)
  have hcard_rhs :
      ∑ T ∈ RHS_base, sumTriplePartitionCount T =
        (RHS_base.sigma fun T ↦ sumTriplePartitions T).card := by
    rw [Finset.card_sigma]
    rfl
  rw [hcard_rhs]
  refine Finset.card_bij
    (fun ℱ hℱ ↦
      ⟨ℱ.biUnion id,
        { parts := ℱ
          supIndep :=
            Finset.supIndep_iff_pairwiseDisjoint.mpr (mem_disjointSumTriplePackings.mp hℱ).2.2
          sup_parts := by
            ext a
            simp [Finset.mem_sup, Finset.mem_biUnion]
          bot_notMem := fun hbot ↦ by
            have h3 := ((mem_disjointSumTriplePackings.mp hℱ).2.1 ⊥ hbot).2.1
            simp at h3 }⟩) ?_ ?_ ?_
  · intro ℱ hℱ
    rcases mem_disjointSumTriplePackings.mp hℱ with ⟨hcard, hmem, hdisj⟩
    rw [Finset.mem_sigma]
    have hsub : ℱ.biUnion id ⊆ Finset.Icc 1 n := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨t, ht, hat⟩
      exact (hmem t ht).1 hat
    have hcard_u : (ℱ.biUnion id).card = 3 * k := by
      rw [Finset.card_biUnion (fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj ht₁ ht₂ hne)]
      have hsum : ∑ t ∈ ℱ, (id t).card = ∑ _t ∈ ℱ, 3 :=
        Finset.sum_congr rfl fun t ht ↦ (hmem t ht).2.1
      rw [hsum, Finset.sum_const_nat (fun _ _ ↦ rfl), hcard, mul_comm]
    have hpos : ∀ a ∈ ℱ.biUnion id, 0 < a := fun a ha ↦ by
      have := (Finset.mem_Icc.mp (hsub ha)).1; omega
    let P : Finpartition (ℱ.biUnion id) :=
      { parts := ℱ
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj
        sup_parts := by ext a; simp [Finset.mem_sup, Finset.mem_biUnion]
        bot_notMem := fun hbot ↦ by
          have h3 := (hmem ⊥ hbot).2.1
          simp at h3 }
    have hP : IsSumTriplePartition P := fun t ht ↦ (hmem t ht).2
    have heven : 2 ∣ ∑ a ∈ ℱ.biUnion id, a := by
      have hsum := IsSumTriplePartition.sum_eq_two_mul_sum_maxSet hP hpos
      exact ⟨∑ a ∈ sumTripleMaxSet P, a, by omega⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard_u⟩, heven⟩,
      mem_sumTriplePartitions.mpr hP⟩
  · intro ℱ₁ _ ℱ₂ _ hEq
    exact congrArg (fun p : Σ T : Finset ℕ, Finpartition T ↦ p.2.parts) hEq
  · rintro ⟨T, P⟩ hTP
    rw [Finset.mem_sigma] at hTP
    rcases hTP with ⟨hT, hP⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hP' : IsSumTriplePartition P := mem_sumTriplePartitions.mp hP
    have hparts_card : P.parts.card = k := IsSumTriplePartition.card_parts_eq hP' hT.1.2
    have hbiU : P.parts.biUnion id = T := by
      ext a
      have hsup : a ∈ P.parts.sup id ↔ a ∈ T := by rw [P.sup_parts]
      simpa [Finset.mem_sup, Finset.mem_biUnion] using hsup
    refine ⟨P.parts, ?_, ?_⟩
    · rw [mem_disjointSumTriplePackings]
      refine ⟨hparts_card, fun t ht ↦ ⟨Finset.Subset.trans (P.le ht) hT.1.1, hP' t ht⟩,
        Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep⟩
    · refine Sigma.ext hbiU ?_
      have hheq : ∀ (U : Finset ℕ) (h : P.parts.biUnion id = U) (Q : Finpartition U),
          Q.parts = P.parts →
          HEq ({ parts := P.parts
                 supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr
                   (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep)
                 sup_parts := by ext a; simp [Finset.mem_sup, Finset.mem_biUnion]
                 bot_notMem := P.bot_notMem } : Finpartition (P.parts.biUnion id)) Q := by
        rintro U rfl Q hQ
        exact heq_of_eq (Finpartition.ext hQ.symm)
      exact hheq T hbiU P rfl

/-- Counterexamples disproving divisibility by `4` on `3k`-element subproblems for disjoint
sum-triple packings in `{1, ..., n}`: both `(n = 3, k = 1)` via `{{1, 2, 3}}` (sum `6`) and
`(n = 7, k = 2)` via `{{1, 5, 6}, {3, 4, 7}}` (sum `26`) give valid maximum packings whose union
has sum congruent to `2 (mod 4)`. -/
theorem exists_disjointSumTriplePacking_sum_mod_four_eq_two :
    (∃ ℱ : Finset (Finset ℕ),
      IsDisjointSumTriplePacking (Finset.Icc 1 3) 1 ℱ ∧ (∑ a ∈ ℱ.biUnion id, a) % 4 = 2) ∧
    (∃ ℱ : Finset (Finset ℕ),
      IsDisjointSumTriplePacking (Finset.Icc 1 7) 2 ℱ ∧ (∑ a ∈ ℱ.biUnion id, a) % 4 = 2) := by
  refine ⟨⟨{{1, 2, 3}}, ?_, by decide⟩, ⟨{{1, 5, 6}, {3, 4, 7}}, ?_, by decide⟩⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      exact ⟨by decide, ⟨by decide, 1, 2, 3, rfl, rfl⟩⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
  · refine ⟨by decide, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide, ⟨by decide, 1, 5, 6, rfl, rfl⟩⟩
      · exact ⟨by decide, ⟨by decide, 3, 4, 7, rfl, rfl⟩⟩
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · decide
      · decide
      · exact absurd rfl huv

end

end SedlacekGuy

end Papers.arxiv_2307_00303
