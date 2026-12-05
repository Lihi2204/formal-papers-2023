module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v1 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.Defs

/-!
# Dyson Rank, Garden of Eden Partitions, and Merca Corollaries 5.2, 5.3, 6.2, and 6.3

Combinatorial proofs of Merca's recurrences relating congruent distinct part sums $a_{r,m}(n)$
and frequent distinct part sums $s_m(n)$ to nonnegative-rank partition counts $N(n)$, positive-rank
partition counts $R(n)$, and Garden of Eden partition counts $G(n)$, under standard Lean axioms.

## Main declarations

- **Unified Bressoud–Zeilberger ($\delta = 0$) and Hopkins–Sellers ($\delta = 1$) involution**:
  `shift`, `upOp`, `downOp`, and `bzHsInv`, yielding the unified rank-tail identity
  `card_filter_dysonRank_ge_eq_sum_shift` and the partition-count recurrences
  `posRankCount_eq_sum_pentagonal`, `nonnegRankCount_eq_sum_pentagonal`, and
  `gardenOfEdenCount_eq_sum_three_tri`.
- **Merca Corollaries 5.2, 5.3, and 6.2 & 6.3**:
  `merc_cor_5_2_i`, `merc_cor_5_2_ii`, `merc_cor_5_2`,
  `merc_cor_5_3_i`, `merc_cor_5_3_ii`, `merc_cor_5_3`,
  `merc_cor_6_2_i`, `merc_cor_6_2_ii_of_pos`, `merc_cor_6_2_ii`, `merc_cor_6_2`.
- **Compiled-source discrepancy counterexamples**:
  `erratum_cor_6_2_i_lower_limit` (with concrete evaluation witness `erratum_cor_6_2_i_witness`).

## Source correspondence

Corresponds to Section 2, Theorems , , and
(covering Corollaries 5.2, 5.3, 6.2, and 6.3 of Merca) of
`main.tex` (`arXiv:2303.06764v1`, `arXiv:2303.06764`).

## Formalization Notes

1. **Corollary 6.2(i) lower summation limit**: the printed lower limit `j = 0`
   adds an extra `-a_{r,m}(n)` term, giving `-1 ≠ 0` at `m = 2, r = 1, n = 1`
   (`erratum_cor_6_2_i_lower_limit`). Repaired by starting at `j = 1` (`merc_cor_6_2_i`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2303_06764

/-! ### Unified Bressoud–Zeilberger and Hopkins–Sellers Involution -/

/-- Generalized pentagonal shift $s_\delta(j) = j(3j + 2\delta + 1)/2$, specializing to
$j(3j + 1)/2$ at $\delta = 0$ and $3j(j + 1)/2$ at $\delta = 1$. -/
@[expose] def shift (δ j : ℕ) : ℕ :=
  j * (3 * j + 2 * δ + 1) / 2

theorem shift_def (δ j : ℕ) : shift δ j = j * (3 * j + 2 * δ + 1) / 2 :=
  rfl

@[simp, grind =]
theorem shift_zero_right (δ : ℕ) : shift δ 0 = 0 := by
  simp [shift_def]

@[simp]
theorem shift_zero (j : ℕ) : shift 0 j = j * (3 * j + 1) / 2 :=
  rfl

@[simp]
theorem shift_one (j : ℕ) : shift 1 j = 3 * j * (j + 1) / 2 :=
  congrArg (· / 2) (by ring)

private lemma two_dvd_shift_num (δ j : ℕ) : 2 ∣ j * (3 * j + 2 * δ + 1) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 2 * δ + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + δ + 2), by ring⟩

private lemma two_mul_shift (δ j : ℕ) : 2 * shift δ j = j * (3 * j + 2 * δ + 1) := by
  rw [shift_def]
  exact Nat.mul_div_cancel' (two_dvd_shift_num δ j)

/-- Step recurrence $s_\delta(j + 1) = s_\delta(j) + 3j + \delta + 2$. -/
theorem shift_succ (δ j : ℕ) : shift δ (j + 1) = shift δ j + (3 * j + δ + 2) := by
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
  rw [mul_add, two_mul_shift, two_mul_shift]
  ring

/-- Linear lower bound $j \le s_\delta(j)$ for all $\delta, j \in \mathbb{N}$. -/
theorem self_le_shift (δ j : ℕ) : j ≤ shift δ j := by
  have h2 : 2 * shift δ j = j * (3 * j + 2 * δ + 1) := two_mul_shift δ j
  rcases j with _ | k
  · simp
  · have hmul : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 2 * δ + 1) := by
      rw [mul_comm 2 (k + 1)]
      exact Nat.mul_le_mul_left (k + 1) (by omega)
    omega

/-- Monotonicity of `shift δ` in the index `j`. -/
theorem shift_mono_right (δ : ℕ) : Monotone (shift δ) :=
  monotone_nat_of_le_succ fun j ↦ by rw [shift_succ]; omega

/-- Upward multiset operation for the unified Bressoud–Zeilberger ($\delta = 0$) and
Hopkins–Sellers ($\delta = 1$) involution: removes one copy of the largest part `L`, increments
each remaining part by `1`, and adjoins `L - P.card - 3 * j - δ - 1` copies of `1`. -/
@[expose] def upOp (δ j : ℕ) (P : Multiset ℕ) : Multiset ℕ :=
  let L := P.toFinset.max.getD 0
  (P.erase L).map (· + 1) + Multiset.replicate (L - P.card - 3 * j - δ - 1) 1

theorem upOp_def (δ j : ℕ) (P : Multiset ℕ) :
    upOp δ j P =
      (P.erase (P.toFinset.max.getD 0)).map (· + 1) +
        Multiset.replicate (P.toFinset.max.getD 0 - P.card - 3 * j - δ - 1) 1 :=
  rfl

/-- Downward multiset operation for the unified Bressoud–Zeilberger ($\delta = 0$) and
Hopkins–Sellers ($\delta = 1$) involution: decrements each part of `P` by `1` (dropping `1`s) and
inserts a new largest part `P.card + 3 * j + δ + 2`. -/
@[expose] def downOp (δ j : ℕ) (P : Multiset ℕ) : Multiset ℕ :=
  (P.card + 3 * j + δ + 2) ::ₘ (P.map (· - 1)).filter (0 < ·)

theorem downOp_def (δ j : ℕ) (P : Multiset ℕ) :
    downOp δ j P = (P.card + 3 * j + δ + 2) ::ₘ (P.map (· - 1)).filter (0 < ·) :=
  rfl

private lemma split_gt_one_add_ones {Q : Multiset ℕ} (hQ : ∀ {a}, a ∈ Q → 0 < a) :
    Q = Q.filter (1 < ·) + Multiset.replicate (Q.count 1) 1 := by
  conv_lhs => rw [← Multiset.filter_add_not (1 < ·) Q]
  congr 1
  ext a
  rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases h1 : 1 < a
  · rw [ite_eq_right (not_not.mpr h1), ite_eq_right (by omega)]
  · by_cases ha1 : a = 1
    · subst ha1
      simp
    · have haQ : a ∉ Q := fun ha ↦ by
        have := hQ ha
        omega
      rw [Multiset.count_eq_zero.mpr haQ, ite_self, ite_eq_right (Ne.symm ha1)]

private lemma filter_map_sub_one_eq {Q : Multiset ℕ} (hQ : ∀ {a}, a ∈ Q → 0 < a) :
    (Q.map (· - 1)).filter (0 < ·) = (Q.filter (1 < ·)).map (· - 1) := by
  conv_lhs =>
    rw [split_gt_one_add_ones hQ, Multiset.map_add, Multiset.map_replicate, Multiset.filter_add]
  have h1 : ((Q.filter (1 < ·)).map (· - 1)).filter (0 < ·) = (Q.filter (1 < ·)).map (· - 1) := by
    refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have ha1 := (Multiset.mem_filter.mp ha).2
    omega
  have h2 : (Multiset.replicate (Q.count 1) (1 - 1)).filter (0 < ·) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [Multiset.mem_filter, Multiset.mem_replicate] at hx
    omega
  rw [h1, h2, add_zero]

private lemma map_sub_one_map_add_one {Q : Multiset ℕ} :
    ((Q.filter (1 < ·)).map (· - 1)).map (· + 1) = Q.filter (1 < ·) := by
  rw [Multiset.map_map]
  have hcongr :
      (Q.filter (1 < ·)).map ((· + 1) ∘ (· - 1)) = (Q.filter (1 < ·)).map fun x ↦ x := by
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have ha1 := (Multiset.mem_filter.mp ha).2
    dsimp only [Function.comp_apply]
    omega
  exact hcongr.trans (Multiset.map_id' _)

private lemma upOp_pos {M : ℕ} (p : M.Partition) (δ j : ℕ) :
    ∀ x ∈ upOp δ j p.parts, 0 < x := by
  intro x hx
  rw [upOp_def] at hx
  rcases Multiset.mem_add.mp hx with hx1 | hx2
  · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx1
    omega
  · rw [(Multiset.mem_replicate.mp hx2).2]
    omega

private lemma upOp_sum_add {M : ℕ} (p : M.Partition) {δ j : ℕ}
    (hup : ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p) :
    (upOp δ j p.parts).sum + (3 * j + δ + 2) = M := by
  rw [dysonRank_def] at hup
  have hLpos : 0 < p.largestPart := by omega
  have hMpos : 0 < M := Nat.ne_zero_iff_zero_lt.mp
    (mt Nat.Partition.largestPart_eq_zero_iff.mpr hLpos.ne')
  have hLmem : p.largestPart ∈ p.parts := p.largestPart_mem_parts hMpos
  have herase := Multiset.cons_erase hLmem
  have hsum_erase : (p.parts.erase p.largestPart).sum + p.largestPart = p.parts.sum := by
    simpa [Multiset.sum_cons, add_comm] using congrArg Multiset.sum herase
  have hcard_erase : (p.parts.erase p.largestPart).card + 1 = p.parts.card := by
    simpa [Multiset.card_cons, add_comm] using congrArg Multiset.card herase
  have hmap_sum :
      ((p.parts.erase p.largestPart).map (· + 1)).sum =
        (p.parts.erase p.largestPart).sum + (p.parts.erase p.largestPart).card := by
    simp only [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, mul_one]
  rw [upOp_def]
  change ((p.parts.erase p.largestPart).map (· + 1) +
    Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).sum +
    (3 * j + δ + 2) = M
  rw [Multiset.sum_add, hmap_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hps : p.parts.sum = M := p.parts_sum
  omega

private lemma shift_succ_le_of_up {N δ j : ℕ} (p : (N - shift δ j).Partition)
    (hup : ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p) :
    shift δ (j + 1) ≤ N := by
  have hsum := upOp_sum_add p hup
  have hpos : 0 < N - shift δ j := by omega
  rw [shift_succ]
  omega

private lemma upOp_parts_sum {N δ j : ℕ} (p : (N - shift δ j).Partition)
    (hup : ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p) :
    (upOp δ j p.parts).sum = N - shift δ (j + 1) := by
  have hsum := upOp_sum_add p hup
  have hpos : 0 < N - shift δ j := by omega
  rw [shift_succ]
  omega

private lemma dysonRank_upOp_lt (δ N j : ℕ) (p : (N - shift δ j).Partition)
    (hup : ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p) :
    ¬ ((3 * (j + 1) + δ + 1 : ℕ) : ℤ) ≤
      dysonRank ({
        parts := upOp δ j p.parts
        parts_pos := fun {x} hx ↦ upOp_pos p δ j x hx
        parts_sum := upOp_parts_sum p hup
      } : (N - shift δ (j + 1)).Partition) := by
  have hup' := hup
  rw [dysonRank_def] at hup'
  have hLpos : 0 < p.largestPart := by omega
  have hMpos : 0 < N - shift δ j := Nat.ne_zero_iff_zero_lt.mp
    (mt Nat.Partition.largestPart_eq_zero_iff.mpr hLpos.ne')
  have hLmem : p.largestPart ∈ p.parts := p.largestPart_mem_parts hMpos
  have hcard_erase : (p.parts.erase p.largestPart).card + 1 = p.parts.card := by
    simpa [Multiset.card_cons, add_comm] using congrArg Multiset.card (Multiset.cons_erase hLmem)
  let q : (N - shift δ (j + 1)).Partition :=
    { parts := upOp δ j p.parts
      parts_pos := fun {x} hx ↦ upOp_pos p δ j x hx
      parts_sum := upOp_parts_sum p hup }
  change ¬ ((3 * (j + 1) + δ + 1 : ℕ) : ℤ) ≤ dysonRank q
  have hqcard : q.parts.card = p.largestPart - (3 * j + δ + 2) := by
    change (upOp δ j p.parts).card = p.largestPart - (3 * j + δ + 2)
    rw [upOp_def]
    change ((p.parts.erase p.largestPart).map (· + 1) +
      Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).card =
      p.largestPart - (3 * j + δ + 2)
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  have hqL : q.largestPart ≤ p.largestPart + 1 := by
    rcases Nat.eq_zero_or_pos (N - shift δ (j + 1)) with h0 | hqpos
    · rw [Nat.Partition.largestPart_eq_zero_iff.mpr h0]
      omega
    · have hmem := q.largestPart_mem_parts hqpos
      change q.largestPart ∈ upOp δ j p.parts at hmem
      rw [upOp_def] at hmem
      change q.largestPart ∈ (p.parts.erase p.largestPart).map (· + 1) +
        Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1 at hmem
      rcases Multiset.mem_add.mp hmem with h1 | h2
      · obtain ⟨a, ha, haeq⟩ := Multiset.mem_map.mp h1
        have hale := p.le_largestPart_of_mem (Multiset.mem_of_mem_erase ha)
        omega
      · rw [(Multiset.mem_replicate.mp h2).2]
        omega
  rw [dysonRank_def]
  omega

private lemma downOp_pos {M : ℕ} (q : M.Partition) (δ j : ℕ) :
    ∀ x ∈ downOp δ j q.parts, 0 < x := by
  intro x hx
  rw [downOp_def] at hx
  rcases Multiset.mem_cons.mp hx with rfl | hx'
  · omega
  · exact (Multiset.mem_filter.mp hx').2

private lemma downOp_sum {M : ℕ} (q : M.Partition) (δ j : ℕ) :
    (downOp δ j q.parts).sum = M + (3 * j + δ + 2) := by
  have hsplit := split_gt_one_add_ones q.parts_pos
  have hcard : q.parts.card = (q.parts.filter (1 < ·)).card + q.parts.count 1 := by
    simpa [Multiset.card_add, Multiset.card_replicate] using congrArg Multiset.card hsplit
  have hsum : q.parts.sum = (q.parts.filter (1 < ·)).sum + q.parts.count 1 := by
    simpa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] using
      congrArg Multiset.sum hsplit
  have hmap :
      ((q.parts.filter (1 < ·)).map (· - 1)).sum + (q.parts.filter (1 < ·)).card =
        (q.parts.filter (1 < ·)).sum := by
    have hm := congrArg Multiset.sum (map_sub_one_map_add_one (Q := q.parts))
    simp only [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.card_map] at hm
    exact hm
  rw [downOp_def, Multiset.sum_cons, filter_map_sub_one_eq q.parts_pos]
  have hqs : q.parts.sum = M := q.parts_sum
  omega

private lemma downOp_parts_sum (δ N j : ℕ) (q : (N - shift δ (j + 1)).Partition)
    (hN : shift δ (j + 1) ≤ N) :
    (downOp δ j q.parts).sum = N - shift δ j := by
  rw [downOp_sum, shift_succ]
  rw [shift_succ] at hN
  omega

private lemma largestPart_downOp (δ N j : ℕ) (q : (N - shift δ (j + 1)).Partition)
    (hN : shift δ (j + 1) ≤ N)
    (hdown : ¬ ((3 * (j + 1) + δ + 1 : ℕ) : ℤ) ≤ dysonRank q) :
    ({
      parts := downOp δ j q.parts
      parts_pos := fun {x} hx ↦ downOp_pos q δ j x hx
      parts_sum := downOp_parts_sum δ N j q hN
    } : (N - shift δ j).Partition).largestPart = q.parts.card + 3 * j + δ + 2 := by
  rw [dysonRank_def] at hdown
  set m := q.parts.card + 3 * j + δ + 2
  let p : (N - shift δ j).Partition :=
    { parts := downOp δ j q.parts
      parts_pos := fun {x} hx ↦ downOp_pos q δ j x hx
      parts_sum := downOp_parts_sum δ N j q hN }
  change p.largestPart = m
  rw [Nat.Partition.largestPart_eq_iff (by omega : 0 < m)]
  change m ∈ downOp δ j q.parts ∧ ∀ a ∈ downOp δ j q.parts, a ≤ m
  rw [downOp_def]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · rw [filter_map_sub_one_eq q.parts_pos] at ha'
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha'
    have hbq : b ∈ q.parts := Multiset.mem_of_mem_filter hb
    have hble : b ≤ q.largestPart := q.le_largestPart_of_mem hbq
    have hb1 : 1 < b := (Multiset.mem_filter.mp hb).2
    omega

private lemma dysonRank_downOp_ge (δ N j : ℕ) (q : (N - shift δ (j + 1)).Partition)
    (hN : shift δ (j + 1) ≤ N)
    (hdown : ¬ ((3 * (j + 1) + δ + 1 : ℕ) : ℤ) ≤ dysonRank q) :
    ((3 * j + δ + 1 : ℕ) : ℤ) ≤
      dysonRank ({
        parts := downOp δ j q.parts
        parts_pos := fun {x} hx ↦ downOp_pos q δ j x hx
        parts_sum := downOp_parts_sum δ N j q hN
      } : (N - shift δ j).Partition) := by
  let p : (N - shift δ j).Partition :=
    { parts := downOp δ j q.parts
      parts_pos := fun {x} hx ↦ downOp_pos q δ j x hx
      parts_sum := downOp_parts_sum δ N j q hN }
  change ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p
  rw [dysonRank_def, largestPart_downOp δ N j q hN hdown]
  change ((3 * j + δ + 1 : ℕ) : ℤ) ≤
    ((q.parts.card + 3 * j + δ + 2 : ℕ) : ℤ) - ((downOp δ j q.parts).card : ℤ)
  rw [downOp_def, Multiset.card_cons, filter_map_sub_one_eq q.parts_pos, Multiset.card_map]
  have hle : (q.parts.filter (1 < ·)).card ≤ q.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  omega

private lemma downOp_upOp {M : ℕ} (p : M.Partition) {δ j : ℕ}
    (hup : ((3 * j + δ + 1 : ℕ) : ℤ) ≤ dysonRank p) :
    downOp δ j (upOp δ j p.parts) = p.parts := by
  rw [dysonRank_def] at hup
  have hLpos : 0 < p.largestPart := by omega
  have hMpos : 0 < M := Nat.ne_zero_iff_zero_lt.mp
    (mt Nat.Partition.largestPart_eq_zero_iff.mpr hLpos.ne')
  have hLmem : p.largestPart ∈ p.parts := p.largestPart_mem_parts hMpos
  have hcard_erase : (p.parts.erase p.largestPart).card + 1 = p.parts.card := by
    simpa [Multiset.card_cons, add_comm] using congrArg Multiset.card (Multiset.cons_erase hLmem)
  rw [downOp_def, upOp_def]
  change (((p.parts.erase p.largestPart).map (· + 1) +
    Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).card +
    3 * j + δ + 2) ::ₘ
    ((((p.parts.erase p.largestPart).map (· + 1) +
    Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).map (· - 1)).filter
    (0 < ·)) = p.parts
  have hcard :
      ((p.parts.erase p.largestPart).map (· + 1) +
        Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).card +
        3 * j + δ + 2 = p.largestPart := by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  have hfilt :
      ((((p.parts.erase p.largestPart).map (· + 1) +
        Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) 1).map (· - 1)).filter
        (0 < ·)) = p.parts.erase p.largestPart := by
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate, Multiset.filter_add]
    have hm1 : ((p.parts.erase p.largestPart).map ((· - 1) ∘ (· + 1))).filter (0 < ·) =
        p.parts.erase p.largestPart := by
      have hid : (p.parts.erase p.largestPart).map ((· - 1) ∘ (· + 1)) =
          p.parts.erase p.largestPart := by
        have hcongr :
            (p.parts.erase p.largestPart).map ((· - 1) ∘ (· + 1)) =
              (p.parts.erase p.largestPart).map fun x ↦ x :=
          Multiset.map_congr rfl fun a _ ↦ rfl
        exact hcongr.trans (Multiset.map_id' _)
      rw [hid]
      exact Multiset.filter_eq_self.mpr fun a ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)
    have hm2 : (Multiset.replicate (p.largestPart - p.parts.card - 3 * j - δ - 1) (1 - 1)).filter
        (0 < ·) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Multiset.mem_filter, Multiset.mem_replicate] at hx
      omega
    rw [hm1, hm2, add_zero]
  rw [hcard, hfilt, Multiset.cons_erase hLmem]

private lemma upOp_downOp (δ N j : ℕ) (q : (N - shift δ (j + 1)).Partition)
    (hN : shift δ (j + 1) ≤ N)
    (hdown : ¬ ((3 * (j + 1) + δ + 1 : ℕ) : ℤ) ≤ dysonRank q) :
    upOp δ j (downOp δ j q.parts) = q.parts := by
  have hL : (downOp δ j q.parts).toFinset.max.getD 0 = q.parts.card + 3 * j + δ + 2 :=
    largestPart_downOp δ N j q hN hdown
  have hsplit := split_gt_one_add_ones q.parts_pos
  have hcard : q.parts.card = (q.parts.filter (1 < ·)).card + q.parts.count 1 := by
    simpa [Multiset.card_add, Multiset.card_replicate] using congrArg Multiset.card hsplit
  rw [upOp_def]
  change ((downOp δ j q.parts).erase ((downOp δ j q.parts).toFinset.max.getD 0)).map (· + 1) +
    Multiset.replicate
      ((downOp δ j q.parts).toFinset.max.getD 0 - (downOp δ j q.parts).card - 3 * j - δ - 1) 1 =
    q.parts
  rw [hL, downOp_def, Multiset.erase_cons_head, filter_map_sub_one_eq q.parts_pos,
    map_sub_one_map_add_one, Multiset.card_cons, Multiset.card_map]
  have hcnt :
      q.parts.card + 3 * j + δ + 2 - ((q.parts.filter (1 < ·)).card + 1) - 3 * j - δ - 1 =
        q.parts.count 1 := by
    omega
  rw [hcnt, ← hsplit]

/-- Unified Bressoud–Zeilberger ($\delta = 0$) and Hopkins–Sellers ($\delta = 1$) sign-reversing
involution on `{s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2}`. -/
def bzHsInv (δ N : ℕ)
    (s : {s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2}) :
    {s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2} :=
  if hN : shift δ s.1.1 ≤ N then
    match s with
    | ⟨⟨0, p⟩, hp⟩ =>
      have hup : ((3 * 0 + δ + 1 : ℕ) : ℤ) ≤ dysonRank p := by simpa using hp rfl
      ⟨⟨1, {
        parts := upOp δ 0 p.parts
        parts_pos := fun {x} hx ↦ upOp_pos p δ 0 x hx
        parts_sum := upOp_parts_sum p hup
      }⟩, fun h ↦ absurd h Nat.one_ne_zero⟩
    | ⟨⟨k + 1, q⟩, _⟩ =>
      if hup : ((3 * (k + 1) + δ + 1 : ℕ) : ℤ) ≤ dysonRank q then
        ⟨⟨k + 2, {
          parts := upOp δ (k + 1) q.parts
          parts_pos := fun {x} hx ↦ upOp_pos q δ (k + 1) x hx
          parts_sum := upOp_parts_sum q hup
        }⟩, fun h ↦ absurd h (Nat.succ_ne_zero _)⟩
      else
        ⟨⟨k, {
          parts := downOp δ k q.parts
          parts_pos := fun {x} hx ↦ downOp_pos q δ k x hx
          parts_sum := downOp_parts_sum δ N k q hN
        }⟩, fun hk0 ↦ by
          have hr := dysonRank_downOp_ge δ N k q hN hup
          dsimp only at hk0
          subst hk0
          simpa using hr⟩
  else
    s

private lemma bzHsInv_involutive (δ N : ℕ) : Function.Involutive (bzHsInv δ N) := by
  rintro ⟨⟨j, p⟩, hp⟩
  rcases Nat.lt_or_ge N (shift δ j) with hgt | hN
  · have hnot : ¬ shift δ j ≤ N := not_le_of_gt hgt
    conv_lhs => arg 3; rw [bzHsInv, dite_eq_right hnot]
    rw [bzHsInv, dite_eq_right hnot]
  · conv_lhs => arg 3; rw [bzHsInv, dite_eq_left hN]
    cases j with
    | zero =>
      have hup : ((3 * 0 + δ + 1 : ℕ) : ℤ) ≤ dysonRank p := by simpa using hp rfl
      have hN1 : shift δ 1 ≤ N := shift_succ_le_of_up p hup
      have hdown1 := dysonRank_upOp_lt δ N 0 p hup
      dsimp only
      rw [bzHsInv, dite_eq_left hN1]
      dsimp only
      rw [dite_eq_right hdown1]
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (downOp_upOp p hup))))
    | succ k =>
      dsimp only
      split_ifs with hup
      · have hN1 : shift δ (k + 2) ≤ N := shift_succ_le_of_up p hup
        have hdown1 := dysonRank_upOp_lt δ N (k + 1) p hup
        rw [bzHsInv, dite_eq_left hN1]
        dsimp only
        rw [dite_eq_right hdown1]
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (downOp_upOp p hup))))
      · have hNk : shift δ k ≤ N := (shift_mono_right δ (Nat.le_succ k)).trans hN
        have hupk := dysonRank_downOp_ge δ N k p hN hup
        rw [bzHsInv, dite_eq_left hNk]
        cases k with
        | zero =>
          dsimp only
          exact Subtype.ext
            (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (upOp_downOp δ N 0 p hN hup))))
        | succ k' =>
          dsimp only
          rw [dite_eq_left hupk]
          exact Subtype.ext
            (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (upOp_downOp δ N (k' + 1) p hN hup))))

private lemma bzHsInv_shift_le {δ N : ℕ}
    {s : {s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2}}
    (hN : shift δ s.1.1 ≤ N) :
    shift δ (bzHsInv δ N s).1.1 ≤ N := by
  rcases s with ⟨⟨j, p⟩, hp⟩
  rw [bzHsInv, dite_eq_left hN]
  cases j with
  | zero =>
    have hup : ((3 * 0 + δ + 1 : ℕ) : ℤ) ≤ dysonRank p := by simpa using hp rfl
    exact shift_succ_le_of_up p hup
  | succ k =>
    dsimp only
    split_ifs with hup
    · exact shift_succ_le_of_up p hup
    · exact (shift_mono_right δ (Nat.le_succ k)).trans hN

private lemma bzHsInv_fst_ne {δ N : ℕ}
    {s : {s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2}}
    (hN : shift δ s.1.1 ≤ N) :
    (bzHsInv δ N s).1.1 ≠ s.1.1 := by
  rcases s with ⟨⟨j, p⟩, hp⟩
  rw [bzHsInv, dite_eq_left hN]
  cases j with
  | zero => exact Nat.one_ne_zero
  | succ k =>
    dsimp only
    split_ifs with hup
    · exact Nat.succ_ne_self (k + 1)
    · exact Nat.ne_of_lt (Nat.lt_succ_self k)

private lemma bzHsInv_sign {δ N : ℕ}
    {s : {s : Σ j : ℕ, (N - shift δ j).Partition // s.1 = 0 → δ + 1 ≤ dysonRank s.2}}
    (hN : shift δ s.1.1 ≤ N) :
    (-1 : ℤ) ^ (bzHsInv δ N s).1.1 = -(-1 : ℤ) ^ s.1.1 := by
  rcases s with ⟨⟨j, p⟩, hp⟩
  rw [bzHsInv, dite_eq_left hN]
  cases j with
  | zero => norm_num
  | succ k =>
    dsimp only
    split_ifs with hup
    · rw [pow_succ']
      ring
    · dsimp only
      rw [pow_succ']
      ring

private lemma finsum_mul_extendZero_sub_eq_sum_range (c g : ℕ → ℤ) {d : ℕ → ℕ} {n B : ℕ}
    (hB : ∀ j, B ≤ j → n < d j) :
    (∑ᶠ j : ℕ, c j * Int.extendZero g ((n : ℤ) - (d j : ℤ))) =
      ∑ j ∈ Finset.range B, c j * Int.extendZero g ((n : ℤ) - (d j : ℤ)) := by
  simp_rw [← smul_eq_mul]
  exact finsum_extendZero_sub_eq_sum_range c g hB

private lemma finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (c g : ℕ → ℤ) {d : ℕ → ℕ} {n N : ℕ}
    (hN : ∀ j, N < j → n < d j) :
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), c j * Int.extendZero g ((n : ℤ) - (d j : ℤ))) =
      ∑ j ∈ Finset.Icc 1 N, c j * Int.extendZero g ((n : ℤ) - (d j : ℤ)) := by
  simp_rw [← smul_eq_mul]
  exact finsum_ici_one_extendZero_sub_eq_sum_Icc c g hN

/-- Unified rank-tail identity for parameter `δ : ℕ`:
$|\{\lambda \vdash N \mid r(\lambda) \ge \delta + 1\}| =
\sum_{j=1}^\infty (-1)^{j+1} p(N - s_\delta(j))$. -/
theorem card_filter_dysonRank_ge_eq_sum_shift (δ N : ℕ) :
    (#{p : N.Partition | ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p} : ℤ) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((shift δ j : ℕ) : ℤ)) := by
  let P : (Σ j : ℕ, (N - shift δ j).Partition) → Prop :=
    fun x ↦ x.1 = 0 → ((δ + 1 : ℕ) : ℤ) ≤ dysonRank x.2
  let J : Finset ℕ := (Finset.range (N + 1)).filter fun j ↦ shift δ j ≤ N
  let T : Finset (Σ j : ℕ, (N - shift δ j).Partition) := J.sigma fun _ ↦ Finset.univ
  let S : Finset {x : Σ j : ℕ, (N - shift δ j).Partition // P x} := T.subtype P
  have hmemS : ∀ s : {x : Σ j : ℕ, (N - shift δ j).Partition // P x},
      s ∈ S ↔ shift δ s.1.1 ≤ N := by
    intro s
    simp only [S, T, J, Finset.mem_subtype, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le ((self_le_shift δ s.1.1).trans h), h⟩⟩
  have hzero : ∑ s ∈ S, (-1 : ℤ) ^ s.1.1 = 0 := by
    refine Finset.sum_eq_zero_of_fixedPointFree_signReversing S (fun s ↦ (-1 : ℤ) ^ s.1.1)
      (bzHsInv δ N) ?_ ?_ ?_ ?_
    · intro s hs
      exact (hmemS _).mpr (bzHsInv_shift_le ((hmemS s).mp hs))
    · intro s _
      exact bzHsInv_involutive δ N s
    · intro s hs hfix
      exact bzHsInv_fst_ne ((hmemS s).mp hs) (congrArg (fun x ↦ x.1.1) hfix)
    · intro s hs
      exact bzHsInv_sign ((hmemS s).mp hs)
  have hsumS :
      ∑ s ∈ S, (-1 : ℤ) ^ s.1.1 =
        ∑ j ∈ Finset.range (N + 1),
          if shift δ j ≤ N then
            (-1 : ℤ) ^ j * ∑ p : (N - shift δ j).Partition,
              if j = 0 → ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p then (1 : ℤ) else 0
          else 0 := by
    dsimp only [S]
    rw [Finset.sum_subtype_eq_sum_filter
      (f := fun x : Σ j : ℕ, (N - shift δ j).Partition ↦ (-1 : ℤ) ^ x.1), Finset.sum_filter]
    simp_rw [T, Finset.sum_sigma, J, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hN
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    · rfl
  rw [Finset.sum_range_succ'] at hsumS
  have h0 :
      (if shift δ 0 ≤ N then
        (-1 : ℤ) ^ 0 * ∑ p : (N - shift δ 0).Partition,
          if (0 : ℕ) = 0 → ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p then (1 : ℤ) else 0
      else 0) = (#{p : N.Partition | ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p} : ℤ) := by
    rw [shift_zero_right, Nat.sub_zero]
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, one_mul, true_implies]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> rfl
  have htail :
      (∑ j ∈ Finset.range N,
        if shift δ (j + 1) ≤ N then
          (-1 : ℤ) ^ (j + 1) * ∑ p : (N - shift δ (j + 1)).Partition,
            if j + 1 = 0 → ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p then (1 : ℤ) else 0
        else 0) =
      ∑ j ∈ Finset.Icc 1 N, (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((shift δ j : ℕ) : ℤ)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm 1 j]
    split_ifs with hN
    · have hsub : ((N : ℤ) - ((shift δ (j + 1) : ℕ) : ℤ)).toNat = N - shift δ (j + 1) := by
        omega
      rw [Int.extendZero_of_nonneg _ (by omega), hsub]
      simp [Finset.card_univ]
    · rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [h0, htail] at hsumS
  have hneg :
      (#{p : N.Partition | ((δ + 1 : ℕ) : ℤ) ≤ dysonRank p} : ℤ) =
        ∑ j ∈ Finset.Icc 1 N, (-1 : ℤ) ^ (j + 1) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            ((N : ℤ) - ((shift δ j : ℕ) : ℤ)) := by
    have hsum_neg :
        (∑ j ∈ Finset.Icc 1 N, (-1 : ℤ) ^ (j + 1) *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            ((N : ℤ) - ((shift δ j : ℕ) : ℤ))) =
        -(∑ j ∈ Finset.Icc 1 N, (-1 : ℤ) ^ j *
          Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
            ((N : ℤ) - ((shift δ j : ℕ) : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    omega
  rw [hneg]
  symm
  refine finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (Fintype.card k.Partition : ℤ)) fun j hj ↦ ?_
  exact lt_of_lt_of_le hj (self_le_shift δ j)

/-- **Positive-rank pentagonal recurrence**:
$R(N) = \sum_{j=1}^\infty (-1)^{j+1} p(N - j(3j+1)/2)$ for every $N \in \mathbb{N}$. -/
theorem posRankCount_eq_sum_pentagonal (N : ℕ) :
    (posRankCount N : ℤ) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) := by
  have hcard : posRankCount N = #{p : N.Partition | ((0 + 1 : ℕ) : ℤ) ≤ dysonRank p} := by
    rw [posRankCount_def]
    congr 1
  rw [hcard]
  simpa only [shift_zero] using card_filter_dysonRank_ge_eq_sum_shift 0 N

/-- **Nonnegative-rank pentagonal recurrence**:
$N(N) = \sum_{j=0}^\infty (-1)^j p(N - j(3j+1)/2)$ for every $N \in \mathbb{N}$. -/
theorem nonnegRankCount_eq_sum_pentagonal (N : ℕ) :
    (nonnegRankCount N : ℤ) =
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) := by
  have hsplit := nonnegRankCount_add_posRankCount N
  have hpos := posRankCount_eq_sum_pentagonal N
  have hB : ∀ j : ℕ, N + 1 ≤ j → N < j * (3 * j + 1) / 2 := fun j hj ↦
    lt_of_lt_of_le (Nat.lt_of_succ_le hj) (self_le_shift 0 j)
  rw [finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ j)
    (fun k ↦ (Fintype.card k.Partition : ℤ)) hB, Finset.sum_range_succ']
  have hIcc :
      (∑ j ∈ Finset.range N, (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - (((j + 1) * (3 * (j + 1) + 1) / 2 : ℕ) : ℤ))) =
      -(posRankCount N : ℤ) := by
    rw [hpos, finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
      (fun k ↦ (Fintype.card k.Partition : ℤ)) (fun j hj ↦ by
        simpa only [shift_zero] using lt_of_lt_of_le hj (self_le_shift 0 j))]
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm 1 j, pow_succ']
    ring
  simp only [zero_mul, Nat.zero_div, CharP.cast_eq_zero, sub_zero, Int.extendZero_natCast,
    pow_zero, one_mul]
  rw [hIcc]
  omega

/-- **Garden of Eden triangular recurrence**:
$G(N) = \sum_{j=1}^\infty (-1)^{j+1} p(N - 3j(j+1)/2)$ for every $N \in \mathbb{N}$. -/
theorem gardenOfEdenCount_eq_sum_three_tri (N : ℕ) :
    (gardenOfEdenCount N : ℤ) =
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) := by
  have hcard :
      gardenOfEdenCount N = #{p : N.Partition | ((1 + 1 : ℕ) : ℤ) ≤ dysonRank p} := by
    rw [gardenOfEdenCount_def]
    refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isGardenOfEden_iff_dysonRank_le_neg_two, dysonRank_conjugate] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      calc p₁ = p₁.conjugate.conjugate := p₁.conjugate_conjugate.symm
        _ = p₂.conjugate.conjugate := congrArg Nat.Partition.conjugate h
        _ = p₂ := p₂.conjugate_conjugate
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨q.conjugate, ?_, q.conjugate_conjugate⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isGardenOfEden_iff_dysonRank_le_neg_two, dysonRank_conjugate]
      omega
  rw [hcard]
  simpa only [shift_one] using card_filter_dysonRank_ge_eq_sum_shift 1 N

/-! ### Merca Corollaries 5.2, 5.3, and 6.2 & 6.3 -/

/-- Alternating pentagonal identity for $a_{r,m}(n)$ and $N(n)$ ($0 \le r < m$):
$\sum_{j=0}^\infty (-1)^j a_{r,m}(n - j(3j+1)/2) = \sum_{j=0}^\infty (mj + r) N(n - mj - r)$. -/
theorem merc_cor_5_2_i {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (nonnegRankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have hB : ∀ N ≤ n, ∀ j : ℕ, n + 1 ≤ j → N < j * (3 * j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le (Nat.lt_of_succ_le hj) (self_le_shift 0 j))
  rw [finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ j)
    (fun k ↦ (congruentPartSum r m k : ℤ)) (hB n le_rfl)]
  refine congruentPartSum_linear_transfer (Finset.range (n + 1)) (fun j ↦ (-1 : ℤ) ^ j)
    (fun j ↦ j * (3 * j + 1) / 2) (fun k ↦ (nonnegRankCount k : ℤ)) hrm n fun N hNn ↦ ?_
  rw [nonnegRankCount_eq_sum_pentagonal N]
  exact (finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ j)
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hB N hNn)).symm

/-- Alternating pentagonal tail identity for $a_{r,m}(n)$ and $R(n)$ ($0 \le r < m$):
$\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - j(3j+1)/2) = \sum_{j=0}^\infty (mj + r) R(n - mj - r)$. -/
theorem merc_cor_5_2_ii {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (posRankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have hN : ∀ N ≤ n, ∀ j : ℕ, n < j → N < j * (3 * j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le hj (self_le_shift 0 j))
  rw [finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (congruentPartSum r m k : ℤ)) (hN n le_rfl)]
  refine congruentPartSum_linear_transfer (Finset.Icc 1 n) (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun j ↦ j * (3 * j + 1) / 2) (fun k ↦ (posRankCount k : ℤ)) hrm n fun N hNn ↦ ?_
  rw [posRankCount_eq_sum_pentagonal N]
  exact (finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hN N hNn)).symm

/-- Combined alternating pentagonal identities for $a_{r,m}(n)$ in terms of $N(n)$ and $R(n)$
for $0 \le r < m$. -/
theorem merc_cor_5_2 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (nonnegRankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (posRankCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) :=
  ⟨merc_cor_5_2_i hrm n, merc_cor_5_2_ii hrm n⟩

/-- Alternating pentagonal identity for $s_m(n)$ and $N(n)$ ($0 < m$):
$\sum_{j=0}^\infty (-1)^j s_m(n - j(3j+1)/2) = \sum_{j=0}^\infty j N(n - mj)$. -/
theorem merc_cor_5_3_i {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (nonnegRankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have hB : ∀ N ≤ n, ∀ j : ℕ, n + 1 ≤ j → N < j * (3 * j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le (Nat.lt_of_succ_le hj) (self_le_shift 0 j))
  rw [finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ j)
    (fun k ↦ (frequentPartSum m k : ℤ)) (hB n le_rfl)]
  refine frequentPartSum_linear_transfer (Finset.range (n + 1)) (fun j ↦ (-1 : ℤ) ^ j)
    (fun j ↦ j * (3 * j + 1) / 2) (fun k ↦ (nonnegRankCount k : ℤ)) hm n fun N hNn ↦ ?_
  rw [nonnegRankCount_eq_sum_pentagonal N]
  exact (finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ j)
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hB N hNn)).symm

/-- Alternating pentagonal tail identity for $s_m(n)$ and $R(n)$ ($0 < m$):
$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - j(3j+1)/2) = \sum_{j=0}^\infty j R(n - mj)$. -/
theorem merc_cor_5_3_ii {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (posRankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have hN : ∀ N ≤ n, ∀ j : ℕ, n < j → N < j * (3 * j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le hj (self_le_shift 0 j))
  rw [finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (frequentPartSum m k : ℤ)) (hN n le_rfl)]
  refine frequentPartSum_linear_transfer (Finset.Icc 1 n) (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun j ↦ j * (3 * j + 1) / 2) (fun k ↦ (posRankCount k : ℤ)) hm n fun N hNn ↦ ?_
  rw [posRankCount_eq_sum_pentagonal N]
  exact (finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hN N hNn)).symm

/-- Combined alternating pentagonal identities for $s_m(n)$ in terms of $N(n)$ and $R(n)$
($0 < m$). -/
theorem merc_cor_5_3 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (nonnegRankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (3 * j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (posRankCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) :=
  ⟨merc_cor_5_3_i hm n, merc_cor_5_3_ii hm n⟩

/-- Alternating triangular identity for $a_{r,m}(n)$ and Garden of Eden counts $G(n)$
($0 \le r < m$, starting at lower limit $j = 1$):
$\sum_{j=1}^\infty (-1)^{j+1} a_{r,m}(n - 3j(j+1)/2) = \sum_{j=0}^\infty (mj + r) G(n - mj - r)$. -/
theorem merc_cor_6_2_i {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have hN : ∀ N ≤ n, ∀ j : ℕ, n < j → N < 3 * j * (j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le hj (by simpa only [shift_one] using self_le_shift 1 j))
  rw [finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (congruentPartSum r m k : ℤ)) (hN n le_rfl)]
  refine congruentPartSum_linear_transfer (Finset.Icc 1 n) (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun j ↦ 3 * j * (j + 1) / 2) (fun k ↦ (gardenOfEdenCount k : ℤ)) hrm n fun N hNn ↦ ?_
  rw [gardenOfEdenCount_eq_sum_three_tri N]
  exact (finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hN N hNn)).symm

/-- Alternating triangular identity for $s_m(n)$ and Garden of Eden counts $G(n)$ ($0 < m$):
$\sum_{j=1}^\infty (-1)^{j+1} s_m(n - 3j(j+1)/2) = \sum_{j=0}^\infty j G(n - mj)$. -/
theorem merc_cor_6_2_ii_of_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have hN : ∀ N ≤ n, ∀ j : ℕ, n < j → N < 3 * j * (j + 1) / 2 := fun N hNn j hj ↦
    lt_of_le_of_lt hNn (lt_of_lt_of_le hj (by simpa only [shift_one] using self_le_shift 1 j))
  rw [finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (frequentPartSum m k : ℤ)) (hN n le_rfl)]
  refine frequentPartSum_linear_transfer (Finset.Icc 1 n) (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun j ↦ 3 * j * (j + 1) / 2) (fun k ↦ (gardenOfEdenCount k : ℤ)) hm n fun N hNn ↦ ?_
  rw [gardenOfEdenCount_eq_sum_three_tri N]
  exact (finsum_ici_one_mul_extendZero_sub_eq_sum_Icc (fun j ↦ (-1 : ℤ) ^ (j + 1))
    (fun k ↦ (Fintype.card k.Partition : ℤ)) (hN N hNn)).symm

/-- Alternating triangular identity for $s_m(n)$ and Garden of Eden counts $G(n)$ under
$0 \le r < m$: $\sum_{j=1}^\infty (-1)^{j+1} s_m(n - 3j(j+1)/2) = \sum_{j=0}^\infty j G(n - mj)$. -/
theorem merc_cor_6_2_ii {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ)) :=
  merc_cor_6_2_ii_of_pos (lt_of_le_of_lt (Nat.zero_le r) hrm) n

/-- Combined alternating triangular identities for $a_{r,m}(n)$ and $s_m(n)$ in terms of
Garden of Eden partition counts $G(n)$ ($0 \le r < m$). -/
theorem merc_cor_6_2 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
    ∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((n : ℤ) - ((m * j : ℕ) : ℤ))) :=
  ⟨merc_cor_6_2_i hrm n, merc_cor_6_2_ii hrm n⟩

/-! ### Compiled-Source Discrepancy Counterexamples -/

private lemma congruentPartSum_one_two_one : congruentPartSum 1 2 1 = 1 := by
  rw [congruentPartSum_def]
  have huniv : (Finset.univ : Finset (1 : ℕ).Partition) = {Nat.Partition.indiscrete 1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim p (Nat.Partition.indiscrete 1)
  rw [huniv, Finset.sum_singleton, Nat.Partition.indiscrete_parts one_ne_zero]
  simp only [Multiset.toFinset_singleton, Nat.ModEq]
  decide

/-- Concrete witness for `erratum_cor_6_2_i_lower_limit` at `(m, r, n) = (2, 1, 1)` (`-1 ≠ 0`). -/
theorem erratum_cor_6_2_i_witness :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ (j + 1) *
      Int.extendZero (fun k ↦ (congruentPartSum 1 2 k : ℤ))
        ((1 : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) = -1) ∧
    (∑ᶠ j : ℕ, ((2 * j + 1 : ℕ) : ℤ) *
      Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
        ((1 : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) = 0) := by
  refine ⟨?_, ?_⟩
  · have h := finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ (-1 : ℤ) ^ (j + 1))
      (fun k ↦ (congruentPartSum 1 2 k : ℤ)) (d := fun j ↦ 3 * j * (j + 1) / 2)
      (n := 1) (B := 1) fun j hj ↦ by
        rcases j with _ | k
        · omega
        · have hshift := two_mul_shift 1 (k + 1)
          rw [shift_one] at hshift
          have h2 : 2 * 3 ≤ 2 * (3 * (k + 1) * (k + 1 + 1) / 2) := by
            rw [hshift]
            nlinarith
          omega
    rw [Finset.sum_range_one] at h
    have harg : ((1 : ℕ) : ℤ) - ((3 * 0 * (0 + 1) / 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := rfl
    rw [harg, Int.extendZero_natCast] at h
    simpa [congruentPartSum_one_two_one] using h
  · have h := finsum_mul_extendZero_sub_eq_sum_range (fun j ↦ ((2 * j + 1 : ℕ) : ℤ))
      (fun k ↦ (gardenOfEdenCount k : ℤ)) (d := fun j ↦ 2 * j + 1)
      (n := 1) (B := 1) fun j hj ↦ by omega
    simpa [Finset.sum_range_one] using h

/-- Disproves starting the alternating triangular sum for $a_{r,m}(n)$ and $G(n)$ at lower limit
`j = 0`, evaluated at `m = 2, r = 1, n = 1` (`-1 ≠ 0`). -/
theorem erratum_cor_6_2_i_lower_limit :
    ¬ ∀ {m r : ℕ}, r < m → ∀ n : ℕ,
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ (j + 1) *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
          ((n : ℤ) - ((3 * j * (j + 1) / 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (gardenOfEdenCount k : ℤ))
          ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  intro h
  obtain ⟨h1, h2⟩ := erratum_cor_6_2_i_witness
  have h211 := h (by omega : 1 < 2) 1
  simp only [Nat.cast_one] at h211
  omega

end Papers.arxiv_2303_06764
