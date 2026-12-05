module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02586.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring

/-!
# Greedy LZ-End Parsing of the Section 5 Lower-Bound Binary String Family

This module defines the binary string family `w_k` and prefix family `W_j` from Section 5
(`Theorem 4` / `thm:lowerbound`) of `arXiv:2302.02586`, establishes the substring-exclusion
invariants on `W_j`, and computes the exact greedy LZ-End parsing `LZEnd(W_j)`
(Equation `eq:lower-greedy`) and its exact size `z_e(w_k) = 2 * K(k) + k + 5`.

## Main definitions

* `Papers.arxiv_2302_02586.lbK`: `K(k) = ∑_{i=1}^k 2^i = 2^(k+1) - 2`.
* `Papers.arxiv_2302_02586.aRun`, `Papers.arxiv_2302_02586.bRun`: unary runs of `a` (`false`)
  and `b` (`true`).
* `Papers.arxiv_2302_02586.lbBase`, `Papers.arxiv_2302_02586.lbTail`,
  `Papers.arxiv_2302_02586.lbPrefix`, `Papers.arxiv_2302_02586.lowerBoundWord`:
  the prefix family `W_j` and target binary strings `w_k`.
* `Papers.arxiv_2302_02586.aRunPhrases`, `Papers.arxiv_2302_02586.greedyPhrasesPrefix`:
  the explicit greedy phrase decompositions.

## Main results

* `Papers.arxiv_2302_02586.not_infix_b_aRun_lbPrefix`: `[true] ++ aRun (j + 1)` never occurs
  in `W_j`.
* `Papers.arxiv_2302_02586.greedyLZEnd_lbPrefix_succ`:
  `LZEnd(W_{j+1}) = LZEnd(W_j), a^{j+1}b^2, b` (Equation `eq:lower-greedy`).
* `Papers.arxiv_2302_02586.greedyLZEndSize_lowerBoundWord`:
  `z_e(w_k) = 2 * K(k) + k + 5`.
-/

public section

namespace Papers.arxiv_2302_02586

/-! ### String Family `w_k` -/

/-- The parameter `K(k) = ∑_{i=1}^k 2^i = 2^(k+1) - 2`. -/
def lbK (k : ℕ) : ℕ :=
  2 ^ (k + 1) - 2

theorem lbK_add_two (k : ℕ) : lbK k + 2 = 2 ^ (k + 1) := by
  unfold lbK
  have h : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
  omega

/-- `lbK k` equals `∑ i ∈ Finset.Icc 1 k, 2 ^ i`. -/
theorem lbK_eq_sum (k : ℕ) : lbK k = ∑ i ∈ Finset.Icc 1 k, 2 ^ i := by
  induction k with
  | zero => simp [lbK]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ← ih]
    have h1 := lbK_add_two k
    have h2 := lbK_add_two (k + 1)
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- A run of `n` copies of `a` (`false`). -/
@[expose] def aRun (n : ℕ) : List Bool :=
  List.replicate n false

/-- A run of `n` copies of `b` (`true`). -/
@[expose] def bRun (n : ℕ) : List Bool :=
  List.replicate n true

/-- The base prefix `W_0 = a^{K(k)+2} b^4 = aa · ∏_{i=1}^k a^{2^i} · b^4`. -/
@[expose] def lbBase (k : ℕ) : List Bool :=
  aRun (lbK k + 2) ++ bRun 4

/-- The suffix blocks `∏_{i=1}^j (a^i b^3)`. -/
@[expose] def lbTail (j : ℕ) : List Bool :=
  (List.range j).flatMap fun t => aRun (t + 1) ++ bRun 3

/-- The prefix `W_j = W_0 · ∏_{i=1}^j (a^i b^3)` of `w_k`. -/
@[expose] def lbPrefix (k j : ℕ) : List Bool :=
  lbBase k ++ lbTail j

/-- The binary string `w_k = W_{K(k)}` of Theorem 4 (`arXiv:2302.02586` Section 5). -/
@[expose] def lowerBoundWord (k : ℕ) : List Bool :=
  lbPrefix k (lbK k)

theorem lbTail_zero : lbTail 0 = [] := by rfl

theorem lbTail_succ (j : ℕ) : lbTail (j + 1) = lbTail j ++ (aRun (j + 1) ++ bRun 3) := by
  simp [lbTail, List.range_succ]

theorem lbPrefix_zero (k : ℕ) : lbPrefix k 0 = lbBase k := by
  simp [lbPrefix, lbTail]

theorem lbPrefix_succ (k j : ℕ) :
    lbPrefix k (j + 1) = lbPrefix k j ++ (aRun (j + 1) ++ bRun 3) := by
  simp [lbPrefix, lbTail_succ, List.append_assoc]

theorem lbPrefix_ne_nil (k j : ℕ) : lbPrefix k j ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [lbPrefix, lbBase, aRun, bRun] at this

theorem lowerBoundWord_ne_nil (k : ℕ) : lowerBoundWord k ≠ [] :=
  lbPrefix_ne_nil k (lbK k)

@[simp] theorem length_aRun (n : ℕ) : (aRun n).length = n := by
  simp [aRun]

@[simp] theorem length_bRun (n : ℕ) : (bRun n).length = n := by
  simp [bRun]

theorem aRun_ne_nil {n : ℕ} (hn : 0 < n) : aRun n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [length_aRun, List.length_nil] at this
  omega

theorem aRun_add (m n : ℕ) : aRun (m + n) = aRun m ++ aRun n := by
  simp only [aRun, List.replicate_add]

@[simp] theorem true_not_mem_aRun (n : ℕ) : true ∉ aRun n := by
  simp [aRun]

theorem bRun_three : bRun 3 = [true, true, true] := rfl

theorem bRun_four : bRun 4 = [true, true, true, true] := rfl

theorem lowerBoundWord_eq_flatten_blocks (k : ℕ) :
    lowerBoundWord k = aRun (lbK k + 2) ++ bRun 4 ++
      ((List.range (lbK k)).map fun t => aRun (t + 1) ++ bRun 3).flatten := by
  unfold lowerBoundWord lbPrefix lbBase lbTail
  simp only [List.flatten_eq_flatMap, List.flatMap_map, List.append_assoc]
  rfl

theorem lowerBoundWord_split_at (k t : ℕ) (ht : t < lbK k) :
    lowerBoundWord k = lbPrefix k t ++ (aRun (t + 1) ++ bRun 3) ++
      ((List.range (lbK k - (t + 1))).flatMap fun r => aRun (t + 1 + r + 1) ++ bRun 3) := by
  have hrange : List.range (lbK k) =
      List.range t ++ [t] ++ (List.range (lbK k - (t + 1))).map (fun r => t + 1 + r) := by
    have hsplit1 : List.range (lbK k) =
        List.range (t + 1) ++ (List.range (lbK k - (t + 1))).map (fun r => t + 1 + r) := by
      conv_lhs => rw [← Nat.add_sub_of_le ht, List.range_add]
    rw [hsplit1, List.range_succ]
  simp only [lowerBoundWord, lbPrefix, lbTail, hrange, List.flatMap_append,
    List.flatMap_singleton, List.flatMap_map, List.append_assoc]

theorem lbPrefix_isPrefix_of_le (k : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    lbPrefix k j₁ <+: lbPrefix k j₂ := by
  have hrange : List.range j₁ <+: List.range j₂ := by
    refine ⟨(List.range (j₂ - j₁)).map (fun r => j₁ + r), ?_⟩
    conv_rhs => rw [← Nat.add_sub_of_le h, List.range_add]
  obtain ⟨r, hr⟩ := hrange
  refine ⟨r.flatMap (fun t => aRun (t + 1) ++ bRun 3), ?_⟩
  simp [lbPrefix, lbTail, ← hr, List.append_assoc]

theorem bRun_suffix_lbPrefix (k j : ℕ) : [true] <:+ lbPrefix k j := by
  cases j with
  | zero =>
    rw [lbPrefix_zero, lbBase, bRun]
    exact ⟨aRun (lbK k + 2) ++ [true, true, true], by simp [List.append_assoc]⟩
  | succ j =>
    rw [lbPrefix_succ, bRun]
    exact ⟨lbPrefix k j ++ aRun (j + 1) ++ [true, true], by simp [List.append_assoc]⟩

/-! ### Substring Exclusion Lemmas on `lbPrefix` -/

/-- No occurrence of `[true, false]` exists in `aRun m ++ bRun n`. -/
private theorem not_infix_true_false_aRun_bRun (m n : ℕ) :
    ¬ ([true, false] <:+: aRun m ++ bRun n) := by
  rintro ⟨s, t, hEq⟩
  have hlen := congrArg List.length hEq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hidx_t : s.length < (aRun m ++ bRun n).length := by rw [List.length_append]; omega
  have hidx_f : s.length + 1 < (aRun m ++ bRun n).length := by rw [List.length_append]; omega
  have ht_val : (aRun m ++ bRun n)[s.length]'hidx_t = true := by
    have h1 := congrArg (fun l => l[s.length]?) hEq
    rw [List.getElem?_eq_getElem hidx_t] at h1
    simp only [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.cons_append, List.getElem?_cons_zero] at h1
    exact Option.some.inj h1.symm
  have hf_val : (aRun m ++ bRun n)[s.length + 1]'hidx_f = false := by
    have h1 := congrArg (fun l => l[s.length + 1]?) hEq
    rw [List.getElem?_eq_getElem hidx_f] at h1
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ s.length)] at h1
    have hsub : s.length + 1 - s.length = 1 := by omega
    rw [hsub] at h1
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
    exact Option.some.inj h1.symm
  have hge_m : m ≤ s.length := by
    by_contra hlt
    push Not at hlt
    have hget : (aRun m ++ bRun n)[s.length]'hidx_t = false := by
      rw [List.getElem_append_left (by simp [aRun]; omega)]
      simp [aRun]
    rw [hget] at ht_val
    exact Bool.false_ne_true ht_val
  have hget2 : (aRun m ++ bRun n)[s.length + 1]'hidx_f = true := by
    rw [List.getElem_append_right (by simp [aRun]; omega)]
    simp [bRun]
  rw [hget2] at hf_val
  exact Bool.false_ne_true hf_val.symm

/-- Any infix `u` of `x ++ bRun n` that ends with `false` is already an infix of `x`. -/
private theorem infix_of_infix_append_bRun {x u : List Bool} {n : ℕ}
    (h : u <:+: x ++ bRun n) (hend : [false] <:+ u) : u <:+: x := by
  obtain ⟨s, t, hEq⟩ := h
  obtain ⟨u', rfl⟩ := hend
  have hlen : (s ++ (u' ++ [false])).length ≤ x.length := by
    by_contra hgt
    push Not at hgt
    have hlen_eq := congrArg List.length hEq
    simp only [List.length_append, List.length_singleton] at hlen_eq hgt
    have hidx : (s ++ u').length < (x ++ bRun n).length := by
      simp only [List.length_append]
      omega
    have hget1 : (x ++ bRun n)[(s ++ u').length]'hidx = true := by
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      simp [bRun]
    have hget2 : (s ++ (u' ++ [false]) ++ t)[(s ++ u').length]? = some false := by
      have hassoc : s ++ (u' ++ [false]) ++ t = (s ++ u') ++ ([false] ++ t) := by
        simp [List.append_assoc]
      rw [hassoc, List.getElem?_append_right (le_refl _)]
      simp
    rw [hEq, List.getElem?_eq_getElem hidx, hget1] at hget2
    exact Bool.false_ne_true (Option.some.inj hget2).symm
  have htake := congrArg (List.take x.length) hEq
  rw [List.take_left] at htake
  refine ⟨s, t.take (x.length - (s ++ (u' ++ [false])).length), ?_⟩
  have htake2 : (s ++ (u' ++ [false]) ++ t).take x.length =
      s ++ (u' ++ [false]) ++ t.take (x.length - (s ++ (u' ++ [false])).length) := by
    rw [List.take_append, List.take_of_length_le hlen]
  rw [← htake2]
  exact htake

/-- `[true] ++ aRun (j + 1)` never occurs as an infix of `lbPrefix k j`. -/
theorem not_infix_b_aRun_lbPrefix (k j : ℕ) :
    ¬ ([true] ++ aRun (j + 1) <:+: lbPrefix k j) := by
  induction j with
  | zero =>
    intro h
    rw [lbPrefix_zero, lbBase] at h
    exact not_infix_true_false_aRun_bRun (lbK k + 2) 4 h
  | succ j ih =>
    intro h
    rw [lbPrefix_succ, ← List.append_assoc] at h
    have hend : [false] <:+ [true] ++ aRun (j + 2) := by
      refine ⟨[true] ++ aRun (j + 1), ?_⟩
      simp [aRun, List.replicate_succ', List.append_assoc]
    have h1 : [true] ++ aRun (j + 2) <:+: lbPrefix k j ++ aRun (j + 1) :=
      infix_of_infix_append_bRun h hend
    obtain ⟨s, t, hEq⟩ := h1
    have hs_lt : s.length < (lbPrefix k j).length := by
      by_contra hge
      push Not at hge
      have hidx : s.length < (lbPrefix k j ++ aRun (j + 1)).length := by
        have := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, aRun, List.length_replicate] at this
        omega
      have hget1 : (lbPrefix k j ++ aRun (j + 1))[s.length]'hidx = false := by
        rw [List.getElem_append_right hge]
        simp [aRun]
      have hget2 : (s ++ ([true] ++ aRun (j + 2)) ++ t)[s.length]? = some true := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      rw [hEq, List.getElem?_eq_getElem hidx, hget1] at hget2
      exact Bool.false_ne_true (Option.some.inj hget2)
    have hle : s.length + 1 + (j + 2) ≤ (lbPrefix k j).length := by
      by_contra hgt
      push Not at hgt
      by_cases hlast : s.length + 1 = (lbPrefix k j).length
      · have hlen := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, aRun, List.length_replicate] at hlen
        omega
      · set pos := (lbPrefix k j).length - 1
        have hidx_lb : pos < (lbPrefix k j).length :=
          Nat.sub_lt (List.length_pos_iff.mpr (lbPrefix_ne_nil k j)) Nat.one_pos
        have htrue : (lbPrefix k j)[pos]'hidx_lb = true := by
          obtain ⟨p, hp⟩ := bRun_suffix_lbPrefix k j
          have hplen : p.length = pos := by
            have := congrArg List.length hp
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hget := congrArg (fun l => l[pos]?) hp
          have hL : (p ++ [true])[pos]? = some true := by
            rw [← hplen, List.getElem?_append_right (le_refl _)]
            simp
          rw [hL, List.getElem?_eq_getElem hidx_lb] at hget
          exact Option.some.inj hget.symm
        have hget1 : (lbPrefix k j ++ aRun (j + 1))[pos]? = some true := by
          rw [List.getElem?_append_left hidx_lb, List.getElem?_eq_getElem hidx_lb, htrue]
        have hget2 : (s ++ ([true] ++ aRun (j + 2)) ++ t)[pos]? = some false := by
          have hs_le : s.length ≤ pos := by omega
          rw [List.append_assoc, List.getElem?_append_right hs_le]
          have hsub : pos - s.length < ([true] ++ aRun (j + 2)).length := by
            simp only [List.length_append, List.length_singleton, aRun, List.length_replicate]
            omega
          rw [List.getElem?_append_left hsub]
          have hge1 : 1 ≤ pos - s.length := by omega
          rw [List.getElem?_append_right (by simpa using hge1)]
          have hsub2 : pos - s.length - 1 < j + 2 := by omega
          simp [aRun, hsub2]
        rw [hEq, hget1] at hget2
        exact Bool.false_ne_true (Option.some.inj hget2).symm
    have htake := congrArg (List.take (lbPrefix k j).length) hEq
    rw [List.take_left] at htake
    have hlen_su : (s ++ ([true] ++ aRun (j + 2))).length ≤ (lbPrefix k j).length := by
      simp only [List.length_append, List.length_singleton, aRun, List.length_replicate]
      omega
    have hinf : [true] ++ aRun (j + 2) <:+: lbPrefix k j := by
      refine ⟨s, t.take ((lbPrefix k j).length - (s ++ ([true] ++ aRun (j + 2))).length), ?_⟩
      have htake2 : (s ++ ([true] ++ aRun (j + 2)) ++ t).take (lbPrefix k j).length =
          s ++ ([true] ++ aRun (j + 2)) ++
            t.take ((lbPrefix k j).length - (s ++ ([true] ++ aRun (j + 2))).length) := by
        rw [List.take_append, List.take_of_length_le hlen_su]
      rw [← htake2]
      exact htake
    have hpre : [true] ++ aRun (j + 1) <+: [true] ++ aRun (j + 2) :=
      ⟨[false], by simp [aRun, List.replicate_succ', List.append_assoc]⟩
    exact ih (hpre.isInfix.trans hinf)

/-- `aRun (j + 1) ++ bRun 3` is never a suffix of `lbPrefix k j`. -/
private theorem not_suffix_aRun_b3_lbPrefix (k j : ℕ) :
    ¬ (aRun (j + 1) ++ bRun 3 <:+ lbPrefix k j) := by
  cases j with
  | zero =>
    rintro ⟨p, hp⟩
    rw [lbPrefix_zero, lbBase] at hp
    have hlen := congrArg List.length hp
    simp only [List.length_append, aRun, bRun, List.length_replicate] at hlen
    have h1 : (p ++ (aRun 1 ++ bRun 3))[p.length]? = some false := by
      rw [List.getElem?_append_right (le_refl _)]
      simp [aRun]
    have h2 : (aRun (lbK k + 2) ++ bRun 4)[p.length]? = some true := by
      have hge : (aRun (lbK k + 2)).length ≤ p.length := by
        simp only [aRun, List.length_replicate]
        omega
      rw [List.getElem?_append_right hge]
      have hsub : p.length - (lbK k + 2) < 4 := by omega
      rw [bRun, List.getElem?_replicate, length_aRun]
      simp [hsub]
    rw [hp, h2] at h1
    exact Bool.false_ne_true (Option.some.inj h1).symm
  | succ j =>
    rintro ⟨p, hp⟩
    rw [lbPrefix_succ] at hp
    obtain ⟨q, hq⟩ := bRun_suffix_lbPrefix k j
    rw [← hq] at hp
    have hlen := congrArg List.length hp
    simp only [List.length_append, List.length_singleton, aRun, bRun, List.length_replicate] at hlen
    have h1 : (p ++ (aRun (j + 2) ++ bRun 3))[q.length]? = some false := by
      rw [List.getElem?_append_right (by omega)]
      have hsub : q.length - p.length < j + 2 := by omega
      rw [List.getElem?_append_left (by simp only [aRun, List.length_replicate]; omega)]
      simp [aRun, hsub]
    have h2 : (q ++ [true] ++ (aRun (j + 1) ++ bRun 3))[q.length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
    rw [hp, h2] at h1
    exact Bool.false_ne_true (Option.some.inj h1).symm

/-- `aRun (j + 1) ++ bRun 3 ++ [false]` is never an infix of `lbPrefix k j`. -/
private theorem not_infix_aRun_b3_a_lbPrefix (k j : ℕ) :
    ¬ (aRun (j + 1) ++ bRun 3 ++ [false] <:+: lbPrefix k j) := by
  induction j with
  | zero =>
    intro h
    rw [lbPrefix_zero, lbBase] at h
    have htf : [true, false] <:+: aRun 1 ++ bRun 3 ++ [false] :=
      ⟨aRun 1 ++ [true, true], [], by simp [aRun, bRun]⟩
    exact not_infix_true_false_aRun_bRun (lbK k + 2) 4 (htf.trans h)
  | succ j ih =>
    intro h
    rw [lbPrefix_succ, ← List.append_assoc] at h
    have hend : [false] <:+ aRun (j + 2) ++ bRun 3 ++ [false] := List.suffix_append _ _
    have h1 : aRun (j + 2) ++ bRun 3 ++ [false] <:+: lbPrefix k j ++ aRun (j + 1) :=
      infix_of_infix_append_bRun h hend
    obtain ⟨s, t, hEq⟩ := h1
    by_cases hle : (s ++ (aRun (j + 2) ++ bRun 3 ++ [false])).length ≤ (lbPrefix k j).length
    · have htake := congrArg (List.take (lbPrefix k j).length) hEq
      rw [List.take_left] at htake
      have hinf : aRun (j + 2) ++ bRun 3 ++ [false] <:+: lbPrefix k j := by
        refine ⟨s, t.take ((lbPrefix k j).length -
            (s ++ (aRun (j + 2) ++ bRun 3 ++ [false])).length), ?_⟩
        have htake2 : (s ++ (aRun (j + 2) ++ bRun 3 ++ [false]) ++ t).take (lbPrefix k j).length =
            s ++ (aRun (j + 2) ++ bRun 3 ++ [false]) ++
              t.take ((lbPrefix k j).length -
                (s ++ (aRun (j + 2) ++ bRun 3 ++ [false])).length) := by
          rw [List.take_append, List.take_of_length_le hle]
        rw [← htake2]
        exact htake
      have hsuf : aRun (j + 1) ++ bRun 3 ++ [false] <:+ aRun (j + 2) ++ bRun 3 ++ [false] :=
        ⟨[false], by simp [aRun, List.replicate_succ, List.append_assoc]⟩
      exact ih (hsuf.isInfix.trans hinf)
    · push Not at hle
      have hlen_pat : (s ++ (aRun (j + 2) ++ bRun 3)).length ≤ (lbPrefix k j).length := by
        by_contra hgt
        push Not at hgt
        set pos := (s ++ (aRun (j + 2) ++ bRun 3)).length - 1
        have hlen_all := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton, aRun, bRun,
          List.length_replicate] at hlen_all hgt
        have hpos_ge : (lbPrefix k j).length ≤ pos := by
          simp only [pos, List.length_append, aRun, bRun, List.length_replicate]
          omega
        have hget1 : (lbPrefix k j ++ aRun (j + 1))[pos]? = some false := by
          rw [List.getElem?_append_right hpos_ge]
          have hsub : pos - (lbPrefix k j).length < j + 1 := by
            simp only [pos, List.length_append, aRun, bRun, List.length_replicate]
            omega
          simp [aRun, hsub]
        have hget2 : (s ++ (aRun (j + 2) ++ bRun 3 ++ [false]) ++ t)[pos]? = some true := by
          have hassoc : s ++ (aRun (j + 2) ++ bRun 3 ++ [false]) ++ t =
              (s ++ (aRun (j + 2) ++ bRun 3)) ++ ([false] ++ t) := by
            simp [List.append_assoc]
          have hlt : pos < (s ++ (aRun (j + 2) ++ bRun 3)).length := by
            simp only [pos, List.length_append, bRun, List.length_replicate]
            omega
          rw [hassoc, List.getElem?_append_left hlt]
          have hge : (s ++ aRun (j + 2)).length ≤ pos := by
            simp only [pos, List.length_append, aRun, bRun, List.length_replicate]
            omega
          rw [← List.append_assoc, List.getElem?_append_right hge]
          have hsub : pos - (s ++ aRun (j + 2)).length < 3 := by
            simp only [pos, List.length_append, aRun, bRun, List.length_replicate]
            omega
          rw [bRun, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h => absurd hsub h)]
        rw [hEq, hget1] at hget2
        exact Bool.false_ne_true (Option.some.inj hget2)
      have heq_len : (s ++ (aRun (j + 2) ++ bRun 3)).length = (lbPrefix k j).length := by
        simp only [List.length_append, List.length_singleton] at hle hlen_pat ⊢
        omega
      have htake := congrArg (List.take (lbPrefix k j).length) hEq
      have hassoc : s ++ (aRun (j + 2) ++ bRun 3 ++ [false]) ++ t =
          (s ++ (aRun (j + 2) ++ bRun 3)) ++ ([false] ++ t) := by
        simp [List.append_assoc]
      rw [hassoc, List.take_left, ← heq_len, List.take_left] at htake
      have hsuf : aRun (j + 1) ++ bRun 3 <:+ lbPrefix k j :=
        ⟨s ++ [false], by
          rw [← htake]
          simp [aRun, List.replicate_succ, List.append_assoc]⟩
      exact not_suffix_aRun_b3_lbPrefix k j hsuf

/-! ### Exact Greedy Parsing of `lbPrefix k j` -/

/-- The `k + 2` greedy phrases covering the initial run `a^{2^(k+1)}`:
`[a, a, a^2, a^4, …, a^{2^k}]`. -/
@[expose] def aRunPhrases (k : ℕ) : List (List Bool) :=
  [false] :: (List.range (k + 1)).map fun r => aRun (2 ^ r)

/-- The `k + 5` greedy phrases covering `W_0 = a^{K(k)+2} b^4`. -/
def greedyPhrasesBase (k : ℕ) : List (List Bool) :=
  aRunPhrases k ++ [[true], [true], [true, true]]

/-- The `2 * j` greedy phrases covering `∏_{i=1}^j (a^i b^3)`: `[a^1 b^2, b, …, a^j b^2, b]`. -/
def greedyPhrasesTail (j : ℕ) : List (List Bool) :=
  (List.range j).flatMap fun t => [aRun (t + 1) ++ bRun 2, [true]]

/-- The full candidate greedy parsing of `W_j = lbPrefix k j`. -/
def greedyPhrasesPrefix (k j : ℕ) : List (List Bool) :=
  greedyPhrasesBase k ++ greedyPhrasesTail j

theorem length_aRunPhrases (k : ℕ) : (aRunPhrases k).length = k + 2 := by
  simp [aRunPhrases]

theorem getElem_aRunPhrases_zero (k : ℕ) :
    (aRunPhrases k)[0]'(by rw [length_aRunPhrases]; omega) = [false] := rfl

theorem getElem?_aRunPhrases_succ (k r : ℕ) (hr : r ≤ k) :
    (aRunPhrases k)[r + 1]? = some (aRun (2 ^ r)) := by
  simp [aRunPhrases, hr]

theorem ne_nil_of_mem_aRunPhrases {k : ℕ} {q : List Bool} (hq : q ∈ aRunPhrases k) :
    q ≠ [] := by
  simp only [aRunPhrases, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨r, _, rfl⟩
  · simp
  · exact aRun_ne_nil (Nat.pos_of_ne_zero (by positivity))

private theorem length_greedyPhrasesBase (k : ℕ) : (greedyPhrasesBase k).length = k + 5 := by
  simp [greedyPhrasesBase, length_aRunPhrases]

private theorem length_greedyPhrasesTail (j : ℕ) : (greedyPhrasesTail j).length = 2 * j := by
  induction j with
  | zero => simp [greedyPhrasesTail]
  | succ j ih =>
    simp only [greedyPhrasesTail, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem length_greedyPhrasesPrefix (k j : ℕ) :
    (greedyPhrasesPrefix k j).length = 2 * j + k + 5 := by
  simp only [greedyPhrasesPrefix, List.length_append, length_greedyPhrasesBase,
    length_greedyPhrasesTail]
  omega

theorem flatten_aRunPhrases_take (k r : ℕ) (hr : r ≤ k + 1) :
    ((aRunPhrases k).take (r + 1)).flatten = aRun (2 ^ r) := by
  induction r with
  | zero => simp [aRunPhrases, aRun]
  | succ r ih =>
    have hlt : r + 1 < (aRunPhrases k).length := by
      rw [length_aRunPhrases]
      omega
    have hget : (aRunPhrases k)[r + 1]'hlt = aRun (2 ^ r) := by
      simp [aRunPhrases]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.flatten_append, List.flatten_singleton, hget, ih (by omega)]
    simp [aRun, Nat.pow_succ, Nat.mul_two]

theorem flatten_aRunPhrases (k : ℕ) :
    (aRunPhrases k).flatten = aRun (lbK k + 2) := by
  have hlen : (aRunPhrases k).length = (k + 1) + 1 := by
    rw [length_aRunPhrases]
  have := flatten_aRunPhrases_take k (k + 1) (le_refl _)
  rw [← hlen, List.take_length] at this
  rw [this, lbK_add_two]

private theorem flatten_greedyPhrasesBase (k : ℕ) :
    (greedyPhrasesBase k).flatten = lbBase k := by
  simp [greedyPhrasesBase, lbBase, flatten_aRunPhrases, bRun]

private theorem flatten_greedyPhrasesTail (j : ℕ) :
    (greedyPhrasesTail j).flatten = lbTail j := by
  induction j with
  | zero => simp [greedyPhrasesTail, lbTail]
  | succ j ih =>
    simp only [greedyPhrasesTail, lbTail, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at ih ⊢
    rw [ih, List.append_assoc]
    simp [bRun]

private theorem flatten_greedyPhrasesPrefix (k j : ℕ) :
    (greedyPhrasesPrefix k j).flatten = lbPrefix k j := by
  simp [greedyPhrasesPrefix, lbPrefix, flatten_greedyPhrasesBase, flatten_greedyPhrasesTail]

private theorem greedyPhrasesTail_take_even (j s : ℕ) (hs : s ≤ j) :
    (greedyPhrasesTail j).take (2 * s) = greedyPhrasesTail s := by
  induction j generalizing s with
  | zero =>
    have : s = 0 := Nat.eq_zero_of_le_zero hs
    subst this; simp [greedyPhrasesTail]
  | succ j ih =>
    have hsplit : greedyPhrasesTail (j + 1) =
        greedyPhrasesTail j ++ [aRun (j + 1) ++ bRun 2, [true]] := by
      simp [greedyPhrasesTail, List.range_succ]
    by_cases hlt : s ≤ j
    · rw [hsplit, List.take_append_of_le_length (by rw [length_greedyPhrasesTail]; omega)]
      exact ih s hlt
    · have hs_eq : s = j + 1 := by omega
      subst hs_eq
      rw [List.take_of_length_le (by rw [length_greedyPhrasesTail])]

private theorem greedyPhrasesTail_take_odd (j s : ℕ) (hs : s < j) :
    (greedyPhrasesTail j).take (2 * s + 1) =
      greedyPhrasesTail s ++ [aRun (s + 1) ++ bRun 2] := by
  have h1 : (greedyPhrasesTail j).take (2 * (s + 1)) = greedyPhrasesTail (s + 1) :=
    greedyPhrasesTail_take_even j (s + 1) (by omega)
  have h2 : greedyPhrasesTail (s + 1) =
      greedyPhrasesTail s ++ [aRun (s + 1) ++ bRun 2, [true]] := by
    simp [greedyPhrasesTail, List.range_succ]
  have h3 : (greedyPhrasesTail j).take (2 * s + 1) =
      ((greedyPhrasesTail j).take (2 * (s + 1))).take (2 * s + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [h3, h1, h2, List.take_append, length_greedyPhrasesTail]
  have hsub : 2 * s + 1 - 2 * s = 1 := by omega
  rw [List.take_of_length_le (by rw [length_greedyPhrasesTail]; omega), hsub]
  simp

private theorem greedyPhrasesPrefix_take_even (k j s : ℕ) (hs : s ≤ j) :
    ((greedyPhrasesPrefix k j).take (k + 5 + 2 * s)).flatten = lbPrefix k s := by
  rw [greedyPhrasesPrefix, List.take_append, length_greedyPhrasesBase,
    List.take_of_length_le (by rw [length_greedyPhrasesBase]; omega)]
  have hsub : k + 5 + 2 * s - (k + 5) = 2 * s := by omega
  rw [hsub, greedyPhrasesTail_take_even j s hs, List.flatten_append,
    flatten_greedyPhrasesBase, flatten_greedyPhrasesTail, lbPrefix]

private theorem greedyPhrasesPrefix_take_odd (k j s : ℕ) (hs : s < j) :
    ((greedyPhrasesPrefix k j).take (k + 5 + 2 * s + 1)).flatten =
      lbPrefix k s ++ (aRun (s + 1) ++ bRun 2) := by
  rw [greedyPhrasesPrefix, List.take_append, length_greedyPhrasesBase,
    List.take_of_length_le (by rw [length_greedyPhrasesBase]; omega)]
  have hsub : k + 5 + 2 * s + 1 - (k + 5) = 2 * s + 1 := by omega
  rw [hsub, greedyPhrasesTail_take_odd j s hs, List.flatten_append, List.flatten_append,
    List.flatten_singleton, flatten_greedyPhrasesBase, flatten_greedyPhrasesTail, lbPrefix,
    List.append_assoc]

private theorem greedyPhrasesPrefix_take_k2 (k j : ℕ) :
    ((greedyPhrasesPrefix k j).take (k + 3)).flatten = aRun (lbK k + 2) ++ [true] := by
  rw [greedyPhrasesPrefix, List.take_append_of_le_length (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.take_append, length_aRunPhrases,
    List.take_of_length_le (by rw [length_aRunPhrases]; omega)]
  have hsub : k + 3 - (k + 2) = 1 := by omega
  rw [hsub, List.flatten_append, flatten_aRunPhrases]
  simp

private theorem greedyPhrasesPrefix_take_k3 (k j : ℕ) :
    ((greedyPhrasesPrefix k j).take (k + 4)).flatten = aRun (lbK k + 2) ++ bRun 2 := by
  rw [greedyPhrasesPrefix, List.take_append_of_le_length (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.take_append, length_aRunPhrases,
    List.take_of_length_le (by rw [length_aRunPhrases]; omega)]
  have hsub : k + 4 - (k + 2) = 2 := by omega
  rw [hsub, List.flatten_append, flatten_aRunPhrases]
  simp [bRun]

private theorem greedyPhrasesPrefix_take_k4 (k j : ℕ) :
    ((greedyPhrasesPrefix k j).take (k + 5)).flatten = lbBase k := by
  rw [greedyPhrasesPrefix, List.take_append_of_le_length (by rw [length_greedyPhrasesBase]),
    List.take_of_length_le (by rw [length_greedyPhrasesBase]), flatten_greedyPhrasesBase]

private theorem greedyPhrasesPrefix_getElem_tail_even (k j t : ℕ) (ht : t < j) :
    (greedyPhrasesPrefix k j)[k + 5 + 2 * t]'(by rw [length_greedyPhrasesPrefix]; omega) =
      aRun (t + 1) ++ bRun 2 := by
  have htake : (greedyPhrasesPrefix k j).take (k + 5 + 2 * t + 1) =
      (greedyPhrasesPrefix k j).take (k + 5 + 2 * t) ++
        [(greedyPhrasesPrefix k j)[k + 5 + 2 * t]'(by rw [length_greedyPhrasesPrefix]; omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem]
    rfl
  have hflat := congrArg List.flatten htake
  rw [List.flatten_append, List.flatten_singleton, greedyPhrasesPrefix_take_odd k j t ht,
    greedyPhrasesPrefix_take_even k j t ht.le] at hflat
  exact (List.append_cancel_left hflat).symm

private theorem greedyPhrasesPrefix_getElem_tail_odd (k j t : ℕ) (ht : t < j) :
    (greedyPhrasesPrefix k j)[k + 5 + 2 * t + 1]'(by rw [length_greedyPhrasesPrefix]; omega) =
      [true] := by
  have hidx_lt : k + 5 + 2 * t + 1 < (greedyPhrasesPrefix k j).length := by
    rw [length_greedyPhrasesPrefix]; omega
  have htake : (greedyPhrasesPrefix k j).take (k + 5 + 2 * (t + 1)) =
      (greedyPhrasesPrefix k j).take (k + 5 + 2 * t + 1) ++
        [(greedyPhrasesPrefix k j)[k + 5 + 2 * t + 1]'hidx_lt] := by
    have hidx : k + 5 + 2 * (t + 1) = k + 5 + 2 * t + 1 + 1 := by omega
    rw [hidx, List.take_add_one, List.getElem?_eq_getElem hidx_lt]
    rfl
  have hflat := congrArg List.flatten htake
  rw [List.flatten_append, List.flatten_singleton, greedyPhrasesPrefix_take_even k j (t + 1) ht,
    greedyPhrasesPrefix_take_odd k j t ht, lbPrefix_succ] at hflat
  have hflat' : lbPrefix k t ++ (aRun (t + 1) ++ bRun 2) ++ [true] =
      lbPrefix k t ++ (aRun (t + 1) ++ bRun 2) ++
        (greedyPhrasesPrefix k j)[k + 5 + 2 * t + 1]'hidx_lt := by
    rw [← hflat]
    simp [bRun, List.append_assoc]
  exact (List.append_cancel_left hflat').symm

private theorem greedyPhrasesPrefix_take_aRun (k j m : ℕ) (hm : m ≤ k + 1) :
    ((greedyPhrasesPrefix k j).take (m + 1)).flatten = aRun (2 ^ m) := by
  rw [greedyPhrasesPrefix, List.take_append_of_le_length (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.take_append_of_le_length (by rw [length_aRunPhrases]; omega)]
  exact flatten_aRunPhrases_take k m hm

private theorem greedyPhrasesPrefix_take_aRun_all (k j : ℕ) :
    ((greedyPhrasesPrefix k j).take (k + 2)).flatten = aRun (lbK k + 2) := by
  rw [greedyPhrasesPrefix, List.take_append_of_le_length (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.take_append_of_le_length (by rw [length_aRunPhrases]),
    List.take_of_length_le (by rw [length_aRunPhrases]), flatten_aRunPhrases]

private theorem greedyPhrasesPrefix_getElem_zero (k j : ℕ) :
    (greedyPhrasesPrefix k j)[0]'(by rw [length_greedyPhrasesPrefix]; omega) = [false] := by
  simp [greedyPhrasesPrefix, greedyPhrasesBase, aRunPhrases]

private theorem greedyPhrasesPrefix_getElem_aRun (k j r : ℕ) (hr : r ≤ k) :
    (greedyPhrasesPrefix k j)[r + 1]'(by rw [length_greedyPhrasesPrefix]; omega) =
      aRun (2 ^ r) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, greedyPhrasesPrefix,
    List.getElem?_append_left (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.getElem?_append_left (by rw [length_aRunPhrases]; omega)]
  simp [aRunPhrases, hr]

private theorem greedyPhrasesPrefix_getElem_k2 (k j : ℕ) :
    (greedyPhrasesPrefix k j)[k + 2]'(by rw [length_greedyPhrasesPrefix]; omega) = [true] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, greedyPhrasesPrefix,
    List.getElem?_append_left (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.getElem?_append_right (by rw [length_aRunPhrases])]
  simp [length_aRunPhrases]

private theorem greedyPhrasesPrefix_getElem_k3 (k j : ℕ) :
    (greedyPhrasesPrefix k j)[k + 3]'(by rw [length_greedyPhrasesPrefix]; omega) = [true] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, greedyPhrasesPrefix,
    List.getElem?_append_left (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.getElem?_append_right (by rw [length_aRunPhrases]; omega)]
  simp [length_aRunPhrases]

private theorem greedyPhrasesPrefix_getElem_k4 (k j : ℕ) :
    (greedyPhrasesPrefix k j)[k + 4]'(by rw [length_greedyPhrasesPrefix]; omega) =
      [true, true] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, greedyPhrasesPrefix,
    List.getElem?_append_left (by rw [length_greedyPhrasesBase]; omega),
    greedyPhrasesBase, List.getElem?_append_right (by rw [length_aRunPhrases]; omega)]
  simp [length_aRunPhrases]

private theorem isLZEndParsing_greedyPhrasesPrefix (k j : ℕ) (hj : j ≤ lbK k) :
    IsLZEndParsing (lbPrefix k j) (greedyPhrasesPrefix k j) := by
  refine ⟨flatten_greedyPhrasesPrefix k j, ?_, ?_⟩
  · intro q hq
    simp only [greedyPhrasesPrefix, greedyPhrasesBase, aRunPhrases, greedyPhrasesTail,
      List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_flatMap,
      List.not_mem_nil, or_false] at hq
    rcases hq with (((rfl | ⟨r, _, rfl⟩) | rfl | rfl | rfl) | ⟨t, _, rfl | rfl⟩)
    · simp
    · simp [aRun]
    · simp
    · simp
    · simp
    · simp [aRun]
    · simp
  · intro i
    have hi_len : i.1 < 2 * j + k + 5 := by simpa [length_greedyPhrasesPrefix] using i.2
    by_cases h0 : i.1 = 0
    · left
      refine ⟨false, ?_, by simp [h0]⟩
      simpa [h0] using greedyPhrasesPrefix_getElem_zero k j
    · by_cases hA : i.1 < k + 2
      · right
        have hr_lt : i.1 - 1 < (greedyPhrasesPrefix k j).length := by
          have := i.2; omega
        refine ⟨⟨i.1 - 1, hr_lt⟩, show i.1 - 1 < i.1 by omega, ?_⟩
        have hget : (greedyPhrasesPrefix k j)[i] = aRun (2 ^ (i.1 - 1)) := by
          have h := greedyPhrasesPrefix_getElem_aRun k j (i.1 - 1) (by omega)
          have hi_eq : (i.1 - 1) + 1 = i.1 := by omega
          simpa [hi_eq] using h
        have htake : ((greedyPhrasesPrefix k j).take (i.1 - 1 + 1)).flatten =
            aRun (2 ^ (i.1 - 1)) := greedyPhrasesPrefix_take_aRun k j (i.1 - 1) (by omega)
        rw [hget, htake]
      · by_cases hB0 : i.1 = k + 2
        · left
          refine ⟨true, by simpa [hB0] using greedyPhrasesPrefix_getElem_k2 k j, ?_⟩
          rw [hB0, greedyPhrasesPrefix_take_aRun_all]
          simp [aRun]
        · by_cases hB1 : i.1 = k + 3
          · right
            refine ⟨⟨k + 2, by rw [length_greedyPhrasesPrefix]; omega⟩,
              show k + 2 < i.1 by omega, ?_⟩
            have hget : (greedyPhrasesPrefix k j)[i] = [true] := by
              simpa [hB1] using greedyPhrasesPrefix_getElem_k3 k j
            rw [hget, greedyPhrasesPrefix_take_k2]
            exact List.suffix_append _ _
          · by_cases hB2 : i.1 = k + 4
            · right
              refine ⟨⟨k + 3, by rw [length_greedyPhrasesPrefix]; omega⟩,
                show k + 3 < i.1 by omega, ?_⟩
              have hget : (greedyPhrasesPrefix k j)[i] = [true, true] := by
                simpa [hB2] using greedyPhrasesPrefix_getElem_k4 k j
              rw [hget, greedyPhrasesPrefix_take_k3]
              exact List.suffix_append _ _
            · set d := i.1 - (k + 5)
              rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
              · have hi_eq : i.1 = k + 5 + 2 * m := by omega
                have hm_lt : m < j := by omega
                right
                refine ⟨⟨k + 3, by rw [length_greedyPhrasesPrefix]; omega⟩,
                  show k + 3 < i.1 by omega, ?_⟩
                have hget : (greedyPhrasesPrefix k j)[i] = aRun (m + 1) ++ bRun 2 := by
                  simpa [hi_eq] using greedyPhrasesPrefix_getElem_tail_even k j m hm_lt
                rw [hget, greedyPhrasesPrefix_take_k3]
                refine ⟨aRun (lbK k + 2 - (m + 1)), ?_⟩
                rw [← List.append_assoc]
                congr 1
                simp only [aRun, ← List.replicate_add]
                congr 1
                omega
              · have hi_eq : i.1 = k + 5 + 2 * m + 1 := by omega
                have hm_lt : m < j := by omega
                right
                refine ⟨⟨k + 2, by rw [length_greedyPhrasesPrefix]; omega⟩,
                  show k + 2 < i.1 by omega, ?_⟩
                have hget : (greedyPhrasesPrefix k j)[i] = [true] := by
                  simpa [hi_eq] using greedyPhrasesPrefix_getElem_tail_odd k j m hm_lt
                rw [hget, greedyPhrasesPrefix_take_k2]
                exact List.suffix_append _ _

/-- Every phrase-end prefix `P_m` with `m ≥ k + 2` ends with `true`. -/
private theorem true_suffix_take_ge_k2 (k j m : ℕ) (hm_ge : k + 2 ≤ m)
    (hm_lt : m < (greedyPhrasesPrefix k j).length) :
    [true] <:+ ((greedyPhrasesPrefix k j).take (m + 1)).flatten := by
  rw [length_greedyPhrasesPrefix] at hm_lt
  by_cases h2 : m = k + 2
  · rw [h2, greedyPhrasesPrefix_take_k2]; exact List.suffix_append _ _
  · by_cases h3 : m = k + 3
    · rw [h3, greedyPhrasesPrefix_take_k3]
      exact ⟨aRun (lbK k + 2) ++ [true], by simp [bRun, List.append_assoc]⟩
    · by_cases h4 : m = k + 4
      · rw [h4, greedyPhrasesPrefix_take_k4]
        exact ⟨aRun (lbK k + 2) ++ [true, true, true], by simp [lbBase, bRun, List.append_assoc]⟩
      · set d := m - (k + 5)
        rcases Nat.even_or_odd d with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hm_eq : m + 1 = k + 5 + 2 * s + 1 := by omega
          rw [hm_eq, greedyPhrasesPrefix_take_odd k j s (by omega)]
          exact ⟨lbPrefix k s ++ aRun (s + 1) ++ [true], by simp [bRun, List.append_assoc]⟩
        · have hm_eq : m + 1 = k + 5 + 2 * (s + 1) := by omega
          rw [hm_eq, greedyPhrasesPrefix_take_even k j (s + 1) (by omega)]
          exact bRun_suffix_lbPrefix k (s + 1)

/-- Main greedy characterization: `greedyPhrasesPrefix k j` is the greedy LZ-End parsing of
`lbPrefix k j` for all `j ≤ lbK k`. -/
theorem isGreedyLZEndParsing_greedyPhrasesPrefix (k j : ℕ) (hj : j ≤ lbK k) :
    IsGreedyLZEndParsing (lbPrefix k j) (greedyPhrasesPrefix k j) := by
  refine ⟨isLZEndParsing_greedyPhrasesPrefix k j hj, ?_⟩
  intro i m hm u hu_pre hu_suf
  have hi_len : i.1 < 2 * j + k + 5 := by simpa [length_greedyPhrasesPrefix] using i.2
  have hm_len : m.1 < 2 * j + k + 5 := by simpa [length_greedyPhrasesPrefix] using m.2
  by_cases hA : i.1 < k + 2
  · have hi_pos : 0 < i.1 := by omega
    set r := i.1 - 1
    have hi_eq : i.1 = r + 1 := by omega
    have htake_m : ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten = aRun (2 ^ m.1) :=
      greedyPhrasesPrefix_take_aRun k j m.1 (by omega)
    have hget_i : (greedyPhrasesPrefix k j)[i] = aRun (2 ^ r) := by
      simpa [hi_eq] using greedyPhrasesPrefix_getElem_aRun k j r (by omega)
    rw [hget_i, aRun, List.length_replicate]
    calc u.length ≤ ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten.length := hu_suf.length_le
      _ = 2 ^ m.1 := by simp [htake_m, aRun]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_cases hB0 : i.1 = k + 2
    · by_contra hgt
      push Not at hgt
      have htake_m : ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten = aRun (2 ^ m.1) :=
        greedyPhrasesPrefix_take_aRun k j m.1 (by omega)
      have hdrop_i : ((greedyPhrasesPrefix k j).drop i.1).flatten = bRun 4 ++ lbTail j := by
        have h1 : ((greedyPhrasesPrefix k j).take i.1).flatten ++
            ((greedyPhrasesPrefix k j).drop i.1).flatten = lbPrefix k j := by
          rw [← List.flatten_append, List.take_append_drop, flatten_greedyPhrasesPrefix]
        rw [hB0, greedyPhrasesPrefix_take_aRun_all, lbPrefix, lbBase, List.append_assoc] at h1
        rw [hB0]
        exact List.append_cancel_left h1
      have hu_ne : u ≠ [] := by
        intro hnil; rw [hnil] at hgt; simp at hgt
      have htrue_mem : true ∈ u := by
        obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hu_ne
        rw [hdrop_i] at hu_pre
        obtain ⟨t, ht⟩ := hu_pre
        have h0 := congrArg List.head? ht
        simp [bRun] at h0
        simp [h0]
      have hmem_m : true ∈ aRun (2 ^ m.1) := htake_m ▸ hu_suf.subset htrue_mem
      simp [aRun] at hmem_m
    · by_cases hB1 : i.1 = k + 3
      · by_contra hgt
        push Not at hgt
        have hget_i : (greedyPhrasesPrefix k j)[i] = [true] := by
          simpa [hB1] using greedyPhrasesPrefix_getElem_k3 k j
        rw [hget_i, List.length_singleton] at hgt
        have hdrop_i : ((greedyPhrasesPrefix k j).drop i.1).flatten = bRun 3 ++ lbTail j := by
          have h1 : ((greedyPhrasesPrefix k j).take i.1).flatten ++
              ((greedyPhrasesPrefix k j).drop i.1).flatten = lbPrefix k j := by
            rw [← List.flatten_append, List.take_append_drop, flatten_greedyPhrasesPrefix]
          rw [hB1] at h1 ⊢
          rw [greedyPhrasesPrefix_take_k2, lbPrefix, lbBase] at h1
          have h1' :
              aRun (lbK k + 2) ++ [true] ++ ((greedyPhrasesPrefix k j).drop (k + 3)).flatten =
              aRun (lbK k + 2) ++ [true] ++ (bRun 3 ++ lbTail j) := by
            simpa [bRun, List.append_assoc] using h1
          exact List.append_cancel_left h1'
        have hbb_pre : [true, true] <+: u := by
          rw [hdrop_i] at hu_pre
          have htake2 := congrArg (List.take 2) (isPrefix_eq_take hu_pre)
          rw [List.take_take, Nat.min_eq_left (by omega)] at htake2
          have htake_b : (bRun 3 ++ lbTail j).take 2 = [true, true] := by simp [bRun]
          rw [htake_b] at htake2
          exact htake2 ▸ List.take_prefix 2 u
        have hbb_inf : [true, true] <:+: ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten :=
          hbb_pre.isInfix.trans hu_suf.isInfix
        have hcount : (((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten).count true ≤ 1 := by
          by_cases hm2 : m.1 = k + 2
          · rw [hm2, greedyPhrasesPrefix_take_k2]
            simp [aRun, List.count_replicate]
          · rw [greedyPhrasesPrefix_take_aRun k j m.1 (by omega)]
            simp [aRun, List.count_replicate]
        obtain ⟨s, t, hEq⟩ := hbb_inf
        have hc := congrArg (List.count true) hEq
        simp only [List.count_append, List.count_cons_self, List.count_nil] at hc
        omega
      · by_cases hB2 : i.1 = k + 4
        · by_contra hgt
          push Not at hgt
          have hget_i : (greedyPhrasesPrefix k j)[i] = [true, true] := by
            simpa [hB2] using greedyPhrasesPrefix_getElem_k4 k j
          rw [hget_i] at hgt
          simp only [List.length_cons, List.length_nil] at hgt
          have hdrop_i :
              ((greedyPhrasesPrefix k j).drop i.1).flatten = [true, true] ++ lbTail j := by
            have h1 : ((greedyPhrasesPrefix k j).take i.1).flatten ++
                ((greedyPhrasesPrefix k j).drop i.1).flatten = lbPrefix k j := by
              rw [← List.flatten_append, List.take_append_drop, flatten_greedyPhrasesPrefix]
            rw [hB2] at h1 ⊢
            rw [greedyPhrasesPrefix_take_k3, lbPrefix, lbBase] at h1
            have h1' :
                aRun (lbK k + 2) ++ bRun 2 ++ ((greedyPhrasesPrefix k j).drop (k + 4)).flatten =
                aRun (lbK k + 2) ++ bRun 2 ++ ([true, true] ++ lbTail j) := by
              simpa [bRun, List.append_assoc] using h1
            exact List.append_cancel_left h1'
          cases j with
          | zero =>
            rw [hdrop_i, lbTail_zero, List.append_nil] at hu_pre
            have := hu_pre.length_le
            simp only [List.length_cons, List.length_nil] at this
            omega
          | succ j' =>
            have htail_pre : [false] <+: lbTail (j' + 1) := by
              have h0 : lbTail (j' + 1) = (aRun 1 ++ bRun 3) ++
                  ((List.range j').flatMap fun t => aRun (t + 2) ++ bRun 3) := by
                simp only [lbTail, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
              rw [h0]
              exact ⟨bRun 3 ++ ((List.range j').flatMap fun t => aRun (t + 2) ++ bRun 3), by
                simp [aRun]⟩
            obtain ⟨rest, hrest⟩ := htail_pre
            rw [hdrop_i, ← hrest] at hu_pre
            have htf_pre : [true, true, false] <+: u := by
              have htake3 := congrArg (List.take 3) (isPrefix_eq_take hu_pre)
              rw [List.take_take, Nat.min_eq_left (by omega)] at htake3
              have h3 : ([true, true] ++ ([false] ++ rest)).take 3 = [true, true, false] := by simp
              rw [h3] at htake3
              exact htake3 ▸ List.take_prefix 3 u
            have htf_inf :
                [true, false] <:+: ((greedyPhrasesPrefix k (j' + 1)).take (m.1 + 1)).flatten := by
              have hsub : [true, false] <:+: [true, true, false] := ⟨[true], [], rfl⟩
              exact (hsub.trans htf_pre.isInfix).trans hu_suf.isInfix
            have hm_pre : ((greedyPhrasesPrefix k (j' + 1)).take (m.1 + 1)).flatten <+:
                aRun (lbK k + 2) ++ bRun 2 := by
              rw [← greedyPhrasesPrefix_take_k3 k (j' + 1)]
              exact List.IsPrefix.flatten (take_isPrefix_take_of_le _ (by omega))
            exact not_infix_true_false_aRun_bRun (lbK k + 2) 2 (htf_inf.trans hm_pre.isInfix)
        · set d := i.1 - (k + 5)
          rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hi_eq : i.1 = k + 5 + 2 * t := by omega
            have ht_lt : t < j := by omega
            have hget_i : (greedyPhrasesPrefix k j)[i] = aRun (t + 1) ++ bRun 2 := by
              simpa [hi_eq] using greedyPhrasesPrefix_getElem_tail_even k j t ht_lt
            by_contra hgt
            push Not at hgt
            rw [hget_i] at hgt
            simp only [List.length_append, aRun, bRun, List.length_replicate] at hgt
            have hdrop_i : ((greedyPhrasesPrefix k j).drop i.1).flatten =
                (aRun (t + 1) ++ bRun 3) ++
                  ((List.range (j - (t + 1))).flatMap fun r =>
                    aRun (t + 1 + r + 1) ++ bRun 3) := by
              have h1 : ((greedyPhrasesPrefix k j).take i.1).flatten ++
                  ((greedyPhrasesPrefix k j).drop i.1).flatten = lbPrefix k j := by
                rw [← List.flatten_append, List.take_append_drop, flatten_greedyPhrasesPrefix]
              rw [hi_eq] at h1 ⊢
              rw [greedyPhrasesPrefix_take_even k j t ht_lt.le] at h1
              have htail_split : lbPrefix k j =
                  lbPrefix k t ++ ((aRun (t + 1) ++ bRun 3) ++
                    ((List.range (j - (t + 1))).flatMap fun r =>
                      aRun (t + 1 + r + 1) ++ bRun 3)) := by
                have hrange : List.range j =
                    List.range t ++ [t] ++
                      (List.range (j - (t + 1))).map (fun r => t + 1 + r) := by
                  have hlt1 : t + 1 ≤ j := ht_lt
                  have hsplit1 : List.range j =
                      List.range (t + 1) ++
                        (List.range (j - (t + 1))).map (fun r => t + 1 + r) := by
                    conv_lhs => rw [← Nat.add_sub_of_le hlt1, List.range_add]
                  rw [hsplit1, List.range_succ]
                simp only [lbPrefix, lbTail, hrange, List.flatMap_append, List.flatMap_singleton,
                  List.flatMap_map, List.append_assoc]
              rw [htail_split] at h1
              exact List.append_cancel_left h1
            by_cases hu_eq : u.length = t + 4
            · have hu_val : u = aRun (t + 1) ++ bRun 3 := by
                rw [isPrefix_eq_take hu_pre, hu_eq, hdrop_i]
                have hlen1 : (aRun (t + 1) ++ bRun 3).length = t + 4 := by
                  simp [aRun, bRun]
                rw [← hlen1, List.take_left]
              rw [hu_val] at hu_suf
              have hm_lt_i : m.1 < k + 5 + 2 * t := by omega
              by_cases hmA : m.1 < k + 2
              · rw [greedyPhrasesPrefix_take_aRun k j m.1 (by omega)] at hu_suf
                have : true ∈ aRun (2 ^ m.1) := hu_suf.subset (by simp [bRun])
                simp [aRun] at this
              · by_cases hm2 : m.1 = k + 2
                · rw [hm2, greedyPhrasesPrefix_take_k2] at hu_suf
                  obtain ⟨p, hp⟩ := hu_suf
                  have hc := congrArg (List.count true) hp
                  simp only [List.count_append, aRun, bRun, List.count_replicate,
                    List.count_singleton] at hc
                  simp at hc
                · by_cases hm3 : m.1 = k + 3
                  · rw [hm3, greedyPhrasesPrefix_take_k3] at hu_suf
                    obtain ⟨p, hp⟩ := hu_suf
                    have hc := congrArg (List.count true) hp
                    simp only [List.count_append, aRun, bRun, List.count_replicate] at hc
                    simp at hc
                  · by_cases hm4 : m.1 = k + 4
                    · rw [hm4, greedyPhrasesPrefix_take_k4] at hu_suf
                      have h0 : aRun (t + 1) ++ bRun 3 <:+ lbPrefix k 0 := by
                        rwa [lbPrefix_zero]
                      have hsub : aRun 1 ++ bRun 3 <:+ aRun (t + 1) ++ bRun 3 :=
                        ⟨aRun t, by
                          rw [← List.append_assoc]
                          congr 1
                          simp only [aRun, ← List.replicate_add]⟩
                      exact not_suffix_aRun_b3_lbPrefix k 0 (hsub.trans h0)
                    · set dm := m.1 - (k + 5)
                      rcases Nat.even_or_odd dm with ⟨s, hs⟩ | ⟨s, hs⟩
                      · have hm_eq : m.1 + 1 = k + 5 + 2 * s + 1 := by omega
                        have hs_lt : s < t := by omega
                        rw [hm_eq, greedyPhrasesPrefix_take_odd k j s (by omega)] at hu_suf
                        obtain ⟨p, hp⟩ := hu_suf
                        have hlen_p := congrArg List.length hp
                        simp only [List.length_append, aRun, bRun,
                          List.length_replicate] at hlen_p
                        set idx := (lbPrefix k s).length + s
                        have hpos : idx = p.length + (t + 1) := by omega
                        have h1 : (p ++ (aRun (t + 1) ++ bRun 3))[idx]? = some true := by
                          rw [hpos, List.getElem?_append_right (by omega)]
                          have hsub : p.length + (t + 1) - p.length = t + 1 := by omega
                          rw [hsub, List.getElem?_append_right (by simp [aRun])]
                          simp [aRun, bRun]
                        have h2 :
                            (lbPrefix k s ++ (aRun (s + 1) ++ bRun 2))[idx]? = some false := by
                          rw [List.getElem?_append_right (Nat.le_add_right _ _)]
                          have hsub : idx - (lbPrefix k s).length = s := by omega
                          rw [hsub, List.getElem?_append_left (by simp [aRun])]
                          simp [aRun]
                        rw [hp, h2] at h1
                        exact Bool.false_ne_true (Option.some.inj h1)
                      · have hm_eq : m.1 + 1 = k + 5 + 2 * (s + 1) := by omega
                        have hs_lt : s + 1 ≤ t := by omega
                        rw [hm_eq, greedyPhrasesPrefix_take_even k j (s + 1) (by omega)] at hu_suf
                        have hsub : aRun (s + 2) ++ bRun 3 <:+ aRun (t + 1) ++ bRun 3 :=
                          ⟨aRun (t + 1 - (s + 2)), by
                            rw [← List.append_assoc]
                            congr 1
                            simp only [aRun, ← List.replicate_add]
                            congr 1
                            omega⟩
                        exact not_suffix_aRun_b3_lbPrefix k (s + 1) (hsub.trans hu_suf)
            · have hu_ge : t + 5 ≤ u.length := by omega
              have hrem_gt : t + 1 < j := by
                by_contra hle
                have hsub0 : j - (t + 1) = 0 := by omega
                rw [hdrop_i, hsub0] at hu_pre
                have := hu_pre.length_le
                simp only [List.range_zero, List.flatMap_nil, List.append_nil,
                  List.length_append, aRun, bRun, List.length_replicate] at this
                omega
              have hrest_pre : [false] <+:
                  ((List.range (j - (t + 1))).flatMap fun r =>
                    aRun (t + 1 + r + 1) ++ bRun 3) := by
                have hpos : 0 < j - (t + 1) := by omega
                obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
                rw [hq', List.range_succ_eq_map, List.flatMap_cons]
                exact ⟨aRun (t + 1) ++ bRun 3 ++
                  ((List.range q').map Nat.succ).flatMap (fun r => aRun (t + 1 + r + 1) ++ bRun 3),
                  by simp [aRun, List.replicate_succ, List.append_assoc]⟩
              obtain ⟨rest, hrest⟩ := hrest_pre
              rw [hdrop_i, ← hrest] at hu_pre
              have hpat_pre : aRun (t + 1) ++ bRun 3 ++ [false] <+: u := by
                have htake := congrArg (List.take (t + 5)) (isPrefix_eq_take hu_pre)
                rw [List.take_take, Nat.min_eq_left hu_ge] at htake
                have hlen5 : (aRun (t + 1) ++ bRun 3 ++ [false]).length = t + 5 := by
                  simp [aRun, bRun]
                have h5 : (aRun (t + 1) ++ bRun 3 ++ ([false] ++ rest)).take (t + 5) =
                    aRun (t + 1) ++ bRun 3 ++ [false] := by
                  rw [← List.append_assoc, ← hlen5, List.take_left]
                rw [h5] at htake
                exact htake ▸ List.take_prefix (t + 5) u
              have hm_pre :
                  ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten <+: lbPrefix k t := by
                rw [← greedyPhrasesPrefix_take_even k j t ht_lt.le]
                exact List.IsPrefix.flatten (take_isPrefix_take_of_le _ (by omega))
              exact not_infix_aRun_b3_a_lbPrefix k t
                ((hpat_pre.isInfix.trans hu_suf.isInfix).trans hm_pre.isInfix)
          · have hi_eq : i.1 = k + 5 + 2 * t + 1 := by omega
            have ht_lt : t < j := by omega
            have hget_i : (greedyPhrasesPrefix k j)[i] = [true] := by
              simpa [hi_eq] using greedyPhrasesPrefix_getElem_tail_odd k j t ht_lt
            by_contra hgt
            push Not at hgt
            rw [hget_i, List.length_singleton] at hgt
            have hdrop_i : ((greedyPhrasesPrefix k j).drop i.1).flatten =
                [true] ++
                  ((List.range (j - (t + 1))).flatMap fun r =>
                    aRun (t + 1 + r + 1) ++ bRun 3) := by
              have h1 : ((greedyPhrasesPrefix k j).take i.1).flatten ++
                  ((greedyPhrasesPrefix k j).drop i.1).flatten = lbPrefix k j := by
                rw [← List.flatten_append, List.take_append_drop, flatten_greedyPhrasesPrefix]
              rw [hi_eq] at h1 ⊢
              rw [greedyPhrasesPrefix_take_odd k j t ht_lt] at h1
              have htail_split : lbPrefix k j =
                  (lbPrefix k t ++ (aRun (t + 1) ++ bRun 2)) ++
                    ([true] ++ ((List.range (j - (t + 1))).flatMap fun r =>
                      aRun (t + 1 + r + 1) ++ bRun 3)) := by
                have hrange : List.range j =
                    List.range t ++ [t] ++
                      (List.range (j - (t + 1))).map (fun r => t + 1 + r) := by
                  have hlt1 : t + 1 ≤ j := ht_lt
                  have hsplit1 : List.range j =
                      List.range (t + 1) ++
                        (List.range (j - (t + 1))).map (fun r => t + 1 + r) := by
                    conv_lhs => rw [← Nat.add_sub_of_le hlt1, List.range_add]
                  rw [hsplit1, List.range_succ]
                simp only [lbPrefix, lbTail, hrange, List.flatMap_append, List.flatMap_singleton,
                  List.flatMap_map, List.append_assoc]
                congr 2
              rw [htail_split] at h1
              exact List.append_cancel_left h1
            have hrem_gt : t + 1 < j := by
              by_contra hle
              have hsub0 : j - (t + 1) = 0 := by omega
              rw [hdrop_i, hsub0] at hu_pre
              have := hu_pre.length_le
              simp only [List.range_zero, List.flatMap_nil, List.append_nil,
                List.length_singleton] at this
              omega
            have hrest_pre : aRun (t + 2) <+:
                ((List.range (j - (t + 1))).flatMap fun r =>
                  aRun (t + 1 + r + 1) ++ bRun 3) := by
              have hpos : 0 < j - (t + 1) := by omega
              obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
              rw [hq', List.range_succ_eq_map, List.flatMap_cons]
              exact ⟨bRun 3 ++
                ((List.range q').map Nat.succ).flatMap (fun r => aRun (t + 1 + r + 1) ++ bRun 3),
                by simp [List.append_assoc]⟩
            obtain ⟨rest, hrest⟩ := hrest_pre
            rw [hdrop_i, ← hrest] at hu_pre
            by_cases hu_le : u.length ≤ t + 3
            · have hu_val : u = [true] ++ aRun (u.length - 1) := by
                rw [isPrefix_eq_take hu_pre]
                rw [List.take_append]
                have hge1 : 1 ≤ u.length := by omega
                rw [List.take_of_length_le (by simpa using hge1), List.length_singleton,
                  List.take_append_of_le_length (by simp [aRun]; omega)]
                simp [aRun]
              by_cases hmA : m.1 < k + 2
              · rw [hu_val, greedyPhrasesPrefix_take_aRun k j m.1 (by omega)] at hu_suf
                have : true ∈ aRun (2 ^ m.1) := hu_suf.subset (by simp)
                simp [aRun] at this
              · have htrue_end : [true] <:+ ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten :=
                  true_suffix_take_ge_k2 k j m.1 (by omega) m.2
                have hfalse_end :
                    [false] <:+ ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten := by
                  have hf : [false] <:+ u := by
                    rw [hu_val]
                    refine ⟨[true] ++ aRun (u.length - 2), ?_⟩
                    simp only [aRun, List.append_assoc, ← List.replicate_succ']
                    congr 2
                    omega
                  exact hf.trans hu_suf
                obtain ⟨p1, hp1⟩ := htrue_end
                obtain ⟨p2, hp2⟩ := hfalse_end
                have hlast := congrArg List.getLast? (hp1.trans hp2.symm)
                simp at hlast
            · have hpat_pre : [true] ++ aRun (t + 2) <+: u := by
                have htake := congrArg (List.take (t + 3)) (isPrefix_eq_take hu_pre)
                rw [List.take_take, Nat.min_eq_left (by omega)] at htake
                have h3 : ([true] ++ (aRun (t + 2) ++ rest)).take (t + 3) =
                    [true] ++ aRun (t + 2) := by
                  rw [← List.append_assoc]
                  have hlen3 : ([true] ++ aRun (t + 2)).length = t + 3 := by simp [aRun]
                  rw [← hlen3, List.take_left]
                rw [h3] at htake
                exact htake ▸ List.take_prefix (t + 3) u
              have hm_pre : ((greedyPhrasesPrefix k j).take (m.1 + 1)).flatten <+:
                  lbPrefix k (t + 1) := by
                rw [← greedyPhrasesPrefix_take_even k j (t + 1) (by omega)]
                exact List.IsPrefix.flatten (take_isPrefix_take_of_le _ (by omega))
              exact not_infix_b_aRun_lbPrefix k (t + 1)
                ((hpat_pre.isInfix.trans hu_suf.isInfix).trans hm_pre.isInfix)

/-- Exact greedy LZ-End parsing of `W_j = lbPrefix k j`. -/
theorem greedyLZEnd_lbPrefix (k j : ℕ) (hj : j ≤ lbK k) :
    greedyLZEnd (lbPrefix k j) = greedyPhrasesPrefix k j :=
  (isGreedyLZEndParsing_greedyPhrasesPrefix k j hj).eq_greedyLZEnd.symm

/-- Equation (`eq:lower-greedy`, `arXiv:2302.02586` Section 5):
`LZEnd(W_{j+1}) = LZEnd(W_j), a^{j+1}b^2, b` for `j + 1 ≤ K(k)`. -/
theorem greedyLZEnd_lbPrefix_succ (k j : ℕ) (hj : j + 1 ≤ lbK k) :
    greedyLZEnd (lbPrefix k (j + 1)) =
      greedyLZEnd (lbPrefix k j) ++ [aRun (j + 1) ++ bRun 2, [true]] := by
  rw [greedyLZEnd_lbPrefix k (j + 1) hj, greedyLZEnd_lbPrefix k j (by omega)]
  simp [greedyPhrasesPrefix, greedyPhrasesTail, List.range_succ, List.append_assoc]

/-- The greedy LZ-End parsing of `w_k` has exact size `2 * K(k) + k + 5`. -/
theorem greedyLZEndSize_lowerBoundWord (k : ℕ) :
    greedyLZEndSize (lowerBoundWord k) = 2 * lbK k + k + 5 := by
  rw [greedyLZEndSize_eq_length, lowerBoundWord, greedyLZEnd_lbPrefix k (lbK k) (le_refl _),
    length_greedyPhrasesPrefix]

end Papers.arxiv_2302_02586
