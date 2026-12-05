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

public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2302_02586.LowerBoundGreedy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Lower Bound for Greedy vs. Optimal LZ-End Parsing

This module completes Section 5 (`Theorem 4` / `thm:lowerbound`) of `arXiv:2302.02586`:
constructing the smaller LZ-End parsing of `w_k` of size `K(k) + k + 6`, establishing the lower
bound `K(k) + 1 ≤ z_no(w_k) ≤ z_end(w_k)`, and proving that the ratio `z_e(w_k) / z_end(w_k)`
(as well as `z_e(w_k) / z_no(w_k)`) asymptotically converges to `2`.

## Main definitions

* `Papers.arxiv_2302_02586.smallPhrases`: explicit LZ-End parsing of `w_k` of size `K(k) + k + 6`.

## Main results

* `Papers.arxiv_2302_02586.optLZEndSize_lowerBoundWord_le`:
  `z_end(w_k) ≤ K(k) + k + 6`.
* `Papers.arxiv_2302_02586.lbK_add_one_le_lz77NoSize_lowerBoundWord`:
  `K(k) + 1 ≤ z_no(w_k) ≤ z_end(w_k)`.
* `Papers.arxiv_2302_02586.exists_binary_family_ratio_tendsto_two` (`Theorem 4`):
  there exists a family of binary strings with `z_e(w_k) / z_end(w_k) → 2`.
* `Papers.arxiv_2302_02586.tendsto_ratio_greedy_lz77No_two`:
  the same binary family satisfies `z_e(w_k) / z_no(w_k) → 2`.
-/

public section

namespace Papers.arxiv_2302_02586

open Filter Topology

/-! ### Smaller LZ-End Parsing of `w_k` (`z_end(w_k) ≤ K(k) + k + 6`) -/

/-- The smaller LZ-End parsing of `w_k`:
`a, a, a^2, …, a^{2^k}, b, b, b, b, a^1 b^3, …, a^K b^3` of size `K(k) + k + 6`. -/
def smallPhrases (k : ℕ) : List (List Bool) :=
  aRunPhrases k ++ [[true], [true], [true], [true]] ++
    (List.range (lbK k)).map fun t => aRun (t + 1) ++ bRun 3

theorem length_smallPhrases (k : ℕ) : (smallPhrases k).length = lbK k + k + 6 := by
  simp only [smallPhrases, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, length_aRunPhrases]
  omega

private theorem flatten_smallPhrases (k : ℕ) :
    (smallPhrases k).flatten = lowerBoundWord k := by
  rw [smallPhrases, List.flatten_append, List.flatten_append, flatten_aRunPhrases,
    lowerBoundWord_eq_flatten_blocks, bRun_four]
  rfl

private theorem smallPhrases_getElem_aRun (k r : ℕ) (hr : r ≤ k) :
    (smallPhrases k)[r + 1]'(by rw [length_smallPhrases]; omega) = aRun (2 ^ r) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, smallPhrases, List.append_assoc,
    List.getElem?_append_left (by rw [length_aRunPhrases]; omega)]
  exact getElem?_aRunPhrases_succ k r hr

private theorem smallPhrases_getElem_b (k m : ℕ) (hm1 : k + 2 ≤ m) (hm2 : m < k + 6) :
    (smallPhrases k)[m]'(by rw [length_smallPhrases]; omega) = [true] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, smallPhrases,
    List.getElem?_append_left (by simp [length_aRunPhrases]; omega),
    List.getElem?_append_right (by rw [length_aRunPhrases]; omega)]
  have hd : m - (aRunPhrases k).length < 4 := by rw [length_aRunPhrases]; omega
  interval_cases (m - (aRunPhrases k).length) <;> rfl

private theorem smallPhrases_getElem_tail (k t : ℕ) (ht : t < lbK k) :
    (smallPhrases k)[k + 6 + t]'(by rw [length_smallPhrases]; omega) =
      aRun (t + 1) ++ bRun 3 := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, smallPhrases,
    List.getElem?_append_right (by simp [length_aRunPhrases])]
  have hsub : k + 6 + t - (aRunPhrases k ++ [[true], [true], [true], [true]]).length = t := by
    simp [length_aRunPhrases]
  rw [hsub]
  simp [ht]

/-- `smallPhrases k` is a valid LZ-End parsing of `lowerBoundWord k`. -/
theorem isLZEndParsing_smallPhrases (k : ℕ) :
    IsLZEndParsing (lowerBoundWord k) (smallPhrases k) := by
  refine ⟨flatten_smallPhrases k, ?_, ?_⟩
  · intro q hq
    simp only [smallPhrases, List.mem_append, List.mem_cons, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hq
    rcases hq with ((hqA | rfl | rfl | rfl | rfl) | ⟨t, _, rfl⟩)
    · exact ne_nil_of_mem_aRunPhrases hqA
    · simp
    · simp
    · simp
    · simp
    · intro h
      exact aRun_ne_nil (Nat.succ_pos t) (List.append_eq_nil_iff.mp h).1
  · intro i
    have hi_len : i.1 < lbK k + k + 6 := by simpa [length_smallPhrases] using i.2
    have htake_aRun (r : ℕ) (hr : r ≤ k + 1) :
        ((smallPhrases k).take (r + 1)).flatten = aRun (2 ^ r) := by
      rw [smallPhrases, List.append_assoc,
        List.take_append_of_le_length (by rw [length_aRunPhrases]; omega)]
      exact flatten_aRunPhrases_take k r hr
    have htake_b1 : ((smallPhrases k).take (k + 3)).flatten = aRun (lbK k + 2) ++ [true] := by
      rw [smallPhrases,
        List.take_append_of_le_length (by simp [length_aRunPhrases]),
        List.take_append, length_aRunPhrases,
        List.take_of_length_le (by rw [length_aRunPhrases]; omega)]
      have hsub : k + 3 - (k + 2) = 1 := by omega
      rw [hsub, List.flatten_append, flatten_aRunPhrases]
      simp
    have htake_b3 : ((smallPhrases k).take (k + 5)).flatten = aRun (lbK k + 2) ++ bRun 3 := by
      rw [smallPhrases,
        List.take_append_of_le_length (by simp [length_aRunPhrases]),
        List.take_append, length_aRunPhrases,
        List.take_of_length_le (by rw [length_aRunPhrases]; omega)]
      have hsub : k + 5 - (k + 2) = 3 := by omega
      rw [hsub, List.flatten_append, flatten_aRunPhrases, bRun_three]
      rfl
    by_cases h0 : i.1 = 0
    · left
      refine ⟨false, ?_, by rw [h0]; simp⟩
      have h1 : (smallPhrases k)[0]'(by rw [length_smallPhrases]; omega) = [false] := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, smallPhrases, List.append_assoc,
          List.getElem?_append_left (by rw [length_aRunPhrases]; omega),
          List.getElem?_eq_getElem (by rw [length_aRunPhrases]; omega), getElem_aRunPhrases_zero]
      simpa [h0] using h1
    · by_cases hA : i.1 < k + 2
      · right
        have hr_lt : i.1 - 1 < (smallPhrases k).length := by have := i.2; omega
        refine ⟨⟨i.1 - 1, hr_lt⟩, show i.1 - 1 < i.1 by omega, ?_⟩
        have hget : (smallPhrases k)[i] = aRun (2 ^ (i.1 - 1)) := by
          have h := smallPhrases_getElem_aRun k (i.1 - 1) (by omega)
          have hi_eq : (i.1 - 1) + 1 = i.1 := by omega
          simpa [hi_eq] using h
        rw [hget, htake_aRun (i.1 - 1) (by omega)]
      · by_cases hB0 : i.1 = k + 2
        · left
          have hget : (smallPhrases k)[i] = [true] := by
            simpa [hB0] using smallPhrases_getElem_b k (k + 2) (by omega) (by omega)
          have htake : ((smallPhrases k).take i.1).flatten = aRun (lbK k + 2) := by
            rw [hB0, smallPhrases, List.append_assoc,
              List.take_append_of_le_length (by rw [length_aRunPhrases]),
              List.take_of_length_le (by rw [length_aRunPhrases]), flatten_aRunPhrases]
          refine ⟨true, hget, ?_⟩
          rw [htake]
          exact true_not_mem_aRun _
        · by_cases hB : i.1 < k + 6
          · right
            refine ⟨⟨k + 2, by rw [length_smallPhrases]; omega⟩,
              show k + 2 < i.1 by omega, ?_⟩
            have hget : (smallPhrases k)[i] = [true] :=
              smallPhrases_getElem_b k i.1 (by omega) hB
            rw [hget, htake_b1]
            exact List.suffix_append _ _
          · right
            refine ⟨⟨k + 4, by rw [length_smallPhrases]; omega⟩,
              show k + 4 < i.1 by omega, ?_⟩
            set t := i.1 - (k + 6)
            have ht_lt : t < lbK k := by omega
            have hget : (smallPhrases k)[i] = aRun (t + 1) ++ bRun 3 := by
              have h := smallPhrases_getElem_tail k t ht_lt
              have hi_eq : k + 6 + t = i.1 := by omega
              simpa [hi_eq] using h
            rw [hget, htake_b3]
            refine ⟨aRun (lbK k + 2 - (t + 1)), ?_⟩
            rw [← List.append_assoc, ← aRun_add]
            congr 2
            omega

/-- Upper bound on optimal LZ-End parsing size of `w_k`: `z_end(w_k) ≤ K(k) + k + 6`. -/
theorem optLZEndSize_lowerBoundWord_le (k : ℕ) :
    optLZEndSize (lowerBoundWord k) ≤ lbK k + k + 6 := by
  simpa [length_smallPhrases] using
    optLZEndSize_le_of_isLZEndParsing (isLZEndParsing_smallPhrases k)

/-! ### Lower Bound `K(k) + 1 ≤ z_no(w_k) ≤ z_end(w_k)` -/

/-- Prefix position `endPos qs p = (qs.take p).flatten.length`. -/
private def endPos (qs : List (List Bool)) (p : ℕ) : ℕ :=
  (qs.take p).flatten.length

private theorem endPos_mono {qs : List (List Bool)} {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    endPos qs p₁ ≤ endPos qs p₂ :=
  (List.IsPrefix.flatten (take_isPrefix_take_of_le qs h)).length_le

/-- If `qs` is a non-overlapping LZ77 parsing of `w` and a substring `w[a..b]` (`a + 2 ≤ b ≤ |w|`)
does not occur in `w.take (a + 1)`, then there is a phrase index `p < qs.length` with
`a < endPos qs p < b`. -/
private theorem exists_boundary_of_not_infix_take {w : List Bool} {qs : List (List Bool)}
    (hqs : IsLZ77NoParsing w qs) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ w.length)
    (hnot : ¬ ((w.drop a).take (b - a) <:+: w.take (a + 1))) :
    ∃ p : ℕ, p < qs.length ∧ a < endPos qs p ∧ endPos qs p < b := by
  classical
  have hex : ∃ p, a < endPos qs p := by
    refine ⟨qs.length, ?_⟩
    simp only [endPos, List.take_length, hqs.1]
    omega
  let p₀ := Nat.find hex
  have hp₀_gt : a < endPos qs p₀ := Nat.find_spec hex
  have hp₀_pos : 0 < p₀ := by
    by_contra h0
    have : p₀ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    rw [this] at hp₀_gt
    simp [endPos] at hp₀_gt
  have hp₀_le : p₀ ≤ qs.length := by
    by_contra hgt
    push Not at hgt
    have : a < endPos qs qs.length := by
      simp only [endPos, List.take_length, hqs.1]
      omega
    exact Nat.find_min hex hgt this
  have hprev_le : endPos qs (p₀ - 1) ≤ a := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (by omega) hgt
  by_cases hp₀_lt_b : endPos qs p₀ < b
  · refine ⟨p₀, ?_, hp₀_gt, hp₀_lt_b⟩
    by_contra hge
    have hp₀_eq : p₀ = qs.length := by omega
    rw [hp₀_eq, endPos, List.take_length, hqs.1] at hp₀_lt_b
    omega
  · exfalso
    have hp_lt : p₀ - 1 < qs.length := by omega
    have hsplit : (qs.take (p₀ - 1)).flatten ++ qs[p₀ - 1] ++ (qs.drop p₀).flatten = w := by
      have h1 : qs = qs.take (p₀ - 1) ++ qs[p₀ - 1] :: qs.drop p₀ := by
        have hdrop : qs.drop (p₀ - 1) = qs[p₀ - 1] :: qs.drop p₀ := by
          have hp_eq : p₀ - 1 + 1 = p₀ := by omega
          simpa [hp_eq] using List.drop_eq_getElem_cons hp_lt
        rw [← hdrop, List.take_append_drop]
      conv_rhs => rw [← hqs.1, h1]
      simp [List.flatten_append, List.append_assoc]
    have hlen_end : endPos qs p₀ = endPos qs (p₀ - 1) + qs[p₀ - 1].length := by
      unfold endPos
      have h1 : p₀ = (p₀ - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [List.take_add_one, List.getElem?_eq_getElem hp_lt, Option.toList_some,
        List.flatten_append, List.flatten_singleton, List.length_append]
    have hsub_in_q : (w.drop a).take (b - a) <:+: qs[p₀ - 1] := by
      have hdrop_a : w.drop a =
          qs[p₀ - 1].drop (a - endPos qs (p₀ - 1)) ++ (qs.drop p₀).flatten := by
        rw [← hsplit, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (show (qs.take (p₀ - 1)).flatten.length ≤ a from hprev_le),
          List.nil_append,
          List.drop_append_of_le_length
            (by change a - endPos qs (p₀ - 1) ≤ qs[p₀ - 1].length; omega)]
        rfl
      rw [hdrop_a, List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have hq_len : 2 ≤ qs[p₀ - 1].length := by
      have := hsub_in_q.length_le
      simp only [List.length_take, List.length_drop] at this
      omega
    rcases hqs.2.2 ⟨p₀ - 1, hp_lt⟩ with ⟨c, hc, _⟩ | hinf_prev
    · change qs[p₀ - 1] = [c] at hc
      rw [hc] at hq_len
      simp at hq_len
    · have hprev_pre : (qs.take (p₀ - 1)).flatten <+: w.take (a + 1) := by
        have htake_a : (qs.take (p₀ - 1)).flatten <+: w := by
          rw [← hsplit, List.append_assoc]
          exact List.prefix_append _ _
        rw [isPrefix_eq_take htake_a]
        exact take_isPrefix_take_of_le w (by change endPos qs (p₀ - 1) ≤ a + 1; omega)
      exact hnot ((hsub_in_q.trans hinf_prev).trans hprev_pre.isInfix)

/-- Every non-overlapping LZ77 parsing of `w_k` has at least `K(k) + 1` phrases. -/
theorem lbK_add_one_le_lz77NoSize_lowerBoundWord (k : ℕ) :
    lbK k + 1 ≤ lz77NoSize (lowerBoundWord k) := by
  obtain ⟨qs, hqs, hlen⟩ := exists_isLZ77NoParsing_lz77NoSize (lowerBoundWord k)
  rw [← hlen]
  have hbound : ∀ t < lbK k, ∃ p < qs.length,
      (lbPrefix k t).length - 1 < endPos qs p ∧
        endPos qs p < (lbPrefix k t).length + (t + 1) := by
    intro t ht
    have hsplit : lowerBoundWord k =
        lbPrefix k t ++ (aRun (t + 1) ++ bRun 3) ++
          ((List.range (lbK k - (t + 1))).flatMap fun r => aRun (t + 1 + r + 1) ++ bRun 3) :=
      lowerBoundWord_split_at k t ht
    set a := (lbPrefix k t).length - 1
    set b := (lbPrefix k t).length + (t + 1)
    have ha_pos : 0 < (lbPrefix k t).length := List.length_pos_iff.mpr (lbPrefix_ne_nil k t)
    have ha_succ : a + 1 = (lbPrefix k t).length := Nat.sub_add_cancel ha_pos
    have hab : a + 2 ≤ b := by omega
    have hb : b ≤ (lowerBoundWord k).length := by
      rw [hsplit]
      simp only [List.length_append, length_aRun, length_bRun]
      omega
    have htake_a1 : (lowerBoundWord k).take (a + 1) = lbPrefix k t := by
      rw [ha_succ, hsplit, List.append_assoc, List.take_left]
    have hslice : ((lowerBoundWord k).drop a).take (b - a) = [true] ++ aRun (t + 1) := by
      obtain ⟨q, hq⟩ := bRun_suffix_lbPrefix k t
      have hqlen : q.length = a := by
        have := congrArg List.length hq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hba : b - a = t + 2 := by omega
      rw [hba, hsplit, ← hq, List.append_assoc q, List.append_assoc q, List.drop_left' hqlen]
      have hreassoc : [true] ++ (aRun (t + 1) ++ bRun 3) ++
          ((List.range (lbK k - (t + 1))).flatMap fun r => aRun (t + 1 + r + 1) ++ bRun 3) =
          ([true] ++ aRun (t + 1)) ++ (bRun 3 ++
          ((List.range (lbK k - (t + 1))).flatMap fun r => aRun (t + 1 + r + 1) ++ bRun 3)) := by
        simp [List.append_assoc]
      rw [hreassoc]
      have hlen_t2 : ([true] ++ aRun (t + 1)).length = t + 2 := by
        simp [length_aRun]
      rw [← hlen_t2, List.take_left]
    exact exists_boundary_of_not_infix_take hqs hab hb
      (by rw [htake_a1, hslice]; exact not_infix_b_aRun_lbPrefix k t)
  choose f hf_lt hf_lo hf_hi using hbound
  have hstrict : ∀ t₁ t₂ (h₁ : t₁ < lbK k) (h₂ : t₂ < lbK k),
      t₁ < t₂ → f t₁ h₁ < f t₂ h₂ := by
    intro t₁ t₂ h₁ h₂ hlt
    by_contra hge
    push Not at hge
    have hmono : endPos qs (f t₂ h₂) ≤ endPos qs (f t₁ h₁) := endPos_mono hge
    have hlen_step : (lbPrefix k t₁).length + (t₁ + 1) ≤ (lbPrefix k t₂).length - 1 := by
      have hsub : (lbPrefix k (t₁ + 1)).length ≤ (lbPrefix k t₂).length :=
        (lbPrefix_isPrefix_of_le k hlt).length_le
      have hsucc : (lbPrefix k (t₁ + 1)).length = (lbPrefix k t₁).length + (t₁ + 1) + 3 := by
        rw [lbPrefix_succ]
        simp [length_aRun, length_bRun]
        omega
      omega
    have h1 := hf_hi t₁ h₁
    have h2 := hf_lo t₂ h₂
    omega
  have hf_ge : ∀ t (ht : t < lbK k), t + 1 ≤ f t ht := by
    intro t
    induction t with
    | zero =>
      intro ht
      by_contra hle
      have hf0 : f 0 ht = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hle)
      have := hf_lo 0 ht
      rw [hf0] at this
      simp [endPos] at this
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.lt_of_succ_lt ht)
      have hlt := hstrict t (t + 1) (Nat.lt_of_succ_lt ht) ht (Nat.lt_succ_self t)
      omega
  by_cases hK : lbK k = 0
  · rw [hK]
    exact Nat.succ_le_of_lt (by
      cases qs with
      | nil => exact absurd hqs.1.symm (lowerBoundWord_ne_nil k)
      | cons _ _ => exact Nat.succ_pos _)
  · have hlast_lt : lbK k - 1 < lbK k := Nat.sub_lt (Nat.pos_of_ne_zero hK) Nat.one_pos
    have h1 := hf_ge (lbK k - 1) hlast_lt
    have h2 := hf_lt (lbK k - 1) hlast_lt
    omega

/-- Lower bound on optimal LZ-End parsing size of `w_k`: `K(k) + 1 ≤ z_end(w_k)`. -/
theorem lbK_add_one_le_optLZEndSize_lowerBoundWord (k : ℕ) :
    lbK k + 1 ≤ optLZEndSize (lowerBoundWord k) :=
  (lbK_add_one_le_lz77NoSize_lowerBoundWord k).trans (lz77NoSize_le_optLZEndSize _)

/-! ### Asymptotic Ratio Convergence (`Theorem 4` / `thm:lowerbound`) -/

private theorem tendsto_linear_div_lbK (c : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + c) / (lbK (k + 1) : ℝ)) atTop (𝓝 0) := by
  have hK_ge : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ (lbK (k + 1) : ℝ) := by
    intro k
    have hnat : 2 ^ (k + 1) ≤ lbK (k + 1) := by
      have h1 := lbK_add_two (k + 1)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hge2 : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      omega
    exact_mod_cast hnat
  have hK_pos : ∀ k : ℕ, (0 : ℝ) < (lbK (k + 1) : ℝ) := fun k =>
    lt_of_lt_of_le (by positivity) (hK_ge k)
  have hpow_zero : Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    simpa only [pow_one] using h1
  have hconst_zero : Tendsto (fun k : ℕ => |c| / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => |c| * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (|c| * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
    simpa only [mul_zero, div_eq_mul_inv] using h1
  have hupper_zero : Tendsto (fun k : ℕ => ((k : ℝ) + |c|) / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k : ℕ => ((k : ℝ) / (2 : ℝ) ^ k + |c| / (2 : ℝ) ^ k) / 2)
        atTop (𝓝 0) := by
      simpa using (hpow_zero.add hconst_zero).div_const 2
    refine hsum.congr fun k => ?_
    rw [pow_succ]
    ring
  have hlower_zero : Tendsto (fun k : ℕ => -(((k : ℝ) + |c|) / (2 : ℝ) ^ (k + 1)))
      atTop (𝓝 0) := by
    simpa using hupper_zero.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_zero hupper_zero
    (fun k => ?_) (fun k => ?_)
  · have hpos := hK_pos k
    have hge := hK_ge k
    have hnum : -((k : ℝ) + |c|) ≤ (k : ℝ) + c := by
      have := neg_abs_le c
      linarith
    have hdiv1 : -((k : ℝ) + |c|) / (2 : ℝ) ^ (k + 1) ≤ -((k : ℝ) + |c|) / (lbK (k + 1) : ℝ) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hge
    have hdiv2 : -((k : ℝ) + |c|) / (lbK (k + 1) : ℝ) ≤ ((k : ℝ) + c) / (lbK (k + 1) : ℝ) :=
      div_le_div_of_nonneg_right hnum hpos.le
    linarith [neg_div ((2 : ℝ) ^ (k + 1)) ((k : ℝ) + |c|)]
  · have hpos := hK_pos k
    have hge := hK_ge k
    have hnum : (k : ℝ) + c ≤ (k : ℝ) + |c| := by
      linarith [le_abs_self c]
    calc ((k : ℝ) + c) / (lbK (k + 1) : ℝ)
        ≤ ((k : ℝ) + |c|) / (lbK (k + 1) : ℝ) := div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ ((k : ℝ) + |c|) / (2 : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge

private theorem tendsto_greedy_div_bounds :
    Tendsto (fun k : ℕ => (2 * (lbK (k + 1) : ℝ) + ((k : ℝ) + 6)) /
        ((lbK (k + 1) : ℝ) + ((k : ℝ) + 7))) atTop (𝓝 2) ∧
      Tendsto (fun k : ℕ => (2 * (lbK (k + 1) : ℝ) + ((k : ℝ) + 6)) /
        ((lbK (k + 1) : ℝ) + 1)) atTop (𝓝 2) := by
  have hK_ne : ∀ k : ℕ, (lbK (k + 1) : ℝ) ≠ 0 := by
    intro k
    have hpos : 0 < lbK (k + 1) := by
      have := lbK_add_two (k + 1)
      have hpow : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast hpos.ne'
  have hnum : Tendsto (fun k : ℕ => 2 + ((k : ℝ) + 6) / (lbK (k + 1) : ℝ)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add (tendsto_linear_div_lbK 6)
  have hden1 : Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 7) / (lbK (k + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_linear_div_lbK 7)
  have hden2 : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (lbK (k + 1) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (lbK (k + 1) : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_linear_div_lbK 1
      have h2 := tendsto_linear_div_lbK 0
      have hdiff := h1.sub h2
      simp only [sub_self] at hdiff
      refine hdiff.congr fun k => ?_
      ring
    simpa using tendsto_const_nhds.add h0
  constructor
  · have hq := hnum.div hden1 one_ne_zero
    simp only [div_one] at hq
    refine hq.congr fun k => ?_
    have hk : (0 : ℝ) < (lbK (k + 1) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hK_ne k)
    have hden_ne : (1 : ℝ) + ((k : ℝ) + 7) / (lbK (k + 1) : ℝ) ≠ 0 := by positivity
    have hden'_ne : (lbK (k + 1) : ℝ) + ((k : ℝ) + 7) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_eq_div_iff hden_ne hden'_ne]
    field_simp [hK_ne k]
  · have hq := hnum.div hden2 one_ne_zero
    simp only [div_one] at hq
    refine hq.congr fun k => ?_
    have hk : (0 : ℝ) < (lbK (k + 1) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hK_ne k)
    have hden_ne : (1 : ℝ) + (1 : ℝ) / (lbK (k + 1) : ℝ) ≠ 0 := by positivity
    have hden'_ne : (lbK (k + 1) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_eq_div_iff hden_ne hden'_ne]
    field_simp [hK_ne k]

/-- The explicit binary family `k ↦ lowerBoundWord (k + 1)` has `z_e / z_end → 2` as `k → ∞`. -/
theorem tendsto_ratio_greedy_opt_two :
    Tendsto (fun k : ℕ =>
        (greedyLZEndSize (lowerBoundWord (k + 1)) : ℝ) /
          (optLZEndSize (lowerBoundWord (k + 1)) : ℝ))
      atTop (𝓝 2) := by
  obtain ⟨hlo, hhi⟩ := tendsto_greedy_div_bounds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k => ?_) (fun k => ?_)
  · have hg : (greedyLZEndSize (lowerBoundWord (k + 1)) : ℝ) =
        2 * (lbK (k + 1) : ℝ) + ((k : ℝ) + 6) := by
      rw [greedyLZEndSize_lowerBoundWord]
      push_cast
      ring
    have hopt_le : (optLZEndSize (lowerBoundWord (k + 1)) : ℝ) ≤
        (lbK (k + 1) : ℝ) + ((k : ℝ) + 7) := by
      have h := optLZEndSize_lowerBoundWord_le (k + 1)
      have h' : (optLZEndSize (lowerBoundWord (k + 1)) : ℝ) ≤
          ((lbK (k + 1) + (k + 1) + 6 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    have hopt_pos : (0 : ℝ) < (optLZEndSize (lowerBoundWord (k + 1)) : ℝ) := by
      exact_mod_cast optLZEndSize_pos_of_ne_nil (lowerBoundWord_ne_nil (k + 1))
    rw [hg]
    exact div_le_div_of_nonneg_left (by positivity) hopt_pos hopt_le
  · have hg : (greedyLZEndSize (lowerBoundWord (k + 1)) : ℝ) =
        2 * (lbK (k + 1) : ℝ) + ((k : ℝ) + 6) := by
      rw [greedyLZEndSize_lowerBoundWord]
      push_cast
      ring
    have hopt_ge : (lbK (k + 1) : ℝ) + 1 ≤ (optLZEndSize (lowerBoundWord (k + 1)) : ℝ) := by
      have h := lbK_add_one_le_optLZEndSize_lowerBoundWord (k + 1)
      exact_mod_cast h
    rw [hg]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hopt_ge

/-- **Theorem 4 (`thm:lowerbound`, `arXiv:2302.02586` Section 5)**:
There exists a family of binary strings such that the ratio `z_e / z_end` between greedy and
optimal LZ-End parsing sizes asymptotically approaches `2`. -/
theorem exists_binary_family_ratio_tendsto_two :
    ∃ w : ℕ → List Bool,
      (∀ k, 0 < optLZEndSize (w k)) ∧
      Tendsto (fun k => (greedyLZEndSize (w k) : ℝ) / (optLZEndSize (w k) : ℝ))
        atTop (𝓝 2) :=
  ⟨fun k => lowerBoundWord (k + 1),
    fun k => optLZEndSize_pos_of_ne_nil (lowerBoundWord_ne_nil (k + 1)),
    tendsto_ratio_greedy_opt_two⟩

/-- Remark (`arXiv:2302.02586` Section 5, line 622): the same binary string family also has
`z_e / z_no → 2`. -/
theorem tendsto_ratio_greedy_lz77No_two :
    Tendsto (fun k : ℕ =>
        (greedyLZEndSize (lowerBoundWord (k + 1)) : ℝ) /
          (lz77NoSize (lowerBoundWord (k + 1)) : ℝ))
      atTop (𝓝 2) := by
  obtain ⟨_, hhi⟩ := tendsto_greedy_div_bounds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_ratio_greedy_opt_two hhi
    (fun k => ?_) (fun k => ?_)
  · have hle : (lz77NoSize (lowerBoundWord (k + 1)) : ℝ) ≤
        (optLZEndSize (lowerBoundWord (k + 1)) : ℝ) := by
      exact_mod_cast lz77NoSize_le_optLZEndSize (lowerBoundWord (k + 1))
    have hpos : (0 : ℝ) < (lz77NoSize (lowerBoundWord (k + 1)) : ℝ) := by
      exact_mod_cast lz77NoSize_pos_of_ne_nil (lowerBoundWord_ne_nil (k + 1))
    exact div_le_div_of_nonneg_left (by positivity) hpos hle
  · have hg : (greedyLZEndSize (lowerBoundWord (k + 1)) : ℝ) =
        2 * (lbK (k + 1) : ℝ) + ((k : ℝ) + 6) := by
      rw [greedyLZEndSize_lowerBoundWord]
      push_cast
      ring
    have hge : (lbK (k + 1) : ℝ) + 1 ≤ (lz77NoSize (lowerBoundWord (k + 1)) : ℝ) := by
      exact_mod_cast lbK_add_one_le_lz77NoSize_lowerBoundWord (k + 1)
    rw [hg]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hge

end Papers.arxiv_2302_02586
