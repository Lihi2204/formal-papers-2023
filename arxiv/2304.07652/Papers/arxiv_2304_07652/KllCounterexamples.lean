module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2304_07652.KllAnalysis
public import Papers.arxiv_2304_07652.KllSketch
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Theorem 2 (`main.tex:277`)

This module proves two compiling counterexamples under standard Lean axioms showing that both
transcription errors in literal `main.tex:277` of `arXiv:2304.07652` (summing up to `H` instead
of `H'`, and writing `2^{2(H - H')}` instead of `(2c)^{H - H'}` or `2^{H - H'}`) fail for every
constant `C > 0` and every `c ∈ (1/2, 1)`.

## Main results

* `Papers.arxiv_2304_07652.Kll.kll_analysis_literal_sum_to_H_counterexample`: refutes summing
  through height `H` in literal `main.tex:277`.
* `Papers.arxiv_2304_07652.Kll.kll_analysis_literal_double_exp_counterexample`: refutes the
  `2^{2(H - H')}` exponent in literal `main.tex:277` even after restricting the LHS to `h < H'`.
-/

public section

namespace Papers.arxiv_2304_07652

namespace Kll

open scoped BigOperators ENNReal

/-- Helper: build a duplicate-free list of `m` blocks of length `4 * 2^d`, where each block has
`2^d` negative reals (`≤ 0`) followed by `3 * 2^d` positive reals (`> 0`). -/
private def negPosBlock (d i : ℕ) : List ℝ :=
  (List.range (2 ^ d)).map (fun j => -((i * 2 ^ d + j + 1 : ℕ) : ℝ)) ++
  (List.range (3 * 2 ^ d)).map (fun j => ((i * (3 * 2 ^ d) + j + 1 : ℕ) : ℝ))

private def negPosStream (d m : ℕ) : List ℝ :=
  ((List.range m).map (negPosBlock d)).flatten

private theorem negPosBlock_length (d i : ℕ) : (negPosBlock d i).length = 4 * 2 ^ d := by
  simp only [negPosBlock, List.length_append, List.length_map, List.length_range]
  ring

private theorem negPosStream_length (d m : ℕ) : (negPosStream d m).length = m * (4 * 2 ^ d) := by
  unfold negPosStream
  rw [List.length_flatten, List.map_map]
  have h : ((List.range m).map (List.length ∘ negPosBlock d)) = List.replicate m (4 * 2 ^ d) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp [negPosBlock_length]
  rw [h, List.sum_replicate, smul_eq_mul]

private theorem negPosStream_nodup (d m : ℕ) : (negPosStream d m).Nodup := by
  unfold negPosStream
  rw [List.nodup_flatten]
  constructor
  · intro blk hblk
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hblk
    unfold negPosBlock
    rw [List.nodup_append]
    refine ⟨(List.nodup_range).map fun a b h => ?_,
      (List.nodup_range).map fun a b h => ?_, fun a ha b hb heq => ?_⟩
    · have : ((i * 2 ^ d + a + 1 : ℕ) : ℝ) = ((i * 2 ^ d + b + 1 : ℕ) : ℝ) := by linarith
      have : i * 2 ^ d + a + 1 = i * 2 ^ d + b + 1 := by exact_mod_cast this
      omega
    · have : i * (3 * 2 ^ d) + a + 1 = i * (3 * 2 ^ d) + b + 1 := by exact_mod_cast h
      omega
    · obtain ⟨j1, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j2, _, rfl⟩ := List.mem_map.1 hb
      have h1 : (0 : ℝ) < ((i * 2 ^ d + j1 + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((i * (3 * 2 ^ d) + j2 + 1 : ℕ) : ℝ) := by positivity
      linarith
  · rw [List.pairwise_map]
    have hpr : (List.range m).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ _ _ hlt; simpa using hlt
    refine hpr.imp fun {i₁ i₂} hlt => ?_
    intro x hx1 hx2
    unfold negPosBlock at hx1 hx2
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx1 hx2
    rcases hx1 with ⟨j1, hj1, rfl⟩ | ⟨j1, hj1, rfl⟩ <;>
    rcases hx2 with ⟨j2, hj2, heq⟩ | ⟨j2, hj2, heq⟩
    · have h1 : ((i₁ * 2 ^ d + j1 + 1 : ℕ) : ℝ) = ((i₂ * 2 ^ d + j2 + 1 : ℕ) : ℝ) := by linarith
      have h2 : i₁ * 2 ^ d + j1 + 1 = i₂ * 2 ^ d + j2 + 1 := by exact_mod_cast h1
      have h3 : (i₁ + 1) * 2 ^ d ≤ i₂ * 2 ^ d := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have h1 : (0 : ℝ) < ((i₁ * 2 ^ d + j1 + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((i₂ * (3 * 2 ^ d) + j2 + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have h1 : (0 : ℝ) < ((i₂ * 2 ^ d + j2 + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((i₁ * (3 * 2 ^ d) + j1 + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have h2 : i₁ * (3 * 2 ^ d) + j1 + 1 = i₂ * (3 * 2 ^ d) + j2 + 1 := by
        exact_mod_cast heq.symm
      have h3 : (i₁ + 1) * (3 * 2 ^ d) ≤ i₂ * (3 * 2 ^ d) := Nat.mul_le_mul_right _ hlt
      nlinarith

/-- Structural block invariant maintained across levels `0, ..., d` for `cap = fun _ => 4`. -/
private def IsNegPosBlock (d : ℕ) (blk : List ℝ) : Prop :=
  if d = 0 then
    blk.length = 4 ∧ trueRank blk 0 = 1
  else
    ∃ negs pos : List ℝ,
      blk = negs ++ pos ∧
      negs.length = 2 ^ d ∧ pos.length = 3 * 2 ^ d ∧
      (∀ x ∈ negs, x ≤ 0) ∧ (∀ x ∈ pos, 0 < x)

private theorem trueRank_eq_length_of_forall_le {xs : List ℝ} (h : ∀ x ∈ xs, x ≤ 0) :
    trueRank xs 0 = xs.length := by
  induction xs with
  | nil => simp [trueRank_nil]
  | cons x rest ih =>
    rw [trueRank_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    have hx : x ≤ 0 := h x List.mem_cons_self
    simp [hx]; omega

private theorem trueRank_eq_zero_of_forall_gt {xs : List ℝ} (h : ∀ x ∈ xs, 0 < x) :
    trueRank xs 0 = 0 := by
  induction xs with
  | nil => simp [trueRank_nil]
  | cons x rest ih =>
    rw [trueRank_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    have hx : ¬ x ≤ 0 := not_le.2 (h x List.mem_cons_self)
    simp [hx]

/-- Passing a `d + 1` block list through one `cap = 4` compactor produces zero error and yields a
`d` block list (for EVERY coin sequence `c`!). -/
private theorem singleFeed_four_negPosBlocks {d : ℕ} {blocks : List (List ℝ)}
    (hnd : blocks.flatten.Nodup) (hblk : ∀ b ∈ blocks, IsNegPosBlock (d + 1) b)
    (c : ℕ → Bool) :
    singleLevelErr 4 c ⟨[], 0⟩ blocks.flatten 0 = 0 ∧
    ∃ blocks' : List (List ℝ),
      blocks'.length = blocks.length ∧
      (∀ b ∈ blocks', IsNegPosBlock d b) ∧
      blocks'.flatten = (singleFeed 4 c ⟨[], 0⟩ blocks.flatten).2 := by
  -- Helper: evaluate `singleFeed 4 c ⟨[], k⟩` on a single `(d + 1)`-block.
  have hsingle : ∀ (k : ℕ) (blk : List ℝ), blk.Nodup → IsNegPosBlock (d + 1) blk →
      let r := singleFeed 4 c ⟨[], k⟩ blk
      r.1 = ⟨[], k + blk.length / 4⟩ ∧ IsNegPosBlock d r.2 := by
    intro k blk hblk_nd hb
    simp only [IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte] at hb
    obtain ⟨negs, pos, rfl, hnl, hpl, hneg, hpos⟩ := hb
    have hinv := singleFeed_invariants 4 (by norm_num) (by decide) c (negs ++ pos) ⟨[], k⟩
      (by simp)
    have hlen_tot : (negs ++ pos).length = 4 * 2 ^ (d + 1) := by
      simp [hnl, hpl]; ring
    have hbuf0 : (singleFeed 4 c ⟨[], k⟩ (negs ++ pos)).1.buf = [] := by
      have hm := hinv.2.2.2.1
      simp only [List.length_nil, zero_add, hlen_tot] at hm
      have hmod0 : (4 * 2 ^ (d + 1)) % 4 = 0 := by omega
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hst_eq : (singleFeed 4 c ⟨[], k⟩ (negs ++ pos)).1 =
        ⟨[], k + (negs ++ pos).length / 4⟩ := by
      cases hst : (singleFeed 4 c ⟨[], k⟩ (negs ++ pos)).1 with
      | mk buf comp =>
        have hcomp := hinv.2.1
        simp only [hst, List.length_nil, zero_add] at hbuf0 hcomp
        simp [hbuf0, hcomp]
    refine ⟨hst_eq, ?_⟩
    cases d with
    | zero =>
      -- `d = 0`: `negs` has length 2, `pos` has length 6; split into 4 + 4 chunks.
      simp only [IsNegPosBlock, ↓reduceIte]
      have hout_len : (singleFeed 4 c ⟨[], k⟩ (negs ++ pos)).2.length = 4 := by
        have h2 := hinv.2.2.1
        simp only [List.length_nil, zero_add, hlen_tot] at h2
        omega
      refine ⟨hout_len, ?_⟩
      -- Use a `4 * k` positive padding prefix from `⟨[], 0⟩` for `singleLevelErr_eq_sum_chunks`.
      let pad : List ℝ := List.replicate (4 * k) 1
      have hpad_inv := singleFeed_invariants 4 (by norm_num) (by decide) c pad ⟨[], 0⟩ (by simp)
      have hpad_len : pad.length = 4 * k := List.length_replicate
      have hpad_buf : (singleFeed 4 c ⟨[], 0⟩ pad).1.buf = [] := by
        have hm := hpad_inv.2.2.2.1
        simp only [List.length_nil, zero_add, hpad_len] at hm
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hpad_st : (singleFeed 4 c ⟨[], 0⟩ pad).1 = ⟨[], k⟩ := by
        cases hst : (singleFeed 4 c ⟨[], 0⟩ pad).1 with
        | mk buf comp =>
          have hc := hpad_inv.2.1
          simp only [hst, List.length_nil, zero_add, hpad_len] at hpad_buf hc
          have hdiv : (4 * k) / 4 = k := by omega
          simp [hpad_buf, hc, hdiv]
      -- Rank of `pad ++ (negs ++ pos)` chunks: every 4-chunk has rank 0 or 2 (EVEN!).
      have herr_pad : singleLevelErr 4 c ⟨[], 0⟩ pad 0 = 0 := by
        rw [singleLevelErr_eq_sum_chunks 4 (by norm_num) (by decide)]
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only
        have hch_pos : ∀ x ∈ (pad.drop (i * 4)).take 4, 0 < x := fun x hx => by
          have hm := List.mem_of_mem_drop (List.mem_of_mem_take hx)
          rw [List.eq_of_mem_replicate hm]; norm_num
        rw [trueRank_eq_zero_of_forall_gt hch_pos]
        simp
      have herr_all : singleLevelErr 4 c ⟨[], 0⟩ (pad ++ (negs ++ pos)) 0 = 0 := by
        rw [singleLevelErr_eq_sum_chunks 4 (by norm_num) (by decide)]
        refine Finset.sum_eq_zero fun i hi => ?_
        dsimp only
        have hilt : i < (pad ++ (negs ++ pos)).length / 4 := Finset.mem_range.1 hi
        have hlt_k2 : i < k + 2 := by
          simp only [List.length_append, hpad_len, hlen_tot] at hilt; omega
        by_cases hik : i < k
        · have hch_pos : ∀ x ∈ ((pad ++ (negs ++ pos)).drop (i * 4)).take 4, 0 < x := by
            intro x hx
            have hdrop : (pad ++ (negs ++ pos)).drop (i * 4) =
                pad.drop (i * 4) ++ (negs ++ pos) :=
              List.drop_append_of_le_length (by rw [hpad_len]; omega)
            rw [hdrop, List.take_append_of_le_length
              (by rw [List.length_drop, hpad_len]; omega)] at hx
            have hm := List.mem_of_mem_drop (List.mem_of_mem_take hx)
            rw [List.eq_of_mem_replicate hm]; norm_num
          rw [trueRank_eq_zero_of_forall_gt hch_pos]; simp
        · by_cases hik0 : i = k
          · subst hik0
            have hdrop : (pad ++ (negs ++ pos)).drop (i * 4) = negs ++ pos := by
              rw [Nat.mul_comm, ← hpad_len, List.drop_left]
            rw [hdrop]
            have htake : (negs ++ pos).take 4 = negs ++ pos.take 2 := by
              rw [List.take_append]
              have hnl2 : negs.length = 2 := by simpa using hnl
              rw [hnl2, List.take_of_length_le (by omega)]
            rw [htake, trueRank_append, trueRank_eq_length_of_forall_le hneg,
              trueRank_eq_zero_of_forall_gt (fun x hx => hpos x (List.mem_of_mem_take hx))]
            have hnl2 : negs.length = 2 := by simpa using hnl
            rw [hnl2, add_zero]
            simp
          · have hik1 : i = k + 1 := by omega
            subst hik1
            have hdrop : (pad ++ (negs ++ pos)).drop ((k + 1) * 4) = pos.drop 2 := by
              have hmul : (k + 1) * 4 = (4 * k) + 4 := by ring
              rw [hmul, ← List.drop_drop, ← hpad_len, List.drop_left, List.drop_append]
              have hnl2 : negs.length = 2 := by simpa using hnl
              rw [hnl2, List.drop_of_length_le (by omega), List.nil_append]
            rw [hdrop]
            have hch_pos : ∀ x ∈ (pos.drop 2).take 4, 0 < x := fun x hx =>
              hpos x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
            rw [trueRank_eq_zero_of_forall_gt hch_pos]; simp
      have hall_inv := singleFeed_invariants 4 (by norm_num) (by decide) c
        (pad ++ (negs ++ pos)) ⟨[], 0⟩ (by simp)
      have hall_buf : (singleFeed 4 c ⟨[], 0⟩ (pad ++ (negs ++ pos))).1.buf = [] := by
        have hm := hall_inv.2.2.2.1
        simp only [List.length_nil, zero_add, List.length_append, hpad_len, hlen_tot] at hm
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hpad0 : trueRank pad 0 = 0 :=
        trueRank_eq_zero_of_forall_gt fun x hx => by
          rw [List.eq_of_mem_replicate hx]; norm_num
      have hpad_rk : trueRank (singleFeed 4 c ⟨[], 0⟩ pad).2 0 = 0 := by
        have hq := hpad_inv.2.2.2.2 0
        dsimp only at hq
        rw [hpad_buf, herr_pad, trueRank_nil, hpad0] at hq
        simp only [Nat.cast_zero, add_zero] at hq
        have : (trueRank (singleFeed 4 c ⟨[], 0⟩ pad).2 0 : ℝ) = 0 := by linarith
        exact_mod_cast this
      have hall_rk := hall_inv.2.2.2.2 0
      dsimp only at hall_rk
      rw [singleFeed_append] at hall_rk hall_buf
      dsimp only at hall_rk hall_buf
      rw [hpad_st] at hall_rk hall_buf
      rw [hall_buf, herr_all, trueRank_append, trueRank_nil, trueRank_append, hpad0,
        trueRank_append, trueRank_eq_length_of_forall_le hneg,
        trueRank_eq_zero_of_forall_gt hpos, hpad_rk] at hall_rk
      have hnl2 : negs.length = 2 := by simpa using hnl
      rw [hnl2] at hall_rk
      simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_ofNat] at hall_rk
      have h1 : (trueRank (singleFeed 4 c ⟨[], k⟩ (negs ++ pos)).2 0 : ℝ) = 1 := by linarith
      exact_mod_cast h1
    | succ d' =>
      -- `d = d' + 1 ≥ 1`: `4 ∣ negs.length` and `4 ∣ pos.length`, so `singleFeed_append` splits!
      simp only [IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte]
      have hinv_n := singleFeed_invariants 4 (by norm_num) (by decide) c negs ⟨[], k⟩ (by simp)
      have h4n : 4 ∣ negs.length := by
        rw [hnl, pow_succ, pow_succ]; exact ⟨2 ^ d', by ring⟩
      have hbuf_n : (singleFeed 4 c ⟨[], k⟩ negs).1.buf = [] := by
        have hm := hinv_n.2.2.2.1
        simp only [List.length_nil, zero_add] at hm
        exact List.eq_nil_of_length_eq_zero (by rw [hm, Nat.mod_eq_zero_of_dvd h4n])
      have hst_n : (singleFeed 4 c ⟨[], k⟩ negs).1 = ⟨[], k + negs.length / 4⟩ := by
        cases hst : (singleFeed 4 c ⟨[], k⟩ negs).1 with
        | mk buf comp =>
          have hc := hinv_n.2.1
          simp only [hst, List.length_nil, zero_add] at hbuf_n hc
          simp [hbuf_n, hc]
      have hinv_p := singleFeed_invariants 4 (by norm_num) (by decide) c pos
        ⟨[], k + negs.length / 4⟩ (by simp)
      have hnd_n : negs.Nodup := (List.nodup_append.1 hblk_nd).1
      have hnd_p : pos.Nodup := (List.nodup_append.1 hblk_nd).2.1
      have hsub_n := (singleFeed_nodup 4 c negs ⟨[], k⟩ (by simpa using hnd_n)).2
      have hsub_p := (singleFeed_nodup 4 c pos ⟨[], k + negs.length / 4⟩ (by simpa using hnd_p)).2
      refine ⟨(singleFeed 4 c ⟨[], k⟩ negs).2,
        (singleFeed 4 c ⟨[], k + negs.length / 4⟩ pos).2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [singleFeed_append]; dsimp only; rw [hst_n]
      · have h2 := hinv_n.2.2.1
        simp only [List.length_nil, zero_add, hnl] at h2
        have hdiv : 2 ^ (d' + 2) / 4 = 2 ^ d' := by
          have : 2 ^ (d' + 2) = 4 * 2 ^ d' := by ring
          rw [this]; omega
        rw [hdiv] at h2
        have : 2 ^ (d' + 1) = 2 * 2 ^ d' := by ring
        omega
      · have h2 := hinv_p.2.2.1
        simp only [List.length_nil, zero_add, hpl] at h2
        have hdiv : (3 * 2 ^ (d' + 2)) / 4 = 3 * 2 ^ d' := by
          have : 3 * 2 ^ (d' + 2) = 4 * (3 * 2 ^ d') := by ring
          rw [this]; omega
        rw [hdiv] at h2
        have : 3 * 2 ^ (d' + 1) = 2 * (3 * 2 ^ d') := by ring
        omega
      · intro x hx
        exact hneg x (by simpa using hsub_n x (List.mem_append_right _ hx))
      · intro x hx
        exact hpos x (by simpa using hsub_p x (List.mem_append_right _ hx))
  -- Now prove the `blocks` induction for `(singleFeed ...).2` AND total `singleLevelErr = 0`.
  have hfeed_list : ∀ (bs : List (List ℝ)) (k : ℕ), bs.flatten.Nodup →
      (∀ b ∈ bs, IsNegPosBlock (d + 1) b) →
      (singleFeed 4 c ⟨[], k⟩ bs.flatten).1 = ⟨[], k + bs.flatten.length / 4⟩ ∧
      ∃ bs' : List (List ℝ), bs'.length = bs.length ∧
        (∀ b ∈ bs', IsNegPosBlock d b) ∧
        bs'.flatten = (singleFeed 4 c ⟨[], k⟩ bs.flatten).2 := by
    intro bs
    induction bs with
    | nil =>
      intro k _ _
      have hinv := singleFeed_invariants 4 (by norm_num) (by decide) c [] ⟨[], k⟩ (by simp)
      have hbuf : (singleFeed 4 c ⟨[], k⟩ []).1.buf = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hinv.2.2.2.1)
      have hst : (singleFeed 4 c ⟨[], k⟩ []).1 = ⟨[], k⟩ := by
        cases h : (singleFeed 4 c ⟨[], k⟩ []).1 with
        | mk buf comp =>
          have hc := hinv.2.1
          simp only [h, List.length_nil, zero_add] at hbuf hc
          simp [hbuf, hc]
      have hout : (singleFeed 4 c ⟨[], k⟩ []).2 = [] :=
        List.eq_nil_of_length_eq_zero (by
          have h2 := hinv.2.2.1
          simp only [List.length_nil, add_zero, Nat.zero_div, zero_mul] at h2
          omega)
      exact ⟨by simpa using hst, ⟨[], rfl, fun _ h => absurd h (List.not_mem_nil), by simp [hout]⟩⟩
    | cons b rest ih =>
      intro k hnd_b hblks
      simp only [List.flatten_cons] at hnd_b ⊢
      have hnd_head : b.Nodup := (List.nodup_append.1 hnd_b).1
      have hnd_rest : rest.flatten.Nodup := (List.nodup_append.1 hnd_b).2.1
      have hb := hblks b List.mem_cons_self
      have hrest := fun x hx => hblks x (List.mem_cons_of_mem _ hx)
      obtain ⟨hst1, hblk1⟩ := hsingle k b hnd_head hb
      obtain ⟨hst2, rest', hlen', hrest', hflat'⟩ := ih (k + b.length / 4) hnd_rest hrest
      have h4b : 4 ∣ b.length := by
        simp only [IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte] at hb
        obtain ⟨negs, pos, rfl, hnl, hpl, _, _⟩ := hb
        simp only [List.length_append, hnl, hpl]
        exact ⟨2 ^ (d + 1), by ring⟩
      rw [singleFeed_append]
      dsimp only
      rw [hst1]
      refine ⟨?_, (singleFeed 4 c ⟨[], k⟩ b).2 :: rest', by simp [hlen'], ?_, ?_⟩
      · rw [hst2]
        congr 1
        rw [List.length_append, Nat.add_div_of_dvd_right h4b]; omega
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hblk1
        · exact hrest' x hx'
      · simp [hflat']
  obtain ⟨_, bs', hlen', hbs', hflat'⟩ := hfeed_list blocks 0 hnd hblk
  refine ⟨?_, bs', hlen', hbs', hflat'⟩
  -- Compute `singleLevelErr 4 c ⟨[], 0⟩ blocks.flatten 0 = 0` from `singleFeed_invariants`!
  have hinv := singleFeed_invariants 4 (by norm_num) (by decide) c blocks.flatten ⟨[], 0⟩ (by simp)
  have h4all : 4 ∣ blocks.flatten.length := by
    have hall : ∀ bs : List (List ℝ), (∀ b ∈ bs, IsNegPosBlock (d + 1) b) →
        4 ∣ bs.flatten.length := by
      intro bs
      induction bs with
      | nil => intro _; simp
      | cons b rest ih =>
        intro hb
        simp only [List.flatten_cons, List.length_append]
        have h1 : 4 ∣ b.length := by
          have hb0 := hb b List.mem_cons_self
          simp only [IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte] at hb0
          obtain ⟨negs, pos, rfl, hnl, hpl, _, _⟩ := hb0
          simp only [List.length_append, hnl, hpl]; exact ⟨2 ^ (d + 1), by ring⟩
        exact Nat.dvd_add h1 (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))
    exact hall blocks hblk
  have hbuf0 : (singleFeed 4 c ⟨[], 0⟩ blocks.flatten).1.buf = [] := by
    have hm := hinv.2.2.2.1
    simp only [List.length_nil, zero_add] at hm
    exact List.eq_nil_of_length_eq_zero (by rw [hm, Nat.mod_eq_zero_of_dvd h4all])
  have hrk_eq := hinv.2.2.2.2 0
  rw [hbuf0, trueRank_nil, ← hflat'] at hrk_eq
  -- `trueRank` sums to `blocks.length * 2^(d + 1)` on `blocks` and `blocks.length * 2^d` on `bs'`.
  have hsum_rk : ∀ (e : ℕ) (bs : List (List ℝ)), (∀ b ∈ bs, IsNegPosBlock e b) →
      trueRank bs.flatten 0 = bs.length * 2 ^ e := by
    intro e bs
    induction bs with
    | nil => intro _; simp [trueRank_nil]
    | cons b rest ih =>
      intro hb
      simp only [List.flatten_cons, trueRank_append, List.length_cons]
      have hb0 := hb b List.mem_cons_self
      have hrb : trueRank b 0 = 2 ^ e := by
        cases e with
        | zero => simpa [IsNegPosBlock] using hb0.2
        | succ e' =>
          simp only [IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte] at hb0
          obtain ⟨negs, pos, rfl, hnl, _, hneg, hpos⟩ := hb0
          rw [trueRank_append, trueRank_eq_length_of_forall_le hneg,
            trueRank_eq_zero_of_forall_gt hpos, hnl, add_zero]
      rw [hrb, ih fun x hx => hb x (List.mem_cons_of_mem _ hx)]
      ring
  rw [hsum_rk d bs' hbs', hsum_rk (d + 1) blocks hblk, hlen'] at hrk_eq
  simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ] at hrk_eq
  linarith

/-- Multi-level propagation of `negPosStream d m` through `d` levels of `cap = 4`:
every level `l < d` has ZERO error, and level `d` receives `m` chunks of size `4`, each having
`trueRank = 1` at `q = 0`! -/
private theorem negPosStream_kll_eval {L : ℕ} (d m : ℕ) (hd : d < L) (coins : Fin L → ℕ → Bool) :
    let cap : Fin L → ℕ := fun _ => 4
    let X := negPosStream d m
    (∀ l : Fin L, l.val < d →
      singleLevelErr (cap l) (coins l) ⟨[], 0⟩ (levelStream cap coins X l.val) 0 = 0) ∧
    singleLevelErr (cap ⟨d, hd⟩) (coins ⟨d, hd⟩) ⟨[], 0⟩ (levelStream cap coins X d) 0 =
      ∑ i ∈ Finset.range m, if coins ⟨d, hd⟩ i then (1 : ℝ) else -1 := by
  dsimp only
  let cap : Fin L → ℕ := fun _ => 4
  let X := negPosStream d m
  -- Induction on `l ≤ d`: `levelStream` flattens `m` `IsNegPosBlock (d - l)` blocks,
  -- and every level `< l` has zero error.
  have hprop : ∀ l : ℕ, l ≤ d →
      (levelStream cap coins X l).Nodup ∧
      (∃ blocks : List (List ℝ), blocks.length = m ∧
        (∀ b ∈ blocks, IsNegPosBlock (d - l) b) ∧
        blocks.flatten = levelStream cap coins X l) ∧
      (∀ j : Fin L, j.val < l →
        singleLevelErr (cap j) (coins j) ⟨[], 0⟩ (levelStream cap coins X j.val) 0 = 0) := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨negPosStream_nodup d m, ⟨(List.range m).map (negPosBlock d), by simp, ?_, rfl⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
      cases d with
      | zero =>
        simp only [Nat.sub_zero, IsNegPosBlock, ↓reduceIte, negPosBlock_length, pow_zero, mul_one]
        refine ⟨trivial, ?_⟩
        unfold negPosBlock
        rw [trueRank_append, trueRank_eq_length_of_forall_le, trueRank_eq_zero_of_forall_gt]
        · simp
        · intro x hx
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; positivity
        · intro x hx
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
          have : (0 : ℝ) < ((i * 2 ^ 0 + j + 1 : ℕ) : ℝ) := by positivity
          linarith
      | succ d' =>
        simp only [Nat.sub_zero, IsNegPosBlock, Nat.succ_ne_zero, ↓reduceIte]
        refine ⟨_, _, rfl, by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
          have : (0 : ℝ) < ((i * 2 ^ (d' + 1) + j + 1 : ℕ) : ℝ) := by positivity
          linarith
        · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; positivity
    | succ l ih =>
      intro hl
      obtain ⟨hnd_l, ⟨blocks, hblen, hblks, hflat⟩, herr_prev⟩ := ih (by omega)
      have hlL : l < L := by omega
      have hsub : d - l = (d - (l + 1)) + 1 := by omega
      have hblks' : ∀ b ∈ blocks, IsNegPosBlock ((d - (l + 1)) + 1) b := fun b hb => by
        rw [← hsub]; exact hblks b hb
      have hnd_flat : blocks.flatten.Nodup := by rw [hflat]; exact hnd_l
      obtain ⟨herr_l, blocks', hlen', hblks'', hflat'⟩ :=
        singleFeed_four_negPosBlocks hnd_flat hblks' (coins ⟨l, hlL⟩)
      have hnext : levelStream cap coins X (l + 1) =
          (singleFeed 4 (coins ⟨l, hlL⟩) ⟨[], 0⟩ (levelStream cap coins X l)).2 :=
        levelStream_succ_of_lt cap coins X hlL
      have hnd_next : (levelStream cap coins X (l + 1)).Nodup := by
        rw [hnext]
        have hsf := singleFeed_nodup 4 (coins ⟨l, hlL⟩) (levelStream cap coins X l) ⟨[], 0⟩
          (by simpa using hnd_l)
        exact (List.nodup_append.1 hsf.1).2.1
      refine ⟨hnd_next, ⟨blocks', by omega, hblks'', by rw [hflat', hflat, ← hnext]⟩, ?_⟩
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjlt | hjeq
      · exact herr_prev j hjlt
      · have hjfin : j = ⟨l, hlL⟩ := Fin.ext hjeq
        subst hjfin
        dsimp only [cap]
        rw [← hflat]
        exact herr_l
  obtain ⟨_, ⟨blocks, hblen, hblks, hflat⟩, herr_lt⟩ := hprop d le_rfl
  refine ⟨herr_lt, ?_⟩
  rw [singleLevelErr_eq_sum_chunks 4 (by norm_num) (by decide), ← hflat]
  have hlen_each : ∀ b ∈ blocks, b.length = 4 ∧ trueRank b 0 = 1 := fun b hb => by
    have := hblks b hb; simpa [IsNegPosBlock] using this
  have hflat_len : blocks.flatten.length = m * 4 := by
    rw [List.length_flatten]
    have hmap : blocks.map List.length = List.replicate m 4 := by
      apply List.ext_getElem
      · simp [hblen]
      · intro i hi1 _
        simp only [List.getElem_map, List.getElem_replicate]
        exact (hlen_each _ (List.getElem_mem _)).1
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hdiv : blocks.flatten.length / 4 = m := by rw [hflat_len]; omega
  rw [hdiv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i < m := Finset.mem_range.1 hi
  -- Show `(blocks.flatten.drop (i * 4)).take 4 = blocks[i]`.
  have hchunk : ∀ (bs : List (List ℝ)) (j : ℕ) (hj : j < bs.length),
      (∀ b ∈ bs, b.length = 4) → (bs.flatten.drop (j * 4)).take 4 = bs[j] := by
    intro bs
    induction bs with
    | nil => intro j hj; simp at hj
    | cons b rest ih =>
      intro j hj h4
      have hb4 : b.length = 4 := h4 b List.mem_cons_self
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
        exact List.take_left' hb4
      | succ j' =>
        simp only [List.flatten_cons, List.getElem_cons_succ]
        have hmul : (j' + 1) * 4 = 4 + j' * 4 := by ring
        rw [hmul, ← List.drop_drop, List.drop_left' hb4]
        exact ih j' (by simpa using hj) (fun x hx => h4 x (List.mem_cons_of_mem _ hx))
  rw [hchunk blocks i (by omega) (fun b hb => (hlen_each b hb).1)]
  dsimp only
  have hrk1 : trueRank (blocks[i]'(by omega)) 0 = 1 := (hlen_each _ (List.getElem_mem _)).2
  rw [hrk1]
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp only [hodd, ↓reduceIte]

/-- Deterministic compaction count at level `l` of `negPosStream d m` under `cap = fun _ => 4`. -/
private theorem detCompactions_four_negPos {L : ℕ} (d m : ℕ) (hd : d < L) :
    let cap : Fin L → ℕ := fun _ => 4
    detCompactions cap (negPosStream d m).length ⟨d, hd⟩ = m := by
  dsimp only
  let cap : Fin L → ℕ := fun _ => 4
  have hlen : ∀ l : ℕ, l ≤ d →
      detLevelLen cap (negPosStream d m).length l = m * (4 * 2 ^ (d - l)) := by
    intro l
    induction l with
    | zero => intro _; rw [detLevelLen_zero, negPosStream_length]; simp
    | succ l ih =>
      intro hl
      have hlL : l < L := by omega
      rw [detLevelLen_succ_of_lt cap _ hlL, ih (by omega)]
      dsimp only [cap]
      have hsub : d - l = (d - (l + 1)) + 1 := by omega
      rw [hsub]
      have h1 : m * (4 * 2 ^ (d - (l + 1) + 1)) = (m * 2 ^ (d - (l + 1) + 1)) * 4 := by ring
      rw [h1, Nat.mul_div_cancel _ (by norm_num)]
      have h2 : (4 : ℕ) / 2 = 2 := by norm_num
      rw [h2, pow_succ]
      ring
  rw [detCompactions_eq_div, hlen d le_rfl]
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact Nat.mul_div_cancel m (by norm_num)

/-- **Counterexample 1 to literal `thm:kll-analysis` (`main.tex:277`) — sum up to `H`**:
For EVERY `C > 0` and EVERY `c ∈ (1/2, 1)`, there exists a valid non-GK KLL instance
(`H'' = 0 < H' = 1 < H`, `k = 4`, constant even capacities `cap l = 4 > 2` satisfying
`cap l ≥ k c^{H - l}`, strictly distinct stream `X` of exact KLL length `n = k 2^{H - 1}`,
`ε = 1/10`, query `q = 0`) where the literal `main.tex:277` LHS probability
`Pr[∑_{h = 0}^{H - 1} err_h > 2 ε n]` is `1 / 2` while the literal RHS is strictly `< 1 / 2`. -/
theorem kll_analysis_literal_sum_to_H_counterexample {C c : ℝ} (hC : 0 < C)
    (hc1 : (1 : ℝ) / 2 < c) (hc2 : c < 1) :
    ∃ (H H' H'' : ℕ) (k : ℕ) (ε : ℝ) (X : List ℝ) (q : ℝ),
      H'' = 0 ∧ H'' < H' ∧ H' < H ∧ k = 4 ∧ 0 < ε ∧ X.Nodup ∧
      X.length = k * 2 ^ (H - 1) ∧
      (∀ l : Fin H, 2 < k ∧ 2 ∣ k ∧ (k : ℝ) * c ^ (H - l.val) ≤ (k : ℝ)) ∧
      let cap : Fin H → ℕ := fun _ => k
      2 * Real.exp (-c * ε ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'') / 32) +
      2 * Real.exp (-C * ε ^ 2 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (H - H'))) <
      ((kllCoinsPMF cap X.length).toOuterMeasure
        {h | 2 * ε * (X.length : ℝ) <
          prefixKllErr cap 0 X H (decodeCoins cap X.length h) q}).toReal := by
  have hcpos : 0 < c := by linarith
  -- Choose `d ≥ 1` large enough so both exponentials are `< 1 / 8` (total RHS `< 1 / 2`).
  obtain ⟨d, hd1, hd_exp1, hd_exp2⟩ : ∃ d : ℕ, 1 ≤ d ∧
      2 * Real.exp (-c * ((1 : ℝ) / 10) ^ 2 * 4 * (2 : ℝ) ^ (d + 1) / 32) < (1 : ℝ) / 4 ∧
      2 * Real.exp (-C * ((1 : ℝ) / 10) ^ 2 * 4 ^ 2 * (2 : ℝ) ^ (2 * d)) < (1 : ℝ) / 4 := by
    let B₁ : ℝ := Real.log 8 / (c / 800)
    let B₂ : ℝ := Real.log 8 / (4 * C / 25)
    let d : ℕ := max 1 (max (Nat.ceil B₁ + 1) (Nat.ceil B₂ + 1))
    refine ⟨d, le_max_left _ _, ?_, ?_⟩
    · have hdB1 : B₁ < (2 : ℝ) ^ (d + 1) := by
        have h1 : B₁ < (d : ℝ) := by
          have : Nat.ceil B₁ + 1 ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
          have h2 : B₁ ≤ (Nat.ceil B₁ : ℝ) := Nat.le_ceil B₁
          have h3 : (Nat.ceil B₁ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (d : ℝ) < (2 : ℝ) ^ (d + 1) := by
          have : d < 2 ^ (d + 1) :=
            lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self d))
          exact_mod_cast this
        linarith
      have harg : -c * ((1 : ℝ) / 10) ^ 2 * 4 * (2 : ℝ) ^ (d + 1) / 32 < -Real.log 8 := by
        have hmul : Real.log 8 < (c / 800) * (2 : ℝ) ^ (d + 1) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < c / 800)).1 hdB1
          linarith
        linarith
      calc
        2 * Real.exp (-c * ((1 : ℝ) / 10) ^ 2 * 4 * (2 : ℝ) ^ (d + 1) / 32)
            < 2 * Real.exp (-Real.log 8) := by gcongr
        _ = 2 * (1 / 8) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
        _ = (1 : ℝ) / 4 := by norm_num
    · have hdB2 : B₂ < (2 : ℝ) ^ (2 * d) := by
        have h1 : B₂ < (d : ℝ) := by
          have : Nat.ceil B₂ + 1 ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
          have h2 : B₂ ≤ (Nat.ceil B₂ : ℝ) := Nat.le_ceil B₂
          have h3 : (Nat.ceil B₂ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (d : ℝ) < (2 : ℝ) ^ (2 * d) := by
          have : d < 2 ^ (2 * d) := lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast this
        linarith
      have harg : -C * ((1 : ℝ) / 10) ^ 2 * 4 ^ 2 * (2 : ℝ) ^ (2 * d) < -Real.log 8 := by
        have hmul : Real.log 8 < (4 * C / 25) * (2 : ℝ) ^ (2 * d) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * C / 25)).1 hdB2
          linarith
        linarith
      calc
        2 * Real.exp (-C * ((1 : ℝ) / 10) ^ 2 * 4 ^ 2 * (2 : ℝ) ^ (2 * d))
            < 2 * Real.exp (-Real.log 8) := by gcongr
        _ = 2 * (1 / 8) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
        _ = (1 : ℝ) / 4 := by norm_num
  refine ⟨d + 1, 1, 0, 4, (1 : ℝ) / 10, negPosStream d 1, 0, rfl, by omega, by omega, rfl,
    by norm_num, negPosStream_nodup d 1, ?_, ?_, ?_⟩
  · simp [negPosStream_length]
  · intro l
    refine ⟨by norm_num, by decide, ?_⟩
    have hc_pow : c ^ (d + 1 - l.val) ≤ 1 := pow_le_one₀ hcpos.le hc2.le
    nlinarith
  · dsimp only
    let cap : Fin (d + 1) → ℕ := fun _ => 4
    let X := negPosStream d 1
    have hXlen : (X.length : ℝ) = 4 * (2 : ℝ) ^ d := by
      have : X.length = 4 * 2 ^ d := by simp [X, negPosStream_length]
      exact_mod_cast this
    -- Evaluate `prefixKllErr cap 0 X (d + 1) (decodeCoins ...) 0` exactly!
    have herr : ∀ h : Fin (totalCompactions cap X.length) → Bool,
        prefixKllErr cap 0 X (d + 1) (decodeCoins cap X.length h) 0 =
          (2 : ℝ) ^ d *
            (if decodeCoins cap X.length h ⟨d, Nat.lt_succ_self d⟩ 0 then 1 else -1) := by
      intro h
      have hev := negPosStream_kll_eval (L := d + 1) d 1 (Nat.lt_succ_self d)
        (decodeCoins cap X.length h)
      dsimp only at hev
      rw [prefixKllErr_eq_single cap 0 X (d + 1) (decodeCoins cap X.length h) 0
        ⟨d, Nat.lt_succ_self d⟩ (Nat.lt_succ_self d) (fun l hne _ =>
          hev.1 l (by have := l.isLt; have : l.val ≠ d := fun h' => hne (Fin.ext h'); omega)),
        zero_add, hev.2]
      simp
    -- Compute the exact LHS probability = `1 / 2` via `kllCoinsPMF_level_marginal`!
    have hdet1 : detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩ = 1 :=
      detCompactions_four_negPos d 1 (Nat.lt_succ_self d)
    have hprob : ((kllCoinsPMF cap X.length).toOuterMeasure
        {h | 2 * ((1 : ℝ) / 10) * (X.length : ℝ) <
          prefixKllErr cap 0 X (d + 1) (decodeCoins cap X.length h) 0}).toReal = (1 : ℝ) / 2 := by
      let f : (Fin (totalCompactions cap X.length) → Bool) →
          (Fin (detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩) → Bool) :=
        fun h i => decodeCoins cap X.length h ⟨d, Nat.lt_succ_self d⟩ i.val
      let E : Set (Fin (detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩) → Bool) :=
        {g | g ⟨0, by rw [hdet1]; norm_num⟩ = true}
      have hpre : {h | 2 * ((1 : ℝ) / 10) * (X.length : ℝ) <
          prefixKllErr cap 0 X (d + 1) (decodeCoins cap X.length h) 0} = f ⁻¹' E := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, herr h, hXlen, f, E]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        cases decodeCoins cap X.length h ⟨d, Nat.lt_succ_self d⟩ 0 <;> simp <;> nlinarith
      rw [hpre, ← PMF.toOuterMeasure_map_apply, kllCoinsPMF_level_marginal cap X.length
        ⟨d, Nat.lt_succ_self d⟩]
      classical
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hcard_univ : Fintype.card
          (Fin (detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩) → Bool) = 2 := by
        simp [hdet1]
      have hcard_E : (Finset.univ.filter fun g :
          Fin (detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩) → Bool => g ∈ E).card = 1 := by
        have huniq : (Finset.univ.filter fun g :
            Fin (detCompactions cap X.length ⟨d, Nat.lt_succ_self d⟩) → Bool => g ∈ E) =
            {fun _ => true} := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, E,
            Set.mem_ofPred_eq]
          constructor
          · intro hg
            funext i
            have hi : i = ⟨0, by rw [hdet1]; norm_num⟩ := Fin.ext (by have := i.isLt; omega)
            rw [hi, hg]
          · intro hg; rw [hg]
        rw [huniq, Finset.card_singleton]
      rw [hcard_univ, hcard_E]
      norm_num
    rw [hprob]
    simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_ofNat]
    linarith

/-! #### Finite Paley–Zygmund Lower Bound for Rademacher Sums -/

private def rad (b : Bool) : ℝ := if b then 1 else -1

private def radSum {m : ℕ} (g : Fin m → Bool) : ℝ := ∑ i : Fin m, rad (g i)

private theorem sum_rad_eq_zero : ∑ b : Bool, rad b = 0 := by
  simp [rad]

private theorem sum_rad_sq : ∑ b : Bool, rad b ^ 2 = 2 := by
  simp [rad]

private theorem rad_sq (b : Bool) : rad b ^ 2 = 1 := by
  cases b <;> simp [rad]

private theorem sum_rad_flip_coord {m : ℕ} (j : Fin m) (F : (Fin m → Bool) → ℝ)
    (hodd : ∀ g, F (Function.update g j (!g j)) = -F g) :
    ∑ g : Fin m → Bool, F g = 0 := by
  let inv : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun g => Function.update g j (!g j)
      invFun := fun g => Function.update g j (!g j)
      left_inv := fun g => by
        funext i; by_cases hi : i = j <;> simp [hi]
      right_inv := fun g => by
        funext i; by_cases hi : i = j <;> simp [hi] }
  have h1 : ∑ g : Fin m → Bool, F g = ∑ g : Fin m → Bool, F (inv g) :=
    (Fintype.sum_equiv inv _ _ fun _ => rfl).symm
  have h2 : ∑ g : Fin m → Bool, F (inv g) = -∑ g : Fin m → Bool, F g := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => hodd g
  linarith

private theorem sum_radSum_sq (m : ℕ) :
    ∑ g : Fin m → Bool, radSum g ^ 2 = (2 : ℝ) ^ m * (m : ℝ) := by
  have hexp : ∀ g : Fin m → Bool,
      radSum g ^ 2 = ∑ i : Fin m, ∑ j : Fin m, rad (g i) * rad (g j) := by
    intro g
    simp only [radSum, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      ∑ g : Fin m → Bool, ∑ j : Fin m, rad (g i) * rad (g j) = (2 : ℝ) ^ m := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hsq : ∀ g : Fin m → Bool, rad (g i) * rad (g i) = 1 := fun g => by
        rw [← sq, rad_sq]
      simp [hsq]
    · intro j _ hne
      refine sum_rad_flip_coord j (fun g => rad (g i) * rad (g j)) fun g => ?_
      rw [Function.update_of_ne hne.symm, Function.update_self]
      cases g j <;> simp [rad]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_radSum_four_le (m : ℕ) :
    ∑ g : Fin m → Bool, radSum g ^ 4 ≤ 3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
  have hexp : ∀ g : Fin m → Bool,
      radSum g ^ 4 = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        rad (g i) * rad (g j) * rad (g k) * rad (g l) := by
    intro g
    have h2 : radSum g ^ 2 = ∑ i : Fin m, ∑ j : Fin m, rad (g i) * rad (g j) := by
      simp only [radSum, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    calc
      radSum g ^ 4 = radSum g ^ 2 * radSum g ^ 2 := by ring
      _ = (∑ i : Fin m, ∑ j : Fin m, rad (g i) * rad (g j)) *
            (∑ k : Fin m, ∑ l : Fin m, rad (g k) * rad (g l)) := by rw [h2]
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            rad (g i) * rad (g j) * rad (g k) * rad (g l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
  -- Helper: if some index appears an odd number of times in `(i, j, k, l)`, sum over `g` is `0`.
  have hterm : ∀ i j k l : Fin m,
      ∑ g : Fin m → Bool, rad (g i) * rad (g j) * rad (g k) * rad (g l) ≤
        if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℝ) ^ m else 0 := by
    intro i j k l
    split_ifs with hpair
    · have hle : ∀ g : Fin m → Bool,
          rad (g i) * rad (g j) * rad (g k) * rad (g l) ≤ 1 := fun g => by
        have habs : |rad (g i) * rad (g j) * rad (g k) * rad (g l)| = 1 := by
          have hr : ∀ b : Bool, |rad b| = 1 := fun b => by cases b <;> simp [rad]
          simp [abs_mul, hr]
        exact (le_abs_self _).trans habs.le
      exact (Finset.sum_le_sum fun g _ => hle g).trans (by simp)
    · -- At least one of `i, j, k, l` appears with odd multiplicity (`1` or `3`); pick it!
      push Not at hpair
      obtain ⟨h1, h2, h3⟩ := hpair
      have hodd_exists : ∃ u : Fin m,
          Odd ((if u = i then 1 else 0) + (if u = j then 1 else 0) +
               (if u = k then 1 else 0) + (if u = l then 1 else 0)) := by
        by_cases hij : i = j
        · refine ⟨k, ?_⟩
          have hkl : k ≠ l := h1 hij
          by_cases hki : k = i
          · subst hij hki; simp only [↓reduceIte, hkl]; exact ⟨1, by norm_num⟩
          · subst hij; simp [hki, hkl]
        · by_cases hik : i = k
          · refine ⟨j, ?_⟩
            have hjl : j ≠ l := h2 hik
            have hji : j ≠ i := Ne.symm hij
            subst hik; simp [hji, hjl]
          · by_cases hil : i = l
            · refine ⟨j, ?_⟩
              have hjk : j ≠ k := h3 hil
              have hji : j ≠ i := Ne.symm hij
              subst hil; simp [hji, hjk]
            · refine ⟨i, ?_⟩
              simp [hij, hik, hil]
      obtain ⟨u, hu⟩ := hodd_exists
      have hzero : ∑ g : Fin m → Bool, rad (g i) * rad (g j) * rad (g k) * rad (g l) = 0 := by
        refine sum_rad_flip_coord u _ fun g => ?_
        have hfac : ∀ v : Fin m, rad (Function.update g u (!g u) v) =
            (if u = v then -1 else 1) * rad (g v) := by
          intro v
          by_cases huv : u = v
          · subst huv; rw [Function.update_self]; cases g u <;> simp [rad]
          · rw [Function.update_of_ne (Ne.symm huv)]; simp [huv]
        rw [hfac i, hfac j, hfac k, hfac l]
        have hsign : (if u = i then (-1 : ℝ) else 1) * (if u = j then -1 else 1) *
            (if u = k then -1 else 1) * (if u = l then -1 else 1) = -1 := by
          obtain ⟨t, ht⟩ := hu
          have hpow : ∀ (a : Prop) [Decidable a],
              (if a then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (if a then 1 else 0) := by
            intro a _; split_ifs <;> simp
          rw [hpow (u = i), hpow (u = j), hpow (u = k), hpow (u = l),
            ← pow_add, ← pow_add, ← pow_add, ht, pow_succ, pow_mul]
          norm_num
        calc
          (if u = i then -1 else 1) * rad (g i) * ((if u = j then -1 else 1) * rad (g j)) *
              ((if u = k then -1 else 1) * rad (g k)) * ((if u = l then -1 else 1) * rad (g l))
              = ((if u = i then -1 else 1) * (if u = j then -1 else 1) *
                  (if u = k then -1 else 1) * (if u = l then -1 else 1)) *
                  (rad (g i) * rad (g j) * rad (g k) * rad (g l)) := by ring
          _ = -(rad (g i) * rad (g j) * rad (g k) * rad (g l)) := by rw [hsign]; ring
      exact hzero.le
  calc
    ∑ g : Fin m → Bool, radSum g ^ 4
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            ∑ g : Fin m → Bool, rad (g i) * rad (g j) * rad (g k) * rad (g l) := by
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℝ) ^ m else 0 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          ((if i = j ∧ k = l then (2 : ℝ) ^ m else 0) +
           (if i = k ∧ j = l then (2 : ℝ) ^ m else 0) +
           (if i = l ∧ j = k then (2 : ℝ) ^ m else 0)) := by
          have hor : ∀ (p q r : Prop) [Decidable p] [Decidable q] [Decidable r],
              (if p ∨ q ∨ r then (2 : ℝ) ^ m else 0) ≤
                (if p then (2 : ℝ) ^ m else 0) + (if q then (2 : ℝ) ^ m else 0) +
                (if r then (2 : ℝ) ^ m else 0) := by
            intro p q r _ _ _
            by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
              simp [hp, hq, hr]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hor _ _ _
    _ = 3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
          have hs1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (if i = j ∧ k = l then (2 : ℝ) ^ m else 0) = (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
            have hfac : ∀ i j k l : Fin m,
                (if i = j ∧ k = l then (2 : ℝ) ^ m else 0) =
                  (if i = j then (1 : ℝ) else 0) * (if k = l then (2 : ℝ) ^ m else 0) := by
              intro i j k l
              by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]
            simp_rw [hfac, ← Finset.mul_sum]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [← Finset.sum_mul]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hs2 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (if i = k ∧ j = l then (2 : ℝ) ^ m else 0) = (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
            have hswap : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                if i = k ∧ j = l then (2 : ℝ) ^ m else 0) =
                ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
                if i = k ∧ j = l then (2 : ℝ) ^ m else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact Finset.sum_comm
            rw [hswap]
            exact hs1
          have hs3 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (if i = l ∧ j = k then (2 : ℝ) ^ m else 0) = (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
            have hswap : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                if i = l ∧ j = k then (2 : ℝ) ^ m else 0) =
                ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, ∑ k : Fin m,
                if i = l ∧ j = k then (2 : ℝ) ^ m else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                    (if i = l ∧ j = k then (2 : ℝ) ^ m else 0)
                    = ∑ j : Fin m, ∑ l : Fin m, ∑ k : Fin m,
                        (if i = l ∧ j = k then (2 : ℝ) ^ m else 0) :=
                      Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ l : Fin m, ∑ j : Fin m, ∑ k : Fin m,
                      (if i = l ∧ j = k then (2 : ℝ) ^ m else 0) := Finset.sum_comm
            rw [hswap]
            exact hs1
          simp_rw [Finset.sum_add_distrib]
          rw [hs1, hs2, hs3]
          ring

/-- One-sided anti-concentration for a sum of `m = (2^r)^2` i.i.d. Rademachers via Paley–Zygmund
and sign symmetry: `Pr[radSum g > 2^r / 2] ≥ 3 / 32`. -/
private theorem rademacher_upper_tail_ge (r : ℕ) :
    let m := 2 ^ (2 * r)
    (3 : ℝ) / 32 ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).toOuterMeasure
        {g | (2 : ℝ) ^ r / 2 < radSum g}).toReal := by
  classical
  dsimp only
  let m := 2 ^ (2 * r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sq : (m : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by
    dsimp only [m]
    rw [Nat.mul_comm 2 r, pow_mul]
    norm_cast
  let S_pos : Finset (Fin m → Bool) := Finset.univ.filter fun g => (2 : ℝ) ^ r / 2 < radSum g
  let S_neg : Finset (Fin m → Bool) := Finset.univ.filter fun g => radSum g < -((2 : ℝ) ^ r / 2)
  let S_big : Finset (Fin m → Bool) := Finset.univ.filter fun g => (m : ℝ) / 4 < radSum g ^ 2
  -- Symmetry: `S_pos.card = S_neg.card`, disjoint, union = `S_big`.
  have hneg_card : S_neg.card = S_pos.card := by
    refine Finset.card_bij (fun g _ => fun i => !g i) ?_ ?_ ?_
    · intro g hg
      simp only [S_neg, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hflip : radSum (fun i => !g i) = -radSum g := by
        unfold radSum
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by cases hgi : g i <;> simp [rad, hgi]
      linarith
    · intro a _ b _ h
      funext i
      have hi := congrFun h i
      cases ha : a i <;> cases hb : b i <;> simp_all
    · intro g hg
      refine ⟨fun i => !g i, ?_, by funext i; simp⟩
      simp only [S_neg, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hflip : radSum (fun i => !g i) = -radSum g := by
        unfold radSum
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by cases hgi : g i <;> simp [rad, hgi]
      linarith
  have hbig_eq : S_big = S_pos ∪ S_neg := by
    ext g
    simp only [S_big, S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hm_sq]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      have habs : |radSum g| ≤ (2 : ℝ) ^ r / 2 := abs_le.2 ⟨hnot.2, hnot.1⟩
      have hsq : radSum g ^ 2 ≤ ((2 : ℝ) ^ r / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    · intro h
      rcases h with h1 | h2
      · have : ((2 : ℝ) ^ r / 2) ^ 2 < radSum g ^ 2 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        linarith
      · have hpos' : (2 : ℝ) ^ r / 2 < -radSum g := by linarith
        have : ((2 : ℝ) ^ r / 2) ^ 2 < (-radSum g) ^ 2 :=
          pow_lt_pow_left₀ hpos' (by positivity) (by norm_num)
        linarith
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have : (0 : ℝ) < (2 : ℝ) ^ r / 2 := by positivity
    linarith
  have hcard_big : S_big.card = 2 * S_pos.card := by
    rw [hbig_eq, Finset.card_union_of_disjoint hdisj, hneg_card]; ring
  -- Paley–Zygmund via Cauchy–Schwarz on `S_big`:
  -- `(3/4) * 2^m * m ≤ ∑_{g ∈ S_big} radSum g ^ 2`,
  -- and `(∑_{S_big} Z)^2 ≤ S_big.card * ∑_{S_big} Z^2`.
  have hlow : ∑ g ∈ Finset.univ \ S_big, radSum g ^ 2 ≤ (2 : ℝ) ^ m * ((m : ℝ) / 4) := by
    have hpt : ∀ g ∈ Finset.univ \ S_big, radSum g ^ 2 ≤ (m : ℝ) / 4 := by
      intro g hg
      simp only [S_big, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_lt] at hg
      exact hg
    calc
      ∑ g ∈ Finset.univ \ S_big, radSum g ^ 2
          ≤ ∑ _g ∈ Finset.univ \ S_big, ((m : ℝ) / 4) := Finset.sum_le_sum hpt
      _ = ((Finset.univ \ S_big).card : ℝ) * ((m : ℝ) / 4) := by simp
      _ ≤ (Fintype.card (Fin m → Bool) : ℝ) * ((m : ℝ) / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_univ (Finset.univ \ S_big)
      _ = (2 : ℝ) ^ m * ((m : ℝ) / 4) := by simp
  have hsum_big : (3 / 4 : ℝ) * (2 : ℝ) ^ m * (m : ℝ) ≤ ∑ g ∈ S_big, radSum g ^ 2 := by
    have hsplit : ∑ g ∈ S_big, radSum g ^ 2 + ∑ g ∈ Finset.univ \ S_big, radSum g ^ 2 =
        ∑ g : Fin m → Bool, radSum g ^ 2 :=
      Finset.sum_add_sum_compl S_big _
    rw [sum_radSum_sq] at hsplit
    linarith
  have hcs : (∑ g ∈ S_big, radSum g ^ 2) ^ 2 ≤
      (S_big.card : ℝ) * ∑ g ∈ S_big, (radSum g ^ 2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S_big (fun _ => (1 : ℝ)) (fun g => radSum g ^ 2)
    simpa using h
  have hfour_big : ∑ g ∈ S_big, (radSum g ^ 2) ^ 2 ≤ 3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by
    have hsub : ∑ g ∈ S_big, radSum g ^ 4 ≤ ∑ g : Fin m → Bool, radSum g ^ 4 :=
      Finset.sum_le_univ_sum_of_nonneg fun g => by positivity
    calc
      ∑ g ∈ S_big, (radSum g ^ 2) ^ 2 = ∑ g ∈ S_big, radSum g ^ 4 :=
        Finset.sum_congr rfl fun g _ => by ring
      _ ≤ ∑ g : Fin m → Bool, radSum g ^ 4 := hsub
      _ ≤ 3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2 := sum_radSum_four_le m
  have hsq_low : ((3 / 4 : ℝ) * (2 : ℝ) ^ m * (m : ℝ)) ^ 2 ≤
      (S_big.card : ℝ) * (3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2) := by
    calc
      ((3 / 4 : ℝ) * (2 : ℝ) ^ m * (m : ℝ)) ^ 2
          ≤ (∑ g ∈ S_big, radSum g ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_big 2
      _ ≤ (S_big.card : ℝ) * ∑ g ∈ S_big, (radSum g ^ 2) ^ 2 := hcs
      _ ≤ (S_big.card : ℝ) * (3 * (2 : ℝ) ^ m * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hfour_big (Nat.cast_nonneg _)
  -- Rewrite probability and divide out `2^m * m^2 > 0`.
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_eq : (Finset.univ.filter fun g : Fin m → Bool =>
      g ∈ {g | (2 : ℝ) ^ r / 2 < radSum g}).card = S_pos.card := rfl
  rw [hcard_eq]
  have hcard_tot : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [hcard_tot, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hbig_real : (S_big.card : ℝ) = 2 * (S_pos.card : ℝ) := by exact_mod_cast hcard_big
  rw [hbig_real] at hsq_low
  have hfac : (0 : ℝ) < (2 : ℝ) ^ m * (m : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Counterexample 2 to literal `thm:kll-analysis` (`main.tex:277`) — `2^{2(H - H')}` exponent**:
Even after restricting the LHS sum to levels `h < H'`, the `2^{2(H - H')}` factor in the second
exponential of `main.tex:277` is FALSE for EVERY constant `C > 0` and EVERY `c ∈ (1/2, 1)`:
there exists a valid non-GK KLL instance (`H'' = 0 < H' < H`, `k = 4`, constant even capacities
`cap l = 4 > 2` satisfying `cap l ≥ k c^{H - l}`, strictly distinct stream `X` of exact KLL length
`n = k 2^{H - 1}`, `ε > 0`, `q = 0`) where
`Pr[∑_{h < H'} err_h > 2 ε n] ≥ 3 / 32`, while the literal `main.tex:277` RHS is `< 3 / 32`. -/
theorem kll_analysis_literal_double_exp_counterexample {C c : ℝ} (hC : 0 < C)
    (hc1 : (1 : ℝ) / 2 < c) (hc2 : c < 1) :
    ∃ (H H' H'' : ℕ) (k : ℕ) (ε : ℝ) (X : List ℝ) (q : ℝ),
      H'' = 0 ∧ H'' < H' ∧ H' < H ∧ k = 4 ∧ 0 < ε ∧ X.Nodup ∧
      X.length = k * 2 ^ (H - 1) ∧
      (∀ l : Fin H, 2 < k ∧ 2 ∣ k ∧ (k : ℝ) * c ^ (H - l.val) ≤ (k : ℝ)) ∧
      let cap : Fin H → ℕ := fun _ => k
      2 * Real.exp (-c * ε ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'') / 32) +
      2 * Real.exp (-C * ε ^ 2 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (H - H'))) <
      ((kllCoinsPMF cap X.length).toOuterMeasure
        {h | 2 * ε * (X.length : ℝ) <
          prefixKllErr cap 0 X H' (decodeCoins cap X.length h) q}).toReal := by
  have hcpos : 0 < c := by linarith
  -- Choose `r ≥ 1` so Term 2 `< 1/32` and `d ≥ 1` so Term 1 `< 1/32` (total RHS `< 2/32 < 3/32`).
  obtain ⟨r, hr1, hr_exp⟩ : ∃ r : ℕ, 1 ≤ r ∧
      2 * Real.exp (-C * (2 : ℝ) ^ (2 * r) / 16) < (1 : ℝ) / 32 := by
    let B : ℝ := Real.log 64 / (C / 16)
    let r : ℕ := max 1 (Nat.ceil B + 1)
    refine ⟨r, le_max_left _ _, ?_⟩
    have hBr : B < (2 : ℝ) ^ (2 * r) := by
      have h1 : B < (r : ℝ) := by
        have hle : Nat.ceil B + 1 ≤ r := le_max_right _ _
        have h2 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
        have h3 : (Nat.ceil B : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
        linarith
      have h2 : (r : ℝ) < (2 : ℝ) ^ (2 * r) := by
        have : r < 2 ^ (2 * r) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      linarith
    have harg : -C * (2 : ℝ) ^ (2 * r) / 16 < -Real.log 64 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < C / 16)).1 hBr
      linarith
    calc
      2 * Real.exp (-C * (2 : ℝ) ^ (2 * r) / 16) < 2 * Real.exp (-Real.log 64) := by gcongr
      _ = 2 * (1 / 64) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      _ = (1 : ℝ) / 32 := by norm_num
  obtain ⟨d, hd1, hd_exp⟩ : ∃ d : ℕ, 1 ≤ d ∧
      2 * Real.exp (-c * (2 : ℝ) ^ d / 1024) < (1 : ℝ) / 32 := by
    let B : ℝ := Real.log 64 / (c / 1024)
    let d : ℕ := max 1 (Nat.ceil B + 1)
    refine ⟨d, le_max_left _ _, ?_⟩
    have hBd : B < (2 : ℝ) ^ d := by
      have h1 : B < (d : ℝ) := by
        have hle : Nat.ceil B + 1 ≤ d := le_max_right _ _
        have h2 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
        have h3 : (Nat.ceil B : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hle
        linarith
      have h2 : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have harg : -c * (2 : ℝ) ^ d / 1024 < -Real.log 64 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < c / 1024)).1 hBd
      linarith
    calc
      2 * Real.exp (-c * (2 : ℝ) ^ d / 1024) < 2 * Real.exp (-Real.log 64) := by gcongr
      _ = 2 * (1 / 64) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      _ = (1 : ℝ) / 32 := by norm_num
  let m := 2 ^ (2 * r)
  let H := d + 1 + 2 * r
  let H' := d + 1
  let ε : ℝ := 1 / (16 * (2 : ℝ) ^ r)
  let X := negPosStream d m
  refine ⟨H, H', 0, 4, ε, X, 0, rfl, by omega, by omega, rfl, by positivity,
    negPosStream_nodup d m, ?_, ?_, ?_⟩
  · have hHsub : H - 1 = d + 2 * r := by omega
    rw [hHsub, negPosStream_length]
    dsimp only [m]
    rw [pow_add]
    ring
  · intro l
    refine ⟨by norm_num, by decide, ?_⟩
    have hc_pow : c ^ (H - l.val) ≤ 1 := pow_le_one₀ hcpos.le hc2.le
    nlinarith
  · dsimp only
    let cap : Fin H → ℕ := fun _ => 4
    have hdH : d < H := by omega
    have hXlen : (X.length : ℝ) = 4 * (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * r) := by
      have : X.length = 2 ^ (2 * r) * (4 * 2 ^ d) := negPosStream_length d m
      have hr : (X.length : ℝ) = (2 : ℝ) ^ (2 * r) * (4 * (2 : ℝ) ^ d) := by exact_mod_cast this
      linarith
    -- Simplify the two literal RHS exponents to match `hd_exp` and `hr_exp`!
    have h2r_sq : (2 : ℝ) ^ (2 * r) = ((2 : ℝ) ^ r) ^ 2 := by
      rw [Nat.mul_comm 2 r, pow_mul]
    have hexp1_eq : -c * ε ^ 2 * (4 : ℝ) * (2 : ℝ) ^ (H - 0) / 32 =
        -c * (2 : ℝ) ^ d / 1024 := by
      have hHpow : (2 : ℝ) ^ (H - 0) = (2 : ℝ) ^ d * 2 * ((2 : ℝ) ^ r) ^ 2 := by
        have : H - 0 = d + 1 + 2 * r := by omega
        rw [this, pow_add, pow_add, pow_one, h2r_sq]
      rw [hHpow]
      dsimp only [ε]
      field_simp
      ring
    have hexp2_eq : -C * ε ^ 2 * (4 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (H - H')) =
        -C * (2 : ℝ) ^ (2 * r) / 16 := by
      have hpow : (2 : ℝ) ^ (2 * (H - H')) = ((2 : ℝ) ^ r) ^ 2 * (2 : ℝ) ^ (2 * r) := by
        have : 2 * (H - H') = 2 * r + 2 * r := by omega
        rw [this, pow_add, h2r_sq]
      rw [hpow]
      dsimp only [ε]
      field_simp
      ring
    -- Evaluate `prefixKllErr cap 0 X H' (decodeCoins ...) 0 = 2^d * radSum (level d coins)`!
    have hdet_m : detCompactions cap X.length ⟨d, hdH⟩ = m :=
      detCompactions_four_negPos d m hdH
    have herr : ∀ h : Fin (totalCompactions cap X.length) → Bool,
        prefixKllErr cap 0 X H' (decodeCoins cap X.length h) 0 =
          (2 : ℝ) ^ d * radSum (fun i : Fin m =>
            decodeCoins cap X.length h ⟨d, hdH⟩ i.val) := by
      intro h
      have hev := negPosStream_kll_eval (L := H) d m hdH (decodeCoins cap X.length h)
      dsimp only at hev
      rw [prefixKllErr_eq_single cap 0 X H' (decodeCoins cap X.length h) 0
        ⟨d, hdH⟩ (by dsimp; omega)
        (fun l hne hl => hev.1 l (by have : l.val ≠ d := fun h' => hne (Fin.ext h'); omega)),
        zero_add, hev.2]
      congr 1
      unfold radSum
      rw [Fin.sum_univ_eq_sum_range (fun i => rad (decodeCoins cap X.length h ⟨d, hdH⟩ i))]
      rfl
    -- Compute the threshold `2 * ε * X.length = 2^d * (2^r / 2)`!
    have hthresh : 2 * ε * (X.length : ℝ) = (2 : ℝ) ^ d * ((2 : ℝ) ^ r / 2) := by
      rw [hXlen, h2r_sq]
      dsimp only [ε]
      field_simp
      ring
    -- Relate LHS probability to `rademacher_upper_tail_ge r` via `kllCoinsPMF_level_marginal`!
    have hprob_ge : (3 : ℝ) / 32 ≤ ((kllCoinsPMF cap X.length).toOuterMeasure
        {h | 2 * ε * (X.length : ℝ) <
          prefixKllErr cap 0 X H' (decodeCoins cap X.length h) 0}).toReal := by
      let f : (Fin (totalCompactions cap X.length) → Bool) → (Fin m → Bool) :=
        fun h i => decodeCoins cap X.length h ⟨d, hdH⟩ i.val
      have hpre : {h | 2 * ε * (X.length : ℝ) <
          prefixKllErr cap 0 X H' (decodeCoins cap X.length h) 0} =
          f ⁻¹' {g | (2 : ℝ) ^ r / 2 < radSum g} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, herr h, hthresh, f]
        exact mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
      have hmarg : (kllCoinsPMF cap X.length).map f =
          Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool) := by
        have hm0 := kllCoinsPMF_level_marginal cap X.length ⟨d, hdH⟩
        -- Transport along `hdet_m : detCompactions cap X.length ⟨d, hdH⟩ = m`.
        let e : (Fin (detCompactions cap X.length ⟨d, hdH⟩) → Bool) ≃ (Fin m → Bool) :=
          Equiv.arrowCongr (finCongr hdet_m) (Equiv.refl Bool)
        have hf_eq : f = e ∘ (fun h (i : Fin (detCompactions cap X.length ⟨d, hdH⟩)) =>
            decodeCoins cap X.length h ⟨d, hdH⟩ i.val) := by
          funext h i
          simp [f, e]
        rw [hf_eq, ← PMF.map_comp, hm0]
        ext g
        rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_eq_single (e.symm g)]
        · simp [Cslib.Probability.PMF.uniformOfFintype_apply, hdet_m]
        · intro a ha
          have hne : g ≠ e a := fun heq => ha (by rw [heq, Equiv.symm_apply_apply])
          simp [hne]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
      exact rademacher_upper_tail_ge r
    simp only [Nat.cast_ofNat]
    rw [hexp1_eq, hexp2_eq]
    linarith

end Kll

end Papers.arxiv_2304_07652
