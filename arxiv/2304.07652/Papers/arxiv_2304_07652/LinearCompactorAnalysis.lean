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

public import Papers.arxiv_2304_07652.LinearCompactor
import Papers.arxiv_2304_07652.LinearCompactorMerge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Compactor Weight Bounds, Single-Compaction Error, and Multi-Compaction Analysis

This module proves Lemma 3 (`lma:compactor-weight-bound`, `main.tex:349-367`), Theorem 3
(`thm:single-linear-compaction`, `main.tex:372-397`), and the cumulative multi-compaction
error and space bounds (`main.tex:419-428`) for the linear compactor of Schiefer et al.
(`arXiv:2304.07652`).

## Main definitions

* `Papers.arxiv_2304_07652.DynLinearCompactor`: dynamic linear compactor state storing an
  optional compacted `LinearCompactor (cap / 2)` together with an incoming buffer of items of
  weight `w₀`, its space (`wordCount`), rank query (`query`), and batch update (`pushItem`).

## Main results

* `Papers.arxiv_2304_07652.LinearCompactor.compactor_weight_bound`
  (Lemma 3, `lma:compactor-weight-bound`, `main.tex:349-367`): at least half of the
  endpoints after the `c`-th compaction have weight at most `(2c + 3) 2^{H - t}`.
* `Papers.arxiv_2304_07652.LinearCompactor.exists_compaction_supError_le`: greedy knot
  selection constructs a valid endpoint-retaining compaction of size `m` (`2 ∣ m`, `2 ≤ m`)
  with supremum error at most `2 * L.totalWeight / m`.
* `Papers.arxiv_2304_07652.LinearCompactor.single_linear_compaction_error`
  (Theorem 3, `thm:single-linear-compaction`, `main.tex:372-397`): the `(c + 1)`-th
  optimal linear compaction introduces error at most `(c + 2) 2^{H - t + 1}`.
* `Papers.arxiv_2304_07652.DynLinearCompactor.cumulative_error_le`: across `M` compactions
  on stream items of total weight `≤ n`, the total linear-compactor error is at most
  `12 * n² / (cap² * w₀)` (with pure compaction error at most `8 * n² / (cap² * w₀)`).
-/

public section

namespace Papers.arxiv_2304_07652

namespace LinearCompactor

/-! ### Lemma `lma:compactor-weight-bound` (`main.tex:349-367`) -/

/-- General Markov counting lemma: if total weight is at most `(m / 2) * T` with `T > 0`, then
at least half of the `m` endpoints have weight at most `T`. -/
theorem card_weight_le_ge_half {m : ℕ} (L : LinearCompactor m) {T : ℝ} (hT : 0 < T)
    (htot : L.totalWeight ≤ (m : ℝ) / 2 * T) :
    m ≤ 2 * (Finset.univ.filter (fun i : Fin m => L.weight i ≤ T)).card := by
  classical
  set heavy := Finset.univ.filter (fun i : Fin m => T < L.weight i)
  set light := Finset.univ.filter (fun i : Fin m => L.weight i ≤ T)
  have hpart : heavy.card + light.card = m := by
    have hdisj : Disjoint heavy light := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1' : T < L.weight i := (Finset.mem_filter.1 h1).2
      have h2' : L.weight i ≤ T := (Finset.mem_filter.1 h2).2
      linarith
    have hunion : heavy ∪ light = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        heavy, light]
      exact lt_or_ge T (L.weight i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  by_cases hheavy : heavy.card = 0
  · omega
  · have hstrict : (heavy.card : ℝ) * T < ∑ i ∈ heavy, L.weight i := by
      have hne : heavy.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hheavy)
      have hsum := Finset.sum_lt_sum_of_nonempty hne (f := fun _ : Fin m => T)
        (g := L.weight) (fun i hi => (Finset.mem_filter.1 hi).2)
      simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
    have hle_tot : ∑ i ∈ heavy, L.weight i ≤ L.totalWeight := by
      rw [L.totalWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => L.weight_nonneg i)
    have hlt_half : (heavy.card : ℝ) * T < (m : ℝ) / 2 * T :=
      lt_of_lt_of_le (hstrict.trans_le hle_tot) htot
    have hcard_lt : (heavy.card : ℝ) < (m : ℝ) / 2 := lt_of_mul_lt_mul_right hlt_half (le_of_lt hT)
    have hnat : 2 * heavy.card < m := by
      have h2 : (2 * heavy.card : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast h2
    omega

/-- **Lemma `lma:compactor-weight-bound`** (`main.tex:349-367`, after `c` compactions):
if a linear compactor holding `m = tk / 2` points has just completed its `c`-th compaction
(total weight `(c + 1) * m * 2^{H - t}`), then at least half of its endpoints have weight at
most `(2c + 3) * 2^{H - t}`. -/
theorem compactor_weight_bound {m : ℕ} (L : LinearCompactor m) (c H t : ℕ)
    (htot : L.totalWeight ≤ ((c + 1 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t)) :
    m ≤ 2 * (Finset.univ.filter
      (fun i : Fin m => L.weight i ≤ ((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t))).card := by
  have hT : 0 < ((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t) := by positivity
  refine L.card_weight_le_ge_half hT ?_
  have hbound : ((c + 1 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t) ≤
      (m : ℝ) / 2 * (((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t)) := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (H - t) := by positivity
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc : ((c + 1 : ℕ) : ℝ) ≤ ((2 * c + 3 : ℕ) : ℝ) / 2 := by
      push_cast
      linarith
    have hmul : ((c + 1 : ℕ) : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (H - t)) ≤
        (((2 * c + 3 : ℕ) : ℝ) / 2) * ((m : ℝ) * (2 : ℝ) ^ (H - t)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hm h2)
    linarith
  exact htot.trans hbound

/-- **Lemma `lma:compactor-weight-bound` (full-capacity form)** (`main.tex:349-367`, line 359):
for a full linear compactor of `2 * m = tk` points with total weight at most
`(c + 2) * m * 2^{H - t}`, at least half of its `2 * m` endpoints have weight at most
`(2c + 3) * 2^{H - t}`. -/
theorem compactor_weight_bound_full {m : ℕ} (L : LinearCompactor (2 * m)) (c H t : ℕ)
    (htot : L.totalWeight ≤ ((c + 2 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t)) :
    2 * m ≤ 2 * (Finset.univ.filter
      (fun i : Fin (2 * m) => L.weight i ≤ ((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t))).card := by
  have hT : 0 < ((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t) := by positivity
  refine L.card_weight_le_ge_half hT ?_
  have hbound : ((c + 2 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t) ≤
      ((2 * m : ℕ) : ℝ) / 2 * (((2 * c + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t)) := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (H - t) := by positivity
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc : ((c + 2 : ℕ) : ℝ) ≤ ((2 * c + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hmul : ((c + 2 : ℕ) : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (H - t)) ≤
        ((2 * c + 3 : ℕ) : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (H - t)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hm h2)
    have h2m : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [h2m]
    linarith
  exact htot.trans hbound

/-! ### Greedy Knot Selection and Theorem `thm:single-linear-compaction` (`main.tex:372-397`) -/

/-- One step of greedy knot selection on `L : LinearCompactor n` with threshold `Δ`:
from index `i < n - 1`, advance to the largest `j > i` with `prefixWeight j - prefixWeight i ≤ Δ`,
or to `i + 1` if even the single step exceeds `Δ`. -/
private noncomputable def greedyStep {n : ℕ} (L : LinearCompactor n) (Δ : ℝ)
    (i : Fin n) : Fin n := by
  classical
  exact if h : i.val + 1 < n then
    let S := Finset.univ.filter (fun j : Fin n => i < j ∧ L.prefixWeight j - L.prefixWeight i ≤ Δ)
    if hne : S.Nonempty then S.max' hne
    else ⟨i.val + 1, h⟩
  else i

/-- Iterated greedy knot sequence starting from index `0`. -/
private noncomputable def greedySeq {n : ℕ} (hn : 0 < n) (L : LinearCompactor n) (Δ : ℝ) :
    ℕ → Fin n
  | 0 => ⟨0, hn⟩
  | r + 1 => greedyStep L Δ (greedySeq hn L Δ r)

private theorem greedyStep_gt {n : ℕ} (L : LinearCompactor n) (Δ : ℝ)
    {i : Fin n} (hi : i.val + 1 < n) : i < greedyStep L Δ i := by
  classical
  unfold greedyStep
  simp only [hi, ↓reduceDIte]
  split_ifs with hne
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2.1
  · exact Fin.lt_def.2 (Nat.lt_succ_self i.val)

private theorem greedyStep_le {n : ℕ} (L : LinearCompactor n) (Δ : ℝ) (i : Fin n) :
    i ≤ greedyStep L Δ i := by
  by_cases hi : i.val + 1 < n
  · exact le_of_lt (greedyStep_gt L Δ hi)
  · unfold greedyStep
    simp only [hi, ↓reduceDIte, le_refl]

private theorem greedyStep_step_or_jump {n : ℕ} (L : LinearCompactor n) (Δ : ℝ)
    {i : Fin n} (hi : i.val + 1 < n) :
    (greedyStep L Δ i = ⟨i.val + 1, hi⟩) ∨
      L.prefixWeight (greedyStep L Δ i) - L.prefixWeight i ≤ Δ := by
  classical
  unfold greedyStep
  simp only [hi, ↓reduceDIte]
  split_ifs with hne
  · right
    exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2.2
  · left
    rfl

private theorem greedyStep_two_step_jump {n : ℕ} (L : LinearCompactor n) (Δ : ℝ)
    {i k : Fin n} (hi : i.val + 1 < n) (hk : greedyStep L Δ i < k) :
    Δ < L.prefixWeight k - L.prefixWeight i := by
  classical
  unfold greedyStep at hk
  simp only [hi, ↓reduceDIte] at hk
  set S := Finset.univ.filter (fun j : Fin n => i < j ∧ L.prefixWeight j - L.prefixWeight i ≤ Δ)
  by_cases hne : S.Nonempty
  · simp only [hne, ↓reduceDIte] at hk
    have hik : i < k := lt_trans (Finset.mem_filter.1 (Finset.max'_mem S hne)).2.1 hk
    by_contra hle
    have hmem : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hik, not_lt.mp hle⟩
    exact not_lt.mpr (Finset.le_max' S k hmem) hk
  · simp only [hne, ↓reduceDIte] at hk
    have hsucc_not : (⟨i.val + 1, hi⟩ : Fin n) ∉ S := fun hmem => hne ⟨_, hmem⟩
    have hlt_succ : Δ < L.prefixWeight ⟨i.val + 1, hi⟩ - L.prefixWeight i := by
      by_contra hle
      exact hsucc_not (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Fin.lt_def.2 (Nat.lt_succ_self i.val), not_lt.mp hle⟩)
    have hmono : L.prefixWeight ⟨i.val + 1, hi⟩ ≤ L.prefixWeight k :=
      L.prefixWeight_mono (le_of_lt hk)
    linarith

private theorem greedySeq_val_ge {n : ℕ} (hn : 0 < n) (L : LinearCompactor n) (Δ : ℝ) :
    ∀ r : ℕ, min r (n - 1) ≤ (greedySeq hn L Δ r).val
  | 0 => Nat.zero_le _
  | r + 1 => by
    have ih := greedySeq_val_ge hn L Δ r
    by_cases h : (greedySeq hn L Δ r).val + 1 < n
    · have hgt : (greedySeq hn L Δ r).val < (greedySeq hn L Δ (r + 1)).val :=
        Fin.lt_def.1 (greedyStep_gt L Δ h)
      omega
    · have hge : n - 1 ≤ (greedySeq hn L Δ r).val := by omega
      have hle : (greedySeq hn L Δ r).val ≤ (greedySeq hn L Δ (r + 1)).val :=
        Fin.le_def.1 (greedyStep_le L Δ _)
      omega

/-- Greedy knot selection constructs a valid endpoint-retaining compaction of size `m` from
size `2 * m` (`2 ∣ m`, `2 ≤ m`) with supremum error at most `2 * L.totalWeight / m`. -/
theorem exists_compaction_supError_le {m : ℕ} (L : LinearCompactor (2 * m))
    (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (htot : L.totalWeight ≤ (m : ℝ) / 2 * Δ) :
    ∃ L'' : LinearCompactor m,
      IsValidCompaction L L'' ∧ RetainsEndpoints L L'' ∧ compactionSupError L L'' ≤ Δ := by
  classical
  have hn : 0 < 2 * m := by omega
  have hex : ∃ r : ℕ, (greedySeq hn L Δ r).val = 2 * m - 1 := by
    refine ⟨2 * m - 1, ?_⟩
    have hge := greedySeq_val_ge hn L Δ (2 * m - 1)
    have hlt := (greedySeq hn L Δ (2 * m - 1)).isLt
    omega
  let R : ℕ := Nat.find hex
  have hR_end : (greedySeq hn L Δ R).val = 2 * m - 1 := Nat.find_spec hex
  have hR_min : ∀ r < R, (greedySeq hn L Δ r).val + 1 < 2 * m := by
    intro r hr
    have hne : (greedySeq hn L Δ r).val ≠ 2 * m - 1 := Nat.find_min hex hr
    have hlt := (greedySeq hn L Δ r).isLt
    omega
  -- `greedySeq` is strictly increasing on `{0, ..., R}`.
  have hstrict : ∀ a b, a < b → b ≤ R → greedySeq hn L Δ a < greedySeq hn L Δ b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep : greedySeq hn L Δ b < greedySeq hn L Δ (b + 1) :=
        greedyStep_gt L Δ (hR_min b (by omega))
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hab) with hlt | rfl
      · exact (ih hlt (by omega)).trans hstep
      · exact hstep
  have hmono : ∀ a b, a ≤ b → b ≤ R → greedySeq hn L Δ a ≤ greedySeq hn L Δ b := by
    intro a b hab hb
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hstrict a b hlt hb)
    · exact le_rfl
  -- Bound `R + 1 ≤ m` by summing two-step jumps `Δ < prefixWeight(g(2s+2)) - prefixWeight(g(2s))`.
  have hR_le : R + 1 ≤ m := by
    obtain ⟨p, rfl⟩ := hm_even
    by_cases hq : R / 2 = 0
    · omega
    · have hsum_lt : ((R / 2 : ℕ) : ℝ) * Δ <
          ∑ s ∈ Finset.range (R / 2),
            (L.prefixWeight (greedySeq hn L Δ (2 * s + 2)) -
              L.prefixWeight (greedySeq hn L Δ (2 * s))) := by
        have hne : (Finset.range (R / 2)).Nonempty := Finset.nonempty_range_iff.2 hq
        have hlt := Finset.sum_lt_sum_of_nonempty hne (f := fun _ : ℕ => Δ)
          (g := fun s => L.prefixWeight (greedySeq hn L Δ (2 * s + 2)) -
            L.prefixWeight (greedySeq hn L Δ (2 * s))) (fun s hs => by
            have hs_lt : s < R / 2 := Finset.mem_range.1 hs
            have hi : (greedySeq hn L Δ (2 * s)).val + 1 < 2 * (2 * p) := hR_min (2 * s) (by omega)
            have hk : greedyStep L Δ (greedySeq hn L Δ (2 * s)) <
                greedySeq hn L Δ (2 * s + 2) := by
              change greedySeq hn L Δ (2 * s + 1) < greedySeq hn L Δ (2 * s + 2)
              exact hstrict (2 * s + 1) (2 * s + 2) (by omega) (by omega)
            exact greedyStep_two_step_jump L Δ hi hk)
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
      -- Telescope the sum of two-step differences.
      have hteles : ∀ k : ℕ, ∑ s ∈ Finset.range k,
          (L.prefixWeight (greedySeq hn L Δ (2 * s + 2)) -
            L.prefixWeight (greedySeq hn L Δ (2 * s))) =
          L.prefixWeight (greedySeq hn L Δ (2 * k)) - L.prefixWeight (greedySeq hn L Δ 0) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h2]
          ring
      rw [hteles (R / 2)] at hsum_lt
      have hpw_le : L.prefixWeight (greedySeq hn L Δ (2 * (R / 2))) -
          L.prefixWeight (greedySeq hn L Δ 0) ≤ L.totalWeight := by
        have h1 := L.prefixWeight_le_totalWeight (greedySeq hn L Δ (2 * (R / 2)))
        have h0 := L.prefixWeight_nonneg (greedySeq hn L Δ 0)
        linarith
      have hlt_tot : ((R / 2 : ℕ) : ℝ) * Δ < ((2 * p : ℕ) : ℝ) / 2 * Δ :=
        lt_of_lt_of_le (hsum_lt.trans_le hpw_le) htot
      have hlt_p : ((R / 2 : ℕ) : ℝ) < (p : ℝ) := by
        have hdiv : ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) := by push_cast; ring
        rw [hdiv] at hlt_tot
        exact lt_of_mul_lt_mul_right hlt_tot (le_of_lt hΔ)
      have hnat : R / 2 < p := by exact_mod_cast hlt_p
      omega
  -- Form the Finset `G` of greedy knots and pad it to cardinality `m`.
  let G : Finset (Fin (2 * m)) := (Finset.range (R + 1)).image (greedySeq hn L Δ)
  have hG_card : G.card = R + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (R + 1)
    · intro a ha b hb hab
      have ha' : a ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb' : b ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (hstrict a b hlt hb'))
      · rfl
      · exact absurd hab.symm (ne_of_lt (hstrict b a hgt ha'))
  have hG_le : G.card ≤ m := by rw [hG_card]; exact hR_le
  have hrem_card : m - G.card ≤ (Finset.univ \ G).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrem_card
  let S : Finset (Fin (2 * m)) := G ∪ E
  have hdisj : Disjoint G E :=
    Disjoint.mono_right hE_sub Finset.disjoint_sdiff
  have hScard : S.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hE_card]
    omega
  have h0S : (⟨0, hn⟩ : Fin (2 * m)) ∈ S :=
    Finset.mem_union_left E (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)
  have hlastS : (⟨2 * m - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (2 * m)) ∈ S :=
    Finset.mem_union_left E (Finset.mem_image.2
      ⟨R, Finset.mem_range.2 (by omega), Fin.ext hR_end⟩)
  let ι : Fin m ↪o Fin (2 * m) := S.orderEmbOfFin hScard
  have hrange : ∀ i : Fin (2 * m), i ∈ S ↔ ∃ j : Fin m, ι j = i := by
    intro i
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hScard]
    exact Iff.rfl
  have hm0 : 0 < m := by omega
  have hι0 : ι ⟨0, hm0⟩ = ⟨0, hn⟩ := by
    obtain ⟨j0, hj0⟩ := (hrange ⟨0, hn⟩).1 h0S
    have h0le : (⟨0, hm0⟩ : Fin m) ≤ j0 := Fin.le_def.2 (Nat.zero_le j0.val)
    have hle0 := ι.monotone h0le
    rw [hj0] at hle0
    exact Fin.ext (Nat.le_zero.mp (Fin.le_def.1 hle0))
  have hιlast : ι ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ =
      ⟨2 * m - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    obtain ⟨jL, hjL⟩ := (hrange ⟨2 * m - 1, Nat.sub_lt hn Nat.one_pos⟩).1 hlastS
    have hjLlt := jL.isLt
    have hjLle : jL ≤ (⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ : Fin m) :=
      Fin.le_def.2 (by dsimp; omega)
    have hleL := ι.monotone hjLle
    rw [hjL] at hleL
    have hv1 : 2 * m - 1 ≤ (ι ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩).val := Fin.le_def.1 hleL
    have hv2 := (ι ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩).isLt
    exact Fin.ext (by dsimp; omega)
  let L'' : LinearCompactor m := L.restrict ι
  have hvalid : IsValidCompaction L L'' :=
    L.restrict_isValidCompaction ι (fun _ _ => hιlast) (fun h => by omega)
  have hend : RetainsEndpoints L L'' :=
    L.restrict_retainsEndpoints ι (fun _ _ => hι0) (fun _ _ => hιlast)
  refine ⟨L'', hvalid, hend, ?_⟩
  obtain ⟨iMax, hiMax⟩ := compactionSupError_eq_max_endpoints (by omega) hm2 hvalid hend
  rw [hiMax]
  rcases displaced_weight_repaired (by omega) hm2 hvalid hend iMax with
    hzero | ⟨a, b, hrun, haj, hjb, _⟩
  · rw [hzero, abs_zero]
    exact le_of_lt hΔ
  · have haS : a ∈ S := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hrun.left_mem).2
      exact (hrange a).2 ⟨k, L.pos_strictMono.injective (by rwa [← restrict_pos])⟩
    have hbS : b ∈ S := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hrun.right_mem).2
      exact (hrange b).2 ⟨k, L.pos_strictMono.injective (by rwa [← restrict_pos])⟩
    have hnoS : ∀ j : Fin (2 * m), a < j → j < b → j ∉ S := by
      intro j h1 h2 hjS
      obtain ⟨k, hk⟩ := (hrange j).1 hjS
      exact hrun.not_mem h1 h2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨k, by rw [restrict_pos, hk]⟩⟩)
    let T := (Finset.range (R + 1)).filter (fun r => greedySeq hn L Δ r ≤ a)
    have h0T : 0 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      Fin.le_def.2 (Nat.zero_le _)⟩
    set r := T.max' ⟨0, h0T⟩
    have hr_le_R : r ≤ R :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem T _)).1)
    have hgr_le_a : greedySeq hn L Δ r ≤ a := (Finset.mem_filter.1 (Finset.max'_mem T _)).2
    have hr_lt_R : r < R := by
      by_contra hge
      have hreq : r = R := by omega
      rw [hreq] at hgr_le_a
      have h1 : 2 * m - 1 ≤ a.val := by rw [← hR_end]; exact Fin.le_def.1 hgr_le_a
      have h2 : a.val < b.val := Fin.lt_def.1 hrun.lt
      have h3 := b.isLt
      omega
    have ha_lt_gr1 : a < greedySeq hn L Δ (r + 1) := by
      by_contra hle
      have hmem : r + 1 ∈ T :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), not_lt.mp hle⟩
      have hmax := Finset.le_max' T (r + 1) hmem
      omega
    have hb_le_gr1 : b ≤ greedySeq hn L Δ (r + 1) := by
      by_contra hgt
      have hmemG : greedySeq hn L Δ (r + 1) ∈ S :=
        Finset.mem_union_left E (Finset.mem_image.2 ⟨r + 1, Finset.mem_range.2 (by omega), rfl⟩)
      exact hnoS (greedySeq hn L Δ (r + 1)) ha_lt_gr1 (not_le.mp hgt) hmemG
    have hgr_step_ne : greedyStep L Δ (greedySeq hn L Δ r) ≠
        ⟨(greedySeq hn L Δ r).val + 1, hR_min r hr_lt_R⟩ := by
      intro heq
      have h1 : (greedySeq hn L Δ r).val ≤ a.val := Fin.le_def.1 hgr_le_a
      have h2 : a.val < iMax.val := Fin.lt_def.1 haj
      have h3 : iMax.val < b.val := Fin.lt_def.1 hjb
      have h4 : b.val ≤ (greedySeq hn L Δ (r + 1)).val := Fin.le_def.1 hb_le_gr1
      have h5 : (greedySeq hn L Δ (r + 1)).val = (greedySeq hn L Δ r).val + 1 := by
        change (greedyStep L Δ (greedySeq hn L Δ r)).val = _
        rw [heq]
      omega
    have hjump_le : L.prefixWeight (greedySeq hn L Δ (r + 1)) -
        L.prefixWeight (greedySeq hn L Δ r) ≤ Δ := by
      rcases greedyStep_step_or_jump L Δ (hR_min r hr_lt_R) with h1 | h2
      · exact absurd h1 hgr_step_ne
      · exact h2
    obtain ⟨ka, hka⟩ := (hrange a).1 haS
    obtain ⟨kb, hkb⟩ := (hrange b).1 hbS
    have hka_lt_kb : ka < kb := ι.lt_iff_lt.1 (by rw [hka, hkb]; exact hrun.lt)
    have hka_succ : ka.val + 1 < m := by
      have : ka.val < kb.val := Fin.lt_def.1 hka_lt_kb
      have := kb.isLt
      omega
    have hkb_eq : kb = ⟨ka.val + 1, hka_succ⟩ := by
      by_contra hne
      have hlt' : (⟨ka.val + 1, hka_succ⟩ : Fin m) < kb := by
        have h1 : ka.val + 1 ≤ kb.val := Nat.succ_le_of_lt (Fin.lt_def.1 hka_lt_kb)
        have h2 : ka.val + 1 ≠ kb.val := fun heq => hne (Fin.ext heq.symm)
        exact Fin.lt_def.2 (by dsimp; omega)
      have hmid_gt : a < ι ⟨ka.val + 1, hka_succ⟩ := by
        rw [← hka]; exact ι.strictMono (Fin.lt_def.2 (Nat.lt_succ_self ka.val))
      have hmid_lt : ι ⟨ka.val + 1, hka_succ⟩ < b := by
        rw [← hkb]; exact ι.strictMono hlt'
      exact hnoS (ι ⟨ka.val + 1, hka_succ⟩) hmid_gt hmid_lt ((hrange _).2 ⟨_, rfl⟩)
    have hbound := displaced_weight_repaired_point hvalid hka_succ
      (by rw [restrict_pos, hka]) (by rw [restrict_pos, ← hkb_eq, hkb]) haj hjb
    have hrun_eq : L.runWeight a b + L.weight b = L.prefixWeight b - L.prefixWeight a :=
      L.runWeight_add_weight_eq_prefixWeight_sub hrun.lt
    have hpw_ab : L.prefixWeight b - L.prefixWeight a ≤
        L.prefixWeight (greedySeq hn L Δ (r + 1)) - L.prefixWeight (greedySeq hn L Δ r) := by
      have h1 := L.prefixWeight_mono hgr_le_a
      have h2 := L.prefixWeight_mono hb_le_gr1
      linarith
    linarith

/-- **Theorem `thm:single-linear-compaction`** (`main.tex:372-397`):
during the `(c + 1)`-th compaction of a linear compactor of capacity `tk` (`4 ∣ tk`, `4 ≤ tk`)
whose total weight is at most `(c + 2) * (tk / 2) * 2^{H - t}`, any `ℓ_∞`-optimal compaction
`L'` to size `tk / 2` introduces supremum error at most `(c + 2) * 2^{H - t + 1}`. -/
theorem single_linear_compaction_error {m : ℕ} (L : LinearCompactor (2 * m))
    (L' : LinearCompactor m) (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) (c H t : ℕ)
    (htot : L.totalWeight ≤ ((c + 2 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t))
    (hopt : IsOptimalCompaction L L') :
    compactionSupError L L' ≤ ((c + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t + 1) := by
  set Δ : ℝ := ((c + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (H - t + 1)
  have hΔ : 0 < Δ := by positivity
  have htot' : L.totalWeight ≤ (m : ℝ) / 2 * Δ := by
    have heq : (m : ℝ) / 2 * Δ = ((c + 2 : ℕ) : ℝ) * (m : ℝ) * (2 : ℝ) ^ (H - t) := by
      simp only [Δ, pow_succ]
      ring
    linarith
  obtain ⟨L'', hvalid'', hend'', herr''⟩ := exists_compaction_supError_le L hm_even hm2 hΔ htot'
  exact (hopt.le L'' hvalid'' hend'').trans herr''

/-- General-weight version of Theorem `thm:single-linear-compaction` for arbitrary base item
weight `w₀ > 0`. -/
theorem single_linear_compaction_error_weight {m : ℕ} (L : LinearCompactor (2 * m))
    (L' : LinearCompactor m) (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) (c : ℕ) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (htot : L.totalWeight ≤ ((c + 2 : ℕ) : ℝ) * (m : ℝ) * w₀)
    (hopt : IsOptimalCompaction L L') :
    compactionSupError L L' ≤ ((c + 2 : ℕ) : ℝ) * (2 * w₀) := by
  set Δ : ℝ := ((c + 2 : ℕ) : ℝ) * (2 * w₀)
  have hΔ : 0 < Δ := by positivity
  have htot' : L.totalWeight ≤ (m : ℝ) / 2 * Δ := by
    have heq : (m : ℝ) / 2 * Δ = ((c + 2 : ℕ) : ℝ) * (m : ℝ) * w₀ := by
      simp only [Δ]
      ring
    linarith
  obtain ⟨L'', hvalid'', hend'', herr''⟩ := exists_compaction_supError_le L hm_even hm2 hΔ htot'
  exact (hopt.le L'' hvalid'' hend'').trans herr''

end LinearCompactor

/-! ### Dynamic Linear Compactor and Multi-Compaction Analysis (`main.tex:419-428`) -/

/-- Dynamic state of a linear compactor with capacity `2 * m` (`m = tk / 2`, `2 ∣ m`, `2 ≤ m`)
receiving items of fixed weight `w₀`: holds either no compacted table yet (`none`) plus a buffer
of `< 2 * m` items, or a compacted `LinearCompactor m` plus a buffer of `< m` items. -/
structure DynLinearCompactor (m : ℕ) where
  /-- Compacted piecewise-linear table after at least one compaction (`none` before the first). -/
  table : Option (LinearCompactor m)
  /-- Uncompacted buffer of newly arrived items of weight `w₀`. -/
  buf : List ℝ
  /-- Number of compactions completed so far. -/
  compactions : ℕ

namespace DynLinearCompactor

/-- Initial empty dynamic linear compactor. -/
def empty (m : ℕ) : DynLinearCompactor m :=
  ⟨none, [], 0⟩

/-- Number of machine words stored by the dynamic linear compactor (each compacted `(pos, weight)`
pair counts as 2 words, and each buffered item counts as 1 word, matching `main.tex:442`). -/
def wordCount {m : ℕ} (D : DynLinearCompactor m) : ℕ :=
  (if D.table.isSome then 2 * m else 0) + D.buf.length

/-- Approximate rank query `f_D(q)` answered by the dynamic linear compactor. -/
noncomputable def query {m : ℕ} (D : DynLinearCompactor m) (w₀ : ℝ) (q : ℝ) : ℝ := by
  classical
  exact (match D.table with | none => 0 | some lc => lc.rankFn q) +
    ((D.buf.filter (fun x => decide (x ≤ q))).length : ℝ) * w₀

/-- Exact step-rank of a list of items of uniform weight `w₀`. -/
noncomputable def listStepRank (xs : List ℝ) (w₀ : ℝ) (q : ℝ) : ℝ := by
  classical
  exact ((xs.filter (fun x => decide (x ≤ q))).length : ℝ) * w₀

/-- Auxiliary: `cast`-transporting a `LinearCompactor` along an equality of sizes preserves
`rankFn`, `stepRank`, `totalWeight`, `weight 0`, and `Set.range pos`. -/
private theorem lc_cast_rankFn {a b : ℕ} (h : a = b) (L : LinearCompactor a) (q : ℝ) :
    (h ▸ L).rankFn q = L.rankFn q := by
  subst h; rfl

private theorem lc_cast_stepRank {a b : ℕ} (h : a = b) (L : LinearCompactor a) (q : ℝ) :
    (h ▸ L).stepRank q = L.stepRank q := by
  subst h; rfl

private theorem lc_cast_totalWeight {a b : ℕ} (h : a = b) (L : LinearCompactor a) :
    (h ▸ L).totalWeight = L.totalWeight := by
  subst h; rfl

private theorem lc_cast_range {a b : ℕ} (h : a = b) (L : LinearCompactor a) :
    Set.range (h ▸ L).pos = Set.range L.pos := by
  subst h; rfl

private theorem lc_cast_weight_zero {a b : ℕ} (h : a = b) (L : LinearCompactor a)
    (ha : 0 < a) (hb : 0 < b) : (h ▸ L).weight ⟨0, hb⟩ = L.weight ⟨0, ha⟩ := by
  subst h; rfl

private theorem lc_cast_weight_eq_const {a b : ℕ} (h : a = b) (L : LinearCompactor a) {c : ℝ}
    (hw : ∀ i : Fin a, L.weight i = c) (i : Fin b) : (h ▸ L).weight i = c := by
  subst h; exact hw i

/-- Compact a full buffer (merging into `table` if present, then running `optimalCompact`). -/
noncomputable def compactFull {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (D : DynLinearCompactor m) : DynLinearCompactor m := by
  classical
  exact match D.table with
  | none =>
    if h : D.buf.length = 2 * m ∧ D.buf.Nodup then
      let L0 : LinearCompactor (2 * m) := h.1 ▸ LinearCompactor.fromUniformPoints D.buf h.2 w₀ hw₀
      ⟨some (L0.optimalCompact m hm2 (by omega)), [], D.compactions + 1⟩
    else D
  | some lc =>
    if h : D.buf.length = m ∧ D.buf.Nodup ∧
        Disjoint (Set.range lc.pos) {x : ℝ | x ∈ D.buf} then
      let Lbuf : LinearCompactor m := h.1 ▸ LinearCompactor.fromUniformPoints D.buf h.2.1 w₀ hw₀
      have hdisj : Disjoint (Set.range lc.pos) (Set.range Lbuf.pos) := by
        have hrg : Set.range Lbuf.pos = {x : ℝ | x ∈ D.buf} := by
          rw [lc_cast_range h.1, LinearCompactor.fromUniformPoints_range]
        rw [hrg]
        exact h.2.2
      let Lmerged : LinearCompactor (2 * m) :=
        (by omega : m + m = 2 * m) ▸ LinearCompactor.merge lc Lbuf hdisj
      ⟨some (Lmerged.optimalCompact m hm2 (by omega)), [], D.compactions + 1⟩
    else D

/-- Insert one item `x` of weight `w₀` into the dynamic linear compactor, compacting immediately
when the buffer fills capacity `2 * m` (first compaction) or `m` (subsequent compactions). -/
noncomputable def pushItem {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (D : DynLinearCompactor m) (x : ℝ) : DynLinearCompactor m :=
  let D1 : DynLinearCompactor m := ⟨D.table, x :: D.buf, D.compactions⟩
  match D1.table with
  | none => if D1.buf.length = 2 * m then compactFull hm2 w₀ hw₀ D1 else D1
  | some _ => if D1.buf.length = m then compactFull hm2 w₀ hw₀ D1 else D1

/-- Process a list of incoming items of weight `w₀` in stream order. -/
noncomputable def pushList {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (D : DynLinearCompactor m) (xs : List ℝ) : DynLinearCompactor m :=
  xs.foldl (pushItem hm2 w₀ hw₀) D

/-- Invariant maintained by `DynLinearCompactor m` after ingesting a duplicate-free list `seen`
of items of weight `w₀ > 0`. -/
def Inv {m : ℕ} (w₀ : ℝ) (D : DynLinearCompactor m) (seen : List ℝ) : Prop :=
  seen.Nodup ∧
  D.buf.Nodup ∧
  (∀ x ∈ D.buf, x ∈ seen) ∧
  (match D.table with
    | none =>
      D.compactions = 0 ∧
      D.buf.length < 2 * m ∧
      D.buf.length = seen.length ∧
      (∀ q : ℝ, D.query w₀ q = listStepRank seen w₀ q)
    | some lc =>
      1 ≤ D.compactions ∧
      D.buf.length < m ∧
      (∀ x ∈ Set.range lc.pos, x ∈ seen) ∧
      Disjoint (Set.range lc.pos) {x : ℝ | x ∈ D.buf} ∧
      lc.totalWeight = ((D.compactions + 1 : ℕ) : ℝ) * (m : ℝ) * w₀ ∧
      (∀ hm0 : 0 < m, lc.weight ⟨0, hm0⟩ = w₀) ∧
      (D.compactions + 1) * m + D.buf.length = seen.length ∧
      (∀ q : ℝ, |D.query w₀ q - listStepRank seen w₀ q| ≤
        ∑ c ∈ Finset.range D.compactions, ((c + 3 : ℕ) : ℝ) * (2 * w₀)))

/-- Empty dynamic linear compactor satisfies `Inv` on the empty stream. -/
theorem empty_inv {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) : Inv w₀ (empty m) [] := by
  unfold Inv empty
  refine ⟨List.nodup_nil, List.nodup_nil, fun _ h => h, rfl, by dsimp; omega, rfl, fun q => ?_⟩
  simp [query, listStepRank]

/-- Under `Inv`, the word count of `D` never exceeds `4 * m = 2 * tk` (`main.tex:442`). -/
theorem wordCount_le_of_inv {m : ℕ} {w₀ : ℝ} {D : DynLinearCompactor m} {seen : List ℝ}
    (hinv : Inv w₀ D seen) : D.wordCount ≤ 4 * m := by
  unfold wordCount
  unfold Inv at hinv
  rcases htab : D.table with _ | lc
  · rw [htab] at hinv
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hbuf := hinv.2.2.2.2.1
    omega
  · rw [htab] at hinv
    simp only [Option.isSome_some, ↓reduceIte]
    have hbuf := hinv.2.2.2.2.1
    omega

theorem listStepRank_nil (w₀ q : ℝ) : listStepRank [] w₀ q = 0 := by
  classical
  simp [listStepRank]

theorem listStepRank_singleton (x w₀ q : ℝ) :
    listStepRank [x] w₀ q = (if x ≤ q then 1 else 0) * w₀ := by
  classical
  unfold listStepRank
  by_cases h : x ≤ q <;> simp [h]

theorem listStepRank_append (xs ys : List ℝ) (w₀ q : ℝ) :
    listStepRank (xs ++ ys) w₀ q = listStepRank xs w₀ q + listStepRank ys w₀ q := by
  classical
  unfold listStepRank
  rw [List.filter_append, List.length_append, Nat.cast_add, add_mul]

theorem listStepRank_cons (x : ℝ) (xs : List ℝ) (w₀ q : ℝ) :
    listStepRank (x :: xs) w₀ q = listStepRank [x] w₀ q + listStepRank xs w₀ q := by
  simpa using listStepRank_append [x] xs w₀ q

theorem pushList_nil {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (D : DynLinearCompactor m) :
    pushList hm2 w₀ hw₀ D [] = D := by
  unfold pushList
  exact (rfl : D = D)

theorem pushList_append {m : ℕ} (hm2 : 2 ≤ m) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (D : DynLinearCompactor m) (xs ys : List ℝ) :
    pushList hm2 w₀ hw₀ D (xs ++ ys) = pushList hm2 w₀ hw₀ (pushList hm2 w₀ hw₀ D xs) ys := by
  unfold pushList
  exact List.foldl_append (b := D)

/-- Step preservation of `Inv` on inserting a fresh item `x ∉ seen`. -/
theorem pushItem_inv {m : ℕ} (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {D : DynLinearCompactor m} {seen : List ℝ} (hinv : Inv w₀ D seen)
    {x : ℝ} (hx : x ∉ seen) :
    Inv w₀ (pushItem hm2 w₀ (le_of_lt hw₀) D x) (seen ++ [x]) := by
  classical
  unfold Inv at hinv ⊢
  have hseen_nd : (seen ++ [x]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hinv.1, List.nodup_singleton x, fun y hy z hz heq => by
      simp only [List.mem_singleton] at hz
      subst hz heq
      exact hx hy⟩
  have hx_buf : x ∉ D.buf := fun h => hx (hinv.2.2.1 x h)
  have hbuf1_nd : (x :: D.buf).Nodup := List.nodup_cons.2 ⟨hx_buf, hinv.2.1⟩
  have hbuf1_sub : ∀ y ∈ x :: D.buf, y ∈ seen ++ [x] := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (hinv.2.2.1 y hy')
  rcases htab : D.table with _ | lc
  · rw [htab] at hinv
    obtain ⟨_, _, _, hc0, hblt, hblen, hqeq⟩ := hinv
    unfold pushItem
    simp only [htab]
    by_cases hfull : (x :: D.buf).length = 2 * m
    · simp only [hfull, ↓reduceIte, compactFull, hbuf1_nd, and_self, ↓reduceDIte]
      set L0 : LinearCompactor (2 * m) :=
        hfull ▸ LinearCompactor.fromUniformPoints (x :: D.buf) hbuf1_nd w₀ (le_of_lt hw₀)
      set lc' : LinearCompactor m := L0.optimalCompact m hm2 (by omega)
      have hopt : LinearCompactor.IsOptimalCompaction L0 lc' :=
        L0.optimalCompact_isOptimal m hm2 (by omega)
      have hL0_tot : L0.totalWeight = ((0 + 2 : ℕ) : ℝ) * (m : ℝ) * w₀ := by
        rw [lc_cast_totalWeight, LinearCompactor.fromUniformPoints_totalWeight, hfull]
        push_cast
        ring
      have hL0_range : Set.range L0.pos = {y : ℝ | y ∈ x :: D.buf} := by
        rw [lc_cast_range, LinearCompactor.fromUniformPoints_range]
      have hL0_err : LinearCompactor.compactionSupError L0 lc' ≤
          ((0 + 2 : ℕ) : ℝ) * (2 * w₀) :=
        LinearCompactor.single_linear_compaction_error_weight L0 lc' hm_even hm2 0 hw₀
          (le_of_eq hL0_tot) hopt
      have hbuf_eq : ∀ q : ℝ, listStepRank (x :: D.buf) w₀ q = listStepRank (seen ++ [x]) w₀ q := by
        intro q
        rw [listStepRank_cons, listStepRank_append]
        have hqD := hqeq q
        simp only [query, htab, zero_add] at hqD
        change listStepRank [x] w₀ q + listStepRank D.buf w₀ q = _
        have hDbuf : listStepRank D.buf w₀ q = listStepRank seen w₀ q := hqD
        linarith
      refine ⟨hseen_nd, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), ?_⟩
      refine ⟨by omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hy0 : y ∈ Set.range L0.pos := hopt.valid.range_subset hy
        rw [hL0_range] at hy0
        exact hbuf1_sub y hy0
      · simp
      · rw [hopt.valid.totalWeight_eq, hL0_tot, hc0]
      · intro hm0
        obtain ⟨ι, hιeq⟩ := LinearCompactor.exists_orderEmbedding_of_isValidCompaction hopt.valid
        have hι0 : ι ⟨0, hm0⟩ = ⟨0, by omega⟩ := by
          have h0 := hopt.retains.first_eq (by omega) hm0
          rw [hιeq, LinearCompactor.restrict_pos] at h0
          exact L0.pos_strictMono.injective h0
        rw [hιeq, LinearCompactor.restrict_weight_zero L0 ι (by omega) hm0 hι0,
          lc_cast_weight_zero hfull _ (by omega) (by omega),
          LinearCompactor.fromUniformPoints_weight]
      · simp only [hc0, List.length_nil, add_zero, List.length_append, List.length_singleton]
        simp only [List.length_cons] at hfull
        omega
      · intro q
        rw [hc0]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, query, List.filter_nil,
          List.length_nil, Nat.cast_zero, zero_mul, add_zero]
        have h1 : |lc'.rankFn q - L0.rankFn q| ≤ ((0 + 2 : ℕ) : ℝ) * (2 * w₀) := by
          rw [abs_sub_comm]
          exact (LinearCompactor.abs_rankFn_sub_le_compactionSupError q).trans hL0_err
        have h2 : |L0.rankFn q - listStepRank (seen ++ [x]) w₀ q| ≤ w₀ := by
          rw [← hbuf_eq q, lc_cast_rankFn]
          have hstep : (LinearCompactor.fromUniformPoints (x :: D.buf) hbuf1_nd w₀
              (le_of_lt hw₀)).stepRank q = listStepRank (x :: D.buf) w₀ q :=
            LinearCompactor.fromUniformPoints_stepRank (x :: D.buf) hbuf1_nd w₀ (le_of_lt hw₀) q
          have hmem := LinearCompactor.rankFn_sub_stepRank_mem_Icc
            (LinearCompactor.fromUniformPoints (x :: D.buf) hbuf1_nd w₀ (le_of_lt hw₀))
            (le_of_lt hw₀) (LinearCompactor.fromUniformPoints_weight _ _ _ _) q
          rw [hstep] at hmem
          rw [abs_le]
          constructor <;> linarith
        have htri := abs_sub_le (lc'.rankFn q) (L0.rankFn q) (listStepRank (seen ++ [x]) w₀ q)
        push_cast at h1 ⊢
        linarith
    · simp only [hfull, ↓reduceIte]
      refine ⟨hseen_nd, hbuf1_nd, hbuf1_sub, hc0, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hfull ⊢; omega
      · simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · intro q
        simp only [query, zero_add]
        have hqD := hqeq q
        simp only [query, htab, zero_add] at hqD
        change listStepRank (x :: D.buf) w₀ q = listStepRank (seen ++ [x]) w₀ q
        rw [listStepRank_cons, listStepRank_append]
        have hDbuf : listStepRank D.buf w₀ q = listStepRank seen w₀ q := hqD
        linarith
  · rw [htab] at hinv
    obtain ⟨_, _, _, hc1, hblt, hlc_sub, hlc_disj, hlc_tot, hlc_w0, hlen_eq, herr_prev⟩ := hinv
    have hdisj1 : Disjoint (Set.range lc.pos) {y : ℝ | y ∈ x :: D.buf} := by
      rw [Set.disjoint_left]
      intro y hylc hyb
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hyb
      rcases hyb with rfl | hyb'
      · exact hx (hlc_sub y hylc)
      · exact Set.disjoint_left.1 hlc_disj hylc hyb'
    unfold pushItem
    simp only [htab]
    by_cases hfull : (x :: D.buf).length = m
    · simp only [hfull, ↓reduceIte, compactFull, hbuf1_nd, hdisj1, and_self, ↓reduceDIte]
      set Lbuf : LinearCompactor m :=
        hfull ▸ LinearCompactor.fromUniformPoints (x :: D.buf) hbuf1_nd w₀ (le_of_lt hw₀)
      have hLbuf_range : Set.range Lbuf.pos = {y : ℝ | y ∈ x :: D.buf} := by
        rw [lc_cast_range, LinearCompactor.fromUniformPoints_range]
      have hdisj_L : Disjoint (Set.range lc.pos) (Set.range Lbuf.pos) := by
        rw [hLbuf_range]; exact hdisj1
      set Lmerged : LinearCompactor (2 * m) :=
        (by omega : m + m = 2 * m) ▸ LinearCompactor.merge lc Lbuf hdisj_L
      set lc' : LinearCompactor m := Lmerged.optimalCompact m hm2 (by omega)
      have hopt : LinearCompactor.IsOptimalCompaction Lmerged lc' :=
        Lmerged.optimalCompact_isOptimal m hm2 (by omega)
      have hLmerged_tot : Lmerged.totalWeight =
          ((D.compactions + 2 : ℕ) : ℝ) * (m : ℝ) * w₀ := by
        rw [lc_cast_totalWeight, LinearCompactor.merge_totalWeight, hlc_tot,
          lc_cast_totalWeight, LinearCompactor.fromUniformPoints_totalWeight, hfull]
        push_cast
        ring
      have hLmerged_err : LinearCompactor.compactionSupError Lmerged lc' ≤
          ((D.compactions + 2 : ℕ) : ℝ) * (2 * w₀) :=
        LinearCompactor.single_linear_compaction_error_weight Lmerged lc' hm_even hm2
          D.compactions hw₀ (le_of_eq hLmerged_tot) hopt
      refine ⟨hseen_nd, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), ?_⟩
      refine ⟨by omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hyM : y ∈ Set.range Lmerged.pos := hopt.valid.range_subset hy
        rw [lc_cast_range, LinearCompactor.merge_range, hLbuf_range] at hyM
        rcases hyM with hylc | hyb
        · exact List.mem_append_left _ (hlc_sub y hylc)
        · exact hbuf1_sub y hyb
      · simp
      · rw [hopt.valid.totalWeight_eq, hLmerged_tot]
      · intro hm0
        obtain ⟨ι, hιeq⟩ := LinearCompactor.exists_orderEmbedding_of_isValidCompaction hopt.valid
        have hι0 : ι ⟨0, hm0⟩ = ⟨0, by omega⟩ := by
          have h0 := hopt.retains.first_eq (by omega) hm0
          rw [hιeq, LinearCompactor.restrict_pos] at h0
          exact Lmerged.pos_strictMono.injective h0
        rw [hιeq, LinearCompactor.restrict_weight_zero Lmerged ι (by omega) hm0 hι0,
          lc_cast_weight_zero (by omega : m + m = 2 * m) _ (by omega) (by omega)]
        refine LinearCompactor.merge_weight_zero lc Lbuf hdisj_L hm0 hm0 (hlc_w0 hm0) ?_
        rw [lc_cast_weight_zero hfull _ (by omega) hm0, LinearCompactor.fromUniformPoints_weight]
      · simp only [List.length_append, List.length_cons, List.length_nil, add_zero]
        simp only [List.length_cons] at hfull
        have hmul : (D.compactions + 1 + 1) * m = (D.compactions + 1) * m + m := by ring
        omega
      · intro q
        simp only [query, List.filter_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ]
        have h1 : |lc'.rankFn q - Lmerged.rankFn q| ≤
            ((D.compactions + 2 : ℕ) : ℝ) * (2 * w₀) := by
          rw [abs_sub_comm]
          exact (LinearCompactor.abs_rankFn_sub_le_compactionSupError q).trans hLmerged_err
        have hLbuf_w : ∀ i : Fin m, Lbuf.weight i = w₀ :=
          lc_cast_weight_eq_const hfull _ (LinearCompactor.fromUniformPoints_weight _ _ _ _)
        have hLbuf_step : Lbuf.stepRank q = listStepRank (x :: D.buf) w₀ q := by
          rw [lc_cast_stepRank]
          exact LinearCompactor.fromUniformPoints_stepRank (x :: D.buf) hbuf1_nd w₀ (le_of_lt hw₀) q
        have h2 : |Lmerged.rankFn q - (lc.rankFn q + listStepRank (x :: D.buf) w₀ q)| ≤
            2 * w₀ := by
          rw [lc_cast_rankFn, ← hLbuf_step]
          exact LinearCompactor.merge_rankFn_sub_step_le lc Lbuf hdisj_L (le_of_lt hw₀)
            (fun hm0 => le_of_eq (hlc_w0 hm0)) hLbuf_w q
        have h3 : |(lc.rankFn q + listStepRank (x :: D.buf) w₀ q) -
            listStepRank (seen ++ [x]) w₀ q| ≤
            ∑ c ∈ Finset.range D.compactions, ((c + 3 : ℕ) : ℝ) * (2 * w₀) := by
          have hqD := herr_prev q
          simp only [query, htab] at hqD
          have hdiff : (lc.rankFn q + listStepRank (x :: D.buf) w₀ q) -
              listStepRank (seen ++ [x]) w₀ q =
              (lc.rankFn q + listStepRank D.buf w₀ q) - listStepRank seen w₀ q := by
            rw [listStepRank_cons, listStepRank_append]
            ring
          rw [hdiff]
          exact hqD
        have htri1 := abs_sub_le (lc'.rankFn q) (Lmerged.rankFn q)
          (lc.rankFn q + listStepRank (x :: D.buf) w₀ q)
        have htri2 := abs_sub_le (lc'.rankFn q) (lc.rankFn q + listStepRank (x :: D.buf) w₀ q)
          (listStepRank (seen ++ [x]) w₀ q)
        have hstep_sum : ((D.compactions + 2 : ℕ) : ℝ) * (2 * w₀) + 2 * w₀ =
            ((D.compactions + 3 : ℕ) : ℝ) * (2 * w₀) := by
          push_cast; ring
        linarith
    · simp only [hfull, ↓reduceIte]
      refine ⟨hseen_nd, hbuf1_nd, hbuf1_sub, ?_⟩
      refine ⟨hc1, ?_, fun y hy => List.mem_append_left _ (hlc_sub y hy), hdisj1,
        hlc_tot, hlc_w0, ?_, ?_⟩
      · simp only [List.length_cons] at hfull ⊢; omega
      · simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · intro q
        have hqD := herr_prev q
        simp only [query, htab] at hqD ⊢
        have hdiff : (lc.rankFn q + ((List.filter (fun x_1 => decide (x_1 ≤ q))
            (x :: D.buf)).length : ℝ) * w₀) - listStepRank (seen ++ [x]) w₀ q =
            (lc.rankFn q + ((List.filter (fun x_1 => decide (x_1 ≤ q))
            D.buf).length : ℝ) * w₀) - listStepRank seen w₀ q := by
          change (lc.rankFn q + listStepRank (x :: D.buf) w₀ q) - listStepRank (seen ++ [x]) w₀ q =
            (lc.rankFn q + listStepRank D.buf w₀ q) - listStepRank seen w₀ q
          rw [listStepRank_cons, listStepRank_append]
          ring
        rw [hdiff]
        exact hqD

/-- Invariant preservation across an entire duplicate-free stream `xs`. -/
theorem pushList_inv {m : ℕ} (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (xs : List ℝ) (hnd : xs.Nodup) :
    Inv w₀ (pushList hm2 w₀ (le_of_lt hw₀) (empty m) xs) xs := by
  suffices ∀ (ys acc : List ℝ) (D : DynLinearCompactor m),
      (acc ++ ys).Nodup → Inv w₀ D acc →
      Inv w₀ (pushList hm2 w₀ (le_of_lt hw₀) D ys) (acc ++ ys) by
    simpa using this xs [] (empty m) (by simpa using hnd) (empty_inv hm2 w₀)
  intro ys
  induction ys with
  | nil =>
    intro acc D _ hinv
    simpa [pushList] using hinv
  | cons x rest ih =>
    intro acc D hnd' hinv
    have hcons : acc ++ x :: rest = (acc ++ [x]) ++ rest := by simp
    have hx : x ∉ acc := by
      rw [List.nodup_append] at hnd'
      intro hxacc
      exact hnd'.2.2 x hxacc x (List.mem_cons_self) rfl
    have hinv1 := pushItem_inv hm_even hm2 hw₀ hinv hx
    rw [hcons] at hnd' ⊢
    exact ih (acc ++ [x]) _ hnd' hinv1

/-- Pure compaction error sum bound (`main.tex:424-427`):
`∑_{c=0}^{M-1} (c + 2) * (2 * w₀) ≤ 2 * w₀ * (M + 1)²`. -/
theorem pure_compaction_sum_le (M : ℕ) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∑ c ∈ Finset.range M, ((c + 2 : ℕ) : ℝ) * (2 * w₀) ≤
      (2 * w₀) * ((M + 1 : ℕ) : ℝ) ^ 2 := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hstep : (2 * w₀) * ((M + 1 : ℕ) : ℝ) ^ 2 + ((M + 2 : ℕ) : ℝ) * (2 * w₀) ≤
        (2 * w₀) * ((M + 2 : ℕ) : ℝ) ^ 2 := by
      have hpoly : ((M + 1 : ℕ) : ℝ) ^ 2 + ((M + 2 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast
        have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      nlinarith
    linarith

/-- Combined compaction + merge error sum bound:
`∑_{c=0}^{M-1} (c + 3) * (2 * w₀) ≤ 3 * w₀ * (M + 1)²`. -/
theorem combined_compaction_sum_le (M : ℕ) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∑ c ∈ Finset.range M, ((c + 3 : ℕ) : ℝ) * (2 * w₀) ≤
      (3 * w₀) * ((M + 1 : ℕ) : ℝ) ^ 2 := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hpoly : 3 * ((M + 1 : ℕ) : ℝ) ^ 2 + 2 * ((M + 3 : ℕ) : ℝ) ≤
        3 * ((M + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    nlinarith

/-- **Cumulative linear-compactor error bound** (`main.tex:419-428`):
on any duplicate-free input list `xs` of items of weight `w₀ > 0` whose total weight
`xs.length * w₀ ≤ n`, the dynamic linear compactor of capacity `2 * m` (`2 ∣ m`, `2 ≤ m`)
achieves:
1. space `wordCount ≤ 4 * m` (`= 2 * tk`), and
2. uniform rank error `|query - listStepRank| ≤ 12 * n² / ((2 * m)² * w₀)` for all `q : ℝ`. -/
theorem cumulative_error_le {m : ℕ} (hm_even : 2 ∣ m) (hm2 : 2 ≤ m) {w₀ n : ℝ}
    (hw₀ : 0 < w₀) (xs : List ℝ) (hnd : xs.Nodup)
    (hwt : (xs.length : ℝ) * w₀ ≤ n) :
    let D := pushList hm2 w₀ (le_of_lt hw₀) (empty m) xs
    D.wordCount ≤ 4 * m ∧
    ∀ q : ℝ, |D.query w₀ q - listStepRank xs w₀ q| ≤
      12 * n ^ 2 / (((2 * m : ℕ) : ℝ) ^ 2 * w₀) := by
  dsimp only
  set D := pushList hm2 w₀ (le_of_lt hw₀) (empty m) xs
  have hinv : Inv w₀ D xs := pushList_inv hm_even hm2 hw₀ xs hnd
  refine ⟨wordCount_le_of_inv hinv, fun q => ?_⟩
  unfold Inv at hinv
  rcases htab : D.table with _ | lc
  · rw [htab] at hinv
    have hq := hinv.2.2.2.2.2.2 q
    rw [hq, sub_self, abs_zero]
    positivity
  · rw [htab] at hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hlen, herr⟩ := hinv
    have hM1 : ((D.compactions + 1 : ℕ) : ℝ) * (m : ℝ) * w₀ ≤ n := by
      have hnat : (D.compactions + 1) * m ≤ xs.length := by omega
      have hcast : (((D.compactions + 1) * m : ℕ) : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hw₀)
      push_cast at hmul ⊢
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hM1_le : ((D.compactions + 1 : ℕ) : ℝ) ≤ n / ((m : ℝ) * w₀) := by
      rw [le_div_iff₀ (mul_pos hm_pos hw₀)]
      linarith
    have hsum := (herr q).trans (combined_compaction_sum_le D.compactions (le_of_lt hw₀))
    have hsq : ((D.compactions + 1 : ℕ) : ℝ) ^ 2 ≤ (n / ((m : ℝ) * w₀)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le 2
    have h3 : (3 * w₀) * ((D.compactions + 1 : ℕ) : ℝ) ^ 2 ≤
        (3 * w₀) * (n / ((m : ℝ) * w₀)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have heq : (3 * w₀) * (n / ((m : ℝ) * w₀)) ^ 2 =
        12 * n ^ 2 / (((2 * m : ℕ) : ℝ) ^ 2 * w₀) := by
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hw_ne : w₀ ≠ 0 := ne_of_gt hw₀
      field_simp [hm_ne, hw_ne]
      ring
    linarith

end DynLinearCompactor

end Papers.arxiv_2304_07652
