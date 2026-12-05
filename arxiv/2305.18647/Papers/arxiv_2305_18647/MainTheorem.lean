module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v1, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.BernoulliPowerset
public import Papers.arxiv_2305_18647.BucketCounting
public import Papers.arxiv_2305_18647.SpanningCycleReduction

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Full Proof: Medium/Full Counting Lemmas, Main Theorem, and Greedy Light Spanner Theorem

This module completes the formalization of Section 5 and Theorem 1.4 of
Greg Bodwin, *An Alternate Proof of Near-Optimal Light Spanners* (`arXiv:2305.18647`,
lines 228–231, 1404–1411, 1935–2015), under standard Lean axioms:

- **Truncation & Shift Combinators**: truncating a bucket-monotone extra-safe `k'`-path (`k' ≥ k`)
  immediately after its `k`-th non-spanning-cycle edge while restoring extra-safety, and generating
  `⌊(ε / 2) * k * 2 ^ i₀⌋₊ + 1` distinct bucket-monotone safe `k`-paths by sandwiching each
  nonempty bucket subpath with `t` forward and `t` backward spanning-cycle steps.
- **Medium Counting Lemma** (`bucketMonotoneSafeKPathCount_ge_medium`): `H` contains at least
  `(ε / 4) * (w(H \ C) - 4 * ε⁻¹ * |V|)` bucket-monotone safe `k`-paths.
- **Full Counting Lemma** (`bucketMonotoneSafeKPathCount_ge_full`): for `d := w(H \ C) / |V| ≥
  5 * ε⁻¹`, `H` contains at least `(|V| / 4) * (ε * d / 5) ^ k` bucket-monotone safe `k`-paths.
- **Main Theorem**:
  - `main_offCycle_totalEdgeWeight_le`: unconditional `ε > 0` bound
    `w(H \ C) ≤ 20 * ε⁻¹ * |V| ^ (1 + 1 / k)`.
  - `main_totalEdgeWeight_le_add_card`: `w(H) ≤ 20 * ε⁻¹ * |V| ^ (1 + 1 / k) + |V|`.
  - `main_totalEdgeWeight_le`: for `0 < ε ≤ 1`, `w(H) ≤ 21 * ε⁻¹ * |V| ^ (1 + 1 / k)`.
- **Large-`ε` Sharpness Counterexample** (`not_totalEdgeWeight_le_const_div_eps_of_large_eps`):
  for every `C > 0` and `k ≥ 2`, there exist `N ≥ 3` and `ε > 0` such that the unit-weight cycle
  `cycleGraph N` has weighted girth `> (1 + 4 * ε) * (2 * k)` yet
  `w(cycleGraph N) > C * ε⁻¹ * N ^ (1 + 1 / k)`.
- **Theorem 1.4 (`\label{thm:sotalight}`, Greedy Light Spanner Theorem)**:
  - `selfLightness_le_of_lt_weightedGirth` and `selfLightness_le_of_lt_weightedGirth_of_le_one`.
  - `greedySpanner_lightness_le`, `exists_isWeightedSpanner_lightness_le`,
    `exists_isWeightedSpanner_lightness_le_const_mul_rpow`, and
    `exists_isWeightedSpanner_lightness_le_of_le_one`.
- **Concrete Non-Vacuity Witness**: `top_fin_four_greedy_light_spanner_witness`.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

private lemma walk_mapLe_injective {V : Type*} {H' G : SimpleGraph V} (h : H' ≤ G) :
    ∀ {u v : V} {p₁ p₂ : H'.Walk u v}, p₁.mapLe h = p₂.mapLe h → p₁ = p₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, hp => by cases hp
  | _, _, .cons _ _, .nil, hp => by cases hp
  | _, _, .cons _ q₁, .cons _ q₂, hp => by
    simp only [Walk.mapLe, Walk.map_cons, Walk.cons.injEq] at hp
    obtain ⟨rfl, hq⟩ := hp; exact congrArg (Walk.cons _) (walk_mapLe_injective h (eq_of_heq hq))

/-! ### Part 1: Truncation and Shift Combinators for Bucket Chains -/

section TruncationAndShift
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

/-- Truncating a bucket-safe walk `q` immediately after its `r`-th non-spanning-cycle edge
(`1 ≤ r`) and appending the matching number of backward spanning-cycle darts restores
bucket-safety with the exact `r`-prefix of non-spanning-cycle darts. -/
private lemma truncate_bucketSafePath_after_k [Finite V] {c : H.Walk u₀ u₀}
    (hc : c.IsHamiltonianCycle) {ε : ℝ} {k i : ℕ} {u v : V} {q : H.Walk u v}
    (hq : IsBucketSafePath c w ε k i q) {r : ℕ} (hr1 : 1 ≤ r)
    (hr_le : r ≤ (nonSpanningCycleDarts c q).length) :
    ∃ (v' : V) (q' : H.Walk u v'),
      IsBucketSafePath c w ε k i q' ∧
      nonSpanningCycleDarts c q' = (nonSpanningCycleDarts c q).take r := by
  let _ : Fintype V := Fintype.ofFinite V
  have hget : (q.darts.filter fun x ↦ decide (x.edge ∉ c.edges))[r - 1]? =
      some ((nonSpanningCycleDarts c q)[r - 1]'(by omega)) := by
    rw [← nonSpanningCycleDarts_def]; exact List.getElem?_eq_getElem (by omega)
  let d := (nonSpanningCycleDarts c q)[r - 1]'(by omega)
  obtain ⟨p₁, p₂, hq_eq, hp₁_off, _⟩ :=
    exists_split_walk_darts_filter_getElem? (fun x ↦ decide (x.edge ∉ c.edges)) q hget
  let pre : H.Walk u d.snd := p₁.append (Walk.cons d.adj .nil)
  have hd_mem : d ∈ nonSpanningCycleDarts c q := List.getElem_mem (by omega)
  have hd_nc : d.edge ∉ c.edges := (mem_edges_of_mem_nonSpanningCycleDarts hd_mem).2
  have hpre_off : nonSpanningCycleDarts c pre = (nonSpanningCycleDarts c q).take r := by
    have htake : (nonSpanningCycleDarts c q).take r =
        (nonSpanningCycleDarts c q).take (r - 1) ++ [d] := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, List.take_succ_eq_append_getElem (by omega)]
    rw [nonSpanningCycleDarts_append, nonSpanningCycleDarts_cons_of_notMem d.adj hd_nc,
      nonSpanningCycleDarts_nil, htake]
    rw [nonSpanningCycleDarts_def, hp₁_off, ← nonSpanningCycleDarts_def]
  have hq_split : q = pre.append p₂ := by
    rw [hq_eq]; dsimp only [pre]; rw [← Walk.append_assoc]; rfl
  rw [isBucketSafePath_def] at hq
  obtain ⟨hq_ch, hq_b, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ := hq
  have hpre_ch : pre.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
    rw [hq_split, Walk.darts_append] at hq_ch; exact hq_ch.left_of_append
  have hsp_split : spanningCycleDarts c pre ++ spanningCycleDarts c p₂ = fl ++ bl := by
    rw [← spanningCycleDarts_append, ← hq_split, hsp]
  let sp := spanningCycleDarts c pre
  have hsp_pref : sp = (fl ++ bl).take sp.length := by
    simpa [sp, List.take_left] using congrArg (List.take sp.length) hsp_split
  have hsp_len_le : sp.length ≤ fl.length + bl.length := by
    have hl := congrArg List.length hsp_split
    rw [List.length_append, List.length_append] at hl; change sp.length + _ = _ at hl; omega
  have hpre_last_nc : ∀ (h1 : pre.darts ≠ []), (pre.darts.getLast h1).edge ∉ c.edges := fun h1 ↦ by
    have hlast : pre.darts.getLast h1 = d := by
      simp [pre, Walk.darts_append]; rfl
    rw [hlast]; exact hd_nc
  by_cases hle : sp.length ≤ s
  · let t := sp.length
    have hsp_sub_fl : sp = fl.take t := by
      rw [hsp_pref, List.take_append_of_le_length (by omega)]
    have hsp_fwd : ∀ x ∈ sp, IsForwardDart c x := fun x hx ↦
      hfd x (List.mem_of_mem_take (hsp_sub_fl ▸ hx))
    let post : H.Walk d.snd ((cycFwdEquiv hc).symm^[t] d.snd) := cycBwdWalk hc d.snd t
    have hpost_e : ∀ e ∈ post.edges, e ∈ c.edges := fun e he ↦ edges_cycBwdWalk_subset hc d.snd t he
    refine ⟨_, pre.append post, ?_, ?_⟩
    · rw [isBucketSafePath_def]
      refine ⟨?_, ?_, t, sp, post.darts, (Nat.cast_le.mpr hle).trans hs, ?_, rfl,
        by simp [post], hsp_fwd, fun x hx ↦ isBackwardDart_of_mem_darts_cycBwdWalk hc d.snd t hx⟩
      · rw [Walk.darts_append, isChain_append_iff_last_head]
        refine ⟨hpre_ch, isChain_darts_cycBwdWalk hc d.snd t, fun h1 h2 hsymm ↦ ?_⟩
        have hhead_bwd := isBackwardDart_of_mem_darts_cycBwdWalk hc d.snd t (List.head_mem h2)
        have heq : (pre.darts.getLast h1).edge = (post.darts.head h2).edge := by
          rw [← Dart.edge_symm, ← hsymm]
        exact hpre_last_nc h1 (heq ▸ mem_edges_of_isBackwardDart hhead_bwd)
      · intro x hx
        rw [nonSpanningCycleDarts_append, nonSpanningCycleDarts_eq_nil_of_edges_subset hpost_e,
          List.append_nil, hpre_off] at hx
        exact hq_b x (List.mem_of_mem_take hx)
      · rw [spanningCycleDarts_append, spanningCycleDarts_eq_darts_of_edges_subset hpost_e]
    · rw [nonSpanningCycleDarts_append, nonSpanningCycleDarts_eq_nil_of_edges_subset hpost_e,
        List.append_nil, hpre_off]
  · let b := sp.length - s
    let rem := s - b
    have hsp_eq_app : sp = fl ++ bl.take b := by
      rw [hsp_pref, List.take_append, List.take_of_length_le (by omega), hfl]
    let post : H.Walk d.snd ((cycFwdEquiv hc).symm^[rem] d.snd) := cycBwdWalk hc d.snd rem
    have hpost_e : ∀ e ∈ post.edges, e ∈ c.edges := fun e he ↦
      edges_cycBwdWalk_subset hc d.snd rem he
    refine ⟨_, pre.append post, ?_, ?_⟩
    · rw [isBucketSafePath_def]
      refine ⟨?_, ?_, s, fl, bl.take b ++ post.darts, hs, ?_, hfl, ?_, hfd, ?_⟩
      · rw [Walk.darts_append, isChain_append_iff_last_head]
        refine ⟨hpre_ch, isChain_darts_cycBwdWalk hc d.snd rem, fun h1 h2 hsymm ↦ ?_⟩
        have hhead_bwd := isBackwardDart_of_mem_darts_cycBwdWalk hc d.snd rem (List.head_mem h2)
        have heq : (pre.darts.getLast h1).edge = (post.darts.head h2).edge := by
          rw [← Dart.edge_symm, ← hsymm]
        exact hpre_last_nc h1 (heq ▸ mem_edges_of_isBackwardDart hhead_bwd)
      · intro x hx
        rw [nonSpanningCycleDarts_append, nonSpanningCycleDarts_eq_nil_of_edges_subset hpost_e,
          List.append_nil, hpre_off] at hx
        exact hq_b x (List.mem_of_mem_take hx)
      · rw [spanningCycleDarts_append, spanningCycleDarts_eq_darts_of_edges_subset hpost_e,
          ← List.append_assoc]
        exact congrArg (· ++ post.darts) hsp_eq_app
      · simp only [List.length_append, List.length_take, hbl, post, Walk.length_darts,
          length_cycBwdWalk]
        omega
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun h ↦ hbd x (List.mem_of_mem_take h))
          (isBackwardDart_of_mem_darts_cycBwdWalk hc d.snd rem)
    · rw [nonSpanningCycleDarts_append, nonSpanningCycleDarts_eq_nil_of_edges_subset hpost_e,
        List.append_nil, hpre_off]

/-- Truncating a `BucketChain` with at least `r` non-spanning-cycle darts (`1 ≤ r`) to a
`BucketChain` with exact `r`-prefix of non-spanning-cycle darts. -/
private lemma truncate_bucketChain [Finite V] {c : H.Walk u₀ u₀} (hc : c.IsHamiltonianCycle)
    {ε : ℝ} {k : ℕ} :
    ∀ {m : ℕ} {u v : V} (ch : BucketChain c w ε k m u v) {r : ℕ},
      1 ≤ r → r ≤ (nonSpanningCycleDarts c ch.toWalk).length →
      ∃ (m' : ℕ) (v' : V) (ch' : BucketChain c w ε k (m' + 1) u v'),
        nonSpanningCycleDarts c ch'.toWalk = (nonSpanningCycleDarts c ch.toWalk).take r
  | 0, _, _, .nil _, _, _, hr_le => by simp at hr_le; omega
  | m' + 1, _, _, .snoc (q := q) init hq, r, hr1, hr_le => by
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append] at hr_le ⊢
    by_cases hle_init : r ≤ (nonSpanningCycleDarts c init.toWalk).length
    · obtain ⟨m₁, v', ch', htake⟩ := truncate_bucketChain hc init hr1 hle_init
      refine ⟨m₁, v', ch', htake.trans ?_⟩
      rw [List.take_append_of_le_length hle_init]
    · have hr_rem1 : 1 ≤ r - (nonSpanningCycleDarts c init.toWalk).length := by omega
      have hr_rem_le : r - (nonSpanningCycleDarts c init.toWalk).length ≤
          (nonSpanningCycleDarts c q).length := by
        rw [List.length_append] at hr_le; omega
      obtain ⟨v', q', hq', hq'_take⟩ := truncate_bucketSafePath_after_k hc hq hr_rem1 hr_rem_le
      refine ⟨m', v', init.snoc hq', ?_⟩
      rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, hq'_take, List.take_append]
      congr 1
      exact (List.take_of_length_le (by omega)).symm

/-- Sandwiching every nonempty bucket-safe subpath of a `BucketChain` with `t` forward and `t`
backward spanning-cycle steps shifts both endpoints by `(cycFwdEquiv hc).symm^[t]` while preserving
all non-spanning-cycle darts and upgrading extra-safety (`ε / 2`) to safety (`ε`). -/
private lemma shift_bucketChain [Fintype V] {c : H.Walk u₀ u₀} (hc : c.IsHamiltonianCycle)
    {ε : ℝ} (hε : 0 ≤ ε) {k i₀ t : ℕ}
    (ht : (t : ℝ) ≤ (ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀) :
    ∀ {m : ℕ} {u v : V} (ch : BucketChain c w (ε / 2) k m u v),
      (∀ {d : H.Dart} {j : ℕ}, d ∈ nonSpanningCycleDarts c ch.toWalk →
        inWeightBucket c w j d.edge → i₀ ≤ j) →
      ∃ ch' : BucketChain c w ε k m ((cycFwdEquiv hc).symm^[t] u) ((cycFwdEquiv hc).symm^[t] v),
        nonSpanningCycleDarts c ch'.toWalk = nonSpanningCycleDarts c ch.toWalk
  | 0, u, _, .nil _, _ => ⟨.nil _, by simp⟩
  | m' + 1, u, v, .snoc (q := q) init hq, hmin => by
    have hmin_init : ∀ {d : H.Dart} {j : ℕ}, d ∈ nonSpanningCycleDarts c init.toWalk →
        inWeightBucket c w j d.edge → i₀ ≤ j := fun {d} {j} hd hbj ↦
      hmin (by
        rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append]
        exact List.mem_append_left _ hd) hbj
    obtain ⟨init', hinit'_off⟩ := shift_bucketChain hc hε ht init hmin_init
    by_cases hq_nil : nonSpanningCycleDarts c q = []
    · have hnil_eq := eq_nil_of_isBucketSafePath_of_nonSpanningCycleDarts_eq_nil hc hq hq_nil
      have huv : _ = v := congrArg Sigma.fst hnil_eq
      dsimp only at huv
      subst huv
      refine ⟨init'.snoc (isBucketSafePath_nil c w hε k m' _), ?_⟩
      rw [BucketChain.toWalk_snoc, BucketChain.toWalk_snoc, nonSpanningCycleDarts_append,
        nonSpanningCycleDarts_append, nonSpanningCycleDarts_nil, hq_nil, hinit'_off]
    · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hq_nil
      have hm'_ge : i₀ ≤ m' := hmin
        (by
          rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append]
          exact List.mem_append_right _ hd)
        ((isBucketSafePath_def c w (ε / 2) k m' q ▸ hq).2.1 d hd)
      have hpow_le : (2 : ℝ) ^ i₀ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hm'_ge
      have htb : ∀ s : ℕ, (s : ℝ) ≤ (ε / 2) * (k : ℝ) * (2 : ℝ) ^ m' →
          ((s + t : ℕ) : ℝ) ≤ ε * (k : ℝ) * (2 : ℝ) ^ m' := fun s hs ↦ by
        have ht' : (t : ℝ) ≤ (ε / 2) * (k : ℝ) * (2 : ℝ) ^ m' :=
          ht.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        push_cast; linarith
      have hsand := hq.sandwich_cycSteps hc hq_nil t htb
      refine ⟨init'.snoc hsand.1, ?_⟩
      rw [BucketChain.toWalk_snoc, BucketChain.toWalk_snoc]
      exact (nonSpanningCycleDarts_append c init'.toWalk _).trans <|
        (congrArg₂ (· ++ ·) hinit'_off hsand.2.1).trans
          (nonSpanningCycleDarts_append c init.toWalk q).symm

end TruncationAndShift

/-! ### Part 2: Medium Counting Lemma and Full Counting Lemma -/

section MediumAndFullCounting
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

/-- **Medium Counting Lemma** (Section 5.3, lines 1935–1957): `H` contains at least
`(ε / 4) * (w(H \ C) - 4 * ε⁻¹ * |V|)` bucket-monotone safe `k`-paths. -/
theorem bucketMonotoneSafeKPathCount_ge_medium {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    (ε / 4) * ((H \ cycleSubgraph c).sumEdgeWeights w - 4 * ε⁻¹ * (Fintype.card V : ℝ)) ≤
      (bucketMonotoneSafeKPathCount c w ε k : ℝ) := by
  classical
  suffices ∀ (m : ℕ) (E : Finset (Sym2 V)) (G : SimpleGraph V) (cG : G.Walk u₀ u₀)
      (hcG : IsUnitWeightSpanningCycle w cG),
      (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < G.weightedGirth w →
      E.card = m → (∀ e ∈ (G \ cycleSubgraph cG).edgeSet, e ∈ E) →
      (ε / 4) * ((G \ cycleSubgraph cG).sumEdgeWeights w - 4 * ε⁻¹ * (Fintype.card V : ℝ)) ≤
        (bucketMonotoneSafeKPathCount cG w ε k : ℝ) from
    this _ (H \ cycleSubgraph c).edgeFinset H c hc hg rfl fun _ ↦ mem_edgeFinset.mpr
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E G cG hcG hgG hcard hE; subst hcard
    by_cases hw_lt : (G \ cycleSubgraph cG).sumEdgeWeights w <
        4 * ε⁻¹ * (Fintype.card V : ℝ)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw_lt.le)).trans
        (Nat.cast_nonneg _)
    · obtain ⟨k', u, v, p, hk', hp⟩ :=
        exists_isBucketMonotoneExtraSafePathOfLength hcG hε hk (not_lt.mp hw_lt)
      obtain ⟨hlen_p, j, ch, rfl⟩ :=
        (isBucketMonotoneSafePathOfLength_def ..).mp
          ((isBucketMonotoneExtraSafePathOfLength_def ..).mp hp)
      obtain ⟨m', v', ch', htake⟩ := truncate_bucketChain hcG.isHamiltonianCycle ch hk (by omega)
      have hlen_ch' : (nonSpanningCycleDarts cG ch'.toWalk).length = k := by
        rw [htake, List.length_take, hlen_p]; omega
      rcases hcons : nonSpanningCycleDarts cG ch'.toWalk with _ | ⟨d₁, tl⟩
      · rw [hcons] at hlen_ch'; simp at hlen_ch'; omega
      · have hd₁_sd : d₁.edge ∈ (G \ cycleSubgraph cG).edgeSet :=
          (mem_edgeSet_sdiff_cycleSubgraph_iff cG).mpr <| by
            have hmem := mem_edges_of_mem_nonSpanningCycleDarts (hcons ▸ List.mem_cons_self)
            exact ⟨ch'.toWalk.edges_subset_edgeSet hmem.1, hmem.2⟩
        let e₁ := d₁.edge
        let i₀ := edgeBucketIdx w e₁
        have hb₁ : inWeightBucket cG w i₀ e₁ := inWeightBucket_edgeBucketIdx hcG hd₁_sd
        have hmin_ch' : ∀ {d : G.Dart} {j' : ℕ}, d ∈ nonSpanningCycleDarts cG ch'.toWalk →
            inWeightBucket cG w j' d.edge → i₀ ≤ j' :=
          fun hd hbj ↦ ch'.first_offCycleDart_bucket_le hcons hb₁ hd hbj
        let T : ℕ := ⌊(ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀⌋₊
        have ht_bd : ∀ t : Fin (T + 1), (t.val : ℝ) ≤ (ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀ := fun t ↦
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp t.isLt)).trans (Nat.floor_le (by positivity))
        have ht_lt_card : ∀ t : Fin (T + 1), t.val < Fintype.card V := fun t ↦ by
          have h16 := sixteen_mul_eps_mul_pow_lt_card hcG hε hk hgG hb₁
          have hle := ht_bd t
          have hlt : (t.val : ℝ) < (Fintype.card V : ℝ) := by
            have hnn : 0 ≤ ε * (k : ℝ) * (2 : ℝ) ^ i₀ := by positivity
            linarith
          exact_mod_cast hlt
        let fam (t : Fin (T + 1)) :
            {st_p : Σ st : V × V, G.Walk st.1 st.2 //
              IsBucketMonotoneSafeKPath cG w ε k st_p.2} :=
          let ch_t := (shift_bucketChain hcG.isHamiltonianCycle hε.le (ht_bd t) ch' hmin_ch').choose
          have h_off : nonSpanningCycleDarts cG ch_t.toWalk =
              nonSpanningCycleDarts cG ch'.toWalk :=
            (shift_bucketChain hcG.isHamiltonianCycle hε.le (ht_bd t) ch' hmin_ch').choose_spec
          ⟨⟨(_, _), ch_t.toWalk⟩, (isBucketMonotoneSafeKPath_def ..).mpr
            ⟨h_off.symm ▸ hlen_ch', m', ch_t, rfl⟩⟩
        have hfam_inj : Function.Injective fam := fun t₁ t₂ heq ↦ Fin.ext <|
          cycBwdEquiv_iterate_injOn hcG.isHamiltonianCycle u (ht_lt_card t₁) (ht_lt_card t₂)
            (congrArg (fun x ↦ x.1.1.1) heq)
        have hfam_e₁ : ∀ t : Fin (T + 1), e₁ ∈ (fam t).1.2.edges := fun t ↦ by
          have h_off : nonSpanningCycleDarts cG (fam t).1.2 =
              nonSpanningCycleDarts cG ch'.toWalk :=
            (shift_bucketChain hcG.isHamiltonianCycle hε.le (ht_bd t) ch' hmin_ch').choose_spec
          exact (mem_edges_of_mem_nonSpanningCycleDarts (h_off ▸ hcons ▸ List.mem_cons_self)).1
        let G' : SimpleGraph V := G.deleteEdges {e₁}
        have hG'_le : G' ≤ G := G.deleteEdges_le {e₁}
        have he₁_nc : e₁ ∉ cG.edges := ((mem_edgeSet_sdiff_cycleSubgraph_iff cG).mp hd₁_sd).2
        have hcG' : ∀ f ∈ cG.edges, f ∈ G'.edgeSet := fun f hf ↦ by
          rw [G.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨cG.edges_subset_edgeSet hf, fun h ↦ he₁_nc (h ▸ hf)⟩
        let c' := cG.transfer G' hcG'
        have hed_eq : (G' \ cycleSubgraph c').edgeFinset =
            (G \ cycleSubgraph cG).edgeFinset.erase e₁ := by
          ext f; simp only [mem_edgeFinset, Finset.mem_erase, c', G',
            mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer, edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff]; tauto
        have hE' : ∀ f ∈ (G' \ cycleSubgraph c').edgeSet, f ∈ E.erase e₁ := fun f hf ↦ by
          rw [mem_edgeSet_sdiff_cycleSubgraph_iff, Walk.edges_transfer, G.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff] at hf
          exact Finset.mem_erase.mpr ⟨hf.1.2, hE f ((mem_edgeSet_sdiff_cycleSubgraph_iff cG).mpr
            ⟨hf.1.1, hf.2⟩)⟩
        have hwt_split : (G \ cycleSubgraph cG).sumEdgeWeights w =
            (G' \ cycleSubgraph c').sumEdgeWeights w + sym2EdgeWeight w e₁ := by
          rw [sumEdgeWeights_eq_sum_edgeFinset, sumEdgeWeights_eq_sum_edgeFinset, hed_eq,
            add_comm, Finset.add_sum_erase _ _ (mem_edgeFinset.mpr hd₁_sd)]
        let lift : {st_p : Σ st : V × V, G'.Walk st.1 st.2 //
              IsBucketMonotoneSafeKPath c' w ε k st_p.2} →
            {st_p : Σ st : V × V, G.Walk st.1 st.2 //
              IsBucketMonotoneSafeKPath cG w ε k st_p.2} :=
          fun x ↦ ⟨⟨x.1.1, x.1.2.mapLe hG'_le⟩, x.2.mapLe_transfer hG'_le hcG'⟩
        have hlift_inj : Function.Injective lift := fun ⟨⟨st₁, p₁⟩, _⟩ ⟨⟨st₂, p₂⟩, _⟩ h ↦ by
          dsimp only [lift] at h; injection h with hsig; injection hsig with hst hpq; subst hst
          cases walk_mapLe_injective hG'_le (eq_of_heq hpq); rfl
        have hdisj : ∀ t y, fam t ≠ lift y := fun t y heq ↦ by
          have hmem : e₁ ∈ (fam t).1.2.edges := hfam_e₁ t
          rw [congrArg (fun x : {st_p : Σ st : V × V, G.Walk st.1 st.2 // _} ↦ x.1.2.edges)
            heq] at hmem
          have hmap : (y.1.2.mapLe hG'_le).edges = y.1.2.edges := by simp [Walk.mapLe]
          have he₁_G' : e₁ ∈ G'.edgeSet := y.1.2.edges_subset_edgeSet (hmap ▸ hmem)
          rw [G.edgeSet_deleteEdges] at he₁_G'; exact he₁_G'.2 rfl
        have hfin_G : Finite {st_p : Σ st : V × V, G.Walk st.1 st.2 //
            IsBucketMonotoneSafeKPath cG w ε k st_p.2} := by
          refine Finite.of_injective (fun x ↦ x.1.1) ?_
          rintro ⟨⟨st₁, p₁⟩, hp₁⟩ ⟨⟨st₂, p₂⟩, hp₂⟩ h; dsimp only at h; subst h
          have := eq_of_isBucketMonotoneSafeKPath hcG hε hk hgG hp₁ hp₂; subst this; rfl
        have hfin_G' : Finite {st_p : Σ st : V × V, G'.Walk st.1 st.2 //
            IsBucketMonotoneSafeKPath c' w ε k st_p.2} :=
          Finite.of_injective lift hlift_inj
        have hcnt_le : (T + 1) + bucketMonotoneSafeKPathCount c' w ε k ≤
            bucketMonotoneSafeKPathCount cG w ε k := by
          rw [bucketMonotoneSafeKPathCount_def, bucketMonotoneSafeKPathCount_def]
          have hle := Nat.card_le_card_of_injective (Sum.elim fam lift)
            (Sum.elim_injective.mpr ⟨hfam_inj, hlift_inj, hdisj⟩)
          rw [Nat.card_sum, Nat.card_fin] at hle; exact hle
        have hrec := ih (E.erase e₁).card (Finset.card_erase_lt_of_mem (hE e₁ hd₁_sd))
          (E.erase e₁) G' c' (hcG.transfer hG'_le hcG') (hgG.trans_le (weightedGirth_anti hG'_le))
          rfl hE'
        have hcnt_real : ((T + 1 : ℕ) : ℝ) + (bucketMonotoneSafeKPathCount c' w ε k : ℝ) ≤
            (bucketMonotoneSafeKPathCount cG w ε k : ℝ) := by exact_mod_cast hcnt_le
        have hwe₁_lt : sym2EdgeWeight w e₁ < 2 * (2 : ℝ) ^ i₀ := by
          have hlt := (inWeightBucket_def cG w i₀ e₁ ▸ hb₁).2.2
          rwa [pow_succ, mul_comm] at hlt
        have hT_gt : (ε / 4) * sym2EdgeWeight w e₁ < (T : ℝ) + 1 := by
          have hfl : (ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀ < (T : ℝ) + 1 :=
            Nat.lt_floor_add_one ((ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀)
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i₀ := by positivity
          have h1 : (ε / 2) * (2 : ℝ) ^ i₀ ≤ (ε / 2) * (k : ℝ) * (2 : ℝ) ^ i₀ := by
            have h2 := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ ε / 2)
            have h3 := mul_le_mul_of_nonneg_right h2 hpow_pos.le
            simpa [mul_one] using h3
          nlinarith
        rw [hwt_split]; push_cast at hcnt_real; linarith

/-- **Full Counting Lemma** (Section 5.3, lines 1978–2003): for `d := w(H \ C) / |V| ≥ 5 * ε⁻¹`,
`H` contains at least `(|V| / 4) * (ε * d / 5) ^ k` bucket-monotone safe `k`-paths. -/
theorem bucketMonotoneSafeKPathCount_ge_full {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    (hd : 5 * ε⁻¹ ≤ (H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) :
    ((Fintype.card V : ℝ) / 4) *
      (ε * ((H \ cycleSubgraph c).sumEdgeWeights w / (Fintype.card V : ℝ)) / 5) ^ k ≤
        (bucketMonotoneSafeKPathCount c w ε k : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr hc.card_pos
  let d : ℝ := (H \ cycleSubgraph c).sumEdgeWeights w / n
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  let p₀ : ℝ := 5 / (ε * d)
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_le : p₀ ≤ 1 := (div_le_one (by positivity)).mpr <|
    calc (5 : ℝ) = (5 * ε⁻¹) * ε := by rw [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
      _ ≤ d * ε := mul_le_mul_of_nonneg_right hd hε.le
      _ = ε * d := mul_comm _ _
  let E₀ : Finset (Sym2 V) := (H \ cycleSubgraph c).edgeFinset
  let I : Finset (Σ st : V × V, H.Walk st.1 st.2) := bucketMonotoneSafeKPathFinset hc hε hk hg
  let req (x : Σ st : V × V, H.Walk st.1 st.2) : Finset (Sym2 V) := offCycleEdgeFinset c x.2
  have hreq_sub : ∀ x ∈ I, req x ⊆ E₀ := fun x _ f hf ↦ by
    obtain ⟨hf_p, hf_nc⟩ := (mem_offCycleEdgeFinset_iff).mp hf
    exact mem_edgeFinset.mpr ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mpr
      ⟨x.2.edges_subset_edgeSet hf_p, hf_nc⟩)
  have hreq_card : ∀ x ∈ I, (req x).card = k := fun x hx ↦
    ((mem_bucketMonotoneSafeKPathFinset hc hε hk hg).mp hx).card_offCycleEdgeFinset hc hε hk hg
  have hS_bound : ∀ S ∈ E₀.powerset,
      (ε / 4) * ((∑ e ∈ S, sym2EdgeWeight w e) - 4 * ε⁻¹ * n) ≤
        ∑ x ∈ I with req x ⊆ S, (1 : ℝ) := fun S hS ↦ by
    have hSE₀ : S ⊆ E₀ := Finset.mem_powerset.mp hS
    let HS : SimpleGraph V := cycleSubgraph c ⊔ fromEdgeSet (S : Set (Sym2 V))
    have hHS_le : HS ≤ H := sup_le (cycleSubgraph_le c) fun u v huv ↦
      H.mem_edgeSet.mp (((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp
        (mem_edgeFinset.mp (hSE₀ ((fromEdgeSet_adj _).mp huv).1))).1)
    have hcHS : ∀ e ∈ c.edges, e ∈ HS.edgeSet := fun e he ↦
      edgeSet_mono le_sup_left ((mem_edgeSet_cycleSubgraph_iff c).mpr he)
    let cS := c.transfer HS hcHS
    have hedS : (HS \ cycleSubgraph cS).edgeFinset = S := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj, HS, sup_adj, adj_cycleSubgraph_iff, cS,
        Walk.edges_transfer, fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨fun ⟨he_or, hnc⟩ ↦ (he_or.resolve_left hnc).1, fun heS ↦ ?_⟩
      have he_sd := (mem_edgeSet_sdiff_cycleSubgraph_iff c).mp (mem_edgeFinset.mp (hSE₀ heS))
      exact ⟨Or.inr ⟨heS, H.ne_of_adj he_sd.1⟩, he_sd.2⟩
    have hmed := bucketMonotoneSafeKPathCount_ge_medium (hc.transfer hHS_le hcHS) hε hk
      (hg.trans_le (weightedGirth_anti hHS_le))
    rw [sumEdgeWeights_eq_sum_edgeFinset, hedS] at hmed
    have hcnt_le : bucketMonotoneSafeKPathCount cS w ε k ≤ ({x ∈ I | req x ⊆ S}).card := by
      let emb : {st_p : Σ st : V × V, HS.Walk st.1 st.2 //
            IsBucketMonotoneSafeKPath cS w ε k st_p.2} →
          {x : Σ st : V × V, H.Walk st.1 st.2 // x ∈ ({x ∈ I | req x ⊆ S} : Finset _)} :=
        fun y ↦
          ⟨⟨y.1.1, y.1.2.mapLe hHS_le⟩, Finset.mem_filter.mpr
            ⟨(mem_bucketMonotoneSafeKPathFinset hc hε hk hg).mpr
              (y.2.mapLe_transfer hHS_le hcHS), fun f hf ↦ by
                obtain ⟨hf_p, hf_nc⟩ := mem_offCycleEdgeFinset_iff.mp hf
                have hmap : (y.1.2.mapLe hHS_le).edges = y.1.2.edges := by simp [Walk.mapLe]
                have hfHS : f ∈ HS.edgeSet := y.1.2.edges_subset_edgeSet (hmap ▸ hf_p)
                exact hedS ▸ mem_edgeFinset.mpr
                  ((mem_edgeSet_sdiff_cycleSubgraph_iff cS).mpr
                    ⟨hfHS, by simpa [cS] using hf_nc⟩)⟩⟩
      have hinj_emb : Function.Injective emb := fun ⟨⟨st₁, p₁⟩, _⟩ ⟨⟨st₂, p₂⟩, _⟩ heq ↦ by
        have h1 := congrArg Subtype.val heq; dsimp only [emb] at h1
        injection h1 with hst hpq; subst hst
        cases walk_mapLe_injective hHS_le (eq_of_heq hpq); rfl
      have hle := Nat.card_le_card_of_injective emb hinj_emb
      rw [← bucketMonotoneSafeKPathCount_def, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      exact hle
    refine hmed.trans ?_; rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcnt_le
  have hexp_le : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
      ((ε / 4) * ((∑ e ∈ S, sym2EdgeWeight w e) - 4 * ε⁻¹ * n)) ≤
      ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (∑ x ∈ I with req x ⊆ S, (1 : ℝ)) :=
    Finset.sum_le_sum fun S hS ↦
      mul_le_mul_of_nonneg_left (hS_bound S hS) (bernoulliProb_nonneg hp₀_pos.le hp₀_le)
  have hlhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
      ((ε / 4) * ((∑ e ∈ S, sym2EdgeWeight w e) - 4 * ε⁻¹ * n)) = n / 4 := by
    have hlin : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S *
        ((ε / 4) * ((∑ e ∈ S, sym2EdgeWeight w e) - 4 * ε⁻¹ * n)) =
        (ε / 4) * ((∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * ∑ e ∈ S, sym2EdgeWeight w e) -
          ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (4 * ε⁻¹ * n)) := by
      conv_rhs => rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_E₀ : ∑ e ∈ E₀, sym2EdgeWeight w e = d * n := by
      rw [← sumEdgeWeights_eq_sum_edgeFinset]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    rw [hlin, sum_bernoulliProb_mul_sum_mem, sum_bernoulliProb_mul_const, hsum_E₀]
    dsimp only [p₀]; have := hε.ne'; have := hd_pos.ne'; field_simp; ring
  have hrhs : ∑ S ∈ E₀.powerset, bernoulliProb E₀ p₀ S * (∑ x ∈ I with req x ⊆ S, (1 : ℝ)) =
      (bucketMonotoneSafeKPathCount c w ε k : ℝ) * p₀ ^ k := by
    rw [sum_bernoulliProb_mul_sum_filter_subset E₀ p₀ I req _ hreq_sub,
      Finset.sum_congr rfl fun x hx ↦ by rw [hreq_card x hx, mul_one],
      Finset.sum_const, nsmul_eq_mul, card_bucketMonotoneSafeKPathFinset]
  rw [hlhs, hrhs] at hexp_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le
    (pow_nonneg (by positivity : 0 ≤ ε * d / 5) k)
  have hcancel : p₀ ^ k * (ε * d / 5) ^ k = 1 := by
    rw [← mul_pow]; dsimp only [p₀]
    have : (5 / (ε * d)) * (ε * d / 5) = 1 := by
      have := hε.ne'; have := hd_pos.ne'; field_simp
    rw [this, one_pow]
  rwa [mul_assoc, hcancel, mul_one] at hmul

end MediumAndFullCounting

/-! ### Part 3: Main Theorem and Large-`ε` Sharpness Counterexample -/

section MainTheorem
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

/-- **Main Theorem (`\label{thm:main}`, unconditional off-cycle weight bound)**: for all `ε > 0`
and `1 ≤ k`, any finite graph `H` with a unit-weight spanning cycle `c` and weighted girth
`> (1 + 4 * ε) * (2 * k)` satisfies `w(H \ C) ≤ 20 * ε⁻¹ * |V| ^ (1 + 1 / k)`. -/
theorem main_offCycle_totalEdgeWeight_le {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    (H \ cycleSubgraph c).sumEdgeWeights w ≤
      20 * ε⁻¹ * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  let n : ℝ := Fintype.card V
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_of_lt hc.three_le_card
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  let d : ℝ := (H \ cycleSubgraph c).sumEdgeWeights w / n
  have hwt_eq : (H \ cycleSubgraph c).sumEdgeWeights w = d * n :=
    (div_mul_cancel₀ _ hn_pos.ne').symm
  by_cases hd : 5 * ε⁻¹ ≤ d
  · have hfull := bucketMonotoneSafeKPathCount_ge_full hc hε hk hg hd
    have hdisp : (bucketMonotoneSafeKPathCount c w ε k : ℝ) ≤ n ^ 2 := by
      dsimp only [n]; exact_mod_cast bucketMonotoneSafeKPathCount_le_sq hc hε hk hg
    have hcomb : (n / 4) * (ε * d / 5) ^ k ≤ (n / 4) * (4 * n) := by
      linarith [hfull.trans hdisp]
    have hpow_le : (ε * d / 5) ^ k ≤ 4 * n := le_of_mul_le_mul_left hcomb (by positivity)
    let Y : ℝ := 4 * n ^ ((1 : ℝ) / k)
    have hY_pow : Y ^ k = (4 : ℝ) ^ k * n := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn_pos.le, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
    have hXY : ε * d / 5 ≤ Y := le_of_pow_le_pow_left₀ (Nat.one_le_iff_ne_zero.mp hk)
      (by positivity) (by rw [hY_pow]; nlinarith)
    have hd_le : d ≤ 20 * ε⁻¹ * n ^ ((1 : ℝ) / k) := by
      have hmul := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 5 * ε⁻¹)
      have hl : (5 * ε⁻¹) * (ε * d / 5) = d := by have := hε.ne'; field_simp
      rw [hl] at hmul; dsimp only [Y] at hmul; linarith
    have hrpow : n ^ ((1 : ℝ) / k) * n = n ^ (1 + (1 : ℝ) / k) := by
      rw [← Real.rpow_add_one hn_pos.ne', add_comm]
    rw [hwt_eq]
    calc d * n ≤ (20 * ε⁻¹ * n ^ ((1 : ℝ) / k)) * n := mul_le_mul_of_nonneg_right hd_le hn_pos.le
      _ = 20 * ε⁻¹ * n ^ (1 + (1 : ℝ) / k) := by rw [mul_assoc, hrpow]
  · have hd_lt : d ≤ 5 * ε⁻¹ := le_of_not_ge hd
    have hn_rpow : n ≤ n ^ (1 + (1 : ℝ) / k) := by
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
    rw [hwt_eq]
    calc d * n ≤ (5 * ε⁻¹) * n := mul_le_mul_of_nonneg_right hd_lt hn_pos.le
      _ ≤ (20 * ε⁻¹) * n := by
          have hpos : 0 ≤ ε⁻¹ * n := by positivity
          linarith
      _ ≤ 20 * ε⁻¹ * n ^ (1 + (1 : ℝ) / k) := mul_le_mul_of_nonneg_left hn_rpow (by positivity)

/-- **Main Theorem (`\label{thm:main}`, unconditional `+ |V|` form)**: for all `ε > 0` and
`1 ≤ k`, `w(H) ≤ 20 * ε⁻¹ * |V| ^ (1 + 1 / k) + |V|`. -/
theorem main_totalEdgeWeight_le_add_card {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.sumEdgeWeights w ≤
      20 * ε⁻¹ * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) + (Fintype.card V : ℝ) := by
  rw [← hc.totalEdgeWeight_sdiff_add]
  linarith [main_offCycle_totalEdgeWeight_le hc hε hk hg]

/-- **Main Theorem**: for `0 < ε ≤ 1` and `1 ≤ k`, any finite graph `H`
with a unit-weight spanning cycle `c` and weighted girth `> (1 + 4 * ε) * (2 * k)` satisfies
`w(H) ≤ 21 * ε⁻¹ * |V| ^ (1 + 1 / k)`. -/
theorem main_totalEdgeWeight_le {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.sumEdgeWeights w ≤ 21 * ε⁻¹ * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / k) := by
  let n : ℝ := Fintype.card V
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_of_lt hc.three_le_card
  have hn_rpow : n ≤ n ^ (1 + (1 : ℝ) / k) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
  have hn_le : n ≤ ε⁻¹ * n ^ (1 + (1 : ℝ) / k) :=
    hn_rpow.trans (le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hε).mpr hε1))
  linarith [main_totalEdgeWeight_le_add_card hc hε hk hg]

/-- **Large-`ε` Sharpness Counterexample**: for every constant `C > 0` and every `k ≥ 2`, there
exist `N ≥ 3`, `ε > 0`, and a unit-weight spanning cycle `c` on `cycleGraph N` whose weighted girth
exceeds `(1 + 4 * ε) * (2 * k)` while `C * ε⁻¹ * N ^ (1 + 1 / k) < w(cycleGraph N) = N`. Thus an
additive `+ |V|` term (or a restriction such as `ε ≤ 1`) is necessary in Theorem `\label{thm:main}`
for all `k ≥ 2`. -/
theorem not_totalEdgeWeight_le_const_div_eps_of_large_eps {C : ℝ} (hC : 0 < C) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ (N : ℕ) (hN : 3 ≤ N) (ε : ℝ) (c : (cycleGraph N).Walk ⟨0, by omega⟩ ⟨0, by omega⟩),
      0 < ε ∧
      IsUnitWeightSpanningCycle (fun _ _ ↦ (1 : ℝ)) c ∧
      (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < (cycleGraph N).weightedGirth (fun _ _ ↦ 1) ∧
      C * ε⁻¹ * (Fintype.card (Fin N) : ℝ) ^ (1 + (1 : ℝ) / k) <
        (cycleGraph N).sumEdgeWeights (fun _ _ ↦ 1) := by
  classical
  let m : ℕ := max 3 (⌈(20 * (k : ℝ) + 1) * (C ^ 2 + 1)⌉₊ + 1)
  have hm3 : 3 ≤ m := le_max_left _ _
  let M : ℕ := 20 * k * m - 3
  have hM_add : M + 3 = 20 * k * m := by
    have : 20 * k * m ≥ 20 * 2 * 3 := by nlinarith
    omega
  let N' : ℕ := M + 3
  have hN'3 : 3 ≤ N' := by omega
  let ε : ℝ := (m : ℝ)
  have hε_pos : 0 < ε := Nat.cast_pos.mpr (by omega)
  have hc_ham : (cycleGraph.cycle M).IsHamiltonianCycle :=
    Walk.IsHamiltonianCycle.cycleGraph_cycle M
  have hunit : IsUnitWeightSpanningCycle (fun _ _ ↦ (1 : ℝ)) (cycleGraph.cycle M) :=
    isUnitWeightSpanningCycle_iff.mpr ⟨hc_ham, (cycleGraph N').isPosEdgeWeight_const zero_lt_one,
      fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  have hN'_eq : (N' : ℝ) = 20 * (k : ℝ) * ε := by
    have : N' = 20 * k * m := hM_add
    rw [this]; dsimp [ε]; push_cast; ring
  have hgirth : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) <
      (cycleGraph N').weightedGirth (fun _ _ ↦ 1) := by
    rw [(cycleGraph N').weightedGirth_const_pos_eq_egirth zero_lt_one,
      egirth_cycleGraph_of_three_le hN'3]
    change (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < ((N' : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    have hm1 : (1 : ℝ) ≤ ε := by dsimp [ε]; exact_mod_cast (show 1 ≤ m by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hwt : (cycleGraph N').sumEdgeWeights (fun _ _ ↦ 1) ≥ (N' : ℝ) := by
    have hcard := hunit.totalEdgeWeight_cycleSubgraph
    have hmono := sumEdgeWeights_mono (cycleSubgraph_le (cycleGraph.cycle M))
      ((cycleGraph N').isPosEdgeWeight_const zero_lt_one)
    rw [hcard, Fintype.card_fin] at hmono
    exact hmono
  refine ⟨N', hN'3, ε, cycleGraph.cycle M, hε_pos, hunit, hgirth, ?_⟩
  rw [Fintype.card_fin]
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN'1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (show 1 ≤ N' by omega)
  have hpow_split : (N' : ℝ) ^ (1 + (1 : ℝ) / k) = (N' : ℝ) * (N' : ℝ) ^ ((1 : ℝ) / k) := by
    rw [Real.rpow_add hN'_pos, Real.rpow_one]
  rw [hpow_split]
  have hsmall : C * ε⁻¹ * (N' : ℝ) ^ ((1 : ℝ) / k) < 1 := by
    have hrpow_le : (N' : ℝ) ^ ((1 : ℝ) / k) ≤ (N' : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN'1 (one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast hk))
    have hlt_sq : (C * (N' : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 < ε ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN'_pos.le]
      norm_num
      have hm_gt : (20 * (k : ℝ) + 1) * (C ^ 2 + 1) < ε := by
        have hlt1 : (20 * (k : ℝ) + 1) * (C ^ 2 + 1) ≤
            (⌈(20 * (k : ℝ) + 1) * (C ^ 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have hlt2 : (⌈(20 * (k : ℝ) + 1) * (C ^ 2 + 1)⌉₊ : ℝ) + 1 ≤ ε := by
          dsimp [ε, m]; exact_mod_cast le_max_right 3 _
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbound : C ^ 2 * (20 * (k : ℝ)) < ε := by nlinarith
      rw [hN'_eq]
      nlinarith
    have hlt : C * (N' : ℝ) ^ ((1 : ℝ) / 2) < ε :=
      lt_of_pow_lt_pow_left₀ 2 hε_pos.le hlt_sq
    have hlt_k : C * (N' : ℝ) ^ ((1 : ℝ) / k) < ε :=
      (mul_le_mul_of_nonneg_left hrpow_le hC.le).trans_lt hlt
    calc C * ε⁻¹ * (N' : ℝ) ^ ((1 : ℝ) / k)
        = (C * (N' : ℝ) ^ ((1 : ℝ) / k)) * ε⁻¹ := by ring
      _ < ε * ε⁻¹ := mul_lt_mul_of_pos_right hlt_k (inv_pos.mpr hε_pos)
      _ = 1 := mul_inv_cancel₀ hε_pos.ne'
  have hlt_N' : C * ε⁻¹ * ((N' : ℝ) * (N' : ℝ) ^ ((1 : ℝ) / k)) < (N' : ℝ) :=
    calc C * ε⁻¹ * ((N' : ℝ) * (N' : ℝ) ^ ((1 : ℝ) / k))
        = (C * ε⁻¹ * (N' : ℝ) ^ ((1 : ℝ) / k)) * (N' : ℝ) := by ring
      _ < 1 * (N' : ℝ) := mul_lt_mul_of_pos_right hsmall hN'_pos
      _ = (N' : ℝ) := one_mul _
  exact hlt_N'.trans_le hwt

end MainTheorem

/-! ### Part 4: General Weighted-Girth Lightness & Greedy Light Spanner -/

section LightSpannerTheorem
universe u
variable {V : Type u} [Fintype V]

/-- **General Weighted-Girth Self-Lightness Bound** (combining the Section 3.2 reduction
`exists_unitWeightSpanningCycle_reduction` with Theorem `\label{thm:main}`): for every `ε > 0`,
`1 ≤ k`, and finite graph `H` with positive symmetric edge weights `w` and weighted girth
`> (1 + 4 * ε) * (2 * k)`, `H.selfLightness w ≤ 6 + 480 * ε⁻¹ * |V| ^ (1 / k)` (and
`≤ 486 * ε⁻¹ * |V| ^ (1 / k)` when `ε ≤ 1`). -/
theorem selfLightness_le_of_lt_weightedGirth {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : H.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.selfLightness w ≤ 6 + 480 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  classical
  by_cases hacyc : H.IsAcyclic
  · have hsf : H.IsSpanningForest (H.edgeFinset : Set (Sym2 V)) := by
      refine ⟨by simp, ?_, ?_⟩
      · rwa [coe_edgeFinset, fromEdgeSet_edgeSet]
      · rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    have hmst_le : H.mstWeight w ≤ H.sumEdgeWeights w := by
      rw [H.sumEdgeWeights_eq_sum_edgeFinset]
      exact H.mstWeight_le_of_isSpanningForest w hsf
    obtain ⟨T, hT, hTsum⟩ := H.exists_isSpanningForest_sum_eq_mstWeight w
    have hleH : fromEdgeSet (T : Set (Sym2 V)) ≤ H :=
      (fromEdgeSet_le (s := (T : Set (Sym2 V))) (G := H)).mpr (Set.sdiff_subset.trans hT.1)
    have hle_tot : H.mstWeight w = H.sumEdgeWeights w := by
      refine le_antisymm hmst_le ?_
      rw [← hTsum, H.sumEdgeWeights_eq_sum_edgeFinset]
      have hfrom : fromEdgeSet (T : Set (Sym2 V)) = H := by
        refine le_antisymm hleH ?_
        intro u v hadj
        by_contra hnot
        have hr : (fromEdgeSet (T : Set (Sym2 V))).Reachable u v := hT.2.2.symm ▸ hadj.reachable
        obtain ⟨p, hp⟩ := hr.exists_isPath
        have hnot_mem : s(v, u) ∉ (p.mapLe hleH).edges := fun hmem ↦ by
          have hmem' : s(u, v) ∈ p.edges := by simpa [Walk.mapLe, Sym2.eq_swap] using hmem
          have hTmem : s(u, v) ∈ (T : Set (Sym2 V)) :=
            (edgeSet_fromEdgeSet (T : Set (Sym2 V)) ▸ p.edges_subset_edgeSet hmem').1
          exact hnot ((fromEdgeSet_adj (s := (T : Set (Sym2 V)))).mpr ⟨hTmem, H.ne_of_adj hadj⟩)
        exact hacyc (Walk.cons hadj.symm (p.mapLe hleH))
          ((Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe hleH, hnot_mem⟩)
      have heq_T : T = H.edgeFinset := by
        ext e; simp only [mem_edgeFinset]
        exact ⟨fun he ↦ hT.1 he, fun he ↦ by
          rw [← hfrom] at he; exact (edgeSet_fromEdgeSet _ ▸ he).1⟩
      rw [heq_T]
    have hlight_le_one : H.selfLightness w ≤ 1 := by
      rw [selfLightness_def, hle_tot]
      by_cases h0 : H.sumEdgeWeights w = 0
      · simp [h0]
      · rw [div_self h0]
    have hnn : 0 ≤ 480 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by positivity
    linarith
  · obtain ⟨N, H', w', u₀, c', h3N, hleN, hc', hg', hl'⟩ :=
      exists_unitWeightSpanningCycle_reduction hacyc hw hg
    have hmain := main_totalEdgeWeight_le_add_card hc' hε hk hg'
    have hlight' : H'.selfLightness w' = H'.sumEdgeWeights w' / ((N : ℝ) - 1) := by
      rw [hc'.selfLightness_eq, Fintype.card_fin]
    have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3N
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN_div : (N : ℝ) / ((N : ℝ) - 1) ≤ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hN1_pos]; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hrpow_N : (N : ℝ) ^ (1 + (1 : ℝ) / k) = (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / k) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    have hN_rpow_le : (N : ℝ) ^ ((1 : ℝ) / k) ≤ 4 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card V by omega)
      have hle_r : (N : ℝ) ≤ 4 * (Fintype.card V : ℝ) := by exact_mod_cast hleN
      have h1 : (N : ℝ) ^ ((1 : ℝ) / k) ≤ (4 * (Fintype.card V : ℝ)) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow hN_pos.le hle_r (by positivity)
      rw [Real.mul_rpow (by norm_num) hcard_pos.le] at h1
      have h4_rpow : (4 : ℝ) ^ ((1 : ℝ) / k) ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (Nat.cast_nonneg k))
      exact h1.trans (mul_le_mul_of_nonneg_right h4_rpow (by positivity))
    have hdiv_le : H'.selfLightness w' ≤
        (3 / 2 : ℝ) * (20 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / k) + 1) := by
      rw [hlight', div_le_iff₀ hN1_pos]
      rw [Fintype.card_fin, hrpow_N] at hmain
      have h32 : (N : ℝ) ≤ (3 / 2 : ℝ) * ((N : ℝ) - 1) := by linarith
      have hfac_nn : 0 ≤ 20 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / k) + 1 := by positivity
      calc H'.sumEdgeWeights w'
          ≤ (20 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / k) + 1) * (N : ℝ) := by linarith
        _ ≤ (20 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / k) + 1) * ((3 / 2 : ℝ) * ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h32 hfac_nn
        _ = (3 / 2 : ℝ) * (20 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / k) + 1) * ((N : ℝ) - 1) := by ring
    have hcomb : H'.selfLightness w' ≤
        3 / 2 + 120 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
      have hmul := mul_le_mul_of_nonneg_left hN_rpow_le (by positivity : 0 ≤ 30 * ε⁻¹)
      linarith
    linarith

/-- **General Weighted-Girth Self-Lightness Bound (`0 < ε ≤ 1` form)**: for `0 < ε ≤ 1`,
`H.selfLightness w ≤ 486 * ε⁻¹ * |V| ^ (1 / k)` whenever `V` is nonempty. -/
theorem selfLightness_le_of_lt_weightedGirth_of_le_one [Nonempty V] {H : SimpleGraph V}
    {w : V → V → ℝ} (hw : H.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    H.selfLightness w ≤ 486 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  have h1 := selfLightness_le_of_lt_weightedGirth hw hε hk hg
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hrpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) :=
    Real.one_le_rpow hn1 (by positivity)
  have hinv1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hprod : (1 : ℝ) ≤ ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) :=
    one_le_mul_of_one_le_of_one_le hinv1 hrpow1
  linarith

/-- **Theorem 1.4 (`\label{thm:sotalight}`, Greedy Light Spanner — explicit greedy construction)**:
for any finite graph `G` with positive symmetric edge weights `w`, any `ε > 0`, any `1 ≤ k`, and
any `w`-nondecreasing edge enumeration `σ`, the greedy `((1 + ε) * (2 * k - 1))`-spanner
`H := G.greedySpanner w ((1 + ε) * (2 * k - 1)) σ` satisfies:
1. `G.IsWeightedSpanner w ((1 + ε) * (2 * k - 1)) H`,
2. `(((1 + ε) * (2 * k - 1) + 1 : ℝ) : EReal) < H.weightedGirth w`,
3. `H.mstWeight w = G.mstWeight w`, and
4. `G.spannerLightness w H ≤ 6 + 3840 * ε⁻¹ * |V| ^ (1 / k)`. -/
theorem greedySpanner_lightness_le (G : SimpleGraph V) [Fintype G.edgeSet] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Monotone (fun i ↦ sym2EdgeWeight w (σ i))) :
    let t : ℝ := (1 + ε) * (2 * (k : ℝ) - 1)
    let H : SimpleGraph V := G.greedySpanner w t σ
    G.IsWeightedSpanner w t H ∧
    ((t + 1 : ℝ) : EReal) < H.weightedGirth w ∧
    H.mstWeight w = G.mstWeight w ∧
    G.spannerLightness w H ≤ 6 + 3840 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  intro t H
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have ht1 : 1 ≤ t := by dsimp [t]; nlinarith
  have hspan : G.IsWeightedSpanner w t H := G.isWeightedSpanner_greedySpanner hw ht1 σ
  have hgirth : ((t + 1 : ℝ) : EReal) < H.weightedGirth w :=
    G.lt_weightedGirth_greedySpanner hw t hwσ
  have hmst : H.mstWeight w = G.mstWeight w := G.mstWeight_greedySpanner_eq w t hwσ
  refine ⟨hspan, hgirth, hmst, ?_⟩
  rw [G.spannerLightness_greedySpanner_eq_selfLightness w t hwσ]
  let ε' : ℝ := ε / 8
  have hε'_pos : 0 < ε' := by positivity
  have hle_t : (1 + 4 * ε') * (2 * (k : ℝ)) ≤ t + 1 := by
    dsimp [t, ε']; nlinarith
  have hg' : (((1 + 4 * ε') * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle_t) hgirth
  have hlight := selfLightness_le_of_lt_weightedGirth (hw.anti (G.greedySpanner_le w t σ))
    hε'_pos hk hg'
  have hconst : 480 * ε'⁻¹ = 3840 * ε⁻¹ := by dsimp [ε']; field_simp; ring
  rwa [hconst] at hlight

/-- **Theorem 1.4 (`\label{thm:sotalight}`, existential form for all `ε > 0`)**: for all `ε > 0`
and positive integers `k`, every finite weighted graph `G` has a `((1 + ε) * (2 * k - 1))`-spanner
`H` of lightness `G.spannerLightness w H ≤ 6 + 3840 * ε⁻¹ * |V| ^ (1 / k)`. -/
theorem exists_isWeightedSpanner_lightness_le (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsWeightedSpanner w ((1 + ε) * (2 * (k : ℝ) - 1)) H ∧
      G.spannerLightness w H ≤ 6 + 3840 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_monotone (fun e : ↥G.edgeFinset ↦ sym2EdgeWeight w e.val)
  have h := greedySpanner_lightness_le G hw hε hk hwσ
  exact ⟨G.greedySpanner w ((1 + ε) * (2 * (k : ℝ) - 1)) σ, h.1, h.2.2.2⟩

/-- **Theorem 1.4 (`\label{thm:sotalight}`, pure `O_ε(n^(1/k))` form for all `ε > 0`)**: for
all `ε > 0` and `1 ≤ k`, every nonempty finite weighted graph `G` has a
`((1 + ε) * (2 * k - 1))`-spanner `H` of lightness
`G.spannerLightness w H ≤ (6 + 3840 * ε⁻¹) * |V| ^ (1 / k)`. -/
theorem exists_isWeightedSpanner_lightness_le_const_mul_rpow [Nonempty V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsWeightedSpanner w ((1 + ε) * (2 * (k : ℝ) - 1)) H ∧
      G.spannerLightness w H ≤ (6 + 3840 * ε⁻¹) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  obtain ⟨H, hspan, hlight⟩ := exists_isWeightedSpanner_lightness_le G hw hε hk
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hrpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) :=
    Real.one_le_rpow hn1 (by positivity)
  exact ⟨H, hspan, by nlinarith⟩

/-- **Theorem 1.4 (`\label{thm:sotalight}`, pure multiplicative `O(ε⁻¹ n^(1/k))` form for
`0 < ε ≤ 1`)**: for all `0 < ε ≤ 1` and `1 ≤ k`, every nonempty finite weighted graph `G` has a
`((1 + ε) * (2 * k - 1))`-spanner `H` of lightness
`G.spannerLightness w H ≤ 3846 * ε⁻¹ * |V| ^ (1 / k)`. -/
theorem exists_isWeightedSpanner_lightness_le_of_le_one [Nonempty V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsWeightedSpanner w ((1 + ε) * (2 * (k : ℝ) - 1)) H ∧
      G.spannerLightness w H ≤ 3846 * ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) := by
  obtain ⟨H, hspan, hlight⟩ := exists_isWeightedSpanner_lightness_le G hw hε hk
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hrpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) :=
    Real.one_le_rpow hn1 (by positivity)
  have hprod : (1 : ℝ) ≤ ε⁻¹ * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1) hrpow1
  exact ⟨H, hspan, by linarith⟩

end LightSpannerTheorem

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `exists_isWeightedSpanner_lightness_le_of_le_one` on
`K₄ = (⊤ : SimpleGraph (Fin 4))` with non-uniform positive edge weight `pathFourWeight` at
`ε = 1 / 2`, `k = 2`. -/
theorem top_fin_four_greedy_light_spanner_witness :
    ∃ H : SimpleGraph (Fin 4),
      (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight
        ((1 + (1 / 2 : ℝ)) * (2 * (2 : ℝ) - 1)) H ∧
      (⊤ : SimpleGraph (Fin 4)).spannerLightness pathFourWeight H ≤
        3846 * ((1 / 2 : ℝ))⁻¹ * (Fintype.card (Fin 4) : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) :=
  exists_isWeightedSpanner_lightness_le_of_le_one (⊤ : SimpleGraph (Fin 4))
    isPosEdgeWeight_pathFourWeight (ε := 1 / 2) (k := 2) (by norm_num) (by norm_num) (by omega)

end Witnesses

end Papers.arxiv_2305_18647
