module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.BucketDispersion

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log

/-!
# Dyadic Bucket Partition, Weak Counting Lemma, and Chord Distinctness

Formalizes the dyadic off-cycle bucket partition (`edgeBucketIdx`, `weightBucketFinset`), finite
counting of bucket-monotone safe `k`-paths (`bucketMonotoneSafeKPathCount`,
`bucketMonotoneSafeKPathCount_le_sq`, `bucketMonotoneSafeKPathFinset`), subgraph lift/transfer,
the Day-`i` hiker protocol and **Weak Counting Lemma**
(`exists_isBucketMonotoneExtraSafePathOfLength`), and Claim `\label{clm:bmsdistinct}`
(`IsBucketMonotoneSafeKPath.nodup_edges_nonSpanningCycleDarts`, `card_offCycleEdgeFinset`) from
Section 5.3 of Greg Bodwin (`arXiv:2305.18647`, lines 1893–1931, 1961–1976) under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2305_18647
open SimpleGraph
open scoped BigOperators

section DyadicBucketPartition
variable {V : Type*} {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

/-- Dyadic bucket index `⌊log_2 w(e)⌋ = Nat.log 2 ⌊w(e)⌋₊` of an undirected edge `e`. -/
noncomputable def edgeBucketIdx (w : V → V → ℝ) (e : Sym2 V) : ℕ :=
  Nat.log 2 ⌊sym2EdgeWeight w e⌋₊
theorem edgeBucketIdx_def (w : V → V → ℝ) (e : Sym2 V) :
    edgeBucketIdx w e = Nat.log 2 ⌊sym2EdgeWeight w e⌋₊ := by rfl

theorem two_pow_edgeBucketIdx_le {e : Sym2 V} (hw : 1 ≤ sym2EdgeWeight w e) :
    (2 : ℝ) ^ edgeBucketIdx w e ≤ sym2EdgeWeight w e := by
  have hfl : 1 ≤ ⌊sym2EdgeWeight w e⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hle : 2 ^ edgeBucketIdx w e ≤ ⌊sym2EdgeWeight w e⌋₊ := Nat.pow_log_le_self 2 (by omega)
  exact (by exact_mod_cast hle : (2 : ℝ) ^ edgeBucketIdx w e ≤ _).trans
    (Nat.floor_le (by linarith))

theorem lt_two_pow_edgeBucketIdx_succ (e : Sym2 V) :
    sym2EdgeWeight w e < (2 : ℝ) ^ (edgeBucketIdx w e + 1) := by
  have hlt : ⌊sym2EdgeWeight w e⌋₊ < 2 ^ (edgeBucketIdx w e + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  by_contra! hge
  have hle : 2 ^ (edgeBucketIdx w e + 1) ≤ ⌊sym2EdgeWeight w e⌋₊ :=
    Nat.le_floor (by exact_mod_cast hge)
  omega

theorem inWeightBucket_edgeBucketIdx [DecidableEq V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {e : Sym2 V} (he : e ∈ (H \ cycleSubgraph c).edgeSet) :
    inWeightBucket c w (edgeBucketIdx w e) e := by
  have hw1 := hc.one_le_sym2EdgeWeight ((mem_edgeSet_sdiff_cycleSubgraph_iff c).mp he).1
  rw [inWeightBucket_def]
  exact ⟨he, two_pow_edgeBucketIdx_le hw1, lt_two_pow_edgeBucketIdx_succ e⟩

theorem inWeightBucket_iff_edgeBucketIdx_eq [DecidableEq V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {e : Sym2 V} (he : e ∈ (H \ cycleSubgraph c).edgeSet)
    {i : ℕ} : inWeightBucket c w i e ↔ edgeBucketIdx w e = i :=
  ⟨fun hi ↦ inWeightBucket_eq_of_inWeightBucket (inWeightBucket_edgeBucketIdx hc he) hi,
    fun h ↦ h ▸ inWeightBucket_edgeBucketIdx hc he⟩

/-- Finite set of off-cycle edges of `H \ C` belonging to dyadic bucket `B_i`. -/
noncomputable def weightBucketFinset [Fintype V] (c : H.Walk u₀ u₀) (w : V → V → ℝ) (i : ℕ) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (inWeightBucket c w i) (Classical.decPred _) Finset.univ
theorem weightBucketFinset_def [Fintype V] (c : H.Walk u₀ u₀) (w : V → V → ℝ) (i : ℕ) :
    weightBucketFinset c w i =
      @Finset.filter (Sym2 V) (inWeightBucket c w i) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_weightBucketFinset_iff [Fintype V] {c : H.Walk u₀ u₀} {i : ℕ}
    {e : Sym2 V} : e ∈ weightBucketFinset c w i ↔ inWeightBucket c w i e := by
  rw [weightBucketFinset_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ e).trans
    (and_iff_right (Finset.mem_univ e))

private lemma exists_succ_sum_weightBucketFinset_eq_sumEdgeWeights [Fintype V] [DecidableEq V]
    {c : H.Walk u₀ u₀} (hc : IsUnitWeightSpanningCycle w c) :
    ∃ j : ℕ, ∑ i ∈ Finset.range (j + 1), ∑ e ∈ weightBucketFinset c w i, sym2EdgeWeight w e =
      (H \ cycleSubgraph c).sumEdgeWeights w := by
  classical
  let E₀ := (H \ cycleSubgraph c).edgeFinset
  let j := E₀.sup (edgeBucketIdx w)
  refine ⟨j, ?_⟩
  rw [(H \ cycleSubgraph c).sumEdgeWeights_eq_sum_edgeFinset w]
  have hmaps : ∀ e ∈ E₀, edgeBucketIdx w e ∈ Finset.range (j + 1) := fun _ he ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup he))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp only [Finset.mem_filter, mem_edgeFinset, E₀, mem_weightBucketFinset_iff]
  exact ⟨fun hb ↦ ⟨(inWeightBucket_def c w i e ▸ hb).1,
      (inWeightBucket_iff_edgeBucketIdx_eq hc (inWeightBucket_def c w i e ▸ hb).1).mp hb⟩,
    fun ⟨he, hidx⟩ ↦ (inWeightBucket_iff_edgeBucketIdx_eq hc he).mpr hidx⟩
end DyadicBucketPartition

section BucketSafeCombinators
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

@[simp] theorem nonSpanningCycleDarts_copy {c : H.Walk u₀ u₀} {u v u' v' : V} (p : H.Walk u v)
    (hu : u = u') (hv : v = v') :
    nonSpanningCycleDarts c (p.copy hu hv) = nonSpanningCycleDarts c p := by subst hu hv; rfl
@[simp] theorem spanningCycleDarts_copy {c : H.Walk u₀ u₀} {u v u' v' : V} (p : H.Walk u v)
    (hu : u = u') (hv : v = v') :
    spanningCycleDarts c (p.copy hu hv) = spanningCycleDarts c p := by subst hu hv; rfl
@[simp] theorem isBucketSafePath_copy {c : H.Walk u₀ u₀} {ε : ℝ} {k i : ℕ} {u v u' v' : V}
    (p : H.Walk u v) (hu : u = u') (hv : v = v') :
    IsBucketSafePath c w ε k i (p.copy hu hv) ↔ IsBucketSafePath c w ε k i p := by
  subst hu hv; rfl

theorem IsBucketSafePath.mono_eps {c : H.Walk u₀ u₀} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {k i : ℕ}
    {u v : V} {p : H.Walk u v} (hp : IsBucketSafePath c w ε₁ k i p) :
    IsBucketSafePath c w ε₂ k i p := by
  rw [isBucketSafePath_def] at hp ⊢
  obtain ⟨hch, hb, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ := hp
  refine ⟨hch, hb, s, fl, bl, hs.trans ?_, hsp, hfl, hbl, hfd, hbd⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg k)) (by positivity)

theorem head_dart_of_isBucketSafePath {c : H.Walk u₀ u₀} {ε : ℝ} {k i : ℕ} {u v : V}
    {p : H.Walk u v} (hp : IsBucketSafePath c w ε k i p) {d : H.Dart} {tl : List H.Dart}
    (hd : p.darts = d :: tl) : d.edge ∉ c.edges ∨ IsForwardDart c d := by
  by_cases hnc : d.edge ∉ c.edges
  · exact Or.inl hnc
  · rw [Classical.not_not] at hnc; refine Or.inr ?_; rw [isBucketSafePath_def] at hp
    obtain ⟨_, _, s, fl, bl, _, hsp, hfl, hbl, hfd, _⟩ := hp
    rw [spanningCycleDarts_def, hd] at hsp
    simp only [List.filter_cons, decide_eq_true hnc, ↓reduceIte] at hsp
    rcases fl with _ | ⟨df, fl'⟩
    · simp only [List.length_nil] at hfl; subst hfl
      simp only [List.length_eq_zero_iff] at hbl; subst hbl; simp at hsp
    · exact (List.cons.inj hsp).1 ▸ hfd df List.mem_cons_self

theorem last_dart_of_isBucketSafePath {c : H.Walk u₀ u₀} {ε : ℝ} {k i : ℕ} {u v : V}
    {p : H.Walk u v} (hp : IsBucketSafePath c w ε k i p) {d : H.Dart} (hne : p.darts ≠ [])
    (hd : p.darts.getLast hne = d) : d.edge ∉ c.edges ∨ IsBackwardDart c d := by
  by_cases hnc : d.edge ∉ c.edges
  · exact Or.inl hnc
  · rw [Classical.not_not] at hnc; refine Or.inr ?_; rw [isBucketSafePath_def] at hp
    obtain ⟨_, _, s, fl, bl, _, hsp, hfl, hbl, _, hbd⟩ := hp
    have hsnoc : p.darts = p.darts.dropLast ++ [d] := hd ▸ (List.dropLast_append_getLast hne).symm
    rw [spanningCycleDarts_def, hsnoc, List.filter_append] at hsp
    simp only [List.filter_cons, decide_eq_true hnc, ↓reduceIte, List.filter_nil] at hsp
    have hbl_ne : bl ≠ [] := fun hnil ↦ by
      subst hnil; simp only [List.length_nil] at hbl; subst hbl
      simp only [List.length_eq_zero_iff] at hfl; subst hfl
      have hl := congrArg List.length hsp; simp at hl
    have hlast := congrArg List.getLast? hsp
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d []),
      List.getLast?_append_of_ne_nil _ hbl_ne, List.getLast?_singleton,
      List.getLast?_eq_some_getLast hbl_ne, Option.some.injEq] at hlast
    exact hlast ▸ hbd _ (List.getLast_mem hbl_ne)

theorem isChain_append_iff_last_head {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} :
    (l₁ ++ l₂).IsChain R ↔ l₁.IsChain R ∧ l₂.IsChain R ∧
      ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), R (l₁.getLast h₁) (l₂.head h₂) := by
  rw [List.isChain_append]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rcases l₁ with _ | ⟨a, t₁⟩ <;> rcases l₂ with _ | ⟨b, t₂⟩ <;>
    simp [List.getLast?_eq_some_getLast]

/-- Wrapping a non-empty bucket-safe path `q` with `t` forward spanning-cycle steps on the left
and `t` backward spanning-cycle steps on the right produces a bucket-safe path. -/
theorem IsBucketSafePath.sandwich_cycSteps [Fintype V] {c : H.Walk u₀ u₀}
    (hc : c.IsHamiltonianCycle) {ε₁ ε₂ : ℝ} {k i : ℕ} {u v : V} {q : H.Walk u v}
    (hq : IsBucketSafePath c w ε₁ k i q) (hne_off : nonSpanningCycleDarts c q ≠ []) (t : ℕ)
    (ht_bound : ∀ s : ℕ, (s : ℝ) ≤ ε₁ * (k : ℝ) * (2 : ℝ) ^ i →
      ((s + t : ℕ) : ℝ) ≤ ε₂ * (k : ℝ) * (2 : ℝ) ^ i) :
    let bwd := (cycFwdEquiv hc).symm
    let pre : H.Walk (bwd^[t] u) u := (cycFwdWalk hc (bwd^[t] u) t).copy rfl
      (cycFwd_iterate_cycBwd_iterate hc t u)
    let post : H.Walk v (bwd^[t] v) := cycBwdWalk hc v t
    IsBucketSafePath c w ε₂ k i (pre.append (q.append post)) ∧
      nonSpanningCycleDarts c (pre.append (q.append post)) = nonSpanningCycleDarts c q ∧
      (1 ≤ t → ∃ d tl, (pre.append (q.append post)).darts = d :: tl ∧ d.edge ∈ c.edges) := by
  intro bwd pre post
  have hpre_e : ∀ e ∈ pre.edges, e ∈ c.edges := fun e he ↦
    edges_cycFwdWalk_subset hc _ t (by simpa [pre] using he)
  have hpost_e : ∀ e ∈ post.edges, e ∈ c.edges := fun e he ↦ edges_cycBwdWalk_subset hc v t he
  have hoff_eq :
      nonSpanningCycleDarts c (pre.append (q.append post)) = nonSpanningCycleDarts c q := by
    simp [nonSpanningCycleDarts_eq_nil_of_edges_subset hpre_e,
      nonSpanningCycleDarts_eq_nil_of_edges_subset hpost_e]
  have hhead_t : 1 ≤ t → ∃ d tl, (pre.append (q.append post)).darts = d :: tl ∧
      d.edge ∈ c.edges := fun ht1 ↦ by
    rcases t with _ | t'
    · omega
    · have hne_pre : pre.darts ≠ [] := fun hnil ↦ by
        have hl := congrArg List.length hnil
        rw [Walk.length_darts, Walk.length_copy, length_cycFwdWalk] at hl
        simp at hl
      refine ⟨pre.darts.head hne_pre, pre.darts.tail ++ (q.append post).darts, ?_, ?_⟩
      · rw [Walk.darts_append, ← List.cons_append, List.cons_head_tail hne_pre]
      · exact hpre_e _ (List.mem_map_of_mem (List.head_mem hne_pre))
  refine ⟨?_, hoff_eq, hhead_t⟩
  have hqd_ne : q.darts ≠ [] := fun hnil ↦ hne_off (by simp [nonSpanningCycleDarts_def, hnil])
  have hq' := hq; rw [isBucketSafePath_def] at hq ⊢
  obtain ⟨hq_ch, hq_b, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ := hq
  have hpre_ch : pre.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
    simpa [pre] using isChain_darts_cycFwdWalk hc (bwd^[t] u) t
  have hpost_ch : post.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := isChain_darts_cycBwdWalk hc v t
  have hqpost_ch : (q.append post).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
    rw [Walk.darts_append, isChain_append_iff_last_head]
    refine ⟨hq_ch, hpost_ch, fun h1 h2 hsymm ↦ ?_⟩
    have hhead_post := isBackwardDart_of_mem_darts_cycBwdWalk hc v t (List.head_mem h2)
    rcases last_dart_of_isBucketSafePath hq' h1 rfl with hnc | hb_last
    · have heq : (q.darts.getLast h1).edge = (post.darts.head h2).edge := by
        rw [← Dart.edge_symm, ← hsymm]
      exact hnc (heq ▸ mem_edges_of_isBackwardDart hhead_post)
    · exact not_isForwardDart_and_isBackwardDart hc.isCycle (post.darts.head h2)
        ⟨by rw [hsymm, isForwardDart_symm_iff]; exact hb_last, hhead_post⟩
  have hall_ch : (pre.append (q.append post)).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
    rw [Walk.darts_append, isChain_append_iff_last_head]
    refine ⟨hpre_ch, hqpost_ch, fun h1 h2 hsymm ↦ ?_⟩
    have hlast_pre : IsForwardDart c (pre.darts.getLast h1) :=
      isForwardDart_of_mem_darts_cycFwdWalk hc (bwd^[t] u) t
        ((Walk.darts_copy ..) ▸ List.getLast_mem h1)
    have hhead_qp : (q.append post).darts.head h2 = q.darts.head hqd_ne := by
      simp only [Walk.darts_append, List.head_append_of_ne_nil hqd_ne]
    rw [hhead_qp] at hsymm
    rcases head_dart_of_isBucketSafePath hq' (List.cons_head_tail hqd_ne).symm with hnc | hf_head
    · exact hnc (by rw [hsymm, Dart.edge_symm]; exact mem_edges_of_isForwardDart hlast_pre)
    · exact not_isForwardDart_and_isBackwardDart hc.isCycle (q.darts.head hqd_ne)
        ⟨hf_head, by rw [hsymm, isBackwardDart_symm_iff]; exact hlast_pre⟩
  refine ⟨hall_ch, fun d hd ↦ hq_b d (hoff_eq ▸ hd), t + s, pre.darts ++ fl, bl ++ post.darts,
    by rw [Nat.add_comm]; exact ht_bound s hs, ?_, by simp [pre, Walk.darts_copy, hfl],
    by simp [post, hbl, Nat.add_comm], ?_, ?_⟩
  · rw [spanningCycleDarts_append, spanningCycleDarts_append,
      spanningCycleDarts_eq_darts_of_edges_subset hpre_e,
      spanningCycleDarts_eq_darts_of_edges_subset hpost_e, hsp, List.append_assoc,
      List.append_assoc]
  · intro d hd; exact (List.mem_append.mp hd).elim
      (fun hp ↦ isForwardDart_of_mem_darts_cycFwdWalk hc _ t (by simpa [pre] using hp)) (hfd d)
  · intro d hd; exact (List.mem_append.mp hd).elim (hbd d)
      (isBackwardDart_of_mem_darts_cycBwdWalk hc v t)

theorem BucketChain.first_offCycleDart_bucket_le {c : H.Walk u₀ u₀} {ε : ℝ} {k i₀ : ℕ} :
    ∀ {m : ℕ} {u v : V} (ch : BucketChain c w ε k m u v) {d₁ : H.Dart} {tl : List H.Dart},
      nonSpanningCycleDarts c ch.toWalk = d₁ :: tl → inWeightBucket c w i₀ d₁.edge →
      ∀ {d : H.Dart} {j : ℕ}, d ∈ nonSpanningCycleDarts c ch.toWalk →
        inWeightBucket c w j d.edge → i₀ ≤ j
  | 0, _, _, .nil _, _, _, h, _, _, _, _, _ => by simp at h
  | m' + 1, _, _, .snoc (q := q) init hq, d₁, tl, hcons, hb₁, d, j, hd, hbj => by
    have hq_b := (isBucketSafePath_def c w ε k m' q ▸ hq).2.1
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append] at hcons hd
    rcases hinit : nonSpanningCycleDarts c init.toWalk with _ | ⟨d₀, tl₀⟩
    · rw [hinit, List.nil_append] at hcons hd
      rw [inWeightBucket_eq_of_inWeightBucket hb₁ (hq_b d₁ (hcons ▸ List.mem_cons_self)),
        inWeightBucket_eq_of_inWeightBucket hbj (hq_b d hd)]
    · rw [hinit, List.cons_append] at hcons; obtain ⟨rfl, _⟩ := List.cons.inj hcons
      rcases List.mem_append.mp hd with hd_init | hd_q
      · exact first_offCycleDart_bucket_le init hinit hb₁ hd_init hbj
      · obtain ⟨i₁, hi₁, hbi₁⟩ := init.bucket_lt_of_mem_nonSpanningCycleDarts
          (hinit ▸ List.mem_cons_self)
        have hdm' : j = m' := inWeightBucket_eq_of_inWeightBucket hbj (hq_b d hd_q)
        have hi₀_eq : i₀ = i₁ := inWeightBucket_eq_of_inWeightBucket hb₁ hbi₁
        omega
end BucketSafeCombinators

section FiniteCountingAndTransfer
variable {V : Type*} {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

private lemma walk_mapLe_transfer_eq {H' : SimpleGraph V} (hH' : H' ≤ H) :
    ∀ {u v : V} (p : H.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H'.edgeSet),
      (p.transfer H' hp).mapLe hH' = p
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    change Walk.cons _ ((q.transfer H' _).mapLe hH') = _
    rw [walk_mapLe_transfer_eq hH' q]

private lemma walk_transfer_eq_of_eq {H' : SimpleGraph V} {u v : V} {p q : H.Walk u v} (h : p = q)
    (hp : ∀ e ∈ p.edges, e ∈ H'.edgeSet) :
    p.transfer H' hp = q.transfer H' (h ▸ hp) := by
  subst h; rfl

private lemma walk_transfer_append {H' : SimpleGraph V} :
    ∀ {u v z : V} (p : H.Walk u v) (q : H.Walk v z)
      (hpq : ∀ e ∈ (p.append q).edges, e ∈ H'.edgeSet)
      (hp : ∀ e ∈ p.edges, e ∈ H'.edgeSet) (hq : ∀ e ∈ q.edges, e ∈ H'.edgeSet),
      (p.append q).transfer H' hpq = (p.transfer H' hp).append (q.transfer H' hq)
  | _, _, _, .nil, q, hpq, _, hq => rfl
  | _, _, _, .cons _ r, q, hpq, hp, hq => by
    change Walk.cons _ ((r.append q).transfer H' _) =
      Walk.cons _ ((r.transfer H' _).append (q.transfer H' hq))
    rw [walk_transfer_append r q]

section Decidable
variable [DecidableEq V]

/-- Walk `p` is a bucket-monotone safe `k'`-path with safe-budget parameter `k`. -/
def IsBucketMonotoneSafePathOfLength (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k k' : ℕ)
    {u v : V} (p : H.Walk u v) : Prop :=
  (nonSpanningCycleDarts c p).length = k' ∧
    ∃ (j : ℕ) (ch : BucketChain c w ε k (j + 1) u v), ch.toWalk = p

/-- Walk `p` is a bucket-monotone extra-safe `k'`-path with safe-budget parameter `k`. -/
def IsBucketMonotoneExtraSafePathOfLength (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k k' : ℕ)
    {u v : V} (p : H.Walk u v) : Prop :=
  IsBucketMonotoneSafePathOfLength c w (ε / 2) k k' p

theorem isBucketMonotoneSafePathOfLength_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k k' : ℕ) {u v : V} (p : H.Walk u v) :
    IsBucketMonotoneSafePathOfLength c w ε k k' p =
      ((nonSpanningCycleDarts c p).length = k' ∧
        ∃ (j : ℕ) (ch : BucketChain c w ε k (j + 1) u v), ch.toWalk = p) := by rfl

theorem isBucketMonotoneExtraSafePathOfLength_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k k' : ℕ) {u v : V} (p : H.Walk u v) :
    IsBucketMonotoneExtraSafePathOfLength c w ε k k' p =
      IsBucketMonotoneSafePathOfLength c w (ε / 2) k k' p := by rfl

/-- Total number of bucket-monotone safe `k`-paths in `H` across all endpoint pairs `(s, t)`. -/
noncomputable def bucketMonotoneSafeKPathCount (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ)
    (k : ℕ) : ℕ :=
  Nat.card {st_p : Σ st : V × V, H.Walk st.1 st.2 // IsBucketMonotoneSafeKPath c w ε k st_p.2}

theorem bucketMonotoneSafeKPathCount_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) :
    bucketMonotoneSafeKPathCount c w ε k = Nat.card
      {st_p : Σ st : V × V, H.Walk st.1 st.2 //
        IsBucketMonotoneSafeKPath c w ε k st_p.2} := by rfl

private lemma endpoints_injective_of_dispersion {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    Function.Injective (fun x : {st_p : Σ st : V × V, H.Walk st.1 st.2 //
      IsBucketMonotoneSafeKPath c w ε k st_p.2} ↦ x.1.1) := by
  rintro ⟨⟨st₁, p₁⟩, hp₁⟩ ⟨⟨st₂, p₂⟩, hp₂⟩ heq; dsimp only at heq; subst heq
  have hp_eq : p₁ = p₂ := eq_of_isBucketMonotoneSafeKPath hc hε hk hg hp₁ hp₂
  subst hp_eq; rfl

/-- **Dispersion upper bound**: `H` contains at most `|V| ^ 2`
bucket-monotone safe `k`-paths. -/
theorem bucketMonotoneSafeKPathCount_le_sq [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    bucketMonotoneSafeKPathCount c w ε k ≤ Fintype.card V ^ 2 := by
  have hinj := endpoints_injective_of_dispersion hc hε hk hg
  have : Finite {st_p : Σ st : V × V, H.Walk st.1 st.2 //
    IsBucketMonotoneSafeKPath c w ε k st_p.2} := Finite.of_injective _ hinj
  refine (Nat.card_le_card_of_injective _ hinj).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, sq]

@[instance_reducible]
private noncomputable def safeKPathSubtypeFintype [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    Fintype {st_p : Σ st : V × V, H.Walk st.1 st.2 // IsBucketMonotoneSafeKPath c w ε k st_p.2} :=
  let _ : Finite {st_p : Σ st : V × V, H.Walk st.1 st.2 //
      IsBucketMonotoneSafeKPath c w ε k st_p.2} :=
    Finite.of_injective _ (endpoints_injective_of_dispersion hc hε hk hg)
  Fintype.ofFinite _

/-- Finite set of all bucket-monotone safe `k`-paths in `H` under the weighted girth bound. -/
noncomputable def bucketMonotoneSafeKPathFinset [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    Finset (Σ st : V × V, H.Walk st.1 st.2) :=
  (@Finset.univ _ (safeKPathSubtypeFintype hc hε hk hg)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_bucketMonotoneSafeKPathFinset [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {x : Σ st : V × V, H.Walk st.1 st.2} :
    x ∈ bucketMonotoneSafeKPathFinset hc hε hk hg ↔ IsBucketMonotoneSafeKPath c w ε k x.2 := by
  let _ := safeKPathSubtypeFintype hc hε hk hg
  simp only [bucketMonotoneSafeKPathFinset, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

@[simp] theorem card_bucketMonotoneSafeKPathFinset [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) :
    (bucketMonotoneSafeKPathFinset hc hε hk hg).card = bucketMonotoneSafeKPathCount c w ε k := by
  let _ := safeKPathSubtypeFintype hc hε hk hg
  change (@Finset.univ _ (safeKPathSubtypeFintype hc hε hk hg) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩).card = _
  rw [Finset.card_map, @Finset.card_univ _ (safeKPathSubtypeFintype hc hε hk hg),
    bucketMonotoneSafeKPathCount_def, ← Nat.card_eq_fintype_card]

omit [DecidableEq V] in
private lemma map_dart_mapLe_filter {H' : SimpleGraph V} (hH' : H' ≤ H)
    (P : Sym2 V → Bool) {u v : V} (p : H'.Walk u v) :
    ((p.mapLe hH').darts.filter fun d ↦ P d.edge) =
      (p.darts.filter fun d ↦ P d.edge).map (Hom.ofLE hH').mapDart := by
  rw [Walk.mapLe, Walk.darts_map, List.filter_map]; congr 1

/-- Subgraph invariance of `IsBucketSafePath` along `Walk.mapLe` when `H' ≤ H` contains `c`. -/
theorem isBucketSafePath_mapLe_transfer_iff {H' : SimpleGraph V} {c : H.Walk u₀ u₀} (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {ε : ℝ} {k i : ℕ} {u v : V} (p : H'.Walk u v) :
    IsBucketSafePath (c.transfer H' hcH') w ε k i p ↔
      IsBucketSafePath c w ε k i (p.mapLe hH') := by
  let c' := c.transfer H' hcH'; let f := (Hom.ofLE hH').mapDart
  have hc_edges : c'.edges = c.edges := Walk.edges_transfer c hcH'
  have hd_inj : Function.Injective f := fun d₁ d₂ h ↦ by
    ext
    · exact congrArg (fun d ↦ d.fst) h
    · exact congrArg (fun d ↦ d.snd) h
  have hoff_eq : nonSpanningCycleDarts c (p.mapLe hH') = (nonSpanningCycleDarts c' p).map f := by
    simpa [nonSpanningCycleDarts_def, hc_edges, f] using
      map_dart_mapLe_filter hH' (fun e ↦ decide (e ∉ c.edges)) p
  have hsp_eq : spanningCycleDarts c (p.mapLe hH') = (spanningCycleDarts c' p).map f := by
    simpa [spanningCycleDarts_def, hc_edges, f] using
      map_dart_mapLe_filter hH' (fun e ↦ decide (e ∈ c.edges)) p
  have hdart_c : c.darts = c'.darts.map f := by
    simpa [Walk.mapLe, Walk.darts_map, f] using
      congrArg Walk.darts (walk_mapLe_transfer_eq hH' c hcH').symm
  have hch_iff : p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) ↔
      (p.mapLe hH').darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
    rw [Walk.mapLe, Walk.darts_map]
    exact ⟨List.isChain_map_of_isChain f (fun a b hab heq ↦ hab (hd_inj
      (by ext <;> [exact congrArg (fun d ↦ d.fst) heq; exact congrArg (fun d ↦ d.snd) heq]))),
      List.isChain_of_isChain_map f (fun a b hab heq ↦ hab (by subst heq; rfl))⟩
  rw [isBucketSafePath_def, isBucketSafePath_def, hch_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hb, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ ↦ ?_,
    fun ⟨hb, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ ↦ ?_⟩
  · refine ⟨fun d hd ↦ ?_, s, fl.map f, bl.map f, hs, by rw [hsp_eq, hsp, List.map_append],
      by simp [hfl], by simp [hbl], ?_, ?_⟩
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (hoff_eq ▸ hd)
      have h' := inWeightBucket_iff.mp (hb d' hd')
      exact inWeightBucket_iff.mpr ⟨edgeSet_mono hH' h'.1, hc_edges ▸ h'.2.1, h'.2.2⟩
    · intro d hd; obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rw [isForwardDart_def, hdart_c]
      exact List.mem_map_of_mem ((isForwardDart_def ..).mp (hfd d' hd'))
    · intro d hd; obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rw [isBackwardDart_def, hdart_c]
      exact show f d'.symm ∈ _ from List.mem_map_of_mem ((isBackwardDart_def ..).mp (hbd d' hd'))
  · let sp' := spanningCycleDarts c' p
    have hsp_len : sp'.length = s + s := by
      have hl := congrArg List.length (hsp_eq.symm.trans hsp)
      simp only [List.length_map, List.length_append, hfl, hbl] at hl; exact hl
    have hfl_eq : (sp'.take s).map f = fl := by
      rw [List.map_take, hsp_eq.symm.trans hsp, List.take_left' hfl]
    have hbl_eq : (sp'.drop s).map f = bl := by
      rw [List.map_drop, hsp_eq.symm.trans hsp, List.drop_left' hfl]
    refine ⟨fun d hd ↦ ?_, s, sp'.take s, sp'.drop s, hs, (List.take_append_drop s sp').symm,
      by simp [hsp_len], by simp [hsp_len], ?_, ?_⟩
    · have h' := inWeightBucket_iff.mp (hb _ (hoff_eq ▸ List.mem_map_of_mem hd))
      exact inWeightBucket_iff.mpr
        ⟨p.edges_subset_edgeSet (mem_edges_of_mem_nonSpanningCycleDarts hd).1,
          hc_edges ▸ h'.2.1, h'.2.2⟩
    · intro d hd
      have hm : f d ∈ c.darts := (isForwardDart_def ..).mp (hfd _ (hfl_eq ▸ List.mem_map_of_mem hd))
      rw [hdart_c] at hm; obtain ⟨d₂, hd₂, heq⟩ := List.mem_map.mp hm
      rw [isForwardDart_def]; exact hd_inj heq ▸ hd₂
    · intro d hd
      have hm : (f d).symm ∈ c.darts :=
        (isBackwardDart_def c (f d)).mp (hbd _ (hbl_eq ▸ List.mem_map_of_mem hd))
      change f d.symm ∈ c.darts at hm
      rw [hdart_c] at hm; obtain ⟨d₂, hd₂, heq⟩ := List.mem_map.mp hm
      rw [isBackwardDart_def]
      exact (hd_inj heq : d₂ = d.symm) ▸ hd₂

/-- Lifting a bucket-monotone safe `k`-path from a subgraph `H' ≤ H` containing `c` into `H`. -/
theorem IsBucketMonotoneSafeKPath.mapLe_transfer {H' : SimpleGraph V} {c : H.Walk u₀ u₀}
    (hH' : H' ≤ H) (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {ε : ℝ} {k : ℕ} {u v : V}
    {p : H'.Walk u v} (hp : IsBucketMonotoneSafeKPath (c.transfer H' hcH') w ε k p) :
    IsBucketMonotoneSafeKPath c w ε k (p.mapLe hH') := by
  let c' := c.transfer H' hcH'; rw [isBucketMonotoneSafeKPath_def] at hp ⊢
  obtain ⟨hp_len, j, ch, rfl⟩ := hp
  have hoff_len : (nonSpanningCycleDarts c (ch.toWalk.mapLe hH')).length = k := by
    have heq := map_dart_mapLe_filter hH' (fun e ↦ decide (e ∉ c.edges)) ch.toWalk
    have hlen : (nonSpanningCycleDarts c (ch.toWalk.mapLe hH')).length =
        (nonSpanningCycleDarts c' ch.toWalk).length := by
      simpa [c', nonSpanningCycleDarts_def, Walk.edges_transfer c hcH'] using
        congrArg List.length heq
    exact hlen.trans hp_len
  suffices ∀ {m : ℕ} {a b : V} (ch₀ : BucketChain c' w ε k m a b),
      ∃ ch₁ : BucketChain c w ε k m a b, ch₁.toWalk = ch₀.toWalk.mapLe hH' by
    obtain ⟨ch₁, hch₁⟩ := this ch; exact ⟨hoff_len, j, ch₁, hch₁⟩
  intro m a b ch₀; induction ch₀ with
  | nil u => exact ⟨.nil u, by rw [BucketChain.toWalk_nil, BucketChain.toWalk_nil]; rfl⟩
  | snoc init hq ih =>
    obtain ⟨init₁, hinit₁⟩ := ih
    exact ⟨init₁.snoc ((isBucketSafePath_mapLe_transfer_iff hH' hcH' _).mp hq),
      by simp [BucketChain.toWalk_snoc, hinit₁, Walk.mapLe]⟩

/-- Transferring a bucket-monotone safe `k`-path into a subgraph `H' ≤ H` containing `c`. -/
theorem IsBucketMonotoneSafeKPath.transfer {H' : SimpleGraph V} {c : H.Walk u₀ u₀}
    (hH' : H' ≤ H) (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) {ε : ℝ} {k : ℕ} {u v : V}
    {p : H.Walk u v} (hp : IsBucketMonotoneSafeKPath c w ε k p)
    (hpH' : ∀ e ∈ p.edges, e ∈ H'.edgeSet) :
    IsBucketMonotoneSafeKPath (c.transfer H' hcH') w ε k (p.transfer H' hpH') := by
  let c' := c.transfer H' hcH'
  rw [isBucketMonotoneSafeKPath_def] at hp ⊢
  obtain ⟨hp_len, j, ch, hch_eq⟩ := hp
  have hp_map := walk_mapLe_transfer_eq hH' p hpH'
  have hoff_len : (nonSpanningCycleDarts c' (p.transfer H' hpH')).length = k := by
    have hl := congrArg List.length (map_dart_mapLe_filter hH' (fun e ↦ decide (e ∉ c.edges))
      (p.transfer H' hpH'))
    have hl' : (nonSpanningCycleDarts c' (p.transfer H' hpH')).length =
        (nonSpanningCycleDarts c p).length := by
      simpa [c', nonSpanningCycleDarts_def, Walk.edges_transfer c hcH', hp_map] using hl.symm
    exact hl'.trans hp_len
  suffices ∀ {m : ℕ} {a b : V} (ch₀ : BucketChain c w ε k m a b)
      (hsub : ∀ e ∈ ch₀.toWalk.edges, e ∈ H'.edgeSet),
      ∃ ch₁ : BucketChain c' w ε k m a b, ch₁.toWalk = ch₀.toWalk.transfer H' hsub by
    obtain ⟨ch₁, hch₁⟩ := this ch (hch_eq ▸ hpH')
    exact ⟨hoff_len, j, ch₁, hch₁.trans (by subst hch_eq; rfl)⟩
  intro m a b ch₀; induction ch₀ with
  | nil u =>
    intro hsub
    refine ⟨.nil u, ?_⟩
    rw [BucketChain.toWalk_nil, walk_transfer_eq_of_eq (BucketChain.toWalk_nil u) hsub]; rfl
  | @snoc m' a v b init q hq ih =>
    intro hsub
    have hsub₁ : ∀ e ∈ init.toWalk.edges, e ∈ H'.edgeSet := fun e he ↦
      hsub e (by rw [BucketChain.toWalk_snoc, Walk.edges_append]; exact List.mem_append_left _ he)
    have hsub₂ : ∀ e ∈ q.edges, e ∈ H'.edgeSet := fun e he ↦ hsub e
      (by rw [BucketChain.toWalk_snoc, Walk.edges_append]; exact List.mem_append_right _ he)
    obtain ⟨init₁, hinit₁⟩ := ih hsub₁
    have hq' : IsBucketSafePath c' w ε k m' (q.transfer H' hsub₂) :=
      (isBucketSafePath_mapLe_transfer_iff hH' hcH' _).mpr
        (by rwa [walk_mapLe_transfer_eq hH' q hsub₂])
    refine ⟨init₁.snoc hq', ?_⟩
    rw [BucketChain.toWalk_snoc, hinit₁,
      walk_transfer_eq_of_eq (BucketChain.toWalk_snoc init hq) hsub,
      walk_transfer_append init.toWalk q _ hsub₁ hsub₂]
end Decidable
end FiniteCountingAndTransfer

section WeakCountingLemma
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

omit [DecidableEq V] in
private lemma exists_chord_pass (pos : V ≃ V) :
    ∀ (B : List (Sym2 V)), B.Nodup → (∀ e ∈ B, e ∈ H.edgeSet) →
      ∃ (endPos : V ≃ V) (walk : ∀ h : V, H.Walk (pos h) (endPos h)),
        (∀ h : V, (walk h).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm)) ∧
        (∀ h : V, ∀ d ∈ (walk h).darts, d.edge ∈ B) ∧
        ∑ h : V, (walk h).darts.length = 2 * B.length := by
  classical
  intro B; induction B generalizing pos with
  | nil =>
    exact fun _ _ ↦ ⟨pos, fun _ ↦ .nil, fun _ ↦ by simp, fun _ _ hd ↦ by simp at hd, by simp⟩
  | cons e B' ih =>
    intro hB_nd hB; rw [List.nodup_cons] at hB_nd
    let u := e.out.1; let v := e.out.2; have he_eq : s(u, v) = e := Quot.out_eq e
    have hadj : H.Adj u v := by
      have he : s(u, v) ∈ H.edgeSet := he_eq.symm ▸ hB e List.mem_cons_self; exact he
    have huv : u ≠ v := hadj.ne; let pos' := pos.trans (Equiv.swap u v)
    obtain ⟨endPos, wR, ih_ch, ih_mem, ih_sum⟩ :=
      ih pos' hB_nd.2 (fun f hf ↦ hB f (List.mem_cons_of_mem _ hf))
    let walk : ∀ h : V, H.Walk (pos h) (endPos h) := fun h ↦
      if hpu : pos h = u then .cons (hpu ▸ hadj) ((wR h).copy (by simp [pos', u, v, hpu]) rfl)
      else if hpv : pos h = v then
        .cons (hpv ▸ hadj.symm) ((wR h).copy (by simp [pos', u, v, hpv]) rfl)
      else (wR h).copy (by simp [pos', Equiv.swap_apply_of_ne_of_ne hpu hpv]) rfl
    refine ⟨endPos, walk, fun h ↦ ?_, fun h d hd ↦ ?_, ?_⟩
    · dsimp only [walk]; split_ifs with hpu hpv
      · rw [Walk.darts_cons, Walk.darts_copy, List.isChain_cons]
        refine ⟨fun d₂ hd₂ hsymm ↦ hB_nd.1 ?_, ih_ch h⟩
        have hm := ih_mem h d₂ (List.mem_of_mem_head? hd₂)
        have hed : d₂.edge = e := by
          have := congrArg Dart.edge hsymm
          simpa [Dart.edge_symm, hpu, Sym2.eq_swap, he_eq] using this
        exact hed ▸ hm
      · rw [Walk.darts_cons, Walk.darts_copy, List.isChain_cons]
        refine ⟨fun d₂ hd₂ hsymm ↦ hB_nd.1 ?_, ih_ch h⟩
        have hm := ih_mem h d₂ (List.mem_of_mem_head? hd₂)
        have hed : d₂.edge = e := by
          have := congrArg Dart.edge hsymm
          simpa [Dart.edge_symm, hpv, Sym2.eq_swap, he_eq] using this
        exact hed ▸ hm
      · rw [Walk.darts_copy]; exact ih_ch h
    · dsimp only [walk] at hd; split_ifs at hd with hpu hpv
      · rw [Walk.darts_cons, Walk.darts_copy, List.mem_cons] at hd
        exact hd.elim (fun hr ↦ List.mem_cons.mpr (Or.inl (by simpa [hr, hpu] using he_eq)))
          (fun hd' ↦ List.mem_cons_of_mem _ (ih_mem h d hd'))
      · rw [Walk.darts_cons, Walk.darts_copy, List.mem_cons] at hd
        exact hd.elim (fun hr ↦ List.mem_cons.mpr (Or.inl (by
            simpa [hr, hpv, Sym2.eq_swap] using he_eq)))
          (fun hd' ↦ List.mem_cons_of_mem _ (ih_mem h d hd'))
      · rw [Walk.darts_copy] at hd; exact List.mem_cons_of_mem _ (ih_mem h d hd)
    · have hlen_eq : ∀ h : V, (walk h).darts.length = (wR h).darts.length +
          (if pos h = u then 1 else if pos h = v then 1 else 0) := fun h ↦ by
        dsimp only [walk]; split_ifs <;> simp [Walk.darts_copy, Nat.add_comm]
      simp_rw [hlen_eq, Finset.sum_add_distrib, ih_sum]
      have hite : ∀ h : V, (if pos h = u then 1 else if pos h = v then 1 else 0) =
          (if h = pos.symm u then 1 else 0) + (if h = pos.symm v then 1 else 0) := fun h ↦ by
        by_cases h1 : h = pos.symm u
        · subst h1; simp [huv]
        · by_cases h2 : h = pos.symm v
          · subst h2; simp [huv.symm]
          · have hpu : pos h ≠ u := fun hu ↦ h1 (pos.eq_symm_apply.mpr hu)
            have hpv : pos h ≠ v := fun hv ↦ h2 (pos.eq_symm_apply.mpr hv)
            simp [h1, h2, hpu, hpv]
      simp_rw [hite, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.length_cons]; omega

omit [Fintype V] in
private lemma pure_chord_safe {c : H.Walk u₀ u₀} {i r : ℕ} {B : List (Sym2 V)}
    (hB_buck : ∀ e ∈ B, inWeightBucket c w i e) {u v : V} {p : H.Walk u v}
    (hch : p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm)) (hmem : ∀ d ∈ p.darts, d.edge ∈ B) :
    IsBucketSafePath c w ((r : ℝ) / (2 : ℝ) ^ i) 1 i p ∧
      nonSpanningCycleDarts c p = p.darts ∧ spanningCycleDarts c p = [] := by
  have hnc : ∀ e ∈ p.edges, e ∉ c.edges := fun e he ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact (inWeightBucket_iff.mp (hB_buck d.edge (hmem d hd))).2.1
  have hoff : nonSpanningCycleDarts c p = p.darts := by
    rw [nonSpanningCycleDarts_def]
    exact List.filter_eq_self.mpr fun d hd ↦ decide_eq_true (hnc d.edge (List.mem_map_of_mem hd))
  have hsp : spanningCycleDarts c p = [] := by
    rw [spanningCycleDarts_def]
    exact List.filter_eq_nil_iff.mpr fun d hd ↦ by simp [hnc d.edge (List.mem_map_of_mem hd)]
  refine ⟨?_, hoff, hsp⟩; rw [isBucketSafePath_def]
  exact ⟨hch, fun d hd ↦ hB_buck d.edge (hmem d (hoff ▸ hd)), 0, [], [],
    by rw [Nat.cast_zero]; positivity, hsp, rfl, rfl, by simp, by simp⟩

private lemma exists_day_rounds (w : V → V → ℝ) {c : H.Walk u₀ u₀} (hc : c.IsHamiltonianCycle)
    (i : ℕ) (B : List (Sym2 V)) (hB_nd : B.Nodup) (hB_buck : ∀ e ∈ B, inWeightBucket c w i e) :
    ∀ (pos : V ≃ V) (r : ℕ),
      ∃ (endPos : V ≃ V) (walk : ∀ h : V, H.Walk (pos h) (endPos h)),
        (∀ h : V, IsBucketSafePath c w ((r : ℝ) / (2 : ℝ) ^ i) 1 i (walk h)) ∧
        ∑ h : V, (nonSpanningCycleDarts c (walk h)).length = 2 * (r + 1) * B.length := by
  have hBH : ∀ e ∈ B, e ∈ H.edgeSet := fun e he ↦ (inWeightBucket_iff.mp (hB_buck e he)).1
  intro pos r; induction r generalizing pos with
  | zero =>
    obtain ⟨endPos, wP, hP_ch, hP_mem, hP_sum⟩ := exists_chord_pass pos B hB_nd hBH
    have hoff_P : ∀ h : V, nonSpanningCycleDarts c (wP h) = (wP h).darts := fun h ↦
      (pure_chord_safe (c := c) (w := w) (r := 0) hB_buck (hP_ch h) (hP_mem h)).2.1
    refine ⟨endPos, wP, fun h ↦ (pure_chord_safe hB_buck (hP_ch h) (hP_mem h)).1, ?_⟩
    simp_rw [hoff_P]; simpa using hP_sum
  | succ r ih =>
    obtain ⟨p₀, wP, hP_ch, hP_mem, hP_sum⟩ := exists_chord_pass pos B hB_nd hBH
    let fwd := cycFwdEquiv hc; obtain ⟨p₁, wR, hR_safe, hR_sum⟩ := ih (p₀.trans fwd)
    let endPos := p₁.trans fwd.symm
    have hempty_end : ∀ h : V, nonSpanningCycleDarts c (wR h) = [] → p₀ h = endPos h :=
      fun h hno ↦ by
        have heq := congrArg Sigma.fst
          (eq_nil_of_isBucketSafePath_of_nonSpanningCycleDarts_eq_nil hc (hR_safe h) hno)
        dsimp only [Equiv.trans_apply] at heq; simpa [endPos, fwd] using congrArg fwd.symm heq
    let mkMid : ∀ h : V, H.Walk (p₀ h) (endPos h) := fun h ↦
      let u := fwd (p₀ h)
      let pre : H.Walk (fwd.symm u) u := (cycFwdWalk hc (fwd.symm u) 1).copy rfl
        (cycFwd_iterate_cycBwd_iterate hc 1 u)
      (pre.append ((wR h).append (cycBwdWalk hc (p₁ h) 1))).copy (by simp [u, fwd]) rfl
    let W : ∀ h : V, H.Walk (pos h) (endPos h) := fun h ↦
      if hno : nonSpanningCycleDarts c (wR h) = [] then (wP h).copy rfl (hempty_end h hno)
      else (wP h).append (mkMid h)
    have hmid_props : ∀ h : V, nonSpanningCycleDarts c (wR h) ≠ [] →
        IsBucketSafePath c w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i) 1 i (mkMid h) ∧
        nonSpanningCycleDarts c (mkMid h) = nonSpanningCycleDarts c (wR h) ∧
        ∃ d tl, (mkMid h).darts = d :: tl ∧ d.edge ∈ c.edges := fun h hno ↦ by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      obtain ⟨hsf, hoff, hhd⟩ := (hR_safe h).sandwich_cycSteps hc hno 1 fun s hs ↦ by
        have h1 : (r : ℝ) / (2 : ℝ) ^ i * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ i = r := by
          rw [Nat.cast_one]; field_simp [hpow.ne']
        have h2 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ i * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ i = (r : ℝ) + 1 := by
          rw [Nat.cast_one]; push_cast; field_simp [hpow.ne']
        rw [h1] at hs; rw [h2]; push_cast; linarith
      obtain ⟨d, tl, hd_eq, hd_c⟩ := hhd le_rfl
      exact ⟨(isBucketSafePath_copy _ _ _).mpr hsf, (nonSpanningCycleDarts_copy _ _ _).trans hoff,
        d, tl, (Walk.darts_copy _ _ _).trans hd_eq, hd_c⟩
    refine ⟨endPos, W, fun h ↦ ?_, ?_⟩
    · obtain ⟨hp_safe, _, hp_sp⟩ := pure_chord_safe (c := c) (w := w) (r := r + 1)
        hB_buck (hP_ch h) (hP_mem h)
      dsimp only [W]; split_ifs with hno
      · exact (isBucketSafePath_copy _ _ _).mpr hp_safe
      · obtain ⟨hm_safe, _, d₀, tl₀, hm_d, hd₀_c⟩ := hmid_props h hno
        rw [isBucketSafePath_def] at hp_safe hm_safe ⊢
        obtain ⟨_, hp_b, _⟩ := hp_safe
        obtain ⟨hm_ch, hm_b, s, fl, bl, hs, hm_sp, hfl, hbl, hfd, hbd⟩ := hm_safe
        have hch_app : ((wP h).append (mkMid h)).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
          rw [Walk.darts_append, isChain_append_iff_last_head]
          refine ⟨hP_ch h, hm_ch, fun h1 h2 hsymm ↦ ?_⟩
          have hhd : (mkMid h).darts.head h2 = d₀ := by simp [hm_d]
          have hlast_b := hB_buck _ (hP_mem h _ (List.getLast_mem h1))
          exact (inWeightBucket_iff.mp hlast_b).2.1
            (by rw [← ((wP h).darts.getLast h1).edge_symm, ← hsymm, hhd]; exact hd₀_c)
        refine ⟨hch_app, fun d hd ↦ ?_, s, fl, bl, hs, ?_, hfl, hbl, hfd, hbd⟩
        · rw [nonSpanningCycleDarts_append] at hd
          exact (List.mem_append.mp hd).elim (hp_b d) (hm_b d)
        · rw [spanningCycleDarts_append, hp_sp, List.nil_append, hm_sp]
    · have hlen_h : ∀ h : V, (nonSpanningCycleDarts c (W h)).length =
          (wP h).darts.length + (nonSpanningCycleDarts c (wR h)).length := fun h ↦ by
        have hp_off := (pure_chord_safe (c := c) (w := w) (r := 0) hB_buck
          (hP_ch h) (hP_mem h)).2.1
        dsimp only [W]; split_ifs with hno
        · rw [nonSpanningCycleDarts_copy, hp_off, hno, List.length_nil, Nat.add_zero]
        · rw [nonSpanningCycleDarts_append, List.length_append, hp_off, (hmid_props h hno).2.1]
      simp_rw [hlen_h, Finset.sum_add_distrib, hP_sum, hR_sum]; ring

private lemma exists_multi_day_hike (w : V → V → ℝ) {c : H.Walk u₀ u₀}
    (hc : c.IsHamiltonianCycle) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∀ M : ℕ, ∃ (endPos : V ≃ V) (chain : ∀ h : V, BucketChain c w (ε / 2) k M h (endPos h)),
      ∑ h : V, (nonSpanningCycleDarts c (chain h).toWalk).length =
        ∑ i ∈ Finset.range M,
          2 * (⌊(ε / 2) * (k : ℝ) * (2 : ℝ) ^ i⌋₊ + 1) * (weightBucketFinset c w i).card
  | 0 => ⟨Equiv.refl V, fun h ↦ .nil h, by simp⟩
  | M + 1 => by
    obtain ⟨posM, chM, hsumM⟩ := exists_multi_day_hike w hc hε k M
    let B := (weightBucketFinset c w M).toList; let t_M := ⌊(ε / 2) * (k : ℝ) * (2 : ℝ) ^ M⌋₊
    have hB_buck : ∀ e ∈ B, inWeightBucket c w M e := fun e he ↦
      mem_weightBucketFinset_iff.mp (Finset.mem_toList.mp he)
    obtain ⟨endPos, wD, hD_safe, hD_sum⟩ :=
      exists_day_rounds w hc M B (Finset.nodup_toList _) hB_buck posM t_M
    have hday_safe : ∀ h : V, IsBucketSafePath c w (ε / 2) k M (wD h) := fun h ↦ by
      have hsf := hD_safe h; rw [isBucketSafePath_def] at hsf ⊢
      obtain ⟨hch, hb, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ := hsf
      have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have h1 : (t_M : ℝ) / (2 : ℝ) ^ M * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ M = t_M := by
        rw [Nat.cast_one]; field_simp [hpow.ne']
      rw [h1] at hs
      exact ⟨hch, hb, s, fl, bl, hs.trans (Nat.floor_le (by positivity)),
        hsp, hfl, hbl, hfd, hbd⟩
    refine ⟨endPos, fun h ↦ (chM h).snoc (hday_safe h), ?_⟩
    simp_rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, List.length_append,
      Finset.sum_add_distrib, hsumM, hD_sum]
    rw [Finset.length_toList, Finset.sum_range_succ]

/-- **Weak Counting Lemma** (Section 5.3): if `4 * ε⁻¹ * |V| ≤ w(H \ C)`, then `H` contains a
bucket-monotone extra-safe `k'`-path for some `k' ≥ k`. -/
theorem exists_isBucketMonotoneExtraSafePathOfLength {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hw_ge : 4 * ε⁻¹ * (Fintype.card V : ℝ) ≤ (H \ cycleSubgraph c).sumEdgeWeights w) :
    ∃ (k' : ℕ) (u v : V) (p : H.Walk u v),
      k ≤ k' ∧ IsBucketMonotoneExtraSafePathOfLength c w ε k k' p := by
  obtain ⟨j, hbucket_sum⟩ := exists_succ_sum_weightBucketFinset_eq_sumEdgeWeights hc
  obtain ⟨endPos, chain, hsum_ch⟩ :=
    exists_multi_day_hike w hc.isHamiltonianCycle hε.le k (j + 1)
  have hsum_ge : (k : ℝ) * (Fintype.card V : ℝ) ≤
      ∑ h : V, ((nonSpanningCycleDarts c (chain h).toWalk).length : ℝ) := by
    rw [← Nat.cast_sum, hsum_ch, Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (ε * (k : ℝ) / 4) * ∑ e ∈ weightBucketFinset c w i, sym2EdgeWeight w e ≤
          ((2 * (⌊(ε / 2) * (k : ℝ) * (2 : ℝ) ^ i⌋₊ + 1) *
            (weightBucketFinset c w i).card : ℕ) : ℝ) := fun i _ ↦ by
      let t_i := ⌊(ε / 2) * (k : ℝ) * (2 : ℝ) ^ i⌋₊
      have ht_gt : (ε / 2) * (k : ℝ) * (2 : ℝ) ^ i < (t_i : ℝ) + 1 := Nat.lt_floor_add_one _
      have he_le : ∀ e ∈ weightBucketFinset c w i,
          (ε * (k : ℝ) / 4) * sym2EdgeWeight w e ≤ 2 * ((t_i : ℝ) + 1) := fun e he ↦ by
        have hlt2 := (inWeightBucket_def c w i e ▸ mem_weightBucketFinset_iff.mp he).2.2
        have hpow : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by ring
        nlinarith [mul_pos hε (Nat.cast_pos.mpr hk)]
      calc (ε * (k : ℝ) / 4) * ∑ e ∈ weightBucketFinset c w i, sym2EdgeWeight w e
          = ∑ e ∈ weightBucketFinset c w i, (ε * (k : ℝ) / 4) * sym2EdgeWeight w e :=
            Finset.mul_sum ..
        _ ≤ ∑ _ ∈ weightBucketFinset c w i, 2 * ((t_i : ℝ) + 1) := Finset.sum_le_sum he_le
        _ = ((2 * (t_i + 1) * (weightBucketFinset c w i).card : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    have htot := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, hbucket_sum] at htot
    have hkn : (k : ℝ) * (Fintype.card V : ℝ) ≤
        (ε * (k : ℝ) / 4) * (H \ cycleSubgraph c).sumEdgeWeights w := by
      have h1 : (ε * (k : ℝ) / 4) * (4 * ε⁻¹ * (Fintype.card V : ℝ)) =
          (k : ℝ) * (Fintype.card V : ℝ) := by field_simp [hε.ne']
      nlinarith [mul_pos hε (Nat.cast_pos.mpr hk)]
    exact hkn.trans htot
  have hne_univ : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hc.card_pos)
  have hsum_univ : ∑ _ ∈ (Finset.univ : Finset V), (k : ℝ) ≤
      ∑ h ∈ (Finset.univ : Finset V), ((nonSpanningCycleDarts c (chain h).toWalk).length : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]; exact hsum_ge
  obtain ⟨h₀, _, hh₀⟩ := Finset.exists_le_of_sum_le hne_univ hsum_univ
  exact ⟨(nonSpanningCycleDarts c (chain h₀).toWalk).length, h₀, endPos h₀,
    (chain h₀).toWalk, Nat.cast_le.mp hh₀,
    (isBucketMonotoneExtraSafePathOfLength_def ..).mpr ⟨rfl, j, chain h₀, rfl⟩⟩
end WeakCountingLemma

section DistinctChords
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

/-- Finite set of undirected non-spanning-cycle edges traversed by a walk `p`. -/
def offCycleEdgeFinset (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) : Finset (Sym2 V) :=
  ((nonSpanningCycleDarts c p).map Dart.edge).toFinset

theorem offCycleEdgeFinset_def (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) :
    offCycleEdgeFinset c p = ((nonSpanningCycleDarts c p).map Dart.edge).toFinset := by rfl

@[simp, grind =] theorem mem_offCycleEdgeFinset_iff {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v}
    {e : Sym2 V} : e ∈ offCycleEdgeFinset c p ↔ e ∈ p.edges ∧ e ∉ c.edges := by
  rw [offCycleEdgeFinset_def, List.mem_toFinset, List.mem_map]
  refine ⟨fun ⟨d, hd, he⟩ ↦ he ▸ mem_edges_of_mem_nonSpanningCycleDarts hd, fun ⟨he, hnc⟩ ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨d, (nonSpanningCycleDarts_def c p).symm ▸ List.mem_filter.mpr ⟨hd, decide_eq_true hnc⟩,
    rfl⟩

/-- **Claim `\label{clm:bmsdistinct}`**: every bucket-monotone safe `k`-path uses `k` pairwise
distinct undirected non-spanning-cycle edges. -/
theorem IsBucketMonotoneSafeKPath.nodup_edges_nonSpanningCycleDarts {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u v : V} {p : H.Walk u v} (hp : IsBucketMonotoneSafeKPath c w ε k p) :
    ((nonSpanningCycleDarts c p).map Dart.edge).Nodup := by
  obtain ⟨hp_len, j, ch, rfl⟩ := isBucketMonotoneSafeKPath_iff.mp hp
  suffices ∀ {m : ℕ} {a b : V} (ch₀ : BucketChain c w ε k m a b),
      (nonSpanningCycleDarts c ch₀.toWalk).length ≤ k →
      ((nonSpanningCycleDarts c ch₀.toWalk).map Dart.edge).Nodup from
    this ch hp_len.le
  intro m a b ch₀; induction ch₀ with
  | nil => intro _; simp
  | @snoc i _ _ _ init q hq ih =>
    intro hlen
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, List.length_append] at hlen
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, List.map_append, List.nodup_append]
    refine ⟨ih (by omega), hq.nodup_edges_nonSpanningCycleDarts hc hε hk hg (by omega),
      fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    obtain ⟨d₁, hd₁, he₁'⟩ := List.mem_map.mp he₁
    obtain ⟨d₂, hd₂, he₂'⟩ := List.mem_map.mp he₂
    obtain ⟨i', hi', hbi'⟩ := init.bucket_lt_of_mem_nonSpanningCycleDarts hd₁
    have hbi : inWeightBucket c w i d₁.edge :=
      (he₂'.trans (heq.symm.trans he₁'.symm)) ▸ (isBucketSafePath_def c w ε k i q ▸ hq).2.1 d₂ hd₂
    have := inWeightBucket_eq_of_inWeightBucket hbi' hbi; omega

/-- Every bucket-monotone safe `k`-path traverses `k` distinct undirected non-spanning-cycle
edges. -/
theorem IsBucketMonotoneSafeKPath.card_offCycleEdgeFinset {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u v : V} {p : H.Walk u v} (hp : IsBucketMonotoneSafeKPath c w ε k p) :
    (offCycleEdgeFinset c p).card = k := by
  rw [offCycleEdgeFinset_def,
    List.toFinset_card_of_nodup (hp.nodup_edges_nonSpanningCycleDarts hc hε hk hg),
    List.length_map, (isBucketMonotoneSafeKPath_iff.mp hp).1]
end DistinctChords
end Papers.arxiv_2305_18647
