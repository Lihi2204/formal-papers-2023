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

public import Papers.arxiv_2305_18647.MaxEdgeWeight

/-!
# Weight Buckets, Bucket-Safe Paths, and the Bucket-Monotone Dispersion Lemma

Formalizes dyadic off-cycle weight buckets (`inWeightBucket`), bucket-safe and extra-safe paths
(`IsBucketSafePath`, `IsBucketExtraSafePath`), Claim `\label{clm:bsmatching}`
(`eq_of_isBucketSafePath_of_nonSpanningCycleDarts_eq`), bucket-monotone `k`-paths (`BucketChain`,
`IsBucketMonotoneSafeKPath`), single-bucket chord distinctness, and Dispersion Lemma
`\label{lem:fulldisp}` (`eq_of_isBucketMonotoneSafeKPath`) from Section 5 of Greg Bodwin
(`arXiv:2305.18647`, lines 1418–1511) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2305_18647
open SimpleGraph
open scoped BigOperators

section WeightBucketsAndDarts
variable {V : Type*} {H : SimpleGraph V} {u₀ : V}

/-- Off-cycle weight bucket `B_i = {e ∈ E(H \ C) | 2 ^ i ≤ w(e) < 2 ^ (i + 1)}`. -/
def inWeightBucket (c : H.Walk u₀ u₀) (w : V → V → ℝ) (i : ℕ) (e : Sym2 V) : Prop :=
  e ∈ (H \ cycleSubgraph c).edgeSet ∧
    (2 : ℝ) ^ i ≤ sym2EdgeWeight w e ∧ sym2EdgeWeight w e < (2 : ℝ) ^ (i + 1)
theorem inWeightBucket_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (i : ℕ) (e : Sym2 V) :
    inWeightBucket c w i e = (e ∈ (H \ cycleSubgraph c).edgeSet ∧
      (2 : ℝ) ^ i ≤ sym2EdgeWeight w e ∧ sym2EdgeWeight w e < (2 : ℝ) ^ (i + 1)) := by rfl
@[simp, grind =] theorem inWeightBucket_iff {c : H.Walk u₀ u₀} {w : V → V → ℝ} {i : ℕ}
    {e : Sym2 V} : inWeightBucket c w i e ↔ e ∈ H.edgeSet ∧ e ∉ c.edges ∧
      (2 : ℝ) ^ i ≤ sym2EdgeWeight w e ∧ sym2EdgeWeight w e < (2 : ℝ) ^ (i + 1) := by
  rw [inWeightBucket_def, mem_edgeSet_sdiff_cycleSubgraph_iff, and_assoc]
theorem inWeightBucket_eq_of_inWeightBucket {c : H.Walk u₀ u₀} {w : V → V → ℝ} {i j : ℕ}
    {e : Sym2 V} (hi : inWeightBucket c w i e) (hj : inWeightBucket c w j e) : i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2, hj.2.1]
  · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2, hi.2.1]
/-- Splitting any walk `p` at index `m` of `p.darts.filter pred`. -/
theorem exists_split_walk_darts_filter_getElem? {u v : V} (pred : H.Dart → Bool)
    (p : H.Walk u v) : ∀ {m : ℕ} {d : H.Dart}, (p.darts.filter pred)[m]? = some d →
      ∃ (p₁ : H.Walk u d.fst) (p₂ : H.Walk d.snd v), p = p₁.append (Walk.cons d.adj p₂) ∧
        p₁.darts.filter pred = (p.darts.filter pred).take m ∧
        p₂.darts.filter pred = (p.darts.filter pred).drop (m + 1) := by
  induction p with
  | nil => intro _ _ h; simp at h
  | @cons a b v hadj q ih =>
    intro m d h; by_cases hp₀ : pred ⟨(a, b), hadj⟩ = true
    · cases m with
      | zero =>
        rw [Walk.darts_cons, List.filter_cons_of_pos hp₀, List.getElem?_cons_zero,
          Option.some.injEq] at h; subst h; exact ⟨.nil, q, rfl, by simp, by simp [hp₀]⟩
      | succ m' =>
        rw [Walk.darts_cons, List.filter_cons_of_pos hp₀, List.getElem?_cons_succ] at h
        obtain ⟨p₁', p₂, hq, ht, hdr⟩ := ih h
        exact ⟨.cons hadj p₁', p₂, by simp [hq], by simp [hp₀, ht], by simp [hp₀, hdr]⟩
    · rw [Walk.darts_cons, List.filter_cons_of_neg hp₀] at h
      obtain ⟨p₁', p₂, hq, ht, hdr⟩ := ih h
      exact ⟨.cons hadj p₁', p₂, by simp [hq], by simp [hp₀, ht], by simp [hp₀, hdr]⟩
section Decidable
variable [DecidableEq V]
/-- Oriented non-spanning-cycle darts (`d.edge ∉ c.edges`) traversed by `p`. -/
def nonSpanningCycleDarts (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) : List H.Dart :=
  p.darts.filter fun d ↦ decide (d.edge ∉ c.edges)
/-- Oriented spanning-cycle darts (`d.edge ∈ c.edges`) traversed by `p`. -/
def spanningCycleDarts (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) : List H.Dart :=
  p.darts.filter fun d ↦ decide (d.edge ∈ c.edges)
theorem nonSpanningCycleDarts_def (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) :
    nonSpanningCycleDarts c p = p.darts.filter fun d ↦ decide (d.edge ∉ c.edges) := by rfl
theorem spanningCycleDarts_def (c : H.Walk u₀ u₀) {u v : V} (p : H.Walk u v) :
    spanningCycleDarts c p = p.darts.filter fun d ↦ decide (d.edge ∈ c.edges) := by rfl
@[simp, grind =] theorem nonSpanningCycleDarts_nil (c : H.Walk u₀ u₀) (u : V) :
    nonSpanningCycleDarts c (.nil : H.Walk u u) = [] := by rfl
@[simp, grind =] theorem spanningCycleDarts_nil (c : H.Walk u₀ u₀) (u : V) :
    spanningCycleDarts c (.nil : H.Walk u u) = [] := by rfl
@[simp] theorem nonSpanningCycleDarts_cons_of_notMem {c : H.Walk u₀ u₀} {u v z : V}
    (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) (p : H.Walk v z) :
    nonSpanningCycleDarts c (.cons hadj p) = ⟨(u, v), hadj⟩ :: nonSpanningCycleDarts c p := by
  simp [nonSpanningCycleDarts, hnot]
@[simp] theorem nonSpanningCycleDarts_cons_of_mem {c : H.Walk u₀ u₀} {u v z : V}
    (hadj : H.Adj u v) (hmem : s(u, v) ∈ c.edges) (p : H.Walk v z) :
    nonSpanningCycleDarts c (.cons hadj p) = nonSpanningCycleDarts c p := by
  simp [nonSpanningCycleDarts, hmem]
@[simp] theorem spanningCycleDarts_cons_of_mem {c : H.Walk u₀ u₀} {u v z : V} (hadj : H.Adj u v)
    (hmem : s(u, v) ∈ c.edges) (p : H.Walk v z) :
    spanningCycleDarts c (.cons hadj p) = ⟨(u, v), hadj⟩ :: spanningCycleDarts c p := by
  simp [spanningCycleDarts, hmem]
@[simp] theorem spanningCycleDarts_cons_of_notMem {c : H.Walk u₀ u₀} {u v z : V}
    (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) (p : H.Walk v z) :
    spanningCycleDarts c (.cons hadj p) = spanningCycleDarts c p := by
  simp [spanningCycleDarts, hnot]
@[simp, grind =] theorem nonSpanningCycleDarts_append (c : H.Walk u₀ u₀) {u v z : V}
    (p : H.Walk u v) (q : H.Walk v z) : nonSpanningCycleDarts c (p.append q) =
      nonSpanningCycleDarts c p ++ nonSpanningCycleDarts c q := by
  simp [nonSpanningCycleDarts, Walk.darts_append]
@[simp, grind =] theorem spanningCycleDarts_append (c : H.Walk u₀ u₀) {u v z : V}
    (p : H.Walk u v) (q : H.Walk v z) :
    spanningCycleDarts c (p.append q) = spanningCycleDarts c p ++ spanningCycleDarts c q := by
  simp [spanningCycleDarts, Walk.darts_append]
theorem nonSpanningCycleDarts_eq_nil_of_edges_subset {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v}
    (hp : ∀ e ∈ p.edges, e ∈ c.edges) : nonSpanningCycleDarts c p = [] :=
  List.filter_eq_nil_iff.mpr fun d hd ↦ by simp [hp d.edge (List.mem_map_of_mem hd)]
theorem spanningCycleDarts_eq_darts_of_edges_subset {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v}
    (hp : ∀ e ∈ p.edges, e ∈ c.edges) : spanningCycleDarts c p = p.darts :=
  List.filter_eq_self.mpr fun d hd ↦ by simp [hp d.edge (List.mem_map_of_mem hd)]
theorem edges_subset_of_nonSpanningCycleDarts_eq_nil {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v}
    (hp : nonSpanningCycleDarts c p = []) : ∀ e ∈ p.edges, e ∈ c.edges := by
  intro e he; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he; by_contra hnot
  have hm : d ∈ nonSpanningCycleDarts c p := List.mem_filter.mpr ⟨hd, decide_eq_true hnot⟩
  rw [hp] at hm; exact List.not_mem_nil hm
theorem mem_edges_of_mem_nonSpanningCycleDarts {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v}
    {d : H.Dart} (hd : d ∈ nonSpanningCycleDarts c p) : d.edge ∈ p.edges ∧ d.edge ∉ c.edges := by
  rw [nonSpanningCycleDarts_def, List.mem_filter] at hd
  exact ⟨List.mem_map_of_mem hd.1, of_decide_eq_true hd.2⟩
end Decidable
end WeightBucketsAndDarts

section BucketSafePaths
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}
/-- Walk `p` is **safe for bucket `B_i`**: non-backtracking, off-cycle darts in `B_i`, and `2 * s`
cycle darts (`s` forward then `s` backward) with `(s : ℝ) ≤ ε * k * 2 ^ i`. -/
def IsBucketSafePath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k i : ℕ) {u v : V}
    (p : H.Walk u v) : Prop :=
  p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) ∧
    (∀ d ∈ nonSpanningCycleDarts c p, inWeightBucket c w i d.edge) ∧
    ∃ (s : ℕ) (fwdList bwdList : List H.Dart),
      (s : ℝ) ≤ ε * (k : ℝ) * (2 : ℝ) ^ i ∧ spanningCycleDarts c p = fwdList ++ bwdList ∧
      fwdList.length = s ∧ bwdList.length = s ∧
      (∀ d ∈ fwdList, IsForwardDart c d) ∧ (∀ d ∈ bwdList, IsBackwardDart c d)
/-- Walk `p` is **extra-safe for bucket `B_i`**: bucket-safe with parameter `ε / 2`. -/
def IsBucketExtraSafePath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k i : ℕ) {u v : V}
    (p : H.Walk u v) : Prop := IsBucketSafePath c w (ε / 2) k i p
theorem isBucketSafePath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k i : ℕ) {u v : V}
    (p : H.Walk u v) : IsBucketSafePath c w ε k i p =
      (p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) ∧
        (∀ d ∈ nonSpanningCycleDarts c p, inWeightBucket c w i d.edge) ∧
        ∃ (s : ℕ) (fwdList bwdList : List H.Dart),
          (s : ℝ) ≤ ε * (k : ℝ) * (2 : ℝ) ^ i ∧ spanningCycleDarts c p = fwdList ++ bwdList ∧
          fwdList.length = s ∧ bwdList.length = s ∧
          (∀ d ∈ fwdList, IsForwardDart c d) ∧ (∀ d ∈ bwdList, IsBackwardDart c d)) := by rfl
@[simp, grind =] theorem isBucketExtraSafePath_iff_half {c : H.Walk u₀ u₀} {ε : ℝ} {k i : ℕ}
    {u v : V} {p : H.Walk u v} :
    IsBucketExtraSafePath c w ε k i p ↔ IsBucketSafePath c w (ε / 2) k i p := by rfl
theorem isBucketSafePath_nil (c : H.Walk u₀ u₀) (w : V → V → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (k i : ℕ) (u : V) : IsBucketSafePath c w ε k i (.nil : H.Walk u u) :=
  ⟨by simp, by simp, 0, [], [], by rw [Nat.cast_zero]; positivity, rfl, rfl, rfl,
    by simp, by simp⟩

/-- Any bucket-safe path with zero non-spanning-cycle darts is the empty walk `.nil`. -/
theorem eq_nil_of_isBucketSafePath_of_nonSpanningCycleDarts_eq_nil {c : H.Walk u₀ u₀}
    (hc : c.IsHamiltonianCycle) {ε : ℝ} {k i : ℕ} {u v : V} {p : H.Walk u v}
    (hp : IsBucketSafePath c w ε k i p) (hno : nonSpanningCycleDarts c p = []) :
    (⟨u, p⟩ : Σ x : V, H.Walk x v) = ⟨v, .nil⟩ := by
  obtain ⟨hch, _, s, fl, bl, _, hsp, hfl, hbl, hfd, hbd⟩ := hp
  have hedges := edges_subset_of_nonSpanningCycleDarts_eq_nil hno
  have hsp' : p.darts = fl ++ bl :=
    (spanningCycleDarts_eq_darts_of_edges_subset hedges).symm.trans hsp
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hlen : p.length = 0 := by rw [← p.length_darts, hsp', List.length_append, hfl, hbl]
    obtain rfl : u = v := p.eq_of_length_eq_zero hlen
    rw [Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hlen)]
  · have hdf_mem : fl[0]'(by omega) ∈ p.darts := hsp' ▸ List.mem_append_left _ (by simp)
    have hdb_mem : bl[0]'(by omega) ∈ p.darts := hsp' ▸ List.mem_append_right _ (by simp)
    rcases forall_isForwardDart_or_forall_isBackwardDart_of_isChain hc hch hedges with hf | hb
    · exact False.elim (not_isForwardDart_and_isBackwardDart hc.isCycle _
        ⟨hf _ hdb_mem, hbd _ (by simp)⟩)
    · exact False.elim (not_isForwardDart_and_isBackwardDart hc.isCycle _
        ⟨hfd _ (by simp), hb _ hdf_mem⟩)

theorem sixteen_mul_eps_mul_pow_lt_card [Fintype V] {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k i : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {e : Sym2 V} (he : inWeightBucket c w i e) :
    16 * ε * (k : ℝ) * (2 : ℝ) ^ i < (Fintype.card V : ℝ) := by
  induction e using Sym2.ind with | _ x y =>
  rw [inWeightBucket_iff, hc.isPosEdgeWeight.sym2EdgeWeight_mk] at he
  have hlt := hc.two_mul_sub_one_mul_weight_lt_card hg he.1 he.2.1
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hring : 2 * ((1 + 4 * ε) * (2 * (k : ℝ)) - 1) = 16 * ε * (k : ℝ) + (4 * (k : ℝ) - 2) := by
    ring
  exact (mul_le_mul_of_nonneg_left he.2.2.1 (by positivity)).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith) (hc.isPosEdgeWeight.pos he.1).le).trans_lt hlt)

private lemma split_first_offCycleDart {c : H.Walk u₀ u₀} {u v : V} {p : H.Walk u v} :
    ∀ {d : H.Dart} {σ : List H.Dart}, nonSpanningCycleDarts c p = d :: σ →
      ∃ (a : H.Walk u d.fst) (r : H.Walk d.snd v), p = a.append (Walk.cons d.adj r) ∧
        (∀ e ∈ a.edges, e ∈ c.edges) ∧ nonSpanningCycleDarts c r = σ ∧
        spanningCycleDarts c p = a.darts ++ spanningCycleDarts c r := by
  induction p with
  | nil => intro _ _ h; simp at h
  | @cons x z v hadj q ih =>
    intro d σ hσ; by_cases hmem : s(x, z) ∈ c.edges
    · rw [nonSpanningCycleDarts_cons_of_mem hadj hmem] at hσ
      obtain ⟨a', r, hq, ha', hr, hsp⟩ := ih hσ
      refine ⟨.cons hadj a', r, by simp [hq],
        fun e he ↦ (List.mem_cons.mp he).elim (fun h ↦ h ▸ hmem) (ha' e), hr, ?_⟩
      rw [spanningCycleDarts_cons_of_mem hadj hmem, hsp, Walk.darts_cons, List.cons_append]
    · rw [nonSpanningCycleDarts_cons_of_notMem hadj hmem] at hσ
      obtain ⟨hd, rfl⟩ := List.cons.inj hσ; subst hd
      exact ⟨.nil, q, rfl, by simp, rfl, spanningCycleDarts_cons_of_notMem hadj hmem q⟩

private lemma eq_of_nonSpanningCycleDarts_eq_of_cycle_sum_lt [Fintype V] {c : H.Walk u₀ u₀}
    (hc : c.IsHamiltonianCycle) :
    ∀ (σ : List H.Dart) {z y : V} {r r' : H.Walk z y},
      r.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) → r'.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) →
      nonSpanningCycleDarts c r = σ → nonSpanningCycleDarts c r' = σ →
      (spanningCycleDarts c r).length + (spanningCycleDarts c r').length < Fintype.card V → r = r'
  | [], _, _, r, r', hr_ch, hr'_ch, hr_σ, hr'_σ, hlen => by
    have hre := edges_subset_of_nonSpanningCycleDarts_eq_nil hr_σ
    have hr'e := edges_subset_of_nonSpanningCycleDarts_eq_nil hr'_σ
    rw [spanningCycleDarts_eq_darts_of_edges_subset hre, Walk.length_darts,
      spanningCycleDarts_eq_darts_of_edges_subset hr'e, Walk.length_darts] at hlen
    exact eq_of_isChain_of_edges_subset_of_length_add_lt hc hr_ch hr'_ch hre hr'e hlen
  | d :: σ, _, _, r, r', hr_ch, hr'_ch, hr_σ, hr'_σ, hlen => by
    obtain ⟨a, r₁, hr_eq, ha_e, hr₁_σ, hr_sp⟩ := split_first_offCycleDart hr_σ
    obtain ⟨a', r₁', hr'_eq, ha'_e, hr₁'_σ, hr'_sp⟩ := split_first_offCycleDart hr'_σ
    rw [hr_sp, hr'_sp, List.length_append, List.length_append, Walk.length_darts,
      Walk.length_darts] at hlen
    rw [hr_eq, Walk.darts_append] at hr_ch; rw [hr'_eq, Walk.darts_append] at hr'_ch
    have ha_eq := eq_of_isChain_of_edges_subset_of_length_add_lt hc hr_ch.left_of_append
      hr'_ch.left_of_append ha_e ha'_e (by omega)
    have hr₁_eq := eq_of_nonSpanningCycleDarts_eq_of_cycle_sum_lt hc σ
      hr_ch.right_of_append.tail hr'_ch.right_of_append.tail hr₁_σ hr₁'_σ (by omega)
    rw [hr_eq, hr'_eq, ha_eq, hr₁_eq]
private lemma prefix_fwd_and_bwd_count {c : H.Walk u₀ u₀} [DecidablePred (IsBackwardDart c)]
    (hc : c.IsHamiltonianCycle) {u z : V} (a : H.Walk u z) (rem fl bl : List H.Dart) (s : ℕ)
    (ha_ch : a.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm)) (ha_e : ∀ e ∈ a.edges, e ∈ c.edges)
    (heq : a.darts ++ rem = fl ++ bl) (hfl : fl.length = s) (hbl : bl.length = s)
    (hfd : ∀ d ∈ fl, IsForwardDart c d) (hbd : ∀ d ∈ bl, IsBackwardDart c d) :
    (∀ d ∈ a.darts, IsForwardDart c d) ∧ a.length + rem.length = 2 * s ∧
      s = (rem.filter fun d ↦ decide (IsBackwardDart c d)).length := by
  have htot : a.length + rem.length = 2 * s := by
    have hl := congrArg List.length heq
    rw [List.length_append, List.length_append, Walk.length_darts, hfl, hbl] at hl; omega
  have htake_all : a.darts = (fl ++ bl).take a.darts.length := by
    simpa only [List.take_left] using congrArg (List.take a.darts.length) heq
  have hle : a.length ≤ s := by
    by_contra! hgt
    have hf0 : fl[0]'(by omega) ∈ a.darts := by
      rw [htake_all, List.take_append, List.take_of_length_le (by rw [Walk.length_darts]; omega)]
      exact List.mem_append_left _ (by simp)
    have hb0 : bl[0]'(by omega) ∈ a.darts := by
      rw [htake_all, List.take_append]; refine List.mem_append_right _ ?_
      have hm : 0 < (bl.take (a.darts.length - fl.length)).length := by
        rw [List.length_take, Walk.length_darts]; omega
      have hmem := List.getElem_mem hm; rwa [List.getElem_take] at hmem
    rcases forall_isForwardDart_or_forall_isBackwardDart_of_isChain hc ha_ch ha_e with hf | hb
    · exact not_isForwardDart_and_isBackwardDart hc.isCycle _ ⟨hf _ hb0, hbd _ (by simp)⟩
    · exact not_isForwardDart_and_isBackwardDart hc.isCycle _ ⟨hfd _ (by simp), hb _ hf0⟩
  have htake_a : a.darts = fl.take a.darts.length := by
    rwa [List.take_append_of_le_length (by rw [Walk.length_darts]; omega)] at htake_all
  refine ⟨fun d hd ↦ hfd d (List.mem_of_mem_take (htake_a ▸ hd)), htot, ?_⟩
  have hdrop := congrArg (List.drop a.darts.length) heq
  rw [List.drop_left, List.drop_append_of_le_length (by rw [Walk.length_darts]; omega)] at hdrop
  rw [hdrop, List.filter_append, List.filter_eq_nil_iff.mpr (fun d hd ↦ by
    simp only [decide_eq_true_eq]; exact fun hb ↦
      not_isForwardDart_and_isBackwardDart hc.isCycle d ⟨hfd d (List.mem_of_mem_drop hd), hb⟩),
    List.nil_append, List.filter_eq_self.mpr (fun d hd ↦ decide_eq_true (hbd d hd)), hbl]
/-- **Claim `\label{clm:bsmatching}`**: bucket-safe paths ending at `y` with the same oriented
non-spanning-cycle dart sequence are equal. -/
theorem eq_of_isBucketSafePath_of_nonSpanningCycleDarts_eq {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k i i' : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {x x' y : V} {q : H.Walk x y} {q' : H.Walk x' y} (hq : IsBucketSafePath c w ε k i q)
    (hq' : IsBucketSafePath c w ε k i' q')
    (hσ : nonSpanningCycleDarts c q = nonSpanningCycleDarts c q') :
    (⟨x, q⟩ : Σ u : V, H.Walk u y) = ⟨x', q'⟩ := by
  classical
  let _ : Fintype V := hc.isHamiltonianCycle.isHamiltonian_tail.fintype
  rcases hσ_cases : nonSpanningCycleDarts c q with _ | ⟨d₁, σ_tail⟩
  · exact (eq_nil_of_isBucketSafePath_of_nonSpanningCycleDarts_eq_nil hc.isHamiltonianCycle hq
      hσ_cases).trans (eq_nil_of_isBucketSafePath_of_nonSpanningCycleDarts_eq_nil
      hc.isHamiltonianCycle hq' (hσ.symm.trans hσ_cases)).symm
  · have hbi : inWeightBucket c w i d₁.edge := hq.2.1 d₁ (by simp [hσ_cases])
    obtain rfl : i = i' := inWeightBucket_eq_of_inWeightBucket hbi
      (hq'.2.1 d₁ (by simp [← hσ, hσ_cases]))
    have h16 := sixteen_mul_eps_mul_pow_lt_card hc hε hk hg hbi
    obtain ⟨hq_ch, _, s, fl, bl, hs, hsp, hfl, hbl, hfd, hbd⟩ := hq
    obtain ⟨hq'_ch, _, s', fl', bl', hs', hsp', hfl', hbl', hfd', hbd'⟩ := hq'
    have hsum_lt : 2 * s + 2 * s' < Fintype.card V := by
      have hpos : 0 < ε * (k : ℝ) * (2 : ℝ) ^ i := by positivity
      exact_mod_cast (by push_cast; linarith : ((2 * s + 2 * s' : ℕ) : ℝ) < (Fintype.card V : ℝ))
    obtain ⟨p₀, r₀, hq_eq, hp₀_e, hr₀_σ, hsp_split⟩ := split_first_offCycleDart hσ_cases
    obtain ⟨p₀', r₀', hq'_eq, hp₀'_e, hr₀'_σ, hsp'_split⟩ :=
      split_first_offCycleDart (hσ.symm.trans hσ_cases)
    rw [hq_eq, Walk.darts_append] at hq_ch; rw [hq'_eq, Walk.darts_append] at hq'_ch
    have hr₀_eq : r₀ = r₀' := eq_of_nonSpanningCycleDarts_eq_of_cycle_sum_lt
      hc.isHamiltonianCycle σ_tail hq_ch.right_of_append.tail hq'_ch.right_of_append.tail
      hr₀_σ hr₀'_σ (by
        have hl₁ := congrArg List.length (hsp_split.symm.trans hsp)
        have hl₂ := congrArg List.length (hsp'_split.symm.trans hsp')
        simp only [List.length_append, hfl, hbl, hfl', hbl'] at hl₁ hl₂; omega)
    obtain ⟨hp₀_fwd, _, hs_eq⟩ := prefix_fwd_and_bwd_count hc.isHamiltonianCycle p₀
      (spanningCycleDarts c r₀) fl bl s hq_ch.left_of_append hp₀_e
      (hsp_split.symm.trans hsp) hfl hbl hfd hbd
    obtain ⟨hp₀'_fwd, _, hs'_eq⟩ := prefix_fwd_and_bwd_count hc.isHamiltonianCycle p₀'
      (spanningCycleDarts c r₀) fl' bl' s' hq'_ch.left_of_append hp₀'_e
      (hr₀_eq ▸ hsp'_split.symm.trans hsp') hfl' hbl' hfd' hbd'
    have hlen_p₀ : p₀.length = p₀'.length := by have := hs_eq.trans hs'_eq.symm; omega
    have hx_end :=
      end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc.isHamiltonianCycle hp₀_fwd
    have hx'_end :=
      end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc.isHamiltonianCycle hp₀'_fwd
    obtain rfl : x = x' := by
      have h := congrArg ((cycFwdEquiv hc.isHamiltonianCycle).symm^[p₀.length])
        (hx_end.symm.trans (hlen_p₀ ▸ hx'_end)); simpa using h
    have hp₀_eq : p₀ = p₀' := (eq_cycFwdWalk_of_forall_isForwardDart
      hc.isHamiltonianCycle hp₀_fwd).trans (eq_cycFwdWalk_copy_of_forall_isForwardDart
        hc.isHamiltonianCycle hp₀'_fwd hlen_p₀.symm hx_end.symm).symm
    rw [hq_eq, hq'_eq, hp₀_eq, hr₀_eq]
/-- Contrapositive form of Claim `\label{clm:bsmatching}`. -/
theorem nonSpanningCycleDarts_ne_of_isBucketSafePath_of_ne {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k i i' : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {x x' y : V} {q : H.Walk x y} {q' : H.Walk x' y} (hq : IsBucketSafePath c w ε k i q)
    (hq' : IsBucketSafePath c w ε k i' q') (hne : (⟨x, q⟩ : Σ u : V, H.Walk u y) ≠ ⟨x', q'⟩) :
    nonSpanningCycleDarts c q ≠ nonSpanningCycleDarts c q' :=
  fun hσ ↦ hne (eq_of_isBucketSafePath_of_nonSpanningCycleDarts_eq hc hε hk hg hq hq' hσ)
end BucketSafePaths

section BucketMonotonePaths
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}
/-- Inductively typed sequence `q_0 ∘ ⋯ ∘ q_{m - 1}` of bucket-safe subwalks. -/
inductive BucketChain (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ) : ℕ → V → V → Type _
  /-- Empty zero-bucket chain at vertex `u`. -/
  | nil (u : V) : BucketChain c w ε k 0 u u
  /-- Append a bucket-`m` safe walk `q : H.Walk v z` to a chain of `m` buckets. -/
  | snoc {m : ℕ} {u v z : V} (init : BucketChain c w ε k m u v) {q : H.Walk v z}
      (hq : IsBucketSafePath c w ε k m q) : BucketChain c w ε k (m + 1) u z
namespace BucketChain
/-- Concatenated walk `q_0 ∘ ⋯ ∘ q_{m - 1}` of a `BucketChain`. -/
def toWalk {c : H.Walk u₀ u₀} {ε : ℝ} {k : ℕ} :
    ∀ {m : ℕ} {u v : V}, BucketChain c w ε k m u v → H.Walk u v
  | 0, _, _, .nil _ => .nil
  | _ + 1, _, _, .snoc init (q := q) _ => init.toWalk.append q
@[simp, grind =] theorem toWalk_nil {c : H.Walk u₀ u₀} {ε : ℝ} {k : ℕ} (u : V) :
    (BucketChain.nil u : BucketChain c w ε k 0 u u).toWalk = .nil := by rfl
@[simp, grind =] theorem toWalk_snoc {c : H.Walk u₀ u₀} {ε : ℝ} {k m : ℕ} {u v z : V}
    (init : BucketChain c w ε k m u v) {q : H.Walk v z} (hq : IsBucketSafePath c w ε k m q) :
    (init.snoc hq).toWalk = init.toWalk.append q := by rfl
/-- Pad a `BucketChain` on the right with `.nil` subwalks by `r` additional buckets. -/
def padRight {c : H.Walk u₀ u₀} {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} :
    ∀ {m : ℕ} {u v : V}, BucketChain c w ε k m u v → ∀ r : ℕ, BucketChain c w ε k (m + r) u v
  | _, _, _, ch, 0 => ch
  | m, _, v, ch, r + 1 => (ch.padRight hε r).snoc (isBucketSafePath_nil c w hε k (m + r) v)
@[simp] theorem toWalk_padRight {c : H.Walk u₀ u₀} {ε : ℝ} (hε : 0 ≤ ε) {k m : ℕ} {u v : V}
    (ch : BucketChain c w ε k m u v) (r : ℕ) : (ch.padRight hε r).toWalk = ch.toWalk := by
  induction r with | zero => rfl | succ _ ih => simp [padRight, ih]
/-- Transport the bucket-count index of a `BucketChain` along an equality `m = m'`. -/
def castLen {c : H.Walk u₀ u₀} {ε : ℝ} {k m m' : ℕ} {u v : V}
    (ch : BucketChain c w ε k m u v) (hm : m = m') : BucketChain c w ε k m' u v := hm ▸ ch
@[simp] theorem toWalk_castLen {c : H.Walk u₀ u₀} {ε : ℝ} {k m m' : ℕ} {u v : V}
    (ch : BucketChain c w ε k m u v) (hm : m = m') : (ch.castLen hm).toWalk = ch.toWalk := by
  subst hm; rfl
theorem bucket_lt_of_mem_nonSpanningCycleDarts {c : H.Walk u₀ u₀} {ε : ℝ} {k m : ℕ} {u v : V}
    (ch : BucketChain c w ε k m u v) {d : H.Dart} (hd : d ∈ nonSpanningCycleDarts c ch.toWalk) :
    ∃ i < m, inWeightBucket c w i d.edge := by
  induction ch with
  | nil => simp at hd
  | @snoc m' _ _ _ init _ hq ih =>
    rw [toWalk_snoc, nonSpanningCycleDarts_append, List.mem_append] at hd
    exact hd.elim (fun h₁ ↦ let ⟨i, hi, hb⟩ := ih h₁; ⟨i, by omega, hb⟩)
      (fun h₂ ↦ ⟨m', by omega, hq.2.1 d h₂⟩)
theorem length_spanningCycleDarts_le_sum {c : H.Walk u₀ u₀} {ε : ℝ} {k m : ℕ} {u v : V}
    (ch : BucketChain c w ε k m u v) : ((spanningCycleDarts c ch.toWalk).length : ℝ) ≤
      ∑ i ∈ Finset.range m, 2 * ε * (k : ℝ) * (2 : ℝ) ^ i := by
  induction ch with
  | nil => simp
  | @snoc m' _ _ _ init q hq ih =>
    rw [toWalk_snoc, spanningCycleDarts_append, List.length_append, Nat.cast_add,
      Finset.sum_range_succ]
    obtain ⟨_, _, s, fl, bl, hs, hsp, hfl, hbl, _, _⟩ := hq
    have hl : (spanningCycleDarts c q).length = 2 * s := by
      rw [hsp, List.length_append, hfl, hbl]; omega
    rw [hl]; push_cast; linarith
end BucketChain
/-- Walk `p` is a **bucket-monotone safe `k`-path** (`k` chords, safe subpaths `q_i`). -/
def IsBucketMonotoneSafeKPath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ)
    {u v : V} (p : H.Walk u v) : Prop :=
  (nonSpanningCycleDarts c p).length = k ∧
    ∃ (j : ℕ) (ch : BucketChain c w ε k (j + 1) u v), ch.toWalk = p
/-- Walk `p` is a **bucket-monotone extra-safe `k`-path**. -/
def IsBucketMonotoneExtraSafeKPath (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ)
    {u v : V} (p : H.Walk u v) : Prop := IsBucketMonotoneSafeKPath c w (ε / 2) k p
theorem isBucketMonotoneSafeKPath_def (c : H.Walk u₀ u₀) (w : V → V → ℝ) (ε : ℝ) (k : ℕ)
    {u v : V} (p : H.Walk u v) : IsBucketMonotoneSafeKPath c w ε k p =
      ((nonSpanningCycleDarts c p).length = k ∧
        ∃ (j : ℕ) (ch : BucketChain c w ε k (j + 1) u v), ch.toWalk = p) := by rfl
@[simp, grind =] theorem isBucketMonotoneSafeKPath_iff {c : H.Walk u₀ u₀} {ε : ℝ} {k : ℕ}
    {u v : V} {p : H.Walk u v} : IsBucketMonotoneSafeKPath c w ε k p ↔
      (nonSpanningCycleDarts c p).length = k ∧
        ∃ (j : ℕ) (ch : BucketChain c w ε k (j + 1) u v), ch.toWalk = p := by rfl
@[simp, grind =] theorem isBucketMonotoneExtraSafeKPath_iff_half {c : H.Walk u₀ u₀} {ε : ℝ}
    {k : ℕ} {u v : V} {p : H.Walk u v} :
    IsBucketMonotoneExtraSafeKPath c w ε k p ↔ IsBucketMonotoneSafeKPath c w (ε / 2) k p := by rfl
end BucketMonotonePaths
section DistinctAndDispersion
variable {V : Type*} {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}

private lemma exists_isCycle_edges_subset_of_isChain_of_not_nodup_support :
    ∀ {a b : V} (R : H.Walk a b), R.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) →
      ¬ R.support.Nodup → ∃ (u : V) (C : H.Walk u u), C.IsCycle ∧ ∀ f ∈ C.edges, f ∈ R.edges
  | _, _, .nil, _, hnd => False.elim (hnd (by simp))
  | a, b, @Walk.cons _ _ _ z _ hadj R', hch, hnd => by
    classical
    by_cases hnd' : R'.support.Nodup
    · rw [Walk.support_cons, List.nodup_cons] at hnd; have ha_mem : a ∈ R'.support := by tauto
      let P : H.Walk z a := R'.takeUntil a ha_mem
      have hP_path : P.IsPath := (Walk.IsPath.mk' hnd').takeUntil ha_mem
      have hnot_P : s(a, z) ∉ P.edges := by
        cases hP_eq : P with
        | nil => exact absurd rfl hadj.ne
        | @cons _ x _ hzx P'' => cases hP''_eq : P'' with
          | nil =>
            have hR'_eq : (Walk.cons hzx .nil).append (R'.dropUntil a ha_mem) = R' := by
              simpa [P, hP_eq, hP''_eq] using R'.take_spec ha_mem
            rw [Walk.cons_append, Walk.nil_append] at hR'_eq
            rw [← hR'_eq, Walk.darts_cons, Walk.darts_cons, List.isChain_cons_cons] at hch
            exact False.elim (hch.1 (by ext <;> rfl))
          | @cons _ y _ hxy Q =>
            have hndP := hP_path.support_nodup
            rw [hP_eq, hP''_eq, Walk.support_cons, List.nodup_cons] at hndP
            rw [Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨fun heq ↦ ?_, fun hm ↦ hndP.1 ((Walk.cons hxy Q).fst_mem_support_of_mem_edges
              (by rw [Sym2.eq_swap]; exact hm))⟩
            rcases Sym2.eq_iff.mp heq with ⟨haz, _⟩ | ⟨hax, _⟩
            · exact absurd haz hadj.ne
            · subst hax; rw [Walk.support_cons, List.nodup_cons] at hndP
              exact hndP.2.1 Q.end_mem_support
      refine ⟨a, .cons hadj P, (Walk.cons_isCycle_iff P hadj).mpr ⟨hP_path, hnot_P⟩, ?_⟩
      exact fun f hf ↦ List.mem_cons.mpr ((List.mem_cons.mp hf).imp id fun hfP ↦
        Walk.edges_takeUntil_subset_edges R' ha_mem hfP)
    · rw [Walk.darts_cons] at hch
      obtain ⟨u, C, hC, hsub⟩ := exists_isCycle_edges_subset_of_isChain_of_not_nodup_support
        R' (List.IsChain.tail hch) hnd'
      exact ⟨u, C, hC, fun f hf ↦ List.mem_cons_of_mem _ (hsub f hf)⟩
private lemma isChain_of_isCycle {u : V} {C : H.Walk u u} (hC : C.IsCycle) :
    C.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
  refine List.isChain_iff_getElem.mpr fun idx hidx hsymm ↦ ?_
  rw [Walk.length_darts] at hidx; have hnd := hC.isTrail.edges_nodup; rw [Walk.edges] at hnd
  have heq : (C.darts.map Dart.edge)[idx]'(by simp; omega) =
      (C.darts.map Dart.edge)[idx + 1]'(by simp; omega) := by simp [hsymm]
  exact absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) heq :
    (⟨idx, by simp; omega⟩ : Fin (C.darts.map Dart.edge).length) = ⟨idx + 1, by simp; omega⟩))
    (by simp)
section DecidableEqV
variable [DecidableEq V]
private lemma false_of_cycle_dart_bounds {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k j : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {u : V} {C : H.Walk u u} (hC : C.IsCycle) {e₀ : Sym2 V} (he₀_C : e₀ ∈ C.edges)
    (hb₀ : inWeightBucket c w j e₀) (D : List H.Dart) (hsub : ∀ e ∈ C.edges, e ∈ D.map Dart.edge)
    (hoff_len : (D.filter fun d ↦ decide (d.edge ∉ c.edges)).length ≤ 2 * k)
    (hcyc_len : ((D.filter fun d ↦ decide (d.edge ∈ c.edges)).length : ℝ) <
      8 * ε * (k : ℝ) * (2 : ℝ) ^ j) : False := by
  let _ : Finite V := hc.isHamiltonianCycle.finite
  have hmax_ge : (2 : ℝ) ^ j ≤ Walk.maxEdgeWeight w C :=
    hb₀.2.1.trans (Walk.le_maxEdgeWeight_of_mem_edges hc.isPosEdgeWeight.symm he₀_C)
  have hmax_pos := Walk.maxEdgeWeight_pos hc.isPosEdgeWeight hC.not_nil (p := C)
  have hcard_filt : ∀ (P : Sym2 V → Prop) [DecidablePred P],
      (C.edges.toFinset.filter P).card ≤ (D.filter fun d ↦ decide (P d.edge)).length := by
    intro P _; refine (Finset.card_le_card fun e he ↦ ?_).trans
      ((List.toFinset_card_le ((D.filter fun d ↦ decide (P d.edge)).map Dart.edge)).trans
        (by simp))
    obtain ⟨heC, hPe⟩ := Finset.mem_filter.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hsub e (List.mem_toFinset.mp heC))
    exact List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨hd, decide_eq_true hPe⟩))
  have hwt_eq := hC.isTrail.sum_toFinset_edges_sym2EdgeWeight hc.isPosEdgeWeight.symm
  rw [← Finset.sum_filter_add_sum_filter_not C.edges.toFinset (fun e ↦ e ∉ c.edges)] at hwt_eq
  have hoff_wt : ∑ e ∈ C.edges.toFinset.filter (fun e ↦ e ∉ c.edges), sym2EdgeWeight w e ≤
      2 * (k : ℝ) * Walk.maxEdgeWeight w C := by
    refine (Finset.sum_le_sum fun e he ↦ Walk.le_maxEdgeWeight_of_mem_edges
      hc.isPosEdgeWeight.symm (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc' := (hcard_filt fun e ↦ e ∉ c.edges).trans hoff_len
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hmax_pos.le
  have hcyc_lt : ∑ e ∈ C.edges.toFinset.filter (fun e ↦ ¬ e ∉ c.edges), sym2EdgeWeight w e <
      8 * ε * (k : ℝ) * Walk.maxEdgeWeight w C := by
    rw [Finset.sum_congr rfl (fun e he ↦ hc.sym2EdgeWeight_eq_one
      (by simpa using (Finset.mem_filter.mp he).2)), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc' : (C.edges.toFinset.filter fun e ↦ ¬ e ∉ c.edges).card ≤
        (D.filter fun d ↦ decide (d.edge ∈ c.edges)).length := by
      simpa [Classical.not_not] using hcard_filt (fun e ↦ ¬ e ∉ c.edges)
    exact ((Nat.cast_le.mpr hc').trans_lt hcyc_len).trans_le
      (mul_le_mul_of_nonneg_left hmax_ge (by positivity))
  have hnorm_gt := (H.coe_lt_weightedGirth_iff w _).mp hg u C hC
  rw [Walk.normalizedWeight_def, lt_div_iff₀ hmax_pos] at hnorm_gt; linarith
/-- Every bucket-safe path with at most `k` off-cycle darts traverses pairwise distinct undirected
off-cycle edges. -/
theorem IsBucketSafePath.nodup_edges_nonSpanningCycleDarts {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k i : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w)
    {x y : V} {q : H.Walk x y} (hq : IsBucketSafePath c w ε k i q)
    (hlen : (nonSpanningCycleDarts c q).length ≤ k) :
    ((nonSpanningCycleDarts c q).map Dart.edge).Nodup := by
  let _ : Fintype V := hc.isHamiltonianCycle.isHamiltonian_tail.fintype
  by_contra hnot_nd
  have hsub : ((nonSpanningCycleDarts c q).map Dart.edge).Sublist q.edges :=
    List.filter_sublist.map Dart.edge
  have hnot_supp : ¬ q.support.Nodup := fun hsupp ↦
    hnot_nd (hsub.nodup (Walk.IsPath.mk' hsupp).isTrail.edges_nodup)
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil (nonSpanningCycleDarts c q)
    fun hnil ↦ hnot_nd (by rw [hnil]; exact List.nodup_nil)
  have h16 := sixteen_mul_eps_mul_pow_lt_card hc hε hk hg (hq.2.1 d₀ hd₀)
  obtain ⟨u, C, hC, hC_sub⟩ :=
    exists_isCycle_edges_subset_of_isChain_of_not_nodup_support q hq.1 hnot_supp
  obtain ⟨_, hbuck, s, fl, bl, hs, hsp, hfl, hbl, _, _⟩ := hq
  have hsp_len : (spanningCycleDarts c q).length = 2 * s := by
    rw [hsp, List.length_append, hfl, hbl]; omega
  have hpos_ek : 0 < ε * (k : ℝ) * (2 : ℝ) ^ i := by positivity
  have hex_chord : ∃ e₁ ∈ C.edges, e₁ ∉ c.edges := by
    by_contra! hall_c
    have hC_sub_sp : C.edges.toFinset ⊆ ((spanningCycleDarts c q).map Dart.edge).toFinset := by
      intro e he; rw [List.mem_toFinset] at he ⊢
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hC_sub e he)
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hd, decide_eq_true (hall_c _ he)⟩)
    have hC_len_lt : C.length < Fintype.card V := by
      have hc₁ := Finset.card_le_card hC_sub_sp
      rw [List.toFinset_card_of_nodup hC.isTrail.edges_nodup, C.length_edges] at hc₁
      have hc₂ := List.toFinset_card_le ((spanningCycleDarts c q).map Dart.edge)
      rw [List.length_map, hsp_len] at hc₂
      have : 2 * s < Fintype.card V := by
        exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) < (Fintype.card V : ℝ))
      omega
    exact hC.not_nil ((eq_of_isChain_of_edges_subset_of_length_add_lt (p := C) (q := .nil)
      hc.isHamiltonianCycle (isChain_of_isCycle hC) (by simp) hall_c (by simp)
      (by simpa using hC_len_lt)) ▸ Walk.Nil.nil)
  obtain ⟨e₁, he₁_C, he₁_nc⟩ := hex_chord
  obtain ⟨d₁, hd₁_q, hd₁_eq⟩ := List.mem_map.mp (hC_sub e₁ he₁_C)
  exact false_of_cycle_dart_bounds hc hε hk hg hC he₁_C
    (hd₁_eq ▸ hbuck d₁ (List.mem_filter.mpr ⟨hd₁_q, decide_eq_true (hd₁_eq ▸ he₁_nc)⟩))
    q.darts hC_sub (by rw [← nonSpanningCycleDarts_def]; omega)
    (by rw [← spanningCycleDarts_def, hsp_len]; push_cast; linarith)
private lemma count_map_edge_take_of_nodup {L : List H.Dart} (hnd : (L.map Dart.edge).Nodup)
    (m idx : ℕ) (hidx : idx < L.length) :
    ((L.take m).map Dart.edge).count L[idx].edge = if idx < m then 1 else 0 := by
  rw [List.map_take]
  have hget : L[idx].edge = (L.map Dart.edge)[idx]'(by simp [hidx]) := (List.getElem_map _).symm
  rw [hget]; split_ifs with hlt
  · refine List.count_eq_one_of_mem ((List.take_sublist m _).nodup hnd) ?_
    have hm : idx < ((L.map Dart.edge).take m).length := by simp [hidx, hlt]
    have := List.getElem_mem hm; rwa [List.getElem_take] at this
  · rw [List.count_eq_zero]; intro hin; obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hin
    rw [List.getElem_take] at hreq; rw [List.length_take] at hr
    have hfin : (⟨r, by omega⟩ : Fin (L.map Dart.edge).length) = ⟨idx, by simp [hidx]⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hreq
    have : r = idx := congrArg Fin.val hfin; omega
private lemma exists_first_diff {α : Type*} :
    ∀ {L₁ L₂ : List α}, L₁.length = L₂.length → L₁ ≠ L₂ →
      ∃ (m : ℕ) (h₁ : m < L₁.length) (h₂ : m < L₂.length), L₁[m] ≠ L₂[m] ∧ L₁.take m = L₂.take m
  | [], [], _, hne => False.elim (hne rfl)
  | a :: t₁, b :: t₂, hlen, hne => by
    classical
    by_cases hab : a = b
    · subst hab; obtain ⟨m, h₁, h₂, hdiff, htake⟩ := exists_first_diff (Nat.succ.inj hlen)
        (fun ht ↦ hne (congrArg (a :: ·) ht))
      exact ⟨m + 1, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, hdiff, by simp [htake]⟩
    · exact ⟨0, by simp, by simp, hab, rfl⟩
private lemma count_edges_eq_count_filter (pred : H.Dart → Bool) {a b : V} (P : H.Walk a b)
    {e : Sym2 V} (hpred : ∀ d : H.Dart, d.edge = e → pred d = true) :
    P.edges.count e = ((P.darts.filter pred).map Dart.edge).count e := by
  rw [Walk.edges]; induction P.darts with
  | nil => rfl
  | cons d l ih =>
    by_cases hde : d.edge = e
    · rw [List.map_cons, List.filter_cons_of_pos (hpred d hde), List.map_cons, hde,
        List.count_cons_self, List.count_cons_self, ih]
    · by_cases hp : pred d = true
      · rw [List.map_cons, List.filter_cons_of_pos hp, List.map_cons,
          List.count_cons_of_ne hde, List.count_cons_of_ne hde, ih]
      · rw [List.map_cons, List.filter_cons_of_neg hp, List.count_cons_of_ne hde, ih]
private lemma filter_bucket_toWalk_snoc {c : H.Walk u₀ u₀} {ε : ℝ} {k j : ℕ} {s x y : V}
    (pred : H.Dart → Bool) (hp_iff : ∀ d : H.Dart, pred d = true ↔ inWeightBucket c w j d.edge)
    (init : BucketChain c w ε k j s x) {q : H.Walk x y} (hq : IsBucketSafePath c w ε k j q) :
    (init.snoc hq).toWalk.darts.filter pred = nonSpanningCycleDarts c q := by
  rw [BucketChain.toWalk_snoc, Walk.darts_append, List.filter_append]
  have hinit_nil : init.toWalk.darts.filter pred = [] := by
    rw [List.filter_eq_nil_iff]; intro d hd; rw [hp_iff]; intro hbj
    obtain ⟨i, hi, hbi⟩ := init.bucket_lt_of_mem_nonSpanningCycleDarts
      (List.mem_filter.mpr ⟨hd, decide_eq_true (inWeightBucket_iff.mp hbj).2.1⟩)
    have := inWeightBucket_eq_of_inWeightBucket hbi hbj; omega
  rw [hinit_nil, List.nil_append, nonSpanningCycleDarts_def]
  refine List.filter_congr fun d hd ↦ ?_
  by_cases hnc : d.edge ∉ c.edges
  · simp [hnc, (hp_iff d).mpr (hq.2.1 d (List.mem_filter.mpr ⟨hd, decide_eq_true hnc⟩))]
  · rw [Classical.not_not] at hnc
    simp [hnc, Bool.eq_false_iff.mpr fun ht ↦ (inWeightBucket_iff.mp ((hp_iff d).mp ht)).2.1 hnc]
/-- **Dispersion Lemma**: `H` cannot contain two distinct bucket-monotone
safe `k`-paths sharing both endpoints `s` and `t`. -/
theorem eq_of_isBucketMonotoneSafeKPath {c : H.Walk u₀ u₀}
    (hc : IsUnitWeightSpanningCycle w c) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hg : (((1 + 4 * ε) * (2 * (k : ℝ)) : ℝ) : EReal) < H.weightedGirth w) {s t : V}
    {p₁ p₂ : H.Walk s t} (hp₁ : IsBucketMonotoneSafeKPath c w ε k p₁)
    (hp₂ : IsBucketMonotoneSafeKPath c w ε k p₂) : p₁ = p₂ := by
  classical
  obtain ⟨hk₁, j₁, ch₁, rfl⟩ := hp₁; obtain ⟨hk₂, j₂, ch₂, rfl⟩ := hp₂
  let chA := ch₁.padRight hε.le (j₂ + 1)
  let chB := (ch₂.padRight hε.le (j₁ + 1)).castLen (Nat.add_comm _ _)
  have hA : chA.toWalk = ch₁.toWalk := ch₁.toWalk_padRight hε.le (j₂ + 1)
  have hB : chB.toWalk = ch₂.toWalk :=
    (BucketChain.toWalk_castLen _ _).trans (ch₂.toWalk_padRight hε.le (j₁ + 1))
  rw [← hA, ← hB]
  suffices ∀ {m : ℕ} {y : V} (a b : BucketChain c w ε k m s y),
      (nonSpanningCycleDarts c a.toWalk).length ≤ k →
      (nonSpanningCycleDarts c b.toWalk).length ≤ k → a.toWalk = b.toWalk from
    this chA chB (by rw [hA, hk₁]) (by rw [hB, hk₂])
  intro m; induction m with
  | zero => intro y a b _ _; cases a; cases b; rfl
  | succ j ih =>
    intro y a b ha_len hb_len
    cases a with | @snoc _ _ x_a _ init_a qa hqa =>
    cases b with | @snoc _ _ x_b _ init_b qb hqb =>
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, List.length_append] at ha_len
    rw [BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, List.length_append] at hb_len
    by_cases hseg : (⟨x_a, qa⟩ : Σ u : V, H.Walk u y) = ⟨x_b, qb⟩
    · injection hseg with hx hq_heq; subst hx; obtain rfl : qa = qb := eq_of_heq hq_heq
      simpa using congrArg (·.append qa) (ih init_a init_b (by omega) (by omega))
    · exfalso
      have hσ_ne := nonSpanningCycleDarts_ne_of_isBucketSafePath_of_ne hc hε hk hg hqa hqb hseg
      let P_a := (init_a.snoc hqa).toWalk; let P_b := (init_b.snoc hqb).toWalk
      have hnd_a := hqa.nodup_edges_nonSpanningCycleDarts hc hε hk hg (by omega)
      have hnd_b := hqb.nodup_edges_nonSpanningCycleDarts hc hε hk hg (by omega)
      let pred : H.Dart → Bool := fun d ↦ decide (inWeightBucket c w j d.edge)
      have hp_iff : ∀ d, pred d = true ↔ inWeightBucket c w j d.edge := fun _ ↦ decide_eq_true_iff
      have hfilt_a := filter_bucket_toWalk_snoc pred hp_iff init_a hqa
      have hfilt_b := filter_bucket_toWalk_snoc pred hp_iff init_b hqb
      have hex_W : ∃ (W : H.Walk s s) (e₀ : Sym2 V), inWeightBucket c w j e₀ ∧
          W.edges.count e₀ = 1 ∧ ∀ f ∈ W.edges, f ∈ P_a.edges ∨ f ∈ P_b.edges := by
        let σ_a := nonSpanningCycleDarts c qa; let σ_b := nonSpanningCycleDarts c qb
        let S_a := (σ_a.map Dart.edge).toFinset; let S_b := (σ_b.map Dart.edge).toFinset
        by_cases hS : S_a = S_b
        · have hlen_eq : σ_a.length = σ_b.length := by
            have hc₁ := List.toFinset_card_of_nodup hnd_a
            have hc₂ := List.toFinset_card_of_nodup hnd_b; rw [List.length_map] at hc₁ hc₂
            exact hc₁.symm.trans ((congrArg Finset.card hS).trans hc₂)
          obtain ⟨m, hm_a, hm_b, hm_ne, htake_eq⟩ := exists_first_diff hlen_eq hσ_ne
          let d_a := σ_a[m]; let d_b := σ_b[m]
          have hda_buck := hqa.2.1 d_a (List.getElem_mem hm_a)
          have hdb_buck := hqb.2.1 d_b (List.getElem_mem hm_b)
          have hda_in_Sb : d_a.edge ∈ σ_b.map Dart.edge := List.mem_toFinset.mp
            (show d_a.edge ∈ S_b from hS ▸ List.mem_toFinset.mpr
              (List.mem_map_of_mem (List.getElem_mem hm_a)))
          obtain ⟨m', hm'_lt, hm'_eq⟩ := List.mem_iff_getElem.mp hda_in_Sb
          rw [List.length_map] at hm'_lt; let d' := σ_b[m']
          have hd'_edge : d'.edge = d_a.edge := by simpa [d'] using hm'_eq
          obtain ⟨A₁, _, hPa_eq, hA₁_take, _⟩ := exists_split_walk_darts_filter_getElem? pred P_a
            (m := m) (d := d_a) (by rw [hfilt_a, List.getElem?_eq_getElem hm_a])
          obtain ⟨B₁, _, hPb_eq, hB₁_take, _⟩ := exists_split_walk_darts_filter_getElem? pred P_b
            (m := m') (d := d') (by rw [hfilt_b, List.getElem?_eq_getElem hm'_lt])
          have hA₁_sub : ∀ f ∈ A₁.edges, f ∈ P_a.edges := fun _ hf ↦
            hPa_eq ▸ Walk.edges_append _ _ ▸ List.mem_append_left _ hf
          have hB₁_sub : ∀ f ∈ B₁.edges, f ∈ P_b.edges := fun _ hf ↦
            hPb_eq ▸ Walk.edges_append _ _ ▸ List.mem_append_left _ hf
          have hA₁_cnt : ∀ e, inWeightBucket c w j e → A₁.edges.count e =
              ((σ_a.take m).map Dart.edge).count e := fun e he ↦ by
            rw [count_edges_eq_count_filter pred A₁ (fun d hd ↦ (hp_iff d).mpr (hd ▸ he)),
              hA₁_take, hfilt_a]
          have hB₁_cnt : ∀ e, inWeightBucket c w j e → B₁.edges.count e =
              ((σ_b.take m').map Dart.edge).count e := fun e he ↦ by
            rw [count_edges_eq_count_filter pred B₁ (fun d hd ↦ (hp_iff d).mpr (hd ▸ he)),
              hB₁_take, hfilt_b]
          rcases (dart_edge_eq_iff d' d_a).mp hd'_edge with hd'_eq | hd'_symm
          · have hm_lt_m' : m < m' := by
              refine lt_of_le_of_ne ?_ fun heq ↦ hm_ne (by subst heq; exact hd'_eq.symm)
              by_contra! hlt_m
              have h1 := count_map_edge_take_of_nodup hnd_b m m' hm'_lt
              have h2 := count_map_edge_take_of_nodup hnd_a m m hm_a
              change ((σ_b.take m).map Dart.edge).count d'.edge = _ at h1
              change ((σ_a.take m).map Dart.edge).count d_a.edge = _ at h2
              simp only [hlt_m, ↓reduceIte, hd'_edge, ← htake_eq] at h1
              simp only [Nat.lt_irrefl, ↓reduceIte] at h2; omega
            refine ⟨A₁.append (B₁.copy rfl (by rw [hd'_eq])).reverse, d_b.edge, hdb_buck, ?_, ?_⟩
            · rw [Walk.edges_append, Walk.edges_reverse, Walk.edges_copy, List.count_append,
                List.count_reverse, hA₁_cnt _ hdb_buck, hB₁_cnt _ hdb_buck, htake_eq,
                count_map_edge_take_of_nodup hnd_b m m hm_b,
                count_map_edge_take_of_nodup hnd_b m' m hm_b]; simp [hm_lt_m']
            · intro f hf; rw [Walk.edges_append, Walk.edges_reverse, Walk.edges_copy,
                List.mem_append, List.mem_reverse] at hf; exact hf.imp (hA₁_sub f) (hB₁_sub f)
          · let B₁' : H.Walk s d_a.snd := B₁.copy rfl (by simp [hd'_symm])
            refine ⟨A₁.append (Walk.cons d_a.adj B₁'.reverse), d_a.edge, hda_buck, ?_, ?_⟩
            · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, Walk.edges_copy,
                show s(d_a.fst, d_a.snd) = d_a.edge from rfl, List.count_append,
                List.count_cons_self, List.count_reverse, hA₁_cnt _ hda_buck, hB₁_cnt _ hda_buck,
                count_map_edge_take_of_nodup hnd_a m m hm_a, ← hd'_edge,
                count_map_edge_take_of_nodup hnd_b m' m' hm'_lt]; simp
            · intro f hf; rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
                Walk.edges_copy, List.mem_append, List.mem_cons, List.mem_reverse] at hf
              rcases hf with hf₁ | rfl | hf₂
              · exact Or.inl (hA₁_sub f hf₁)
              · rw [hPa_eq, Walk.edges_append, Walk.edges_cons]; simp
              · exact Or.inr (hB₁_sub f hf₂)
        · have hex_symm : ∃ e₀, (e₀ ∈ S_a ∧ e₀ ∉ S_b) ∨ (e₀ ∈ S_b ∧ e₀ ∉ S_a) := by
            by_contra! hall; exact hS (Finset.ext fun e ↦ ⟨(hall e).1, (hall e).2⟩)
          let W : H.Walk s s := P_a.append P_b.reverse
          have hW_sub : ∀ f ∈ W.edges, f ∈ P_a.edges ∨ f ∈ P_b.edges := fun f hf ↦ by
            simpa [W, Walk.edges_append, Walk.edges_reverse] using hf
          have hW_cnt : ∀ e, inWeightBucket c w j e → W.edges.count e =
              (σ_a.map Dart.edge).count e + (σ_b.map Dart.edge).count e := fun e hb₀ ↦ by
            rw [Walk.edges_append, Walk.edges_reverse, List.count_append, List.count_reverse,
              count_edges_eq_count_filter pred P_a (fun d hd ↦ (hp_iff d).mpr (hd ▸ hb₀)),
              count_edges_eq_count_filter pred P_b (fun d hd ↦ (hp_iff d).mpr (hd ▸ hb₀)),
              hfilt_a, hfilt_b]
          obtain ⟨e₀, ⟨heA, heB⟩ | ⟨heB, heA⟩⟩ := hex_symm
          · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heA)
            exact ⟨W, d₀.edge, hqa.2.1 d₀ hd₀, by rw [hW_cnt _ (hqa.2.1 d₀ hd₀),
              List.count_eq_one_of_mem hnd_a (List.mem_toFinset.mp heA),
              List.count_eq_zero.mpr fun hm ↦ heB (List.mem_toFinset.mpr hm)], hW_sub⟩
          · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heB)
            exact ⟨W, d₀.edge, hqb.2.1 d₀ hd₀, by rw [hW_cnt _ (hqb.2.1 d₀ hd₀),
              List.count_eq_zero.mpr fun hm ↦ heA (List.mem_toFinset.mpr hm),
              List.count_eq_one_of_mem hnd_b (List.mem_toFinset.mp heB)], hW_sub⟩
      obtain ⟨W, e₀, hb₀, hcnt₁, hW_sub⟩ := hex_W
      obtain ⟨_, C, hC, he₀_C, hC_W, _⟩ := exists_isCycle_of_count_edges_eq_one W hcnt₁
      have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = (2 : ℝ) ^ n - 1 := fun n ↦ by
        induction n with | zero => norm_num | succ _ ihn => rw [Finset.sum_range_succ, ihn]; ring
      have hsum_a := (init_a.snoc hqa).length_spanningCycleDarts_le_sum
      have hsum_b := (init_b.snoc hqb).length_spanningCycleDarts_le_sum
      have hfac : ∑ i ∈ Finset.range (j + 1), 2 * ε * (k : ℝ) * (2 : ℝ) ^ i =
          2 * ε * (k : ℝ) * ((2 : ℝ) ^ (j + 1) - 1) := by simp_rw [← Finset.mul_sum, hgeom]
      rw [hfac] at hsum_a hsum_b
      exact false_of_cycle_dart_bounds hc hε hk hg hC he₀_C hb₀ (P_a.darts ++ P_b.darts)
        (fun e he ↦ by rw [List.map_append, List.mem_append]; exact hW_sub e (hC_W e he))
        (by dsimp only [P_a, P_b]; rw [List.filter_append, List.length_append,
              ← nonSpanningCycleDarts_def, ← nonSpanningCycleDarts_def, BucketChain.toWalk_snoc,
              BucketChain.toWalk_snoc, nonSpanningCycleDarts_append, nonSpanningCycleDarts_append,
              List.length_append, List.length_append]; omega)
        (by rw [List.filter_append, List.length_append, Nat.cast_add, ← spanningCycleDarts_def,
              ← spanningCycleDarts_def]
            have hek : 0 < ε * (k : ℝ) := mul_pos hε (Nat.cast_pos.mpr hk)
            have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
            dsimp only [P_a, P_b]; nlinarith)
end DecidableEqV
end DistinctAndDispersion
end Papers.arxiv_2305_18647
