module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2302_06776.Prelims
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorted Interval Lists, Closed-Form Intersections, and Linear-Time Merging

This module provides the sorted pairwise-disjoint interval list representation `IntervalList L`
for maximal reachable intervals on a segment `e`, proves its 1-to-1 correspondence with
`ProblemInstance.IsMaxIntervalOn`, establishes general cardinality bounds via convexity and
internal-hit injections, and implements exact closed-form `O(1)` intersections `ptIntersect` and
`psiIntersect` together with `O(|A| + |B|)` linear-time merging in `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `IntervalList`: Strictly sorted, pairwise-disjoint list of `SubInterval L`.
* `IntervalList.unionSet`: Geometric union of an `IntervalList` on an `OrientedSegment C`.
* `intersectLinear`, `ptIntersect`, `psiIntersect`: Exact closed-form intersections of half-planes,
  pass-through regions `PT(a, c)`, and single-turn regions `ψ(a, c_a, c_j)` with a target segment.
* `mergeSortedM`, `mapPtListM`, `mapPsiListM`: Linear-time `TimeM ℕ` interval-list operations.

## Main results

* `IntervalList.mem_list_iff_isMaxIntervalOn`: Elements of an `IntervalList` are precisely the
  maximal intervals (`IsMaxIntervalOn`) of its `unionSet`.
* `IntervalList.card_le_of_convex_compl`: Convex complement on `e` implies at most `2` intervals.
* `IntervalList.card_le_of_internal_hits`: Internal-hit injection bound `il.card ≤ B.length + 2`.
* `optToSet_ptIntersect`, `optToSet_psiIntersect`: Exact geometric soundness and completeness.
* `mapPtListM_spec`, `mapPsiListM_spec`, `mergeSortedM_spec`: Linear-time correctness and tick
  bounds in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-- A strictly sorted, pairwise-disjoint list of closed sub-intervals on `[0, L]`. -/
@[ext]
public structure IntervalList (L : ℝ) where
  /-- Underlying ordered list of sub-intervals. -/
  list : List (SubInterval L)
  /-- Strictly separated ordering `a.hi < b.lo` for every earlier `a` and later `b`. -/
  sorted : list.Pairwise (fun a b ↦ a.hi < b.lo)

namespace IntervalList

variable {C : OrientationSet} {L : ℝ}

/-- Empty `IntervalList`. -/
public def empty : IntervalList L :=
  ⟨[], List.Pairwise.nil⟩

/-- Singleton `IntervalList`. -/
public def singleton (iv : SubInterval L) : IntervalList L :=
  ⟨[iv], List.pairwise_singleton _ _⟩

/-- Number of maximal intervals in `il`. -/
public abbrev card (il : IntervalList L) : ℕ := il.list.length

/-- Geometric union of all sub-intervals in `il` along segment `e`. -/
public def unionSet (e : OrientedSegment C) (il : IntervalList e.len) : Set Plane :=
  ⋃ iv ∈ il.list, iv.toSet e

/-- Membership in `il.unionSet e`. -/
public theorem mem_unionSet_iff (e : OrientedSegment C) (il : IntervalList e.len) {p : Plane} :
    p ∈ il.unionSet e ↔ ∃ iv ∈ il.list, p ∈ iv.toSet e := by
  simp only [unionSet, Set.mem_iUnion, exists_prop]

/-- `il.unionSet e` is a subset of `e.toSet`. -/
public theorem unionSet_subset (e : OrientedSegment C) (il : IntervalList e.len) :
    il.unionSet e ⊆ e.toSet := by
  intro p hp
  obtain ⟨iv, _, hpiv⟩ := (il.mem_unionSet_iff e).1 hp
  exact iv.toSet_subset e hpiv

/-- `empty.unionSet e = ∅`. -/
public theorem empty_unionSet (e : OrientedSegment C) :
    (empty : IntervalList e.len).unionSet e = ∅ := by
  ext p; simp [mem_unionSet_iff, empty]

/-- `(singleton iv).unionSet e = iv.toSet e`. -/
public theorem singleton_unionSet (e : OrientedSegment C) (iv : SubInterval e.len) :
    (singleton iv).unionSet e = iv.toSet e := by
  ext p; simp [mem_unionSet_iff, singleton]

/-- The underlying list of `empty` is `[]`. -/
public theorem empty_list {L : ℝ} : (empty : IntervalList L).list = [] := by rfl

/-- The underlying list of `singleton iv` is `[iv]`. -/
public theorem singleton_list {L : ℝ} (iv : SubInterval L) : (singleton iv).list = [iv] := by rfl

/-- The cardinality of `empty` is `0`. -/
public theorem empty_card {L : ℝ} : (empty : IntervalList L).card = 0 := by rfl

/-- The cardinality of `singleton iv` is `1`. -/
public theorem singleton_card {L : ℝ} (iv : SubInterval L) : (singleton iv).card = 1 := by rfl

/-- Helper: any connected sub-interval contained in the union of a strictly separated list must
lie inside a single interval of that list. -/
private theorem subset_single_of_pairwise {e : OrientedSegment C}
    (ls : List (SubInterval e.len)) (hp : ls.Pairwise (fun a b ↦ a.hi < b.lo))
    {iv' : SubInterval e.len} (hsub : iv'.toSet e ⊆ ⋃ iv ∈ ls, iv.toSet e) :
    ∃ iv ∈ ls, iv'.toSet e ⊆ iv.toSet e := by
  induction ls with
  | nil =>
    have h0 := hsub (iv'.point_lo_mem_toSet e)
    simp at h0
  | cons a rest ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨ha_lt, hrest⟩ := hp
    by_cases hhi : iv'.hi ≤ a.hi
    · by_cases hlo : a.lo ≤ iv'.lo
      · exact ⟨a, List.mem_cons_self, (iv'.toSet_subset_iff e a).2 ⟨hlo, hhi⟩⟩
      · exfalso
        have hmem := hsub (iv'.point_lo_mem_toSet e)
        simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at hmem
        obtain ⟨b, rfl | hb, hpb⟩ := hmem
        · obtain ⟨t, ⟨ht1, _⟩, heq⟩ := (b.mem_toSet_iff e).1 hpb
          have := e.point_injective heq; linarith
        · obtain ⟨t, ⟨ht1, _⟩, heq⟩ := (b.mem_toSet_iff e).1 hpb
          have := e.point_injective heq
          have hab := ha_lt b hb
          linarith [a.lo_le_hi]
    · by_cases hlo : a.hi < iv'.lo
      · have hsub_rest : iv'.toSet e ⊆ ⋃ iv ∈ rest, iv.toSet e := by
          intro p hp'
          have hmem := hsub hp'
          simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at hmem ⊢
          obtain ⟨b, rfl | hb, hpb⟩ := hmem
          · exfalso
            obtain ⟨t₁, ⟨ht1, _⟩, rfl⟩ := (iv'.mem_toSet_iff e).1 hp'
            obtain ⟨t₂, ⟨_, ht2⟩, heq⟩ := (b.mem_toSet_iff e).1 hpb
            have := e.point_injective heq; linarith
          · exact ⟨b, hb, hpb⟩
        obtain ⟨iv, hiv, hsub'⟩ := ih hrest hsub_rest
        exact ⟨iv, List.mem_cons_of_mem a hiv, hsub'⟩
      · exfalso
        cases rest with
        | nil =>
          have ht_in : e.point ((a.hi + iv'.hi) / 2) ∈ iv'.toSet e :=
            (iv'.mem_toSet_iff e).2 ⟨(a.hi + iv'.hi) / 2, ⟨by linarith, by linarith⟩, rfl⟩
          have hmem := hsub ht_in
          simp only [Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left] at hmem
          obtain ⟨s, ⟨_, hs2⟩, heq⟩ := (a.mem_toSet_iff e).1 hmem
          have := e.point_injective heq; linarith
        | cons b rest' =>
          have hab : a.hi < b.lo := ha_lt b List.mem_cons_self
          have hb_le : ∀ c ∈ b :: rest', b.lo ≤ c.lo := by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact le_rfl
            · have := (List.pairwise_cons.1 hrest).1 c hc'
              linarith [b.lo_le_hi]
          have ha_lt_m : a.hi < min b.lo iv'.hi := lt_min hab (lt_of_not_ge hhi)
          have ht_in : e.point ((a.hi + min b.lo iv'.hi) / 2) ∈ iv'.toSet e :=
            (iv'.mem_toSet_iff e).2 ⟨(a.hi + min b.lo iv'.hi) / 2,
              ⟨by linarith, by linarith [min_le_right b.lo iv'.hi]⟩, rfl⟩
          have hmem := hsub ht_in
          simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at hmem
          obtain ⟨c, rfl | hc, hpc⟩ := hmem
          · obtain ⟨s, ⟨_, hs2⟩, heq⟩ := (c.mem_toSet_iff e).1 hpc
            have := e.point_injective heq; linarith
          · obtain ⟨s, ⟨hs1, _⟩, heq⟩ := (c.mem_toSet_iff e).1 hpc
            have := e.point_injective heq
            have hbc := hb_le c (List.mem_cons.2 hc)
            linarith [min_le_left b.lo iv'.hi]

/-- Distinct elements of a strictly separated `IntervalList` have disjoint point sets. -/
public theorem disjoint_of_mem_ne {e : OrientedSegment C} (il : IntervalList e.len)
    {a b : SubInterval e.len} (ha : a ∈ il.list) (hb : b ∈ il.list) (hne : a ≠ b) :
    Disjoint (a.toSet e) (b.toSet e) := by
  rw [Set.disjoint_left]
  intro p hpa hpb
  obtain ⟨t₁, ⟨h1l, h1h⟩, rfl⟩ := (a.mem_toSet_iff e).1 hpa
  obtain ⟨t₂, ⟨h2l, h2h⟩, heq⟩ := (b.mem_toSet_iff e).1 hpb
  have ht : t₁ = t₂ := e.point_injective heq
  subst ht
  have hord : a.hi < b.lo ∨ b.hi < a.lo := by
    have hnd : ∀ ls : List (SubInterval e.len), ls.Pairwise (fun x y ↦ x.hi < y.lo) →
        a ∈ ls → b ∈ ls → a ≠ b → a.hi < b.lo ∨ b.hi < a.lo := by
      intro ls hp
      induction ls with
      | nil => intro h; simp at h
      | cons x xs ih =>
        rw [List.pairwise_cons] at hp
        intro h1 h2 hne'
        rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
        · exact absurd rfl hne'
        · exact Or.inl (hp.1 b h2')
        · exact Or.inr (hp.1 a h1')
        · exact ih hp.2 h1' h2' hne'
    exact hnd il.list il.sorted ha hb hne
  rcases hord with h | h <;> linarith

/-- **Exact maximal-interval correspondence**: the entries of `il.list` are precisely the maximal
sub-intervals (`ProblemInstance.IsMaxIntervalOn`) of `il.unionSet e`. -/
public theorem mem_list_iff_isMaxIntervalOn (e : OrientedSegment C) (il : IntervalList e.len)
    (iv : SubInterval e.len) :
    iv ∈ il.list ↔ ProblemInstance.IsMaxIntervalOn (il.unionSet e) iv := by
  rw [ProblemInstance.isMaxIntervalOn_iff]
  constructor
  · intro hiv
    refine ⟨fun p hp ↦ (il.mem_unionSet_iff e).2 ⟨iv, hiv, hp⟩, fun iv' hsub' hle' ↦ ?_⟩
    obtain ⟨iv₂, hiv₂, hsub₂⟩ := subset_single_of_pairwise il.list il.sorted hsub'
    have heq : iv₂ = iv := by
      by_contra hne
      have hdisj := il.disjoint_of_mem_ne hiv₂ hiv hne
      exact Set.disjoint_left.1 hdisj (hsub₂ (hle' (iv.point_lo_mem_toSet e)))
        (iv.point_lo_mem_toSet e)
    subst heq
    have h1 := (SubInterval.toSet_subset_iff e iv₂ iv').1 hle'
    have h2 := (SubInterval.toSet_subset_iff e iv' iv₂).1 hsub₂
    ext <;> linarith
  · intro ⟨hsub, hmax⟩
    obtain ⟨iv₂, hiv₂, hsub₂⟩ := subset_single_of_pairwise il.list il.sorted hsub
    have hsub₂' : iv₂.toSet e ⊆ il.unionSet e :=
      fun p hp ↦ (il.mem_unionSet_iff e).2 ⟨iv₂, hiv₂, hp⟩
    have heq : iv₂ = iv := hmax iv₂ hsub₂' hsub₂
    rwa [← heq]

/-- Helper: adjacent elements in `il.list` satisfy `(il.list[k]).hi < (il.list[k+1]).lo`, and
for any `j < k`, `(il.list[j]).hi < (il.list[k]).lo`. -/
public theorem getElem_hi_lt_lo (il : IntervalList L) {j k : ℕ}
    (hjk : j < k) (hk : k < il.list.length) :
    (il.list[j]'(lt_trans hjk hk)).hi < (il.list[k]'hk).lo :=
  (List.pairwise_iff_getElem.1 il.sorted) j k (lt_trans hjk hk) hk hjk

/-- Midpoint gap between adjacent intervals `il.list[k]` and `il.list[k+1]` lies strictly outside
`il.unionSet e`. -/
public theorem gap_not_mem_unionSet (e : OrientedSegment C) (il : IntervalList e.len)
    {k : ℕ} (hk : k + 1 < il.list.length) :
    let g := ((il.list[k]'(by omega)).hi + (il.list[k + 1]'hk).lo) / 2
    0 ≤ g ∧ g ≤ e.len ∧ (il.list[k]'(by omega)).hi < g ∧ g < (il.list[k + 1]'hk).lo ∧
      e.point g ∉ il.unionSet e := by
  have hlt := il.getElem_hi_lt_lo (j := k) (k := k + 1) (by omega) hk
  have ha0 := (il.list[k]'(by omega)).lo_nonneg
  have halh := (il.list[k]'(by omega)).lo_le_hi
  have hblh := (il.list[k + 1]'hk).lo_le_hi
  have hbhL := (il.list[k + 1]'hk).hi_le
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro hmem
  obtain ⟨iv, hiv, hpg⟩ := (il.mem_unionSet_iff e).1 hmem
  obtain ⟨t, ⟨ht1, ht2⟩, heq⟩ := (iv.mem_toSet_iff e).1 hpg
  have htg : ((il.list[k]'(by omega)).hi + (il.list[k + 1]'hk).lo) / 2 = t :=
    e.point_injective heq
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hiv
  rcases lt_or_ge m (k + 1) with hmk | hkm
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmk) with rfl | hmlt
    · linarith
    · have := il.getElem_hi_lt_lo hmlt (by omega : k < il.list.length)
      linarith
  · rcases eq_or_lt_of_le hkm with rfl | hklt
    · linarith
    · have := il.getElem_hi_lt_lo hklt hm
      linarith

/-- **Convex-complement cardinality bound**: if the complement of `il.unionSet e` on `[0, e.len]`
contains no `x₁ < x₂ < x₃` with `x₁, x₃ ∉ S` and `x₂ ∈ S`, then `il.card ≤ 2`. -/
public theorem card_le_two_of_convex_compl (e : OrientedSegment C) (il : IntervalList e.len)
    (hconv : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ e.len →
      e.point x₁ ∉ il.unionSet e → e.point x₃ ∉ il.unionSet e →
      e.point x₂ ∉ il.unionSet e) :
    il.card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < il.list.length := by change ¬ il.list.length ≤ 2 at hgt; omega
  have ⟨hx1_0, _, h0_lt, hx1_lt, hx1_not⟩ := il.gap_not_mem_unionSet e (k := 0) (by omega)
  have ⟨_, hx3_L, hx3_gt, _, hx3_not⟩ := il.gap_not_mem_unionSet e (k := 1) (by omega)
  let x₁ := ((il.list[0]'(by omega)).hi + (il.list[1]'(by omega)).lo) / 2
  let x₂ := (il.list[1]'(by omega)).lo
  let x₃ := ((il.list[1]'(by omega)).hi + (il.list[2]'h3).lo) / 2
  have hx2_mem : e.point x₂ ∈ il.unionSet e :=
    (il.mem_unionSet_iff e).2 ⟨il.list[1]'(by omega), List.getElem_mem _,
      (il.list[1]'(by omega)).point_lo_mem_toSet e⟩
  exact hconv x₁ x₂ x₃ hx1_0 hx1_lt
    (lt_of_le_of_lt (il.list[1]'(by omega)).lo_le_hi hx3_gt) hx3_L hx1_not hx3_not hx2_mem

/-- **Master internal-hit injection bound** (powers Claim 3 and its linear-merge intermediates):
if `B` is a list of convex sets whose intersections with `e.toSet` lie inside `il.unionSet e`,
and every `x₁ < x₂ < x₃` on `e` with `x₁, x₃ ∉ il.unionSet e` and `x₂ ∈ il.unionSet e` contains
some `x* ∈ (x₁, x₃)` landing in some `s ∈ B`, then `il.card ≤ B.length + 2`. -/
public theorem card_le_of_internal_hits (e : OrientedSegment C) (il : IntervalList e.len)
    (B : List (Set Plane))
    (hB_conv : ∀ s ∈ B, Convex ℝ s)
    (hB_sub : ∀ s ∈ B, s ∩ e.toSet ⊆ il.unionSet e)
    (hhit : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ e.len →
      e.point x₁ ∉ il.unionSet e → e.point x₃ ∉ il.unionSet e →
      e.point x₂ ∈ il.unionSet e →
      ∃ s ∈ B, ∃ x ∈ Set.Ioo x₁ x₃, e.point x ∈ s) :
    il.card ≤ B.length + 2 := by
  by_cases hle2 : il.list.length ≤ 2
  · change il.list.length ≤ B.length + 2; omega
  · have hge3 : 3 ≤ il.list.length := by omega
    let m := il.list.length - 2
    have hstep : ∀ r : Fin m, ∃ (j : Fin B.length) (x : ℝ),
        ((il.list[r.1]'(by omega)).hi + (il.list[r.1 + 1]'(by omega)).lo) / 2 < x ∧
        x < ((il.list[r.1 + 1]'(by omega)).hi + (il.list[r.1 + 2]'(by omega)).lo) / 2 ∧
        e.point x ∈ B[j.1]'j.2 := by
      intro r
      have ⟨hx1_0, _, _, hx1_lt, hx1_not⟩ := il.gap_not_mem_unionSet e (k := r.1) (by omega)
      have ⟨_, hx3_L, hx3_gt, _, hx3_not⟩ := il.gap_not_mem_unionSet e (k := r.1 + 1) (by omega)
      have hx2_mem : e.point (il.list[r.1 + 1]'(by omega)).lo ∈ il.unionSet e :=
        (il.mem_unionSet_iff e).2 ⟨il.list[r.1 + 1]'(by omega), List.getElem_mem _,
          (il.list[r.1 + 1]'(by omega)).point_lo_mem_toSet e⟩
      obtain ⟨s, hsB, x, ⟨hx1, hx3⟩, hxs⟩ := hhit _ _ _ hx1_0 hx1_lt
        (lt_of_le_of_lt (il.list[r.1 + 1]'(by omega)).lo_le_hi hx3_gt) hx3_L
        hx1_not hx3_not hx2_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsB
      exact ⟨⟨j, hj⟩, x, hx1, hx3, hxs⟩
    choose f xstar hx_gt hx_lt hx_mem using hstep
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ hfeq
      by_contra hne
      have hord : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := by
        rcases lt_trichotomy r₁.1 r₂.1 with h | h | h
        · exact Or.inl h
        · exact absurd (Fin.ext h) hne
        · exact Or.inr h
      have hcontra : ∀ a b : Fin m, a.1 < b.1 → f a = f b → False := by
        intro a b hab hfab
        have ⟨hg_0, hg_L, _, _, hg_not⟩ := il.gap_not_mem_unionSet e (k := a.1 + 1) (by omega)
        let g := ((il.list[a.1 + 1]'(by omega)).hi + (il.list[a.1 + 2]'(by omega)).lo) / 2
        have hxa_lt : xstar a < g := hx_lt a
        have hxb_gt : g < xstar b := by
          have h1 := hx_gt b
          have hhi_le : (il.list[a.1 + 1]'(by omega)).hi ≤ (il.list[b.1]'(by omega)).hi := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with heq | hlt
            · have : a.1 + 1 = b.1 := heq
              simp only [this]; exact le_rfl
            · have := il.getElem_hi_lt_lo hlt (by omega : b.1 < il.list.length)
              linarith [(il.list[b.1]'(by omega)).lo_le_hi]
          have hlo_le : (il.list[a.1 + 2]'(by omega)).lo ≤ (il.list[b.1 + 1]'(by omega)).lo := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with heq | hlt
            · have : a.1 + 2 = b.1 + 1 := by omega
              simp only [this]; exact le_rfl
            · have := il.getElem_hi_lt_lo (show a.1 + 2 < b.1 + 1 by omega)
                (by omega : b.1 + 1 < il.list.length)
              linarith [(il.list[a.1 + 2]'(by omega)).lo_le_hi]
          dsimp only [g]
          linarith
        have hdiff_pos : 0 < xstar b - xstar a := by linarith
        let lam := (xstar b - g) / (xstar b - xstar a)
        let mu := (g - xstar a) / (xstar b - xstar a)
        have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdiff_pos)
        have hmu : 0 ≤ mu := div_nonneg (by linarith) (le_of_lt hdiff_pos)
        have hsum : lam + mu = 1 := by
          dsimp only [lam, mu]; rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hdiff_pos)]
        have hg_conv : e.point g = lam • e.point (xstar a) + mu • e.point (xstar b) := by
          ext i
          simp only [OrientedSegment.point_eq_add_smul, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, lam, mu]
          field_simp [ne_of_gt hdiff_pos]
          ring
        have hxa_s : e.point (xstar a) ∈ B[(f a).1]'(f a).2 := hx_mem a
        have hxb_s : e.point (xstar b) ∈ B[(f a).1]'(f a).2 := by
          have := hx_mem b; rwa [← hfab] at this
        have hg_s : e.point g ∈ B[(f a).1]'(f a).2 := by
          rw [hg_conv]
          exact hB_conv _ (List.getElem_mem _) hxa_s hxb_s hlam hmu hsum
        have hg_e : e.point g ∈ e.toSet := (e.mem_toSet_iff).2 ⟨g, ⟨hg_0, hg_L⟩, rfl⟩
        exact hg_not (hB_sub _ (List.getElem_mem _) ⟨hg_s, hg_e⟩)
      rcases hord with h | h
      · exact hcontra r₁ r₂ h hfeq
      · exact hcontra r₂ r₁ h hfeq.symm
    have hcard_le : m ≤ B.length := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
    change il.list.length ≤ B.length + 2
    omega

end IntervalList

/-! ### Linear-time sorting, coalescing, and merging of sub-intervals -/

/-- Helper for `coalesceSorted`: sweep a `.lo`-sorted tail merging overlapping intervals with
current accumulator `cur`. -/
private noncomputable def coalesceAux {L : ℝ} (cur : SubInterval L) :
    List (SubInterval L) → List (SubInterval L)
  | [] => [cur]
  | hd :: tl =>
    let _ := Classical.propDecidable (hd.lo ≤ cur.hi)
    if hd.lo ≤ cur.hi then
      let merged : SubInterval L :=
        ⟨cur.lo, max cur.hi hd.hi, cur.lo_nonneg,
          le_trans cur.lo_le_hi (le_max_left _ _), max_le cur.hi_le hd.hi_le⟩
      coalesceAux merged tl
    else
      cur :: coalesceAux hd tl

/-- `coalesceAux` preserves strict separation when `cur.lo ≤ hd.lo` for all `hd ∈ tl` and `tl` is
`.lo`-sorted. -/
private theorem coalesceAux_pairwise {L : ℝ} (cur : SubInterval L) (tl : List (SubInterval L))
    (hcur : ∀ b ∈ tl, cur.lo ≤ b.lo) (htl : tl.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (coalesceAux cur tl).Pairwise (fun a b ↦ a.hi < b.lo) ∧
    ∀ x ∈ coalesceAux cur tl, cur.lo ≤ x.lo := by
  induction tl generalizing cur with
  | nil =>
    exact ⟨List.pairwise_singleton _ _, fun x hx ↦ by
      simp only [coalesceAux, List.mem_singleton] at hx; rw [hx]⟩
  | cons hd rest ih =>
    rw [List.pairwise_cons] at htl
    unfold coalesceAux
    dsimp only
    split_ifs with h
    · let merged : SubInterval L :=
        ⟨cur.lo, max cur.hi hd.hi, cur.lo_nonneg,
          le_trans cur.lo_le_hi (le_max_left _ _), max_le cur.hi_le hd.hi_le⟩
      exact ih merged (fun b hb ↦ hcur b (List.mem_cons_of_mem hd hb)) htl.2
    · have ⟨hp_rest, hlo_rest⟩ := ih hd htl.1 htl.2
      refine ⟨List.pairwise_cons.2 ⟨fun x hx ↦ lt_of_lt_of_le (lt_of_not_ge h) (hlo_rest x hx),
        hp_rest⟩, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact le_rfl
      · exact le_trans (hcur hd List.mem_cons_self) (hlo_rest x hx')

/-- `coalesceAux` preserves the exact geometric union. -/
private theorem coalesceAux_union {C : OrientationSet} {e : OrientedSegment C}
    (cur : SubInterval e.len) (tl : List (SubInterval e.len))
    (hcur : ∀ b ∈ tl, cur.lo ≤ b.lo) (htl : tl.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (⋃ iv ∈ coalesceAux cur tl, iv.toSet e) = cur.toSet e ∪ ⋃ iv ∈ tl, iv.toSet e := by
  induction tl generalizing cur with
  | nil => simp [coalesceAux]
  | cons hd rest ih =>
    rw [List.pairwise_cons] at htl
    unfold coalesceAux
    dsimp only
    split_ifs with h
    · let merged : SubInterval e.len :=
        ⟨cur.lo, max cur.hi hd.hi, cur.lo_nonneg,
          le_trans cur.lo_le_hi (le_max_left _ _), max_le cur.hi_le hd.hi_le⟩
      have hmerge_set : merged.toSet e = cur.toSet e ∪ hd.toSet e := by
        ext p
        simp only [Set.mem_union, SubInterval.mem_toSet_iff, merged]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          by_cases htc : t ≤ cur.hi
          · exact Or.inl ⟨t, ⟨ht1, htc⟩, rfl⟩
          · exact Or.inr ⟨t, ⟨by linarith, (le_max_iff.1 ht2).resolve_left (by linarith)⟩, rfl⟩
        · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
          · exact ⟨t, ⟨ht1, le_trans ht2 (le_max_left _ _)⟩, rfl⟩
          · exact ⟨t, ⟨le_trans (hcur hd List.mem_cons_self) ht1,
              le_trans ht2 (le_max_right _ _)⟩, rfl⟩
      rw [ih merged (fun b hb ↦ hcur b (List.mem_cons_of_mem hd hb)) htl.2, hmerge_set]
      ext p; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ((h1 | h2) | ⟨iv, hiv, hp⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨hd, Or.inl rfl, h2⟩
        · exact Or.inr ⟨iv, Or.inr hiv, hp⟩
      · rintro (h1 | ⟨iv, rfl | hiv, hp⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hp)
        · exact Or.inr ⟨iv, hiv, hp⟩
    · have hih := ih hd htl.1 htl.2
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ⟨iv, rfl | hiv, hp⟩
        · exact Or.inl hp
        · have hp' : p ∈ ⋃ x ∈ coalesceAux hd rest, x.toSet e :=
            Set.mem_iUnion₂.2 ⟨iv, hiv, hp⟩
          rw [hih] at hp'
          rcases hp' with h1 | h2
          · exact Or.inr ⟨hd, Or.inl rfl, h1⟩
          · obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 h2
            exact Or.inr ⟨x, Or.inr hx, hpx⟩
      · rintro (hp | ⟨iv, rfl | hiv, hp⟩)
        · exact ⟨cur, Or.inl rfl, hp⟩
        · have hp' : p ∈ iv.toSet e ∪ ⋃ x ∈ rest, x.toSet e := Or.inl hp
          rw [← hih] at hp'
          obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hp'
          exact ⟨x, Or.inr hx, hpx⟩
        · have hp' : p ∈ hd.toSet e ∪ ⋃ x ∈ rest, x.toSet e :=
            Or.inr (Set.mem_iUnion₂.2 ⟨iv, hiv, hp⟩)
          rw [← hih] at hp'
          obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hp'
          exact ⟨x, Or.inr hx, hpx⟩

/-- `coalesceAux` does not increase length beyond `tl.length + 1`. -/
private theorem coalesceAux_length_le {L : ℝ} (cur : SubInterval L) (tl : List (SubInterval L)) :
    (coalesceAux cur tl).length ≤ tl.length + 1 := by
  induction tl generalizing cur with
  | nil => simp [coalesceAux]
  | cons hd rest ih =>
    unfold coalesceAux; dsimp only; split_ifs
    · exact le_trans (ih _) (by simp)
    · simp only [List.length_cons]; have := ih hd; omega

/-- Coalesce a `.lo`-sorted list of sub-intervals into a strictly separated `IntervalList L`. -/
public noncomputable def coalesceSorted {L : ℝ} (xs : List (SubInterval L))
    (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo)) : IntervalList L :=
  match xs, hxs with
  | [], _ => IntervalList.empty
  | hd :: tl, h =>
    ⟨coalesceAux hd tl, (coalesceAux_pairwise hd tl (List.pairwise_cons.1 h).1
      (List.pairwise_cons.1 h).2).1⟩

/-- `coalesceSorted` preserves the exact geometric union. -/
public theorem coalesceSorted_unionSet {C : OrientationSet} (e : OrientedSegment C)
    (xs : List (SubInterval e.len)) (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (coalesceSorted xs hxs).unionSet e = ⋃ iv ∈ xs, iv.toSet e := by
  cases xs with
  | nil => simp [coalesceSorted, IntervalList.empty_unionSet]
  | cons hd tl =>
    simp only [coalesceSorted, IntervalList.unionSet]
    rw [coalesceAux_union hd tl (List.pairwise_cons.1 hxs).1 (List.pairwise_cons.1 hxs).2]
    ext p; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
    constructor
    · rintro (h1 | ⟨iv, hiv, hp⟩)
      · exact ⟨hd, Or.inl rfl, h1⟩
      · exact ⟨iv, Or.inr hiv, hp⟩
    · rintro ⟨iv, rfl | hiv, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨iv, hiv, hp⟩

/-- `coalesceSorted` produces at most `xs.length` intervals. -/
public theorem coalesceSorted_card_le {L : ℝ} (xs : List (SubInterval L))
    (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (coalesceSorted xs hxs).card ≤ xs.length := by
  cases xs with
  | nil => simp [coalesceSorted, IntervalList.empty]
  | cons hd tl =>
    change (coalesceAux hd tl).length ≤ tl.length + 1
    exact coalesceAux_length_le hd tl

/-- `TimeM ℕ` wrapper for `coalesceSorted` charging `xs.length + 1` ticks. -/
public noncomputable def coalesceSortedM {L : ℝ} (xs : List (SubInterval L))
    (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo)) : TimeM ℕ (IntervalList L) := do
  TimeM.tick (xs.length + 1)
  pure (coalesceSorted xs hxs)

/-- Specification of `coalesceSortedM`. -/
public theorem coalesceSortedM_spec {L : ℝ} (xs : List (SubInterval L))
    (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (coalesceSortedM xs hxs).ret = coalesceSorted xs hxs ∧
    (coalesceSortedM xs hxs).time = xs.length + 1 := by
  simp [coalesceSortedM]

/-- Two-pointer merge of two `.lo`-sorted lists of sub-intervals. -/
public noncomputable def mergeByLo {L : ℝ} :
    List (SubInterval L) → List (SubInterval L) → List (SubInterval L)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    let _ := Classical.propDecidable (x.lo ≤ y.lo)
    if x.lo ≤ y.lo then
      x :: mergeByLo xs (y :: ys)
    else
      y :: mergeByLo (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Membership in `mergeByLo xs ys`. -/
public theorem mem_mergeByLo_iff {L : ℝ} (xs ys : List (SubInterval L)) (z : SubInterval L) :
    z ∈ mergeByLo xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction mergeByLo xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h ih =>
    simp only [List.mem_cons, ih]; tauto
  | case4 x xs y ys h ih =>
    simp only [List.mem_cons, ih]; tauto

/-- Length of `mergeByLo xs ys`. -/
public theorem mergeByLo_length {L : ℝ} (xs ys : List (SubInterval L)) :
    (mergeByLo xs ys).length = xs.length + ys.length := by
  fun_induction mergeByLo xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h ih => simp [ih]; omega
  | case4 x xs y ys h ih => simp [ih]; omega

/-- `mergeByLo` preserves `.lo`-sortedness. -/
public theorem mergeByLo_pairwise {L : ℝ} (xs ys : List (SubInterval L))
    (hxs : xs.Pairwise (fun a b ↦ a.lo ≤ b.lo))
    (hys : ys.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (mergeByLo xs ys).Pairwise (fun a b ↦ a.lo ≤ b.lo) := by
  fun_induction mergeByLo xs ys with
  | case1 ys => exact hys
  | case2 x xs => exact hxs
  | case3 x xs y ys h ih =>
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz ↦ ?_, ih hxs.2 hys⟩
    rcases (mem_mergeByLo_iff xs (y :: ys) z).1 hz with hzx | hzy
    · exact hxs.1 z hzx
    · rcases List.mem_cons.1 hzy with rfl | hzy'
      · exact h
      · exact le_trans h ((List.pairwise_cons.1 hys).1 z hzy')
  | case4 x xs y ys h ih =>
    rw [List.pairwise_cons] at hys ⊢
    have hyx : y.lo ≤ x.lo := le_of_not_ge h
    refine ⟨fun z hz ↦ ?_, ih hxs hys.2⟩
    rcases (mem_mergeByLo_iff (x :: xs) ys z).1 hz with hzx | hzy
    · rcases List.mem_cons.1 hzx with rfl | hzx'
      · exact hyx
      · exact le_trans hyx ((List.pairwise_cons.1 hxs).1 z hzx')
    · exact hys.1 z hzy

/-- Every strictly separated `IntervalList` is `.lo`-sorted. -/
public theorem IntervalList.pairwise_lo {L : ℝ} (il : IntervalList L) :
    il.list.Pairwise (fun a b ↦ a.lo ≤ b.lo) :=
  il.sorted.imp fun {a _} h ↦ le_trans a.lo_le_hi (le_of_lt h)

/-- Linear-time `TimeM ℕ` merge of two `IntervalList`s into their exact union `IntervalList`. -/
public noncomputable def mergeSortedM {L : ℝ} (il₁ il₂ : IntervalList L) :
    TimeM ℕ (IntervalList L) := do
  TimeM.tick (il₁.card + il₂.card + 1)
  let merged := mergeByLo il₁.list il₂.list
  coalesceSortedM merged (mergeByLo_pairwise il₁.list il₂.list il₁.pairwise_lo il₂.pairwise_lo)

/-- Correctness and exact linear tick bound for `mergeSortedM`. -/
public theorem mergeSortedM_spec {C : OrientationSet} (e : OrientedSegment C)
    (il₁ il₂ : IntervalList e.len) :
    (mergeSortedM il₁ il₂).ret.unionSet e = il₁.unionSet e ∪ il₂.unionSet e ∧
    (mergeSortedM il₁ il₂).time = 2 * (il₁.card + il₂.card) + 2 := by
  unfold mergeSortedM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
    coalesceSortedM_spec, mergeByLo_length]
  refine ⟨?_, by change (il₁.list.length + il₂.list.length + 1) +
      (il₁.list.length + il₂.list.length + 1) =
      2 * (il₁.list.length + il₂.list.length) + 2; omega⟩
  rw [coalesceSorted_unionSet]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion, IntervalList.mem_unionSet_iff, mem_mergeByLo_iff,
    exists_prop]
  constructor
  · rintro ⟨iv, h1 | h2, hp⟩
    · exact Or.inl ⟨iv, h1, hp⟩
    · exact Or.inr ⟨iv, h2, hp⟩
  · rintro (⟨iv, h1, hp⟩ | ⟨iv, h2, hp⟩)
    · exact ⟨iv, Or.inl h1, hp⟩
    · exact ⟨iv, Or.inr h2, hp⟩

/-- A list of sub-intervals is `.lo`-unimodal if it splits into a nonincreasing prefix and a
nondecreasing suffix by `.lo`. -/
public def IsUnimodalLo {L : ℝ} (xs : List (SubInterval L)) : Prop :=
  ∃ pref suf : List (SubInterval L),
    xs = pref ++ suf ∧
    pref.Pairwise (fun a b ↦ b.lo ≤ a.lo) ∧
    suf.Pairwise (fun a b ↦ a.lo ≤ b.lo)

/-- Linear-time splitting of a list into its maximal nonincreasing `.lo` prefix and remaining
suffix. -/
public noncomputable def splitDecInc {L : ℝ} :
    List (SubInterval L) → List (SubInterval L) × List (SubInterval L)
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let _ := Classical.propDecidable (b.lo ≤ a.lo)
    if b.lo ≤ a.lo then
      let ps := splitDecInc (b :: rest)
      (a :: ps.1, ps.2)
    else
      ([a], b :: rest)

/-- `splitDecInc` partitions `xs` with `pref ++ suf = xs` and `pref` nonincreasing in `.lo`. -/
public theorem splitDecInc_spec {L : ℝ} (xs : List (SubInterval L)) :
    let ps := splitDecInc xs
    ps.1 ++ ps.2 = xs ∧
    ps.1.Pairwise (fun a b ↦ b.lo ≤ a.lo) ∧
    (IsUnimodalLo xs → ps.2.Pairwise (fun a b ↦ a.lo ≤ b.lo)) := by
  induction xs with
  | nil =>
    exact ⟨rfl, List.Pairwise.nil, fun _ ↦ List.Pairwise.nil⟩
  | cons a tl ih =>
    cases tl with
    | nil =>
      exact ⟨rfl, List.pairwise_singleton _ _, fun _ ↦ List.Pairwise.nil⟩
    | cons b rest =>
      unfold splitDecInc
      dsimp only
      split_ifs with h
      · obtain ⟨happ, hp, hs⟩ := ih
        refine ⟨by simp [happ], ?_, fun huni ↦ hs ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, hp⟩
          have hb_head : ∀ ys : List (SubInterval L),
              (splitDecInc (b :: ys)).1 ≠ [] ∧
              ∀ hne, (splitDecInc (b :: ys)).1.head hne = b := by
            intro ys
            cases ys with
            | nil => simp [splitDecInc]
            | cons c cs => unfold splitDecInc; dsimp only; split_ifs <;> simp
          obtain ⟨hne, hhd⟩ := hb_head rest
          cases hps : (splitDecInc (b :: rest)).1 with
          | nil => exact absurd hps hne
          | cons u us =>
            have hu : u = b := by have := hhd (by rw [hps]; simp); simpa [hps] using this
            subst hu
            rw [hps] at hz hp
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact h
            · exact le_trans ((List.pairwise_cons.1 hp).1 z hz') h
        · obtain ⟨pref, suf, heq, hpref, hsuf⟩ := huni
          cases pref with
          | nil =>
            cases suf with
            | nil => simp at heq
            | cons u us =>
              simp only [List.nil_append, List.cons.injEq] at heq
              exact ⟨[], us, heq.2, List.Pairwise.nil, (List.pairwise_cons.1 hsuf).2⟩
          | cons u us =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact ⟨us, suf, heq.2, (List.pairwise_cons.1 hpref).2, hsuf⟩
      · refine ⟨rfl, List.pairwise_singleton _ _, fun huni ↦ ?_⟩
        obtain ⟨pref, suf, heq, hpref, hsuf⟩ := huni
        cases pref with
        | nil =>
          simp only [List.nil_append] at heq
          rw [← heq] at hsuf
          exact (List.pairwise_cons.1 hsuf).2
        | cons u us =>
          cases us with
          | nil =>
            simp only [List.singleton_append, List.cons.injEq] at heq
            rwa [← heq.2] at hsuf
          | cons v vs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            have hba : b.lo ≤ a.lo := by
              rw [heq.1, heq.2.1]
              exact (List.pairwise_cons.1 hpref).1 v List.mem_cons_self
            exact absurd hba h

/-- Linear-time conversion of a `.lo`-unimodal list into an exact `IntervalList L`. -/
public noncomputable def unimodalToIntervalListM {L : ℝ} (xs : List (SubInterval L))
    (huni : IsUnimodalLo xs) : TimeM ℕ (IntervalList L) := do
  TimeM.tick (2 * xs.length + 2)
  let ps := splitDecInc xs
  let pRev := ps.1.reverse
  let hpRev : pRev.Pairwise (fun a b ↦ a.lo ≤ b.lo) :=
    List.pairwise_reverse.2 (splitDecInc_spec xs).2.1
  let hs : ps.2.Pairwise (fun a b ↦ a.lo ≤ b.lo) :=
    (splitDecInc_spec xs).2.2 huni
  let merged := mergeByLo pRev ps.2
  coalesceSortedM merged (mergeByLo_pairwise pRev ps.2 hpRev hs)

/-- Correctness and linear tick bound `3 * xs.length + 3` for `unimodalToIntervalListM`. -/
public theorem unimodalToIntervalListM_spec {C : OrientationSet} (e : OrientedSegment C)
    (xs : List (SubInterval e.len)) (huni : IsUnimodalLo xs) :
    (unimodalToIntervalListM xs huni).ret.unionSet e = (⋃ iv ∈ xs, iv.toSet e) ∧
    (unimodalToIntervalListM xs huni).ret.card ≤ xs.length ∧
    (unimodalToIntervalListM xs huni).time = 3 * xs.length + 3 := by
  have hps := splitDecInc_spec xs
  have hlen : (splitDecInc xs).1.length + (splitDecInc xs).2.length = xs.length := by
    rw [← List.length_append, hps.1]
  unfold unimodalToIntervalListM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
    coalesceSortedM_spec, mergeByLo_length, List.length_reverse]
  refine ⟨?_, ?_, by omega⟩
  · rw [coalesceSorted_unionSet]
    ext p
    simp only [Set.mem_iUnion, mem_mergeByLo_iff, List.mem_reverse, exists_prop]
    constructor
    · rintro ⟨iv, h1 | h2, hp⟩
      · exact ⟨iv, hps.1 ▸ List.mem_append_left _ h1, hp⟩
      · exact ⟨iv, hps.1 ▸ List.mem_append_right _ h2, hp⟩
    · rintro ⟨iv, hiv, hp⟩
      rw [← hps.1, List.mem_append] at hiv
      exact ⟨iv, hiv, hp⟩
  · have hcl := coalesceSorted_card_le
      (mergeByLo (splitDecInc xs).1.reverse (splitDecInc xs).2)
      (mergeByLo_pairwise _ _ (List.pairwise_reverse.2 hps.2.1) (hps.2.2 huni))
    rw [mergeByLo_length, List.length_reverse] at hcl
    exact le_trans hcl (le_of_eq hlen)

/-- Helper: filtering a pairwise-ordered list preserves `List.Pairwise`. -/
private theorem filterMap_pairwise_of_rel {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β} {xs : List α} (hxs : xs.Pairwise R)
    (hf : ∀ a b x y, R a b → f a = some x → f b = some y → S x y) :
    (xs.filterMap f).Pairwise S := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hxs
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact ih hxs.2
    | some x =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih hxs.2⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.1 hy
      exact hf a b x y (hxs.1 b hb) hfa hfb

/-- Helper: splitting a `Pairwise R` list by a monotone boolean predicate `P` (where `R a b` and
`P b` imply `P a`, i.e., `P` holds on a prefix and fails on a suffix). -/
private theorem exists_split_prefix_suffix {α : Type*} {R : α → α → Prop} (P : α → Prop)
    {xs : List α} (hxs : xs.Pairwise R)
    (hmono : ∀ a b, R a b → P b → P a) :
    ∃ pref suf : List α, xs = pref ++ suf ∧
      (∀ a ∈ pref, P a) ∧ (∀ b ∈ suf, ¬ P b) ∧
      pref.Pairwise R ∧ suf.Pairwise R := by
  classical
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp, by simp, List.Pairwise.nil, List.Pairwise.nil⟩
  | cons a rest ih =>
    rw [List.pairwise_cons] at hxs
    by_cases ha : P a
    · obtain ⟨pref, suf, heq, hp, hs, hpr, hsr⟩ := ih hxs.2
      refine ⟨a :: pref, suf, by simp [heq], fun x hx ↦ ?_, hs, ?_, hsr⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact ha
        · exact hp x hx'
      · exact List.pairwise_cons.2 ⟨fun x hx ↦ hxs.1 x (heq ▸ List.mem_append_left _ hx), hpr⟩
    · refine ⟨[], a :: rest, rfl, by simp, fun x hx ↦ ?_, List.Pairwise.nil,
        List.pairwise_cons.2 hxs⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha
      · intro hpx; exact ha (hmono a x (hxs.1 x hx') hpx)

/-- **Master unimodality criterion**: if `f : SubInterval L₁ → Option (SubInterval L₂)` produces
intervals whose `.lo` equals `max c₀ (max (g₁ a) (g₂ a))` where `g₁` and `g₂` are each monotone
(either nondecreasing or nonincreasing) along `a.hi < b.lo`, then `il.list.filterMap f` is
`.lo`-unimodal (`IsUnimodalLo`). -/
public theorem unimodalLo_of_max_two_monotone {L₁ L₂ : ℝ} (il : IntervalList L₁)
    (f : SubInterval L₁ → Option (SubInterval L₂))
    (c₀ : ℝ) (g₁ g₂ : SubInterval L₁ → ℝ)
    (hg₁ : (∀ a b : SubInterval L₁, a.hi < b.lo → g₁ a ≤ g₁ b) ∨
      (∀ a b : SubInterval L₁, a.hi < b.lo → g₁ b ≤ g₁ a))
    (hg₂ : (∀ a b : SubInterval L₁, a.hi < b.lo → g₂ a ≤ g₂ b) ∨
      (∀ a b : SubInterval L₁, a.hi < b.lo → g₂ b ≤ g₂ a))
    (hlo : ∀ a iv, f a = some iv → iv.lo = max c₀ (max (g₁ a) (g₂ a))) :
    IsUnimodalLo (il.list.filterMap f) := by
  classical
  have hdec_inc : ∀ (u v : SubInterval L₁ → ℝ),
      (∀ a b : SubInterval L₁, a.hi < b.lo → u b ≤ u a) →
      (∀ a b : SubInterval L₁, a.hi < b.lo → v a ≤ v b) →
      (∀ a iv, f a = some iv → iv.lo = max c₀ (max (u a) (v a))) →
      IsUnimodalLo (il.list.filterMap f) := by
    intro u v hu hv hlo'
    obtain ⟨pref, suf, heq, hp, hs, hpr, hsr⟩ :=
      exists_split_prefix_suffix (fun a ↦ v a ≤ u a) il.sorted
        (fun a b hab hvb ↦ le_trans (hv a b hab) (le_trans hvb (hu a b hab)))
    refine ⟨pref.filterMap f, suf.filterMap f, by rw [heq, List.filterMap_append], ?_, ?_⟩
    · have hp_pair : pref.Pairwise (fun a b ↦ a.hi < b.lo ∧ v a ≤ u a ∧ v b ≤ u b) := by
        rw [List.pairwise_iff_getElem] at hpr ⊢
        intro i j hi hj hij
        exact ⟨hpr i j hi hj hij, hp _ (List.getElem_mem _), hp _ (List.getElem_mem _)⟩
      exact filterMap_pairwise_of_rel hp_pair fun a b x y ⟨hab, hva, hvb⟩ hfa hfb ↦ by
        rw [hlo' a x hfa, hlo' b y hfb, max_eq_left hva, max_eq_left hvb]
        exact max_le_max_left c₀ (hu a b hab)
    · have hs_pair : suf.Pairwise (fun a b ↦ a.hi < b.lo ∧ u a ≤ v a ∧ u b ≤ v b) := by
        rw [List.pairwise_iff_getElem] at hsr ⊢
        intro i j hi hj hij
        exact ⟨hsr i j hi hj hij, le_of_not_ge (hs _ (List.getElem_mem _)),
          le_of_not_ge (hs _ (List.getElem_mem _))⟩
      exact filterMap_pairwise_of_rel hs_pair fun a b x y ⟨hab, hua, hub⟩ hfa hfb ↦ by
        rw [hlo' a x hfa, hlo' b y hfb, max_eq_right hua, max_eq_right hub]
        exact max_le_max_left c₀ (hv a b hab)
  rcases hg₁ with hg1_inc | hg1_dec <;> rcases hg₂ with hg2_inc | hg2_dec
  · refine ⟨[], il.list.filterMap f, rfl, List.Pairwise.nil, ?_⟩
    exact filterMap_pairwise_of_rel il.sorted fun a b x y hab hfa hfb ↦ by
      rw [hlo a x hfa, hlo b y hfb]
      exact max_le_max_left c₀ (max_le_max (hg1_inc a b hab) (hg2_inc a b hab))
  · exact hdec_inc g₂ g₁ hg2_dec hg1_inc (fun a iv h ↦ by rw [hlo a iv h, max_comm (g₁ a)])
  · exact hdec_inc g₁ g₂ hg1_dec hg2_inc hlo
  · refine ⟨il.list.filterMap f, [], (List.append_nil _).symm, ?_, List.Pairwise.nil⟩
    exact filterMap_pairwise_of_rel il.sorted fun a b x y hab hfa hfb ↦ by
      rw [hlo a x hfa, hlo b y hfb]
      exact max_le_max_left c₀ (max_le_max (hg1_dec a b hab) (hg2_dec a b hab))

/-! ### Closed-form linear inequality intersections and 1-variable Fourier–Motzkin -/

/-- Geometric point set of an optional sub-interval on `e`. -/
public def optToSet {C : OrientationSet} (e : OrientedSegment C)
    (o : Option (SubInterval e.len)) : Set Plane :=
  match o with
  | none => ∅
  | some iv => iv.toSet e

/-- Membership in `optToSet e o`. -/
public theorem mem_optToSet_iff {C : OrientationSet} (e : OrientedSegment C)
    (o : Option (SubInterval e.len)) {p : Plane} :
    p ∈ optToSet e o ↔ ∃ iv, o = some iv ∧ p ∈ iv.toSet e := by
  cases o <;> simp [optToSet]

@[simp]
public theorem optToSet_some {C : OrientationSet} (e : OrientedSegment C)
    (iv : SubInterval e.len) : optToSet e (some iv) = iv.toSet e := by rfl

@[simp]
public theorem optToSet_none {C : OrientationSet} (e : OrientedSegment C) :
    optToSet e none = ∅ := by rfl

/-- Intersect two optional sub-intervals on `[0, L]`. -/
public noncomputable def intersectOption {L : ℝ} (o₁ o₂ : Option (SubInterval L)) :
    Option (SubInterval L) :=
  match o₁, o₂ with
  | some iv₁, some iv₂ =>
    let lo := max iv₁.lo iv₂.lo
    let hi := min iv₁.hi iv₂.hi
    let _ := Classical.propDecidable (lo ≤ hi)
    if h : lo ≤ hi then
      some ⟨lo, hi, le_trans iv₁.lo_nonneg (le_max_left _ _), h,
        le_trans (min_le_left _ _) iv₁.hi_le⟩
    else
      none
  | _, _ => none

/-- Exact point-set intersection for `intersectOption`. -/
public theorem optToSet_intersectOption {C : OrientationSet} (e : OrientedSegment C)
    (o₁ o₂ : Option (SubInterval e.len)) :
    optToSet e (intersectOption o₁ o₂) = optToSet e o₁ ∩ optToSet e o₂ := by
  cases o₁ with
  | none => simp [intersectOption, optToSet]
  | some iv₁ =>
    cases o₂ with
    | none => simp [intersectOption, optToSet]
    | some iv₂ =>
      unfold intersectOption
      dsimp only
      split_ifs with h
      · ext p
        simp only [optToSet, Set.mem_inter_iff, SubInterval.mem_toSet_iff]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact ⟨⟨t, ⟨le_trans (le_max_left _ _) ht1, le_trans ht2 (min_le_left _ _)⟩, rfl⟩,
            ⟨t, ⟨le_trans (le_max_right _ _) ht1, le_trans ht2 (min_le_right _ _)⟩, rfl⟩⟩
        · rintro ⟨⟨t₁, ⟨h1l, h1h⟩, rfl⟩, ⟨t₂, ⟨h2l, h2h⟩, heq⟩⟩
          have ht := e.point_injective heq
          subst ht
          exact ⟨t₁, ⟨max_le h1l h2l, le_min h1h h2h⟩, rfl⟩
      · ext p
        simp only [optToSet, Set.mem_empty_iff_false, Set.mem_inter_iff, SubInterval.mem_toSet_iff,
          false_iff, not_and]
        rintro ⟨t₁, ⟨h1l, h1h⟩, rfl⟩ ⟨t₂, ⟨h2l, h2h⟩, heq⟩
        have ht := e.point_injective heq
        subst ht
        exact h (le_trans (max_le h1l h2l) (le_min h1h h2h))

/-- `.lo` characterization for `intersectOption`. -/
public theorem intersectOption_lo {L : ℝ} {o₁ o₂ : Option (SubInterval L)} {iv : SubInterval L}
    (h : intersectOption o₁ o₂ = some iv) :
    ∃ iv₁ iv₂, o₁ = some iv₁ ∧ o₂ = some iv₂ ∧ iv.lo = max iv₁.lo iv₂.lo := by
  cases o₁ with
  | none => simp [intersectOption] at h
  | some iv₁ =>
    cases o₂ with
    | none => simp [intersectOption] at h
    | some iv₂ =>
      unfold intersectOption at h
      dsimp only at h
      split_ifs at h with hle
      cases h; exact ⟨iv₁, iv₂, rfl, rfl, rfl⟩

/-- Exact closed-form sub-interval `{t ∈ [0, L] | a * t + b ≤ 0}`. -/
public noncomputable def intersectLinear (L : ℝ) (hL : 0 ≤ L) (a b : ℝ) : Option (SubInterval L) :=
  let _ := Classical.propDecidable (0 < a)
  let _ := Classical.propDecidable (a < 0)
  let _ := Classical.propDecidable (b ≤ 0)
  if 0 < a then
    let hi := min L (-b / a)
    let _ := Classical.propDecidable (0 ≤ hi)
    if h0 : 0 ≤ hi then some ⟨0, hi, le_rfl, h0, min_le_left _ _⟩ else none
  else if a < 0 then
    let lo := max 0 (-b / a)
    let _ := Classical.propDecidable (lo ≤ L)
    if h1 : lo ≤ L then some ⟨lo, L, le_max_left _ _, h1, le_rfl⟩ else none
  else
    if b ≤ 0 then some (SubInterval.full hL) else none

/-- Exact parameter characterization of `intersectLinear`. -/
public theorem mem_optToSet_intersectLinear {C : OrientationSet} (e : OrientedSegment C)
    (a b : ℝ) {p : Plane} :
    p ∈ optToSet e (intersectLinear e.len e.len_nonneg a b) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) e.len, p = e.point t ∧ a * t + b ≤ 0 := by
  unfold intersectLinear
  dsimp only
  split_ifs with ha_pos h0 ha_neg h1 hb
  · simp only [optToSet, SubInterval.mem_toSet_iff]
    constructor
    · rintro ⟨t, ⟨ht0, hthi⟩, rfl⟩
      have htb : t ≤ -b / a := le_trans hthi (min_le_right _ _)
      have hmul : t * a ≤ -b := (le_div_iff₀ ha_pos).1 htb
      exact ⟨t, ⟨ht0, le_trans hthi (min_le_left _ _)⟩, rfl, by linarith⟩
    · rintro ⟨t, ⟨ht0, htL⟩, rfl, hab⟩
      have htb : t ≤ -b / a := (le_div_iff₀ ha_pos).2 (by linarith)
      exact ⟨t, ⟨ht0, le_min htL htb⟩, rfl⟩
  · simp only [optToSet, Set.mem_empty_iff_false, false_iff, not_exists]
    rintro t ⟨⟨ht0, htL⟩, rfl, hab⟩
    have htb : t ≤ -b / a := (le_div_iff₀ ha_pos).2 (by linarith)
    exact h0 (le_trans ht0 (le_min htL htb))
  · simp only [optToSet, SubInterval.mem_toSet_iff]
    constructor
    · rintro ⟨t, ⟨htlo, htL⟩, rfl⟩
      have htb : -b / a ≤ t := le_trans (le_max_right _ _) htlo
      have hmul : t * a ≤ -b := by
        have hpos : 0 < -a := by linarith
        have h1' : b / (-a) ≤ t := by
          have : -b / a = b / (-a) := by rw [div_neg, neg_div]
          rwa [← this]
        have h2' := (div_le_iff₀ hpos).1 h1'
        linarith
      exact ⟨t, ⟨le_trans (le_max_left _ _) htlo, htL⟩, rfl, by linarith⟩
    · rintro ⟨t, ⟨ht0, htL⟩, rfl, hab⟩
      have hpos : 0 < -a := by linarith
      have htb : -b / a ≤ t := by
        have : -b / a = b / (-a) := by rw [div_neg, neg_div]
        rw [this]
        exact (div_le_iff₀ hpos).2 (by linarith)
      exact ⟨t, ⟨max_le ht0 htb, htL⟩, rfl⟩
  · simp only [optToSet, Set.mem_empty_iff_false, false_iff, not_exists]
    rintro t ⟨⟨ht0, htL⟩, rfl, hab⟩
    have hpos : 0 < -a := by linarith
    have htb : -b / a ≤ t := by
      have : -b / a = b / (-a) := by rw [div_neg, neg_div]
      rw [this]
      exact (div_le_iff₀ hpos).2 (by linarith)
    exact h1 (le_trans (max_le ht0 htb) htL)
  · have ha0 : a = 0 := by linarith
    simp only [optToSet, SubInterval.full_toSet, e.mem_toSet_iff, ha0, zero_mul, zero_add]
    exact ⟨fun ⟨t, ht, hp⟩ ↦ ⟨t, ht, hp, hb⟩, fun ⟨t, ht, hp, _⟩ ↦ ⟨t, ht, hp⟩⟩
  · have ha0 : a = 0 := by linarith
    simp only [optToSet, Set.mem_empty_iff_false, ha0, zero_mul, zero_add, false_iff, not_exists]
    rintro t ⟨_, _, hab⟩; exact hb hab

/-- Exact `.lo` value of `intersectLinear` when `some iv` is returned. -/
public theorem intersectLinear_lo {L : ℝ} {hL : 0 ≤ L} {a b : ℝ} {iv : SubInterval L}
    (h : intersectLinear L hL a b = some iv) :
    iv.lo = if a < 0 then max 0 (-b / a) else 0 := by
  unfold intersectLinear at h
  dsimp only at h
  split_ifs at h with ha_pos h0 ha_neg h1 hb
  · cases h; simp [not_lt.2 (le_of_lt ha_pos)]
  · cases h; simp [ha_neg]
  · cases h; simp [ha_neg, SubInterval.full_lo]

/-- **One-variable Fourier–Motzkin elimination**: characterizes existence of `t ∈ [lo, hi]`
satisfying two linear inequalities `a₁ * t ≤ b₁` and `a₂ * t ≤ b₂` using 4 linear inequalities in
`(b₁, b₂)` (with the last two independent of `lo` and `hi`). -/
public theorem exists_mem_Icc_two_linear {lo hi a₁ b₁ a₂ b₂ : ℝ} (hlo : lo ≤ hi) :
    (∃ t ∈ Set.Icc lo hi, a₁ * t ≤ b₁ ∧ a₂ * t ≤ b₂) ↔
      (if 0 ≤ a₁ then a₁ * lo ≤ b₁ else a₁ * hi ≤ b₁) ∧
      (if 0 ≤ a₂ then a₂ * lo ≤ b₂ else a₂ * hi ≤ b₂) ∧
      (if a₁ < 0 ∧ 0 < a₂ then a₁ * b₂ ≤ a₂ * b₁ else True) ∧
      (if a₂ < 0 ∧ 0 < a₁ then a₂ * b₁ ≤ a₁ * b₂ else True) := by
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with ha
      · nlinarith
      · nlinarith
    · split_ifs with ha
      · nlinarith
      · nlinarith
    · split_ifs with ha
      nlinarith [ha.1, ha.2]
    · split_ifs with ha
      nlinarith [ha.1, ha.2]
  · rintro ⟨hc1, hc2, hc3, hc4⟩
    let l₁ := if a₁ < 0 then b₁ / a₁ else lo
    let l₂ := if a₂ < 0 then b₂ / a₂ else lo
    let u₁ := if 0 < a₁ then b₁ / a₁ else hi
    let u₂ := if 0 < a₂ then b₂ / a₂ else hi
    let L := max lo (max l₁ l₂)
    let U := min hi (min u₁ u₂)
    have hdiv_le_of_neg : ∀ {a b x : ℝ}, a < 0 → a * x ≤ b → b / a ≤ x := by
      intro a b x ha hax
      have hpos : 0 < -a := by linarith
      have : b / a = (-b) / (-a) := by rw [neg_div_neg_eq]
      rw [this]
      exact (div_le_iff₀ hpos).2 (by linarith)
    have hle_div_of_pos : ∀ {a b x : ℝ}, 0 < a → a * x ≤ b → x ≤ b / a := by
      intro a b x ha hax
      exact (le_div_iff₀ ha).2 (by linarith)
    have hlo_u1 : lo ≤ u₁ := by
      dsimp only [u₁]; split_ifs with ha
      · simp only [le_of_lt ha, ↓reduceIte] at hc1; exact hle_div_of_pos ha hc1
      · exact hlo
    have hlo_u2 : lo ≤ u₂ := by
      dsimp only [u₂]; split_ifs with ha
      · simp only [le_of_lt ha, ↓reduceIte] at hc2; exact hle_div_of_pos ha hc2
      · exact hlo
    have hl1_hi : l₁ ≤ hi := by
      dsimp only [l₁]; split_ifs with ha
      · simp only [not_le.2 ha, ↓reduceIte] at hc1; exact hdiv_le_of_neg ha hc1
      · exact hlo
    have hl2_hi : l₂ ≤ hi := by
      dsimp only [l₂]; split_ifs with ha
      · simp only [not_le.2 ha, ↓reduceIte] at hc2; exact hdiv_le_of_neg ha hc2
      · exact hlo
    have hl1_u1 : l₁ ≤ u₁ := by
      dsimp only [l₁, u₁]; split_ifs with h1 h2 h2
      · linarith
      · simpa only [l₁, h1, ↓reduceIte] using hl1_hi
      · simpa only [u₁, h2, ↓reduceIte] using hlo_u1
      · exact hlo
    have hl2_u2 : l₂ ≤ u₂ := by
      dsimp only [l₂, u₂]; split_ifs with h1 h2 h2
      · linarith
      · simpa only [l₂, h1, ↓reduceIte] using hl2_hi
      · simpa only [u₂, h2, ↓reduceIte] using hlo_u2
      · exact hlo
    have hl1_u2 : l₁ ≤ u₂ := by
      dsimp only [l₁, u₂]; split_ifs with h1 h2 h2
      · simp only [h1, h2, and_self, ↓reduceIte] at hc3
        have hpos : 0 < -a₁ := by linarith
        have h1' : b₁ / a₁ = (-b₁) / (-a₁) := by rw [neg_div_neg_eq]
        rw [h1', div_le_div_iff₀ hpos h2]
        linarith
      · simpa only [l₁, h1, ↓reduceIte] using hl1_hi
      · simpa only [u₂, h2, ↓reduceIte] using hlo_u2
      · exact hlo
    have hl2_u1 : l₂ ≤ u₁ := by
      dsimp only [l₂, u₁]; split_ifs with h1 h2 h2
      · simp only [h1, h2, and_self, ↓reduceIte] at hc4
        have hpos : 0 < -a₂ := by linarith
        have h1' : b₂ / a₂ = (-b₂) / (-a₂) := by rw [neg_div_neg_eq]
        rw [h1', div_le_div_iff₀ hpos h2]
        linarith
      · simpa only [l₂, h1, ↓reduceIte] using hl2_hi
      · simpa only [u₁, h2, ↓reduceIte] using hlo_u1
      · exact hlo
    have hLU : L ≤ U := by
      exact max_le (le_min hlo (le_min hlo_u1 hlo_u2))
        (max_le (le_min hl1_hi (le_min hl1_u1 hl1_u2)) (le_min hl2_hi (le_min hl2_u1 hl2_u2)))
    refine ⟨L, ⟨le_max_left _ _, le_trans hLU (min_le_left _ _)⟩, ?_, ?_⟩
    · rcases lt_trichotomy a₁ 0 with ha | rfl | ha
      · have hL1 : b₁ / a₁ ≤ L := le_trans (by simp [l₁, ha]) (le_max_right _ _)
        have hpos : 0 < -a₁ := by linarith
        have : (-b₁) / (-a₁) ≤ L := by rwa [neg_div_neg_eq]
        have := (div_le_iff₀ hpos).1 this
        linarith
      · simp at hc1; linarith
      · have hLu1 : L ≤ b₁ / a₁ := by
          have := le_trans hLU (le_trans (min_le_right _ _) (min_le_left _ _))
          simpa [u₁, ha] using this
        have := (le_div_iff₀ ha).1 hLu1
        linarith
    · rcases lt_trichotomy a₂ 0 with ha | rfl | ha
      · have hL2 : b₂ / a₂ ≤ L :=
          le_trans (le_trans (by simp [l₂, ha]) (le_max_right l₁ l₂)) (le_max_right _ _)
        have hpos : 0 < -a₂ := by linarith
        have : (-b₂) / (-a₂) ≤ L := by rwa [neg_div_neg_eq]
        have := (div_le_iff₀ hpos).1 this
        linarith
      · simp at hc2; linarith
      · have hLu2 : L ≤ b₂ / a₂ := by
          have := le_trans hLU (le_trans (min_le_right _ _) (min_le_right _ _))
          simpa [u₂, ha] using this
        have := (le_div_iff₀ ha).1 hLu2
        linarith

end Papers.arxiv_2302_06776

