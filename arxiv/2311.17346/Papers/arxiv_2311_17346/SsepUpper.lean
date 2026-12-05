module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2311_17346.Models

/-!
# SSEP Diameter Upper Bounds and Periodic Arc Decomposition

Formalization of the hard-wall and periodic SSEP walk upper bounds, connectivity, diameter upper
bounds, the balanced periodic arc lemma, and the reduction of periodic SSEP distance to two
hard-wall SSEP instances on complementary arcs.

## Main declarations

- `Papers.«arxiv-2311.17346».exists_flexible_particle`,
  `Papers.«arxiv-2311.17346».exists_ssepHardWall_walk`: existence of a flexible particle and
  construction of a monotone non-periodic walk in `ssepHardWallGraph N L` of length at most
  `∑ i, Nat.dist (x.pos i).val (y.pos i).val`.
- `Papers.«arxiv-2311.17346».ssepHardWall_edist_le_sum_abs`,
  `Papers.«arxiv-2311.17346».ssepHardWall_dist_le_sum_abs`,
  `Papers.«arxiv-2311.17346».ssepPeriodic_dist_le_sum_abs`,
  `Papers.«arxiv-2311.17346».ssepHardWallGraph_connected`,
  `Papers.«arxiv-2311.17346».ssepPeriodicGraph_connected`,
  `Papers.«arxiv-2311.17346».ssepHardWallGraph_diam_le`,
  `Papers.«arxiv-2311.17346».ssepPeriodicGraph_diam_le`: connectivity and `N * (L - N)` upper
  bounds on the hard-wall and periodic SSEP diameters.
- `Papers.«arxiv-2311.17346».periodicArc`, `Papers.«arxiv-2311.17346».periodicInterval`: cyclic arcs
  and intervals on `Fin L`.
- `Papers.«arxiv-2311.17346».exists_periodicArc_eq_card`,
  `Papers.«arxiv-2311.17346».exists_periodicInterval_eq_card`: existence of a periodic arc/interval
  of length `⌊L / 2⌋` or `⌊L / 2⌋ + 1` containing equal numbers of particles in `x` and `y`.
- `Papers.«arxiv-2311.17346».ssepPeriodic_dist_le_add_of_periodicArc`: periodic distance bound by
  splitting along a balanced periodic arc and its complement.

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.1 (`\label{lem:SSEPmovex2y}`): flexible-particle induction, monotone hard-wall
    walk bound, connectivity, and `N(L - N)` diameter upper bound.
  - Section 2.1 (`\label{lem:interval}`): balanced periodic interval lemma.
  - Section 2.1 (proof of `\label{thm:diamSSEP}`, `.tex:529-533`): periodic-to-hard-wall arc
    decomposition bound.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2311_17346

/-! ### 1. Flexible particles, hard-wall walks, connectivity, and `N(L - N)` bound -/

private def walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) : G.Walk a' b' :=
  ha ▸ hb ▸ w

@[simp]
private lemma length_walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).length = w.length := by
  subst ha hb
  rfl

@[simp]
private lemma support_walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).support = w.support := by
  subst ha hb
  rfl

private lemma ssepHardWallGraph_adj_insert_erase {N L : ℕ} (S₀ : Finset (Fin L))
    (hS₀ : S₀.card = N) {a a' : Fin L} (ha : a ∉ S₀) (ha' : a' ∉ S₀)
    (hadj : hardWallSiteAdj L a a') :
    (ssepHardWallGraph (N + 1) L).Adj
      ⟨insert a S₀, by rw [Finset.card_insert_of_notMem ha, hS₀]⟩
      ⟨insert a' S₀, by rw [Finset.card_insert_of_notMem ha', hS₀]⟩ := by
  have hne : a ≠ a' := by
    rcases hadj with h | h <;> exact Fin.ext_iff.mp.mt (by omega)
  refine ⟨a, a', hadj, Finset.mem_insert_self a S₀, ?_, ?_⟩
  · rw [Finset.mem_insert]
    push Not
    exact ⟨hne.symm, ha'⟩
  · ext s
    by_cases hsa : s = a
    · subst hsa
      simp [ha, hne]
    · by_cases hsa' : s = a'
      · subst hsa'
        simp [ha', hne.symm]
      · simp [hsa, hsa']

private lemma single_particle_hardWall_walk {N L : ℕ} (S₀ : Finset (Fin L)) (hS₀ : S₀.card = N) :
    ∀ (d : ℕ) (a b : Fin L), Nat.dist a.val b.val = d →
      (∀ s : Fin L, min a b ≤ s → s ≤ max a b → s ∉ S₀) →
      ∀ (ha : a ∉ S₀) (hb : b ∉ S₀),
      ∃ w : (ssepHardWallGraph (N + 1) L).Walk
        ⟨insert a S₀, by rw [Finset.card_insert_of_notMem ha, hS₀]⟩
        ⟨insert b S₀, by rw [Finset.card_insert_of_notMem hb, hS₀]⟩,
        w.length = d ∧ ∀ q ∈ w.support, ∃ s : Fin L,
          min a b ≤ s ∧ s ≤ max a b ∧ q.sites = insert s S₀ := by
  intro d
  induction d with
  | zero =>
    intro a b hd hfree ha hb
    have hab : a = b := Fin.ext (Nat.eq_of_dist_eq_zero hd)
    subst hab
    refine ⟨SimpleGraph.Walk.nil, rfl, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    subst hq
    exact ⟨a, min_le_left a a, le_max_left a a, rfl⟩
  | succ d ih =>
    intro a b hd hfree ha hb
    have hne : a.val ≠ b.val := by
      intro heq
      rw [heq, Nat.dist_self] at hd
      exact Nat.succ_ne_zero d hd.symm
    rcases lt_or_gt_of_ne hne with hab | hba
    · let a' : Fin L := ⟨a.val + 1, by omega⟩
      have haa' : a ≤ a' := Fin.mk_le_mk.mpr (Nat.le_succ a.val)
      have ha'b : a' ≤ b := Fin.mk_le_mk.mpr hab
      have ha' : a' ∉ S₀ :=
        hfree a' ((min_le_left a b).trans haa') (ha'b.trans (le_max_right a b))
      have hadj : hardWallSiteAdj L a a' := Or.inl rfl
      have hstep := ssepHardWallGraph_adj_insert_erase S₀ hS₀ ha ha' hadj
      have hd' : Nat.dist a'.val b.val = d := by
        have ha'bv : a'.val ≤ b.val := ha'b
        have habv : a.val ≤ b.val := Nat.le_of_lt hab
        rw [Nat.dist_eq_sub_of_le ha'bv]
        rw [Nat.dist_eq_sub_of_le habv] at hd
        dsimp [a']
        omega
      have hmin : min a b ≤ min a' b :=
        le_min ((min_le_left a b).trans haa') (min_le_right a b)
      have hmax : max a' b ≤ max a b :=
        max_le (ha'b.trans (le_max_right a b)) (le_max_right a b)
      have hfree' : ∀ s : Fin L, min a' b ≤ s → s ≤ max a' b → s ∉ S₀ :=
        fun s hs1 hs2 ↦ hfree s (hmin.trans hs1) (hs2.trans hmax)
      obtain ⟨w', hw'len, hw'supp⟩ := ih a' b hd' hfree' ha' hb
      refine ⟨SimpleGraph.Walk.cons hstep w', by simp [hw'len], fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨a, min_le_left a b, le_max_left a b, rfl⟩
      · obtain ⟨s, hs1, hs2, hqs⟩ := hw'supp q hq'
        exact ⟨s, hmin.trans hs1, hs2.trans hmax, hqs⟩
    · let a' : Fin L := ⟨a.val - 1, by omega⟩
      have hba' : b ≤ a' := Fin.mk_le_mk.mpr (by omega)
      have ha'a : a' ≤ a := Fin.mk_le_mk.mpr (Nat.sub_le a.val 1)
      have ha' : a' ∉ S₀ :=
        hfree a' ((min_le_right a b).trans hba') (ha'a.trans (le_max_left a b))
      have hadj : hardWallSiteAdj L a a' := Or.inr (by dsimp [a']; omega)
      have hstep := ssepHardWallGraph_adj_insert_erase S₀ hS₀ ha ha' hadj
      have hd' : Nat.dist a'.val b.val = d := by
        have hba'v : b.val ≤ a'.val := hba'
        have hbav : b.val ≤ a.val := Nat.le_of_lt hba
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba'v]
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hbav] at hd
        dsimp [a']
        omega
      have hmin : min a b ≤ min a' b :=
        le_min ((min_le_right a b).trans hba') (min_le_right a b)
      have hmax : max a' b ≤ max a b :=
        max_le (ha'a.trans (le_max_left a b)) (le_max_right a b)
      have hfree' : ∀ s : Fin L, min a' b ≤ s → s ≤ max a' b → s ∉ S₀ :=
        fun s hs1 hs2 ↦ hfree s (hmin.trans hs1) (hs2.trans hmax)
      obtain ⟨w', hw'len, hw'supp⟩ := ih a' b hd' hfree' ha' hb
      refine ⟨SimpleGraph.Walk.cons hstep w', by simp [hw'len], fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨a, min_le_left a b, le_max_left a b, rfl⟩
      · obtain ⟨s, hs1, hs2, hqs⟩ := hw'supp q hq'
        exact ⟨s, hmin.trans hs1, hs2.trans hmax, hqs⟩

/-- Existence of a flexible particle: for any `(N + 1)`-particle configurations `x` and `y`,
there exists an index `i₀` such that no other particle of `x` lies in the closed interval between
`x.pos i₀` and `y.pos i₀`. -/
theorem exists_flexible_particle {N L : ℕ} (x y : SsepConfig (N + 1) L) :
    ∃ i₀ : Fin (N + 1), ∀ j : Fin (N + 1), j ≠ i₀ →
      ¬ (min (x.pos i₀) (y.pos i₀) ≤ x.pos j ∧ x.pos j ≤ max (x.pos i₀) (y.pos i₀)) := by
  by_contra hno
  push Not at hno
  have hlt : ∀ k : ℕ, (hk : k < N + 1) → x.pos ⟨k, hk⟩ < y.pos ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_contra! hyx
      obtain ⟨j, hjne, _, hj2⟩ := hno ⟨0, hk⟩
      have hj0 : (⟨0, hk⟩ : Fin (N + 1)) < j :=
        lt_of_le_of_ne (Fin.zero_le j) hjne.symm
      have hxj : x.pos ⟨0, hk⟩ < x.pos j := x.strictMono_pos hj0
      have hmax : max (x.pos ⟨0, hk⟩) (y.pos ⟨0, hk⟩) = x.pos ⟨0, hk⟩ := max_eq_left hyx
      exact not_lt_of_ge (hj2.trans_eq hmax) hxj
    | succ k ih =>
      intro hk
      have hk' : k < N + 1 := Nat.lt_of_succ_lt hk
      have hxk_lt : x.pos ⟨k, hk'⟩ < y.pos ⟨k, hk'⟩ := ih hk'
      obtain ⟨j, hjne, hj1, hj2⟩ := hno ⟨k, hk'⟩
      have hmin : min (x.pos ⟨k, hk'⟩) (y.pos ⟨k, hk'⟩) = x.pos ⟨k, hk'⟩ :=
        min_eq_left hxk_lt.le
      have hmax : max (x.pos ⟨k, hk'⟩) (y.pos ⟨k, hk'⟩) = y.pos ⟨k, hk'⟩ :=
        max_eq_right hxk_lt.le
      rw [hmin] at hj1
      rw [hmax] at hj2
      have hkj : (⟨k, hk'⟩ : Fin (N + 1)) < j := by
        rcases lt_trichotomy (⟨k, hk'⟩ : Fin (N + 1)) j with h | h | h
        · exact h
        · exact False.elim (hjne h.symm)
        · exact False.elim (not_lt_of_ge hj1 (x.strictMono_pos h))
      have hk1j : (⟨k + 1, hk⟩ : Fin (N + 1)) ≤ j := Fin.mk_le_mk.mpr hkj
      have hx_le : x.pos ⟨k + 1, hk⟩ ≤ x.pos j := x.pos.monotone hk1j
      have hy_lt : y.pos ⟨k, hk'⟩ < y.pos ⟨k + 1, hk⟩ :=
        y.strictMono_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact (hx_le.trans hj2).trans_lt hy_lt
  have hN : x.pos ⟨N, Nat.lt_succ_self N⟩ < y.pos ⟨N, Nat.lt_succ_self N⟩ :=
    hlt N (Nat.lt_succ_self N)
  obtain ⟨j, hjne, hj1, _⟩ := hno ⟨N, Nat.lt_succ_self N⟩
  have hmin : min (x.pos ⟨N, Nat.lt_succ_self N⟩) (y.pos ⟨N, Nat.lt_succ_self N⟩) =
      x.pos ⟨N, Nat.lt_succ_self N⟩ := min_eq_left hN.le
  rw [hmin] at hj1
  have hjN : j < ⟨N, Nat.lt_succ_self N⟩ :=
    lt_of_le_of_ne (Fin.le_last j) hjne
  exact not_lt_of_ge hj1 (x.strictMono_pos hjN)

private lemma pos_erase_eq_trans_succAbove {N L : ℕ} (x : SsepConfig (N + 1) L)
    (i₀ : Fin (N + 1)) (hcard : (x.sites.erase (x.pos i₀)).card = N) :
    (⟨x.sites.erase (x.pos i₀), hcard⟩ : SsepConfig N L).pos =
      OrderEmbedding.ofStrictMono (fun j ↦ x.pos (i₀.succAbove j))
        (x.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) := by
  symm
  apply Finset.orderEmbOfFin_unique' hcard
  intro j
  change x.pos (i₀.succAbove j) ∈ x.sites.erase (x.pos i₀)
  rw [Finset.mem_erase]
  exact ⟨x.pos.injective.ne (Fin.succAbove_ne i₀ j), x.pos_mem _⟩

private lemma lift_hardWall_walk_insert {N L : ℕ} (p₀ : Fin L) :
    ∀ {a b : SsepConfig N L} (w : (ssepHardWallGraph N L).Walk a b)
      (ha : p₀ ∉ a.sites) (hb : p₀ ∉ b.sites),
      (∀ q ∈ w.support, p₀ ∉ q.sites) →
      ∃ w' : (ssepHardWallGraph (N + 1) L).Walk
        ⟨insert p₀ a.sites, by rw [Finset.card_insert_of_notMem ha, a.card_eq]⟩
        ⟨insert p₀ b.sites, by rw [Finset.card_insert_of_notMem hb, b.card_eq]⟩,
        w'.length = w.length ∧ ∀ q' ∈ w'.support, ∃ q ∈ w.support, q'.sites = insert p₀ q.sites
  | a, _, SimpleGraph.Walk.nil, ha, hb, _ => by
    refine ⟨SimpleGraph.Walk.nil, rfl, fun q' hq' ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
    subst hq'
    exact ⟨a, SimpleGraph.Walk.start_mem_support _, rfl⟩
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ hadj w_tail, ha, hb, hw => by
    have hc : p₀ ∉ c.sites :=
      hw c (SimpleGraph.Walk.support_subset_support_cons w_tail hadj
        (SimpleGraph.Walk.start_mem_support w_tail))
    have hwt : ∀ q ∈ w_tail.support, p₀ ∉ q.sites :=
      fun q hq ↦ hw q (SimpleGraph.Walk.support_subset_support_cons w_tail hadj hq)
    obtain ⟨w_tail', hlen, hsupp⟩ := lift_hardWall_walk_insert p₀ w_tail hc hb hwt
    have hadj' := hadj
    rcases hadj' with ⟨u, v, huv, hu, hv, hcsites⟩
    have hup : u ≠ p₀ := fun h ↦ ha (h ▸ hu)
    have hvp : v ≠ p₀ := fun h ↦ hc (hcsites ▸ h ▸ Finset.mem_insert_self v _)
    have hstep : (ssepHardWallGraph (N + 1) L).Adj
        ⟨insert p₀ a.sites, by rw [Finset.card_insert_of_notMem ha, a.card_eq]⟩
        ⟨insert p₀ c.sites, by rw [Finset.card_insert_of_notMem hc, c.card_eq]⟩ := by
      refine ⟨u, v, huv, Finset.mem_insert_of_mem hu, ?_, ?_⟩
      · rw [Finset.mem_insert]
        push Not
        exact ⟨hvp, hv⟩
      · ext s
        change s ∈ insert p₀ c.sites ↔ s ∈ insert v ((insert p₀ a.sites).erase u)
        rw [hcsites]
        by_cases hsp : s = p₀
        · subst hsp
          simp [hup.symm, hvp.symm]
        · simp [hsp]
    refine ⟨SimpleGraph.Walk.cons hstep w_tail', ?_, fun q' hq' ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen]
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq'
      rcases hq' with rfl | hq''
      · exact ⟨a, SimpleGraph.Walk.start_mem_support _, rfl⟩
      · obtain ⟨q, hq_mem, hqs⟩ := hsupp q' hq''
        exact ⟨q, SimpleGraph.Walk.support_subset_support_cons w_tail hadj hq_mem, hqs⟩

/-- Monotone non-periodic walk bound in `ssepHardWallGraph`: any configuration `x` reaches `y`
in at most `∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val` hard-wall steps, and every
particle along every intermediate configuration remains inside the interval between its initial
and target positions. -/
theorem exists_ssepHardWall_walk {N L : ℕ} (x y : SsepConfig N L) :
    ∃ w : (ssepHardWallGraph N L).Walk x y,
      w.length ≤ ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val ∧
      ∀ q ∈ w.support, ∀ s ∈ q.sites,
        ∃ i : Fin N, min (x.pos i) (y.pos i) ≤ s ∧ s ≤ max (x.pos i) (y.pos i) := by
  induction N with
  | zero =>
    have hxy : x = y := by
      ext s
      have hx : x.sites = ∅ := Finset.card_eq_zero.mp x.card_eq
      have hy : y.sites = ∅ := Finset.card_eq_zero.mp y.card_eq
      simp [hx, hy]
    subst hxy
    refine ⟨SimpleGraph.Walk.nil, by simp, fun q hq s hs ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    subst hq
    have hq0 : q.sites = ∅ := Finset.card_eq_zero.mp q.card_eq
    rw [hq0] at hs
    exact False.elim (Finset.notMem_empty s hs)
  | succ N ih =>
    obtain ⟨i₀, hflex⟩ := exists_flexible_particle x y
    let S₀ : Finset (Fin L) := x.sites.erase (x.pos i₀)
    have hS₀ : S₀.card = N := by
      rw [Finset.card_erase_of_mem (x.pos_mem i₀), x.card_eq]
      exact Nat.add_sub_cancel N 1
    have ha : x.pos i₀ ∉ S₀ := Finset.notMem_erase _ _
    have hfree : ∀ s : Fin L,
        min (x.pos i₀) (y.pos i₀) ≤ s → s ≤ max (x.pos i₀) (y.pos i₀) → s ∉ S₀ := by
      intro s hs1 hs2 hsS
      rw [Finset.mem_erase] at hsS
      have hsx : s ∈ (x.sites : Set (Fin L)) := hsS.2
      rw [← x.range_pos, Set.mem_range] at hsx
      obtain ⟨j, rfl⟩ := hsx
      exact hflex j (fun hij ↦ hsS.1 (congrArg x.pos hij)) ⟨hs1, hs2⟩
    have hb : y.pos i₀ ∉ S₀ :=
      hfree (y.pos i₀) (min_le_right _ _) (le_max_right _ _)
    obtain ⟨w₁, hw₁len, hw₁supp⟩ := single_particle_hardWall_walk S₀ hS₀
      (Nat.dist (x.pos i₀).val (y.pos i₀).val) (x.pos i₀) (y.pos i₀) rfl hfree ha hb
    have hx_eq : (⟨insert (x.pos i₀) S₀, by
        rw [Finset.card_insert_of_notMem ha, hS₀]⟩ : SsepConfig (N + 1) L) = x :=
      SsepConfig.ext (Finset.insert_erase (x.pos_mem i₀))
    let x' : SsepConfig (N + 1) L :=
      ⟨insert (y.pos i₀) S₀, by rw [Finset.card_insert_of_notMem hb, hS₀]⟩
    let x_sub : SsepConfig N L := ⟨S₀, hS₀⟩
    have hy_sub_card : (y.sites.erase (y.pos i₀)).card = N := by
      rw [Finset.card_erase_of_mem (y.pos_mem i₀), y.card_eq]
      exact Nat.add_sub_cancel N 1
    let y_sub : SsepConfig N L := ⟨y.sites.erase (y.pos i₀), hy_sub_card⟩
    obtain ⟨w₂, hw₂len, hw₂supp⟩ := ih x_sub y_sub
    have hx_pos : x_sub.pos =
        OrderEmbedding.ofStrictMono (fun j ↦ x.pos (i₀.succAbove j))
          (x.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) :=
      pos_erase_eq_trans_succAbove x i₀ hS₀
    have hy_pos : y_sub.pos =
        OrderEmbedding.ofStrictMono (fun j ↦ y.pos (i₀.succAbove j))
          (y.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) :=
      pos_erase_eq_trans_succAbove y i₀ hy_sub_card
    have hw₂_env : ∀ q ∈ w₂.support, ∀ s ∈ q.sites, ∃ j : Fin N,
        min (x.pos (i₀.succAbove j)) (y.pos (i₀.succAbove j)) ≤ s ∧
        s ≤ max (x.pos (i₀.succAbove j)) (y.pos (i₀.succAbove j)) := by
      intro q hq s hs
      obtain ⟨j, hj1, hj2⟩ := hw₂supp q hq s hs
      rw [hx_pos, hy_pos] at hj1 hj2
      exact ⟨j, hj1, hj2⟩
    have hw₂_avoid : ∀ q ∈ w₂.support, y.pos i₀ ∉ q.sites := by
      intro q hq hy0
      obtain ⟨j, hj1, hj2⟩ := hw₂_env q hq (y.pos i₀) hy0
      set k : Fin (N + 1) := i₀.succAbove j
      have hki : k ≠ i₀ := Fin.succAbove_ne i₀ j
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hyk : y.pos k < y.pos i₀ := y.strictMono_pos hlt
        have hxk : x.pos k < x.pos i₀ := x.strictMono_pos hlt
        have hyx : y.pos i₀ ≤ x.pos k := by
          rcases le_max_iff.mp hj2 with h | h
          · exact h
          · exact False.elim (not_lt_of_ge h hyk)
        exact hflex k hki ⟨(min_le_right _ _).trans hyx, hxk.le.trans (le_max_left _ _)⟩
      · have hyk : y.pos i₀ < y.pos k := y.strictMono_pos hgt
        have hxk : x.pos i₀ < x.pos k := x.strictMono_pos hgt
        have hxy_k : x.pos k ≤ y.pos i₀ := by
          rcases min_le_iff.mp hj1 with h | h
          · exact h
          · exact False.elim (not_lt_of_ge h hyk)
        exact hflex k hki ⟨(min_le_left _ _).trans hxk.le, hxy_k.trans (le_max_right _ _)⟩
    have ha_sub : y.pos i₀ ∉ x_sub.sites := hb
    have hb_sub : y.pos i₀ ∉ y_sub.sites := Finset.notMem_erase _ _
    obtain ⟨w₂', hw₂'len, hw₂'supp⟩ :=
      lift_hardWall_walk_insert (y.pos i₀) w₂ ha_sub hb_sub hw₂_avoid
    have hy_eq : (⟨insert (y.pos i₀) y_sub.sites, by
        rw [Finset.card_insert_of_notMem hb_sub, y_sub.card_eq]⟩ : SsepConfig (N + 1) L) = y :=
      SsepConfig.ext (Finset.insert_erase (y.pos_mem i₀))
    let w₁' : (ssepHardWallGraph (N + 1) L).Walk x x' := walkCast hx_eq rfl w₁
    let w₂'' : (ssepHardWallGraph (N + 1) L).Walk x' y := walkCast rfl hy_eq w₂'
    refine ⟨w₁'.append w₂'', ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, length_walkCast, length_walkCast]
      have hsum : ∑ i : Fin (N + 1), Nat.dist (x.pos i).val (y.pos i).val =
          Nat.dist (x.pos i₀).val (y.pos i₀).val +
          ∑ j : Fin N, Nat.dist (x_sub.pos j).val (y_sub.pos j).val := by
        rw [Fin.sum_univ_succAbove _ i₀, hx_pos, hy_pos]
        rfl
      omega
    · intro q hq s hs
      rw [SimpleGraph.Walk.support_append, support_walkCast, support_walkCast] at hq
      rcases List.mem_append.mp hq with hq₁ | hq₂
      · obtain ⟨t, ht1, ht2, hqt⟩ := hw₁supp q hq₁
        rw [hqt, Finset.mem_insert] at hs
        rcases hs with rfl | hsS
        · exact ⟨i₀, ht1, ht2⟩
        · have hsx : s ∈ (x.sites : Set (Fin L)) := (Finset.mem_erase.mp hsS).2
          rw [← x.range_pos, Set.mem_range] at hsx
          obtain ⟨j, rfl⟩ := hsx
          exact ⟨j, min_le_left _ _, le_max_left _ _⟩
      · obtain ⟨q_sub, hq_sub, hqs⟩ := hw₂'supp q (List.mem_of_mem_tail hq₂)
        rw [hqs, Finset.mem_insert] at hs
        rcases hs with rfl | hs_sub
        · exact ⟨i₀, min_le_right _ _, le_max_right _ _⟩
        · obtain ⟨j, hj1, hj2⟩ := hw₂_env q_sub hq_sub s hs_sub
          exact ⟨i₀.succAbove j, hj1, hj2⟩

/-- Extended distance in `ssepHardWallGraph N L` is bounded by the `ℓ¹` displacement of sorted
particle positions. -/
theorem ssepHardWall_edist_le_sum_abs {N L : ℕ} (x y : SsepConfig N L) :
    (ssepHardWallGraph N L).edist x y ≤ ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val := by
  obtain ⟨w, hw, _⟩ := exists_ssepHardWall_walk x y
  exact (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hw)

/-- For `N ≤ L`, `ssepHardWallGraph N L` is connected. -/
theorem ssepHardWallGraph_connected {N L : ℕ} (hNL : N ≤ L) :
    (ssepHardWallGraph N L).Connected where
  preconnected x y := ⟨(exists_ssepHardWall_walk x y).choose⟩
  nonempty := ⟨ssepLeftPacked N L hNL⟩

/-- For `N ≤ L`, `ssepPeriodicGraph N L` is connected. -/
theorem ssepPeriodicGraph_connected {N L : ℕ} (hNL : N ≤ L) :
    (ssepPeriodicGraph N L).Connected :=
  (ssepHardWallGraph_connected hNL).mono (ssepHardWallGraph_le_ssepPeriodicGraph N L)

/-- Graph distance in `ssepHardWallGraph N L` is bounded by `∑ i, Nat.dist (x.pos i) (y.pos i)`. -/
theorem ssepHardWall_dist_le_sum_abs {N L : ℕ} (x y : SsepConfig N L) :
    (ssepHardWallGraph N L).dist x y ≤ ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val := by
  obtain ⟨w, hw, _⟩ := exists_ssepHardWall_walk x y
  exact (SimpleGraph.dist_le w).trans hw

/-- Graph distance in `ssepPeriodicGraph N L` is bounded by `∑ i, Nat.dist (x.pos i) (y.pos i)`. -/
theorem ssepPeriodic_dist_le_sum_abs {N L : ℕ} (x y : SsepConfig N L) :
    (ssepPeriodicGraph N L).dist x y ≤ ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val :=
  ((ssepHardWallGraph_connected x.card_le x y).dist_anti
    (ssepHardWallGraph_le_ssepPeriodicGraph N L)).trans (ssepHardWall_dist_le_sum_abs x y)

private lemma sum_natDist_le {N L : ℕ} (x y : SsepConfig N L) :
    ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val ≤ N * (L - N) := by
  have hNL : N ≤ L := x.card_le
  have hterm : ∀ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val ≤ L - N := by
    intro i
    have hx1 : i.val ≤ (x.pos i).val := x.le_val_pos i
    have hx2 : (x.pos i).val + (N - 1 - i.val) ≤ L - 1 := x.val_pos_le i
    have hy1 : i.val ≤ (y.pos i).val := y.le_val_pos i
    have hy2 : (y.pos i).val + (N - 1 - i.val) ≤ L - 1 := y.val_pos_le i
    have hi : i.val < N := i.isLt
    rw [Nat.dist_eq_max_sub_min]
    omega
  calc
    ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val
        ≤ ∑ _i : Fin N, (L - N) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = N * (L - N) := by simp

/-- Diameter of `ssepHardWallGraph N L` is at most `N * (L - N)` for `N ≤ L`. -/
theorem ssepHardWallGraph_diam_le {N L : ℕ} (hNL : N ≤ L) :
    (ssepHardWallGraph N L).diam ≤ N * (L - N) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  obtain ⟨x, y, hxy⟩ := (ssepHardWallGraph N L).exists_dist_eq_diam
  rw [← hxy]
  exact (ssepHardWall_dist_le_sum_abs x y).trans (sum_natDist_le x y)

/-- Diameter of `ssepPeriodicGraph N L` is at most `N * (L - N)` for `N ≤ L`. -/
theorem ssepPeriodicGraph_diam_le {N L : ℕ} (hNL : N ≤ L) :
    (ssepPeriodicGraph N L).diam ≤ N * (L - N) := by
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  obtain ⟨x, y, hxy⟩ := (ssepPeriodicGraph N L).exists_dist_eq_diam
  rw [← hxy]
  exact (ssepPeriodic_dist_le_sum_abs x y).trans (sum_natDist_le x y)

/-! ### 2. Periodic arcs, periodic intervals, and the balanced arc lemma -/

private lemma mod_eq_sub_of_le_of_lt_two_mul {x L : ℕ} (h1 : L ≤ x) (h2 : x < 2 * L) :
    x % L = x - L := by
  have heq : (x - L) + L = x := by omega
  conv_lhs => rw [← heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma add_mod_eq_imp {L a j₁ j₂ : ℕ} (hj₁ : j₁ < L) (hj₂ : j₂ < L)
    (h : (a + j₁) % L = (a + j₂) % L) : j₁ = j₂ := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le j₁) hj₁
  set r := a % L
  have hr : r < L := Nat.mod_lt a hL
  have h1 : (r + j₁) % L = (r + j₂) % L := by
    simpa [r, Nat.mod_add_mod] using h
  rcases lt_or_ge (r + j₁) L with hlt1 | hge1 <;>
    rcases lt_or_ge (r + j₂) L with hlt2 | hge2
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    omega
  · rw [Nat.mod_eq_of_lt hlt1, mod_eq_sub_of_le_of_lt_two_mul hge2 (by omega)] at h1
    omega
  · rw [mod_eq_sub_of_le_of_lt_two_mul hge1 (by omega), Nat.mod_eq_of_lt hlt2] at h1
    omega
  · rw [mod_eq_sub_of_le_of_lt_two_mul hge1 (by omega),
      mod_eq_sub_of_le_of_lt_two_mul hge2 (by omega)] at h1
    omega

/-- The cyclic arc of `m` consecutive sites on `Fin L` starting at `a`:
`{a, a + 1, ..., a + m - 1} mod L`. -/
def periodicArc (L : ℕ) (a : Fin L) (m : ℕ) : Finset (Fin L) :=
  (Finset.range m).image (fun j ↦ ⟨(a.val + j) % L, Nat.mod_lt _ a.pos⟩)

theorem periodicArc_def (L : ℕ) (a : Fin L) (m : ℕ) :
    periodicArc L a m =
      (Finset.range m).image (fun j ↦ ⟨(a.val + j) % L, Nat.mod_lt _ a.pos⟩) := rfl

@[simp]
theorem periodicArc_zero (L : ℕ) (a : Fin L) : periodicArc L a 0 = ∅ := by
  simp [periodicArc]

theorem mem_periodicArc {L : ℕ} {a s : Fin L} {m : ℕ} :
    s ∈ periodicArc L a m ↔ ∃ j < m, (a.val + j) % L = s.val := by
  simp [periodicArc, Fin.ext_iff]

@[simp]
theorem card_periodicArc {L : ℕ} (a : Fin L) {m : ℕ} (hm : m ≤ L) :
    (periodicArc L a m).card = m := by
  rw [periodicArc, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  exact add_mod_eq_imp (lt_of_lt_of_le hj₁ hm) (lt_of_lt_of_le hj₂ hm) (Fin.ext_iff.mp h)

@[simp]
theorem periodicArc_self (L : ℕ) (a : Fin L) : periodicArc L a L = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [card_periodicArc a le_rfl, Fintype.card_fin]

theorem periodicArc_succ (L : ℕ) (a : Fin L) (m : ℕ) :
    periodicArc L a (m + 1) =
      insert ⟨(a.val + m) % L, Nat.mod_lt _ a.pos⟩ (periodicArc L a m) := by
  rw [periodicArc, Finset.range_add_one, Finset.image_insert]
  rfl

theorem periodicArc_succ' (L : ℕ) (a : Fin L) (m : ℕ) :
    periodicArc L a (m + 1) =
      insert a (periodicArc L ⟨(a.val + 1) % L, Nat.mod_lt _ a.pos⟩ m) := by
  ext s
  rw [mem_periodicArc, Finset.mem_insert, mem_periodicArc]
  constructor
  · rintro ⟨j, hj, hjs⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact Or.inl (Fin.ext (by simpa [Nat.mod_eq_of_lt a.isLt] using hjs.symm))
    · refine Or.inr ⟨j - 1, by omega, ?_⟩
      rw [Nat.mod_add_mod]
      have h1 : a.val + 1 + (j - 1) = a.val + j := by omega
      rwa [h1]
  · rintro (rfl | ⟨j, hj, hjs⟩)
    · exact ⟨0, Nat.succ_pos m, by simp [Nat.mod_eq_of_lt s.isLt]⟩
    · refine ⟨j + 1, Nat.add_lt_add_right hj 1, ?_⟩
      rw [Nat.mod_add_mod] at hjs
      have h1 : a.val + 1 + j = a.val + (j + 1) := by omega
      rwa [← h1]

theorem periodicArc_add (L : ℕ) (a : Fin L) (m₁ m₂ : ℕ) :
    periodicArc L a (m₁ + m₂) =
      periodicArc L a m₁ ∪ periodicArc L ⟨(a.val + m₁) % L, Nat.mod_lt _ a.pos⟩ m₂ := by
  ext s
  rw [Finset.mem_union, mem_periodicArc, mem_periodicArc, mem_periodicArc]
  constructor
  · rintro ⟨j, hj, hjs⟩
    rcases lt_or_ge j m₁ with hj1 | hj1
    · exact Or.inl ⟨j, hj1, hjs⟩
    · refine Or.inr ⟨j - m₁, by omega, ?_⟩
      rw [Nat.mod_add_mod]
      have h1 : a.val + m₁ + (j - m₁) = a.val + j := by omega
      rwa [h1]
  · rintro (⟨j, hj, hjs⟩ | ⟨j, hj, hjs⟩)
    · exact ⟨j, Nat.lt_add_right m₂ hj, hjs⟩
    · refine ⟨m₁ + j, Nat.add_lt_add_left hj m₁, ?_⟩
      rw [Nat.mod_add_mod] at hjs
      have h1 : a.val + (m₁ + j) = a.val + m₁ + j := (Nat.add_assoc _ _ _).symm
      rwa [h1]

private lemma periodicArc_union_compl {L : ℕ} (a : Fin L) {m : ℕ} (hm : m ≤ L) :
    periodicArc L a m ∪ periodicArc L ⟨(a.val + m) % L, Nat.mod_lt _ a.pos⟩ (L - m) =
      Finset.univ := by
  rw [← periodicArc_add, Nat.add_sub_of_le hm, periodicArc_self]

private lemma disjoint_periodicArc_compl {L : ℕ} (a : Fin L) {m : ℕ} (hm : m ≤ L) :
    Disjoint (periodicArc L a m)
      (periodicArc L ⟨(a.val + m) % L, Nat.mod_lt _ a.pos⟩ (L - m)) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have hunion := Finset.card_union_add_card_inter
    (periodicArc L a m) (periodicArc L ⟨(a.val + m) % L, Nat.mod_lt _ a.pos⟩ (L - m))
  rw [periodicArc_union_compl a hm, Finset.card_univ, Fintype.card_fin,
    card_periodicArc a hm, card_periodicArc _ (Nat.sub_le L m)] at hunion
  omega

/-- The cyclic closed interval `[a, b]` on `Fin L`: `{s | a ≤ s ≤ b}` when `a ≤ b`,
and `{s | a ≤ s ∨ s ≤ b}` when `b < a`. -/
def periodicInterval (L : ℕ) (a b : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun s : Fin L ↦ if a ≤ b then a ≤ s ∧ s ≤ b else a ≤ s ∨ s ≤ b)

theorem periodicInterval_def (L : ℕ) (a b : Fin L) :
    periodicInterval L a b =
      Finset.univ.filter (fun s : Fin L ↦ if a ≤ b then a ≤ s ∧ s ≤ b else a ≤ s ∨ s ≤ b) :=
  rfl

@[simp]
theorem mem_periodicInterval {L : ℕ} {a b s : Fin L} :
    s ∈ periodicInterval L a b ↔ if a ≤ b then a ≤ s ∧ s ≤ b else a ≤ s ∨ s ≤ b := by
  simp [periodicInterval]

/-- Equivalence between `periodicInterval L a b` and `periodicArc L a m`. -/
theorem periodicInterval_eq_periodicArc {L : ℕ} (a b : Fin L) :
    periodicInterval L a b =
      periodicArc L a (if a ≤ b then b.val - a.val + 1 else L + b.val + 1 - a.val) := by
  ext s
  rw [mem_periodicInterval, mem_periodicArc]
  have haL : a.val < L := a.isLt
  have hbL : b.val < L := b.isLt
  have hsL : s.val < L := s.isLt
  split_ifs with hab
  · have habv : a.val ≤ b.val := hab
    simp only [Fin.le_def]
    constructor
    · rintro ⟨has, hsb⟩
      refine ⟨s.val - a.val, by omega, ?_⟩
      have h1 : a.val + (s.val - a.val) = s.val := by omega
      rw [h1, Nat.mod_eq_of_lt hsL]
    · rintro ⟨j, hj, hjs⟩
      have h1 : (a.val + j) % L = a.val + j := Nat.mod_eq_of_lt (by omega)
      omega
  · have hbav : b.val < a.val := not_le.mp hab
    simp only [Fin.le_def]
    constructor
    · rintro (has | hsb)
      · refine ⟨s.val - a.val, by omega, ?_⟩
        have h1 : a.val + (s.val - a.val) = s.val := by omega
        rw [h1, Nat.mod_eq_of_lt hsL]
      · refine ⟨(L - a.val) + s.val, by omega, ?_⟩
        have h1 : a.val + (L - a.val + s.val) = s.val + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsL]
    · rintro ⟨j, hj, hjs⟩
      rcases lt_or_ge j (L - a.val) with hj1 | hj1
      · have h1 : (a.val + j) % L = a.val + j := Nat.mod_eq_of_lt (by omega)
        omega
      · rw [mod_eq_sub_of_le_of_lt_two_mul (by omega) (by omega)] at hjs
        omega

/-- Representation of a nonempty `periodicArc L a m` (`0 < m ≤ L`) as a `periodicInterval`. -/
theorem periodicArc_eq_periodicInterval {L : ℕ} (a : Fin L) {m : ℕ} (hm0 : 0 < m)
    (hmL : m ≤ L) :
    periodicArc L a m = periodicInterval L a ⟨(a.val + m - 1) % L, Nat.mod_lt _ a.pos⟩ := by
  let b : Fin L := ⟨(a.val + m - 1) % L, Nat.mod_lt _ a.pos⟩
  rw [periodicInterval_eq_periodicArc a b]
  congr 1
  have haL : a.val < L := a.isLt
  split_ifs with hab
  · have habv : a.val ≤ b.val := hab
    have hlt : a.val + m - 1 < L := by
      by_contra! hge
      have hbval : b.val = a.val + m - 1 - L :=
        mod_eq_sub_of_le_of_lt_two_mul hge (by omega)
      omega
    have hbval : b.val = a.val + m - 1 := Nat.mod_eq_of_lt hlt
    omega
  · have hbav : b.val < a.val := not_le.mp hab
    have hge : L ≤ a.val + m - 1 := by
      by_contra! hlt
      have hbval : b.val = a.val + m - 1 := Nat.mod_eq_of_lt hlt
      omega
    have hbval : b.val = a.val + m - 1 - L :=
      mod_eq_sub_of_le_of_lt_two_mul hge (by omega)
    omega

@[simp]
theorem card_periodicInterval {L : ℕ} (a b : Fin L) :
    (periodicInterval L a b).card = if a ≤ b then b.val - a.val + 1 else L + b.val + 1 - a.val := by
  rw [periodicInterval_eq_periodicArc]
  apply card_periodicArc
  have haL : a.val < L := a.isLt
  have hbL : b.val < L := b.isLt
  split_ifs with hab
  · have : a.val ≤ b.val := hab
    omega
  · have : b.val < a.val := not_le.mp hab
    omega

private lemma card_inter_insert_of_notMem {α : Type*} [DecidableEq α] (A B : Finset α)
    {z : α} (hz : z ∉ B) :
    (A ∩ insert z B).card = (A ∩ B).card + if z ∈ A then 1 else 0 := by
  by_cases hzA : z ∈ A
  · have h1 : A ∩ insert z B = insert z (A ∩ B) := by
      ext s
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hsA, rfl | hsB⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hsA, hsB⟩
      · rintro (rfl | ⟨hsA, hsB⟩)
        · exact ⟨hzA, Or.inl rfl⟩
        · exact ⟨hsA, Or.inr hsB⟩
    rw [h1, Finset.card_insert_of_notMem (fun h ↦ hz (Finset.mem_inter.mp h).2),
      ite_eq_left hzA]
  · have h1 : A ∩ insert z B = A ∩ B := by
      ext s
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hsA, rfl | hsB⟩
        · exact False.elim (hzA hsA)
        · exact ⟨hsA, hsB⟩
      · rintro ⟨hsA, hsB⟩
        exact ⟨hsA, Or.inr hsB⟩
    rw [h1, ite_eq_right hzA, add_zero]

private lemma sum_card_inter_periodicArc {L : ℕ} (hL : 0 < L) (A : Finset (Fin L))
    {m : ℕ} (hm : m ≤ L) :
    ∑ i : Fin L, (A ∩ periodicArc L i m).card = A.card * m := by
  have h1 : ∑ i : Fin L, (A ∩ periodicArc L i m).card =
      ∑ i : Fin L, ∑ s ∈ A, if s ∈ periodicArc L i m then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have hinner : ∀ s ∈ A, (∑ i : Fin L, if s ∈ periodicArc L i m then 1 else 0) = m := by
    intro s _
    rw [← Finset.card_filter]
    let f : Fin m → Fin L := fun j ↦ ⟨(s.val + L - j.val) % L, Nat.mod_lt _ hL⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      have hjv : (s.val + L - j₁.val) % L = (s.val + L - j₂.val) % L := Fin.ext_iff.mp hj
      have hsL : s.val < L := s.isLt
      have hj₁ : j₁.val < m := j₁.isLt
      have hj₂ : j₂.val < m := j₂.isLt
      have hsum_mod : ((s.val + L - j₁.val) + (j₁.val + j₂.val)) % L =
          ((s.val + L - j₂.val) + (j₁.val + j₂.val)) % L := by
        rw [Nat.add_mod, hjv, ← Nat.add_mod]
      have h1' : (s.val + L - j₁.val) + (j₁.val + j₂.val) = (s.val + j₂.val) + L := by omega
      have h2' : (s.val + L - j₂.val) + (j₁.val + j₂.val) = (s.val + j₁.val) + L := by omega
      rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right] at hsum_mod
      exact Fin.ext (add_mod_eq_imp (lt_of_lt_of_le hj₂ hm) (lt_of_lt_of_le hj₁ hm) hsum_mod).symm
    have himg : (Finset.univ : Finset (Fin m)).image f =
        Finset.univ.filter (fun i : Fin L ↦ s ∈ periodicArc L i m) := by
      ext i
      rw [Finset.mem_image, Finset.mem_filter, mem_periodicArc]
      simp only [Finset.mem_univ, true_and, Fin.exists_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨j, hj, ?_⟩
        dsimp [f]
        rw [Nat.mod_add_mod]
        have h1' : s.val + L - j + j = s.val + L := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
      · rintro ⟨j, hj, hij⟩
        refine ⟨j, hj, ?_⟩
        ext
        dsimp [f]
        have hiL : i.val < L := i.isLt
        have hjL : j < L := lt_of_lt_of_le hj hm
        rcases lt_or_ge (i.val + j) L with hltL | hgeL
        · have hsval : i.val + j = s.val := (Nat.mod_eq_of_lt hltL).symm.trans hij
          have h1' : s.val + L - j = i.val + L := by omega
          rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
        · have h1' : (i.val + j - L) + L = i.val + j := by omega
          have h2' : i.val + j - L < L := by omega
          rw [← h1', Nat.add_mod_right, Nat.mod_eq_of_lt h2'] at hij
          have h3' : s.val + L - j = i.val := by omega
          rw [h3', Nat.mod_eq_of_lt hiL]
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Existence of a balanced periodic arc: for `0 < L` and any `x y : SsepConfig N L`, there exist
`a : Fin L` and `m : ℕ` with `(m = L / 2 ∨ m = L / 2 + 1) ∧ m ≤ L` such that `periodicArc L a m`
contains the same number of particles in `x` and in `y`. -/
theorem exists_periodicArc_eq_card {N L : ℕ} (hL : 0 < L) (x y : SsepConfig N L) :
    ∃ (a : Fin L) (m : ℕ), (m = L / 2 ∨ m = L / 2 + 1) ∧ m ≤ L ∧
      (x.sites ∩ periodicArc L a m).card = (y.sites ∩ periodicArc L a m).card := by
  let m : ℕ := L / 2 + 1
  have hmL : m ≤ L := by omega
  let cx : Fin L → ℕ := fun i ↦ (x.sites ∩ periodicArc L i m).card
  let cy : Fin L → ℕ := fun i ↦ (y.sites ∩ periodicArc L i m).card
  have hsum : ∑ i : Fin L, cx i = ∑ i : Fin L, cy i := by
    rw [sum_card_inter_periodicArc hL x.sites hmL, sum_card_inter_periodicArc hL y.sites hmL,
      x.card_eq, y.card_eq]
  by_cases hle : ∀ i : Fin L, cx i ≤ cy i
  · have heq : ∀ i ∈ (Finset.univ : Finset (Fin L)), cx i = cy i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum
    exact ⟨⟨0, hL⟩, m, Or.inr rfl, hmL, heq ⟨0, hL⟩ (Finset.mem_univ _)⟩
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hm_lt : m < L := by
      by_contra! hm_ge
      have hm_eq : m = L := le_antisymm hmL hm_ge
      have hcx : cx i₀ = N := by
        simp [cx, hm_eq, x.card_eq]
      have hcy : cy i₀ = N := by
        simp [cy, hm_eq, y.card_eq]
      omega
    have hlt_exists : ∃ i₁ : Fin L, cx i₁ < cy i₁ := by
      by_contra! hge
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin L)), cy i = cx i :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hge i)).mp hsum.symm
      have h0 := heq i₀ (Finset.mem_univ _)
      omega
    obtain ⟨i₁, hi₁⟩ := hlt_exists
    let shiftIdx : ℕ → Fin L := fun k ↦ ⟨(i₀.val + k) % L, Nat.mod_lt _ hL⟩
    let k₁ : ℕ := (i₁.val + L - i₀.val) % L
    have hk₁_shift : shiftIdx k₁ = i₁ := by
      ext
      dsimp [shiftIdx, k₁]
      rw [Nat.add_mod_mod]
      have h1 : i₀.val + (i₁.val + L - i₀.val) = i₁.val + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
    have hk₁_pos : 0 < k₁ := by
      by_contra! hk0
      have hk0' : k₁ = 0 := Nat.eq_zero_of_le_zero hk0
      have hi_eq : i₁ = i₀ := by
        rw [← hk₁_shift, hk0']
        ext
        simp [shiftIdx, Nat.mod_eq_of_lt i₀.isLt]
      rw [hi_eq] at hi₁
      omega
    let P : ℕ → Prop := fun k ↦ cx (shiftIdx k) < cy (shiftIdx k)
    have hPk₁ : P k₁ := by
      dsimp [P]
      rw [hk₁_shift]
      exact hi₁
    let kstar : ℕ := Nat.find ⟨k₁, hPk₁⟩
    have hkstar_spec : P kstar := Nat.find_spec ⟨k₁, hPk₁⟩
    have hkstar_pos : 0 < kstar := by
      by_contra! hk0
      have hk0' : kstar = 0 := Nat.eq_zero_of_le_zero hk0
      have hP0 : P 0 := hk0' ▸ hkstar_spec
      have hsh0 : shiftIdx 0 = i₀ := by
        ext
        simp [shiftIdx, Nat.mod_eq_of_lt i₀.isLt]
      dsimp [P] at hP0
      rw [hsh0] at hP0
      omega
    have hkstar_prev : cy (shiftIdx (kstar - 1)) ≤ cx (shiftIdx (kstar - 1)) := by
      by_contra! hlt
      have hle' := Nat.find_min' ⟨k₁, hPk₁⟩ hlt
      omega
    let u : Fin L := shiftIdx (kstar - 1)
    let u1 : Fin L := ⟨(u.val + 1) % L, Nat.mod_lt _ hL⟩
    let v : Fin L := ⟨(u.val + m) % L, Nat.mod_lt _ hL⟩
    have hu_next : u1 = shiftIdx kstar := by
      ext
      dsimp [u1, u, shiftIdx]
      rw [Nat.mod_add_mod]
      have h1 : i₀.val + (kstar - 1) + 1 = i₀.val + kstar := by omega
      rw [h1]
    have hm1L : m + 1 ≤ L := hm_lt
    have hv_notMem : v ∉ periodicArc L u m := by
      intro hv
      have hcard1 := card_periodicArc u hm1L
      rw [periodicArc_succ, Finset.card_insert_of_mem hv, card_periodicArc u hmL] at hcard1
      omega
    have hu_notMem : u ∉ periodicArc L u1 m := by
      intro hu
      have hcard1 := card_periodicArc u hm1L
      rw [periodicArc_succ', Finset.card_insert_of_mem hu,
        card_periodicArc u1 hmL] at hcard1
      omega
    have harc_eq : insert v (periodicArc L u m) = insert u (periodicArc L u1 m) := by
      rw [← periodicArc_succ, ← periodicArc_succ']
    have hx_rel : cx u + (if v ∈ x.sites then 1 else 0) =
        cx (shiftIdx kstar) + (if u ∈ x.sites then 1 else 0) := by
      have h1 := card_inter_insert_of_notMem x.sites (periodicArc L u m) hv_notMem
      have h2 := card_inter_insert_of_notMem x.sites (periodicArc L u1 m) hu_notMem
      rw [harc_eq] at h1
      rw [← hu_next]
      exact h1.symm.trans h2
    have hy_rel : cy u + (if v ∈ y.sites then 1 else 0) =
        cy (shiftIdx kstar) + (if u ∈ y.sites then 1 else 0) := by
      have h1 := card_inter_insert_of_notMem y.sites (periodicArc L u m) hv_notMem
      have h2 := card_inter_insert_of_notMem y.sites (periodicArc L u1 m) hu_notMem
      rw [harc_eq] at h1
      rw [← hu_next]
      exact h1.symm.trans h2
    have hcxu_le : cy u ≤ cx u := hkstar_prev
    have hcxk_lt : cx (shiftIdx kstar) < cy (shiftIdx kstar) := hkstar_spec
    rcases eq_or_lt_of_le hcxu_le with heq | hgt
    · exact ⟨u, m, Or.inr rfl, hmL, heq.symm⟩
    · have hux : u ∈ x.sites := by
        by_contra hux'
        rw [ite_eq_right hux', add_zero] at hx_rel
        split_ifs at hx_rel hy_rel <;> omega
      have huy : u ∉ y.sites := by
        intro huy'
        rw [ite_eq_left huy'] at hy_rel
        split_ifs at hx_rel hy_rel <;> omega
      have hdiff : cx u = cy u + 1 := by
        rw [ite_eq_left hux] at hx_rel
        rw [ite_eq_right huy, add_zero] at hy_rel
        split_ifs at hx_rel hy_rel <;> omega
      have hm_eq : m = (m - 1) + 1 := by omega
      have hu_notMem' : u ∉ periodicArc L u1 (m - 1) := by
        intro hu
        have hcard1 := card_periodicArc u hmL
        conv_lhs at hcard1 => rw [hm_eq, periodicArc_succ']
        rw [Finset.card_insert_of_mem hu, card_periodicArc u1 (by omega)] at hcard1
        omega
      have hx_sub : cx u = (x.sites ∩ periodicArc L u1 (m - 1)).card + 1 := by
        dsimp [cx]
        conv_lhs => rw [hm_eq, periodicArc_succ']
        rw [card_inter_insert_of_notMem x.sites _ hu_notMem', ite_eq_left hux]
      have hy_sub : cy u = (y.sites ∩ periodicArc L u1 (m - 1)).card := by
        dsimp [cy]
        conv_lhs => rw [hm_eq, periodicArc_succ']
        rw [card_inter_insert_of_notMem y.sites _ hu_notMem', ite_eq_right huy, add_zero]
      refine ⟨u1, m - 1, Or.inl (by omega), by omega, ?_⟩
      omega

/-- Existence of a balanced periodic interval: for `2 ≤ L` and any `x y : SsepConfig N L`, there
exist `a b : Fin L` such that `periodicInterval L a b` has cardinality `L / 2` or `L / 2 + 1` and
contains the same number of particles in `x` and in `y`. -/
theorem exists_periodicInterval_eq_card {N L : ℕ} (hL : 2 ≤ L) (x y : SsepConfig N L) :
    ∃ a b : Fin L,
      ((periodicInterval L a b).card = L / 2 ∨ (periodicInterval L a b).card = L / 2 + 1) ∧
      (x.sites ∩ periodicInterval L a b).card = (y.sites ∩ periodicInterval L a b).card := by
  obtain ⟨a, m, hm, hmL, hcard⟩ := exists_periodicArc_eq_card (by omega) x y
  have hm0 : 0 < m := by omega
  let b : Fin L := ⟨(a.val + m - 1) % L, Nat.mod_lt _ a.pos⟩
  have harc : periodicArc L a m = periodicInterval L a b :=
    periodicArc_eq_periodicInterval a hm0 hmL
  rw [harc] at hcard
  have hcard_int : (periodicInterval L a b).card = m := by
    rw [← harc, card_periodicArc a hmL]
  exact ⟨a, b, hcard_int ▸ hm, hcard⟩

/-! ### 3. Periodic-to-hard-wall arc decomposition (`thm:diamSSEP`, `.tex:529-533`) -/

private def arcEmbed {L : ℕ} (c : Fin L) (len : ℕ) (j : Fin len) : Fin L :=
  ⟨(c.val + j.val) % L, Nat.mod_lt _ c.pos⟩

private lemma arcEmbed_injective {L : ℕ} (c : Fin L) {len : ℕ} (hlen : len ≤ L) :
    Function.Injective (arcEmbed c len) := by
  intro j₁ j₂ hj
  exact Fin.ext
    (add_mod_eq_imp (lt_of_lt_of_le j₁.isLt hlen) (lt_of_lt_of_le j₂.isLt hlen)
      (Fin.ext_iff.mp hj))

private lemma arcEmbed_mem_periodicArc {L : ℕ} (c : Fin L) (len : ℕ) (j : Fin len) :
    arcEmbed c len j ∈ periodicArc L c len :=
  mem_periodicArc.mpr ⟨j.val, j.isLt, rfl⟩

private lemma mem_periodicArc_iff_exists_arcEmbed {L : ℕ} (c : Fin L) (len : ℕ) (s : Fin L) :
    s ∈ periodicArc L c len ↔ ∃ j : Fin len, arcEmbed c len j = s := by
  rw [mem_periodicArc, Fin.exists_iff]
  constructor
  · rintro ⟨j, hj, hjs⟩
    exact ⟨j, hj, Fin.ext hjs⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

private lemma hardWallSiteAdj_arcEmbed {L : ℕ} (c : Fin L) (len : ℕ) {u v : Fin len}
    (hadj : hardWallSiteAdj len u v) :
    periodicSiteAdj L (arcEmbed c len u) (arcEmbed c len v) := by
  rcases hadj with huv | hvu
  · refine Or.inl ?_
    dsimp [arcEmbed]
    rw [Nat.mod_add_mod, Nat.add_assoc, huv]
  · refine Or.inr ?_
    dsimp [arcEmbed]
    rw [Nat.mod_add_mod, Nat.add_assoc, hvu]

private def liftArcConfig {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) (q : SsepConfig K len) : SsepConfig N L where
  sites := q.sites.image (arcEmbed c len) ∪ F
  card_eq := by
    have hdisj : Disjoint (q.sites.image (arcEmbed c len)) F := by
      rw [Finset.disjoint_left]
      intro s hs hsF
      rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
      exact Finset.disjoint_left.mp hF hsF (arcEmbed_mem_periodicArc c len j)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (arcEmbed_injective c hlen), q.card_eq, hcard]

private def liftArcHom {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) :
    ssepHardWallGraph K len →g ssepPeriodicGraph N L where
  toFun := liftArcConfig c hlen F hF hcard
  map_rel' := by
    rintro q₁ q₂ ⟨u, v, huv, hu, hv, hq₂⟩
    let u' : Fin L := arcEmbed c len u
    let v' : Fin L := arcEmbed c len v
    have hinj := arcEmbed_injective c hlen
    have hu'F : u' ∉ F :=
      Finset.disjoint_right.mp hF (arcEmbed_mem_periodicArc c len u)
    have hv'F : v' ∉ F :=
      Finset.disjoint_right.mp hF (arcEmbed_mem_periodicArc c len v)
    refine ⟨u', v', hardWallSiteAdj_arcEmbed c len huv, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left F (Finset.mem_image_of_mem _ hu)
    · change v' ∉ q₁.sites.image (arcEmbed c len) ∪ F
      rw [Finset.mem_union, Finset.mem_image]
      push Not
      exact ⟨fun w hw heq ↦ hv (hinj heq ▸ hw), hv'F⟩
    · dsimp [liftArcConfig]
      rw [hq₂, Finset.image_insert, Finset.image_erase hinj,
        Finset.erase_union_distrib, Finset.erase_eq_of_notMem hu'F,
        Finset.insert_union]

private def restrictArcConfig {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (z : SsepConfig N L) (hz : (z.sites ∩ periodicArc L c len).card = K) :
    SsepConfig K len where
  sites := (Finset.univ : Finset (Fin len)).filter (fun j ↦ arcEmbed c len j ∈ z.sites)
  card_eq := by
    have himg : ((Finset.univ : Finset (Fin len)).filter
        (fun j ↦ arcEmbed c len j ∈ z.sites)).image (arcEmbed c len) =
        z.sites ∩ periodicArc L c len := by
      ext s
      rw [Finset.mem_image, Finset.mem_inter, mem_periodicArc_iff_exists_arcEmbed]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_filter] at hj
        exact ⟨hj.2, j, rfl⟩
      · rintro ⟨hsz, j, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsz⟩, rfl⟩
    rw [← hz, ← himg, Finset.card_image_of_injective _ (arcEmbed_injective c hlen)]

private lemma liftArcConfig_restrictArcConfig {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) (z : SsepConfig N L)
    (hz : (z.sites ∩ periodicArc L c len).card = K) (hzF : z.sites \ periodicArc L c len = F) :
    liftArcConfig c hlen F hF hcard (restrictArcConfig c hlen z hz) = z := by
  ext s
  dsimp [liftArcConfig, restrictArcConfig]
  rw [Finset.mem_union, Finset.mem_image, ← hzF, Finset.mem_sdiff]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨hsz, _⟩)
    · exact (Finset.mem_filter.mp hj).2
    · exact hsz
  · intro hsz
    by_cases hsa : s ∈ periodicArc L c len
    · obtain ⟨j, rfl⟩ := (mem_periodicArc_iff_exists_arcEmbed c len s).mp hsa
      exact Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsz⟩, rfl⟩
    · exact Or.inr ⟨hsz, hsa⟩

private lemma ssepPeriodic_dist_le_of_arc_eq {N L K len : ℕ} (c : Fin L)
    (hlen : len ≤ L) {z₁ z₂ : SsepConfig N L}
    (hz₁ : (z₁.sites ∩ periodicArc L c len).card = K)
    (hsdiff : z₁.sites \ periodicArc L c len = z₂.sites \ periodicArc L c len) :
    (ssepPeriodicGraph N L).dist z₁ z₂ ≤ K * (len - K) := by
  let A : Finset (Fin L) := periodicArc L c len
  let F : Finset (Fin L) := z₁.sites \ A
  have hF : Disjoint F A := Finset.sdiff_disjoint
  have hcard1 : K + F.card = N := by
    have h := Finset.card_inter_add_card_sdiff z₁.sites A
    rw [hz₁, z₁.card_eq] at h
    exact h
  have hz₂ : (z₂.sites ∩ A).card = K := by
    have h2 := Finset.card_inter_add_card_sdiff z₂.sites A
    have hsdiff' : z₁.sites \ A = z₂.sites \ A := hsdiff
    dsimp [F] at hcard1
    rw [← hsdiff', z₂.card_eq] at h2
    omega
  let q₁ : SsepConfig K len := restrictArcConfig c hlen z₁ hz₁
  let q₂ : SsepConfig K len := restrictArcConfig c hlen z₂ hz₂
  have hlift₁ : liftArcConfig c hlen F hF hcard1 q₁ = z₁ :=
    liftArcConfig_restrictArcConfig c hlen F hF hcard1 z₁ hz₁ rfl
  have hlift₂ : liftArcConfig c hlen F hF hcard1 q₂ = z₂ :=
    liftArcConfig_restrictArcConfig c hlen F hF hcard1 z₂ hz₂ hsdiff.symm
  let φ : ssepHardWallGraph K len →g ssepPeriodicGraph N L :=
    liftArcHom c hlen F hF hcard1
  have hreach : (ssepHardWallGraph K len).Reachable q₁ q₂ :=
    ssepHardWallGraph_connected q₁.card_le q₁ q₂
  have hdist : (ssepPeriodicGraph N L).dist z₁ z₂ ≤ (ssepHardWallGraph K len).dist q₁ q₂ := by
    rw [← hlift₁, ← hlift₂]
    exact φ.dist_le hreach
  exact hdist.trans ((ssepHardWall_dist_le_sum_abs q₁ q₂).trans (sum_natDist_le q₁ q₂))

/-- Reduction of periodic SSEP distance to two hard-wall SSEP instances along a periodic arc
and its complement. -/
theorem ssepPeriodic_dist_le_add_of_periodicArc {N L m k : ℕ} (hL : 0 < L) (hm : m ≤ L)
    (a : Fin L) {x y : SsepConfig N L}
    (hx : (x.sites ∩ periodicArc L a m).card = k)
    (hy : (y.sites ∩ periodicArc L a m).card = k) :
    (ssepPeriodicGraph N L).dist x y ≤
      k * (m - k) + (N - k) * ((L - m) - (N - k)) := by
  let A₁ : Finset (Fin L) := periodicArc L a m
  let b : Fin L := ⟨(a.val + m) % L, Nat.mod_lt _ hL⟩
  let A₂ : Finset (Fin L) := periodicArc L b (L - m)
  have hunion : A₁ ∪ A₂ = Finset.univ := periodicArc_union_compl a hm
  have hdisj : Disjoint A₁ A₂ := disjoint_periodicArc_compl a hm
  have hsdiff₁ : ∀ S : Finset (Fin L), S \ A₁ = S ∩ A₂ := by
    intro S
    ext s
    rw [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hsS, hsA₁⟩
      have hmem : s ∈ A₁ ∪ A₂ := hunion ▸ Finset.mem_univ s
      exact ⟨hsS, (Finset.mem_union.mp hmem).resolve_left hsA₁⟩
    · rintro ⟨hsS, hsA₂⟩
      exact ⟨hsS, Finset.disjoint_right.mp hdisj hsA₂⟩
  have hsdiff₂ : ∀ S : Finset (Fin L), S \ A₂ = S ∩ A₁ := by
    intro S
    ext s
    rw [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hsS, hsA₂⟩
      have hmem : s ∈ A₁ ∪ A₂ := hunion ▸ Finset.mem_univ s
      exact ⟨hsS, (Finset.mem_union.mp hmem).resolve_right hsA₂⟩
    · rintro ⟨hsS, hsA₁⟩
      exact ⟨hsS, Finset.disjoint_left.mp hdisj hsA₁⟩
  have hxA₂ : (x.sites ∩ A₂).card = N - k := by
    have h := Finset.card_inter_add_card_sdiff x.sites A₁
    rw [hx, hsdiff₁, x.card_eq] at h
    omega
  have hkN : k ≤ N := by
    have h := Finset.card_inter_add_card_sdiff x.sites A₁
    rw [hx, x.card_eq] at h
    omega
  have hdisj_mid : Disjoint (y.sites ∩ A₁) (x.sites ∩ A₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  let mid : SsepConfig N L :=
    ⟨(y.sites ∩ A₁) ∪ (x.sites ∩ A₂), by
      rw [Finset.card_union_of_disjoint hdisj_mid, hy, hxA₂, Nat.add_sub_of_le hkN]⟩
  have hmid_sdiff₁ : x.sites \ A₁ = mid.sites \ A₁ := by
    rw [hsdiff₁, hsdiff₁]
    ext s
    simp only [mid, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hsx, hsA₂⟩
      exact ⟨Or.inr ⟨hsx, hsA₂⟩, hsA₂⟩
    · rintro ⟨⟨_, hsA₁⟩ | ⟨hsx, _⟩, hsA₂⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hsA₁ hsA₂)
      · exact ⟨hsx, hsA₂⟩
  have hmidA₂ : (mid.sites ∩ A₂).card = N - k := by
    rw [← hsdiff₁, ← hmid_sdiff₁, hsdiff₁, hxA₂]
  have hmid_sdiff₂ : mid.sites \ A₂ = y.sites \ A₂ := by
    rw [hsdiff₂, hsdiff₂]
    ext s
    simp only [mid, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hsy, _⟩ | ⟨_, hsA₂⟩, hsA₁⟩
      · exact ⟨hsy, hsA₁⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hsA₁ hsA₂)
    · rintro ⟨hsy, hsA₁⟩
      exact ⟨Or.inl ⟨hsy, hsA₁⟩, hsA₁⟩
  have hdist₁ : (ssepPeriodicGraph N L).dist x mid ≤ k * (m - k) :=
    ssepPeriodic_dist_le_of_arc_eq a hm hx hmid_sdiff₁
  have hdist₂ : (ssepPeriodicGraph N L).dist mid y ≤ (N - k) * ((L - m) - (N - k)) :=
    ssepPeriodic_dist_le_of_arc_eq b (Nat.sub_le L m) hmidA₂ hmid_sdiff₂
  have htri := (ssepPeriodicGraph_connected x.card_le).dist_triangle (u := x) (v := mid) (w := y)
  exact htri.trans (Nat.add_le_add hdist₁ hdist₂)

end Papers.arxiv_2311_17346
