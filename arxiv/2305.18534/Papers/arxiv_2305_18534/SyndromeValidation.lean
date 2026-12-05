module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2305_18534.AlmostLocalUF
public import Papers.arxiv_2305_18534.SurfaceCode

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Syndrome Validation: Merging, Syncing, and Growth-Round Convergence

Formalization of syndrome-validation convergence, cluster-activity correctness, per-stage
`O(N)` flooding bounds, and the `O(d)` growth-round bound for Almost-Local Union-Find
(`main.tex`, Sections 3.2.1, 3.2.4, and 4.3).

## Main definitions

* `Papers.arxiv_2305_18534.growthRoundSupport`: abstract edge-support transition of one full
  syndrome-validation growth round (`main.tex`, Section 2.2.1, L591–602).

## Main results

* `Papers.arxiv_2305_18534.merging_quiescent_correct` and
  `Papers.arxiv_2305_18534.merging_terminates`: `Merging` terminates within `≤ 2 N` timesteps
  with uniform minimum-ID cluster CIDs, a rooted spanning forest in `pointerGraph`, and exact root
  anyon parity on every boundary-free cluster (`main.tex`, L1030–1055).
* `Papers.arxiv_2305_18534.stepSyncing_active_iff`,
  `Papers.arxiv_2305_18534.syncing_terminates`, and
  `Papers.arxiv_2305_18534.presyncing_syncing_correct`: `Presyncing` + `Syncing` terminates
  within `≤ N` timesteps and marks `v.active = true` iff `v`'s cluster is active in the sense of
  Lemma 2 (`main.tex`, L1046–1086, L1204–1205).
* `Papers.arxiv_2305_18534.syndromeValidation_growth_rounds_le`,
  `Papers.arxiv_2305_18534.surfaceCode2D_growth_rounds_le`, and
  `Papers.arxiv_2305_18534.surfaceCode3D_growth_rounds_le`: syndrome validation terminates in at
  most `2 * D` growth rounds (`≤ d` on 2D and 3D distance-`d` surface codes; `main.tex`, L1498).
-/

public section

namespace Papers.arxiv_2305_18534

section MergingAndSyncingCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Merging Quiescence Theorem** (`main.tex`, Section 3.2.1, L1030–1055):
when `stepMerging` produces no busy nodes (`∀ v, (stepMerging idg s).busy v = false`) under
`PointerValid` and `AnyonParityValid`:
1. `cid` is constant on every connected component of `grownGraph idg s.support`, equal to the
   unique minimum `nodeId` in that component;
2. `pointerGraph idg s.pointer` has the exact same reachability relation as `grownGraph idg
   s.support` (forming a spanning forest with one tree per cluster);
3. For every boundary-free cluster `K` with root `r`, `s.anyon r = true ↔ Odd (S ∩ K).card`. -/
theorem merging_quiescent_correct (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false) :
    (∀ u v, (grownGraph idg s.support).Reachable u v → s.cid u = s.cid v) ∧
    (∀ u v, (grownGraph idg s.support).Reachable u v →
      (pointerGraph idg s.pointer).Reachable u v) ∧
    (∀ v, ∃ r, (grownGraph idg s.support).Reachable v r ∧
      s.cid r = idg.nodeId r ∧
      (∀ w, (grownGraph idg s.support).Reachable v w → idg.nodeId r ≤ idg.nodeId w) ∧
      ((∀ w, (grownGraph idg s.support).Reachable v w → w ∈ idg.bulk) →
        (s.anyon r = true ↔
          Odd ((clusterFinset idg s.support v).filter (fun w ↦ w ∈ S)).card))) := by
  have hnb_le : ∀ v u, (grownGraph idg s.support).Adj v u → s.cid v ≤ s.cid u := by
    intro v u huv
    have hbv : (stepMerging idg s).busy v = false := hquiesc v
    rw [stepMerging_busy] at hbv
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hbv
    exact (bestLowerNeighbor_eq_none_iff idg s v).mp hbv.2 u
      ((grownGraph_adj_iff_mem_accessibles idg s.support).mp huv)
  have hcid_eq : ∀ u v, (grownGraph idg s.support).Reachable u v → s.cid u = s.cid v := by
    intro u v hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have h1 := hnb_le a b hab
      have h2 := hnb_le b a hab.symm
      omega
  have hptr_reach : ∀ u v, (grownGraph idg s.support).Reachable u v →
      (pointerGraph idg s.pointer).Reachable u v := by
    intro u v huv
    obtain ⟨r₁, hr₁, hru⟩ := hptr.exists_root_reachable u
    obtain ⟨r₂, hr₂, hrv⟩ := hptr.exists_root_reachable v
    have hle := hptr.pointerGraph_le_grownGraph
    have hrr : (grownGraph idg s.support).Reachable r₁ r₂ :=
      (hru.mono hle).symm.trans (huv.trans (hrv.mono hle))
    have hcid12 : s.cid r₁ = s.cid r₂ := hcid_eq r₁ r₂ hrr
    have hreq : r₁ = r₂ := by
      apply idg.nodeId_injective
      rw [← (hptr.pointer_none_iff r₁).mp hr₁, ← (hptr.pointer_none_iff r₂).mp hr₂, hcid12]
    subst hreq
    exact hru.trans hrv.symm
  refine ⟨hcid_eq, hptr_reach, ?_⟩
  intro v
  obtain ⟨r, hreach_vr, hcid_v⟩ := hptr.cid_reachable v
  have hcid_r : s.cid r = idg.nodeId r := (hcid_eq v r hreach_vr).symm.trans hcid_v
  have hmin : ∀ w, (grownGraph idg s.support).Reachable v w → idg.nodeId r ≤ idg.nodeId w := by
    intro w hvw
    have h1 := hcid_eq r w (hreach_vr.symm.trans hvw)
    have h2 := hptr.cid_le w
    omega
  refine ⟨r, hreach_vr, hcid_r, hmin, ?_⟩
  intro hall_bulk
  let K := clusterFinset idg s.support v
  have hdisj : Disjoint idg.boundary K := by
    rw [Finset.disjoint_left]
    intro w hwb hwK
    exact (idg.mem_boundary_iff.mp hwb) (hall_bulk w ((mem_clusterFinset_iff idg _).mp hwK))
  have hpar_eq := hpar.parity_eq v hdisj
  have hnonroot : ∀ w ∈ K, w ≠ r → s.anyon w = false := by
    intro w hwK hne
    have hbw : (stepMerging idg s).busy w = false := hquiesc w
    rw [stepMerging_busy] at hbw
    simp only [Bool.or_eq_false_iff] at hbw
    have hrel : relaysAnyon idg s w = false := hbw.1
    have hw_reach : (grownGraph idg s.support).Reachable v w :=
      (mem_clusterFinset_iff idg _).mp hwK
    have hwb : w ∈ idg.bulk := hall_bulk w hw_reach
    have hw_cid : s.cid w ≠ idg.nodeId w := by
      intro hEq
      have hrw : s.cid r = s.cid w := hcid_eq r w (hreach_vr.symm.trans hw_reach)
      exact hne (idg.nodeId_injective (by omega))
    by_contra hwa
    have hwa' : s.anyon w = true := by
      cases h : s.anyon w with
      | false => exact absurd h hwa
      | true => rfl
    have htrue : relaysAnyon idg s w = true :=
      (relaysAnyon_eq_true_iff idg s w).mpr ⟨hwb, hw_cid, hwa'⟩
    rw [hrel] at htrue
    cases htrue
  have hfilt_eq : K.filter (fun w ↦ s.anyon w = true) =
      if s.anyon r = true then {r} else ∅ := by
    split_ifs with hra
    · ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hwK, hwa⟩
        by_contra hne
        rw [hnonroot w hwK hne] at hwa
        cases hwa
      · rintro rfl
        exact ⟨(mem_clusterFinset_iff idg _).mpr hreach_vr, hra⟩
    · ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hwK hwa
      by_cases hwr : w = r
      · subst hwr; exact hra hwa
      · rw [hnonroot w hwK hwr] at hwa; cases hwa
  change (K.filter (fun w ↦ s.anyon w = true)).card % 2 =
      (K.filter (fun w ↦ w ∈ S)).card % 2 at hpar_eq
  rw [hfilt_eq] at hpar_eq
  rw [Nat.odd_iff]
  change s.anyon r = true ↔ (K.filter (fun w ↦ w ∈ S)).card % 2 = 1
  split_ifs at hpar_eq with hra
  · simp [hra] at hpar_eq ⊢; omega
  · simp [hra] at hpar_eq ⊢; omega

/-- Helper: on any graph `G`, if `u` reaches `v` with `0 < dist u v ≤ k + 1`, then some
neighbour `x` of `v` lies at distance `≤ k` from `u`. -/
private theorem exists_pred_of_dist_pos_le {W : Type*} {G : SimpleGraph W} {u v : W} {k : ℕ}
    (hreach : G.Reachable u v) (hpos : 0 < G.dist u v) (hle : G.dist u v ≤ k + 1) :
    ∃ x : W, G.Reachable u x ∧ G.dist u x ≤ k ∧ G.Adj x v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  cases hp_rev : p.reverse with
  | nil =>
    have hlen0 : p.length = 0 := by
      have := congrArg SimpleGraph.Walk.length hp_rev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
      exact this
    omega
  | @cons _ x _ hvx q =>
    have hlen : q.length + 1 = p.length := by
      have := congrArg SimpleGraph.Walk.length hp_rev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
      exact this.symm
    have hdist_x : G.dist u x ≤ k := by
      have h1 := G.dist_le q.reverse
      simp only [SimpleGraph.Walk.length_reverse] at h1
      omega
    exact ⟨x, ⟨q.reverse⟩, hdist_x, hvx.symm⟩

/-- Flooding distance bound for `stepMerging` CID stabilization: after `k` steps of `stepMerging`,
every vertex `w` at `grownGraph`-distance `≤ k` from `r` has `cid w ≤ cid_0 r`. -/
theorem stepMerging_cid_flood_bound (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    ∀ k : ℕ, ∀ r w : V,
      (grownGraph idg s.support).Reachable r w →
      (grownGraph idg s.support).dist r w ≤ k →
      ((stepMerging idg)^[k] s).cid w ≤ s.cid r := by
  intro k
  induction k with
  | zero =>
    intro r w hreach hdist
    have heq : r = w := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
      (Nat.eq_zero_of_le_zero hdist)).resolve_right (not_not.mpr hreach)
    subst heq; exact le_rfl
  | succ k ih =>
    intro r w hreach hdist
    have hsup_eq : ∀ t, ((stepMerging idg)^[t] s).support = s.support := by
      intro t; induction t with | zero => rfl | succ t iht =>
        rw [Function.iterate_succ_apply', stepMerging_support]; exact iht
    have hcid_step_le : ∀ (s' : ALUFState V) (x : V), (stepMerging idg s').cid x ≤ s'.cid x := by
      intro s' x; rw [stepMerging_cid]
      cases hb : bestLowerNeighbor idg s' x with
      | none => exact le_rfl
      | some u => exact le_of_lt (bestLowerNeighbor_spec idg s' hb).2.1
    have hcid_step_nb : ∀ (s' : ALUFState V) (x y : V),
        (grownGraph idg s'.support).Adj x y → (stepMerging idg s').cid y ≤ s'.cid x := by
      intro s' x y hxy
      rw [stepMerging_cid]
      cases hb : bestLowerNeighbor idg s' y with
      | none =>
        exact (bestLowerNeighbor_eq_none_iff idg s' y).mp hb x
          ((grownGraph_adj_iff_mem_accessibles idg s'.support).mp hxy.symm)
      | some u =>
        exact (bestLowerNeighbor_spec idg s' hb).2.2 x
          ((grownGraph_adj_iff_mem_accessibles idg s'.support).mp hxy.symm)
    by_cases h0 : (grownGraph idg s.support).dist r w = 0
    · rw [Function.iterate_succ_apply']
      exact le_trans (hcid_step_le _ w) (ih r w hreach (by omega))
    · obtain ⟨u, hru_reach, hru_dist, huw⟩ :=
        exists_pred_of_dist_pos_le hreach (by omega) hdist
      have hih := ih r u hru_reach hru_dist
      rw [Function.iterate_succ_apply']
      have hadj_k : (grownGraph idg ((stepMerging idg)^[k] s).support).Adj u w := by
        rw [hsup_eq k]; exact huw
      exact le_trans (hcid_step_nb _ u w hadj_k) hih

/-- **Merging Termination Bound** (`main.tex`, Section 3.2.4, L1198–1205): starting from any
`PointerValid` state, `stepMerging` reaches quiescence within at most `2 * N` timesteps (`≤ N`
for CID flooding and `≤ N` for anyon annihilation along the resulting pointer forest). -/
theorem merging_terminates (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s : ALUFState V} (hptr : PointerValid idg s.support s.cid s.pointer) :
    ∃ t ≤ 2 * Fintype.card V,
      ∀ v : V, (stepMerging idg ((stepMerging idg)^[t] s)).busy v = false := by
  classical
  let N := Fintype.card V
  let s₁ := (stepMerging idg)^[N] s
  have hsup_eq : ∀ t, ((stepMerging idg)^[t] s).support = s.support := by
    intro t; induction t with | zero => rfl | succ t iht =>
      rw [Function.iterate_succ_apply', stepMerging_support]; exact iht
  have hptr_iter : ∀ t, PointerValid idg ((stepMerging idg)^[t] s).support
      ((stepMerging idg)^[t] s).cid ((stepMerging idg)^[t] s).pointer := by
    intro t; induction t with
    | zero => exact hptr
    | succ t iht => rw [Function.iterate_succ_apply']; exact pointerValid_stepMerging iht
  have hcid_const : ∀ u v, (grownGraph idg s₁.support).Reachable u v → s₁.cid u = s₁.cid v := by
    have hle_cid : ∀ u v, (grownGraph idg s.support).Reachable u v → s₁.cid v ≤ s.cid u := by
      intro u v huv
      have ⟨p⟩ := huv
      have hdist : (grownGraph idg s.support).dist u v ≤ N := by
        have h1 := (grownGraph idg s.support).dist_le p.toPath.1
        have h2 := p.toPath.2.length_lt_natCard
        simp only [Nat.card_eq_fintype_card] at h2
        omega
      exact stepMerging_cid_flood_bound idg s N u v huv hdist
    have hptr₁ : PointerValid idg s₁.support s₁.cid s₁.pointer := hptr_iter N
    intro u v huv
    rw [hsup_eq N] at huv
    obtain ⟨r₁, hreach₁, hcid₁⟩ := hptr₁.cid_reachable u
    obtain ⟨r₂, hreach₂, hcid₂⟩ := hptr₁.cid_reachable v
    have hr₁_reach : (grownGraph idg s.support).Reachable u r₁ := by
      simpa [s₁, hsup_eq N] using hreach₁
    have hr₂_reach : (grownGraph idg s.support).Reachable v r₂ := by
      simpa [s₁, hsup_eq N] using hreach₂
    have h1 : s₁.cid v ≤ s.cid r₁ := hle_cid r₁ v (hr₁_reach.symm.trans huv)
    have h2 : s₁.cid u ≤ s.cid r₂ := hle_cid r₂ u (hr₂_reach.symm.trans huv.symm)
    have hr₁ : s.cid r₁ ≤ idg.nodeId r₁ := hptr.cid_le r₁
    have hr₂ : s.cid r₂ ≤ idg.nodeId r₂ := hptr.cid_le r₂
    omega
  have hfrozen : ∀ k : ℕ,
      ((stepMerging idg)^[k] s₁).support = s₁.support ∧
      ((stepMerging idg)^[k] s₁).cid = s₁.cid ∧
      ((stepMerging idg)^[k] s₁).pointer = s₁.pointer := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hs, hc, hp⟩ := ih
      have hnone : ∀ v, bestLowerNeighbor idg ((stepMerging idg)^[k] s₁) v = none := by
        intro v
        rw [bestLowerNeighbor_eq_none_iff]
        intro u hu
        have hadj : (grownGraph idg s₁.support).Adj v u := by
          rw [← hs]; exact (grownGraph_adj_iff_mem_accessibles _ _).mpr hu
        rw [hc, hcid_const v u hadj.reachable]
      refine ⟨by rw [stepMerging_support, hs], ?_, ?_⟩
      · ext v; rw [stepMerging_cid, hnone v, hc]
      · ext v; rw [stepMerging_pointer, hnone v, hp]
  have hptr₁ : PointerValid idg s₁.support s₁.cid s₁.pointer := hptr_iter N
  have hback : ∀ (k : ℕ) (v : V),
      relaysAnyon idg ((stepMerging idg)^[k] s₁) v = true →
      ∃ f : Fin (k + 1) → V,
        f 0 = v ∧
        ∀ i : Fin k, s₁.pointer (f i.succ) = some (f i.castSucc) := by
    intro k
    induction k with
    | zero =>
      intro v _
      exact ⟨fun _ ↦ v, rfl, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro v hrel
      rw [Function.iterate_succ_apply'] at hrel
      obtain ⟨hvb, hvcid_next, hva⟩ := (relaysAnyon_eq_true_iff _ _ _).mp hrel
      have hvcid : ((stepMerging idg)^[k] s₁).cid v ≠ idg.nodeId v := by
        have hc1 := (hfrozen (k + 1)).2.1
        have hc0 := (hfrozen k).2.1
        rw [Function.iterate_succ_apply'] at hc1
        rw [hc0, ← hc1]; exact hvcid_next
      have hkept_false : (if relaysAnyon idg ((stepMerging idg)^[k] s₁) v then false
          else ((stepMerging idg)^[k] s₁).anyon v) = false := by
        by_cases ha : ((stepMerging idg)^[k] s₁).anyon v = true
        · have hrelk : relaysAnyon idg ((stepMerging idg)^[k] s₁) v = true :=
            (relaysAnyon_eq_true_iff _ _ _).mpr ⟨hvb, hvcid, ha⟩
          simp [hrelk]
        · have ha' : ((stepMerging idg)^[k] s₁).anyon v = false := Bool.eq_false_iff.mpr ha
          by_cases hrk : relaysAnyon idg ((stepMerging idg)^[k] s₁) v = true
          · simp [hrk]
          · simp [hrk, ha']
      rw [stepMerging_anyon, hkept_false, Bool.false_xor, decide_eq_true_eq] at hva
      have hne : (Finset.univ.filter (fun u ↦
          relaysAnyon idg ((stepMerging idg)^[k] s₁) u = true ∧
          ((stepMerging idg)^[k] s₁).pointer u = some v)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_filter] at hu
      have hpu : s₁.pointer u = some v := by
        rw [← (hfrozen k).2.2]; exact hu.2.2
      obtain ⟨f, hf0, hfstep⟩ := ih u hu.2.1
      refine ⟨Fin.cons v f, rfl, ?_⟩
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simpa [hf0] using hpu
      · exact hfstep i'
  have hno_rel : ∀ v : V, relaysAnyon idg ((stepMerging idg)^[N] s₁) v = false := by
    intro v
    by_contra htrue
    have hrel : relaysAnyon idg ((stepMerging idg)^[N] s₁) v = true := by
      cases hb : relaysAnyon idg ((stepMerging idg)^[N] s₁) v
      · exact absurd hb htrue
      · rfl
    obtain ⟨f, _, hfstep⟩ := hback N v hrel
    obtain ⟨rank, hrank⟩ := hptr₁.exists_rank
    let M : ℕ := Finset.univ.sup rank + 1
    let key : V → ℕ := fun x ↦ s₁.cid x * M + rank x
    have hkey_lt : ∀ x y, s₁.pointer x = some y → key y < key x := by
      intro x y hxy
      have hrx : rank x < M := by
        have hle := Finset.le_sup (f := rank) (Finset.mem_univ x); dsimp only [M]; omega
      have hry : rank y < M := by
        have hle := Finset.le_sup (f := rank) (Finset.mem_univ y); dsimp only [M]; omega
      rcases hrank x y hxy with hlt | ⟨heq, hlt⟩
      · have : (s₁.cid y + 1) * M ≤ s₁.cid x * M := Nat.mul_le_mul_right M hlt
        simp only [key]; nlinarith
      · simp only [key, heq]; omega
    have hmono : StrictMono (fun i : Fin (N + 1) ↦ key (f i)) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ hkey_lt (f i.succ) (f i.castSucc) (hfstep i)
    have hinj : Function.Injective f := fun i j hEq ↦ hmono.injective (by simp [hEq])
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  refine ⟨2 * N, le_rfl, ?_⟩
  intro v
  have hcomb : (stepMerging idg)^[2 * N] s = (stepMerging idg)^[N] s₁ := by
    rw [show 2 * N = N + N by omega, Function.iterate_add_apply]
  rw [hcomb]
  have hnone : bestLowerNeighbor idg ((stepMerging idg)^[N] s₁) v = none := by
    rw [bestLowerNeighbor_eq_none_iff]
    intro u hu
    have hadj : (grownGraph idg s₁.support).Adj v u := by
      rw [← (hfrozen N).1]; exact (grownGraph_adj_iff_mem_accessibles _ _).mpr hu
    rw [(hfrozen N).2.1, hcid_const v u hadj.reachable]
  rw [stepMerging_busy, hno_rel v, hnone]
  rfl

/-- After `k` iterations of `stepSyncing`, node `v` is active iff some initially active node `r`
lies within `grownGraph`-distance `≤ k` of `v` (`main.tex`, Section 3.2.1, L1078–1086;
Section 3.2.4, L1204–1205). -/
theorem stepSyncing_active_iff (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    ∀ k : ℕ, ∀ v : V,
      ((stepSyncing idg)^[k] s).active v = true ↔
        ∃ r : V, s.active r = true ∧
          (grownGraph idg s.support).Reachable r v ∧
          (grownGraph idg s.support).dist r v ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    constructor
    · intro hv
      exact ⟨v, hv, SimpleGraph.Reachable.refl v, by simp⟩
    · rintro ⟨r, hr, hreach, hdist⟩
      have heq : r = v := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
        (Nat.eq_zero_of_le_zero hdist)).resolve_right (not_not.mpr hreach)
      rwa [← heq]
  | succ k ih =>
    intro v
    have hsup_eq : ∀ t, ((stepSyncing idg)^[t] s).support = s.support := by
      intro t; induction t with | zero => rfl | succ t iht =>
        rw [Function.iterate_succ_apply', stepSyncing_support]; exact iht
    rw [Function.iterate_succ_apply', stepSyncing_active]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hsup_eq k]
    constructor
    · rintro (hv | ⟨u, hu, huact⟩)
      · obtain ⟨r, hr, hreach, hdist⟩ := (ih v).mp hv
        exact ⟨r, hr, hreach, by omega⟩
      · obtain ⟨r, hr, hreach, hdist⟩ := (ih u).mp huact
        have huv : (grownGraph idg s.support).Adj u v :=
          ((grownGraph_adj_iff_mem_accessibles idg s.support).mpr hu).symm
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        have hlen : (p.concat huv).length = p.length + 1 := SimpleGraph.Walk.length_concat p huv
        have hdle := (grownGraph idg s.support).dist_le (p.concat huv)
        exact ⟨r, hr, hreach.trans huv.reachable, by omega⟩
    · rintro ⟨r, hr, hreach, hdist⟩
      by_cases hle : (grownGraph idg s.support).dist r v ≤ k
      · exact Or.inl ((ih v).mpr ⟨r, hr, hreach, hle⟩)
      · right
        obtain ⟨u, hru_reach, hru_dist, huv⟩ :=
          exists_pred_of_dist_pos_le hreach (by omega) hdist
        exact ⟨u, (grownGraph_adj_iff_mem_accessibles idg s.support).mp huv.symm,
          (ih u).mpr ⟨r, hr, hru_reach, hru_dist⟩⟩

/-- **Syncing Termination Bound** (`main.tex`, Section 3.2.4, L1200–1205): `stepSyncing` reaches
quiescence within at most `N` timesteps. -/
theorem syncing_terminates (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    ∀ v : V, (stepSyncing idg ((stepSyncing idg)^[Fintype.card V] s)).busy v = false := by
  intro v
  have hsup_eq : ((stepSyncing idg)^[Fintype.card V] s).support = s.support := by
    induction Fintype.card V with
    | zero => rfl
    | succ t iht => rw [Function.iterate_succ_apply', stepSyncing_support]; exact iht
  rw [stepSyncing_busy]
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, hsup_eq]
  by_cases hv : ((stepSyncing idg)^[Fintype.card V] s).active v = true
  · exact Or.inl hv
  · right
    rintro ⟨u, hu, huact⟩
    obtain ⟨r, hr, hreach, _⟩ := (stepSyncing_active_iff idg s (Fintype.card V) u).mp huact
    have huv : (grownGraph idg s.support).Adj u v :=
      ((grownGraph_adj_iff_mem_accessibles idg s.support).mpr hu).symm
    have hrv : (grownGraph idg s.support).Reachable r v := hreach.trans huv.reachable
    have ⟨p⟩ := hrv
    have hdist : (grownGraph idg s.support).dist r v ≤ Fintype.card V := by
      have h1 := (grownGraph idg s.support).dist_le p.toPath.1
      have h2 := p.toPath.2.length_lt_natCard
      simp only [Nat.card_eq_fintype_card] at h2
      omega
    exact hv ((stepSyncing_active_iff idg s (Fintype.card V) v).mpr ⟨r, hr, hrv, hdist⟩)

/-- **Presyncing + Syncing Exact Activity Theorem** (`main.tex`, Section 3.2.1, L1046–1086):
starting from a quiescent `Merging` state, running `stepPresyncing` followed by `stepSyncing` until
quiescence sets `v.active = true` iff `v`'s cluster is active in the sense of Lemma 2
(`ClusterActive`). -/
theorem presyncing_syncing_correct (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} (hS : S ⊆ idg.bulk) {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc_m : ∀ v : V, (stepMerging idg s).busy v = false)
    {k : ℕ}
    (hquiesc_s : ∀ v : V, (stepSyncing idg ((stepSyncing idg)^[k] (stepPresyncing idg s))).busy v =
      false) :
    let sEnd := (stepSyncing idg)^[k] (stepPresyncing idg s)
    ∀ v : V, sEnd.active v = true ↔
      ClusterActive idg.toDecodingGraph S (clusterSubgraph idg s.support v) := by
  classical
  intro sEnd v
  have hm := merging_quiescent_correct idg hptr hpar hquiesc_m
  have hsup : sEnd.support = s.support := by
    have h1 : ∀ t, ((stepSyncing idg)^[t] (stepPresyncing idg s)).support = s.support := by
      intro t; induction t with
      | zero => exact stepPresyncing_support idg s
      | succ t iht => rw [Function.iterate_succ_apply', stepSyncing_support]; exact iht
    exact h1 k
  have hact_adj : ∀ x y, (grownGraph idg s.support).Adj x y →
      sEnd.active x = true → sEnd.active y = true := by
    intro x y hxy hx
    have hby := hquiesc_s y
    rw [stepSyncing_busy] at hby
    change ((!sEnd.active y) &&
      decide (∃ u ∈ accessibles idg sEnd.support y, sEnd.active u = true)) = false at hby
    rw [hsup] at hby
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_false_iff_not] at hby
    rcases hby with hy | hno
    · exact hy
    · exact absurd ⟨x, (grownGraph_adj_iff_mem_accessibles idg s.support).mp hxy.symm, hx⟩ hno
  have hact_reach : ∀ x y, (grownGraph idg s.support).Reachable x y →
      sEnd.active x = true → sEnd.active y = true := by
    intro x y hreach hx
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact hx
    | cons hab _ ih => exact ih (hact_adj _ _ hab hx)
  obtain ⟨r, hvr, hrcid, hrmin, hranyon⟩ := hm.2.2 v
  have hconn := clusterSubgraph_connected idg s.support v
  have hlem2 := cluster_active_iff_finset idg.toDecodingGraph hS hconn
  have hKverts : Finset.univ.filter (fun w ↦ w ∈ (clusterSubgraph idg s.support v).verts) =
      clusterFinset idg s.support v := by
    ext w; simp
  have hKS : S.filter (fun w ↦ w ∈ (clusterSubgraph idg s.support v).verts) =
      (clusterFinset idg s.support v).filter (fun w ↦ w ∈ S) := by
    ext w; simp; tauto
  rw [hlem2, hKverts, hKS]
  constructor
  · intro hvact
    obtain ⟨r₀, hr₀act, hr₀v, _⟩ := (stepSyncing_active_iff idg (stepPresyncing idg s) k v).mp hvact
    rw [stepPresyncing_support] at hr₀v
    rw [stepPresyncing_active] at hr₀act
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr₀act
    have hr₀_eq_r : r₀ = r := by
      apply idg.nodeId_injective
      rw [← hr₀act.1.2, ← hrcid]
      exact hm.1 r₀ r (hr₀v.trans hvr)
    subst hr₀_eq_r
    have hall_bulk : ∀ w, (grownGraph idg s.support).Reachable v w → w ∈ idg.bulk := by
      intro w hvw
      by_contra hnb
      have hlt := idg.boundary_lt_bulk hnb hr₀act.1.1
      have hle := hrmin w hvw
      omega
    have hdisj : Disjoint idg.toDecodingGraph.boundary (clusterFinset idg s.support v) := by
      rw [Finset.disjoint_left]
      intro w hwb hwK
      exact (idg.mem_boundary_iff.mp hwb) (hall_bulk w ((mem_clusterFinset_iff idg _).mp hwK))
    exact ⟨(hranyon hall_bulk).mp hr₀act.2, hdisj⟩
  · rintro ⟨hodd, hdisj⟩
    have hall_bulk : ∀ w, (grownGraph idg s.support).Reachable v w → w ∈ idg.bulk := by
      intro w hvw
      by_contra hnb
      exact Finset.disjoint_left.mp hdisj (idg.mem_boundary_iff.mpr hnb)
        ((mem_clusterFinset_iff idg _).mpr hvw)
    have hr_bulk : r ∈ idg.bulk := hall_bulk r hvr
    have hr_anyon : s.anyon r = true := (hranyon hall_bulk).mpr hodd
    have hr_pre : (stepPresyncing idg s).active r = true := by
      rw [stepPresyncing_active]
      simp [hr_bulk, hrcid, hr_anyon]
    have hr_end : sEnd.active r = true :=
      (stepSyncing_active_iff idg (stepPresyncing idg s) k r).mpr
        ⟨r, hr_pre, SimpleGraph.Reachable.refl r, by simp⟩
    exact hact_reach r v hvr.symm hr_end

end MergingAndSyncingCorrectness

section GrowthRoundBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Abstract one growth round of Syndrome Validation (mapping support `sup_r` to `sup_{r+1}`):
every vertex whose cluster is active grows all incident unfully grown edges by `1/2`
(`main.tex`, Section 2.2.1, L591–602). -/
noncomputable def growthRoundSupport (idg : IndexedDecodingGraph V)
    (S : Finset V) (sup : Sym2 V → EdgeSupport) : Sym2 V → EdgeSupport := by
  classical
  exact (stepGrowing { alufInit idg S with
    active := fun v ↦ decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup v)),
    support := sup }).support

/-- Support evaluation on `s(u, v)` after one abstract growth round, given boolean flags
matching `ClusterActive` at `u` and `v`. -/
theorem growthRoundSupport_mk (idg : IndexedDecodingGraph V) (S : Finset V)
    (sup : Sym2 V → EdgeSupport) (u v : V) {bu bv : Bool}
    (hu : bu = true ↔ ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup u))
    (hv : bv = true ↔ ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup v)) :
    growthRoundSupport idg S sup s(u, v) =
      match (generalizing := false) bu, bv with
      | true, true => (sup s(u, v)).incHalf.incHalf
      | true, false => (sup s(u, v)).incHalf
      | false, true => (sup s(u, v)).incHalf
      | false, false => sup s(u, v) := by
  classical
  unfold growthRoundSupport
  rw [stepGrowing_support_mk]
  dsimp only
  have hbu : decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup u)) = bu := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, hu]
  have hbv : decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup v)) = bv := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, hv]
  rw [hbu, hbv]
  cases bu <;> cases bv <;> rfl

/-- `growthRoundSupport` only enlarges `grownGraph`. -/
private theorem grownGraph_le_growthRoundSupport (idg : IndexedDecodingGraph V)
    (S : Finset V) (sup : Sym2 V → EdgeSupport) :
    grownGraph idg sup ≤ grownGraph idg (growthRoundSupport idg S sup) := by
  classical
  let s' : ALUFState V := { alufInit idg S with
    active := fun v ↦ decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup v)),
    support := sup }
  have hsup : s'.support = sup := rfl
  have hgr : growthRoundSupport idg S sup = (stepGrowing s').support := rfl
  rw [← hsup, hgr]
  exact grownGraph_le_stepGrowing idg s'

/-- Helper: if cluster `K` is active after `r` growth rounds, there exists a vertex `v₀ ∈ K`
whose cluster was active in EVERY round `0, 1, ..., r - 1` as well as round `r`. -/
private theorem exists_always_active_vertex (idg : IndexedDecodingGraph V)
    {S : Finset V} (hS : S ⊆ idg.bulk) :
    ∀ (r : ℕ) (v : V),
      ClusterActive idg.toDecodingGraph S
        (clusterSubgraph idg ((growthRoundSupport idg S)^[r] (fun _ ↦ .zero)) v) →
      ∃ v₀ : V,
        (grownGraph idg ((growthRoundSupport idg S)^[r] (fun _ ↦ .zero))).Reachable v v₀ ∧
        ∀ j ≤ r,
          ClusterActive idg.toDecodingGraph S
            (clusterSubgraph idg ((growthRoundSupport idg S)^[j] (fun _ ↦ .zero)) v₀) := by
  classical
  intro r
  induction r with
  | zero =>
    intro v hact
    refine ⟨v, SimpleGraph.Reachable.refl v, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; exact hact
  | succ r ih =>
    intro v hact
    let supPrev := (growthRoundSupport idg S)^[r] (fun _ ↦ .zero)
    let supCurr := (growthRoundSupport idg S)^[r + 1] (fun _ ↦ .zero)
    have hstep_eq : supCurr = growthRoundSupport idg S supPrev :=
      Function.iterate_succ_apply' _ r _
    have hle : grownGraph idg supPrev ≤ grownGraph idg supCurr := by
      rw [hstep_eq]
      exact grownGraph_le_growthRoundSupport idg S supPrev
    let K := clusterFinset idg supCurr v
    have hlem := (cluster_active_iff_finset idg.toDecodingGraph hS
      (clusterSubgraph_connected idg supCurr v)).mp hact
    have hKodd : Odd (K.filter (fun w ↦ w ∈ S)).card := by
      have hEq : K.filter (fun w ↦ w ∈ S) =
          S.filter (fun w ↦ w ∈ (clusterSubgraph idg supCurr v).verts) := by
        ext w; simp [K]; tauto
      rw [hEq]; exact hlem.1
    have hKdisj : Disjoint idg.boundary K := by
      have hEq : Finset.univ.filter (fun w ↦ w ∈ (clusterSubgraph idg supCurr v).verts) = K := by
        ext w; simp [K]
      rw [← hEq]; exact hlem.2
    let G₀ := grownGraph idg supPrev
    let comps : Finset G₀.ConnectedComponent := K.image G₀.connectedComponentMk
    have hpart :
        (K.filter (fun w ↦ w ∈ S)).card =
          ∑ c ∈ comps,
            ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
              (fun w ↦ w ∈ S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, comps,
          Finset.mem_image]
        constructor
        · intro ⟨hwK, hwS⟩
          exact ⟨G₀.connectedComponentMk w, ⟨w, hwK, rfl⟩, rfl, hwS⟩
        · rintro ⟨_, ⟨x, hxK, rfl⟩, hcomp, hwS⟩
          have hx1 : (grownGraph idg supCurr).Reachable v x := (mem_clusterFinset_iff idg _).mp hxK
          have hreach0 : G₀.Reachable x w := (SimpleGraph.ConnectedComponent.eq.mp hcomp).symm
          exact ⟨(mem_clusterFinset_iff idg _).mpr (hx1.trans (hreach0.mono hle)), hwS⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
        exact hne (h1.symm.trans h2)
    have hex_odd : ∃ c ∈ comps,
        Odd ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
          (fun w ↦ w ∈ S)).card := by
      by_contra hall
      push Not at hall
      have hev : Even (∑ c ∈ comps,
          ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
            (fun w ↦ w ∈ S)).card) := by
        rw [Nat.even_iff, Finset.sum_nat_mod]
        have hz : ∀ c ∈ comps,
            ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
              (fun w ↦ w ∈ S)).card % 2 = 0 := fun c hc ↦
          Nat.even_iff.mp (hall c hc)
        rw [Finset.sum_eq_zero hz]
        simp
      rw [← hpart] at hev
      exact (Nat.not_odd_iff_even.mpr hev) hKodd
    obtain ⟨c, hc_mem, hc_odd⟩ := hex_odd
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc_mem
    have hcomp_eq :
        Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = G₀.connectedComponentMk x) =
          clusterFinset idg supPrev x := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.eq,
        mem_clusterFinset_iff]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hx_act : ClusterActive idg.toDecodingGraph S (clusterSubgraph idg supPrev x) := by
      rw [cluster_active_iff_finset idg.toDecodingGraph hS
        (clusterSubgraph_connected idg supPrev x)]
      have hsub : clusterFinset idg supPrev x ⊆ K := by
        intro w hw
        have hx1 : (grownGraph idg supCurr).Reachable v x := (mem_clusterFinset_iff idg _).mp hxK
        exact (mem_clusterFinset_iff idg _).mpr
          (hx1.trans (((mem_clusterFinset_iff idg _).mp hw).mono hle))
      rw [hcomp_eq] at hc_odd
      refine ⟨?_, ?_⟩
      · have hEq : S.filter (fun w ↦ w ∈ (clusterSubgraph idg supPrev x).verts) =
            (clusterFinset idg supPrev x).filter (fun w ↦ w ∈ S) := by
          ext w; simp; tauto
        rw [hEq]; exact hc_odd
      · have hEq : Finset.univ.filter (fun w ↦ w ∈ (clusterSubgraph idg supPrev x).verts) =
            clusterFinset idg supPrev x := by
          ext w; simp
        rw [hEq]; exact hKdisj.mono_right hsub
    obtain ⟨v₀, hxv₀, hall_prev⟩ := ih x hx_act
    have hvv₀ : (grownGraph idg supCurr).Reachable v v₀ :=
      ((mem_clusterFinset_iff idg _).mp hxK).trans (hxv₀.mono hle)
    refine ⟨v₀, hvv₀, fun j hj ↦ ?_⟩
    by_cases hjeq : j = r + 1
    · subst hjeq
      rw [clusterSubgraph_eq_of_reachable idg supCurr hvv₀.symm]
      exact hact
    · exact hall_prev j (by omega)

/-- Helper: if `v₀`'s cluster is active at every round `j < 2 * k`, then every vertex `w` at
graph distance `≤ k` from `v₀` lies in `v₀`'s cluster after `2 * k` growth rounds. -/
private theorem reachable_of_always_active_dist_le (idg : IndexedDecodingGraph V)
    {S : Finset V} :
    ∀ (k : ℕ) (v₀ w : V),
      (∀ j < 2 * k,
        ClusterActive idg.toDecodingGraph S
          (clusterSubgraph idg ((growthRoundSupport idg S)^[j] (fun _ ↦ .zero)) v₀)) →
      idg.graph.Reachable v₀ w →
      idg.graph.dist v₀ w ≤ k →
      (grownGraph idg ((growthRoundSupport idg S)^[2 * k] (fun _ ↦ .zero))).Reachable v₀ w := by
  classical
  intro k
  induction k with
  | zero =>
    intro v₀ w _ hreach hdist
    have heq : v₀ = w := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
      (Nat.eq_zero_of_le_zero hdist)).resolve_right (not_not.mpr hreach)
    subst heq; exact SimpleGraph.Reachable.refl v₀
  | succ k ih =>
    intro v₀ w hall hreach hdist
    by_cases hle : idg.graph.dist v₀ w ≤ k
    · have hprev := ih v₀ w (fun j hj ↦ hall j (by omega)) hreach hle
      have hmono : grownGraph idg ((growthRoundSupport idg S)^[2 * k] (fun _ ↦ .zero)) ≤
          grownGraph idg ((growthRoundSupport idg S)^[2 * (k + 1)] (fun _ ↦ .zero)) := by
        have h1 : grownGraph idg ((growthRoundSupport idg S)^[2 * k] (fun _ ↦ .zero)) ≤
            grownGraph idg ((growthRoundSupport idg S)^[2 * k + 1] (fun _ ↦ .zero)) := by
          rw [Function.iterate_succ_apply']
          exact grownGraph_le_growthRoundSupport idg S _
        have h2 : grownGraph idg ((growthRoundSupport idg S)^[2 * k + 1] (fun _ ↦ .zero)) ≤
            grownGraph idg ((growthRoundSupport idg S)^[2 * k + 2] (fun _ ↦ .zero)) := by
          have hstep : (growthRoundSupport idg S)^[2 * k + 2] (fun _ ↦ .zero) =
              growthRoundSupport idg S ((growthRoundSupport idg S)^[2 * k + 1] (fun _ ↦ .zero)) :=
            Function.iterate_succ_apply' _ (2 * k + 1) _
          rw [hstep]
          exact grownGraph_le_growthRoundSupport idg S _
        exact le_trans h1 h2
      exact hprev.mono hmono
    · obtain ⟨u, hu_reach0, hdist_u, huw⟩ :=
        exists_pred_of_dist_pos_le hreach (by omega) hdist
      have hwu : idg.graph.Adj w u := huw.symm
      have hu_reach :
          (grownGraph idg ((growthRoundSupport idg S)^[2 * k] (fun _ ↦ .zero))).Reachable v₀ u :=
        ih v₀ u (fun j hj ↦ hall j (by omega)) hu_reach0 hdist_u
      let sup0 := (growthRoundSupport idg S)^[2 * k] (fun _ ↦ .zero)
      let sup1 := (growthRoundSupport idg S)^[2 * k + 1] (fun _ ↦ .zero)
      let sup2 := (growthRoundSupport idg S)^[2 * (k + 1)] (fun _ ↦ .zero)
      have hsup1_eq : sup1 = growthRoundSupport idg S sup0 :=
        Function.iterate_succ_apply' _ _ _
      have hsup2_eq : sup2 = growthRoundSupport idg S sup1 :=
        Function.iterate_succ_apply' _ _ _
      have h01 : grownGraph idg sup0 ≤ grownGraph idg sup1 := by
        rw [hsup1_eq]
        exact grownGraph_le_growthRoundSupport idg S sup0
      have h12 : grownGraph idg sup1 ≤ grownGraph idg sup2 := by
        rw [hsup2_eq]
        exact grownGraph_le_growthRoundSupport idg S sup1
      have hu_act0 : ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup0 u) := by
        rw [clusterSubgraph_eq_of_reachable idg sup0 hu_reach.symm]
        exact hall (2 * k) (by omega)
      have hu_reach1 : (grownGraph idg sup1).Reachable v₀ u := hu_reach.mono h01
      have hu_act1 : ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup1 u) := by
        rw [clusterSubgraph_eq_of_reachable idg sup1 hu_reach1.symm]
        exact hall (2 * k + 1) (by omega)
      have hsup1_ne_zero : sup1 s(u, w) ≠ .zero := by
        rw [hsup1_eq]
        unfold growthRoundSupport
        rw [stepGrowing_support_mk]
        dsimp only
        rw [decide_eq_true hu_act0]
        cases sup0 s(u, w) <;> cases decide (ClusterActive idg.toDecodingGraph S
          (clusterSubgraph idg sup0 w)) <;> decide
      have hsup2_full : sup2 s(u, w) = .full := by
        rw [hsup2_eq]
        unfold growthRoundSupport
        rw [stepGrowing_support_mk]
        dsimp only
        rw [decide_eq_true hu_act1]
        cases h1 : sup1 s(u, w) with
        | zero => exact absurd h1 hsup1_ne_zero
        | half =>
          cases decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup1 w)) <;> rfl
        | full =>
          cases decide (ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sup1 w)) <;> rfl
      have huw2 : (grownGraph idg sup2).Adj u w := ⟨hwu.symm, hsup2_full⟩
      exact (hu_reach1.mono h12).trans huw2.reachable

/-- **Syndrome-Validation Growth-Round Bound** (`main.tex`, Section 4.3, L1498):
if every vertex of `idg.graph` is within graph distance `≤ D` of some boundary node, then after
`2 * D` growth rounds every cluster is inactive. -/
theorem syndromeValidation_growth_rounds_le (idg : IndexedDecodingGraph V)
    {S : Finset V} (hS : S ⊆ idg.bulk)
    (D : ℕ) (hD : ∀ v : V, ∃ b ∈ idg.boundary, idg.graph.Reachable v b ∧ idg.graph.dist v b ≤ D) :
    ∀ v : V,
      ¬ ClusterActive idg.toDecodingGraph S
          (clusterSubgraph idg ((growthRoundSupport idg S)^[2 * D] (fun _ ↦ .zero)) v) := by
  intro v hact
  obtain ⟨v₀, _, hall⟩ := exists_always_active_vertex idg hS (2 * D) v hact
  obtain ⟨b, hb_bdry, hreach, hdist⟩ := hD v₀
  have hreach_b :
      (grownGraph idg ((growthRoundSupport idg S)^[2 * D] (fun _ ↦ .zero))).Reachable v₀ b :=
    reachable_of_always_active_dist_le idg D v₀ b (fun j hj ↦ hall j (by omega)) hreach hdist
  have hact_v₀ := hall (2 * D) le_rfl
  rw [cluster_active_iff idg.toDecodingGraph hS (clusterSubgraph_connected idg _ v₀)] at hact_v₀
  exact Set.disjoint_left.mp hact_v₀.2 (Finset.mem_coe.mpr hb_bdry)
    ((mem_clusterSubgraph_verts_iff idg _).mpr hreach_b)

/-- Concrete specialization: on `surfaceCode2DLocal d`, syndrome validation terminates in at most
`2 * (d / 2) ≤ d` growth rounds (`main.tex`, Section 4.3, L1498). -/
theorem surfaceCode2D_growth_rounds_le {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (SurfaceVert2D d)} (hS : S ⊆ (surfaceCode2D d).bulk) :
    let idg := (surfaceCode2DLocal d (by omega)).toIndexedDecodingGraph
    ∀ v : SurfaceVert2D d,
      ¬ ClusterActive idg.toDecodingGraph S
          (clusterSubgraph idg ((growthRoundSupport idg S)^[2 * (d / 2)] (fun _ ↦ .zero)) v) := by
  intro idg
  have hdg : idg.toDecodingGraph = surfaceCode2D d :=
    surfaceCode2DLocal_toDecodingGraph d (by omega)
  apply syndromeValidation_growth_rounds_le idg (by rw [hdg]; exact hS) (d / 2)
  intro v
  obtain ⟨b, hb, hdist⟩ := surfaceCode2D_exists_boundary_dist_le v
  have hgraph : idg.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
  have hbdry : idg.boundary = (surfaceCode2D d).boundary := congrArg DecodingGraph.boundary hdg
  rw [hgraph, hbdry]
  exact ⟨b, hb, surfaceCode2D_connected hd v b, hdist⟩

/-- Concrete specialization: on `surfaceCode3DLocal d τ`, syndrome validation terminates in at most
`2 * (d / 2) ≤ d` growth rounds (`main.tex`, Section 4.3, L1498). -/
theorem surfaceCode3D_growth_rounds_le {d τ : ℕ} (hd : 2 ≤ d) (hτ : 1 ≤ τ)
    {S : Finset (SurfaceVert3D d τ)} (hS : S ⊆ (surfaceCode3D d τ).bulk) :
    let idg := (surfaceCode3DLocal d τ (by omega) hτ).toIndexedDecodingGraph
    ∀ v : SurfaceVert3D d τ,
      ¬ ClusterActive idg.toDecodingGraph S
          (clusterSubgraph idg ((growthRoundSupport idg S)^[2 * (d / 2)] (fun _ ↦ .zero)) v) := by
  intro idg
  have hdg : idg.toDecodingGraph = surfaceCode3D d τ :=
    surfaceCode3DLocal_toDecodingGraph d τ (by omega) hτ
  apply syndromeValidation_growth_rounds_le idg (by rw [hdg]; exact hS) (d / 2)
  intro v
  obtain ⟨b, hb, hdist⟩ := surfaceCode3D_exists_boundary_dist_le v
  have hgraph : idg.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
  have hbdry : idg.boundary = (surfaceCode3D d τ).boundary := congrArg DecodingGraph.boundary hdg
  rw [hgraph, hbdry]
  exact ⟨b, hb, surfaceCode3D_connected hd hτ v b, hdist⟩

end GrowthRoundBound

end Papers.arxiv_2305_18534
