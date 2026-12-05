module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.SpinePruning
public import Papers.arxiv_2307_01967.WordRAM.CSRProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Separator Marking and Two-Pass Edge Sorting/Pruning (`DAWGPostProg`)

Certified `Memory.Prog` implementations (`Realizes .exact`, zero local work) of the two
post-processing passes between `emitEdgesProg` and `bfsReachProg` in Theorem 1:
1. `sepMarkProg`: marks `sepFlag[v] = 1` iff `isSepNodeBool R t seps v = true` in
   `≤ 4 * V + n + 3 * k + 1` memory operations via the dense order-isomorphic reduced string
   `R_red[0..n)` (no hash tables, polynomial alphabet).
2. `edgeSortPruneProg`: two-pass `csrFromKeysProg` radix sort + separator-edge pruning producing a
   strictly character-sorted CSR adjacency representation `(adjHead, adjChar, adjDst)` of
   `prunedDawgEdges R t seps raw` in `≤ 30 * E + 6 * n + 6 * V + 14` memory operations.

## Main definitions

* `Papers.arxiv_2307_01967.SepMarkArgs`, `Papers.arxiv_2307_01967.SepMarkDisjoint`,
  `Papers.arxiv_2307_01967.sepMarkProg`, `Papers.arxiv_2307_01967.SepMarkSafe`.
* `Papers.arxiv_2307_01967.EdgeSortPruneArgs`, `Papers.arxiv_2307_01967.EdgeSortPruneDisjoint`,
  `Papers.arxiv_2307_01967.edgeSortPruneProg`, `Papers.arxiv_2307_01967.EdgeSortPruneSafe`.

## Main results

* `Papers.arxiv_2307_01967.sepMarkProg_realizes`, `Papers.arxiv_2307_01967.sepMarkProg_spec`.
* `Papers.arxiv_2307_01967.edgeSortPruneProg_realizes`,
  `Papers.arxiv_2307_01967.edgeSortPruneProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem nat_count_congr_post {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ {n : ℕ}, (∀ i < n, p i ↔ q i) → Nat.count p n = Nat.count q n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, Nat.count_succ,
      nat_count_congr_post fun i hi => h i (Nat.lt_succ_of_lt hi)]
    by_cases hp : p n
    · have hq := (h n (Nat.lt_succ_self n)).mp hp; simp [hp, hq]
    · have hq : ¬q n := fun hq => hp ((h n (Nat.lt_succ_self n)).mpr hq); simp [hp, hq]

private theorem nat_count_le_of_imp_post {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j → q j) : ∀ n, Nat.count p n ≤ Nat.count q n
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.count_succ, Nat.count_succ]
    have ih := nat_count_le_of_imp_post h n
    by_cases hp : p n
    · have hq := h n hp; simp only [hp, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega

private theorem nat_count_eq_of_forall_post {p : ℕ → Prop} [DecidablePred p] :
    ∀ {n : ℕ}, (∀ i < n, p i) → Nat.count p n = n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.count_succ, nat_count_eq_of_forall_post fun i hi => h i (Nat.lt_succ_of_lt hi),
      ite_eq_left (h n (Nat.lt_succ_self n))]

/-! ### Part 1: Separator node marking (`sepMarkProg`) -/

public section

/-- Eight-word descriptor for `O(V + n + k)` separator-node marking via `R_red[0..n)`. -/
structure SepMarkArgs where
  /-- Reduced reversed string `R_red[0..n)` base address (values `≤ n`). -/
  rRedBase : ℕ
  /-- Reversed positions `sepRevPos[0..k)` of the `k` unique end-markers in `R`. -/
  sepRevPosBase : ℕ
  /-- LCP-tree `rep[0..V)` base address. -/
  repBase : ℕ
  /-- Scratch reduced-symbol flag array `isSepRed[0..n+1)` base address. -/
  isSepRedBase : ℕ
  /-- Output separator node flag array `sepFlag[0..V)` base address (`0` or `1`). -/
  sepFlagBase : ℕ
  /-- Number of LCP-tree nodes `V`. -/
  V : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Number of strings `k`. -/
  k : ℕ

/-- Faithful eight-word encoding of `SepMarkArgs`. -/
word_enc_structure encSepMarkArgs : SepMarkArgs where
  rRedBase : wordWords, sepRevPosBase : wordWords, repBase : wordWords,
  isSepRedBase : wordWords, sepFlagBase : wordWords, V : wordWords, n : wordWords, k : wordWords

/-- Registered `WordEncoding` for `SepMarkArgs`. -/
instance : WordEncoding SepMarkArgs := ⟨8, encSepMarkArgs⟩

/-- Disjointness of writable buffers `(isSepRed, sepFlag)` from read-only inputs
`(rRed, sepRevPos, rep)` and from each other. -/
structure SepMarkDisjoint (d : SepMarkArgs) : Prop where
  /-- `rRed` disjoint from `isSepRed`. -/
  rr_is : d.rRedBase + d.n ≤ d.isSepRedBase ∨ d.isSepRedBase + (d.n + 1) ≤ d.rRedBase
  /-- `rRed` disjoint from `sepFlag`. -/
  rr_sf : d.rRedBase + d.n ≤ d.sepFlagBase ∨ d.sepFlagBase + d.V ≤ d.rRedBase
  /-- `sepRevPos` disjoint from `isSepRed`. -/
  sp_is : d.sepRevPosBase + d.k ≤ d.isSepRedBase ∨ d.isSepRedBase + (d.n + 1) ≤ d.sepRevPosBase
  /-- `sepRevPos` disjoint from `sepFlag`. -/
  sp_sf : d.sepRevPosBase + d.k ≤ d.sepFlagBase ∨ d.sepFlagBase + d.V ≤ d.sepRevPosBase
  /-- `rep` disjoint from `isSepRed`. -/
  rp_is : d.repBase + d.V ≤ d.isSepRedBase ∨ d.isSepRedBase + (d.n + 1) ≤ d.repBase
  /-- `rep` disjoint from `sepFlag`. -/
  rp_sf : d.repBase + d.V ≤ d.sepFlagBase ∨ d.sepFlagBase + d.V ≤ d.repBase
  /-- `isSepRed` disjoint from `sepFlag`. -/
  is_sf : d.isSepRedBase + (d.n + 1) ≤ d.sepFlagBase ∨ d.sepFlagBase + d.V ≤ d.isSepRedBase

end

private structure MarkSepRedArgs where
  rRedBase : ℕ
  sepRevPosBase : ℕ
  isSepRedBase : ℕ
  k : ℕ

private word_enc_structure encMarkSepRedArgs : MarkSepRedArgs where
  rRedBase : wordWords, sepRevPosBase : wordWords, isSepRedBase : wordWords, k : wordWords

private instance : WordEncoding MarkSepRedArgs := ⟨4, encMarkSepRedArgs⟩

private def markSepRedStep (x : MarkSepRedArgs × ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (x.1.sepRevPosBase + x.2)
  let c ← Memory.read (x.1.rRedBase + p)
  Memory.write (x.1.isSepRedBase + c) 1
  pure (x.2 + 1)

private abbrev MarkSepRedStepSafe (w : ℕ) (x : MarkSepRedArgs × ℕ) (s : Memory.State) : Prop :=
  let p := s.mem (x.1.sepRevPosBase + x.2)
  let c := s.mem (x.1.rRedBase + p)
  Fits w 1 ∧ Fits w (x.1.sepRevPosBase + x.2) ∧ Fits w (x.1.rRedBase + p) ∧
    Fits w (x.1.isSepRedBase + c) ∧ Fits w (x.2 + 1)

private theorem markSepRedStep_realizes :
    Realizes .exact markSepRedStep (appendWords encMarkSepRedArgs wordWords) wordWords
      MarkSepRedStepSafe (fun _ _ => 0) := by
  unfold markSepRedStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private def markSepRedProg (d : MarkSepRedArgs) : Memory.Prog ℕ :=
  iterate markSepRedStep d d.k 0

private def MarkSepRedSafe (w : ℕ) (d : MarkSepRedArgs) (s : Memory.State) : Prop :=
  iterationSafe markSepRedStep MarkSepRedStepSafe w d d.k 0 s

private theorem markSepRedProg_realizes :
    Realizes .exact markSepRedProg encMarkSepRedArgs wordWords MarkSepRedSafe (fun _ _ => 0) := by
  unfold markSepRedProg
  realize [markSepRedStep_realizes]
  exact h

private structure MarkSepNodesArgs where
  rRedBase : ℕ
  repBase : ℕ
  isSepRedBase : ℕ
  sepFlagBase : ℕ
  V : ℕ

private word_enc_structure encMarkSepNodesArgs : MarkSepNodesArgs where
  rRedBase : wordWords, repBase : wordWords, isSepRedBase : wordWords,
  sepFlagBase : wordWords, V : wordWords

private instance : WordEncoding MarkSepNodesArgs := ⟨5, encMarkSepNodesArgs⟩

private def markSepNodesStep (x : MarkSepNodesArgs × ℕ) : Memory.Prog ℕ := do
  if x.2 = 0 then
    Memory.write x.1.sepFlagBase 0
    pure 1
  else
    let rp ← Memory.read (x.1.repBase + x.2)
    let c ← Memory.read (x.1.rRedBase + rp)
    let f ← Memory.read (x.1.isSepRedBase + c)
    Memory.write (x.1.sepFlagBase + x.2) f
    pure (x.2 + 1)

private abbrev MarkSepNodesStepSafe (w : ℕ) (x : MarkSepNodesArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    (x.2 ≠ 0 →
      let rp := s.mem (x.1.repBase + x.2)
      let c := s.mem (x.1.rRedBase + rp)
      Fits w (x.1.repBase + x.2) ∧ Fits w (x.1.rRedBase + rp) ∧
        Fits w (x.1.isSepRedBase + c) ∧ Fits w (x.1.sepFlagBase + x.2) ∧ Fits w (x.2 + 1))

private theorem markSepNodesStep_realizes :
    Realizes .exact markSepNodesStep (appendWords encMarkSepNodesArgs wordWords) wordWords
      MarkSepNodesStepSafe (fun _ _ => 0) := by
  unfold markSepNodesStep
  realize
  all_goals
    rcases h with ⟨h1, hne⟩
    first
    | exact h1
    | exact (hne (by omega)).1
    | exact (hne (by omega)).2.1
    | exact (hne (by omega)).2.2.1
    | exact (hne (by omega)).2.2.2.1
    | exact (hne (by omega)).2.2.2.2

private def markSepNodesProg (d : MarkSepNodesArgs) : Memory.Prog ℕ :=
  iterate markSepNodesStep d d.V 0

private def MarkSepNodesSafe (w : ℕ) (d : MarkSepNodesArgs) (s : Memory.State) : Prop :=
  iterationSafe markSepNodesStep MarkSepNodesStepSafe w d d.V 0 s

private theorem one_le_memoryCost_markSepNodesStep (x : MarkSepNodesArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (markSepNodesStep x) s := by
  unfold markSepNodesStep
  split_ifs
  · rw [memoryCost_bind', memoryCost_write]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

private theorem markSepNodesProg_realizes :
    Realizes .exact markSepNodesProg encMarkSepNodesArgs wordWords MarkSepNodesSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact markSepNodesProg encMarkSepNodesArgs wordWords MarkSepNodesSafe
      (fun d s => iterationWork markSepNodesStep (fun _ _ => 0) d d.V 0 s) := by
    unfold markSepNodesProg
    realize [markSepNodesStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le markSepNodesStep one_le_memoryCost_markSepNodesStep d d.V 0 s
  unfold markSepNodesProg
  omega

public section

/-- `O(V + n + k)` `Memory.Prog` marking `sepFlag[v] = 1` iff `isSepNodeBool R t seps v = true`. -/
def sepMarkProg (d : SepMarkArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.isSepRedBase, d.n + 1⟩
  let _ ← markSepRedProg ⟨d.rRedBase, d.sepRevPosBase, d.isSepRedBase, d.k⟩
  let _ ← markSepNodesProg ⟨d.rRedBase, d.repBase, d.isSepRedBase, d.sepFlagBase, d.V⟩
  pure d.V

/-- Safety precondition for `sepMarkProg`. -/
def SepMarkSafe (w : ℕ) (d : SepMarkArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (zeroFillProg ⟨d.isSepRedBase, d.n + 1⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (markSepRedProg ⟨d.rRedBase, d.sepRevPosBase, d.isSepRedBase, d.k⟩)
  Fits w 1 ∧ Fits w (d.n + 1) ∧ ZeroFillSafe w ⟨d.isSepRedBase, d.n + 1⟩ s ∧
    MarkSepRedSafe w ⟨d.rRedBase, d.sepRevPosBase, d.isSepRedBase, d.k⟩ s₁ ∧
    MarkSepNodesSafe w ⟨d.rRedBase, d.repBase, d.isSepRedBase, d.sepFlagBase, d.V⟩ s₂

/-- `realize` certificate for `sepMarkProg` (`Realizes .exact`, zero local work). -/
theorem sepMarkProg_realizes :
    Realizes .exact sepMarkProg encSepMarkArgs wordWords SepMarkSafe (fun _ _ => 0) := by
  unfold sepMarkProg
  realize [zeroFillProg_realizes, markSepRedProg_realizes, markSepNodesProg_realizes]
  all_goals
    rcases h with ⟨_, hn1, hz, hr, hm⟩
    first | exact hn1 | exact hz | exact hr | exact hm

/-- **Complete Linear-Time Specification of `sepMarkProg`**:
Marks `sepFlag[v] = if isSepNodeBool R t seps v then 1 else 0` for all `v < d.V` in at most
`4 * d.V + d.n + 3 * d.k + 1` memory operations. -/
theorem sepMarkProg_spec {w : ℕ} (d : SepMarkArgs) {R : List ℕ} {t : LCPTree}
    {seps : Fin d.k → ℕ} {s₀ : Memory.State}
    (hd : SepMarkDisjoint d)
    (hrRed_le : ∀ i < d.n, s₀.mem (d.rRedBase + i) ≤ d.n)
    (hrRed_eq : ∀ i < d.n, ∀ j < d.n,
      R.getD i 0 = R.getD j 0 ↔ s₀.mem (d.rRedBase + i) = s₀.mem (d.rRedBase + j))
    (hsepPos : ∀ j : Fin d.k, s₀.mem (d.sepRevPosBase + j.val) < d.n ∧
      R.getD (s₀.mem (d.sepRevPosBase + j.val)) 0 = seps j)
    (hrep_mem : ∀ v < d.V, s₀.mem (d.repBase + v) = t.rep.getD v 0)
    (hrep_lt : ∀ v, 0 < v → v < d.V → t.rep.getD v 0 < d.n)
    (hfr_rr : d.rRedBase + d.n ≤ s₀.frontier) (hfr_sp : d.sepRevPosBase + d.k ≤ s₀.frontier)
    (hfr_rp : d.repBase + d.V ≤ s₀.frontier) (hfr_is : d.isSepRedBase + (d.n + 1) ≤ s₀.frontier)
    (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier)
    (hfit_rr : Fits w (d.rRedBase + d.n)) (hfit_sp : Fits w (d.sepRevPosBase + d.k))
    (hfit_rp : Fits w (d.repBase + d.V)) (hfit_is : Fits w (d.isSepRedBase + (d.n + 1)))
    (hfit_sf : Fits w (d.sepFlagBase + d.V)) :
    let s' := (Memory.spec 0).clientState s₀ (sepMarkProg d)
    SepMarkSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (sepMarkProg d)) ∧
      memoryCost (sepMarkProg d) s₀ ≤ 4 * d.V + d.n + 3 * d.k + 1 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.isSepRedBase ≤ a ∧ a < d.isSepRedBase + (d.n + 1)) →
        ¬(d.sepFlagBase ≤ a ∧ a < d.sepFlagBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, s'.mem (d.sepFlagBase + v) = if isSepNodeBool R t seps v then 1 else 0) := by
  have hfit1 : Fits w 1 := hfit_is.of_le (by omega)
  -- Stage 1: zero-fill isSepRed[0..n+1)
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hz1⟩ :=
    zeroFillProg_spec (w := w) (base := d.isSepRedBase) (len := d.n + 1) (s₀ := s₀) hfr_is hfit_is
  set s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.isSepRedBase, d.n + 1⟩) with hs₁_def
  change s₁.frontier = s₀.frontier at hfr1
  have hs1_rr : ∀ i < d.n, s₁.mem (d.rRedBase + i) = s₀.mem (d.rRedBase + i) := fun i hi =>
    hmod1 _ (by have := hd.rr_is; omega)
  have hs1_sp : ∀ j < d.k, s₁.mem (d.sepRevPosBase + j) = s₀.mem (d.sepRevPosBase + j) :=
    fun j hj => hmod1 _ (by have := hd.sp_is; omega)
  -- Stage 2: markSepRedProg
  let d2 : MarkSepRedArgs := ⟨d.rRedBase, d.sepRevPosBase, d.isSepRedBase, d.k⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, _, _, hmark2⟩ :=
    iterate_spec markSepRedStep MarkSepRedStepSafe w d2 3 d.k
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.isSepRedBase ≤ a ∧ a < d.isSepRedBase + (d.n + 1)) → s.mem a = s₁.mem a) ∧
        (∀ c ≤ d.n, s.mem (d.isSepRedBase + c) =
          if ∃ j < r, s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + j)) = c then 1 else 0))
      (fun a => d.isSepRedBase ≤ a ∧ a < d.isSepRedBase + (d.n + 1))
      (fun r hr idx s ⟨hidx, hsfr, hfr_s, hmk⟩ => by
        subst idx
        have hp_eq : s.mem (d.sepRevPosBase + r) = s₀.mem (d.sepRevPosBase + r) :=
          (hfr_s _ (by have := hd.sp_is; omega)).trans (hs1_sp r hr)
        have hp_lt : s₀.mem (d.sepRevPosBase + r) < d.n := (hsepPos ⟨r, hr⟩).1
        have hc_eq : s.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + r)) =
            s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + r)) :=
          (hfr_s _ (by have := hd.rr_is; omega)).trans (hs1_rr _ hp_lt)
        have hc_le : s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + r)) ≤ d.n := hrRed_le _ hp_lt
        set c := s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + r))
        have hst : (Memory.spec 0).clientState s (markSepRedStep (d2, r)) =
            ⟨Function.update s.mem (d.isSepRedBase + c) 1, s.frontier⟩ := by
          unfold markSepRedStep; dsimp only [d2]
          rw [clientState_bind_read, hp_eq, clientState_bind_read, hc_eq,
            clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (markSepRedStep (d2, r)) = r + 1 := by
          unfold markSepRedStep; dsimp only [d2]
          rw [clientResult_bind_read, hp_eq, clientResult_bind_read, hc_eq,
            clientResult_bind_write, clientResult_pure]
        refine ⟨by unfold MarkSepRedStepSafe; dsimp only [d2]; rw [hp_eq, hc_eq]
                   exact ⟨hfit1, hfit_sp.of_le (by omega), hfit_rr.of_le (by omega),
                     hfit_is.of_le (by omega), hfit_sp.of_le (by omega)⟩,
          by unfold markSepRedStep; dsimp only [d2]
             refine validHistory_read_bind (by omega) ?_; rw [hp_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hc_eq]
             exact validHistory_write_bind (by omega) hfit1 (validHistory_pure w _ _),
          by unfold markSepRedStep; dsimp only [d2]
             exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
               memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)],
          ⟨hres, by rw [hst]; exact hsfr,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr_s a ha,
            fun x hx => by
              rw [hst]; dsimp only
              by_cases hxc : x = c
              · subst hxc
                rw [Function.update_self,
                  ite_eq_left ⟨r, Nat.lt_succ_self r, rfl⟩]
              · rw [Function.update_of_ne (by omega), hmk x hx]
                by_cases hex : ∃ j < r, s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + j)) = x
                · obtain ⟨j, hj, hjeq⟩ := hex
                  rw [ite_eq_left ⟨j, hj, hjeq⟩, ite_eq_left ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩]
                · rw [ite_eq_right hex, ite_eq_right]
                  rintro ⟨j, hj, hjeq⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact hex ⟨j, hlt, hjeq⟩
                  · exact hxc hjeq.symm⟩⟩)
      0 s₁ ⟨rfl, hfr1, fun _ _ => rfl, fun c hc => by
        rw [hz1 c (by omega), ite_eq_right]; rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j hj⟩
  set s₂ := (Memory.spec 0).clientState s₁ (markSepRedProg d2) with hs₂_def
  change s₂.frontier = s₁.frontier at hfr2
  -- Stage 3: markSepNodesProg
  let d3 : MarkSepNodesArgs := ⟨d.rRedBase, d.repBase, d.isSepRedBase, d.sepFlagBase, d.V⟩
  have hs2_rr : ∀ i < d.n, s₂.mem (d.rRedBase + i) = s₀.mem (d.rRedBase + i) := fun i hi =>
    (hmod2 _ (by have := hd.rr_is; omega)).trans (hs1_rr i hi)
  have hs2_rp : ∀ v < d.V, s₂.mem (d.repBase + v) = t.rep.getD v 0 := fun v hv =>
    (hmod2 _ (by have := hd.rp_is; omega)).trans
      ((hmod1 _ (by have := hd.rp_is; omega)).trans (hrep_mem v hv))
  have hmark2_iff : ∀ c ≤ d.n, s₂.mem (d.isSepRedBase + c) =
      if ∃ j < d.k, s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + j)) = c then 1 else 0 :=
    hmark2.2
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, _, _, hsf_out⟩ :=
    iterate_spec markSepNodesStep MarkSepNodesStepSafe w d3 4 d.V
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.sepFlagBase ≤ a ∧ a < d.sepFlagBase + d.V) → s.mem a = s₂.mem a) ∧
        (∀ v < r, s.mem (d.sepFlagBase + v) = if isSepNodeBool R t seps v then 1 else 0))
      (fun a => d.sepFlagBase ≤ a ∧ a < d.sepFlagBase + d.V)
      (fun r hr idx s ⟨hidx, hsfr, hfr_s, hdone⟩ => by
        subst idx
        by_cases hr0 : r = 0
        · subst hr0
          have hst : (Memory.spec 0).clientState s (markSepNodesStep (d3, 0)) =
              ⟨Function.update s.mem d.sepFlagBase 0, s.frontier⟩ := by
            unfold markSepNodesStep; dsimp only [d3]
            rw [ite_eq_left rfl, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (markSepNodesStep (d3, 0)) = 1 := by
            unfold markSepNodesStep; dsimp only [d3]
            rw [ite_eq_left rfl, clientResult_bind_write, clientResult_pure]
          refine ⟨by unfold MarkSepNodesStepSafe; exact ⟨hfit1, fun h => absurd rfl h⟩,
            by unfold markSepNodesStep; dsimp only [d3]; rw [ite_eq_left rfl]
               exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
            by unfold markSepNodesStep; dsimp only [d3]; rw [ite_eq_left rfl]
               exact memoryCost_write_bind_le fun _ _ => by simp [memoryCost_pure],
            by rw [hst],
            fun a ha => by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)],
            ⟨hres, by rw [hst]; exact hsfr,
              fun a ha => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr_s a ha,
              fun v hv => by
                have hv0 : v = 0 := by omega
                subst hv0; rw [hst]; dsimp only
                rw [Nat.add_zero, Function.update_self]; simp [isSepNodeBool_val]⟩⟩
        · have hrp_lt : t.rep.getD r 0 < d.n := hrep_lt r (by omega) hr
          have hrp_eq : s.mem (d.repBase + r) = t.rep.getD r 0 :=
            (hfr_s _ (by have := hd.rp_sf; omega)).trans (hs2_rp r hr)
          have hc_eq : s.mem (d.rRedBase + t.rep.getD r 0) =
              s₀.mem (d.rRedBase + t.rep.getD r 0) :=
            (hfr_s _ (by have := hd.rr_sf; omega)).trans (hs2_rr _ hrp_lt)
          have hc_le : s₀.mem (d.rRedBase + t.rep.getD r 0) ≤ d.n := hrRed_le _ hrp_lt
          set c := s₀.mem (d.rRedBase + t.rep.getD r 0)
          have hf_eq : s.mem (d.isSepRedBase + c) = s₂.mem (d.isSepRedBase + c) :=
            hfr_s _ (by have := hd.is_sf; omega)
          have hf_val : s₂.mem (d.isSepRedBase + c) =
              if isSepNodeBool R t seps r then 1 else 0 := by
            rw [hmark2_iff c hc_le]
            have hiff : (∃ j < d.k, s₀.mem (d.rRedBase + s₀.mem (d.sepRevPosBase + j)) = c) ↔
                isSepNodeBool R t seps r = true := by
              simp only [isSepNodeBool_val, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
                List.mem_finRange, true_and]
              constructor
              · rintro ⟨j, hj, hjeq⟩
                refine ⟨by omega, ⟨j, hj⟩, ?_⟩
                have ⟨hp_lt, hR_sep⟩ := hsepPos ⟨j, hj⟩
                have hR_eq := (hrRed_eq _ hp_lt _ hrp_lt).mpr hjeq
                exact hR_eq.symm.trans hR_sep
              · rintro ⟨_, j, hR_eq⟩
                refine ⟨j.val, j.isLt, ?_⟩
                have ⟨hp_lt, hR_sep⟩ := hsepPos j
                exact (hrRed_eq _ hp_lt _ hrp_lt).mp (hR_sep.trans hR_eq.symm)
            by_cases hb : isSepNodeBool R t seps r = true
            · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb]
            · rw [ite_eq_right (fun h => hb (hiff.mp h)), ite_eq_right hb]
          have hst : (Memory.spec 0).clientState s (markSepNodesStep (d3, r)) =
              ⟨Function.update s.mem (d.sepFlagBase + r)
                (if isSepNodeBool R t seps r then 1 else 0), s.frontier⟩ := by
            unfold markSepNodesStep; dsimp only [d3]
            rw [ite_eq_right hr0, clientState_bind_read, hrp_eq, clientState_bind_read, hc_eq,
              clientState_bind_read, hf_eq, hf_val, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s (markSepNodesStep (d3, r)) = r + 1 := by
            unfold markSepNodesStep; dsimp only [d3]
            rw [ite_eq_right hr0, clientResult_bind_read, hrp_eq, clientResult_bind_read, hc_eq,
              clientResult_bind_read, hf_eq, hf_val, clientResult_bind_write, clientResult_pure]
          refine ⟨by unfold MarkSepNodesStepSafe; dsimp only [d3]; rw [hrp_eq, hc_eq]
                     exact ⟨hfit1, fun _ => ⟨hfit_rp.of_le (by omega), hfit_rr.of_le (by omega),
                       hfit_is.of_le (by omega), hfit_sf.of_le (by omega),
                       hfit_sf.of_le (by omega)⟩⟩,
            by unfold markSepNodesStep; dsimp only [d3]; rw [ite_eq_right hr0]
               refine validHistory_read_bind (by omega) ?_; rw [hrp_eq]
               refine validHistory_read_bind (by omega) ?_; rw [hc_eq]
               refine validHistory_read_bind (by omega) ?_; rw [hf_eq, hf_val]
               refine validHistory_write_bind (by omega) ?_ (validHistory_pure w _ _)
               split_ifs <;> [exact hfit1; exact fits_zero w],
            by unfold markSepNodesStep; dsimp only [d3]; rw [ite_eq_right hr0]
               exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                 memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
            by rw [hst],
            fun a ha => by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)],
            ⟨hres, by rw [hst]; exact hsfr,
              fun a ha => by
                rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr_s a ha,
              fun v hv => by
                rw [hst]; dsimp only
                rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                · rw [Function.update_of_ne (by omega)]; exact hdone v hlt
                · exact Function.update_self _ _ _⟩⟩)
      0 s₂ ⟨rfl, hfr2.trans hfr1, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  set s₃ := (Memory.spec 0).clientState s₂ (markSepNodesProg d3) with hs₃_def
  have hst_all : (Memory.spec 0).clientState s₀ (sepMarkProg d) = s₃ := by
    unfold sepMarkProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
      clientState_pure]
  have hsf_all : SepMarkSafe w d s₀ := by
    unfold SepMarkSafe; dsimp only; rw [← hs₁_def, ← hs₂_def]
    exact ⟨hfit1, hfit_is.of_le (by omega), hsf1, hsf2, hsf3⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (sepMarkProg d)) := by
    unfold sepMarkProg
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₂_def]
    exact validHistory_bind_step hv3 (validHistory_pure w _ _)
  have hmc_all : memoryCost (sepMarkProg d) s₀ ≤ 4 * d.V + d.n + 3 * d.k + 1 := by
    unfold sepMarkProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind',
      memoryCost_pure]
    unfold markSepRedProg markSepNodesProg
    dsimp only [d2, d3] at hmc2 hmc3 ⊢; omega
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfr3.trans (hfr2.trans hfr1),
    fun a h1 h2 => by rw [hst_all]; exact (hmod3 a h2).trans ((hmod2 a h1).trans (hmod1 a h1)),
    fun v hv => by rw [hst_all]; exact hsf_out.2 v hv⟩

end

/-! ### Part 2: Two-pass edge sorting and separator pruning (`edgeSortPruneProg`) -/

public section

/-- Thirteen-word descriptor for `O(E + n + V)` two-pass radix sorting of DAWG edges by
`(src, char)` with simultaneous separator-node outgoing-edge pruning. -/
structure EdgeSortPruneArgs where
  /-- Reduced reversed string `R_red[0..n)` base address (values `≤ n`). -/
  rRedBase : ℕ
  /-- LCP-tree `rep[0..V)` base address. -/
  repBase : ℕ
  /-- Separator node flag array `sepFlag[0..V)` base address (`0` or `1`). -/
  sepFlagBase : ℕ
  /-- Raw edge source array `eSrc[0..E)` base address. -/
  eSrcBase : ℕ
  /-- Raw edge character label array `eChar[0..E)` base address. -/
  eCharBase : ℕ
  /-- Raw edge target array `eDst[0..E)` base address. -/
  eDstBase : ℕ
  /-- Output CSR offsets `adjHead[0..V+2)` base address (`adjHead[0..V+1)` are vertices `0..V`). -/
  adjHead : ℕ
  /-- Output sorted pruned edge characters `adjChar[0..E)` base address. -/
  adjChar : ℕ
  /-- Output sorted pruned edge targets `adjDst[0..E)` base address. -/
  adjDst : ℕ
  /-- Scratch arena of size `5 * E + 2 * n + V + 4`. -/
  scratchBase : ℕ
  /-- Number of vertices `V`. -/
  V : ℕ
  /-- String length `n`. -/
  n : ℕ
  /-- Number of raw edges `E`. -/
  E : ℕ

/-- Faithful thirteen-word encoding of `EdgeSortPruneArgs`. -/
word_enc_structure encEdgeSortPruneArgs : EdgeSortPruneArgs where
  rRedBase : wordWords, repBase : wordWords, sepFlagBase : wordWords,
  eSrcBase : wordWords, eCharBase : wordWords, eDstBase : wordWords,
  adjHead : wordWords, adjChar : wordWords, adjDst : wordWords,
  scratchBase : wordWords, V : wordWords, n : wordWords, E : wordWords

/-- Registered `WordEncoding` for `EdgeSortPruneArgs`. -/
instance : WordEncoding EdgeSortPruneArgs := ⟨13, encEdgeSortPruneArgs⟩

/-- Address `a` lies in one of the six read-only input buffers of `EdgeSortPruneArgs`. -/
abbrev EdgeSortRO (d : EdgeSortPruneArgs) (a : ℕ) : Prop :=
  (d.rRedBase ≤ a ∧ a < d.rRedBase + d.n) ∨ (d.repBase ≤ a ∧ a < d.repBase + d.V) ∨
  (d.sepFlagBase ≤ a ∧ a < d.sepFlagBase + d.V) ∨ (d.eSrcBase ≤ a ∧ a < d.eSrcBase + d.E) ∨
  (d.eCharBase ≤ a ∧ a < d.eCharBase + d.E) ∨ (d.eDstBase ≤ a ∧ a < d.eDstBase + d.E)

/-- Buffer disjointness between the four writable regions `(adjHead, adjChar, adjDst, scratch)` and
all six read-only inputs `(rRed, rep, sepFlag, eSrc, eChar, eDst)`. -/
structure EdgeSortPruneDisjoint (d : EdgeSortPruneArgs) : Prop where
  /-- Read-only inputs disjoint from `adjHead[0..V+2)`. -/
  ro_ah : ∀ a, EdgeSortRO d a → ¬(d.adjHead ≤ a ∧ a < d.adjHead + (d.V + 2))
  /-- Read-only inputs disjoint from `adjChar[0..E)`. -/
  ro_ac : ∀ a, EdgeSortRO d a → ¬(d.adjChar ≤ a ∧ a < d.adjChar + d.E)
  /-- Read-only inputs disjoint from `adjDst[0..E)`. -/
  ro_ad : ∀ a, EdgeSortRO d a → ¬(d.adjDst ≤ a ∧ a < d.adjDst + d.E)
  /-- Read-only inputs disjoint from scratch `[scratchBase, scratchBase + 5*E + 2*n + V + 4)`. -/
  ro_scr : ∀ a, EdgeSortRO d a →
    ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4))
  /-- `adjHead` disjoint from `adjChar`. -/
  ah_ac : d.adjHead + (d.V + 2) ≤ d.adjChar ∨ d.adjChar + d.E ≤ d.adjHead
  /-- `adjHead` disjoint from `adjDst`. -/
  ah_ad : d.adjHead + (d.V + 2) ≤ d.adjDst ∨ d.adjDst + d.E ≤ d.adjHead
  /-- `adjHead` disjoint from `scratch`. -/
  ah_scr : d.adjHead + (d.V + 2) ≤ d.scratchBase ∨
    d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4) ≤ d.adjHead
  /-- `adjChar` disjoint from `adjDst`. -/
  ac_ad : d.adjChar + d.E ≤ d.adjDst ∨ d.adjDst + d.E ≤ d.adjChar
  /-- `adjChar` disjoint from `scratch`. -/
  ac_scr : d.adjChar + d.E ≤ d.scratchBase ∨
    d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4) ≤ d.adjChar
  /-- `adjDst` disjoint from `scratch`. -/
  ad_scr : d.adjDst + d.E ≤ d.scratchBase ∨
    d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4) ≤ d.adjDst

end

private structure FillKey1Args where
  rRedBase : ℕ
  repBase : ℕ
  eDstBase : ℕ
  key1Base : ℕ
  E : ℕ

private word_enc_structure encFillKey1Args : FillKey1Args where
  rRedBase : wordWords, repBase : wordWords, eDstBase : wordWords,
  key1Base : wordWords, E : wordWords

private instance : WordEncoding FillKey1Args := ⟨5, encFillKey1Args⟩

private def fillKey1Step (x : FillKey1Args × ℕ) : Memory.Prog ℕ := do
  let y ← Memory.read (x.1.eDstBase + x.2)
  let rp ← Memory.read (x.1.repBase + y)
  let c ← Memory.read (x.1.rRedBase + rp)
  Memory.write (x.1.key1Base + x.2) c
  pure (x.2 + 1)

private abbrev FillKey1StepSafe (w : ℕ) (x : FillKey1Args × ℕ) (s : Memory.State) : Prop :=
  let y := s.mem (x.1.eDstBase + x.2)
  let rp := s.mem (x.1.repBase + y)
  Fits w (x.1.eDstBase + x.2) ∧ Fits w (x.1.repBase + y) ∧
    Fits w (x.1.rRedBase + rp) ∧ Fits w (x.1.key1Base + x.2) ∧ Fits w (x.2 + 1)

private theorem fillKey1Step_realizes :
    Realizes .exact fillKey1Step (appendWords encFillKey1Args wordWords) wordWords
      FillKey1StepSafe (fun _ _ => 0) := by
  unfold fillKey1Step
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private def fillKey1Prog (d : FillKey1Args) : Memory.Prog ℕ :=
  iterate fillKey1Step d d.E 0

private def FillKey1Safe (w : ℕ) (d : FillKey1Args) (s : Memory.State) : Prop :=
  iterationSafe fillKey1Step FillKey1StepSafe w d d.E 0 s

private theorem fillKey1Prog_realizes :
    Realizes .exact fillKey1Prog encFillKey1Args wordWords FillKey1Safe (fun _ _ => 0) := by
  unfold fillKey1Prog
  realize [fillKey1Step_realizes]
  exact h

private structure FillKey2Args where
  eSrcBase : ℕ
  sepFlagBase : ℕ
  ord1Base : ℕ
  key2Base : ℕ
  V : ℕ
  E : ℕ

private word_enc_structure encFillKey2Args : FillKey2Args where
  eSrcBase : wordWords, sepFlagBase : wordWords, ord1Base : wordWords,
  key2Base : wordWords, V : wordWords, E : wordWords

private instance : WordEncoding FillKey2Args := ⟨6, encFillKey2Args⟩

private def fillKey2Step (x : FillKey2Args × ℕ) : Memory.Prog ℕ := do
  let idx ← Memory.read (x.1.ord1Base + x.2)
  let u ← Memory.read (x.1.eSrcBase + idx)
  let f ← Memory.read (x.1.sepFlagBase + u)
  Memory.write (x.1.key2Base + x.2) (if f = 0 then u else x.1.V)
  pure (x.2 + 1)

private abbrev FillKey2StepSafe (w : ℕ) (x : FillKey2Args × ℕ) (s : Memory.State) : Prop :=
  let idx := s.mem (x.1.ord1Base + x.2)
  let u := s.mem (x.1.eSrcBase + idx)
  Fits w (x.1.ord1Base + x.2) ∧ Fits w (x.1.eSrcBase + idx) ∧
    Fits w (x.1.sepFlagBase + u) ∧ Fits w (x.1.key2Base + x.2) ∧ Fits w (x.2 + 1)

private theorem fillKey2Step_realizes :
    Realizes .exact fillKey2Step (appendWords encFillKey2Args wordWords) wordWords
      FillKey2StepSafe (fun _ _ => 0) := by
  unfold fillKey2Step
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private def fillKey2Prog (d : FillKey2Args) : Memory.Prog ℕ :=
  iterate fillKey2Step d d.E 0

private def FillKey2Safe (w : ℕ) (d : FillKey2Args) (s : Memory.State) : Prop :=
  iterationSafe fillKey2Step FillKey2StepSafe w d d.E 0 s

private theorem fillKey2Prog_realizes :
    Realizes .exact fillKey2Prog encFillKey2Args wordWords FillKey2Safe (fun _ _ => 0) := by
  unfold fillKey2Prog
  realize [fillKey2Step_realizes]
  exact h

private structure ScatterEdgesArgs where
  eCharBase : ℕ
  eDstBase : ℕ
  ord2Base : ℕ
  adjChar : ℕ
  adjDst : ℕ
  E : ℕ

private word_enc_structure encScatterEdgesArgs : ScatterEdgesArgs where
  eCharBase : wordWords, eDstBase : wordWords, ord2Base : wordWords,
  adjChar : wordWords, adjDst : wordWords, E : wordWords

private instance : WordEncoding ScatterEdgesArgs := ⟨6, encScatterEdgesArgs⟩

private def scatterEdgesStep (x : ScatterEdgesArgs × ℕ) : Memory.Prog ℕ := do
  let idx ← Memory.read (x.1.ord2Base + x.2)
  let c ← Memory.read (x.1.eCharBase + idx)
  let y ← Memory.read (x.1.eDstBase + idx)
  Memory.write (x.1.adjChar + x.2) c
  Memory.write (x.1.adjDst + x.2) y
  pure (x.2 + 1)

private abbrev ScatterEdgesStepSafe (w : ℕ) (x : ScatterEdgesArgs × ℕ) (s : Memory.State) : Prop :=
  let idx := s.mem (x.1.ord2Base + x.2)
  Fits w (x.1.ord2Base + x.2) ∧ Fits w (x.1.eCharBase + idx) ∧
    Fits w (x.1.eDstBase + idx) ∧ Fits w (x.1.adjChar + x.2) ∧
    Fits w (x.1.adjDst + x.2) ∧ Fits w (x.2 + 1)

private theorem scatterEdgesStep_realizes :
    Realizes .exact scatterEdgesStep (appendWords encScatterEdgesArgs wordWords) wordWords
      ScatterEdgesStepSafe (fun _ _ => 0) := by
  unfold scatterEdgesStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

private def scatterEdgesProg (d : ScatterEdgesArgs) : Memory.Prog ℕ :=
  iterate scatterEdgesStep d d.E 0

private def ScatterEdgesSafe (w : ℕ) (d : ScatterEdgesArgs) (s : Memory.State) : Prop :=
  iterationSafe scatterEdgesStep ScatterEdgesStepSafe w d d.E 0 s

private theorem scatterEdgesProg_realizes :
    Realizes .exact scatterEdgesProg encScatterEdgesArgs wordWords ScatterEdgesSafe
      (fun _ _ => 0) := by
  unfold scatterEdgesProg
  realize [scatterEdgesStep_realizes]
  exact h

public section

/-- `O(E + n + V)` two-pass CSR edge sort and separator-edge pruning program, writing sorted
pruned CSR adjacency lists `(adjHead, adjChar, adjDst)` and returning `adjHead[V]`. -/
def edgeSortPruneProg (d : EdgeSortPruneArgs) : Memory.Prog ℕ := do
  let idxBuf := d.scratchBase; let key1 := idxBuf + d.E; let head1 := key1 + d.E
  let cur1 := head1 + d.n + 2; let ord1 := cur1 + d.n + 1; let key2 := ord1 + d.E
  let cur2 := key2 + d.E; let ord2 := cur2 + d.V + 1
  let _ ← initRangeProg ⟨idxBuf, d.E⟩
  let _ ← fillKey1Prog ⟨d.rRedBase, d.repBase, d.eDstBase, key1, d.E⟩
  let _ ← csrFromKeysProg ⟨key1, idxBuf, head1, cur1, ord1, d.E, d.n + 1⟩
  let _ ← fillKey2Prog ⟨d.eSrcBase, d.sepFlagBase, ord1, key2, d.V, d.E⟩
  let _ ← csrFromKeysProg ⟨key2, ord1, d.adjHead, cur2, ord2, d.E, d.V + 1⟩
  let _ ← scatterEdgesProg ⟨d.eCharBase, d.eDstBase, ord2, d.adjChar, d.adjDst, d.E⟩
  let ePruned ← Memory.read (d.adjHead + d.V)
  pure ePruned

/-- Safety precondition for `edgeSortPruneProg`. -/
def EdgeSortPruneSafe (w : ℕ) (d : EdgeSortPruneArgs) (s : Memory.State) : Prop :=
  let idxBuf := d.scratchBase; let key1 := idxBuf + d.E; let head1 := key1 + d.E
  let cur1 := head1 + d.n + 2; let ord1 := cur1 + d.n + 1; let key2 := ord1 + d.E
  let cur2 := key2 + d.E; let ord2 := cur2 + d.V + 1
  let s₁ := (Memory.spec 0).clientState s (initRangeProg ⟨idxBuf, d.E⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (fillKey1Prog ⟨d.rRedBase, d.repBase, d.eDstBase, key1, d.E⟩)
  let s₃ := (Memory.spec 0).clientState s₂
    (csrFromKeysProg ⟨key1, idxBuf, head1, cur1, ord1, d.E, d.n + 1⟩)
  let s₄ := (Memory.spec 0).clientState s₃
    (fillKey2Prog ⟨d.eSrcBase, d.sepFlagBase, ord1, key2, d.V, d.E⟩)
  let s₅ := (Memory.spec 0).clientState s₄
    (csrFromKeysProg ⟨key2, ord1, d.adjHead, cur2, ord2, d.E, d.V + 1⟩)
  Fits w (d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) ∧ Fits w (d.adjHead + d.V) ∧
    InitRangeSafe w ⟨idxBuf, d.E⟩ s ∧
    FillKey1Safe w ⟨d.rRedBase, d.repBase, d.eDstBase, key1, d.E⟩ s₁ ∧
    CSRSafe w ⟨key1, idxBuf, head1, cur1, ord1, d.E, d.n + 1⟩ s₂ ∧
    FillKey2Safe w ⟨d.eSrcBase, d.sepFlagBase, ord1, key2, d.V, d.E⟩ s₃ ∧
    CSRSafe w ⟨key2, ord1, d.adjHead, cur2, ord2, d.E, d.V + 1⟩ s₄ ∧
    ScatterEdgesSafe w ⟨d.eCharBase, d.eDstBase, ord2, d.adjChar, d.adjDst, d.E⟩ s₅

/-- `realize` certificate for `edgeSortPruneProg` (`Realizes .exact`, zero local work). -/
theorem edgeSortPruneProg_realizes :
    Realizes .exact edgeSortPruneProg encEdgeSortPruneArgs wordWords EdgeSortPruneSafe
      (fun _ _ => 0) := by
  unfold edgeSortPruneProg
  realize [initRangeProg_realizes, fillKey1Prog_realizes, csrFromKeysProg_realizes,
    fillKey2Prog_realizes, scatterEdgesProg_realizes]
  all_goals
    rcases h with ⟨hscr, hahV, h1, h2, h3, h4, h5, h6⟩
    first | exact hscr.of_le (by omega) | exact hahV | exact h1 | exact h2 | exact h3
          | exact h4 | exact h5 | exact h6

end

/-! ### Stage specifications for `edgeSortPruneProg` -/

private theorem singleWrite_iter_tail {base len r : ℕ} {f : ℕ → ℕ}
    {s₀ s s' : Memory.State} (hr : r < len)
    (hst : s' = ⟨Function.update s.mem (base + r) (f r), s.frontier⟩)
    (hsfr : s.frontier = s₀.frontier)
    (hfr_s : ∀ a, ¬(base ≤ a ∧ a < base + len) → s.mem a = s₀.mem a)
    (hdone : ∀ i < r, s.mem (base + i) = f i) :
    s'.frontier = s.frontier ∧
      (∀ a, ¬(base ≤ a ∧ a < base + len) → s'.mem a = s.mem a) ∧
      (s'.frontier = s₀.frontier ∧
        (∀ a, ¬(base ≤ a ∧ a < base + len) → s'.mem a = s₀.mem a) ∧
        (∀ i < r + 1, s'.mem (base + i) = f i)) := by
  subst hst
  refine ⟨rfl, fun a ha => Function.update_of_ne (by omega) _ _, hsfr,
    fun a ha => (Function.update_of_ne (by omega) _ _).trans (hfr_s a ha), fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact (Function.update_of_ne (by omega) _ _).trans (hdone i hlt)
  · exact Function.update_self _ _ _

private theorem fillKey1Prog_spec {w : ℕ} (d : FillKey1Args) {n V : ℕ} {s₀ : Memory.State}
    (hr_k : ∀ x, d.rRedBase ≤ x ∧ x < d.rRedBase + n → ¬(d.key1Base ≤ x ∧ x < d.key1Base + d.E))
    (hp_k : ∀ x, d.repBase ≤ x ∧ x < d.repBase + V → ¬(d.key1Base ≤ x ∧ x < d.key1Base + d.E))
    (he_k : ∀ x, d.eDstBase ≤ x ∧ x < d.eDstBase + d.E → ¬(d.key1Base ≤ x ∧ x < d.key1Base + d.E))
    (hy_lt : ∀ i < d.E, s₀.mem (d.eDstBase + i) < V)
    (hrp_lt : ∀ i < d.E, s₀.mem (d.repBase + s₀.mem (d.eDstBase + i)) < n)
    (hc_le : ∀ i < n, s₀.mem (d.rRedBase + i) ≤ n)
    (hfr_rr : d.rRedBase + n ≤ s₀.frontier) (hfr_rp : d.repBase + V ≤ s₀.frontier)
    (hfr_ed : d.eDstBase + d.E ≤ s₀.frontier) (hfr_k : d.key1Base + d.E ≤ s₀.frontier)
    (hfit_rr : Fits w (d.rRedBase + n)) (hfit_rp : Fits w (d.repBase + V))
    (hfit_ed : Fits w (d.eDstBase + d.E)) (hfit_k : Fits w (d.key1Base + d.E)) :
    let s' := (Memory.spec 0).clientState s₀ (fillKey1Prog d)
    FillKey1Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillKey1Prog d)) ∧
      memoryCost (fillKey1Prog d) s₀ ≤ 4 * d.E ∧ s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.key1Base ≤ a ∧ a < d.key1Base + d.E) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.E, s'.mem (d.key1Base + i) =
        s₀.mem (d.rRedBase + s₀.mem (d.repBase + s₀.mem (d.eDstBase + i)))) := by
  obtain ⟨hsf, hv, hmc, hfr, hmod, _, _, hout⟩ :=
    iterate_spec fillKey1Step FillKey1StepSafe w d 4 d.E
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.key1Base ≤ a ∧ a < d.key1Base + d.E) → s.mem a = s₀.mem a) ∧
        (∀ i < r, s.mem (d.key1Base + i) =
          s₀.mem (d.rRedBase + s₀.mem (d.repBase + s₀.mem (d.eDstBase + i)))))
      (fun a => d.key1Base ≤ a ∧ a < d.key1Base + d.E)
      (fun r hr idx s ⟨hidx, hsfr, hfr_s, hdone⟩ => by
        subst idx
        have hy_eq : s.mem (d.eDstBase + r) = s₀.mem (d.eDstBase + r) :=
          hfr_s _ (he_k _ (by omega))
        have hyl := hy_lt r hr
        have hrp_eq : s.mem (d.repBase + s₀.mem (d.eDstBase + r)) =
            s₀.mem (d.repBase + s₀.mem (d.eDstBase + r)) := hfr_s _ (hp_k _ (by omega))
        have hrpl := hrp_lt r hr
        have hc_eq : s.mem (d.rRedBase + s₀.mem (d.repBase + s₀.mem (d.eDstBase + r))) =
            s₀.mem (d.rRedBase + s₀.mem (d.repBase + s₀.mem (d.eDstBase + r))) :=
          hfr_s _ (hr_k _ (by omega))
        have hcl := hc_le _ hrpl
        set val := s₀.mem (d.rRedBase + s₀.mem (d.repBase + s₀.mem (d.eDstBase + r)))
        have hst : (Memory.spec 0).clientState s (fillKey1Step (d, r)) =
            ⟨Function.update s.mem (d.key1Base + r) val, s.frontier⟩ := by
          unfold fillKey1Step; dsimp only
          rw [clientState_bind_read, hy_eq, clientState_bind_read, hrp_eq,
            clientState_bind_read, hc_eq, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (fillKey1Step (d, r)) = r + 1 := by
          unfold fillKey1Step; dsimp only
          rw [clientResult_bind_read, hy_eq, clientResult_bind_read, hrp_eq,
            clientResult_bind_read, hc_eq, clientResult_bind_write, clientResult_pure]
        refine ⟨by unfold FillKey1StepSafe; dsimp only; rw [hy_eq, hrp_eq]
                   exact ⟨hfit_ed.of_le (by omega), hfit_rp.of_le (by omega),
                     hfit_rr.of_le (by omega), hfit_k.of_le (by omega), hfit_k.of_le (by omega)⟩,
          by unfold fillKey1Step; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hy_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hrp_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hc_eq]
             exact validHistory_write_bind (by omega) (hfit_rr.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold fillKey1Step; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
               memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          (singleWrite_iter_tail hr hst hsfr hfr_s hdone).1,
          (singleWrite_iter_tail hr hst hsfr hfr_s hdone).2.1,
          ⟨hres, (singleWrite_iter_tail hr hst hsfr hfr_s hdone).2.2⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsf, hv, hmc, hfr, hmod, hout.2⟩

private theorem fillKey2Prog_spec {w : ℕ} (d : FillKey2Args) {s₀ : Memory.State}
    (hs_k : ∀ x, d.eSrcBase ≤ x ∧ x < d.eSrcBase + d.E → ¬(d.key2Base ≤ x ∧ x < d.key2Base + d.E))
    (hf_k : ∀ x, d.sepFlagBase ≤ x ∧ x < d.sepFlagBase + d.V →
      ¬(d.key2Base ≤ x ∧ x < d.key2Base + d.E))
    (ho_k : d.ord1Base + d.E ≤ d.key2Base ∨ d.key2Base + d.E ≤ d.ord1Base)
    (ho_lt : ∀ p < d.E, s₀.mem (d.ord1Base + p) < d.E)
    (hu_lt : ∀ i < d.E, s₀.mem (d.eSrcBase + i) < d.V)
    (hfr_es : d.eSrcBase + d.E ≤ s₀.frontier) (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier)
    (hfr_o : d.ord1Base + d.E ≤ s₀.frontier) (hfr_k : d.key2Base + d.E ≤ s₀.frontier)
    (hfit_es : Fits w (d.eSrcBase + d.E)) (hfit_sf : Fits w (d.sepFlagBase + d.V))
    (hfit_o : Fits w (d.ord1Base + d.E)) (hfit_k : Fits w (d.key2Base + d.E)) :
    let s' := (Memory.spec 0).clientState s₀ (fillKey2Prog d)
    FillKey2Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillKey2Prog d)) ∧
      memoryCost (fillKey2Prog d) s₀ ≤ 4 * d.E ∧ s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.key2Base ≤ a ∧ a < d.key2Base + d.E) → s'.mem a = s₀.mem a) ∧
      (∀ p < d.E,
        let idx := s₀.mem (d.ord1Base + p)
        let u := s₀.mem (d.eSrcBase + idx)
        s'.mem (d.key2Base + p) = if s₀.mem (d.sepFlagBase + u) = 0 then u else d.V) := by
  obtain ⟨hsf, hv, hmc, hfr, hmod, _, _, hout⟩ :=
    iterate_spec fillKey2Step FillKey2StepSafe w d 4 d.E
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.key2Base ≤ a ∧ a < d.key2Base + d.E) → s.mem a = s₀.mem a) ∧
        (∀ p < r,
          let j := s₀.mem (d.ord1Base + p)
          let u := s₀.mem (d.eSrcBase + j)
          s.mem (d.key2Base + p) = if s₀.mem (d.sepFlagBase + u) = 0 then u else d.V))
      (fun a => d.key2Base ≤ a ∧ a < d.key2Base + d.E)
      (fun r hr idx s ⟨hidx, hsfr, hfr_s, hdone⟩ => by
        subst idx
        have ho_eq : s.mem (d.ord1Base + r) = s₀.mem (d.ord1Base + r) := hfr_s _ (by omega)
        have hol := ho_lt r hr
        have hu_eq : s.mem (d.eSrcBase + s₀.mem (d.ord1Base + r)) =
            s₀.mem (d.eSrcBase + s₀.mem (d.ord1Base + r)) := hfr_s _ (hs_k _ (by omega))
        have hul := hu_lt _ hol
        have hf_eq : s.mem (d.sepFlagBase + s₀.mem (d.eSrcBase + s₀.mem (d.ord1Base + r))) =
            s₀.mem (d.sepFlagBase + s₀.mem (d.eSrcBase + s₀.mem (d.ord1Base + r))) :=
          hfr_s _ (hf_k _ (by omega))
        set u := s₀.mem (d.eSrcBase + s₀.mem (d.ord1Base + r))
        set f := s₀.mem (d.sepFlagBase + u)
        have hst : (Memory.spec 0).clientState s (fillKey2Step (d, r)) =
            ⟨Function.update s.mem (d.key2Base + r) (if f = 0 then u else d.V), s.frontier⟩ := by
          unfold fillKey2Step; dsimp only
          rw [clientState_bind_read, ho_eq, clientState_bind_read, hu_eq,
            clientState_bind_read, hf_eq, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (fillKey2Step (d, r)) = r + 1 := by
          unfold fillKey2Step; dsimp only
          rw [clientResult_bind_read, ho_eq, clientResult_bind_read, hu_eq,
            clientResult_bind_read, hf_eq, clientResult_bind_write, clientResult_pure]
        refine ⟨by unfold FillKey2StepSafe; dsimp only; rw [ho_eq, hu_eq]
                   exact ⟨hfit_o.of_le (by omega), hfit_es.of_le (by omega),
                     hfit_sf.of_le (by omega), hfit_k.of_le (by omega), hfit_k.of_le (by omega)⟩,
          by unfold fillKey2Step; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [ho_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hu_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hf_eq]
             refine validHistory_write_bind (by omega) ?_ (validHistory_pure w _ _)
             split_ifs <;> exact hfit_sf.of_le (by omega),
          by unfold fillKey2Step; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
               memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          (singleWrite_iter_tail hr hst hsfr hfr_s hdone).1,
          (singleWrite_iter_tail hr hst hsfr hfr_s hdone).2.1,
          ⟨hres, (singleWrite_iter_tail hr hst hsfr hfr_s hdone).2.2⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsf, hv, hmc, hfr, hmod, hout.2⟩

private theorem scatterEdgesProg_spec {w : ℕ} (d : ScatterEdgesArgs) {s₀ : Memory.State}
    (hc_ac : ∀ x, d.eCharBase ≤ x ∧ x < d.eCharBase + d.E →
      ¬(d.adjChar ≤ x ∧ x < d.adjChar + d.E))
    (hc_ad : ∀ x, d.eCharBase ≤ x ∧ x < d.eCharBase + d.E →
      ¬(d.adjDst ≤ x ∧ x < d.adjDst + d.E))
    (hd_ac : ∀ x, d.eDstBase ≤ x ∧ x < d.eDstBase + d.E →
      ¬(d.adjChar ≤ x ∧ x < d.adjChar + d.E))
    (hd_ad : ∀ x, d.eDstBase ≤ x ∧ x < d.eDstBase + d.E →
      ¬(d.adjDst ≤ x ∧ x < d.adjDst + d.E))
    (ho_ac : d.ord2Base + d.E ≤ d.adjChar ∨ d.adjChar + d.E ≤ d.ord2Base)
    (ho_ad : d.ord2Base + d.E ≤ d.adjDst ∨ d.adjDst + d.E ≤ d.ord2Base)
    (hac_ad : d.adjChar + d.E ≤ d.adjDst ∨ d.adjDst + d.E ≤ d.adjChar)
    (ho_lt : ∀ p < d.E, s₀.mem (d.ord2Base + p) < d.E)
    (hfit_c : ∀ i < d.E, Fits w (s₀.mem (d.eCharBase + i)))
    (hfit_y : ∀ i < d.E, Fits w (s₀.mem (d.eDstBase + i)))
    (hfr_ec : d.eCharBase + d.E ≤ s₀.frontier) (hfr_ed : d.eDstBase + d.E ≤ s₀.frontier)
    (hfr_o : d.ord2Base + d.E ≤ s₀.frontier) (hfr_ac : d.adjChar + d.E ≤ s₀.frontier)
    (hfr_ad : d.adjDst + d.E ≤ s₀.frontier)
    (hfit_ec : Fits w (d.eCharBase + d.E)) (hfit_ed : Fits w (d.eDstBase + d.E))
    (hfit_o : Fits w (d.ord2Base + d.E)) (hfit_ac : Fits w (d.adjChar + d.E))
    (hfit_ad : Fits w (d.adjDst + d.E)) :
    let s' := (Memory.spec 0).clientState s₀ (scatterEdgesProg d)
    ScatterEdgesSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scatterEdgesProg d)) ∧
      memoryCost (scatterEdgesProg d) s₀ ≤ 5 * d.E ∧ s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.adjChar ≤ a ∧ a < d.adjChar + d.E) → ¬(d.adjDst ≤ a ∧ a < d.adjDst + d.E) →
        s'.mem a = s₀.mem a) ∧
      (∀ p < d.E,
        s'.mem (d.adjChar + p) = s₀.mem (d.eCharBase + s₀.mem (d.ord2Base + p)) ∧
        s'.mem (d.adjDst + p) = s₀.mem (d.eDstBase + s₀.mem (d.ord2Base + p))) := by
  obtain ⟨hsf, hv, hmc, hfr, hmod, _, _, hout⟩ :=
    iterate_spec scatterEdgesStep ScatterEdgesStepSafe w d 5 d.E
      (fun r idx s => idx = r ∧ s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.adjChar ≤ a ∧ a < d.adjChar + d.E) → ¬(d.adjDst ≤ a ∧ a < d.adjDst + d.E) →
          s.mem a = s₀.mem a) ∧
        (∀ p < r,
          s.mem (d.adjChar + p) = s₀.mem (d.eCharBase + s₀.mem (d.ord2Base + p)) ∧
          s.mem (d.adjDst + p) = s₀.mem (d.eDstBase + s₀.mem (d.ord2Base + p))))
      (fun a => (d.adjChar ≤ a ∧ a < d.adjChar + d.E) ∨ (d.adjDst ≤ a ∧ a < d.adjDst + d.E))
      (fun r hr idx s ⟨hidx, hsfr, hfr_s, hdone⟩ => by
        subst idx
        have ho_eq : s.mem (d.ord2Base + r) = s₀.mem (d.ord2Base + r) :=
          hfr_s _ (by omega) (by omega)
        have hol := ho_lt r hr
        have hc_eq : s.mem (d.eCharBase + s₀.mem (d.ord2Base + r)) =
            s₀.mem (d.eCharBase + s₀.mem (d.ord2Base + r)) :=
          hfr_s _ (hc_ac _ (by omega)) (hc_ad _ (by omega))
        have hy_eq : s.mem (d.eDstBase + s₀.mem (d.ord2Base + r)) =
            s₀.mem (d.eDstBase + s₀.mem (d.ord2Base + r)) :=
          hfr_s _ (hd_ac _ (by omega)) (hd_ad _ (by omega))
        set c := s₀.mem (d.eCharBase + s₀.mem (d.ord2Base + r))
        set y := s₀.mem (d.eDstBase + s₀.mem (d.ord2Base + r))
        have hst : (Memory.spec 0).clientState s (scatterEdgesStep (d, r)) =
            ⟨Function.update (Function.update s.mem (d.adjChar + r) c) (d.adjDst + r) y,
              s.frontier⟩ := by
          unfold scatterEdgesStep; dsimp only
          rw [clientState_bind_read, ho_eq, clientState_bind_read, hc_eq,
            clientState_bind_read, hy_eq, clientState_bind_write, clientState_bind_write,
            clientState_pure]
        have hres : (Memory.spec 0).clientResult s (scatterEdgesStep (d, r)) = r + 1 := by
          unfold scatterEdgesStep; dsimp only
          rw [clientResult_bind_read, ho_eq, clientResult_bind_read, hc_eq,
            clientResult_bind_read, hy_eq, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
        refine ⟨by unfold ScatterEdgesStepSafe; dsimp only; rw [ho_eq]
                   exact ⟨hfit_o.of_le (by omega), hfit_ec.of_le (by omega),
                     hfit_ed.of_le (by omega), hfit_ac.of_le (by omega),
                     hfit_ad.of_le (by omega), hfit_o.of_le (by omega)⟩,
          by unfold scatterEdgesStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [ho_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hc_eq]
             refine validHistory_read_bind (by omega) ?_; rw [hy_eq]
             exact validHistory_write_bind (by omega) (hfit_c _ hol)
               (validHistory_write_bind (by dsimp only; omega) (hfit_y _ hol)
                 (validHistory_pure w _ _)),
          by unfold scatterEdgesStep; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
               memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
                 memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by
            rw [hst]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          ⟨hres, by rw [hst]; exact hsfr,
            fun a h1 h2 => by
              rw [hst]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hfr_s a h1 h2,
            fun p hp => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hdone p hlt
              · exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  Function.update_self _ _ _⟩⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsf, hv, hmc, hfr, fun a h1 h2 => hmod a (fun h => h.elim h1 h2), hout.2⟩

private theorem csr_surj_pos (key : ℕ → ℕ) {m B : ℕ} (hkey : ∀ i < m, key i < B) :
    ∀ p < m, ∃ i < m, position key m i = p := by
  intro p hp
  have hlt_end : p < Nat.count (fun j => key j < B) m := by
    rw [nat_count_eq_of_forall_post hkey]; exact hp
  have aux : ∀ b ≤ B, p < Nat.count (fun j => key j < b) m →
      ∃ u < b, Nat.count (fun j => key j < u) m ≤ p ∧ p < Nat.count (fun j => key j < u + 1) m := by
    intro b; induction b with
    | zero => intro _ h; simp at h
    | succ b ihb =>
      intro hb hlt
      by_cases hle : Nat.count (fun j => key j < b) m ≤ p
      · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
      · obtain ⟨u, hu, h1, h2⟩ := ihb (by omega) (by omega)
        exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
  obtain ⟨u, _, h1, h2⟩ := aux B le_rfl hlt_end
  obtain ⟨i, hi, _, hpi⟩ := exists_index_of_mem_csr_bucket key h1 h2
  exact ⟨i, hi, hpi⟩

public section

/-- **Complete Linear-Time Specification of `edgeSortPruneProg`**:
Produces the pruned CSR adjacency lists `(adjHead, adjChar, adjDst)` matching
`prunedDawgEdges R t seps raw` 1-to-1 with strictly character-sorted outgoing lists
`adjChar[p₁] < adjChar[p₂]` for every vertex `u < d.V`, in at most
`30 * d.E + 6 * d.n + 6 * d.V + 15` memory operations. -/
theorem edgeSortPruneProg_spec {w k : ℕ} (d : EdgeSortPruneArgs) {R : List ℕ} {t : LCPTree}
    {seps : Fin k → ℕ} {raw : List (ℕ × ℕ × ℕ)} {s₀ : Memory.State}
    (hd : EdgeSortPruneDisjoint d) (hE_eq : raw.length = d.E)
    (he_mem : ∀ i < d.E, s₀.mem (d.eSrcBase + i) = (raw.getD i (0, 0, 0)).1 ∧
      s₀.mem (d.eCharBase + i) = (raw.getD i (0, 0, 0)).2.1 ∧
      s₀.mem (d.eDstBase + i) = (raw.getD i (0, 0, 0)).2.2)
    (he_bounds : ∀ i < d.E, let e := raw.getD i (0, 0, 0);
      e.1 < d.V ∧ 0 < e.2.2 ∧ e.2.2 < d.V ∧ e.2.1 = R.getD (t.rep.getD e.2.2 0) 0)
    (he_det : ∀ i < d.E, ∀ j < d.E, (raw.getD i (0, 0, 0)).1 = (raw.getD j (0, 0, 0)).1 →
      (raw.getD i (0, 0, 0)).2.1 = (raw.getD j (0, 0, 0)).2.1 → i = j)
    (hrRed_le : ∀ i < d.n, s₀.mem (d.rRedBase + i) ≤ d.n)
    (hrRed_ord : ∀ i < d.n, ∀ j < d.n,
      (R.getD i 0 < R.getD j 0 ↔ s₀.mem (d.rRedBase + i) < s₀.mem (d.rRedBase + j)) ∧
      (R.getD i 0 = R.getD j 0 ↔ s₀.mem (d.rRedBase + i) = s₀.mem (d.rRedBase + j)))
    (hrep_mem : ∀ v < d.V, s₀.mem (d.repBase + v) = t.rep.getD v 0)
    (hrep_lt : ∀ v, 0 < v → v < d.V → t.rep.getD v 0 < d.n)
    (hsep_mem : ∀ u < d.V, s₀.mem (d.sepFlagBase + u) = if isSepNodeBool R t seps u then 1 else 0)
    (hfit_chars : ∀ i < d.E, Fits w (s₀.mem (d.eCharBase + i)))
    (hfr_rr : d.rRedBase + d.n ≤ s₀.frontier) (hfr_rp : d.repBase + d.V ≤ s₀.frontier)
    (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier) (hfr_es : d.eSrcBase + d.E ≤ s₀.frontier)
    (hfr_ec : d.eCharBase + d.E ≤ s₀.frontier) (hfr_ed : d.eDstBase + d.E ≤ s₀.frontier)
    (hfr_ah : d.adjHead + (d.V + 2) ≤ s₀.frontier) (hfr_ac : d.adjChar + d.E ≤ s₀.frontier)
    (hfr_ad : d.adjDst + d.E ≤ s₀.frontier)
    (hfr_scr : d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4) ≤ s₀.frontier)
    (hfit_rr : Fits w (d.rRedBase + d.n)) (hfit_rp : Fits w (d.repBase + d.V))
    (hfit_sf : Fits w (d.sepFlagBase + d.V)) (hfit_es : Fits w (d.eSrcBase + d.E))
    (hfit_ec : Fits w (d.eCharBase + d.E)) (hfit_ed : Fits w (d.eDstBase + d.E))
    (hfit_ah : Fits w (d.adjHead + (d.V + 2))) (hfit_ac : Fits w (d.adjChar + d.E))
    (hfit_ad : Fits w (d.adjDst + d.E))
    (hfit_scr : Fits w (d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4))) :
    let s' := (Memory.spec 0).clientState s₀ (edgeSortPruneProg d)
    let res := (Memory.spec 0).clientResult s₀ (edgeSortPruneProg d)
    EdgeSortPruneSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (edgeSortPruneProg d)) ∧
      memoryCost (edgeSortPruneProg d) s₀ ≤ 30 * d.E + 6 * d.n + 6 * d.V + 15 ∧
      s'.frontier = s₀.frontier ∧ res = s'.mem (d.adjHead + d.V) ∧
      (∀ a, ¬(d.adjHead ≤ a ∧ a < d.adjHead + (d.V + 2)) →
        ¬(d.adjChar ≤ a ∧ a < d.adjChar + d.E) → ¬(d.adjDst ≤ a ∧ a < d.adjDst + d.E) →
        ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
        s'.mem a = s₀.mem a) ∧
      s'.mem (d.adjHead + 0) = 0 ∧
      (∀ b < d.V, s'.mem (d.adjHead + b) ≤ s'.mem (d.adjHead + (b + 1))) ∧
      s'.mem (d.adjHead + d.V) ≤ d.E ∧
      (∀ u < d.V, ∀ p, s'.mem (d.adjHead + u) ≤ p → p < s'.mem (d.adjHead + (u + 1)) →
        (u, s'.mem (d.adjChar + p), s'.mem (d.adjDst + p)) ∈ prunedDawgEdges R t seps raw ∧
        s'.mem (d.adjDst + p) < d.V) ∧
      (∀ u < d.V, ∀ b y, (u, b, y) ∈ prunedDawgEdges R t seps raw →
        ∃ p, s'.mem (d.adjHead + u) ≤ p ∧ p < s'.mem (d.adjHead + (u + 1)) ∧
          s'.mem (d.adjChar + p) = b ∧ s'.mem (d.adjDst + p) = y) ∧
      (∀ u < d.V, ∀ p₁ p₂, s'.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
        p₂ < s'.mem (d.adjHead + (u + 1)) →
        s'.mem (d.adjChar + p₁) < s'.mem (d.adjChar + p₂)) := by
  set idxBuf := d.scratchBase; set key1 := idxBuf + d.E; set head1 := key1 + d.E
  set cur1 := head1 + d.n + 2; set ord1 := cur1 + d.n + 1; set key2 := ord1 + d.E
  set cur2 := key2 + d.E; set ord2 := cur2 + d.V + 1
  have hfs : ∀ m ≤ d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4), Fits w m :=
    fun _ h => hfit_scr.of_le h
  -- Stage 1: initRangeProg idxBuf E
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hinit1⟩ :=
    initRangeProg_spec (w := w) (base := idxBuf) (len := d.E) (s₀ := s₀)
      (by omega) (hfs _ (by omega))
  set s₁ := (Memory.spec 0).clientState s₀ (initRangeProg ⟨idxBuf, d.E⟩) with hs₁_def
  change s₁.frontier = s₀.frontier at hfr1
  have hs1_out : ∀ a, ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
      s₁.mem a = s₀.mem a := fun a ha => hmod1 a (by omega)
  have hs1_ro : ∀ a, EdgeSortRO d a → s₁.mem a = s₀.mem a := fun a ha => hs1_out a (hd.ro_scr a ha)
  -- Stage 2: fillKey1Prog
  let k1Fn : ℕ → ℕ := fun i => s₀.mem (d.rRedBase + t.rep.getD (raw.getD i (0, 0, 0)).2.2 0)
  have hk1_le : ∀ i < d.E, k1Fn i ≤ d.n := fun i hi =>
    hrRed_le _ (hrep_lt _ (he_bounds i hi).2.1 (he_bounds i hi).2.2.1)
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hk1_2⟩ :=
    fillKey1Prog_spec (w := w) ⟨d.rRedBase, d.repBase, d.eDstBase, key1, d.E⟩ (n := d.n) (V := d.V)
      (s₀ := s₁)
      (fun x hx h => by dsimp only at hx h; exact hd.ro_scr x (Or.inl hx) ⟨by omega, by omega⟩)
      (fun x hx h => by
        dsimp only at hx h; exact hd.ro_scr x (Or.inr (Or.inl hx)) ⟨by omega, by omega⟩)
      (fun x hx h => by
        dsimp only at hx h
        exact hd.ro_scr x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))) ⟨by omega, by omega⟩)
      (fun i hi => by
        dsimp only at hi ⊢
        rw [hs1_ro (d.eDstBase + i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))),
          (he_mem i hi).2.2]
        exact (he_bounds i hi).2.2.1)
      (fun i hi => by
        dsimp only at hi ⊢
        rw [hs1_ro (d.eDstBase + i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))),
          (he_mem i hi).2.2]
        have hb := he_bounds i hi
        rw [hs1_ro (d.repBase + (raw.getD i (0, 0, 0)).2.2) (Or.inr (Or.inl (by omega))),
          hrep_mem _ hb.2.2.1]
        exact hrep_lt _ hb.2.1 hb.2.2.1)
      (fun i hi => by rw [hs1_ro (d.rRedBase + i) (Or.inl (by omega))]; exact hrRed_le i hi)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      hfit_rr hfit_rp hfit_ed (hfs _ (by dsimp only; omega))
  set s₂ := (Memory.spec 0).clientState s₁
    (fillKey1Prog ⟨d.rRedBase, d.repBase, d.eDstBase, key1, d.E⟩) with hs₂_def
  dsimp only at hfr2 hmod2 hk1_2
  change s₂.frontier = s₁.frontier at hfr2
  change ∀ a, ¬(key1 ≤ a ∧ a < key1 + d.E) → s₂.mem a = s₁.mem a at hmod2
  have hk1_eq : ∀ i < d.E, s₂.mem (key1 + i) = k1Fn i := fun i hi => by
    have h1 := hk1_2 i hi
    rw [hs1_ro (d.eDstBase + i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))),
      (he_mem i hi).2.2] at h1
    have hb := he_bounds i hi
    rw [hs1_ro (d.repBase + (raw.getD i (0, 0, 0)).2.2) (Or.inr (Or.inl (by omega))),
      hrep_mem _ hb.2.2.1,
      hs1_ro (d.rRedBase + t.rep.getD (raw.getD i (0, 0, 0)).2.2 0)
        (Or.inl (by have := hrep_lt _ hb.2.1 hb.2.2.1; omega))] at h1
    exact h1
  have hidx_s2 : ∀ i < d.E, s₂.mem (idxBuf + i) = i := fun i hi =>
    (hmod2 _ (by omega)).trans (hinit1 i hi)
  have hs2_out : ∀ a, ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
      s₂.mem a = s₀.mem a := fun a ha => (hmod2 a (by omega)).trans (hs1_out a ha)
  -- Stage 3: Pass 1 CSR by reduced character (B = n + 1)
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, _, hout3⟩ :=
    csrFromKeysProg_spec (w := w) ⟨key1, idxBuf, head1, cur1, ord1, d.E, d.n + 1⟩ (s₀ := s₂)
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
      (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
      (hfs _ (by dsimp only; omega))
      (fun i hi => by dsimp only at hi ⊢; rw [hidx_s2 i hi]; exact hfs _ (by omega))
      (fun i hi => by dsimp only at hi ⊢; rw [hk1_eq i hi]; have := hk1_le i hi; omega)
  set s₃ := (Memory.spec 0).clientState s₂
    (csrFromKeysProg ⟨key1, idxBuf, head1, cur1, ord1, d.E, d.n + 1⟩) with hs₃_def
  dsimp only at hfr3 hmod3 hout3
  change s₃.frontier = s₂.frontier at hfr3
  change ∀ a, ¬(head1 ≤ a ∧ a < head1 + (d.n + 1 + 1)) → ¬(cur1 ≤ a ∧ a < cur1 + (d.n + 1)) →
    ¬(ord1 ≤ a ∧ a < ord1 + d.E) → s₃.mem a = s₂.mem a at hmod3
  have hs3_out : ∀ a, ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
      s₃.mem a = s₀.mem a := fun a ha =>
    (hmod3 a (by omega) (by omega) (by omega)).trans (hs2_out a ha)
  have hord1_pos : ∀ i < d.E, s₃.mem (ord1 + position k1Fn d.E i) = i := fun i hi => by
    have hpos : position (fun j => s₂.mem (key1 + j)) d.E i = position k1Fn d.E i := by
      unfold position; dsimp only
      congr 1
      · exact nat_count_congr_post fun j hj => by simp only [hk1_eq j hj, hk1_eq i hi]
      · exact nat_count_congr_post fun j hj => by
          simp only [hk1_eq j (lt_trans hj hi), hk1_eq i hi]
    have h1 := hout3 i hi
    rwa [hpos, hidx_s2 i hi] at h1
  have hord1_surj : ∀ q < d.E, ∃ i < d.E, position k1Fn d.E i = q :=
    csr_surj_pos k1Fn (B := d.n + 1) (fun i hi => by have := hk1_le i hi; omega)
  have hord1_lt : ∀ q < d.E, s₃.mem (ord1 + q) < d.E := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := hord1_surj q hq; rw [hord1_pos i hi]; exact hi
  have hord1_mono : ∀ q₁ q₂, q₁ < q₂ → q₂ < d.E →
      k1Fn (s₃.mem (ord1 + q₁)) ≤ k1Fn (s₃.mem (ord1 + q₂)) := by
    intro q₁ q₂ h12 h2
    obtain ⟨i₁, hi₁, rfl⟩ := hord1_surj q₁ (lt_trans h12 h2)
    obtain ⟨i₂, hi₂, rfl⟩ := hord1_surj q₂ h2
    rw [hord1_pos i₁ hi₁, hord1_pos i₂ hi₂]
    by_contra hgt
    have hlt : k1Fn i₂ < k1Fn i₁ := Nat.lt_of_not_le hgt
    have hb1 := position_mem_csr_bucket k1Fn hi₁
    have hb2 := position_mem_csr_bucket k1Fn hi₂
    have hmono : Nat.count (fun j => k1Fn j < k1Fn i₂ + 1) d.E ≤
        Nat.count (fun j => k1Fn j < k1Fn i₁) d.E :=
      nat_count_le_of_imp_post (fun _ h => lt_of_lt_of_le h hlt) _
    omega
  -- Stage 4: fillKey2Prog
  let k2Fn : ℕ → ℕ := fun q =>
    let idx := s₃.mem (ord1 + q)
    let u := (raw.getD idx (0, 0, 0)).1
    if isSepNodeBool R t seps u then d.V else u
  have hk2_lt : ∀ q < d.E, k2Fn q < d.V + 1 := fun q hq => by
    dsimp only [k2Fn]
    split_ifs
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (he_bounds _ (hord1_lt q hq)).1
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hk2_4⟩ :=
    fillKey2Prog_spec (w := w) ⟨d.eSrcBase, d.sepFlagBase, ord1, key2, d.V, d.E⟩ (s₀ := s₃)
      (fun x hx h => by
        dsimp only at hx h
        exact hd.ro_scr x (Or.inr (Or.inr (Or.inr (Or.inl hx)))) ⟨by omega, by omega⟩)
      (fun x hx h => by
        dsimp only at hx h; exact hd.ro_scr x (Or.inr (Or.inr (Or.inl hx))) ⟨by omega, by omega⟩)
      (by dsimp only; omega) hord1_lt
      (fun i hi => by
        dsimp only at hi ⊢
        rw [hs3_out _ (hd.ro_scr _ (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
          (he_mem i hi).1]
        exact (he_bounds i hi).1)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      hfit_es hfit_sf (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
  set s₄ := (Memory.spec 0).clientState s₃
    (fillKey2Prog ⟨d.eSrcBase, d.sepFlagBase, ord1, key2, d.V, d.E⟩) with hs₄_def
  dsimp only at hfr4 hmod4 hk2_4
  change s₄.frontier = s₃.frontier at hfr4
  change ∀ a, ¬(key2 ≤ a ∧ a < key2 + d.E) → s₄.mem a = s₃.mem a at hmod4
  have hs4_out : ∀ a, ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
      s₄.mem a = s₀.mem a := fun a ha => (hmod4 a (by omega)).trans (hs3_out a ha)
  have hk2_eq : ∀ q < d.E, s₄.mem (key2 + q) = k2Fn q := fun q hq => by
    have h1 := hk2_4 q hq
    have hol := hord1_lt q hq
    have hu_eq : s₃.mem (d.eSrcBase + s₃.mem (ord1 + q)) =
        (raw.getD (s₃.mem (ord1 + q)) (0, 0, 0)).1 := by
      rw [hs3_out _ (hd.ro_scr _ (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))), (he_mem _ hol).1]
    have hul := (he_bounds _ hol).1
    have hsf_eq : s₃.mem (d.sepFlagBase + (raw.getD (s₃.mem (ord1 + q)) (0, 0, 0)).1) =
        if isSepNodeBool R t seps (raw.getD (s₃.mem (ord1 + q)) (0, 0, 0)).1 then 1 else 0 := by
      rw [hs3_out _ (hd.ro_scr _ (Or.inr (Or.inr (Or.inl (by omega))))), hsep_mem _ hul]
    dsimp only [k2Fn] at h1 ⊢
    rw [hu_eq, hsf_eq] at h1
    rw [h1]
    cases isSepNodeBool R t seps (raw.getD (s₃.mem (ord1 + q)) (0, 0, 0)).1 <;> simp
  have hord1_s4 : ∀ q < d.E, s₄.mem (ord1 + q) = s₃.mem (ord1 + q) := fun q hq =>
    hmod4 _ (by omega)
  -- Stage 5: Pass 2 CSR by source vertex (separators routed to bucket V)
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hhead5, hout5⟩ :=
    csrFromKeysProg_spec (w := w) ⟨key2, ord1, d.adjHead, cur2, ord2, d.E, d.V + 1⟩ (s₀ := s₄)
      ⟨by have := hd.ah_scr; dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by have := hd.ah_scr; dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by have := hd.ah_scr; dsimp only; omega, by have := hd.ah_scr; dsimp only; omega,
       by dsimp only; omega⟩
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
      hfit_ah (hfs _ (by dsimp only; omega)) (hfs _ (by dsimp only; omega))
      (fun q hq => by
        dsimp only at hq ⊢; rw [hord1_s4 q hq]; exact hfs _ (by have := hord1_lt q hq; omega))
      (fun q hq => by dsimp only at hq ⊢; rw [hk2_eq q hq]; exact hk2_lt q hq)
  set s₅ := (Memory.spec 0).clientState s₄
    (csrFromKeysProg ⟨key2, ord1, d.adjHead, cur2, ord2, d.E, d.V + 1⟩) with hs₅_def
  dsimp only at hfr5 hmod5 hhead5 hout5
  change s₅.frontier = s₄.frontier at hfr5
  change ∀ a, ¬(d.adjHead ≤ a ∧ a < d.adjHead + (d.V + 1 + 1)) →
    ¬(cur2 ≤ a ∧ a < cur2 + (d.V + 1)) → ¬(ord2 ≤ a ∧ a < ord2 + d.E) →
    s₅.mem a = s₄.mem a at hmod5
  have hhead5' : ∀ b ≤ d.V + 1, s₅.mem (d.adjHead + b) = Nat.count (fun j => k2Fn j < b) d.E :=
    fun b hb => by
      rw [hhead5 b hb]
      exact nat_count_congr_post fun j hj => by simp only [hk2_eq j hj]
  have hord2_pos : ∀ q < d.E, s₅.mem (ord2 + position k2Fn d.E q) = s₃.mem (ord1 + q) :=
    fun q hq => by
      have hpos : position (fun j => s₄.mem (key2 + j)) d.E q = position k2Fn d.E q := by
        unfold position; dsimp only
        congr 1
        · exact nat_count_congr_post fun j hj => by simp only [hk2_eq j hj, hk2_eq q hq]
        · exact nat_count_congr_post fun j hj => by
            simp only [hk2_eq j (lt_trans hj hq), hk2_eq q hq]
      have h1 := hout5 q hq
      rwa [hpos, hord1_s4 q hq] at h1
  have hord2_surj : ∀ p < d.E, ∃ q < d.E, position k2Fn d.E q = p := csr_surj_pos k2Fn hk2_lt
  have hord2_lt : ∀ p < d.E, s₅.mem (ord2 + p) < d.E := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hord2_surj p hp; rw [hord2_pos q hq]; exact hord1_lt q hq
  have hs5_out : ∀ a, ¬(d.adjHead ≤ a ∧ a < d.adjHead + (d.V + 2)) →
      ¬(d.scratchBase ≤ a ∧ a < d.scratchBase + (5 * d.E + 2 * d.n + d.V + 4)) →
      s₅.mem a = s₀.mem a := fun a h1 h2 =>
    (hmod5 a (by omega) (by omega) (by omega)).trans (hs4_out a h2)
  have hs5_ro : ∀ a, EdgeSortRO d a → s₅.mem a = s₀.mem a :=
    fun a ha => hs5_out a (hd.ro_ah a ha) (hd.ro_scr a ha)
  -- Stage 6: scatterEdgesProg
  obtain ⟨hsf6, hv6, hmc6, hfr6, hmod6, hsc6⟩ :=
    scatterEdgesProg_spec (w := w) ⟨d.eCharBase, d.eDstBase, ord2, d.adjChar, d.adjDst, d.E⟩
      (s₀ := s₅)
      (fun x hx => hd.ro_ac x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
      (fun x hx => hd.ro_ad x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
      (fun x hx => hd.ro_ac x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
      (fun x hx => hd.ro_ad x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
      (by have := hd.ac_scr; dsimp only; omega) (by have := hd.ad_scr; dsimp only; omega)
      hd.ac_ad hord2_lt
      (fun i hi => by
        dsimp only at hi ⊢
        rw [hs5_ro _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))]
        exact hfit_chars i hi)
      (fun i hi => by
        dsimp only at hi ⊢
        rw [hs5_ro _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))), (he_mem i hi).2.2]
        exact hfit_rp.of_le (by have := (he_bounds i hi).2.2.1; omega))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      hfit_ec hfit_ed (hfs _ (by dsimp only; omega)) hfit_ac hfit_ad
  set s₆ := (Memory.spec 0).clientState s₅
    (scatterEdgesProg ⟨d.eCharBase, d.eDstBase, ord2, d.adjChar, d.adjDst, d.E⟩) with hs₆_def
  dsimp only at hfr6 hmod6 hsc6
  change s₆.frontier = s₅.frontier at hfr6
  have hs6_ah : ∀ b ≤ d.V + 1, s₆.mem (d.adjHead + b) = Nat.count (fun j => k2Fn j < b) d.E :=
    fun b hb => (hmod6 _ (by have := hd.ah_ac; omega) (by have := hd.ah_ad; omega)).trans
      (hhead5' b hb)
  have hs6_ed : ∀ p < d.E,
      let idx := s₅.mem (ord2 + p)
      s₆.mem (d.adjChar + p) = (raw.getD idx (0, 0, 0)).2.1 ∧
      s₆.mem (d.adjDst + p) = (raw.getD idx (0, 0, 0)).2.2 := fun p hp => by
    have ⟨h1, h2⟩ := hsc6 p hp
    have hol := hord2_lt p hp
    rw [hs5_ro _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))), (he_mem _ hol).2.1] at h1
    rw [hs5_ro _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))), (he_mem _ hol).2.2] at h2
    exact ⟨h1, h2⟩
  have hst_all : (Memory.spec 0).clientState s₀ (edgeSortPruneProg d) = s₆ := by
    unfold edgeSortPruneProg; dsimp only
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
      clientState_bind, ← hs₄_def, clientState_bind, ← hs₅_def, clientState_bind, ← hs₆_def,
      clientState_read]
  have hres_all : (Memory.spec 0).clientResult s₀ (edgeSortPruneProg d) =
      s₆.mem (d.adjHead + d.V) := by
    unfold edgeSortPruneProg; dsimp only
    rw [clientResult_bind, ← hs₁_def, clientResult_bind, ← hs₂_def, clientResult_bind, ← hs₃_def,
      clientResult_bind, ← hs₄_def, clientResult_bind, ← hs₅_def, clientResult_bind, ← hs₆_def,
      clientResult_read]
  have hsf_all : EdgeSortPruneSafe w d s₀ := by
    unfold EdgeSortPruneSafe; dsimp only
    rw [← hs₁_def, ← hs₂_def, ← hs₃_def, ← hs₄_def, ← hs₅_def]
    exact ⟨hfit_scr, hfit_ah.of_le (by omega), hsf1, hsf2, hsf3, hsf4, hsf5, hsf6⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (edgeSortPruneProg d)) := by
    unfold edgeSortPruneProg; dsimp only
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_; rw [← hs₃_def]
    refine validHistory_bind_step hv4 ?_; rw [← hs₄_def]
    refine validHistory_bind_step hv5 ?_; rw [← hs₅_def]
    refine validHistory_bind_step hv6 ?_; rw [← hs₆_def]
    exact validHistory_read (by omega)
  have hmc_all : memoryCost (edgeSortPruneProg d) s₀ ≤ 30 * d.E + 6 * d.n + 6 * d.V + 15 := by
    unfold edgeSortPruneProg; dsimp only
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
      memoryCost_bind', ← hs₄_def, memoryCost_bind', ← hs₅_def, memoryCost_bind', ← hs₆_def,
      memoryCost_read]
    dsimp only [idxBuf, key1, head1, cur1, ord1, key2, cur2, ord2] at hmc1 hmc2 hmc3 hmc4 hmc5 hmc6
    omega
  have hraw_getD : ∀ i < d.E, raw.getD i (0, 0, 0) ∈ raw := fun i hi => by
    have h1 : raw.getD i (0, 0, 0) = raw[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < raw.length)]
    rw [h1]; exact List.getElem_mem (by omega)
  refine ⟨hsf_all, hv_all, hmc_all,
    by rw [hst_all]; exact hfr6.trans (hfr5.trans (hfr4.trans (hfr3.trans (hfr2.trans hfr1)))),
    by rw [hst_all, hres_all],
    fun a h1 h2 h3 h4 => by rw [hst_all]; exact (hmod6 a h2 h3).trans (hs5_out a h1 h4),
    by rw [hst_all, hs6_ah 0 (Nat.zero_le _)]; simp,
    fun b hb => by
      rw [hst_all, hs6_ah b (by omega), hs6_ah (b + 1) (by omega)]
      exact nat_count_le_of_imp_post (fun _ h => Nat.lt_succ_of_lt h) _,
    by rw [hst_all, hs6_ah d.V (by omega)]; exact Nat.count_le _,
    fun u hu p hp1 hp2 => by
      rw [hst_all] at hp1 hp2 ⊢
      rw [hs6_ah u (by omega)] at hp1; rw [hs6_ah (u + 1) (by omega)] at hp2
      obtain ⟨q, hq, hk2q, hpq⟩ := exists_index_of_mem_csr_bucket k2Fn hp1 hp2
      have hp_lt : p < d.E := lt_of_lt_of_le hp2 (Nat.count_le _)
      have hord_p : s₅.mem (ord2 + p) = s₃.mem (ord1 + q) := by rw [← hpq, hord2_pos q hq]
      set idx := s₃.mem (ord1 + q)
      have hidx_lt : idx < d.E := hord1_lt q hq
      have hsep_f : isSepNodeBool R t seps (raw.getD idx (0, 0, 0)).1 = false := by
        dsimp only [k2Fn] at hk2q; dsimp only [idx]
        cases hb : isSepNodeBool R t seps (raw.getD (s₃.mem (ord1 + q)) (0, 0, 0)).1
        · rfl
        · rw [hb] at hk2q; simp at hk2q; omega
      have hu_src : (raw.getD idx (0, 0, 0)).1 = u := by
        dsimp only [k2Fn] at hk2q; dsimp only [idx] at hsep_f; rw [hsep_f] at hk2q; simpa using hk2q
      have ⟨hc_p, hy_p⟩ := hs6_ed p hp_lt
      rw [hord_p] at hc_p hy_p
      have he_eq : (u, s₆.mem (d.adjChar + p), s₆.mem (d.adjDst + p)) = raw.getD idx (0, 0, 0) :=
        Prod.ext hu_src.symm (Prod.ext hc_p hy_p)
      refine ⟨?_, hy_p ▸ (he_bounds idx hidx_lt).2.2.1⟩
      rw [prunedDawgEdges_val, List.mem_filter, he_eq]
      exact ⟨hraw_getD idx hidx_lt, by rw [Bool.not_eq_true']; exact hsep_f⟩,
    fun u hu b y hmem => by
      rw [hst_all]
      rw [prunedDawgEdges_val] at hmem
      obtain ⟨hraw_m, hnot_sep⟩ := List.mem_filter.mp hmem
      have hsep_f : isSepNodeBool R t seps u = false := by simpa using hnot_sep
      obtain ⟨i, hi_len, hget_i⟩ := List.mem_iff_getElem.mp hraw_m
      have hi : i < d.E := by omega
      have hgd_i : raw.getD i (0, 0, 0) = (u, b, y) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, hget_i]
      set q := position k1Fn d.E i
      have hq : q < d.E := position_lt k1Fn hi
      have hord_q : s₃.mem (ord1 + q) = i := hord1_pos i hi
      have hk2_q : k2Fn q = u := by dsimp only [k2Fn]; rw [hord_q, hgd_i, hsep_f]; rfl
      set p := position k2Fn d.E q
      have hp_lt : p < d.E := position_lt k2Fn hq
      have hb_p := position_mem_csr_bucket k2Fn hq
      rw [hk2_q] at hb_p
      refine ⟨p, by rw [hs6_ah u (by omega)]; exact hb_p.1,
        by rw [hs6_ah (u + 1) (by omega)]; exact hb_p.2, ?_, ?_⟩
      · have h1 := (hs6_ed p hp_lt).1
        rw [hord2_pos q hq, hord_q, hgd_i] at h1; exact h1
      · have h2 := (hs6_ed p hp_lt).2
        rw [hord2_pos q hq, hord_q, hgd_i] at h2; exact h2,
    fun u hu p₁ p₂ hp1 h12 hp2 => by
      rw [hst_all] at hp1 hp2 ⊢
      rw [hs6_ah u (by omega)] at hp1; rw [hs6_ah (u + 1) (by omega)] at hp2
      have hp2_lt : p₂ < d.E := lt_of_lt_of_le hp2 (Nat.count_le _)
      have hp1_lt : p₁ < d.E := lt_trans h12 hp2_lt
      obtain ⟨q₁, hq₁, hk2_1, hpq₁⟩ := exists_index_of_mem_csr_bucket k2Fn hp1 (lt_trans h12 hp2)
      obtain ⟨q₂, hq₂, hk2_2, hpq₂⟩ :=
        exists_index_of_mem_csr_bucket k2Fn (le_of_lt (lt_of_le_of_lt hp1 h12)) hp2
      have hq12 : q₁ < q₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | h21
        · omega
        · have := position_lt_of_eq_key k2Fn (m := d.E) h21 (hk2_2.trans hk2_1.symm); omega
      have hk1_le12 := hord1_mono q₁ q₂ hq12 hq₂
      set i₁ := s₃.mem (ord1 + q₁); set i₂ := s₃.mem (ord1 + q₂)
      have hi₁ : i₁ < d.E := hord1_lt q₁ hq₁; have hi₂ : i₂ < d.E := hord1_lt q₂ hq₂
      have hne_i : i₁ ≠ i₂ := by
        intro heq
        obtain ⟨j₁, hj₁, hqj₁⟩ := hord1_surj q₁ hq₁
        obtain ⟨j₂, hj₂, hqj₂⟩ := hord1_surj q₂ hq₂
        have hj1_eq : i₁ = j₁ := by simp only [i₁, ← hqj₁, hord1_pos j₁ hj₁]
        have hj2_eq : i₂ = j₂ := by simp only [i₂, ← hqj₂, hord1_pos j₂ hj₂]
        have : j₁ = j₂ := hj1_eq.symm.trans (heq.trans hj2_eq); subst this; omega
      have hsrc1 : (raw.getD i₁ (0, 0, 0)).1 = u := by
        dsimp only [k2Fn] at hk2_1
        cases hb : isSepNodeBool R t seps (raw.getD i₁ (0, 0, 0)).1 <;>
          (rw [hb] at hk2_1; simp only [Bool.false_eq_true, ↓reduceIte] at hk2_1; omega)
      have hsrc2 : (raw.getD i₂ (0, 0, 0)).1 = u := by
        dsimp only [k2Fn] at hk2_2
        cases hb : isSepNodeBool R t seps (raw.getD i₂ (0, 0, 0)).1 <;>
          (rw [hb] at hk2_2; simp only [Bool.false_eq_true, ↓reduceIte] at hk2_2; omega)
      have hch1_eq : s₆.mem (d.adjChar + p₁) = (raw.getD i₁ (0, 0, 0)).2.1 := by
        have hord : s₅.mem (ord2 + p₁) = i₁ := by rw [← hpq₁, hord2_pos q₁ hq₁]
        have h := (hs6_ed p₁ hp1_lt).1; rwa [hord] at h
      have hch2_eq : s₆.mem (d.adjChar + p₂) = (raw.getD i₂ (0, 0, 0)).2.1 := by
        have hord : s₅.mem (ord2 + p₂) = i₂ := by rw [← hpq₂, hord2_pos q₂ hq₂]
        have h := (hs6_ed p₂ hp2_lt).1; rwa [hord] at h
      have hb1 := he_bounds i₁ hi₁; have hb2 := he_bounds i₂ hi₂
      have hord_12 := hrRed_ord _ (hrep_lt _ hb1.2.1 hb1.2.2.1) _ (hrep_lt _ hb2.2.1 hb2.2.2.1)
      rw [hch1_eq, hch2_eq]
      rcases eq_or_lt_of_le hk1_le12 with heqk | hltk
      · exfalso
        have hch_eq : (raw.getD i₁ (0, 0, 0)).2.1 = (raw.getD i₂ (0, 0, 0)).2.1 := by
          rw [hb1.2.2.2, hb2.2.2.2]; exact hord_12.2.mpr heqk
        exact hne_i (he_det i₁ hi₁ i₂ hi₂ (hsrc1.trans hsrc2.symm) hch_eq)
      · rw [hb1.2.2.2, hb2.2.2.2]; exact hord_12.1.mpr hltk⟩

end

end Papers.arxiv_2307_01967
