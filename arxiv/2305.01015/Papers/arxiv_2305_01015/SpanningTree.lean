module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Observation6
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time DFS Spanning Tree and Tarjan Lowlink Bridge Test

This module implements and verifies a single-pass `O(n)` DFS traversal (`runDfs`) on any connected
grid shape `S` given as an `AdjList S`, computing:

* a spanning tree `st.treeAdj` (`st.treeAdj.IsTree`) and its `AdjList` (`buildSpanningTreeAdj`),
* DFS discovery/finish intervals `st.inSubtree`, and
* exact Tarjan `lowlink` values characterizing bridges (`st.low u < st.tin u` iff some non-parent
  edge exits `u`'s subtree).
-/

namespace Papers.arxiv_2305_01015

public section

/-- State maintained by the `O(n)` DFS spanning-tree and Tarjan lowlink traversal. -/
structure DfsState (n : ℕ) where
  /-- Whether vertex `v` has been discovered. -/
  visited : Fin n → Bool
  /-- Whether `dfsVisit` on vertex `v` has completed. -/
  finished : Fin n → Bool
  /-- Spanning-tree parent of `v` (`none` for root). -/
  parent : Fin n → Option (Fin n)
  /-- Depth of `v` in the spanning tree. -/
  depth : Fin n → ℕ
  /-- DFS discovery timestamp `tin v`. -/
  tin : Fin n → ℕ
  /-- DFS finish timestamp `tout v`. -/
  tout : Fin n → ℕ
  /-- Tarjan lowlink value `low v`. -/
  low : Fin n → ℕ
  /-- Next unused DFS timestamp (equals number of visited vertices). -/
  timer : ℕ

/-- Initial blank DFS state on `n` vertices. -/
@[expose] def DfsState.init (n : ℕ) : DfsState n where
  visited := fun _ => false
  finished := fun _ => false
  parent := fun _ => none
  depth := fun _ => 0
  tin := fun _ => 0
  tout := fun _ => 0
  low := fun _ => 0
  timer := 0

/-- Membership of `x` in the DFS subtree of `u` via entry/exit timestamps. -/
@[expose] def DfsState.inSubtree {n : ℕ} (st : DfsState n) (u x : Fin n) : Prop :=
  st.tin u ≤ st.tin x ∧ st.tin x < st.tout u

/-- Timestamp interval characterization of `DfsState.inSubtree`. -/
theorem DfsState.inSubtree_iff {n : ℕ} (st : DfsState n) (u x : Fin n) :
    st.inSubtree u x ↔ st.tin u ≤ st.tin x ∧ st.tin x < st.tout u := Iff.rfl

/-- Undirected spanning-tree adjacency relation induced by `st.parent`. -/
@[expose] def DfsState.treeAdj {n : ℕ} (st : DfsState n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (st.parent v = some u ∨ st.parent u = some v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelTreeAdj {n : ℕ} (st : DfsState n) : DecidableRel st.treeAdj.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (st.parent v = some u ∨ st.parent u = some v)))

mutual
  /-- Step-counted DFS visit of an unvisited vertex `u`, computing spanning-tree parent, depth,
  entry/exit timestamps, and Tarjan `lowlink`. -/
  @[expose] def dfsVisit {S : Shape} (G : AdjList S) :
      ℕ → Fin S.n → Option (Fin S.n) → ℕ → DfsState S.n → Timed (DfsState S.n)
    | 0, _, _, _, st => Timed.tick 1 st
    | fuel + 1, u, par, d, st =>
      let t := st.timer
      let st1 : DfsState S.n := {
        visited := fun x => if x = u then true else st.visited x
        finished := st.finished
        parent := fun x => if x = u then par else st.parent x
        depth := fun x => if x = u then d else st.depth x
        tin := fun x => if x = u then t else st.tin x
        tout := st.tout
        low := fun x => if x = u then t else st.low x
        timer := t + 1
      }
      (dfsNbrs G fuel u par d (G.nbrs u) st1).bind fun st2 =>
        Timed.tick 1 { st2 with
          finished := fun x => if x = u then true else st2.finished x
          tout := fun x => if x = u then st2.timer else st2.tout x }

  /-- Step-counted scan of neighbors of `u` inside `dfsVisit`. -/
  @[expose] def dfsNbrs {S : Shape} (G : AdjList S) (fuel : ℕ) (u : Fin S.n)
      (par : Option (Fin S.n)) (d : ℕ) :
      List (Fin S.n) → DfsState S.n → Timed (DfsState S.n)
    | [], st => Timed.tick 1 st
    | w :: ws, st =>
      if some w = par then
        Timed.charge 1 (dfsNbrs G fuel u par d ws st)
      else if st.visited w then
        let st' : DfsState S.n := { st with
          low := fun x => if x = u then min (st.low u) (st.tin w) else st.low x }
        Timed.charge 1 (dfsNbrs G fuel u par d ws st')
      else
        (dfsVisit G fuel w (some u) (d + 1) st).bind fun st1 =>
          let st2 : DfsState S.n := { st1 with
            low := fun x => if x = u then min (st1.low u) (st1.low w) else st1.low x }
          Timed.charge 1 (dfsNbrs G fuel u par d ws st2)
end

/-- Run the `O(n)` DFS from `S.anchor` on `G`. -/
@[expose] def runDfs {S : Shape} (G : AdjList S) : Timed (DfsState S.n) :=
  dfsVisit G S.n S.anchor none 0 (DfsState.init S.n)

private structure DfsInv {S : Shape} (st : DfsState S.n) : Prop where
  timer_eq : st.timer = (Finset.univ.filter fun x : Fin S.n => st.visited x = true).card
  fin_vis : ∀ x, st.finished x = true → st.visited x = true
  tin_lt : ∀ x, st.visited x = true → st.tin x < st.timer
  tin_inj : ∀ x y, st.visited x = true → st.visited y = true → st.tin x = st.tin y → x = y
  tout_bounds : ∀ x, st.finished x = true → st.tin x < st.tout x ∧ st.tout x ≤ st.timer
  parent_spec : ∀ x p, st.visited x = true → st.parent x = some p →
    S.adj.Adj p x ∧ st.visited p = true ∧ st.depth x = st.depth p + 1 ∧ st.tin p < st.tin x
  parent_isSome : ∀ x, st.visited x = true → x ≠ S.anchor → (st.parent x).isSome
  fin_nbrs : ∀ x, st.finished x = true → ∀ y, S.adj.Adj x y → st.visited y = true
  fin_nbr_tin : ∀ x, st.finished x = true → ∀ y, S.adj.Adj x y → st.tin y < st.tout x
  sub_fin : ∀ x, st.finished x = true → ∀ z, st.visited z = true →
    st.inSubtree x z → st.finished z = true
  sub_tout : ∀ x, st.finished x = true → ∀ z, st.visited z = true →
    st.inSubtree x z → st.tout z ≤ st.tout x
  sub_parent : ∀ x, st.finished x = true → ∀ z, st.visited z = true → st.inSubtree x z →
    z = x ∨ ∃ p, st.parent z = some p ∧ st.inSubtree x p
  sub_child : ∀ x, st.finished x = true → ∀ z p, st.visited z = true → st.parent z = some p →
    st.inSubtree x p → st.inSubtree x z
  low_le_tin : ∀ x, st.finished x = true → st.low x ≤ st.tin x
  low_le_back : ∀ x, st.finished x = true → ∀ z y, st.visited z = true → st.inSubtree x z →
    S.adj.Adj z y → some y ≠ st.parent z → st.tin y < st.tin x → st.low x ≤ st.tin y
  low_witness : ∀ x, st.finished x = true → st.low x < st.tin x →
    ∃ z y, st.visited z = true ∧ st.visited y = true ∧ st.inSubtree x z ∧ S.adj.Adj z y ∧
      some y ≠ st.parent z ∧ st.tin y = st.low x

private structure DfsExtends {n : ℕ} (st st' : DfsState n) : Prop where
  timer_le : st.timer ≤ st'.timer
  vis_pres : ∀ x, st.visited x = true →
    st'.visited x = true ∧ st'.parent x = st.parent x ∧ st'.depth x = st.depth x ∧
    st'.tin x = st.tin x
  fin_pres : ∀ x, st.finished x = true →
    st'.finished x = true ∧ st'.tout x = st.tout x ∧ st'.low x = st.low x
  new_tin : ∀ x, st.visited x = false → st'.visited x = true →
    st.timer ≤ st'.tin x ∧ st'.tin x < st'.timer

private theorem dfsExtends_refl {n : ℕ} (st : DfsState n) : DfsExtends st st :=
  ⟨le_refl _, fun _ h => ⟨h, rfl, rfl, rfl⟩, fun _ h => ⟨h, rfl, rfl⟩,
   fun _ h1 h2 => by rw [h1] at h2; cases h2⟩

private theorem dfsExtends_trans {n : ℕ} {a b c : DfsState n}
    (h1 : DfsExtends a b) (h2 : DfsExtends b c) : DfsExtends a c := by
  refine ⟨le_trans h1.timer_le h2.timer_le, fun x hx => ?_, fun x hx => ?_, fun x hfa htc => ?_⟩
  · rcases h1.vis_pres x hx with ⟨hb, hp, hd, ht⟩
    rcases h2.vis_pres x hb with ⟨hc, hp', hd', ht'⟩
    exact ⟨hc, hp'.trans hp, hd'.trans hd, ht'.trans ht⟩
  · rcases h1.fin_pres x hx with ⟨hb, hto, hl⟩
    rcases h2.fin_pres x hb with ⟨hc, hto', hl'⟩
    exact ⟨hc, hto'.trans hto, hl'.trans hl⟩
  · cases hvb : b.visited x with
    | true =>
      rcases h1.new_tin x hfa hvb with ⟨hlo, hhi⟩
      rw [(h2.vis_pres x hvb).2.2.2]
      exact ⟨hlo, lt_of_lt_of_le hhi h2.timer_le⟩
    | false =>
      rcases h2.new_tin x hvb htc with ⟨hlo, hhi⟩
      exact ⟨le_trans h1.timer_le hlo, hhi⟩

private theorem dfsInv_init (S : Shape) : DfsInv (S := S) (DfsState.init S.n) where
  timer_eq := by simp [DfsState.init]
  fin_vis := by simp [DfsState.init]
  tin_lt := by simp [DfsState.init]
  tin_inj := by simp [DfsState.init]
  tout_bounds := by simp [DfsState.init]
  parent_spec := by simp [DfsState.init]
  parent_isSome := by simp [DfsState.init]
  fin_nbrs := by simp [DfsState.init]
  fin_nbr_tin := by simp [DfsState.init]
  sub_fin := by simp [DfsState.init]
  sub_tout := by simp [DfsState.init]
  sub_parent := by simp [DfsState.init]
  sub_child := by simp [DfsState.init]
  low_le_tin := by simp [DfsState.init]
  low_le_back := by simp [DfsState.init]
  low_witness := by simp [DfsState.init]

private theorem dfsInv_update_low {S : Shape} {st : DfsState S.n} (hinv : DfsInv st)
    (u : Fin S.n) (huf : st.finished u = false) (v : ℕ) :
    let st' : DfsState S.n := { st with low := fun x => if x = u then v else st.low x }
    DfsInv st' ∧ DfsExtends st st' := by
  intro st'
  have hneq : ∀ x, st.finished x = true → x ≠ u := fun x hx h => by
    subst h; rw [huf] at hx; cases hx
  refine ⟨{
    timer_eq := hinv.timer_eq
    fin_vis := hinv.fin_vis
    tin_lt := hinv.tin_lt
    tin_inj := hinv.tin_inj
    tout_bounds := hinv.tout_bounds
    parent_spec := hinv.parent_spec
    parent_isSome := hinv.parent_isSome
    fin_nbrs := hinv.fin_nbrs
    fin_nbr_tin := hinv.fin_nbr_tin
    sub_fin := hinv.sub_fin
    sub_tout := hinv.sub_tout
    sub_parent := hinv.sub_parent
    sub_child := hinv.sub_child
    low_le_tin := fun x hx => by
      have hxu := hneq x hx; dsimp only [st']; simp only [hxu, ↓reduceIte]
      exact hinv.low_le_tin x hx
    low_le_back := fun x hx z y hz hzin hzy hne hlt => by
      have hxu := hneq x hx; dsimp only [st']; simp only [hxu, ↓reduceIte]
      exact hinv.low_le_back x hx z y hz hzin hzy hne hlt
    low_witness := fun x hx hlt => by
      have hxu := hneq x hx; dsimp only [st'] at hlt ⊢; simp only [hxu, ↓reduceIte] at hlt ⊢
      exact hinv.low_witness x hx hlt
  }, ⟨le_refl _, fun _ h => ⟨h, rfl, rfl, rfl⟩,
      fun x hx => ⟨hx, rfl, by dsimp only [st']; simp only [hneq x hx, ↓reduceIte]⟩,
      fun _ h1 h2 => by rw [h1] at h2; cases h2⟩⟩

private theorem dfsVisit_spec {S : Shape} (G : AdjList S) :
    ∀ (fuel : ℕ) (u : Fin S.n) (par : Option (Fin S.n)) (d : ℕ) (st : DfsState S.n),
      DfsInv st →
      st.visited u = false →
      S.n - st.timer ≤ fuel →
      (u = S.anchor → par = none) →
      (∀ p, par = some p → S.adj.Adj p u ∧ st.visited p = true ∧
        d = st.depth p + 1 ∧ st.tin p < st.timer ∧ st.finished p = false) →
      (u ≠ S.anchor → par.isSome) →
      let res := dfsVisit G fuel u par d st
      DfsInv res.val ∧
      DfsExtends st res.val ∧
      res.val.finished u = true ∧
      res.val.tin u = st.timer ∧
      res.val.tout u = res.val.timer ∧
      res.val.parent u = par ∧
      (∀ x, st.visited x = false → res.val.visited x = true → res.val.finished x = true) ∧
      (∀ x, st.finished x = false → res.val.finished x = true → st.visited x = false) ∧
      (∀ x, st.visited x = true → res.val.low x = st.low x) ∧
      res.steps ≤ 8 * (res.val.timer - st.timer) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u _ _ st hinv hunv hfuel _ _ _
    have hlt : st.timer < S.n := by
      rw [hinv.timer_eq]
      have hsub : (Finset.univ.filter fun x : Fin S.n => st.visited x = true) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq => by
          have := Finset.mem_filter.mp (heq ▸ Finset.mem_univ u)
          rw [hunv] at this; exact Bool.false_ne_true this.2
      simpa using Finset.card_lt_card hsub
    omega
  | succ fuel ih =>
    intro u par d st hinv hunv hfuel hanc hpar hne_anc
    let t0 := st.timer
    let st1 : DfsState S.n := {
      visited := fun x => if x = u then true else st.visited x
      finished := st.finished
      parent := fun x => if x = u then par else st.parent x
      depth := fun x => if x = u then d else st.depth x
      tin := fun x => if x = u then t0 else st.tin x
      tout := st.tout
      low := fun x => if x = u then t0 else st.low x
      timer := t0 + 1
    }
    have hcard1 : (Finset.univ.filter fun x : Fin S.n => st1.visited x = true).card = t0 + 1 := by
      have hfilt : (Finset.univ.filter fun x : Fin S.n => st1.visited x = true) =
          insert u (Finset.univ.filter fun x : Fin S.n => st.visited x = true) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1]
        by_cases hxu : x = u <;> simp [hxu]
      have hu_not : u ∉ Finset.univ.filter fun x : Fin S.n => st.visited x = true := by
        simp [hunv]
      rw [hfilt, Finset.card_insert_of_notMem hu_not, ← hinv.timer_eq]
    have hufin : st.finished u = false := by
      cases hf : st.finished u
      · rfl
      · have := hinv.fin_vis u hf; rw [hunv] at this; cases this
    have hst1_ext : DfsExtends st st1 := by
      refine ⟨Nat.le_succ t0, fun x hx => ?_, fun x hx => ?_, fun x hf ht => ?_⟩
      · have hxu : x ≠ u := fun h => by subst h; rw [hunv] at hx; cases hx
        dsimp only [st1]; exact ⟨by simp [hxu, hx], by simp [hxu], by simp [hxu], by simp [hxu]⟩
      · have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
        dsimp only [st1]; exact ⟨hx, rfl, by simp [hxu]⟩
      · dsimp only [st1] at ht ⊢
        by_cases hxu : x = u
        · simp only [hxu, ↓reduceIte]; omega
        · simp only [hxu, ↓reduceIte] at ht; rw [hf] at ht; cases ht
    have hst1_inv : DfsInv st1 := by
      refine {
        timer_eq := hcard1.symm
        fin_vis := fun x hx => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          dsimp only [st1]; simp only [hxu, ↓reduceIte]; exact hinv.fin_vis x hx
        tin_lt := fun x hx => by
          dsimp only [st1] at hx ⊢
          by_cases hxu : x = u
          · simp only [hxu, ↓reduceIte]; omega
          · simp only [hxu, ↓reduceIte] at hx ⊢; exact Nat.lt_succ_of_lt (hinv.tin_lt x hx)
        tin_inj := fun x y hx hy htin => by
          dsimp only [st1] at hx hy htin
          by_cases hxu : x = u <;> by_cases hyu : y = u
          · rw [hxu, hyu]
          · simp only [hxu, hyu, ↓reduceIte] at hy htin
            have := hinv.tin_lt y hy; omega
          · simp only [hxu, hyu, ↓reduceIte] at hx htin
            have := hinv.tin_lt x hx; omega
          · simp only [hxu, hyu, ↓reduceIte] at hx hy htin
            exact hinv.tin_inj x y hx hy htin
        tout_bounds := fun x hx => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have ⟨h1, h2⟩ := hinv.tout_bounds x hx
          dsimp only [st1]; simp only [hxu, ↓reduceIte]; exact ⟨h1, Nat.le_succ_of_le h2⟩
        parent_spec := fun x p hx hp => by
          dsimp only [st1] at hx hp ⊢
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte] at hp ⊢
            rcases hpar p hp with ⟨hadj, hvp, hd, htp, _⟩
            have hpu : p ≠ x := fun h => by subst h; rw [hunv] at hvp; cases hvp
            simp only [hpu, ↓reduceIte]; exact ⟨hadj, hvp, hd, htp⟩
          · simp only [hxu, ↓reduceIte] at hx hp ⊢
            rcases hinv.parent_spec x p hx hp with ⟨hadj, hvp, hd, htp⟩
            have hpu : p ≠ u := fun h => by subst h; rw [hunv] at hvp; cases hvp
            simp only [hpu, ↓reduceIte]; exact ⟨hadj, hvp, hd, htp⟩
        parent_isSome := fun x hx hne => by
          dsimp only [st1] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte]; exact hne_anc hne
          · simp only [hxu, ↓reduceIte] at hx ⊢; exact hinv.parent_isSome x hx hne
        fin_nbrs := fun x hx y hxy => by
          have hvy := hinv.fin_nbrs x hx y hxy
          dsimp only [st1]; by_cases hyu : y = u <;> simp only [hyu, ↓reduceIte, hvy]
        fin_nbr_tin := fun x hx y hxy => by
          have hvy := hinv.fin_nbrs x hx y hxy
          have hyu : y ≠ u := fun h => by subst h; rw [hunv] at hvy; cases hvy
          dsimp only [st1]; simp only [hyu, ↓reduceIte]; exact hinv.fin_nbr_tin x hx y hxy
        sub_fin := fun x hx z hz hin => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have htout := (hinv.tout_bounds x hx).2
          have hzu : z ≠ u := fun h => by
            subst h; unfold DfsState.inSubtree at hin
            dsimp only [st1] at hin; simp only [hxu, ↓reduceIte] at hin; omega
          dsimp only [st1] at hz; simp only [hzu, ↓reduceIte] at hz
          have hin0 : st.inSubtree x z := by
            unfold DfsState.inSubtree at hin ⊢
            dsimp only [st1] at hin; simp only [hxu, hzu, ↓reduceIte] at hin; exact hin
          exact hinv.sub_fin x hx z hz hin0
        sub_tout := fun x hx z hz hin => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have htout := (hinv.tout_bounds x hx).2
          have hzu : z ≠ u := fun h => by
            subst h; unfold DfsState.inSubtree at hin
            dsimp only [st1] at hin; simp only [hxu, ↓reduceIte] at hin; omega
          dsimp only [st1] at hz; simp only [hzu, ↓reduceIte] at hz
          have hin0 : st.inSubtree x z := by
            unfold DfsState.inSubtree at hin ⊢
            dsimp only [st1] at hin; simp only [hxu, hzu, ↓reduceIte] at hin; exact hin
          exact hinv.sub_tout x hx z hz hin0
        sub_parent := fun x hx z hz hin => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have htout := (hinv.tout_bounds x hx).2
          have hzu : z ≠ u := fun h => by
            subst h; unfold DfsState.inSubtree at hin
            dsimp only [st1] at hin; simp only [hxu, ↓reduceIte] at hin; omega
          dsimp only [st1] at hz; simp only [hzu, ↓reduceIte] at hz
          have hin0 : st.inSubtree x z := by
            unfold DfsState.inSubtree at hin ⊢
            dsimp only [st1] at hin; simp only [hxu, hzu, ↓reduceIte] at hin; exact hin
          rcases hinv.sub_parent x hx z hz hin0 with rfl | ⟨p, hp, hpin⟩
          · exact Or.inl rfl
          · right
            have hpu : p ≠ u := by
              rintro rfl
              have := (hinv.parent_spec z p hz hp).2.1; rw [hunv] at this; cases this
            refine ⟨p, by dsimp only [st1]; simp only [hzu, ↓reduceIte]; exact hp, ?_⟩
            unfold DfsState.inSubtree at hpin ⊢
            dsimp only [st1]; simp only [hxu, hpu, ↓reduceIte]; exact hpin
        sub_child := fun x hx z p hz hp hin => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have htout := (hinv.tout_bounds x hx).2
          have hpu : p ≠ u := fun h => by
            subst h; unfold DfsState.inSubtree at hin
            dsimp only [st1] at hin; simp only [hxu, ↓reduceIte] at hin; omega
          have hpin0 : st.inSubtree x p := by
            unfold DfsState.inSubtree at hin ⊢
            dsimp only [st1] at hin; simp only [hxu, hpu, ↓reduceIte] at hin; exact hin
          have hzu : z ≠ u := by
            intro h; subst h; dsimp only [st1] at hp; simp only [↓reduceIte] at hp
            rcases hpar p hp with ⟨_, hvp, _, _, hpf⟩
            have := hinv.sub_fin x hx p hvp hpin0; rw [hpf] at this; cases this
          dsimp only [st1] at hz hp; simp only [hzu, ↓reduceIte] at hz hp
          have hzin0 := hinv.sub_child x hx z p hz hp hpin0
          unfold DfsState.inSubtree at hzin0 ⊢
          dsimp only [st1]; simp only [hxu, hzu, ↓reduceIte]; exact hzin0
        low_le_tin := fun x hx => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          dsimp only [st1]; simp only [hxu, ↓reduceIte]; exact hinv.low_le_tin x hx
        low_le_back := fun x hx z y hz hzin hzy hne hy_lt => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          have htout := (hinv.tout_bounds x hx).2
          have hzu : z ≠ u := fun h => by
            subst h; unfold DfsState.inSubtree at hzin
            dsimp only [st1] at hzin; simp only [hxu, ↓reduceIte] at hzin; omega
          have hyu : y ≠ u := fun h => by
            subst h; dsimp only [st1] at hy_lt; simp only [hxu, ↓reduceIte] at hy_lt
            have := (hinv.tout_bounds x hx).1; omega
          dsimp only [st1] at hz hne hy_lt ⊢
          simp only [hxu, hzu, hyu, ↓reduceIte] at hz hne hy_lt ⊢
          have hzin0 : st.inSubtree x z := by
            unfold DfsState.inSubtree at hzin ⊢
            dsimp only [st1] at hzin; simp only [hxu, hzu, ↓reduceIte] at hzin; exact hzin
          exact hinv.low_le_back x hx z y hz hzin0 hzy hne hy_lt
        low_witness := fun x hx hlow_lt => by
          have hxu : x ≠ u := fun h => by subst h; rw [hufin] at hx; cases hx
          dsimp only [st1] at hlow_lt; simp only [hxu, ↓reduceIte] at hlow_lt
          rcases hinv.low_witness x hx hlow_lt with ⟨z, y, hz, hy, hzin, hzy, hne, hty⟩
          have hzu : z ≠ u := fun h => by subst h; rw [hunv] at hz; cases hz
          have hyu : y ≠ u := fun h => by subst h; rw [hunv] at hy; cases hy
          refine ⟨z, y, by dsimp only [st1]; simp only [hzu, ↓reduceIte]; exact hz,
            by dsimp only [st1]; simp only [hyu, ↓reduceIte]; exact hy,
            ?_, hzy, by dsimp only [st1]; simp only [hzu, ↓reduceIte]; exact hne,
            by dsimp only [st1]; simp only [hyu, hxu, ↓reduceIte]; exact hty⟩
          unfold DfsState.inSubtree at hzin ⊢
          dsimp only [st1]; simp only [hxu, hzu, ↓reduceIte]; exact hzin
      }
    have hnbrs : ∀ (ws : List (Fin S.n)) (s : DfsState S.n),
        (∀ w ∈ ws, S.adj.Adj u w) →
        DfsInv s →
        DfsExtends st1 s →
        s.finished u = false →
        s.low u ≤ t0 →
        (∀ x, st1.visited x = false → s.visited x = true → s.finished x = true) →
        (∀ x, st1.finished x = false → s.finished x = true → st1.visited x = false) →
        (∀ z y, s.visited z = true → t0 + 1 ≤ s.tin z → S.adj.Adj z y →
          some y ≠ s.parent z → s.tin y < t0 → s.low u ≤ s.tin y) →
        (s.low u < t0 →
          ∃ z y, s.visited z = true ∧ s.visited y = true ∧ t0 ≤ s.tin z ∧
            S.adj.Adj z y ∧ some y ≠ s.parent z ∧ s.tin y = s.low u) →
        (∀ z, st1.visited z = false → s.visited z = true →
          ∃ p, s.parent z = some p ∧ t0 ≤ s.tin p) →
        (∀ x, st.visited x = true → s.low x = st.low x) →
        let r := dfsNbrs G fuel u par d ws s
        DfsInv r.val ∧
        DfsExtends s r.val ∧
        r.val.finished u = false ∧
        r.val.low u ≤ s.low u ∧
        (∀ w ∈ ws, r.val.visited w = true) ∧
        (∀ w ∈ ws, some w ≠ par → r.val.tin w < t0 → r.val.low u ≤ r.val.tin w) ∧
        (∀ x, st1.visited x = false → r.val.visited x = true → r.val.finished x = true) ∧
        (∀ x, st1.finished x = false → r.val.finished x = true → st1.visited x = false) ∧
        (∀ z y, r.val.visited z = true → t0 + 1 ≤ r.val.tin z → S.adj.Adj z y →
          some y ≠ r.val.parent z → r.val.tin y < t0 → r.val.low u ≤ r.val.tin y) ∧
        (r.val.low u < t0 →
          ∃ z y, r.val.visited z = true ∧ r.val.visited y = true ∧ t0 ≤ r.val.tin z ∧
            S.adj.Adj z y ∧ some y ≠ r.val.parent z ∧ r.val.tin y = r.val.low u) ∧
        (∀ z, st1.visited z = false → r.val.visited z = true →
          ∃ p, r.val.parent z = some p ∧ t0 ≤ r.val.tin p) ∧
        (∀ x, st.visited x = true → r.val.low x = st.low x) ∧
        r.steps ≤ 8 * (r.val.timer - s.timer) + ws.length + 1 := by
      intro ws
      induction ws with
      | nil =>
        intro s _ hs_inv _ huf hlow hnew_fin hfin_new hsub_back hlow_wit hnew_par hlow_old
        unfold dfsNbrs; dsimp only
        exact ⟨hs_inv, dfsExtends_refl s, huf, le_refl _, by simp, by simp,
          hnew_fin, hfin_new, hsub_back, hlow_wit, hnew_par, hlow_old, by simp⟩
      | cons w ws ihw =>
        intro s hws hs_inv hsext huf hlow hnew_fin hfin_new hsub_back hlow_wit hnew_par hlow_old
        have huw : S.adj.Adj u w := hws w (List.mem_cons_self ..)
        have hws' : ∀ w' ∈ ws, S.adj.Adj u w' := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
        have hu_vis1 : st1.visited u = true := by dsimp only [st1]; simp only [↓reduceIte]
        have hu_vis : s.visited u = true := (hsext.vis_pres u hu_vis1).1
        have hu_par : s.parent u = par := by
          have := (hsext.vis_pres u hu_vis1).2.1; dsimp only [st1] at this; simpa using this
        have hu_dep : s.depth u = d := by
          have := (hsext.vis_pres u hu_vis1).2.2.1; dsimp only [st1] at this; simpa using this
        have hu_tin : s.tin u = t0 := by
          have := (hsext.vis_pres u hu_vis1).2.2.2; dsimp only [st1] at this; simpa using this
        unfold dfsNbrs
        by_cases hwp : some w = par
        · simp only [hwp, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
          rcases ihw s hws' hs_inv hsext huf hlow hnew_fin hfin_new hsub_back hlow_wit hnew_par
              hlow_old with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩
          refine ⟨r1, r2, r3, r4, fun w' hw' => ?_, fun w' hw' hne hlt => ?_,
            r7, r8, r9, r10, r11, r12, by simp only [List.length_cons]; omega⟩
          · rcases List.mem_cons.mp hw' with heq | hw''
            · subst heq
              have hvw : st.visited w' = true := (hpar w' hwp.symm).2.1
              exact (r2.vis_pres w' ((hsext.vis_pres w' ((hst1_ext.vis_pres w' hvw).1)).1)).1
            · exact r5 w' hw''
          · rcases List.mem_cons.mp hw' with heq | hw''
            · subst heq; exact absurd hwp hne
            · exact r6 w' hw'' hne hlt
        · simp only [hwp, ↓reduceIte]
          cases hvw : s.visited w with
          | true =>
            simp only [↓reduceIte, Timed.val_charge, Timed.steps_charge]
            let s' : DfsState S.n := { s with
              low := fun x => if x = u then min (s.low u) (s.tin w) else s.low x }
            have ⟨hs'_inv, hs'_ext⟩ := dfsInv_update_low hs_inv u huf (min (s.low u) (s.tin w))
            have hsext' : DfsExtends st1 s' := dfsExtends_trans hsext hs'_ext
            have hlow' : s'.low u ≤ t0 := by
              dsimp only [s']; simp only [↓reduceIte]; exact le_trans (min_le_left _ _) hlow
            have hsub_back' : ∀ z y, s'.visited z = true → t0 + 1 ≤ s'.tin z → S.adj.Adj z y →
                some y ≠ s'.parent z → s'.tin y < t0 → s'.low u ≤ s'.tin y :=
              fun z y hz ht hzy hne hlt => by
                dsimp only [s']; simp only [↓reduceIte]
                exact le_trans (min_le_left _ _) (hsub_back z y hz ht hzy hne hlt)
            have hlow_wit' : s'.low u < t0 →
                ∃ z y, s'.visited z = true ∧ s'.visited y = true ∧ t0 ≤ s'.tin z ∧
                  S.adj.Adj z y ∧ some y ≠ s'.parent z ∧ s'.tin y = s'.low u := by
              dsimp only [s']; simp only [↓reduceIte]
              intro hmin_lt
              rcases le_total (s.low u) (s.tin w) with hle | hle
              · rw [min_eq_left hle] at hmin_lt ⊢; exact hlow_wit hmin_lt
              · rw [min_eq_right hle] at hmin_lt ⊢
                exact ⟨u, w, hu_vis, hvw, by omega, huw, by rwa [hu_par], rfl⟩
            have hlow_old' : ∀ x, st.visited x = true → s'.low x = st.low x := fun x hx => by
              have hxu : x ≠ u := fun h => by subst h; rw [hunv] at hx; cases hx
              dsimp only [s']; simp only [hxu, ↓reduceIte]; exact hlow_old x hx
            rcases ihw s' hws' hs'_inv hsext' huf hlow' hnew_fin hfin_new hsub_back' hlow_wit'
                hnew_par hlow_old' with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩
            refine ⟨r1, dfsExtends_trans hs'_ext r2, r3,
              le_trans r4 (by dsimp only [s']; simp only [↓reduceIte]; exact min_le_left _ _),
              fun w' hw' => ?_, fun w' hw' hne hlt => ?_,
              r7, r8, r9, r10, r11, r12, ?_⟩
            · rcases List.mem_cons.mp hw' with heq | hw''
              · subst heq; exact (r2.vis_pres w' hvw).1
              · exact r5 w' hw''
            · rcases List.mem_cons.mp hw' with heq | hw''
              · subst heq
                have htw := (r2.vis_pres w' hvw).2.2.2
                rw [htw]; exact le_trans r4
                  (by dsimp only [s']; simp only [↓reduceIte]; exact min_le_right _ _)
              · exact r6 w' hw'' hne hlt
            · dsimp only [s'] at r13 ⊢; simp only [List.length_cons]; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind,
              Timed.val_charge, Timed.steps_charge]
            have hfuel' : S.n - s.timer ≤ fuel := by
              have := hsext.timer_le; dsimp only [st1, t0] at this; omega
            have hw_ne_anc : w ≠ S.anchor := by
              intro h; subst h
              have hreach : ∀ k (x : Fin S.n), s.visited x = true → s.depth x ≤ k →
                  s.visited S.anchor = true := by
                intro k
                induction k with
                | zero =>
                  intro x hx hd0
                  by_cases hxa : x = S.anchor
                  · rwa [← hxa]
                  · rcases Option.isSome_iff_exists.mp (hs_inv.parent_isSome x hx hxa) with ⟨q, hq⟩
                    have := (hs_inv.parent_spec x q hx hq).2.2.1; omega
                | succ k' ihk =>
                  intro x hx hdk
                  by_cases hxa : x = S.anchor
                  · rwa [← hxa]
                  · rcases Option.isSome_iff_exists.mp (hs_inv.parent_isSome x hx hxa) with ⟨q, hq⟩
                    have hqs := hs_inv.parent_spec x q hx hq
                    exact ihk q hqs.2.1 (by omega)
              have := hreach (s.depth u) u hu_vis (le_refl _)
              rw [hvw] at this; cases this
            rcases ih w (some u) (d + 1) s hs_inv hvw hfuel'
                (fun h => absurd h hw_ne_anc)
                (fun p hp => by
                  rcases Option.some.inj hp with rfl
                  exact ⟨huw, hu_vis, by omega, hs_inv.tin_lt u hu_vis, huf⟩)
                (fun _ => rfl) with
              ⟨hc_inv, hc_ext, hc_fin, hc_tin, hc_tout, hc_par, hc_newfin, hc_finnew, hc_lowpres,
                hc_steps⟩
            let s1 := (dfsVisit G fuel w (some u) (d + 1) s).val
            have huf1 : s1.finished u = false := by
              cases hf : s1.finished u
              · rfl
              · have := hc_finnew u huf hf; rw [hu_vis] at this; cases this
            have hlow_u1 : s1.low u = s.low u := hc_lowpres u hu_vis
            let s2 : DfsState S.n := { s1 with
              low := fun x => if x = u then min (s1.low u) (s1.low w) else s1.low x }
            have ⟨hs2_inv, hs2_ext⟩ := dfsInv_update_low hc_inv u huf1 (min (s1.low u) (s1.low w))
            have hsext2 : DfsExtends st1 s2 :=
              dfsExtends_trans hsext (dfsExtends_trans hc_ext hs2_ext)
            have hlow2 : s2.low u ≤ t0 := by
              dsimp only [s2]; simp only [↓reduceIte]
              exact le_trans (min_le_left _ _) (hlow_u1 ▸ hlow)
            have hnew_fin2 : ∀ x, st1.visited x = false → s2.visited x = true →
                s2.finished x = true := by
              intro x hf ht
              cases hvs : s.visited x with
              | true => exact (hc_ext.fin_pres x (hnew_fin x hf hvs)).1
              | false => exact hc_newfin x hvs ht
            have hfin_new2 : ∀ x, st1.finished x = false → s2.finished x = true →
                st1.visited x = false := by
              intro x hf ht
              cases hfs : s.finished x with
              | true => exact hfin_new x hf hfs
              | false =>
                have hvs := hc_finnew x hfs ht
                cases hv : st1.visited x
                · rfl
                · have := (hsext.vis_pres x hv).1; rw [hvs] at this; cases this
            have hsub_back2 : ∀ z y, s2.visited z = true → t0 + 1 ≤ s2.tin z → S.adj.Adj z y →
                some y ≠ s2.parent z → s2.tin y < t0 → s2.low u ≤ s2.tin y := by
              intro z y hz ht hzy hne hlt
              dsimp only [s2]; simp only [↓reduceIte]
              cases hvz : s.visited z with
              | true =>
                have hz_p := hc_ext.vis_pres z hvz
                have hvy : s.visited y = true := by
                  cases hy' : s.visited y
                  · exfalso
                    have hzf : s.finished z = true := hnew_fin z (by
                      cases h' : st1.visited z
                      · rfl
                      · exfalso
                        have hlt1 := hst1_inv.tin_lt z h'
                        have hteq : st1.timer = t0 + 1 := rfl
                        rw [hteq] at hlt1
                        have htz := (hsext.vis_pres z h').2.2.2
                        dsimp only [s2, s1] at ht
                        rw [hz_p.2.2.2, htz] at ht; omega) hvz
                    have hy_v : s1.visited y = true :=
                      hc_inv.fin_nbrs z (hc_ext.fin_pres z hzf).1 y hzy
                    have := (hc_ext.new_tin y hy' hy_v).1
                    dsimp only [s2, s1] at hlt
                    have hs_ge := hsext.timer_le; dsimp only [st1, t0] at hs_ge; omega
                  · rfl
                have hy_p := hc_ext.vis_pres y hvy
                dsimp only [s2, s1] at ht hne hlt ⊢
                rw [hz_p.2.2.2] at ht
                rw [hz_p.2.1] at hne
                rw [hy_p.2.2.2] at hlt ⊢
                rw [hlow_u1]
                exact le_trans (min_le_left _ _) (hsub_back z y hvz ht hzy hne hlt)
              | false =>
                have htin_z := hc_ext.new_tin z hvz hz
                have hin_w : s1.inSubtree w z := ⟨hc_tin ▸ htin_z.1, hc_tout ▸ htin_z.2⟩
                have htw_gt : t0 < s1.tin w := by
                  rw [hc_tin]; have := hsext.timer_le; dsimp only [st1, t0] at this; omega
                have hlb := hc_inv.low_le_back w hc_fin z y hz hin_w hzy hne (lt_trans hlt htw_gt)
                exact le_trans (min_le_right _ _) hlb
            have hlow_wit2 : s2.low u < t0 →
                ∃ z y, s2.visited z = true ∧ s2.visited y = true ∧ t0 ≤ s2.tin z ∧
                  S.adj.Adj z y ∧ some y ≠ s2.parent z ∧ s2.tin y = s2.low u := by
              dsimp only [s2]; simp only [↓reduceIte]
              intro hmin_lt
              rcases le_total (s1.low u) (s1.low w) with hle | hle
              · rw [min_eq_left hle] at hmin_lt ⊢
                rw [hlow_u1] at hmin_lt ⊢
                rcases hlow_wit hmin_lt with ⟨z, y, hz, hy, htz, hzy, hne, hty⟩
                have hzp := hc_ext.vis_pres z hz
                have hyp := hc_ext.vis_pres y hy
                exact ⟨z, y, hzp.1, hyp.1, hzp.2.2.2 ▸ htz, hzy, hzp.2.1 ▸ hne, hyp.2.2.2 ▸ hty⟩
              · rw [min_eq_right hle] at hmin_lt ⊢
                have htw_gt : t0 < s1.tin w := by
                  rw [hc_tin]; have := hsext.timer_le; dsimp only [st1, t0] at this; omega
                rcases hc_inv.low_witness w hc_fin (lt_trans hmin_lt htw_gt) with
                  ⟨z, y, hz, hy, hzin, hzy, hne, hty⟩
                exact ⟨z, y, hz, hy, le_of_lt (lt_of_lt_of_le htw_gt hzin.1), hzy, hne, hty⟩
            have hnew_par2 : ∀ z, st1.visited z = false → s2.visited z = true →
                ∃ p, s2.parent z = some p ∧ t0 ≤ s2.tin p := by
              intro z hf ht
              cases hvz : s.visited z with
              | true =>
                rcases hnew_par z hf hvz with ⟨p, hp, htp⟩
                have hzp := hc_ext.vis_pres z hvz
                have hvp := (hs_inv.parent_spec z p hvz hp).2.1
                have hpp := hc_ext.vis_pres p hvp
                exact ⟨p, hzp.2.1.trans hp, hpp.2.2.2 ▸ htp⟩
              | false =>
                have htin_z := hc_ext.new_tin z hvz ht
                have hin_w : s1.inSubtree w z := ⟨hc_tin ▸ htin_z.1, hc_tout ▸ htin_z.2⟩
                rcases hc_inv.sub_parent w hc_fin z ht hin_w with rfl | ⟨p, hp, hpin⟩
                · exact ⟨u, hc_par, by rw [(hc_ext.vis_pres u hu_vis).2.2.2, hu_tin]⟩
                · have htw_gt : t0 < s1.tin w := by
                    rw [hc_tin]; have := hsext.timer_le; dsimp only [st1, t0] at this; omega
                  exact ⟨p, hp, le_of_lt (lt_of_lt_of_le htw_gt hpin.1)⟩
            have hlow_old2 : ∀ x, st.visited x = true → s2.low x = st.low x := fun x hx => by
              have hxu : x ≠ u := fun h => by subst h; rw [hunv] at hx; cases hx
              have hxs : s.visited x = true := (hsext.vis_pres x (hst1_ext.vis_pres x hx).1).1
              dsimp only [s2]; simp only [hxu, ↓reduceIte]
              exact (hc_lowpres x hxs).trans (hlow_old x hx)
            rcases ihw s2 hws' hs2_inv hsext2 huf1 hlow2 hnew_fin2 hfin_new2 hsub_back2 hlow_wit2
                hnew_par2 hlow_old2 with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩
            refine ⟨r1, dfsExtends_trans (dfsExtends_trans hc_ext hs2_ext) r2, r3,
              le_trans r4 (by
                dsimp only [s2]; simp only [↓reduceIte, hlow_u1]; exact min_le_left _ _),
              fun w' hw' => ?_, fun w' hw' hne hlt => ?_,
              r7, r8, r9, r10, r11, r12, ?_⟩
            · rcases List.mem_cons.mp hw' with heq | hw''
              · subst heq; exact (r2.vis_pres w' (hc_inv.fin_vis w' hc_fin)).1
              · exact r5 w' hw''
            · rcases List.mem_cons.mp hw' with heq | hw''
              · subst heq
                have htw := (r2.vis_pres w' (hc_inv.fin_vis w' hc_fin)).2.2.2
                have hs_ge := hsext.timer_le; dsimp only [st1, t0] at hs_ge
                rw [htw, hc_tin] at hlt; omega
              · exact r6 w' hw'' hne hlt
            · have ht1 : s.timer ≤ (dfsVisit G fuel w (some u) (d + 1) s).val.timer :=
                hc_ext.timer_le
              have ht2 : (dfsVisit G fuel w (some u) (d + 1) s).val.timer ≤
                  (dfsNbrs G fuel u par d ws s2).val.timer := r2.timer_le
              have hs2t : s2.timer = (dfsVisit G fuel w (some u) (d + 1) s).val.timer := rfl
              rw [hs2t] at r13
              simp only [List.length_cons]
              have hsub : (dfsNbrs G fuel u par d ws s2).val.timer -
                  (dfsVisit G fuel w (some u) (d + 1) s).val.timer +
                  ((dfsVisit G fuel w (some u) (d + 1) s).val.timer - s.timer) =
                  (dfsNbrs G fuel u par d ws s2).val.timer - s.timer :=
                Nat.sub_add_sub_cancel ht2 ht1
              have hle := Nat.add_le_add hc_steps (Nat.add_le_add_right r13 1)
              calc (dfsVisit G fuel w (some u) (d + 1) s).steps +
                    ((dfsNbrs G fuel u par d ws s2).steps + 1)
                  ≤ 8 * ((dfsVisit G fuel w (some u) (d + 1) s).val.timer - s.timer) +
                    (8 * ((dfsNbrs G fuel u par d ws s2).val.timer -
                      (dfsVisit G fuel w (some u) (d + 1) s).val.timer) + ws.length + 1 + 1) := hle
                _ = 8 * ((dfsNbrs G fuel u par d ws s2).val.timer -
                      (dfsVisit G fuel w (some u) (d + 1) s).val.timer +
                      ((dfsVisit G fuel w (some u) (d + 1) s).val.timer - s.timer)) +
                    (ws.length + 1) + 1 := by linarith
                _ = 8 * ((dfsNbrs G fuel u par d ws s2).val.timer - s.timer) +
                    (ws.length + 1) + 1 := by rw [hsub]
    rcases hnbrs (G.nbrs u) st1 (fun w hw => (G.mem_iff u w).mp hw) hst1_inv (dfsExtends_refl st1)
        hufin (by dsimp only [st1]; simp only [↓reduceIte]; exact le_refl _)
        (fun _ hf ht => by rw [hf] at ht; cases ht)
        (fun _ hf ht => by rw [hf] at ht; cases ht)
        (fun z _ hz ht _ _ _ => by
          have := hst1_inv.tin_lt z hz
          have hteq : st1.timer = t0 + 1 := rfl
          omega)
        (fun hlt => by dsimp only [st1] at hlt; simp only [↓reduceIte] at hlt; omega)
        (fun _ hf ht => by rw [hf] at ht; cases ht)
        (fun x hx => by
          have hxu : x ≠ u := fun h => by subst h; rw [hunv] at hx; cases hx
          dsimp only [st1]; simp only [hxu, ↓reduceIte]) with
      ⟨r_inv, r_ext, r_uf, r_low, r_vis_nbr, r_low_nbr, r_newfin, r_finnew, r_subback,
        r_lowwit, r_newpar, r_lowold, r_steps⟩
    clear hnbrs
    set st2 := (dfsNbrs G fuel u par d (G.nbrs u) st1).val
    let st3 : DfsState S.n := { st2 with
      finished := fun x => if x = u then true else st2.finished x
      tout := fun x => if x = u then st2.timer else st2.tout x }
    have hu_vis1 : st1.visited u = true := by dsimp only [st1]; simp only [↓reduceIte]
    have hu_vis2 : st2.visited u = true := (r_ext.vis_pres u hu_vis1).1
    have hu_tin2 : st2.tin u = t0 := by
      have := (r_ext.vis_pres u hu_vis1).2.2.2; dsimp only [st1] at this; simpa using this
    have hu_par2 : st2.parent u = par := by
      have := (r_ext.vis_pres u hu_vis1).2.1; dsimp only [st1] at this; simpa using this
    have ht_le : t0 + 1 ≤ st2.timer := r_ext.timer_le
    have hlow_u2 : st2.low u ≤ t0 := by
      dsimp only [st1] at r_low; simp only [↓reduceIte] at r_low; exact r_low
    have hst3_ext2 : DfsExtends st2 st3 := by
      refine ⟨le_refl _, fun x hx => ⟨hx, rfl, rfl, rfl⟩, fun x hx => ?_,
        fun _ hf ht => by rw [hf] at ht; cases ht⟩
      have hxu : x ≠ u := fun h => by subst h; rw [r_uf] at hx; cases hx
      dsimp only [st3]; exact ⟨by simp [hxu, hx], by simp [hxu], rfl⟩
    have hst3_ext : DfsExtends st st3 :=
      dfsExtends_trans (dfsExtends_trans hst1_ext r_ext) hst3_ext2
    have hnew_of_ge : ∀ z, st2.visited z = true → t0 ≤ st2.tin z → z ≠ u →
        st1.visited z = false := by
      intro z _ htz hzu
      cases hv : st1.visited z
      · rfl
      · exfalso
        have htz1 := (r_ext.vis_pres z hv).2.2.2
        have hlt := hst1_inv.tin_lt z hv
        have hteq : st1.timer = t0 + 1 := rfl
        have heq : st1.tin z = t0 := by omega
        have htu1 : st1.tin u = t0 := by dsimp only [st1]; simp only [↓reduceIte]
        exact hzu (hst1_inv.tin_inj z u hv hu_vis1 (heq.trans htu1.symm))
    have hst3_inv : DfsInv st3 := by
      refine {
        timer_eq := r_inv.timer_eq
        fin_vis := fun x hx => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; exact hu_vis2
          · simp only [hxu, ↓reduceIte] at hx; exact r_inv.fin_vis x hx
        tin_lt := r_inv.tin_lt
        tin_inj := r_inv.tin_inj
        tout_bounds := fun x hx => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte, hu_tin2]; exact ⟨by omega, le_refl _⟩
          · simp only [hxu, ↓reduceIte] at hx ⊢; exact r_inv.tout_bounds x hx
        parent_spec := r_inv.parent_spec
        parent_isSome := r_inv.parent_isSome
        fin_nbrs := fun x hx y hxy => by
          dsimp only [st3] at hx
          by_cases hxu : x = u
          · subst hxu; exact r_vis_nbr y ((G.mem_iff x y).mpr hxy)
          · simp only [hxu, ↓reduceIte] at hx; exact r_inv.fin_nbrs x hx y hxy
        fin_nbr_tin := fun x hx y hxy => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp only [↓reduceIte]
            exact r_inv.tin_lt y (r_vis_nbr y ((G.mem_iff x y).mpr hxy))
          · simp only [hxu, ↓reduceIte] at hx ⊢; exact r_inv.fin_nbr_tin x hx y hxy
        sub_fin := fun x hx z hz hin => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu
            by_cases hzu : z = x
            · simp only [hzu, ↓reduceIte]
            · simp only [hzu, ↓reduceIte]
              unfold DfsState.inSubtree at hin
              dsimp only [st3] at hin; simp only [↓reduceIte, hu_tin2] at hin
              exact r_newfin z (hnew_of_ge z hz hin.1 hzu) hz
          · simp only [hxu, ↓reduceIte] at hx
            have hin2 : st2.inSubtree x z := by
              unfold DfsState.inSubtree at hin ⊢
              dsimp only [st3] at hin; simp only [hxu, ↓reduceIte] at hin; exact hin
            have hzf := r_inv.sub_fin x hx z hz hin2
            by_cases hzu : z = u
            · simp only [hzu, ↓reduceIte]
            · simp only [hzu, ↓reduceIte]; exact hzf
        sub_tout := fun x hx z hz hin => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu
            by_cases hzu : z = x
            · subst hzu; exact le_refl _
            · simp only [hzu, ↓reduceIte]
              unfold DfsState.inSubtree at hin
              dsimp only [st3] at hin; simp only [↓reduceIte, hu_tin2] at hin
              exact (r_inv.tout_bounds z (r_newfin z (hnew_of_ge z hz hin.1 hzu) hz)).2
          · simp only [hxu, ↓reduceIte] at hx
            have hin2 : st2.inSubtree x z := by
              unfold DfsState.inSubtree at hin ⊢
              dsimp only [st3] at hin; simp only [hxu, ↓reduceIte] at hin; exact hin
            have hzf := r_inv.sub_fin x hx z hz hin2
            have hzu : z ≠ u := fun h => by subst h; rw [r_uf] at hzf; cases hzf
            simp only [hxu, hzu, ↓reduceIte]; exact r_inv.sub_tout x hx z hz hin2
        sub_parent := fun x hx z hz hin => by
          dsimp only [st3] at hx
          by_cases hxu : x = u
          · subst hxu
            by_cases hzu : z = x
            · exact Or.inl hzu
            · right
              unfold DfsState.inSubtree at hin
              dsimp only [st3] at hin; simp only [↓reduceIte, hu_tin2] at hin
              rcases r_newpar z (hnew_of_ge z hz hin.1 hzu) hz with ⟨p, hp, htp⟩
              have hvp := (r_inv.parent_spec z p hz hp).2.1
              refine ⟨p, hp, ?_⟩
              unfold DfsState.inSubtree; dsimp only [st3]; simp only [↓reduceIte, hu_tin2]
              exact ⟨htp, r_inv.tin_lt p hvp⟩
          · simp only [hxu, ↓reduceIte] at hx
            have hin2 : st2.inSubtree x z := by
              unfold DfsState.inSubtree at hin ⊢
              dsimp only [st3] at hin; simp only [hxu, ↓reduceIte] at hin; exact hin
            rcases r_inv.sub_parent x hx z hz hin2 with rfl | ⟨p, hp, hpin⟩
            · exact Or.inl rfl
            · right; refine ⟨p, hp, ?_⟩
              unfold DfsState.inSubtree at hpin ⊢
              dsimp only [st3]; simp only [hxu, ↓reduceIte]; exact hpin
        sub_child := fun x hx z p hz hp hin => by
          dsimp only [st3] at hx
          by_cases hxu : x = u
          · subst hxu
            unfold DfsState.inSubtree at hin ⊢
            dsimp only [st3] at hin ⊢; simp only [↓reduceIte, hu_tin2] at hin ⊢
            have hlt := (r_inv.parent_spec z p hz hp).2.2.2
            exact ⟨le_of_lt (lt_of_le_of_lt hin.1 hlt), r_inv.tin_lt z hz⟩
          · simp only [hxu, ↓reduceIte] at hx
            have hpin2 : st2.inSubtree x p := by
              unfold DfsState.inSubtree at hin ⊢
              dsimp only [st3] at hin; simp only [hxu, ↓reduceIte] at hin; exact hin
            have hzin2 := r_inv.sub_child x hx z p hz hp hpin2
            unfold DfsState.inSubtree at hzin2 ⊢
            dsimp only [st3]; simp only [hxu, ↓reduceIte]; exact hzin2
        low_le_tin := fun x hx => by
          dsimp only [st3] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; rw [hu_tin2]; exact hlow_u2
          · simp only [hxu, ↓reduceIte] at hx; exact r_inv.low_le_tin x hx
        low_le_back := fun x hx z y hz hzin hzy hne hy_lt => by
          dsimp only [st3] at hx hy_lt ⊢
          by_cases hxu : x = u
          · subst hxu
            rw [hu_tin2] at hy_lt
            unfold DfsState.inSubtree at hzin
            dsimp only [st3] at hzin; simp only [↓reduceIte, hu_tin2] at hzin
            by_cases hzu : z = x
            · subst hzu; rw [hu_par2] at hne
              exact r_low_nbr y ((G.mem_iff z y).mpr hzy) hne hy_lt
            · have hgt : t0 < st2.tin z := by
                have hne_t : st2.tin z ≠ st2.tin x := fun h => hzu (r_inv.tin_inj z x hz hu_vis2 h)
                rw [hu_tin2] at hne_t; omega
              exact r_subback z y hz hgt hzy hne hy_lt
          · simp only [hxu, ↓reduceIte] at hx
            have hzin2 : st2.inSubtree x z := by
              unfold DfsState.inSubtree at hzin ⊢
              dsimp only [st3] at hzin; simp only [hxu, ↓reduceIte] at hzin; exact hzin
            exact r_inv.low_le_back x hx z y hz hzin2 hzy hne hy_lt
        low_witness := fun x hx hlow_lt => by
          dsimp only [st3] at hx hlow_lt ⊢
          by_cases hxu : x = u
          · subst hxu
            rw [hu_tin2] at hlow_lt
            rcases r_lowwit hlow_lt with ⟨z, y, hz, hy, htz, hzy, hne, hty⟩
            refine ⟨z, y, hz, hy, ?_, hzy, hne, hty⟩
            unfold DfsState.inSubtree; dsimp only [st3]; simp only [↓reduceIte, hu_tin2]
            exact ⟨htz, r_inv.tin_lt z hz⟩
          · simp only [hxu, ↓reduceIte] at hx
            rcases r_inv.low_witness x hx hlow_lt with ⟨z, y, hz, hy, hzin, hzy, hne, hty⟩
            refine ⟨z, y, hz, hy, ?_, hzy, hne, hty⟩
            unfold DfsState.inSubtree at hzin ⊢
            dsimp only [st3]; simp only [hxu, ↓reduceIte]; exact hzin
      }
    have hval : (dfsVisit G (fuel + 1) u par d st).val = st3 := by
      unfold dfsVisit; rfl
    have hsteps_eq : (dfsVisit G (fuel + 1) u par d st).steps =
        (dfsNbrs G fuel u par d (G.nbrs u) st1).steps + 1 := by
      unfold dfsVisit; rfl
    dsimp only
    rw [hval, hsteps_eq]
    refine ⟨hst3_inv, hst3_ext, by dsimp only [st3]; simp only [↓reduceIte], hu_tin2,
      by dsimp only [st3]; simp only [↓reduceIte], hu_par2,
      fun x hf ht => ?_, fun x hf ht => ?_, r_lowold, ?_⟩
    · dsimp only [st3]
      by_cases hxu : x = u
      · simp only [hxu, ↓reduceIte]
      · simp only [hxu, ↓reduceIte]
        exact r_newfin x (by dsimp only [st1]; simp only [hxu, ↓reduceIte]; exact hf) ht
    · dsimp only [st3] at ht
      by_cases hxu : x = u
      · subst hxu; exact hunv
      · simp only [hxu, ↓reduceIte] at ht
        have hf1 := r_finnew x hf ht
        dsimp only [st1] at hf1; simp only [hxu, ↓reduceIte] at hf1; exact hf1
    · have hdeg := G.length_le_four u
      have hst1t : st1.timer = t0 + 1 := rfl
      have hst3t : st3.timer = st2.timer := rfl
      have ht0_eq : t0 = st.timer := rfl
      rw [hst1t] at r_steps
      rw [hst3t, ← ht0_eq]
      omega

/-- Master specification of `runDfs`: in `≤ 8 * n` steps it visits and finishes every vertex of
the connected shape `S`, producing a valid spanning tree `st.treeAdj` and exact Tarjan `lowlink`
values. -/
theorem runDfs_spec {S : Shape} (G : AdjList S) :
    let st := (runDfs G).val
    (∀ v, st.visited v = true) ∧
    (∀ v, st.finished v = true) ∧
    st.parent S.anchor = none ∧
    (∀ u v, st.treeAdj.Adj u v → S.adj.Adj u v) ∧
    st.treeAdj.Connected ∧
    st.treeAdj.IsTree ∧
    (∀ u p, st.parent u = some p →
      (st.low u < st.tin u ↔
        ∃ z y, st.inSubtree u z ∧ ¬ st.inSubtree u y ∧ S.adj.Adj z y ∧ ¬ (z = u ∧ y = p))) ∧
    (∀ u z, st.inSubtree u z → z = u ∨ ∃ p, st.parent z = some p ∧ st.inSubtree u p) ∧
    (∀ u z p, st.parent z = some p → st.inSubtree u p → st.inSubtree u z) ∧
    (∀ u, st.inSubtree u u) ∧
    (∀ v, st.tin v < S.n) ∧
    (∀ u v, st.tin u = st.tin v → u = v) ∧
    (∀ v p, st.parent v = some p → st.tin p < st.tin v) ∧
    (runDfs G).steps ≤ 8 * S.n := by
  unfold runDfs
  have hspec := dfsVisit_spec G S.n S.anchor none 0 (DfsState.init S.n) (dfsInv_init S)
    (by simp [DfsState.init]) (by simp [DfsState.init]) (fun _ => rfl)
    (fun _ h => by cases h) (fun h => absurd rfl h)
  rcases hspec with ⟨hinv, _, hfin_anc, _, _, hpar_anc, hnewfin, _, _, hsteps⟩
  set res := dfsVisit G S.n S.anchor none 0 (DfsState.init S.n)
  set st := res.val
  have hvis_all : ∀ v : Fin S.n, st.visited v = true := by
    intro v
    obtain ⟨w⟩ := S.connected S.anchor v
    have hwalk : ∀ {a b : Fin S.n} (p : S.adj.Walk a b),
        st.visited a = true → st.visited b = true := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y _ hxy rest ih =>
        intro hx
        have hxf : st.finished x = true := hnewfin x (by simp [DfsState.init]) hx
        exact ih (hinv.fin_nbrs x hxf y hxy)
    exact hwalk w (hinv.fin_vis S.anchor hfin_anc)
  have hfin_all : ∀ v : Fin S.n, st.finished v = true :=
    fun v => hnewfin v (by simp [DfsState.init]) (hvis_all v)
  have hsub : ∀ u v, st.treeAdj.Adj u v → S.adj.Adj u v := by
    intro u v ⟨_, h⟩
    rcases h with hp | hp
    · exact (hinv.parent_spec v u (hvis_all v) hp).1
    · exact (hinv.parent_spec u v (hvis_all u) hp).1.symm
  have hconn : st.treeAdj.Connected := by
    have : Nonempty (Fin S.n) := ⟨S.anchor⟩
    have hreach : ∀ k (v : Fin S.n), st.depth v ≤ k → st.treeAdj.Reachable S.anchor v := by
      intro k
      induction k with
      | zero =>
        intro v hdv
        by_cases hva : v = S.anchor
        · subst hva; exact SimpleGraph.Reachable.refl _
        · rcases Option.isSome_iff_exists.mp (hinv.parent_isSome v (hvis_all v) hva) with ⟨p, hp⟩
          have := (hinv.parent_spec v p (hvis_all v) hp).2.2.1; omega
      | succ k' ihk =>
        intro v hdv
        by_cases hva : v = S.anchor
        · subst hva; exact SimpleGraph.Reachable.refl _
        · rcases Option.isSome_iff_exists.mp (hinv.parent_isSome v (hvis_all v) hva) with ⟨p, hp⟩
          have hps := hinv.parent_spec v p (hvis_all v) hp
          have hadj : st.treeAdj.Adj p v := ⟨hps.1.ne, Or.inl hp⟩
          exact (ihk p (by omega)).trans hadj.reachable
    refine ⟨fun u v => (hreach (st.depth u) u (le_refl _)).symm.trans
      (hreach (st.depth v) v (le_refl _))⟩
  have htree : st.treeAdj.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    classical
    let parOf : Fin S.n → Fin S.n := fun v => (st.parent v).getD S.anchor
    have hparOf_spec : ∀ v, v ≠ S.anchor → st.parent v = some (parOf v) := fun v hv => by
      rcases Option.isSome_iff_exists.mp (hinv.parent_isSome v (hvis_all v) hv) with ⟨p, hp⟩
      simp [parOf, hp]
    let nonAnc : Finset (Fin S.n) := Finset.univ.erase S.anchor
    let mkEdge : Fin S.n → Sym2 (Fin S.n) := fun v => s(parOf v, v)
    have hcard_na : nonAnc.card = S.n - 1 := by simp [nonAnc]
    have himg : st.treeAdj.edgeFinset = nonAnc.image mkEdge := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          nonAnc, Finset.mem_erase, Finset.mem_univ, and_true, mkEdge, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hp | hp⟩
          · have hba : b ≠ S.anchor := fun h => by subst h; rw [hpar_anc] at hp; cases hp
            refine ⟨b, hba, Or.inl ⟨?_, rfl⟩⟩
            have hpb := hparOf_spec b hba
            rw [hp] at hpb; exact (Option.some.inj hpb).symm
          · have haa : a ≠ S.anchor := fun h => by subst h; rw [hpar_anc] at hp; cases hp
            refine ⟨a, haa, Or.inr ⟨?_, rfl⟩⟩
            have hpa := hparOf_spec a haa
            rw [hp] at hpa; exact (Option.some.inj hpa).symm
        · rintro ⟨v, hva, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
          · have hp := hparOf_spec v hva; rw [h1] at hp
            exact ⟨(hinv.parent_spec v a (hvis_all v) hp).1.ne, Or.inl hp⟩
          · have hp := hparOf_spec v hva; rw [h1] at hp
            exact ⟨(hinv.parent_spec v b (hvis_all v) hp).1.ne.symm, Or.inr hp⟩
    have hinj : Set.InjOn mkEdge (nonAnc : Set (Fin S.n)) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, nonAnc, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
      simp only [mkEdge, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hxy⟩ | ⟨h1, h2⟩
      · exact hxy
      · have hpx := hparOf_spec x hx; rw [h1] at hpx
        have hpy := hparOf_spec y hy; rw [← h2] at hpy
        have hdx := (hinv.parent_spec x y (hvis_all x) hpx).2.2.1
        have hdy := (hinv.parent_spec y x (hvis_all y) hpy).2.2.1
        omega
    have hnpos : 1 ≤ S.n := S.n_pos
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      himg, Finset.card_image_of_injOn hinj, hcard_na, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hbridge : ∀ u p, st.parent u = some p →
      (st.low u < st.tin u ↔
        ∃ z y, st.inSubtree u z ∧ ¬ st.inSubtree u y ∧ S.adj.Adj z y ∧ ¬ (z = u ∧ y = p)) := by
    intro u p hpu
    constructor
    · intro hlt
      rcases hinv.low_witness u (hfin_all u) hlt with ⟨z, y, _, _, hzin, hzy, hne, hty⟩
      refine ⟨z, y, hzin, ?_, hzy, ?_⟩
      · intro hyin; unfold DfsState.inSubtree at hyin; omega
      · rintro ⟨rfl, rfl⟩; exact hne hpu.symm
    · rintro ⟨z, y, hzin, hynot, hzy, hne_up⟩
      have hty_lt : st.tin y < st.tin u := by
        have hlt_z := hinv.fin_nbr_tin z (hfin_all z) y hzy
        have hle_u := hinv.sub_tout u (hfin_all u) z (hvis_all z) hzin
        unfold DfsState.inSubtree at hynot
        omega
      have hne_par : some y ≠ st.parent z := by
        intro hpy
        rcases hinv.sub_parent u (hfin_all u) z (hvis_all z) hzin with rfl | ⟨q, hq, hqin⟩
        · rw [hpu] at hpy; exact hne_up ⟨rfl, Option.some.inj hpy⟩
        · rw [hq] at hpy; rcases Option.some.inj hpy with rfl; exact hynot hqin
      exact lt_of_le_of_lt
        (hinv.low_le_back u (hfin_all u) z y (hvis_all z) hzin hzy hne_par hty_lt) hty_lt
  have htimer_le : st.timer ≤ S.n := by
    rw [hinv.timer_eq]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hsteps_le : res.steps ≤ 8 * S.n := by
    dsimp only [DfsState.init] at hsteps
    omega
  exact ⟨hvis_all, hfin_all, hpar_anc, hsub, hconn, htree, hbridge,
    fun u z hin => hinv.sub_parent u (hfin_all u) z (hvis_all z) hin,
    fun u z p hp hin => hinv.sub_child u (hfin_all u) z p (hvis_all z) hp hin,
    fun u => ⟨le_refl _, (hinv.tout_bounds u (hfin_all u)).1⟩,
    fun v => lt_of_lt_of_le (hinv.tin_lt v (hvis_all v)) htimer_le,
    fun u v h => hinv.tin_inj u v (hvis_all u) (hvis_all v) h,
    fun v p hp => (hinv.parent_spec v p (hvis_all v) hp).2.2.2,
    hsteps_le⟩

/-- Build the `AdjList` of the spanning tree `st.treeAdj` in `O(n)` steps by filtering each
vertex's `≤ 4` neighbors. -/
@[expose] def buildTreeNbrs {S : Shape} (st : DfsState S.n) (u : Fin S.n) :
    List (Fin S.n) → Timed (List (Fin S.n))
  | [] => Timed.tick 1 []
  | v :: vs =>
    (buildTreeNbrs st u vs).bind fun rest =>
      if u ≠ v ∧ (st.parent v = some u ∨ st.parent u = some v) then
        Timed.tick 1 (v :: rest)
      else
        Timed.tick 1 rest

/-- Exact specification of `buildTreeNbrs`: preserves `Nodup`, keeps exactly the spanning-tree
neighbors, and runs in `L.length + 1` steps. -/
theorem buildTreeNbrs_spec {S : Shape} (st : DfsState S.n) (u : Fin S.n) :
    ∀ L : List (Fin S.n),
      (L.Nodup → (buildTreeNbrs st u L).val.Nodup) ∧
      (∀ v, v ∈ (buildTreeNbrs st u L).val ↔ v ∈ L ∧ st.treeAdj.Adj u v) ∧
      (buildTreeNbrs st u L).steps = L.length + 1
  | [] => by simp [buildTreeNbrs]
  | v :: vs => by
    rcases buildTreeNbrs_spec st u vs with ⟨hnd, hmem, hsteps⟩
    unfold buildTreeNbrs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    split_ifs with h
    · simp only [Timed.val_tick, Timed.steps_tick]
      refine ⟨fun hL => ?_, fun x => ?_, by omega⟩
      · simp only [List.nodup_cons] at hL ⊢
        exact ⟨fun hm => hL.1 ((hmem v).mp hm).1, hnd hL.2⟩
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨hx, hadj⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hx, hadj⟩
        · rintro ⟨rfl | hx, hadj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hadj⟩
    · simp only [Timed.val_tick, Timed.steps_tick]
      refine ⟨fun hL => hnd (List.nodup_cons.mp hL).2, fun x => ?_, by omega⟩
      simp only [List.mem_cons, hmem]
      constructor
      · rintro ⟨hx, hadj⟩; exact ⟨Or.inr hx, hadj⟩
      · rintro ⟨rfl | hx, hadj⟩
        · exact absurd hadj h
        · exact ⟨hx, hadj⟩

/-- Construct the spanning tree's `AdjList` from `G` and the DFS state `st` (purely by filtering
each vertex's `≤ 4` neighbors, in `O(n)` total steps). -/
@[expose] def buildSpanningTreeAdj {S : Shape} (G : AdjList S) (st : DfsState S.n)
    (hsub : ∀ u v, st.treeAdj.Adj u v → S.adj.Adj u v) (hconn : st.treeAdj.Connected) :
    Timed (AdjList (S.ofSpanningTree st.treeAdj hsub hconn)) :=
  Timed.tick (5 * S.n)
    { nbrs := fun u => (buildTreeNbrs st u (G.nbrs u)).val
      nodup := fun u => (buildTreeNbrs_spec st u (G.nbrs u)).1 (G.nodup u)
      mem_iff := fun (u v : Fin S.n) =>
        ((buildTreeNbrs_spec st u (G.nbrs u)).2.1 v).trans <| by
          rw [G.mem_iff]; exact ⟨fun h => h.2, fun h => ⟨hsub u v h, h⟩⟩ }

/-! ### Linear-time preorder spanning-tree potential computation -/

/-- Build the inverse timestamp map `k ↦ v` (`st.tin v = k`) in `O(n)` steps. -/
@[expose] def buildTinOrderAux {S : Shape} (st : DfsState S.n) :
    List (Fin S.n) → (ℕ → Fin S.n) → Timed (ℕ → Fin S.n)
  | [], ord => Timed.tick 1 ord
  | v :: vs, ord =>
    (buildTinOrderAux st vs (fun k => if k = st.tin v then v else ord k)).charge 1

private theorem buildTinOrderAux_spec {S : Shape} (st : DfsState S.n)
    (ht_inj : ∀ u v, st.tin u = st.tin v → u = v) :
    ∀ (vs : List (Fin S.n)) (ord : ℕ → Fin S.n),
      (∀ v ∈ vs, (buildTinOrderAux st vs ord).val (st.tin v) = v) ∧
      (∀ k, (∀ v ∈ vs, k ≠ st.tin v) → (buildTinOrderAux st vs ord).val k = ord k) ∧
      (buildTinOrderAux st vs ord).steps = vs.length + 1
  | [], ord => by simp [buildTinOrderAux]
  | v :: vs, ord => by
    let ord' : ℕ → Fin S.n := fun k => if k = st.tin v then v else ord k
    rcases buildTinOrderAux_spec st ht_inj vs ord' with ⟨hmem, hpres, hsteps⟩
    unfold buildTinOrderAux
    simp only [Timed.val_charge, Timed.steps_charge, List.length_cons]
    refine ⟨fun u hu => ?_, fun k hk => ?_, by dsimp only [ord'] at hsteps; omega⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · by_cases hmem_vs : u ∈ vs
        · exact hmem u hmem_vs
        · rw [hpres (st.tin u) fun w hw hEq => hmem_vs (ht_inj u w hEq ▸ hw)]
          dsimp only [ord']; simp only [↓reduceIte]
      · exact hmem u hu'
    · have hkv : k ≠ st.tin v := hk v (List.mem_cons_self ..)
      rw [hpres k fun w hw => hk w (List.mem_cons_of_mem _ hw)]
      dsimp only [ord']; simp only [hkv, ↓reduceIte]

/-- Sweep vertices in DFS preorder `k = 0, 1, ..., limit - 1` to compute a spanning-tree edge
potential `pot : Fin S.n → ℤ × ℤ` in `O(limit)` steps. -/
@[expose] def sweepTreePot {S : Shape} (st : DfsState S.n) (ord : ℕ → Fin S.n)
    (w : Fin S.n → Fin S.n → ℤ × ℤ) : ℕ → Timed (Fin S.n → ℤ × ℤ)
  | 0 => Timed.tick 1 (fun _ => (0, 0))
  | k + 1 =>
    (sweepTreePot st ord w k).bind fun pot =>
      let v := ord k
      let val : ℤ × ℤ := match st.parent v with
        | none => (0, 0)
        | some p => vecAdd (pot p) (w p v)
      Timed.tick 1 (fun x => if x = v then val else pot x)

private theorem sweepTreePot_spec {S : Shape} (st : DfsState S.n) (ord : ℕ → Fin S.n)
    (w : Fin S.n → Fin S.n → ℤ × ℤ)
    (hord : ∀ v, ord (st.tin v) = v)
    (ht_lt : ∀ v, st.tin v < S.n)
    (hpt : ∀ v p, st.parent v = some p → st.tin p < st.tin v) :
    ∀ k ≤ S.n,
      let pot := (sweepTreePot st ord w k).val
      (∀ v, st.tin v < k →
        (st.parent v = none → pot v = (0, 0)) ∧
        (∀ p, st.parent v = some p → pot v = vecAdd (pot p) (w p v))) ∧
      (sweepTreePot st ord w k).steps = k + 1 := by
  intro k
  induction k with
  | zero => intro _; simp [sweepTreePot]
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hprev, hsteps⟩
    unfold sweepTreePot
    simp only [Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick]
    set pot := (sweepTreePot st ord w k).val
    set v := ord k
    have hv_tin : st.tin v = k := by
      have hsurj : ∃ u : Fin S.n, st.tin u = k := by
        have hinj : Function.Injective (fun u : Fin S.n => (⟨st.tin u, ht_lt u⟩ : Fin S.n)) := by
          intro a b h
          have h1 : st.tin a = st.tin b := congrArg Fin.val h
          rw [← hord a, ← hord b, h1]
        rcases Finite.surjective_of_injective hinj ⟨k, hk⟩ with ⟨u, hu⟩
        exact ⟨u, congrArg Fin.val hu⟩
      rcases hsurj with ⟨u, hu⟩
      have huv : v = u := by dsimp only [v]; rw [← hu]; exact hord u
      rw [huv, hu]
    refine ⟨fun x hx => ?_, by omega⟩
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte]
      constructor
      · intro hnone; rw [hnone]
      · intro p hp
        have hlt_p : st.tin p < k := by have := hpt v p hp; omega
        have hpv : p ≠ v := fun h => by subst h; omega
        simp only [hp, hpv, ↓reduceIte]
    · have hxt : st.tin x < k := by
        have hne : st.tin x ≠ k := fun h => hxv (by dsimp only [v]; rw [← h, hord x])
        omega
      rcases hprev x hxt with ⟨hn, hs⟩
      simp only [hxv, ↓reduceIte]
      refine ⟨hn, fun p hp => ?_⟩
      have hlt_p : st.tin p < k := lt_trans (hpt x p hp) hxt
      have hpv : p ≠ v := fun h => by subst h; omega
      simp only [hpv, ↓reduceIte]
      exact hs p hp

/-- Compute the unique spanning-tree potential `pot : Fin S.n → ℤ × ℤ` with `pot S.anchor = (0, 0)`
and `vecAdd (pot u) (w u v) = pot v` along every spanning-tree edge, in `2 * n + 2` steps. -/
@[expose] def computeTreePot {S : Shape} (st : DfsState S.n)
    (w : Fin S.n → Fin S.n → ℤ × ℤ) : Timed (Fin S.n → ℤ × ℤ) :=
  (buildTinOrderAux st (List.finRange S.n) (fun _ => S.anchor)).bind fun ord =>
    sweepTreePot st ord w S.n

/-- Exact specification of `computeTreePot`: `O(n)` steps and exact potential along every
spanning-tree edge for any antisymmetric edge-weight function `w`. -/
theorem computeTreePot_spec {S : Shape} (st : DfsState S.n) (w : Fin S.n → Fin S.n → ℤ × ℤ)
    (hanc : st.parent S.anchor = none)
    (ht_lt : ∀ v, st.tin v < S.n)
    (ht_inj : ∀ u v, st.tin u = st.tin v → u = v)
    (hpt : ∀ v p, st.parent v = some p → st.tin p < st.tin v)
    (hw_anti : ∀ u v, st.treeAdj.Adj u v → vecAdd (w u v) (w v u) = (0, 0)) :
    let pot := (computeTreePot st w).val
    pot S.anchor = (0, 0) ∧
    (∀ u v, st.treeAdj.Adj u v → vecAdd (pot u) (w u v) = pot v) ∧
    (computeTreePot st w).steps = 2 * S.n + 2 := by
  unfold computeTreePot
  simp only [Timed.val_bind, Timed.steps_bind]
  rcases buildTinOrderAux_spec st ht_inj (List.finRange S.n) (fun _ => S.anchor) with
    ⟨hord_mem, _, hord_steps⟩
  rw [List.length_finRange] at hord_steps
  have hord : ∀ v : Fin S.n,
      (buildTinOrderAux st (List.finRange S.n) (fun _ => S.anchor)).val (st.tin v) = v :=
    fun v => hord_mem v (List.mem_finRange v)
  rcases sweepTreePot_spec st _ w hord ht_lt hpt S.n (le_refl _) with ⟨hpot, hsw_steps⟩
  refine ⟨(hpot S.anchor (ht_lt S.anchor)).1 hanc, fun u v huv => ?_, by omega⟩
  rcases huv.2 with hp | hp
  · exact ((hpot v (ht_lt v)).2 u hp).symm
  · have hpu := (hpot u (ht_lt u)).2 v hp
    have hanti := hw_anti u v huv
    have ha1 := congrArg Prod.fst hanti
    have ha2 := congrArg Prod.snd hanti
    have hu1 := congrArg Prod.fst hpu
    have hu2 := congrArg Prod.snd hpu
    simp only [vecAdd_fst, vecAdd_snd] at ha1 ha2 hu1 hu2
    exact Prod.ext (by rw [vecAdd_fst]; omega) (by rw [vecAdd_snd]; omega)

end

end Papers.arxiv_2305_01015
