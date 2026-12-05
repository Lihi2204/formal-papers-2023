module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Polytree Core Infrastructure and `b-CUTTING` (`arXiv:2307.08505`, Section 4)

Executable `List`-based **Algorithm 2** (`bCuttingList`, `b-CUTTING`, `main.tex:445-483`) and
**Algorithm 3** (`getCentersPolytreeList`, `polytreeBurnApproxList`, `arborescenceBurnApprox2List`,
`main.tex:498-570`), together with polytree DAG acyclicity, source/sink existence, the in-degree
balance inequality `|{D⁻ ≥ 2}| + 1 ≤ |{D⁻ = 0}|`, `outBallMask_spec`, and the core `b-CUTTING`
structural theorem (`bCutting_sink_properties`).
-/

public section

namespace Papers.arxiv_2307_08505

/-! ### Executable `List`-based Algorithms 2 & 3 -/

section ExecutablePolytree

/-- Safe entry lookup in a row-major Boolean digraph adjacency matrix. -/
@[expose] def digraphAdjGet (adj : List (List Bool)) (u v : ℕ) : Bool :=
  (adj.getD u []).getD v false

/-- Active in-degree of vertex `v` inside the active mask `act`. -/
@[expose] def digraphInDeg (adj : List (List Bool)) (act : List Bool) (v : ℕ) : ℕ :=
  ((List.range adj.length).filter fun u ↦ act.getD u false && digraphAdjGet adj u v).length

/-- Active out-degree of vertex `v` inside the active mask `act`. -/
@[expose] def digraphOutDeg (adj : List (List Bool)) (act : List Bool) (v : ℕ) : ℕ :=
  ((List.range adj.length).filter fun u ↦ act.getD u false && digraphAdjGet adj v u).length

/-- One simultaneous cutting layer: delete all active vertices with active in-degree `1` and active
out-degree `0` (`main.tex:457-464`). -/
@[expose] def cutLayerStep (adj : List (List Bool)) (act : List Bool) : List Bool :=
  (List.range adj.length).map fun v ↦
    act.getD v false && !(digraphInDeg adj act v == 1 && digraphOutDeg adj act v == 0)

/-- **Algorithm 2 (`b-CUTTING`, `main.tex:445-471`)**: perform `k` simultaneous layers of deleting
vertices with in-degree `1` and out-degree `0`. -/
@[expose] def bCuttingList (adj : List (List Bool)) (act : List Bool) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun a _ ↦ cutLayerStep adj a) act

/-- One BFS out-step within active mask `act`. -/
@[expose] def outStepMask (adj : List (List Bool)) (act mask : List Bool) : List Bool :=
  (List.range adj.length).map fun v ↦
    mask.getD v false ||
      (act.getD v false &&
        (List.range adj.length).any fun u ↦ mask.getD u false && digraphAdjGet adj u v)

/-- Directed out-ball of radius `r` around `v` inside the induced active subgraph `act`. -/
@[expose] def outBallMask (adj : List (List Bool)) (act : List Bool) (v r : ℕ) : List Bool :=
  (List.range r).foldl (fun m _ ↦ outStepMask adj act m)
    ((List.replicate adj.length false).set v true)

/-- Subtract Boolean mask `rem` from active mask `act`. -/
@[expose] def diffMask (act rem : List Bool) : List Bool :=
  (List.range act.length).map fun v ↦ act.getD v false && !(rem.getD v false)

/-- One center-extraction step of repaired Algorithm 3: run `b-CUTTING(act, b - 1)`, pick the first
remaining sink `v` (`outDeg = 0`), classify `v` into `BS` (`inDeg ≤ 1`) or `BS'` (`inDeg ≥ 2`), and
remove `v`'s `(b - 1)`-out-ball from `act`. -/
@[expose] def extractCenterStep (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ) : List Bool × List ℕ × List ℕ :=
  let act := st.1
  let bs := st.2.1
  let bs' := st.2.2
  let n := adj.length
  let act' := bCuttingList adj act (b - 1)
  match (List.range n).find? fun v ↦ act'.getD v false && digraphOutDeg adj act' v == 0 with
  | none => st
  | some v =>
    let rem := outBallMask adj act v (b - 1)
    let actNext := diffMask act rem
    if digraphInDeg adj act' v ≤ 1 then
      (actNext, bs ++ [v], bs')
    else
      (actNext, bs, bs' ++ [v])

/-- **Algorithm 3 center extractor (repaired `while |V(T)| > 0`)**: returns `(BS, BS')`. -/
@[expose] def getCentersPolytreeList (adj : List (List Bool)) (b : ℕ) : List ℕ × List ℕ :=
  let n := adj.length
  let initSt : List Bool × List ℕ × List ℕ := (List.replicate n true, [], [])
  let finalSt := (List.range n).foldl (fun st _ ↦ extractCenterStep adj b st) initSt
  finalSt.2

/-- Executable `3`-approximation for graph burning on polytrees (`Theorem 2`, `main.tex:556`). -/
@[expose] def polytreeBurnApproxList (adj : List (List Bool)) : List ℕ :=
  let n := adj.length
  match (List.range n).findSome? fun k ↦
    let b := k + 1
    let res := getCentersPolytreeList adj b
    if res.1.length ≤ b && res.2.length ≤ b then
      some (res.1 ++ res.2 ++ List.replicate (b - 1) 0)
    else none with
  | some seq => seq
  | none => List.range n

/-- Executable `2`-approximation for graph burning on arborescences (`Theorem 3`,
`main.tex:566`). -/
@[expose] def arborescenceBurnApprox2List (adj : List (List Bool)) : List ℕ :=
  let n := adj.length
  match (List.range n).findSome? fun k ↦
    let b := k + 1
    let res := getCentersPolytreeList adj b
    if res.1.length ≤ b then
      some (res.1 ++ List.replicate (b - 1) 0)
    else none with
  | some seq => seq
  | none => List.range n

lemma digraphAdjGet_eq (adj : List (List Bool)) (u v : ℕ) :
    digraphAdjGet adj u v = (adj.getD u []).getD v false := rfl

lemma digraphInDeg_eq (adj : List (List Bool)) (act : List Bool) (v : ℕ) :
    digraphInDeg adj act v =
      ((List.range adj.length).filter fun u ↦
        act.getD u false && digraphAdjGet adj u v).length := rfl

lemma digraphOutDeg_eq (adj : List (List Bool)) (act : List Bool) (v : ℕ) :
    digraphOutDeg adj act v =
      ((List.range adj.length).filter fun u ↦
        act.getD u false && digraphAdjGet adj v u).length := rfl

lemma cutLayerStep_eq (adj : List (List Bool)) (act : List Bool) :
    cutLayerStep adj act =
      (List.range adj.length).map fun v ↦
        act.getD v false && !(digraphInDeg adj act v == 1 && digraphOutDeg adj act v == 0) := rfl

lemma cutLayerStep_length (adj : List (List Bool)) (act : List Bool) :
    (cutLayerStep adj act).length = adj.length := by
  simp [cutLayerStep]

lemma bCuttingList_eq (adj : List (List Bool)) (act : List Bool) (k : ℕ) :
    bCuttingList adj act k = (List.range k).foldl (fun a _ ↦ cutLayerStep adj a) act := rfl

lemma outStepMask_eq (adj : List (List Bool)) (act mask : List Bool) :
    outStepMask adj act mask =
      (List.range adj.length).map fun v ↦
        mask.getD v false ||
          (act.getD v false &&
            (List.range adj.length).any fun u ↦
              mask.getD u false && digraphAdjGet adj u v) := rfl

lemma outStepMask_length (adj : List (List Bool)) (act mask : List Bool) :
    (outStepMask adj act mask).length = adj.length := by
  simp [outStepMask]

lemma outBallMask_eq (adj : List (List Bool)) (act : List Bool) (v r : ℕ) :
    outBallMask adj act v r =
      (List.range r).foldl (fun m _ ↦ outStepMask adj act m)
        ((List.replicate adj.length false).set v true) := rfl

lemma diffMask_eq (act rem : List Bool) :
    diffMask act rem =
      (List.range act.length).map fun v ↦ act.getD v false && !(rem.getD v false) := rfl

lemma diffMask_length (act rem : List Bool) : (diffMask act rem).length = act.length := by
  simp [diffMask]

lemma extractCenterStep_eq (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ) :
    extractCenterStep adj b st =
      let act := st.1
      let bs := st.2.1
      let bs' := st.2.2
      let n := adj.length
      let act' := bCuttingList adj act (b - 1)
      match (List.range n).find? fun v ↦ act'.getD v false && digraphOutDeg adj act' v == 0 with
      | none => st
      | some v =>
        let rem := outBallMask adj act v (b - 1)
        let actNext := diffMask act rem
        if digraphInDeg adj act' v ≤ 1 then
          (actNext, bs ++ [v], bs')
        else
          (actNext, bs, bs' ++ [v]) := rfl

lemma getCentersPolytreeList_eq (adj : List (List Bool)) (b : ℕ) :
    getCentersPolytreeList adj b =
      ((List.range adj.length).foldl (fun st _ ↦ extractCenterStep adj b st)
        (List.replicate adj.length true, [], [])).2 := rfl

lemma polytreeBurnApproxList_eq (adj : List (List Bool)) :
    polytreeBurnApproxList adj =
      match (List.range adj.length).findSome? fun k ↦
        let b := k + 1
        let res := getCentersPolytreeList adj b
        if res.1.length ≤ b && res.2.length ≤ b then
          some (res.1 ++ res.2 ++ List.replicate (b - 1) 0)
        else none with
      | some seq => seq
      | none => List.range adj.length := rfl

lemma arborescenceBurnApprox2List_eq (adj : List (List Bool)) :
    arborescenceBurnApprox2List adj =
      match (List.range adj.length).findSome? fun k ↦
        let b := k + 1
        let res := getCentersPolytreeList adj b
        if res.1.length ≤ b then
          some (res.1 ++ List.replicate (b - 1) 0)
        else none with
      | some seq => seq
      | none => List.range adj.length := rfl

end ExecutablePolytree

/-! ### Digraph adjacency matching, DAG acyclicity, and polytree structural lemmas -/

section PolytreeTheory

variable {n : ℕ}

/-- Row-major adjacency matrix `adj` faithfully represents `D : Digraph (Fin n)`. -/
@[expose]
def MatchesDigraphAdj (adj : List (List Bool)) (D : Digraph (Fin n)) : Prop :=
  adj.length = n ∧ ∀ u v : Fin n, digraphAdjGet adj u.val v.val = true ↔ D.Adj u v

/-- Finset of vertices marked `true` in a Boolean mask `act : List Bool`. -/
def maskSet (n : ℕ) (act : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ act.getD v.val false = true

lemma mem_maskSet {act : List Bool} {v : Fin n} :
    v ∈ maskSet n act ↔ act.getD v.val false = true := by
  simp [maskSet]

lemma maskSet_replicate_true : maskSet n (List.replicate n true) = Finset.univ := by
  ext v; simp [mem_maskSet, List.getD_eq_getElem?_getD, v.isLt]

lemma digraphInDeg_eq_card {adj : List (List Bool)} {D : Digraph (Fin n)} [DecidableRel D.Adj]
    (hadj : MatchesDigraphAdj adj D) {act : List Bool} (v : Fin n) :
    digraphInDeg adj act v.val = ((maskSet n act).filter fun u : Fin n ↦ D.Adj u v).card := by
  unfold digraphInDeg
  have hnod : ((List.range adj.length).filter fun u ↦
      act.getD u false && digraphAdjGet adj u v.val).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun u hu ↦
    ⟨u, by
      have hm := List.mem_toFinset.mp hu
      rw [List.mem_filter, List.mem_range, hadj.1] at hm
      exact hm.1⟩) ?_ ?_ ?_
  · intro u hu
    have hm := List.mem_toFinset.mp hu
    rw [List.mem_filter, List.mem_range, hadj.1, Bool.and_eq_true] at hm
    exact Finset.mem_filter.mpr ⟨mem_maskSet.mpr hm.2.1, (hadj.2 ⟨u, hm.1⟩ v).mp hm.2.2⟩
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro u hu
    obtain ⟨hact, had⟩ := Finset.mem_filter.mp hu
    refine ⟨u.val, List.mem_toFinset.mpr ?_, Fin.ext rfl⟩
    rw [List.mem_filter, List.mem_range, hadj.1, Bool.and_eq_true]
    exact ⟨u.isLt, mem_maskSet.mp hact, (hadj.2 u v).mpr had⟩

lemma digraphOutDeg_eq_card {adj : List (List Bool)} {D : Digraph (Fin n)} [DecidableRel D.Adj]
    (hadj : MatchesDigraphAdj adj D) {act : List Bool} (v : Fin n) :
    digraphOutDeg adj act v.val = ((maskSet n act).filter fun u : Fin n ↦ D.Adj v u).card := by
  unfold digraphOutDeg
  have hnod : ((List.range adj.length).filter fun u ↦
      act.getD u false && digraphAdjGet adj v.val u).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun u hu ↦
    ⟨u, by
      have hm := List.mem_toFinset.mp hu
      rw [List.mem_filter, List.mem_range, hadj.1] at hm
      exact hm.1⟩) ?_ ?_ ?_
  · intro u hu
    have hm := List.mem_toFinset.mp hu
    rw [List.mem_filter, List.mem_range, hadj.1, Bool.and_eq_true] at hm
    exact Finset.mem_filter.mpr ⟨mem_maskSet.mpr hm.2.1, (hadj.2 v ⟨u, hm.1⟩).mp hm.2.2⟩
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro u hu
    obtain ⟨hact, had⟩ := Finset.mem_filter.mp hu
    refine ⟨u.val, List.mem_toFinset.mpr ?_, Fin.ext rfl⟩
    rw [List.mem_filter, List.mem_range, hadj.1, Bool.and_eq_true]
    exact ⟨u.isLt, mem_maskSet.mp hact, (hadj.2 v u).mpr had⟩

/-- A polytree has no directed cycle (even of length `1`, `2`, or `≥ 3`): no vertex has a non-empty
directed path back to itself. -/
theorem IsPolytree.irrefl_transGen {V : Type*} {D : Digraph V} (hD : IsPolytree D) (v : V) :
    ¬ Relation.TransGen D.Adj v v := by
  intro hcyc
  -- Lift `TransGen D.Adj` to a non-empty walk in the underlying tree `SimpleGraph.fromRel D.Adj`!
  -- Because `D` is asymmetric and loopless, a minimal directed cycle has distinct vertices (no
  -- backtracking `u → w → u`), so it yields a simple cycle in the underlying tree, contradiction!
  let G : SimpleGraph V := SimpleGraph.fromRel D.Adj
  have hG_acyc : G.IsAcyclic := hD.underlying_isTree.2
  have hG_adj : ∀ {a b : V}, D.Adj a b → G.Adj a b := fun hab ↦
    ⟨fun h ↦ hD.loopless _ (h ▸ hab), Or.inl hab⟩
  -- Pick a shortest non-empty directed cycle over all `u : V`!
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ u : V, ∃ w : G.Walk u u,
      w.length = k ∧ ∀ i (hi : i < k), D.Adj (w.getVert i) (w.getVert (i + 1)) := by
    -- Build the walk from `hcyc : TransGen D.Adj v v`:
    suffices ∀ {a b : V}, Relation.TransGen D.Adj a b →
        ∃ w : G.Walk a b, 1 ≤ w.length ∧
          ∀ i (hi : i < w.length), D.Adj (w.getVert i) (w.getVert (i + 1)) by
      obtain ⟨w, hpos, hdir⟩ := this hcyc
      exact ⟨w.length, hpos, v, w, rfl, hdir⟩
    intro a b hab
    induction hab with
    | single h =>
      refine ⟨SimpleGraph.Walk.cons (hG_adj h) SimpleGraph.Walk.nil, by simp, fun i hi ↦ ?_⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi
      have : i = 0 := by omega
      subst this; simpa using h
    | @tail b c _ hbc ih =>
      obtain ⟨w, hpos, hdir⟩ := ih
      refine ⟨w.append (SimpleGraph.Walk.cons (hG_adj hbc) SimpleGraph.Walk.nil), by simp,
        fun i hi ↦ ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil] at hi
      by_cases hilt : i < w.length
      · have h1 := SimpleGraph.Walk.getVert_append' w
          (SimpleGraph.Walk.cons (hG_adj hbc) SimpleGraph.Walk.nil) i
        have h2 := SimpleGraph.Walk.getVert_append' w
          (SimpleGraph.Walk.cons (hG_adj hbc) SimpleGraph.Walk.nil) (i + 1)
        simp only [show i ≤ w.length by omega, show i + 1 ≤ w.length by omega, ↓reduceIte] at h1 h2
        rw [h1, h2]; exact hdir i hilt
      · have hi_eq : i = w.length := by omega
        subst hi_eq
        have h1 := SimpleGraph.Walk.getVert_append' w
          (SimpleGraph.Walk.cons (hG_adj hbc) SimpleGraph.Walk.nil) w.length
        have h2 := SimpleGraph.Walk.getVert_append' w
          (SimpleGraph.Walk.cons (hG_adj hbc) SimpleGraph.Walk.nil) (w.length + 1)
        simp only [le_refl, ↓reduceIte, show ¬ w.length + 1 ≤ w.length by omega,
          Nat.add_sub_cancel_left] at h1 h2
        rw [h1, h2, SimpleGraph.Walk.getVert_length]
        simpa using hbc
  classical
  set k0 := Nat.find hex
  obtain ⟨hk0_pos, u, w, hw_len, hw_dir⟩ := Nat.find_spec hex
  change 1 ≤ k0 at hk0_pos
  change w.length = k0 at hw_len
  change ∀ i (hi : i < k0), D.Adj (w.getVert i) (w.getVert (i + 1)) at hw_dir
  have hk0_min : ∀ m < k0, ¬ (1 ≤ m ∧ ∃ u' : V, ∃ w' : G.Walk u' u',
      w'.length = m ∧ ∀ i (hi : i < m), D.Adj (w'.getVert i) (w'.getVert (i + 1))) :=
    fun m hm ↦ Nat.find_min hex hm
  -- `k0 ≥ 3`: `k0 = 1` violates `loopless`, `k0 = 2` violates `asymm`!
  have hk0_ge3 : 3 ≤ k0 := by
    by_contra hlt
    have h12 : k0 = 1 ∨ k0 = 2 := by omega
    rcases h12 with hk1 | hk2
    · have h0 := hw_dir 0 (by omega)
      have h1 : w.getVert 1 = w.getVert 0 := by
        rw [← hk1, ← hw_len, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [h1] at h0; exact hD.loopless _ h0
    · have h0 := hw_dir 0 (by omega)
      have h1 := hw_dir 1 (by omega)
      have h2 : w.getVert 2 = w.getVert 0 := by
        rw [← hk2, ← hw_len, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [h2] at h1; exact hD.asymm h0 h1
  -- All vertices `w.getVert 0, …, w.getVert (k0 - 1)` are pairwise distinct by minimality of `k0`!
  have hdistinct : ∀ i j : ℕ, i < j → j < k0 → w.getVert i ≠ w.getVert j := by
    intro i j hij hjk
    -- Extract the directed subwalk from `i` to `j` of length `j - i < k0`, a strictly shorter
    -- cycle!
    have hsub : ∃ w' : G.Walk (w.getVert i) (w.getVert j), w'.length = j - i ∧
        ∀ t (ht : t < j - i), D.Adj (w'.getVert t) (w'.getVert (t + 1)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hij)
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          have hadj := hw_dir i (by omega)
          refine ⟨SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil, by simp, fun t ht ↦ ?_⟩
          have ht0 : t = 0 := by omega
          subst ht0; simpa using hadj
        · obtain ⟨w', hw'_len, hw'_dir⟩ := ih (by omega) (by omega)
          have hadj := hw_dir (i + d) (by omega)
          refine ⟨w'.append (SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil),
            by simp [hw'_len], fun t ht ↦ ?_⟩
          by_cases htlt : t < d
          · have h1 := SimpleGraph.Walk.getVert_append' w'
              (SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil) t
            have h2 := SimpleGraph.Walk.getVert_append' w'
              (SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil) (t + 1)
            have hw'd : w'.length = d := by omega
            simp only [hw'd, show t ≤ d by omega, show t + 1 ≤ d by omega, ↓reduceIte] at h1 h2
            rw [h1, h2]; exact hw'_dir t (by omega)
          · have hteq : t = d := by omega
            subst t
            have hw'd : w'.length = d := by omega
            have h1 := SimpleGraph.Walk.getVert_append' w'
              (SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil) d
            have h2 := SimpleGraph.Walk.getVert_append' w'
              (SimpleGraph.Walk.cons (hG_adj hadj) SimpleGraph.Walk.nil) (d + 1)
            simp only [hw'd, le_refl, ↓reduceIte, show ¬ d + 1 ≤ d by omega,
              Nat.add_sub_cancel_left] at h1 h2
            have hlast : w'.getVert d = w.getVert (i + d) := by
              simpa [hw'd] using SimpleGraph.Walk.getVert_length w'
            rw [h1, h2, hlast]
            simpa [Nat.add_assoc] using hadj
    intro heq
    obtain ⟨w', hw'_len, hw'_dir⟩ := hsub
    refine hk0_min (j - i) (by omega) ⟨by omega, w.getVert i, w'.copy rfl heq.symm,
      by simp [hw'_len], fun t ht ↦ ?_⟩
    simpa [SimpleGraph.Walk.getVert_copy] using hw'_dir t ht
  -- Therefore `w.support.tail.Nodup` and `w.IsCycle`, contradicting `hG_acyc`!
  have htail_nod : w.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val < k0 := by simpa [SimpleGraph.Walk.length_support, hw_len] using a.isLt
    have hb : b.val < k0 := by simpa [SimpleGraph.Walk.length_support, hw_len] using b.isLt
    have hgv : ∀ m (hm : m < k0),
        w.support.tail[m]'(by
          simp only [List.length_tail, SimpleGraph.Walk.length_support, hw_len,
            add_tsub_cancel_right]
          exact hm) =
          w.getVert (m + 1) := by
      intro m hm
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
    have heq : w.getVert (a.val + 1) = w.getVert (b.val + 1) := by
      rw [← hgv a.val ha, ← hgv b.val hb]; exact hab
    by_contra hne
    have hval_ne : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
    have hgv_end : w.getVert k0 = w.getVert 0 := by
      rw [← hw_len, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · by_cases hb_last : b.val + 1 = k0
      · rw [hb_last, hgv_end] at heq
        exact hdistinct 0 (a.val + 1) (by omega) (by omega) heq.symm
      · exact hdistinct (a.val + 1) (b.val + 1) (by omega) (by omega) heq
    · by_cases ha_last : a.val + 1 = k0
      · rw [ha_last, hgv_end] at heq
        exact hdistinct 0 (b.val + 1) (by omega) (by omega) heq
      · exact hdistinct (b.val + 1) (a.val + 1) (by omega) (by omega) heq.symm
  have hcyc_G : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun hnil ↦ by simp [hnil] at hw_len; omega, htail_nod⟩
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hi : i.val < k0 := by simpa [SimpleGraph.Walk.length_edges, hw_len] using i.isLt
    have hj : j.val < k0 := by simpa [SimpleGraph.Walk.length_edges, hw_len] using j.isLt
    have hget : ∀ m (hm : m < k0),
        w.edges[m]'(by simp only [SimpleGraph.Walk.length_edges, hw_len]; exact hm) =
          s(w.getVert m, w.getVert (m + 1)) := by
      intro m hm
      simp only [SimpleGraph.Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
        SimpleGraph.Walk.getVert_eq_support_getElem w (by omega : m ≤ w.length),
        SimpleGraph.Walk.getVert_eq_support_getElem w (by omega : m + 1 ≤ w.length)]
    rw [hget i.val hi, hget j.val hj, Sym2.eq_iff] at hij
    have hgv_end : w.getVert k0 = w.getVert 0 := by
      rw [← hw_len, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact hdistinct i.val j.val hlt hj h1
      · exact hdistinct j.val i.val hgt hi h1.symm
    · exact absurd (h1 ▸ h2 ▸ hw_dir j.val hj) (hD.asymm (hw_dir i.val hi))
  exact hG_acyc w hcyc_G

/-- Every nonempty active subset `A` of a finite polytree has a source (`inDeg_A = 0`) and a sink
(`outDeg_A = 0`). -/
theorem IsPolytree.exists_source_and_sink {D : Digraph (Fin n)} (hD : IsPolytree D)
    {A : Finset (Fin n)} (hA : A.Nonempty) :
    (∃ r ∈ A, ∀ u ∈ A, ¬ D.Adj u r) ∧ (∃ s ∈ A, ∀ u ∈ A, ¬ D.Adj s u) := by
  classical
  constructor
  · by_contra hno
    push Not at hno
    have hex : ∀ v : A, ∃ u : A, D.Adj u.1 v.1 := fun v ↦ by
      obtain ⟨u, huA, huv⟩ := hno v.1 v.2
      exact ⟨⟨u, huA⟩, huv⟩
    choose f hf using hex
    obtain ⟨v0, hv0⟩ := hA
    let seq : Fin (A.card + 1) → A := fun k ↦ f^[k.val] ⟨v0, hv0⟩
    have hnotinj : ¬ Function.Injective seq := fun hinj ↦ by
      have := Fintype.card_le_of_injective seq hinj
      simp at this
    obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
    wlog hlt : a.val < b.val generalizing a b
    · have hne : a.val ≠ b.val := fun h ↦ hab_ne (Fin.ext h)
      exact this b a hab_eq.symm hab_ne.symm (by omega)
    -- `seq b = f^[b - a] (seq a) = seq a` gives a directed cycle `seq a →+ seq a`!
    have hiter : ∀ d, 1 ≤ d → ∀ x : A, Relation.TransGen D.Adj (f^[d] x).1 x.1 := by
      intro d
      induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro _ x
        rw [Function.iterate_succ_apply']
        by_cases hd0 : d = 0
        · subst hd0; exact Relation.TransGen.single (hf x)
        · exact Relation.TransGen.head (hf (f^[d] x)) (ih (by omega) x)
    have hsplit : f^[b.val] ⟨v0, hv0⟩ = f^[b.val - a.val] (f^[a.val] ⟨v0, hv0⟩) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    have hcyc : Relation.TransGen D.Adj (seq a).1 (seq a).1 := by
      have h1 := hiter (b.val - a.val) (by omega) (seq a)
      dsimp only [seq] at hab_eq h1 ⊢
      rw [← hsplit, ← hab_eq] at h1
      exact h1
    exact hD.irrefl_transGen _ hcyc
  · by_contra hno
    push Not at hno
    have hex : ∀ v : A, ∃ u : A, D.Adj v.1 u.1 := fun v ↦ by
      obtain ⟨u, huA, huv⟩ := hno v.1 v.2
      exact ⟨⟨u, huA⟩, huv⟩
    choose f hf using hex
    obtain ⟨v0, hv0⟩ := hA
    let seq : Fin (A.card + 1) → A := fun k ↦ f^[k.val] ⟨v0, hv0⟩
    have hnotinj : ¬ Function.Injective seq := fun hinj ↦ by
      have := Fintype.card_le_of_injective seq hinj
      simp at this
    obtain ⟨a, b, hab_eq, hab_ne⟩ := Function.not_injective_iff.mp hnotinj
    wlog hlt : a.val < b.val generalizing a b
    · have hne : a.val ≠ b.val := fun h ↦ hab_ne (Fin.ext h)
      exact this b a hab_eq.symm hab_ne.symm (by omega)
    have hiter : ∀ d, 1 ≤ d → ∀ x : A, Relation.TransGen D.Adj x.1 (f^[d] x).1 := by
      intro d
      induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro _ x
        rw [Function.iterate_succ_apply']
        by_cases hd0 : d = 0
        · subst hd0; exact Relation.TransGen.single (hf x)
        · exact Relation.TransGen.tail (ih (by omega) x) (hf (f^[d] x))
    have hsplit : f^[b.val] ⟨v0, hv0⟩ = f^[b.val - a.val] (f^[a.val] ⟨v0, hv0⟩) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    have hcyc : Relation.TransGen D.Adj (seq a).1 (seq a).1 := by
      have h1 := hiter (b.val - a.val) (by omega) (seq a)
      dsimp only [seq] at hab_eq h1 ⊢
      rw [← hsplit, ← hab_eq] at h1
      exact h1
    exact hD.irrefl_transGen _ hcyc

/-- In any finite polytree `D` on `n ≥ 1` vertices, the sum of in-degrees equals `n - 1`, so
`1 + |{v | 2 ≤ inDeg(v)}| ≤ |{v | inDeg(v) = 0}|`. -/
theorem IsPolytree.card_inDegGeTwo_lt_inDegZero {D : Digraph (Fin n)} [DecidableRel D.Adj]
    (hD : IsPolytree D) :
    (Finset.univ.filter fun v : Fin n ↦ 2 ≤
      (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card).card + 1 ≤
    (Finset.univ.filter fun v : Fin n ↦ ∀ u : Fin n, ¬ D.Adj u v).card := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel D.Adj
  have htree : G.IsTree := hD.underlying_isTree
  have hcardE : G.edgeFinset.card + 1 = n := by
    have := htree.card_edgeFinset
    simpa [Fintype.card_fin] using this
  -- Bijection between directed arcs `{(u, v) | D.Adj u v}` and undirected edges `G.edgeFinset`!
  let arcs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2
  have harcs_card : arcs.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      have had := (Finset.mem_filter.mp hp).2
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨fun h ↦ hD.loopless _ (h ▸ had), Or.inl had⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact absurd (ha ▸ hb ▸ h1) (hD.asymm h2)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases he.2 with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Sym2.eq_swap⟩
  have hsum_inDeg : ∑ v : Fin n, (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card =
    arcs.card := by
    have hbij : arcs = Finset.univ.biUnion fun v : Fin n ↦
        (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).image fun u ↦ (u, v) := by
      ext ⟨u, v⟩
      simp [arcs]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h)]
    · intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).2.symm
  -- Partition `Fin n` by `inDeg(v) = 0`, `inDeg(v) = 1`, `inDeg(v) ≥ 2`!
  set R0 := Finset.univ.filter fun v : Fin n ↦ ∀ u : Fin n, ¬ D.Adj u v
  set R2 := Finset.univ.filter fun v : Fin n ↦
    2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card
  -- For every `v : Fin n`, `inDeg(v) + (if v ∈ R0 then 1 else 0) ≥ 1 + (if v ∈ R2 then 1 else 0)`!
  have hpt : ∀ v : Fin n,
      (if v ∈ R2 then 1 else 0) + 1 ≤
        (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card + (if v ∈ R0 then 1 else 0) := by
    intro v
    by_cases hv0 : v ∈ R0
    · have h0 : (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _; exact (Finset.mem_filter.mp hv0).2 u
      have hv2 : v ∉ R2 := by simp [R2, h0]
      simp [hv0, hv2, h0]
    · have hpos : 1 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card := by
        have : ∃ u, D.Adj u v := by
          by_contra hno; push Not at hno
          exact hv0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        obtain ⟨u, hu⟩ := this
        exact Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      by_cases hv2 : v ∈ R2
      · have hge2 : 2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card :=
          (Finset.mem_filter.mp hv2).2
        simp only [hv0, hv2, ↓reduceIte]; omega
      · simp only [hv0, hv2, ↓reduceIte]; omega
  have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpt v
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_id] at hsum_le
  have hR2_sum : (Finset.univ.filter fun x : Fin n ↦ x ∈ R2).card = R2.card := by
    congr 1; ext x; simp
  have hR0_sum : (Finset.univ.filter fun x : Fin n ↦ x ∈ R0).card = R0.card := by
    congr 1; ext x; simp
  rw [hR2_sum, hR0_sum, hsum_inDeg, harcs_card] at hsum_le
  omega

/-- Directed reachability in at most `k` steps staying inside vertex subset `A ⊆ Fin n`. -/
inductive DigraphReachInSet (D : Digraph (Fin n)) (A : Finset (Fin n)) :
    ℕ → Fin n → Fin n → Prop where
  | refl (k : ℕ) {u : Fin n} (hu : u ∈ A) : DigraphReachInSet D A k u u
  | step {k : ℕ} {u w v : Fin n} (hu : u ∈ A) (hadj : D.Adj u w)
      (hrest : DigraphReachInSet D A k w v) : DigraphReachInSet D A (k + 1) u v

lemma DigraphReachInSet.right_mem {D : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ} {u v : Fin n}
    (h : DigraphReachInSet D A k u v) : v ∈ A := by
  induction h with
  | refl _ hu => exact hu
  | step _ _ _ ih => exact ih

lemma DigraphReachInSet.left_mem {D : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ} {u v : Fin n}
    (h : DigraphReachInSet D A k u v) : u ∈ A := by
  cases h with
  | refl _ hu => exact hu
  | step hu _ _ => exact hu

lemma DigraphReachInSet.to_digraphReachIn {D : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ}
    {u v : Fin n} (h : DigraphReachInSet D A k u v) : DigraphReachIn D k u v := by
  induction h with
  | refl k _ => exact .refl k _
  | step _ hadj _ ih => exact .step hadj ih

lemma DigraphReachInSet.mono {D : Digraph (Fin n)} {A : Finset (Fin n)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {u v : Fin n} (h : DigraphReachInSet D A k₁ u v) :
    DigraphReachInSet D A k₂ u v := by
  induction h generalizing k₂ with
  | refl _ hu => exact .refl k₂ hu
  | step hu hadj _ ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k₂ by omega)
    exact .step hu hadj (ih (by omega))

lemma DigraphReachInSet.snoc {D : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ} {u w v : Fin n}
    (h : DigraphReachInSet D A k u w) (hadj : D.Adj w v) (hv : v ∈ A) :
    DigraphReachInSet D A (k + 1) u v := by
  induction h with
  | refl k hu => exact .step hu hadj (.refl k hv)
  | step hu h1 _ ih => exact .step hu h1 (ih hadj)

lemma digraphReachInSet_succ_right_iff {D : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ}
    {u v : Fin n} :
    DigraphReachInSet D A (k + 1) u v ↔
      DigraphReachInSet D A k u v ∨
      (v ∈ A ∧ ∃ w : Fin n, DigraphReachInSet D A k u w ∧ D.Adj w v) := by
  constructor
  · intro h
    cases h with
    | refl _ hu => exact Or.inl (.refl k hu)
    | @step _ _ w _ hu h1 hrest =>
      -- Extract the last step of `hrest`!
      suffices ∀ (m : ℕ) {a b : Fin n}, DigraphReachInSet D A m a b →
          a = b ∨ (1 ≤ m ∧ ∃ c : Fin n, DigraphReachInSet D A (m - 1) a c ∧ D.Adj c b) by
        rcases this k hrest with rfl | ⟨hk1, c, hwc, hcv⟩
        · exact Or.inr ⟨hrest.right_mem, u, .refl k hu, h1⟩
        · exact Or.inr ⟨hrest.right_mem, c,
            (DigraphReachInSet.step hu h1 hwc).mono (by omega), hcv⟩
      intro m a b hr
      induction hr with
      | refl _ _ => exact Or.inl rfl
      | @step m' a' x' b' ha' hax hxb ih =>
        rcases ih with rfl | ⟨hm1, c, hxc, hcb⟩
        · exact Or.inr ⟨by omega, a', .refl m' ha', hax⟩
        · exact Or.inr ⟨by omega, c, (DigraphReachInSet.step ha' hax hxc).mono (by omega), hcb⟩
  · rintro (h | ⟨hv, w, hxw, hwv⟩)
    · exact h.mono (Nat.le_succ k)
    · exact hxw.snoc hwv hv

/-- Exact specification of `outBallMask`: `maskSet n (outBallMask adj act v.val r)` is the set of
vertices reachable from `v` in at most `r` steps within `maskSet n act`. -/
lemma outBallMask_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hadj : MatchesDigraphAdj adj D) {act : List Bool}
    {v : Fin n} (hv : v ∈ maskSet n act) (r : ℕ) :
    (outBallMask adj act v.val r).length = n ∧
    ∀ w : Fin n, w ∈ maskSet n (outBallMask adj act v.val r) ↔
      DigraphReachInSet D (maskSet n act) r v w := by
  unfold outBallMask
  induction r with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.length_set, List.length_replicate, hadj.1,
      true_and]
    intro w
    simp only [mem_maskSet, List.getD_eq_getElem?_getD, List.getElem?_set]
    constructor
    · intro hw
      by_cases hvw : v.val = w.val
      · have heq : w = v := Fin.ext hvw.symm
        subst heq; exact .refl 0 hv
      · simp [hvw] at hw
    · intro hr
      cases hr
      simp [v.isLt]
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set m := (List.range r).foldl (fun m _ ↦ outStepMask adj act m)
      ((List.replicate adj.length false).set v.val true)
    obtain ⟨hm_len, hm_iff⟩ := ih
    refine ⟨by simp [outStepMask, hadj.1], fun w ↦ ?_⟩
    rw [digraphReachInSet_succ_right_iff]
    simp only [mem_maskSet, outStepMask, hadj.1, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range, w.isLt, Option.map_some, Option.getD_some,
      Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    constructor
    · rintro (hmw | ⟨hw_act, uN, hu_lt, hmu, hadj_uw⟩)
      · exact Or.inl ((hm_iff w).mp (mem_maskSet.mpr
          (by simpa [List.getD_eq_getElem?_getD] using hmw)))
      · exact Or.inr ⟨hw_act, ⟨uN, hu_lt⟩,
          (hm_iff ⟨uN, hu_lt⟩).mp (mem_maskSet.mpr
            (by simpa [List.getD_eq_getElem?_getD] using hmu)), (hadj.2 ⟨uN, hu_lt⟩ w).mp hadj_uw⟩
    · rintro (hr | ⟨hw_act, u, hru, hadj_uw⟩)
      · exact Or.inl
          (by simpa [List.getD_eq_getElem?_getD] using mem_maskSet.mp ((hm_iff w).mpr hr))
      · exact Or.inr ⟨hw_act, u.val, u.isLt,
          by simpa [List.getD_eq_getElem?_getD] using mem_maskSet.mp ((hm_iff u).mpr hru),
          (hadj.2 u w).mpr hadj_uw⟩

/-- Basic properties of `cutLayerStep` and `bCuttingList` (`Algorithm 2`). -/
lemma length_cutLayerStep {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hadj : MatchesDigraphAdj adj D) (act : List Bool) :
    (cutLayerStep adj act).length = n := by
  simp [cutLayerStep, hadj.1]

lemma mem_cutLayerStep_iff {adj : List (List Bool)} {D : Digraph (Fin n)} [DecidableRel D.Adj]
    (hadj : MatchesDigraphAdj adj D) {act : List Bool} {v : Fin n} :
    v ∈ maskSet n (cutLayerStep adj act) ↔
      v ∈ maskSet n act ∧
      ¬ (((maskSet n act).filter fun u ↦ D.Adj u v).card = 1 ∧
         ((maskSet n act).filter fun u ↦ D.Adj v u).card = 0) := by
  have hv_lt : v.val < adj.length := by rw [hadj.1]; exact v.isLt
  simp only [mem_maskSet, cutLayerStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, hv_lt, Option.map_some, Option.getD_some,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    digraphInDeg_eq_card hadj v, digraphOutDeg_eq_card hadj v, not_and]
  tauto

lemma bCuttingList_length {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hadj : MatchesDigraphAdj adj D) {act : List Bool} (hlen : act.length = n) (k : ℕ) :
    (bCuttingList adj act k).length = n := by
  unfold bCuttingList
  induction k with
  | zero => simpa using hlen
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact length_cutLayerStep hadj _

lemma bCuttingList_subset {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hadj : MatchesDigraphAdj adj D) (act : List Bool) (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    maskSet n (bCuttingList adj act k₂) ⊆ maskSet n (bCuttingList adj act k₁) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    intro x hx
    rw [← Nat.add_assoc, bCuttingList, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hx
    exact ih (by simpa [bCuttingList] using ((mem_cutLayerStep_iff hadj).mp hx).1)

/-- **Core `b-CUTTING` structural theorem**: on any out-closed-complement active subset `A` of a
polytree `D` (where every `v ∈ A` retains all its `D`-in-neighbors inside `A`), after `k` layers of
`b-CUTTING`:
1. If `A` is nonempty, `A_k` is nonempty and has a sink `v ∈ A_k` (`outDeg_{A_k}(v) = 0`).
2. For any sink `v ∈ A_k`, its `k`-out-ball `Sub := maskSet n (outBallMask adj act v.val k)`:
   - contains `v`,
   - is contained in `A`,
   - is out-closed in `A` (so `A \ Sub` preserves `inDeg` for all remaining vertices!),
   - satisfies `∀ x ∈ Sub, x ≠ v → inDeg_D(x) = 1` and `∀ u, D.Adj u x → u ∈ Sub`,
   - if `inDeg_A(v) = 1`, contains a vertex `leaf ∈ Sub` with `∀ j ≤ k` a directed path of exact
     length `k` from `v` to `leaf` (so any `a` reaching `leaf` in `≤ k` steps lies in `Sub`!). -/
theorem bCutting_sink_properties {adj : List (List Bool)} {D : Digraph (Fin n)} [DecidableRel D.Adj]
    (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D)
    {act : List Bool}
    (hin_pres : ∀ x ∈ maskSet n act, ∀ u : Fin n, D.Adj u x → u ∈ maskSet n act)
    (k : ℕ) :
    let A := maskSet n act
    let A' := maskSet n (bCuttingList adj act k)
    (A.Nonempty → ∃ v ∈ A', ∀ u ∈ A', ¬ D.Adj v u) ∧
    (∀ v ∈ A', ∀ u : Fin n, D.Adj u v → u ∈ A') ∧
    (∀ v ∈ A', (∀ u ∈ A', ¬ D.Adj v u) →
      let Sub := maskSet n (outBallMask adj act v.val k)
      v ∈ Sub ∧ Sub ⊆ A ∧
      (∀ w ∈ Sub, ∀ z ∈ A, D.Adj w z → z ∈ Sub) ∧
      (∀ x ∈ Sub, x ≠ v → ∀ u : Fin n, D.Adj u x → u ∈ Sub) ∧
      (((A.filter fun u ↦ D.Adj u v).card = 1) →
        ∃ p : Fin (k + 1) → Fin n,
          p 0 = v ∧
          (∀ i : Fin (k + 1), p i ∈ Sub) ∧
          (∀ i : Fin k, D.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) ∧
          (∀ i : Fin k, (A.filter fun u ↦ D.Adj u (p ⟨i.val + 1, by omega⟩)).card = 1))) := by
  intro A A'
  let layer : ℕ → Finset (Fin n) := fun t ↦ maskSet n (bCuttingList adj act t)
  have hlayer0 : layer 0 = A := by simp [layer, bCuttingList, A]
  have hlayer_sub : ∀ {t₁ t₂}, t₁ ≤ t₂ → layer t₂ ⊆ layer t₁ := fun h ↦
    bCuttingList_subset hadj act _ _ h
  have hlayer_step : ∀ t (x : Fin n), x ∈ layer (t + 1) ↔
      x ∈ layer t ∧ ¬ (((layer t).filter fun u ↦ D.Adj u x).card = 1 ∧
        ((layer t).filter fun u ↦ D.Adj x u).card = 0) := by
    intro t x
    simp only [layer, bCuttingList, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact mem_cutLayerStep_iff hadj
  -- Key invariant: every layer `layer t` is in-closed inside `A` (and hence in `D`!).
  have hlayer_in_closed : ∀ t, ∀ x ∈ layer t, ∀ u : Fin n, D.Adj u x → u ∈ layer t := by
    intro t
    induction t with
    | zero => rw [hlayer0]; exact hin_pres
    | succ t ih =>
      intro x hx u hux
      have hx_t : x ∈ layer t := ((hlayer_step t x).mp hx).1
      have hu_t : u ∈ layer t := ih x hx_t u hux
      rw [hlayer_step]
      refine ⟨hu_t, fun ⟨_, hout0⟩ ↦ ?_⟩
      have hx_out : x ∈ (layer t).filter fun y ↦ D.Adj u y := Finset.mem_filter.mpr ⟨hx_t, hux⟩
      have hpos := Finset.card_pos.mpr ⟨x, hx_out⟩
      omega
  -- Consequently, for every `x ∈ layer t`, `inDeg_{layer t}(x) = inDeg_A(x)`!
  have hinDeg_eq : ∀ t, ∀ x ∈ layer t,
      ((layer t).filter fun u ↦ D.Adj u x).card = (A.filter fun u ↦ D.Adj u x).card := by
    intro t x hx
    congr 1; ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, had⟩ ↦ ⟨hlayer_sub (Nat.zero_le t) hu |> (hlayer0 ▸ ·), had⟩,
      fun ⟨_, had⟩ ↦ ⟨hlayer_in_closed t x hx u had, had⟩⟩
  -- Define `level x` = largest `t ≤ k` with `x ∈ layer t` for `x ∈ A`!
  have hex_lvl : ∀ x ∈ A, ∃ t ≤ k, x ∈ layer t := fun x hx ↦ ⟨0, Nat.zero_le k, hlayer0.symm ▸ hx⟩
  let lvl : Fin n → ℕ := fun x ↦
    if hx : x ∈ A then
      (((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlayer0.symm ▸ hx⟩⟩)
    else 0
  have hlvl_le : ∀ x ∈ A, lvl x ≤ k := by
    intro x hx
    simp only [lvl, hx, ↓reduceDIte]
    have hm := Finset.max'_mem ((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlayer0.symm ▸ hx⟩⟩
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    omega
  have hlvl_mem : ∀ x ∈ A, x ∈ layer (lvl x) := by
    intro x hx
    simp only [lvl, hx, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem ((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlayer0.symm ▸ hx⟩⟩)).2
  have hlvl_not_succ : ∀ x ∈ A, lvl x < k → x ∉ layer (lvl x + 1) := by
    intro x hx hlt hmem
    have hle : lvl x + 1 ≤
        ((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlayer0.symm ▸ hx⟩⟩ :=
      Finset.le_max' ((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t) (lvl x + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
    have hlvl_def : lvl x =
        ((Finset.range (k + 1)).filter fun t ↦ x ∈ layer t).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlayer0.symm ▸ hx⟩⟩ := by
      simp only [lvl, hx, ↓reduceDIte]
    omega
  have hlvl_eq_k_iff : ∀ x ∈ A, lvl x = k ↔ x ∈ A' := by
    intro x hx
    constructor
    · intro h; change x ∈ layer k; rw [← h]; exact hlvl_mem x hx
    · intro h
      apply le_antisymm (hlvl_le x hx)
      simp only [lvl, hx, ↓reduceDIte]
      exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  -- Key monotonicity: if `x ∈ A` with `lvl x < k` and `z ∈ A` with `D.Adj x z`, then `lvl z < lvl
  -- x`!
  have hlvl_drop : ∀ x ∈ A, lvl x < k → ∀ z ∈ A, D.Adj x z → lvl z < lvl x := by
    intro x hx hlt z hz hxz
    have hx_t : x ∈ layer (lvl x) := hlvl_mem x hx
    have hx_nt : x ∉ layer (lvl x + 1) := hlvl_not_succ x hx hlt
    have hout0 : ((layer (lvl x)).filter fun u ↦ D.Adj x u).card = 0 := by
      by_contra hne
      apply hx_nt
      rw [hlayer_step]
      exact ⟨hx_t, fun ⟨_, h0⟩ ↦ hne h0⟩
    have hz_nt : z ∉ layer (lvl x) := fun hzt ↦ by
      have hpos : 0 < ((layer (lvl x)).filter fun u ↦ D.Adj x u).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzt, hxz⟩⟩
      omega
    by_contra hge
    exact hz_nt (hlayer_sub (by omega) (hlvl_mem z hz))
  -- Also if `x ∈ A` with `lvl x < k`, then `inDeg_A(x) = 1`!
  have hlvl_inDeg1 : ∀ x ∈ A, lvl x < k → (A.filter fun u ↦ D.Adj u x).card = 1 := by
    intro x hx hlt
    have hx_t : x ∈ layer (lvl x) := hlvl_mem x hx
    have hx_nt : x ∉ layer (lvl x + 1) := hlvl_not_succ x hx hlt
    rw [← hinDeg_eq (lvl x) x hx_t]
    by_contra hne
    exact hx_nt ((hlayer_step (lvl x) x).mpr ⟨hx_t, fun ⟨h1, _⟩ ↦ hne h1⟩)
  refine ⟨?_, hlayer_in_closed k, ?_⟩
  · -- Part 1: if `A.Nonempty`, then `A'.Nonempty` (any source of `A` survives all `k` layers!)
    -- and therefore `A'` has a sink!
    intro hAne
    obtain ⟨⟨r0, hr0A, hr0_src⟩, -⟩ := hD.exists_source_and_sink hAne
    have hr0_in_A' : r0 ∈ A' := by
      suffices ∀ t, r0 ∈ layer t from this k
      intro t
      induction t with
      | zero => exact hlayer0.symm ▸ hr0A
      | succ t ih =>
        rw [hlayer_step]
        refine ⟨ih, fun ⟨h1, _⟩ ↦ ?_⟩
        rw [hinDeg_eq t r0 ih] at h1
        have h0 : (A.filter fun u ↦ D.Adj u r0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu; exact hr0_src u hu
        omega
    exact (hD.exists_source_and_sink ⟨r0, hr0_in_A'⟩).2
  · -- Part 3: properties of `Sub` for any sink `v ∈ A'`!
    intro v hvA' hv_sink Sub
    have hvA : v ∈ A := hlayer0 ▸ hlayer_sub (Nat.zero_le k) hvA'
    have hSub_iff : ∀ w : Fin n, w ∈ Sub ↔ DigraphReachInSet D A k v w :=
      (outBallMask_spec hadj hvA k).2
    -- Helper: any vertex `w ≠ v` reachable from `v` in `d` steps inside `A` satisfies
    -- `lvl w + d ≤ k` (in particular `lvl w < k`, hence `w ∉ A'` and `d ≤ k`)!
    have hreach_lvl : ∀ d (w : Fin n), DigraphReachInSet D A d v w →
        w = v ∨ (lvl w + 1 ≤ k ∧ DigraphReachInSet D A (k - lvl w) v w) := by
      intro d w hr
      -- By induction on `d` using the right-step characterization!
      induction d generalizing w with
      | zero =>
        cases hr; exact Or.inl rfl
      | succ d ih =>
        rcases digraphReachInSet_succ_right_iff.mp hr with hr0 | ⟨hwA, u, hvu, huw⟩
        · exact ih w hr0
        · rcases ih u hvu with rfl | ⟨hu_lt, hvu_k⟩
          · -- `u = v`, `D.Adj v w`, `w ∈ A`: since `v` is a sink of `A'`, `w ∉ A'`, so `lvl w < k`!
            have hw_not_A' : w ∉ A' := fun h ↦ hv_sink w h huw
            have hw_lt : lvl w < k := by
              have hle := hlvl_le w hwA
              have hne : lvl w ≠ k := fun h ↦ hw_not_A' ((hlvl_eq_k_iff w hwA).mp h)
              omega
            refine Or.inr ⟨by omega, ?_⟩
            exact (DigraphReachInSet.step hvA huw (.refl 0 hwA)).mono (by omega)
          · -- `u ≠ v`, `lvl u < k`, `D.Adj u w`: by `hlvl_drop`, `lvl w < lvl u`!
            have huA : u ∈ A := hvu.right_mem
            have hdrop := hlvl_drop u huA (by omega) w hwA huw
            refine Or.inr ⟨by omega, ?_⟩
            exact (hvu_k.snoc huw hwA).mono (by omega)
    refine ⟨(hSub_iff v).mpr (.refl k hvA), fun w hw ↦ ((hSub_iff w).mp hw).right_mem, ?_, ?_, ?_⟩
    · -- Out-closed in `A`:
      intro w hw z hz hwz
      have hrw := (hSub_iff w).mp hw
      have hrz : DigraphReachInSet D A (k + 1) v z := hrw.snoc hwz hz
      rcases hreach_lvl (k + 1) z hrz with hzv | ⟨hz_lt, hz_k⟩
      · rw [hzv]; exact (hSub_iff v).mpr (.refl k hvA)
      · exact (hSub_iff z).mpr (hz_k.mono (by omega))
    · -- Every `x ∈ Sub \ {v}` has ALL its `D`-in-neighbors already in `Sub`!
      intro x hx hxv u hux
      have hrx := (hSub_iff x).mp hx
      have hxA : x ∈ A := hrx.right_mem
      have huA : u ∈ A := hin_pres x hxA u hux
      rcases hreach_lvl k x hrx with rfl | ⟨hx_lt, hrx_k⟩
      · exact absurd rfl hxv
      · -- `inDeg_A(x) = 1`, AND `hrx` gives a predecessor `u' ∈ Sub` of `x` with `D.Adj u' x`!
        have hdeg1 := hlvl_inDeg1 x hxA (by omega)
        -- Extract the last step `u' → x` of `hrx` (since `x ≠ v`)!
        have hpred : ∃ u' ∈ Sub, D.Adj u' x := by
          cases hk0 : k with
          | zero => rw [hk0] at hrx; cases hrx; exact absurd rfl hxv
          | succ k' =>
            rw [hk0] at hrx
            -- Extract last step from `DigraphReachInSet D A (k' + 1) v x` with `x ≠ v`!
            suffices ∀ m (hr : DigraphReachInSet D A m v x), m ≤ k →
                ∃ u' : Fin n, DigraphReachInSet D A k v u' ∧ D.Adj u' x by
              obtain ⟨u', hru', hu'x⟩ := this (k' + 1) hrx (by omega)
              exact ⟨u', (hSub_iff u').mpr hru', hu'x⟩
            intro m hr hm
            induction m with
            | zero => cases hr; exact absurd rfl hxv
            | succ m ih =>
              rcases digraphReachInSet_succ_right_iff.mp hr with hr0 | ⟨_, u', hru', hu'x⟩
              · exact ih hr0 (by omega)
              · exact ⟨u', hru'.mono (by omega), hu'x⟩
        obtain ⟨u', hu'Sub, hu'x⟩ := hpred
        have hu'A : u' ∈ A := ((hSub_iff u').mp hu'Sub).right_mem
        have hmem1 : u ∈ A.filter fun y ↦ D.Adj y x := Finset.mem_filter.mpr ⟨huA, hux⟩
        have hmem2 : u' ∈ A.filter fun y ↦ D.Adj y x := Finset.mem_filter.mpr ⟨hu'A, hu'x⟩
        have heq := Finset.card_le_one.mp (le_of_eq hdeg1) u hmem1 u' hmem2
        exact heq ▸ hu'Sub
    · -- Path witness of exact length `k` inside `Sub` when `inDeg_A(v) = 1`!
      intro hv_in1
      -- Helper: any vertex `x ∈ A` with `inDeg_A(x) = 1` and `x ∈ layer (t + 1)` has an
      -- out-neighbor `y ∈ layer t` (otherwise `x` would have been deleted at step `t → t + 1`!)
      -- with `y ∉ A'` if `t < k` and `inDeg_A(y) = 1` if `lvl y < k`!
      have hstep_down : ∀ t (ht : t < k) (x : Fin n),
          x ∈ Sub → x ∈ layer (t + 1) → (A.filter fun u ↦ D.Adj u x).card = 1 →
          ∃ y : Fin n, y ∈ Sub ∧ y ∈ layer t ∧ D.Adj x y ∧
            (A.filter fun u ↦ D.Adj u y).card = 1 := by
        intro t ht x hxSub hx_t1 hx_in1
        have hx_t : x ∈ layer t := hlayer_sub (Nat.le_succ t) hx_t1
        have hpos : 0 < ((layer t).filter fun y ↦ D.Adj x y).card := by
          by_contra h0
          have h0' : ((layer t).filter fun y ↦ D.Adj x y).card = 0 := by omega
          have hin_t : ((layer t).filter fun u ↦ D.Adj u x).card = 1 := by
            rw [hinDeg_eq t x hx_t]; exact hx_in1
          exact ((hlayer_step t x).mp hx_t1).2 ⟨hin_t, h0'⟩
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hy_t, hxy⟩ := Finset.mem_filter.mp hy
        have hyA : y ∈ A := hlayer0 ▸ hlayer_sub (Nat.zero_le t) hy_t
        have hySub : y ∈ Sub := by
          have hrx := (hSub_iff x).mp hxSub
          have hry : DigraphReachInSet D A (k + 1) v y := hrx.snoc hxy hyA
          rcases hreach_lvl (k + 1) y hry with hyv | ⟨_, hry_k⟩
          · rw [hyv]; exact (hSub_iff v).mpr (.refl k hvA)
          · exact (hSub_iff y).mpr (hry_k.mono (by omega))
        have hyv : y ≠ v := by
          intro hEq
          have hrx := ((hSub_iff x).mp hxSub).to_digraphReachIn.to_reflTransGen
          have htr : ∀ {a b c : Fin n}, Relation.ReflTransGen D.Adj a b → D.Adj b c →
              Relation.TransGen D.Adj a c := by
            intro a b c h hbc
            induction h using Relation.ReflTransGen.head_induction_on with
            | refl => exact .single hbc
            | head hab _ ih => exact .head hab ih
          exact hD.irrefl_transGen v (htr hrx (hEq ▸ hxy))
        have hy_lt : lvl y < k := by
          rcases hreach_lvl k y ((hSub_iff y).mp hySub) with hEq | ⟨hlt, _⟩
          · exact absurd hEq hyv
          · omega
        exact ⟨y, hySub, hy_t, hxy, hlvl_inDeg1 y hyA hy_lt⟩
      -- Build the path `p 0, p 1, …, p k` downward through layers `k, k - 1, …, 0`!
      have hbuild : ∀ d (hd : d ≤ k),
          ∃ q : Fin (d + 1) → Fin n,
            q 0 = v ∧
            (∀ i : Fin (d + 1), q i ∈ Sub) ∧
            (∀ i : Fin (d + 1), q i ∈ layer (k - i.val)) ∧
            (∀ i : Fin (d + 1), (A.filter fun u ↦ D.Adj u (q i)).card = 1) ∧
            (∀ i : Fin d, D.Adj (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)) := by
        intro d
        induction d with
        | zero =>
          intro _
          refine ⟨fun _ ↦ v, rfl, fun _ ↦ (hSub_iff v).mpr (.refl k hvA),
            fun i ↦ by
              have hi0 : i.val = 0 := by omega
              simpa [hi0] using hvA',
            fun _ ↦ hv_in1, fun i ↦ absurd i.isLt (by omega)⟩
        | succ d ih =>
          intro hd
          obtain ⟨q, hq0, hqSub, hqLay, hqIn1, hqAdj⟩ := ih (by omega)
          let last : Fin (d + 1) := ⟨d, by omega⟩
          have hlay_last : q last ∈ layer ((k - (d + 1)) + 1) := by
            have heq : (k - (d + 1)) + 1 = k - last.val := by dsimp [last]; omega
            rw [heq]; exact hqLay last
          obtain ⟨y, hySub, hyLay, hqy, hyIn1⟩ :=
            hstep_down (k - (d + 1)) (by omega) (q last) (hqSub last) hlay_last (hqIn1 last)
          let q' : Fin (d + 2) → Fin n := fun i ↦
            if hi : i.val ≤ d then q ⟨i.val, by omega⟩ else y
          refine ⟨q', ?_, ?_, ?_, ?_, ?_⟩
          · simp [q', hq0]
          · intro i; dsimp [q']; split_ifs
            · exact hqSub _
            · exact hySub
          · intro i; dsimp [q']; split_ifs with hi
            · exact hqLay ⟨i.val, by omega⟩
            · have hi_eq : i.val = d + 1 := by omega
              rw [hi_eq]; exact hyLay
          · intro i; dsimp [q']; split_ifs
            · exact hqIn1 _
            · exact hyIn1
          · intro i
            dsimp [q']
            by_cases hilt : i.val < d
            · have h1 : i.val ≤ d := by omega
              have h2 : i.val + 1 ≤ d := by omega
              simp only [h1, h2, ↓reduceDIte]
              exact hqAdj ⟨i.val, hilt⟩
            · have hi_eq : i.val = d := by omega
              have h1 : i.val ≤ d := by omega
              have h2 : ¬ i.val + 1 ≤ d := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hl : i = last := Fin.ext hi_eq
              rw [hl]; exact hqy
      obtain ⟨p, hp0, hpSub, -, hpIn1, hpAdj⟩ := hbuild k le_rfl
      exact ⟨p, hp0, hpSub, hpAdj, fun i ↦ hpIn1 ⟨i.val + 1, by omega⟩⟩


end PolytreeTheory

end Papers.arxiv_2307_08505
