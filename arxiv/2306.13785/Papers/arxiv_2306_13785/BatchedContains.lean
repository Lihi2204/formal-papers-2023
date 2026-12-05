module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.InterpolationIndex
public import Papers.arxiv_2306_13785.MergeRank
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel-Batched `Contains` and Adaptive Batch Locator (Section 4)

This module formalizes Section 4 (`main.tex:458-579`) and the `Exists`-aware modification from
Section 6 (`main.tex:637-642`) of Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation
Search Tree* (`arXiv:2306.13785`):

- `batchLocateTimed`: adaptive parallel locator that uses `pfor` + `expScanTimed` when
  `|keys| < |Rep|` (matching `main.tex:540-549`) and `prank` when `|Rep| ≤ |keys|` (matching
  `main.tex:497-538`), achieving BOTH sequential-matching work `O(∑ (nodeCost + 1))` and
  `O(log^2(|Rep| + |keys| + 2))` span across all batch sizes.
- `containsBatchedTimed`: recursive `BatchedTraverse` honoring logical `Exists` flags and
  skipping empty child subtrees via `splitRunsTimed`, proving:
  - exact membership correctness (`containsBatchedTimed_val`) and set-intersection identity,
  - sequential-matching work (`work_containsBatchedTimed_le`: `≤ 155 * ∑ seqSearchWork`),
  - polylogarithmic span (`span_containsBatchedTimed_le`: `O((height + 1) * log^2(physSize + m))`),
  - `counterexample_unbounded_batch_span`: for fixed `n = 2` and unbounded batch size `m`, span
    grows as `Ω(log m)` and cannot be bounded solely by a function of `n`.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Adaptive Batch Locator (`pfor` + `expScanTimed` / `prank`) -/

/-- Adaptive parallel rank locator for a sorted batch `keys` inside a sorted representative array
`rep` (`main.tex:497-549`):
- when `keys.length < rep.length`, runs `pfor` of `expScanTimed` from approximate positions given
  by `approxPos` (achieving interpolation-search work and `O(log |rep| + log |keys|)` span);
- when `rep.length ≤ keys.length`, runs `prank rep keys` (achieving `O(|keys|)` work and
  `O(log^2(|rep| + |keys|))` span). -/
def batchLocateTimed {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    (rep keys : List K) : Timed (List ℕ) :=
  if keys.length < rep.length then
    Timed.pforMap keys fun x ↦ expScanTimed rep (approxPos rep x) x
  else
    prank rep keys

/-- Exactness of `batchLocateTimed`: returns `keys.map (elemRank rep)` on sorted inputs. -/
theorem batchLocateTimed_val {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    {rep keys : List K} (hrep : rep.Pairwise (· < ·)) (hkeys : keys.Pairwise (· < ·)) :
    (batchLocateTimed approxPos rep keys).val = keys.map (elemRank rep) := by
  unfold batchLocateTimed
  split_ifs
  · rw [Timed.pforMap_val]
    refine List.map_congr_left fun x _ ↦ ?_
    exact (expScanTimed_spec hrep (approxPos rep x) x).1
  · exact prank_spec hrep hkeys

private theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

private theorem length_le_sum_map_succ {α : Type*} (l : List α) (f : α → ℕ) :
    l.length ≤ (l.map fun x ↦ f x + 1).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Work bound for `batchLocateTimed` on a non-empty batch:
`≤ 90 * ∑_{x ∈ keys} (nodeCost rep x + 1)` whenever `expScanTimed` work is bounded by
`nodeCost`. -/
theorem work_batchLocateTimed_le {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    (nodeCost : List K → K → ℕ) {rep keys : List K} (hkeys_ne : keys ≠ [])
    (hcost : ∀ x ∈ keys, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x) :
    (batchLocateTimed approxPos rep keys).dag.work ≤
      90 * (keys.map fun x ↦ nodeCost rep x + 1).sum := by
  have hk_pos : 1 ≤ keys.length := List.length_pos_of_ne_nil hkeys_ne
  have hsum_ge : keys.length ≤ (keys.map fun x ↦ nodeCost rep x + 1).sum :=
    length_le_sum_map_succ keys (nodeCost rep)
  unfold batchLocateTimed
  split_ifs with hlt
  · have hp := Timed.work_pforMap_le keys (fun x ↦ expScanTimed rep (approxPos rep x) x)
    have hsm : (keys.map fun x ↦ (expScanTimed rep (approxPos rep x) x).dag.work).sum ≤
        (keys.map fun x ↦ nodeCost rep x + 1).sum :=
      sum_map_le_sum_map keys _ _ fun x hx ↦ le_trans (hcost x hx) (Nat.le_succ _)
    omega
  · have hp := work_prank_le rep keys
    omega

/-- Span bound for `batchLocateTimed`: `≤ 25 * (clog₂(|rep| + |keys| + 2) + 1)^2`. -/
theorem span_batchLocateTimed_le {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    {rep : List K} (hrep : rep.Pairwise (· < ·)) (keys : List K) :
    (batchLocateTimed approxPos rep keys).dag.span ≤
      25 * (Nat.clog 2 (rep.length + keys.length + 2) + 1) ^ 2 := by
  set L := Nat.clog 2 (rep.length + keys.length + 2)
  have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  unfold batchLocateTimed
  split_ifs with hlt
  · set B := 2 * Nat.log 2 (rep.length + 1) + 8
    have hsp := Timed.span_pforMap_le (B := B) (by omega) keys
      (fun x ↦ expScanTimed rep (approxPos rep x) x)
      (fun x _ ↦ (expScanTimed_complexity_worst hrep (approxPos rep x) x).2)
    have hlog : Nat.log 2 (rep.length + 1) ≤ L :=
      le_trans (Nat.log_mono_right (by omega)) (Nat.log_le_clog 2 _)
    have hcl : Nat.clog 2 keys.length ≤ L := Nat.clog_mono_right 2 (by omega)
    have hB : B ≤ 2 * L + 8 := by omega
    nlinarith
  · have hsp := span_prank_le rep keys
    nlinarith

/-! ### Parallel-Batched `Contains` (`BatchedTraverse`, Section 4) -/

/-- Reassembles boolean membership answers for `tagged = keys.zip ranks` from the recursive
answers `missAns` returned for the non-hit keys. -/
private def mergeHitsMisses {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K)) :
    List (K × ℕ) → List Bool → List Bool
  | [], _ => []
  | (x, r) :: tl, missAns =>
    if h : 0 < r ∧ r ≤ rest.length then
      let e := rest[r - 1]'(by omega)
      if e.1 = x then
        e.2.1 :: mergeHitsMisses rest tl missAns
      else
        match missAns with
        | [] => false :: mergeHitsMisses rest tl []
        | b :: bs => b :: mergeHitsMisses rest tl bs
    else
      match missAns with
      | [] => false :: mergeHitsMisses rest tl []
      | b :: bs => b :: mergeHitsMisses rest tl bs

/-- Hit predicate for a `(key, rank)` pair against a non-leaf node's `rest` array. -/
private def isRepHit {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K))
    (xr : K × ℕ) : Bool :=
  if h : 0 < xr.2 ∧ xr.2 ≤ rest.length then
    decide ((rest[xr.2 - 1]'(by omega)).1 = xr.1)
  else
    false

/-- Parallel-batched `ContainsBatched` (`BatchedTraverse`, Section 4, `main.tex:458-579`, with
`Exists` awareness from Section 6, `main.tex:637-642`).
Given a sorted batch `keys`, returns a list of booleans `res` with `res[i] = true` iff
`keys[i] ∈ t.liveKeys`, skipping empty child subtrees via `splitRunsTimed`. -/
def containsBatchedTimed {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    (t : IST K) (keys : List K) : Timed (List Bool) :=
  if keys.isEmpty then
    Timed.pure []
  else
    match t with
    | .leaf entries _ _ _ =>
      let ranksT := batchLocateTimed approxPos (entries.map Prod.fst) keys
      let checkT := Timed.pforMap (keys.zip ranksT.val) fun (x, r) ↦
        Timed.pure <|
          if h : 0 < r ∧ r ≤ entries.length then
            let e := entries[r - 1]'(by omega)
            decide (e.1 = x) && e.2
          else
            false
      ⟨checkT.val, .seq ranksT.dag checkT.dag⟩
    | .node first rest _ _ _ =>
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep keys
      let tagged := keys.zip ranksT.val
      let missT := filterTimed tagged (fun xr ↦ !isRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (Timed (List Bool)) :=
        runsT.val.map fun rs ↦
          containsBatchedTimed approxPos (childAt first rest rs.1) rs.2
      let parDag := ForkJoin.pforList (recList.map Timed.dag)
      let writeBackDag := ForkJoin.pfor (fun (_ : Fin keys.length) ↦ .atomic)
      let missAns := (recList.map Timed.val).flatten
      ⟨mergeHitsMisses rest tagged missAns,
        .seq ranksT.dag (.seq missT.dag (.seq runsT.dag (.seq parDag writeBackDag)))⟩
termination_by t.height
decreasing_by
  exact IST.height_child_lt (childAt_mem_children first rest _ _ _ rs.1)

private theorem containsBatchedTimed_nil {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) (t : IST K) :
    containsBatchedTimed approxPos t [] = Timed.pure [] := by
  unfold containsBatchedTimed; rfl

private theorem containsBatchedTimed_cons_leaf {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) (entries : List (K × Bool)) (s i m : ℕ)
    (khd : K) (ktl : List K) :
    containsBatchedTimed approxPos (.leaf entries s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let ranksT := batchLocateTimed approxPos (entries.map Prod.fst) ks
      let checkT := Timed.pforMap (ks.zip ranksT.val) fun (x, r) ↦
        Timed.pure <|
          if h : 0 < r ∧ r ≤ entries.length then
            let e := entries[r - 1]'(by omega)
            decide (e.1 = x) && e.2
          else
            false
      ⟨checkT.val, .seq ranksT.dag checkT.dag⟩ := by
  conv_lhs => unfold containsBatchedTimed
  rfl

private theorem containsBatchedTimed_cons_node {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) (khd : K) (ktl : List K) :
    containsBatchedTimed approxPos (.node first rest s i m) (khd :: ktl) =
      let ks := khd :: ktl
      let rep := rest.map Prod.fst
      let ranksT := batchLocateTimed approxPos rep ks
      let tagged := ks.zip ranksT.val
      let missT := filterTimed tagged (fun xr ↦ !isRepHit rest xr)
      let runsT := splitRunsTimed (missT.val.map fun xr ↦ (xr.2, xr.1))
      let recList : List (Timed (List Bool)) :=
        runsT.val.map fun rs ↦
          containsBatchedTimed approxPos (childAt first rest rs.1) rs.2
      let parDag := ForkJoin.pforList (recList.map Timed.dag)
      let writeBackDag := ForkJoin.pfor (fun (_ : Fin ks.length) ↦ .atomic)
      let missAns := (recList.map Timed.val).flatten
      ⟨mergeHitsMisses rest tagged missAns,
        .seq ranksT.dag (.seq missT.dag (.seq runsT.dag (.seq parDag writeBackDag)))⟩ := by
  conv_lhs => unfold containsBatchedTimed
  rfl

private theorem zip_map_eq {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x ↦ (x, f x) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private theorem childAt_of_pos {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    {r : ℕ} (hpos : 0 < r) (hle : r ≤ rest.length) :
    childAt first rest r = (rest[r - 1]'(by omega)).2.2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact childAt_succ_of_lt first rest (by omega)

private theorem mergeHitsMisses_spec {K : Type*} [DecidableEq K] (rest : List (K × Bool × IST K))
    (tagged : List (K × ℕ)) (f : K × ℕ → Bool) :
    mergeHitsMisses rest tagged
        ((tagged.filter fun xr ↦ !isRepHit rest xr).map f) =
      tagged.map fun xr ↦
        if h : 0 < xr.2 ∧ xr.2 ≤ rest.length then
          let e := rest[xr.2 - 1]'(by omega)
          if e.1 = xr.1 then e.2.1 else f xr
        else
          f xr := by
  induction tagged with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, r⟩
    simp only [mergeHitsMisses, List.filter_cons, List.map_cons]
    by_cases h : 0 < r ∧ r ≤ rest.length
    · have hhit : isRepHit rest (x, r) = decide ((rest[r - 1]'(by omega)).1 = x) := by
        simp [isRepHit, h.1, h.2]
      simp only [h.1, h.2, and_self, ↓reduceDIte, hhit]
      have hj : r - 1 < rest.length := by omega
      by_cases hxeq : (rest[r - 1]'hj).1 = x
      · simp only [hxeq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [hxeq, decide_false, Bool.not_false, ↓reduceIte, List.map_cons, ih]
    · have hhit : isRepHit rest (x, r) = false := by simp [isRepHit, h]
      simp only [h, ↓reduceDIte, hhit, Bool.not_false, ↓reduceIte, List.map_cons, ih]

private theorem pairwise_lt_sublist {K : Type*} [LinearOrder K] {l₁ l₂ : List K}
    (h : l₁.Sublist l₂) (h2 : l₂.Pairwise (· < ·)) : l₁.Pairwise (· < ·) :=
  h2.sublist h

private theorem flatMap_runs_sublist {α : Type*} (l : List (ℕ × α)) :
    ∀ p ∈ groupRuns l, p.2.Sublist (l.map Prod.snd) := by
  intro p hp
  have hmap : (groupRuns l).flatMap Prod.snd = l.map Prod.snd := groupRuns_flatMap l
  rw [← hmap]
  rcases List.mem_iff_append.mp hp with ⟨l₁, l₂, heq⟩
  rw [heq, List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_right _ _)

private theorem run_keys_sublist_of_miss_sublist {K : Type*} {miss : List (K × ℕ)} {ks : List K}
    (hmiss : (miss.map Prod.fst).Sublist ks) {rs : ℕ × List K}
    (hrs : rs ∈ groupRuns (miss.map fun xr ↦ (xr.2, xr.1))) : rs.2.Sublist ks := by
  have h1 := flatMap_runs_sublist (miss.map fun xr ↦ (xr.2, xr.1)) rs hrs
  have h2 : (miss.map fun xr ↦ (xr.2, xr.1)).map Prod.snd = miss.map Prod.fst := by
    rw [List.map_map]; rfl
  rw [h2] at h1
  exact h1.trans hmiss

/-- Functional correctness of `containsBatchedTimed` (`main.tex:465, 637-642`):
for any valid IST `t` and strictly sorted batch `keys`, returns `[decide (x ∈ t.liveKeys)]`. -/
theorem containsBatchedTimed_val {K : Type*} [LinearOrder K] (approxPos : List K → K → ℕ)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (containsBatchedTimed approxPos t keys).val = keys.map fun x ↦ decide (x ∈ t.liveKeys) := by
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil => rw [containsBatchedTimed_nil]; rfl
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_leaf]
      set ks := khd :: ktl
      dsimp only
      have hpw_rep : (entries.map Prod.fst).Pairwise (· < ·) := by
        simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
      rw [Timed.pforMap_val, batchLocateTimed_val approxPos hpw_rep hkeys,
        zip_map_eq ks (elemRank (entries.map Prod.fst)), List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      have hseq := seqContains_eq_decide_mem hv x
      rw [← hseq, seqContains_leaf]
      simp only [Function.comp_apply, Timed.pure_val]
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil => rw [containsBatchedTimed_nil]; rfl
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_node]
      set ks := khd :: ktl
      dsimp only
      have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
        have h1 := hv.pairwise_repKeys
        simp only [IST.repKeys_node] at h1
        exact h1
      rw [batchLocateTimed_val approxPos hpw_rep hkeys, filterTimed_val, splitRunsTimed_val]
      set rep := rest.map Prod.fst
      set tagged := ks.zip (ks.map (elemRank rep))
      set miss := tagged.filter fun xr ↦ !isRepHit rest xr
      set runs := groupRuns (miss.map fun xr ↦ (xr.2, xr.1))
      have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) :=
        zip_map_eq ks (elemRank rep)
      have hmiss_keys_sub : (miss.map Prod.fst).Sublist ks := by
        have h1 : miss.Sublist tagged := List.filter_sublist
        have h2 := h1.map Prod.fst
        have h3 : tagged.map Prod.fst = ks := by
          rw [htagged_eq, List.map_map]; exact List.map_id'' (fun _ ↦ rfl) ks
        rwa [h3] at h2
      have hrec_val :
          ((runs.map fun rs ↦
            containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).map Timed.val).flatten =
          miss.map fun xr ↦ decide (xr.1 ∈ (childAt first rest xr.2).liveKeys) := by
        rw [List.map_map, List.flatten_eq_flatMap, List.flatMap_map]
        have hcongr :
            (runs.flatMap fun rs ↦
              (containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).val) =
            runs.flatMap fun rs ↦
              rs.2.map fun x ↦ decide (x ∈ (childAt first rest rs.1).liveKeys) := by
          refine List.flatMap_congr fun rs hrs ↦ ?_
          have hsub : rs.2.Sublist ks := run_keys_sublist_of_miss_sublist hmiss_keys_sub hrs
          have hpw_sub := pairwise_lt_sublist hsub hkeys
          have hch_v := hv.child_valid (childAt_mem_children first rest s i m rs.1)
          cases hr_eq : rs.1 with
          | zero =>
            rw [hr_eq, childAt_zero] at hch_v
            rw [childAt_zero]
            exact ihf hch_v hpw_sub
          | succ j =>
            rw [hr_eq, childAt_succ] at hch_v
            rw [childAt_succ]
            split_ifs at hch_v ⊢ with hj
            · exact ihr (rest[j]'hj) (List.getElem_mem hj) hch_v hpw_sub
            · exact ihf hch_v hpw_sub
        change runs.flatMap (fun rs ↦
            (containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).val) = _
        rw [hcongr]
        have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
        have h1 : (runs.flatMap fun rs ↦
            rs.2.map fun x ↦ decide (x ∈ (childAt first rest rs.1).liveKeys)) =
            (runs.flatMap fun rs ↦ rs.2.map fun x ↦ (rs.1, x)).map
              fun rx ↦ decide (rx.2 ∈ (childAt first rest rx.1).liveKeys) := by
          rw [List.map_flatMap]
          refine List.flatMap_congr fun rs _ ↦ ?_
          rw [List.map_map]; rfl
        rw [h1, hfm, List.map_map]; rfl
      change mergeHitsMisses rest tagged
          (((runs.map fun rs ↦
            containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).map Timed.val).flatten) =
        ks.map fun x ↦ decide (x ∈ (IST.node first rest s i m).liveKeys)
      rw [hrec_val, mergeHitsMisses_spec, htagged_eq, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      have hseq := seqContains_eq_decide_mem hv x
      rw [← hseq, seqContains_node]
      dsimp only [Function.comp_apply, rep]
      by_cases h : 0 < elemRank (rest.map Prod.fst) x ∧
          elemRank (rest.map Prod.fst) x ≤ rest.length
      · simp only [h.1, h.2, and_self, ↓reduceDIte]
        have hj : elemRank (rest.map Prod.fst) x - 1 < rest.length := by omega
        by_cases hxeq : (rest[elemRank (rest.map Prod.fst) x - 1]'hj).1 = x
        · simp only [hxeq, ↓reduceIte]
        · simp only [hxeq, ↓reduceIte]
          rw [childAt_of_pos first rest h.1 h.2]
          rw [seqContains_eq_decide_mem (hv.child_valid (by
            simp only [IST.children_node, List.mem_cons, List.mem_map]
            exact Or.inr ⟨rest[elemRank (rest.map Prod.fst) x - 1]'hj, List.getElem_mem hj, rfl⟩))]
      · simp only [h, ↓reduceDIte]
        have hr_le : elemRank (rest.map Prod.fst) x ≤ rest.length := by
          have := elemRank_le_length (rest.map Prod.fst) x; simpa using this
        have hr0 : elemRank (rest.map Prod.fst) x = 0 := by omega
        rw [hr0, childAt_zero]
        rw [seqContains_eq_decide_mem (hv.child_valid (by simp))]

/-- Set-intersection specification of `containsBatchedTimed` (`main.tex:151-155`). -/
theorem containsBatchedTimed_filter_eq_inter {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) {t : IST K} (hv : IsValidIST t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (((keys.zip (containsBatchedTimed approxPos t keys).val).filter Prod.snd).map
      Prod.fst).toFinset = t.liveSet ∩ keys.toFinset := by
  rw [containsBatchedTimed_val approxPos hv hkeys]
  have hdec : (keys.map fun x ↦ decide (x ∈ t.liveKeys)) =
      keys.map fun x ↦ decide (x ∈ t.liveSet) :=
    List.map_congr_left fun x _ ↦ by simp [IST.mem_liveSet]
  rw [hdec]
  exact batchedSetStep_contains_filter_eq_inter t.liveSet keys

/-! ### Sequential-Matching Work Bound (`main.tex:832`) -/

private theorem seqSearchWork_node_eq {K : Type*} [LinearOrder K]
    (nodeCost : List K → K → ℕ) (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) (x : K) :
    seqSearchWork nodeCost (.node first rest s i m) x =
      nodeCost (rest.map Prod.fst) x + 1 +
        if isRepHit rest (x, elemRank (rest.map Prod.fst) x) then 0
        else seqSearchWork nodeCost (childAt first rest (elemRank (rest.map Prod.fst) x)) x := by
  rw [seqSearchWork_node]
  have hr_le : elemRank (rest.map Prod.fst) x ≤ rest.length := by
    have := elemRank_le_length (rest.map Prod.fst) x; simpa using this
  by_cases h : 0 < elemRank (rest.map Prod.fst) x ∧ elemRank (rest.map Prod.fst) x ≤ rest.length
  · have hhit : isRepHit rest (x, elemRank (rest.map Prod.fst) x) =
        decide ((rest[elemRank (rest.map Prod.fst) x - 1]'(by omega)).1 = x) := by
      simp [isRepHit, h.1, h.2]
    rw [hhit]
    simp only [h.1, h.2, and_self, ↓reduceDIte]
    have hj : elemRank (rest.map Prod.fst) x - 1 < rest.length := by omega
    by_cases hxeq : (rest[elemRank (rest.map Prod.fst) x - 1]'hj).1 = x
    · simp only [hxeq, decide_true, ↓reduceIte]
    · simp only [hxeq, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [childAt_of_pos first rest h.1 h.2]
  · have hhit : isRepHit rest (x, elemRank (rest.map Prod.fst) x) = false := by
      simp [isRepHit, h]
    rw [hhit]
    simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    have hr0 : elemRank (rest.map Prod.fst) x = 0 := by omega
    rw [hr0, childAt_zero]

private theorem sum_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    (l.map fun x ↦ if p x then 0 else f x).sum =
      ((l.filter fun x ↦ !p x).map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp [ih]

/-- Work bound for `containsBatchedTimed` on non-empty batches:
`work ≤ 155 * ∑_{x ∈ keys} seqSearchWork nodeCost t x` — matching sequential search work up to
an absolute constant factor for any per-node search cost bounding `expScanTimed`
(`main.tex:832`). -/
theorem work_containsBatchedTimed_le_nonempty {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·))
    (hne : keys ≠ []) :
    (containsBatchedTimed approxPos t keys).dag.work ≤
      155 * (keys.map (seqSearchWork nodeCost t)).sum := by
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil => exact absurd rfl hne
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_leaf]
      set ks := khd :: ktl
      have hks_ne : ks ≠ [] := List.cons_ne_nil _ _
      simp only [ForkJoin.work_seq]
      have hloc := work_batchLocateTimed_le approxPos nodeCost hks_ne
        (fun x _ ↦ hcost (entries.map Prod.fst) x)
      have hchk := Timed.work_pforMap_le
        (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val)
        (fun xr ↦ Timed.pure (if h : 0 < xr.2 ∧ xr.2 ≤ entries.length then
          decide ((entries[xr.2 - 1]'(by omega)).1 = xr.1) && (entries[xr.2 - 1]'(by omega)).2
          else false))
      have hsum_chk :
          ((ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val).map fun xr ↦
            (Timed.pure (if h : 0 < xr.2 ∧ xr.2 ≤ entries.length then
              decide ((entries[xr.2 - 1]'(by omega)).1 = xr.1) && (entries[xr.2 - 1]'(by omega)).2
              else false)).dag.work).sum =
          (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val).length := by
        simp [Timed.pure_dag]
      have hzip_le : (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val).length ≤
          ks.length := by simp [List.length_zip]
      have hseq_eq : (ks.map (seqSearchWork nodeCost (.leaf entries s i m))).sum =
          (ks.map fun x ↦ nodeCost (entries.map Prod.fst) x + 1).sum := by
        congr 1; refine List.map_congr_left fun x _ ↦ seqSearchWork_leaf ..
      have hsum_ge := length_le_sum_map_succ ks (nodeCost (entries.map Prod.fst))
      have hk_pos : 1 ≤ ks.length := Nat.succ_pos _
      rw [hseq_eq]
      omega
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil => exact absurd rfl hne
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_node]
      set ks := khd :: ktl
      have hks_ne : ks ≠ [] := List.cons_ne_nil _ _
      have hk_pos : 1 ≤ ks.length := Nat.succ_pos _
      simp only [ForkJoin.work_seq]
      have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
        have h1 := hv.pairwise_repKeys
        simp only [IST.repKeys_node] at h1
        exact h1
      set rep := rest.map Prod.fst
      have hloc_val := batchLocateTimed_val approxPos hpw_rep hkeys
      have hloc_w := work_batchLocateTimed_le approxPos nodeCost hks_ne
        (fun x _ ↦ hcost rep x)
      set tagged := ks.zip (batchLocateTimed approxPos rep ks).val
      have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) := by
        rw [show tagged = ks.zip (ks.map (elemRank rep)) by rw [← hloc_val]]
        exact zip_map_eq ks (elemRank rep)
      have htagged_len : tagged.length = ks.length := by rw [htagged_eq, List.length_map]
      set miss := tagged.filter fun xr ↦ !isRepHit rest xr
      have hmiss_le : miss.length ≤ ks.length := by
        rw [← htagged_len]; exact List.length_filter_le _ _
      have hfilt_w := work_filterTimed_le tagged (fun xr ↦ !isRepHit rest xr)
      have hsplit_w := work_splitRunsTimed_le
        ((filterTimed tagged (fun xr ↦ !isRepHit rest xr)).val.map fun xr ↦ (xr.2, xr.1))
      rw [filterTimed_val, List.length_map] at hsplit_w
      set runs := (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).val
      have hruns_eq : runs = groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := splitRunsTimed_val _
      have hruns_len : runs.length ≤ miss.length := by
        rw [hruns_eq]
        simpa [List.length_map] using groupRuns_length_le (miss.map fun xr ↦ (xr.2, xr.1))
      have hwb := ForkJoin.work_pfor_le (fun (_ : Fin ks.length) ↦ ForkJoin.atomic)
      simp only [ForkJoin.work_atomic, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hwb
      have hpfor := ForkJoin.work_pforList_le
        ((runs.map fun rs ↦
          containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).map Timed.dag)
      simp only [List.length_map] at hpfor
      have hmiss_keys_sub : (miss.map Prod.fst).Sublist ks := by
        have h1 : miss.Sublist tagged := List.filter_sublist
        have h2 := h1.map Prod.fst
        have h3 : tagged.map Prod.fst = ks := by
          rw [htagged_eq, List.map_map]; exact List.map_id'' (fun _ ↦ rfl) ks
        rwa [h3] at h2
      -- Bound the sum of recursive works over all non-empty child runs!
      have hrec_sum :
          (((runs.map fun rs ↦
            containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).map Timed.dag).map
              ForkJoin.work).sum ≤
          155 * (miss.map fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
        rw [List.map_map, List.map_map]
        have hsum_each : ∀ (l : List (ℕ × List K)), (∀ rs ∈ l, rs ∈ runs) →
            (l.map fun rs ↦
              (containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).dag.work).sum ≤
            155 * (l.map fun rs ↦
              (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons rs tl ihtl =>
            simp only [List.map_cons, List.sum_cons]
            have hrs : rs ∈ groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) :=
              hruns_eq ▸ hl rs List.mem_cons_self
            have hrs_ne : rs.2 ≠ [] := groupRuns_nonempty _ rs hrs
            have hsub : rs.2.Sublist ks := run_keys_sublist_of_miss_sublist hmiss_keys_sub hrs
            have hpw_sub := pairwise_lt_sublist hsub hkeys
            have hch_v := hv.child_valid (childAt_mem_children first rest s i m rs.1)
            have h1 : (containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).dag.work ≤
                155 * (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum := by
              cases hr_eq : rs.1 with
              | zero =>
                rw [hr_eq, childAt_zero] at hch_v
                rw [childAt_zero]
                exact ihf hch_v hpw_sub hrs_ne
              | succ j =>
                rw [hr_eq, childAt_succ] at hch_v
                rw [childAt_succ]
                split_ifs at hch_v ⊢ with hj
                · exact ihr (rest[j]'hj) (List.getElem_mem hj) hch_v hpw_sub hrs_ne
                · exact ihf hch_v hpw_sub hrs_ne
            have h2 := ihtl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
            omega
        have hstep1 := hsum_each runs (fun _ h ↦ h)
        have hstep2 :
            (runs.map fun rs ↦
              (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum =
            (miss.map fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
          have hfm := groupRuns_flatMap_tagged (miss.map fun xr ↦ (xr.2, xr.1))
          rw [← hruns_eq] at hfm
          have h1 :
              (runs.map fun rs ↦
                (rs.2.map (seqSearchWork nodeCost (childAt first rest rs.1))).sum).sum =
              ((runs.flatMap fun rs ↦ rs.2.map fun x ↦ (rs.1, x)).map
                fun rx ↦ seqSearchWork nodeCost (childAt first rest rx.1) rx.2).sum := by
            clear hfm hstep1 hsum_each
            induction runs with
            | nil => simp
            | cons rs tl ih =>
              simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                List.sum_append, List.map_map, Function.comp_def, ih]
          rw [h1, hfm, List.map_map]; rfl
        rw [← hstep2]
        exact hstep1
      -- Relate `seqSearchWork` on `ks` to local work + recursive `miss` work!
      have hseq_split :
          (ks.map (seqSearchWork nodeCost (.node first rest s i m))).sum =
          (ks.map fun x ↦ nodeCost rep x + 1).sum +
            (miss.map fun xr ↦ seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
        have h1 : (ks.map (seqSearchWork nodeCost (.node first rest s i m))).sum =
            (ks.map fun x ↦ nodeCost rep x + 1).sum +
              (tagged.map fun xr ↦ if isRepHit rest xr then 0 else
                seqSearchWork nodeCost (childAt first rest xr.2) xr.1).sum := by
          rw [htagged_eq, List.map_map]
          have haux : ∀ l : List K,
              (l.map (seqSearchWork nodeCost (.node first rest s i m))).sum =
              (l.map fun x ↦ nodeCost rep x + 1).sum +
                (l.map ((fun xr ↦ if isRepHit rest xr then 0 else
                  seqSearchWork nodeCost (childAt first rest xr.2) xr.1) ∘
                  fun x ↦ (x, elemRank rep x))).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply]
              have hnode := seqSearchWork_node_eq nodeCost first rest s i m a
              dsimp only [rep] at ih ⊢
              omega
          exact haux ks
        rw [h1, sum_filter_add_not]
      have hsum_ge := length_le_sum_map_succ ks (nodeCost rep)
      rw [hseq_split, filterTimed_val]
      have hmiss_len_eq : (tagged.filter fun xr ↦ !isRepHit rest xr).length = miss.length := rfl
      have hruns_val_eq :
          (splitRunsTimed ((tagged.filter fun xr ↦ !isRepHit rest xr).map
            fun xr ↦ (xr.2, xr.1))).val = runs := rfl
      rw [hruns_val_eq]
      omega

/-- Work bound for `containsBatchedTimed` on arbitrary sorted batches (including empty):
`work ≤ 155 * ∑_{x ∈ keys} seqSearchWork nodeCost t x + 1`. -/
theorem work_containsBatchedTimed_le {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) (nodeCost : List K → K → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    {t : IST K} (hv : IsValidIST t) {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (containsBatchedTimed approxPos t keys).dag.work ≤
      155 * (keys.map (seqSearchWork nodeCost t)).sum + 1 := by
  by_cases hne : keys = []
  · subst hne; rw [containsBatchedTimed_nil]; simp [Timed.pure_dag]
  · have h := work_containsBatchedTimed_le_nonempty approxPos nodeCost hcost hv hkeys hne
    omega

/-! ### Polylogarithmic Span Bound (`main.tex:832, 836`) and Unbounded-Batch Counterexample -/

/-- Polylogarithmic span bound for `containsBatchedTimed`:
`span ≤ (t.height + 1) * (50 * (clog₂(t.physSize + |keys| + 2) + 1)^2 + 20)`.
For height `O(log^2 n)` (or maintained `O(log n)`), this gives `O(log^4(n + m))` span, and
`O(log^4 n)` whenever `m ≤ n^d`. -/
theorem span_containsBatchedTimed_le {K : Type*} [LinearOrder K]
    (approxPos : List K → K → ℕ) {t : IST K} (hv : IsValidIST t)
    {keys : List K} (hkeys : keys.Pairwise (· < ·)) :
    (containsBatchedTimed approxPos t keys).dag.span ≤
      (t.height + 1) * (50 * (Nat.clog 2 (t.physSize + keys.length + 2) + 1) ^ 2 + 20) := by
  induction t using IST.induction generalizing keys with
  | hleaf entries s i m =>
    cases keys with
    | nil =>
      rw [containsBatchedTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic,
        IST.height_leaf]
      nlinarith
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_leaf]
      set ks := khd :: ktl
      simp only [ForkJoin.span_seq, IST.height_leaf]
      have hpw_rep : (entries.map Prod.fst).Pairwise (· < ·) := by
        simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
      have hloc := span_batchLocateTimed_le approxPos hpw_rep ks
      have hchk := Timed.span_pforMap_le (B := 1) le_rfl
        (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val)
        (fun xr ↦ Timed.pure (if h : 0 < xr.2 ∧ xr.2 ≤ entries.length then
          decide ((entries[xr.2 - 1]'(by omega)).1 = xr.1) && (entries[xr.2 - 1]'(by omega)).2
          else false))
        (fun _ _ ↦ le_rfl)
      have hzip_le : (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val).length ≤
          (IST.leaf entries s i m).physSize + ks.length + 2 := by
        simp [List.length_zip]; omega
      have hcl_z : Nat.clog 2
          (ks.zip (batchLocateTimed approxPos (entries.map Prod.fst) ks).val).length ≤
          Nat.clog 2 ((IST.leaf entries s i m).physSize + ks.length + 2) :=
        Nat.clog_mono_right 2 hzip_le
      have hrep_len : (entries.map Prod.fst).length = (IST.leaf entries s i m).physSize := by
        simp [IST.physSize_eq_length_physKeys, IST.physKeys_leaf]
      rw [hrep_len] at hloc
      set L := Nat.clog 2 ((IST.leaf entries s i m).physSize + ks.length + 2)
      have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
      nlinarith
  | hnode first rest s i m ihf ihr =>
    cases keys with
    | nil =>
      rw [containsBatchedTimed_nil]
      simp only [Timed.pure_dag, ForkJoin.span_atomic]
      have : 1 ≤ (IST.node first rest s i m).height + 1 := by omega
      nlinarith
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_node]
      set ks := khd :: ktl
      set N := (IST.node first rest s i m).physSize
      set H := (IST.node first rest s i m).height
      set L := Nat.clog 2 (N + ks.length + 2)
      set B := 50 * (L + 1) ^ 2 + 20
      have hB_def : B = 50 * (L + 1) ^ 2 + 20 := rfl
      have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by omega) _
      simp only [ForkJoin.span_seq]
      have hpw_rep : (rest.map Prod.fst).Pairwise (· < ·) := by
        have h1 := hv.pairwise_repKeys
        simp only [IST.repKeys_node] at h1
        exact h1
      set rep := rest.map Prod.fst
      have hrep_le : rep.length ≤ N := by
        have h1 := (IST.node first rest s i m).repKeys_sublist_physKeys.length_le
        simpa [rep, List.map_map, IST.physSize_eq_length_physKeys, N] using h1
      have hloc_sp := span_batchLocateTimed_le approxPos hpw_rep ks
      have hcl_loc : Nat.clog 2 (rep.length + ks.length + 2) ≤ L :=
        Nat.clog_mono_right 2 (by omega)
      have hloc_sp' : (batchLocateTimed approxPos rep ks).dag.span ≤ 25 * (L + 1) ^ 2 :=
        le_trans hloc_sp (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 2))
      set tagged := ks.zip (batchLocateTimed approxPos rep ks).val
      have htagged_le : tagged.length ≤ ks.length := by simp [tagged, List.length_zip]
      have hfilt_sp := span_filterTimed_le tagged (fun xr ↦ !isRepHit rest xr)
      have hcl_t : Nat.clog 2 tagged.length ≤ L := Nat.clog_mono_right 2 (by omega)
      set miss := (filterTimed tagged (fun xr ↦ !isRepHit rest xr)).val
      have hmiss_le : miss.length ≤ ks.length := by
        have h1 : miss.length ≤ tagged.length := by
          rw [show miss = tagged.filter (fun xr ↦ !isRepHit rest xr) from filterTimed_val _ _]
          exact List.length_filter_le _ _
        omega
      have hsplit_sp := span_splitRunsTimed_le (miss.map fun xr ↦ (xr.2, xr.1))
      rw [List.length_map] at hsplit_sp
      have hcl_m : Nat.clog 2 miss.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hwb_sp := ForkJoin.span_pfor_le_of_forall (B := 1) le_rfl
        (fun (_ : Fin ks.length) ↦ ForkJoin.atomic) (fun _ ↦ le_rfl)
      have hcl_k : Nat.clog 2 ks.length ≤ L := Nat.clog_mono_right 2 (by omega)
      set runs := (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).val
      have hruns_eq : runs = groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := splitRunsTimed_val _
      have hruns_len : runs.length ≤ miss.length := by
        rw [hruns_eq]
        simpa [List.length_map] using groupRuns_length_le (miss.map fun xr ↦ (xr.2, xr.1))
      have hcl_r : Nat.clog 2 runs.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hH_pos : 1 ≤ H := by
        have : first.height < H := IST.height_child_lt (by simp)
        omega
      have hHB_pos : 1 ≤ H * B := Nat.mul_pos hH_pos (by omega)
      have hloc_val := batchLocateTimed_val approxPos hpw_rep hkeys
      have htagged_eq : tagged = ks.map fun x ↦ (x, elemRank rep x) := by
        rw [show tagged = ks.zip (ks.map (elemRank rep)) by rw [← hloc_val]]
        exact zip_map_eq ks (elemRank rep)
      have hmiss_keys_sub : (miss.map Prod.fst).Sublist ks := by
        have h1 : miss.Sublist tagged := by
          rw [show miss = tagged.filter (fun xr ↦ !isRepHit rest xr) from filterTimed_val _ _]
          exact List.filter_sublist
        have h2 := h1.map Prod.fst
        have h3 : tagged.map Prod.fst = ks := by
          rw [htagged_eq, List.map_map]; exact List.map_id'' (fun _ ↦ rfl) ks
        rwa [h3] at h2
      have hrec_each : ∀ d ∈ ((runs.map fun rs ↦
          containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).map Timed.dag),
          d.span ≤ H * B := by
        intro d hd
        rw [List.map_map] at hd
        rcases List.mem_map.mp hd with ⟨rs, hrs, rfl⟩
        have hrs' : rs ∈ groupRuns (miss.map fun xr ↦ (xr.2, xr.1)) := hruns_eq ▸ hrs
        have hsub : rs.2.Sublist ks := run_keys_sublist_of_miss_sublist hmiss_keys_sub hrs'
        have hpw_sub := pairwise_lt_sublist hsub hkeys
        have hch_mem := childAt_mem_children first rest s i m rs.1
        have hch_v := hv.child_valid hch_mem
        have hch_h : (childAt first rest rs.1).height < H := IST.height_child_lt hch_mem
        have hch_ps : (childAt first rest rs.1).physSize ≤ N := by
          rw [show N = first.physSize + rest.length + (rest.map fun e ↦ e.2.2.physSize).sum from
            IST.physSize_node first rest s i m]
          cases hr_eq : rs.1 with
          | zero => rw [childAt_zero]; omega
          | succ j =>
            rw [childAt_succ]
            split_ifs with hj
            · have hsum : (rest[j]'hj).2.2.physSize ≤ (rest.map fun e ↦ e.2.2.physSize).sum :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨rest[j]'hj, List.getElem_mem hj, rfl⟩)
              omega
            · omega
        have hsub_len : rs.2.length ≤ ks.length := hsub.length_le
        have hcl_sub : Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) ≤ L :=
          Nat.clog_mono_right 2 (by omega)
        have hB_sub :
            50 * (Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1) ^ 2 + 20 ≤
              B := by
          have hpow := Nat.pow_le_pow_left
            (show Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1 ≤ L + 1
              by omega) 2
          omega
        have hih : (containsBatchedTimed approxPos (childAt first rest rs.1) rs.2).dag.span ≤
            ((childAt first rest rs.1).height + 1) *
              (50 * (Nat.clog 2 ((childAt first rest rs.1).physSize + rs.2.length + 2) + 1) ^ 2 +
                20) := by
          cases hr_eq : rs.1 with
          | zero =>
            rw [hr_eq, childAt_zero] at hch_v
            rw [childAt_zero]
            exact ihf hch_v hpw_sub
          | succ j =>
            rw [hr_eq, childAt_succ] at hch_v
            rw [childAt_succ]
            split_ifs at hch_v ⊢ with hj
            · exact ihr (rest[j]'hj) (List.getElem_mem hj) hch_v hpw_sub
            · exact ihf hch_v hpw_sub
        exact le_trans hih (Nat.mul_le_mul (by omega) hB_sub)
      have hpfor := ForkJoin.span_pforList_le_of_forall (B := H * B) hHB_pos _ hrec_each
      simp only [List.length_map] at hpfor
      have hloc_tot :
          (batchLocateTimed approxPos rep ks).dag.span +
            (filterTimed tagged fun xr ↦ !isRepHit rest xr).dag.span +
            (splitRunsTimed (miss.map fun xr ↦ (xr.2, xr.1))).dag.span +
            2 * Nat.clog 2 runs.length +
            (ForkJoin.pfor fun (_ : Fin ks.length) ↦ ForkJoin.atomic).span ≤ B := by
        omega
      have hmul : H * B + B = (H + 1) * B := by ring
      omega

/-- Counterexample showing why Theorem 2's span bound `O(log^4 n)` (`main.tex:832`) cannot hold
uniformly for unbounded batch size `m ≫ n`: even on a fixed 2-key ideal IST (`n = 2`), for any
proposed span bound `B` there exists a strictly sorted batch `keys` of size `m = 2^(B + 1)` whose
`containsBatchedTimed` span strictly exceeds `B`. -/
theorem counterexample_unbounded_batch_span (approxPos : List ℕ → ℕ → ℕ) (B : ℕ) :
    ∃ (t : IST ℕ) (keys : List ℕ),
      IsIdealIST 10 t ∧
      t.liveSize = 2 ∧
      keys.Pairwise (· < ·) ∧
      B < (containsBatchedTimed approxPos t keys).dag.span := by
  let t : IST ℕ := .leaf [(0, true), (1, true)] 2 2 0
  let keys : List ℕ := List.range (2 ^ (B + 1))
  have h2pos : 0 < 2 ^ (B + 1) := Nat.two_pow_pos _
  have hlen_pos : 1 ≤ keys.length := by
    simp only [keys, List.length_range]
    exact Nat.one_le_two_pow
  refine ⟨t, keys, ?_, ?_, List.pairwise_lt_range, ?_⟩
  · have hphys : t.physKeys = [0, 1] := by simp [t, IST.physKeys_leaf]
    have hall : t.AllLive := IST.AllLive.leaf (by simp)
    have hlive : t.liveKeys = [0, 1] := by
      rw [IST.liveKeys_eq_physKeys_of_allLive hall, hphys]
    have hlive_sz : t.liveSize = 2 := by simp [IST.liveSize_eq_length_liveKeys, hlive]
    have hv : IsValidIST t :=
      ⟨by rw [hphys]; decide, IST.SizeMatches.leaf hlive_sz.symm, IST.NonEmptyRep.leaf⟩
    exact IsIdealIST.leaf hv hall (by omega) rfl rfl
  · have hlive : t.liveKeys = [0, 1] := by simp [t, IST.liveKeys_leaf]
    simp [IST.liveSize_eq_length_liveKeys, hlive]
  · cases hkeq : keys with
    | nil => simp [hkeq] at hlen_pos
    | cons khd ktl =>
      rw [containsBatchedTimed_cons_leaf, ← hkeq]
      simp only [ForkJoin.span_seq]
      have hge := Timed.span_pforMap_ge
        (keys.zip (batchLocateTimed approxPos ([(0, true), (1, true)].map Prod.fst) keys).val)
        (fun xr ↦ Timed.pure (if h : 0 < xr.2 ∧ xr.2 ≤ [(0, true), (1, true)].length then
          decide ((([(0, true), (1, true)][xr.2 - 1]'(by omega)).1 = xr.1)) &&
            ([(0, true), (1, true)][xr.2 - 1]'(by omega)).2
          else false))
      have hrep_pw : ([(0, true), (1, true)].map Prod.fst).Pairwise (· < ·) := by decide
      have hval :=
        batchLocateTimed_val approxPos hrep_pw (List.pairwise_lt_range (n := 2 ^ (B + 1)))
      have hzip_len :
          (keys.zip (batchLocateTimed approxPos
            ([(0, true), (1, true)].map Prod.fst) keys).val).length = 2 ^ (B + 1) := by
        rw [hval, List.length_zip, List.length_map, min_self]
        simp [keys]
      rw [hzip_len, Nat.log_pow (by decide : 1 < 2)] at hge
      omega

end

end Papers.arxiv_2306_13785
