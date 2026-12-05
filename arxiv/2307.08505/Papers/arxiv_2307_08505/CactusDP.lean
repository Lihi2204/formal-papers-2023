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

public import Papers.arxiv_2307_08505.CactusBlocks

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Exact Cactus `r`-Dominating Set DP Primitives (`arXiv:2307.08505`)

Implements the executable two-primitive ear-peeling dynamic programming algorithm (`shiftEdgeTable`
and `combinePointTable`, plus `runPathTables` and `peelCycleTable`) for exact minimum
`r`-dominating sets on finite connected cactus graphs, and proves its semantic preservation
invariants (`tableExact_init`, `tableExact_shiftEdge`, `tableExact_combinePoint`,
`tableExact_peelCycle`).

These exact primitives operate on plain `List` representations so the same executable functions are
reused directly in the `Turing.MultiTapeTM.ComputableInPolyTime` proof of Theorem 1.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

/-! ### Executable DP tables and primitives -/

section ExecutableDP

/-- A DP table entry `(cost, centers)` where `cost > n` represents `∞` (infeasible), and any
feasible entry (`cost ≤ n`) stores a list `centers` of length `cost` of vertex indices `< n`. -/
abbrev DPEntry := ℕ × List ℕ

/-- Per-vertex DP table `(prov, need)` of length `r + 1` each:
* `prov[e]` (`0 ≤ e ≤ r`): minimum-size dominating set of the peeled region `R(v)` that also
  reaches `v` with spare radius at least `e` (`∃ c ∈ S, d(c, v) + e ≤ r`).
* `need[d]` (`0 ≤ d ≤ r`): minimum-size subset of `R(v)` covering all `w ∈ R(v)` with
  `d(v, w) > d`. -/
abbrev DPTable := List DPEntry × List DPEntry

/-- Sentinel infeasible entry (`cost = n + 1`, empty center list). -/
@[expose] def infEntry (n : ℕ) : DPEntry := (n + 1, [])

/-- Choose the smaller-cost entry. -/
@[expose] def minEntry (a b : DPEntry) : DPEntry :=
  if a.1 ≤ b.1 then a else b

/-- Add two independent DP entries (capping sums `> n` to `infEntry n`). -/
@[expose] def addEntry (n : ℕ) (a b : DPEntry) : DPEntry :=
  if a.1 + b.1 ≤ n then (a.1 + b.1, a.2 ++ b.2) else infEntry n

/-- Safe entry lookup in a DP list, defaulting to `infEntry n`. -/
@[expose] def getEntry (n : ℕ) (xs : List DPEntry) (i : ℕ) : DPEntry :=
  xs.getD i (infEntry n)

/-- Base DP table for an unpeeled single vertex `v`: `prov[e] = (1, [v])`, `need[d] = (0, [])`. -/
@[expose] def initVertexTable (r v : ℕ) : DPTable :=
  (List.replicate (r + 1) (1, [v]), List.replicate (r + 1) (0, []))

/-- Dummy boundary table at left endpoint `p_L` supplying free spare reach `dL` (cost `0`) and
needing nothing. -/
@[expose] def dummyBoundaryTable (n r dL : ℕ) : DPTable :=
  ((List.range (r + 1)).map fun e ↦ if e ≤ dL then (0, []) else infEntry n,
   List.replicate (r + 1) (0, []))

/-- Shift a DP table across a single edge (`u → p`):
* `prov'[e] = prov[e + 1]` if `e < r`, else `∞`;
* `need'[0] = prov[0]`, and `need'[d + 1] = need[d]`. -/
@[expose] def shiftEdgeTable (n r : ℕ) (t : DPTable) : DPTable :=
  let prov' := (List.range (r + 1)).map fun e ↦
    if e < r then getEntry n t.1 (e + 1) else infEntry n
  let need' := (List.range (r + 1)).map fun d ↦
    if d = 0 then getEntry n t.1 0 else getEntry n t.2 (d - 1)
  (prov', need')

/-- Combine two DP tables attached at the same cut-vertex `v` from disjoint separated regions:
* `prov[e] = min_{k ∈ [e, r]} min (prov₁[k] + need₂[k]) (need₁[k] + prov₂[k])`;
* `need[d] = min (need₁[d] + need₂[d]) (prov[d])`. -/
@[expose] def combinePointTable (n r : ℕ) (t₁ t₂ : DPTable) : DPTable :=
  let prov := (List.range (r + 1)).map fun e ↦
    (List.range (r + 1 - e)).foldl (fun best off ↦
      let k := e + off
      let c₁ := addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k)
      let c₂ := addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)
      minEntry best (minEntry c₁ c₂)) (infEntry n)
  let need := (List.range (r + 1)).map fun d ↦
    minEntry (addEntry n (getEntry n t₁.2 d) (getEntry n t₂.2 d)) (getEntry n prov d)
  (prov, need)

/-- Fold `shiftEdgeTable` + `combinePointTable` along an open path `vs = [v₁, …, v_{L-1}]` from
a free left boundary of spare reach `dL`, then shift one final edge to the right endpoint. -/
@[expose] def runPathTables (n r dL : ℕ) (vs : List ℕ) (tables : List DPTable) : DPTable :=
  let init := dummyBoundaryTable n r dL
  let acc := vs.foldl (fun cur v ↦
    combinePointTable n r (shiftEdgeTable n r cur) (tables.getD v (initVertexTable r v))) init
  shiftEdgeTable n r acc

/-- Exact cycle-peeling operator reducing a leaf cycle `(p, v₁, …, v_{L-1})` (`L ≥ 3`) into a
single DP table at `p` representing `R(v₁) ⊔ … ⊔ R(v_{L-1})`:
* `prov_C[e] = min_{k ∈ [e, r - 1]} min (runPath(k, vs).prov[k]) (runPath(k, vs.reverse).prov[k])`;
* `need_C[d] = min (runPath(d, vs).need[d]) (prov_C[d])`. -/
@[expose] def peelCycleTable (n r : ℕ) (vs : List ℕ) (tables : List DPTable) : DPTable :=
  let vsRev := vs.reverse
  let rpFwd := (List.range (r + 1)).map fun k ↦ runPathTables n r k vs tables
  let rpRev := (List.range (r + 1)).map fun k ↦ runPathTables n r k vsRev tables
  let provC := (List.range (r + 1)).map fun e ↦
    (List.range (r - e)).foldl (fun best off ↦
      let k := e + off
      let f := getEntry n (rpFwd.getD k ([], [])).1 k
      let b := getEntry n (rpRev.getD k ([], [])).1 k
      minEntry best (minEntry f b)) (infEntry n)
  let needC := (List.range (r + 1)).map fun d ↦
    minEntry (getEntry n (rpFwd.getD d ([], [])).2 d) (getEntry n provC d)
  (provC, needC)

end ExecutableDP

/-! ### Helper lemmas for `DPEntry` arithmetic and fold minima -/

section EntryHelpers

lemma infEntry_fst (n : ℕ) : (infEntry n).1 = n + 1 := rfl

lemma infEntry_snd (n : ℕ) : (infEntry n).2 = [] := rfl

lemma infEntry_eq_pair (n : ℕ) : infEntry n = (n + 1, []) := rfl

lemma minEntry_eq_ite (a b : DPEntry) : minEntry a b = if a.1 ≤ b.1 then a else b := rfl

lemma addEntry_eq_ite (n : ℕ) (a b : DPEntry) :
    addEntry n a b = if a.1 + b.1 ≤ n then (a.1 + b.1, a.2 ++ b.2) else infEntry n := rfl

lemma getEntry_eq_getD (n : ℕ) (xs : List DPEntry) (i : ℕ) :
    getEntry n xs i = xs.getD i (infEntry n) := rfl

lemma getEntry_nil (n i : ℕ) : getEntry n [] i = infEntry n := rfl

lemma initVertexTable_fst (r v : ℕ) :
    (initVertexTable r v).1 = List.replicate (r + 1) (1, [v]) := rfl

lemma initVertexTable_snd (r v : ℕ) :
    (initVertexTable r v).2 = List.replicate (r + 1) (0, []) := rfl

lemma initVertexTable_eq_pair (r v : ℕ) :
    initVertexTable r v =
      (List.replicate (r + 1) (1, [v]), List.replicate (r + 1) (0, [])) := rfl

lemma dummyBoundaryTable_fst (n r dL : ℕ) :
    (dummyBoundaryTable n r dL).1 =
      (List.range (r + 1)).map fun e ↦ if e ≤ dL then (0, []) else infEntry n := rfl

lemma dummyBoundaryTable_snd (n r dL : ℕ) :
    (dummyBoundaryTable n r dL).2 = List.replicate (r + 1) (0, []) := rfl

lemma shiftEdgeTable_fst (n r : ℕ) (t : DPTable) :
    (shiftEdgeTable n r t).1 =
      (List.range (r + 1)).map fun e ↦
        if e < r then getEntry n t.1 (e + 1) else infEntry n := rfl

lemma shiftEdgeTable_snd (n r : ℕ) (t : DPTable) :
    (shiftEdgeTable n r t).2 =
      (List.range (r + 1)).map fun d ↦
        if d = 0 then getEntry n t.1 0 else getEntry n t.2 (d - 1) := rfl

lemma combinePointTable_fst (n r : ℕ) (t₁ t₂ : DPTable) :
    (combinePointTable n r t₁ t₂).1 =
      (List.range (r + 1)).map fun e ↦
        (List.range (r + 1 - e)).foldl (fun best off ↦
          let k := e + off
          let c₁ := addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k)
          let c₂ := addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)
          minEntry best (minEntry c₁ c₂)) (infEntry n) := rfl

lemma combinePointTable_snd (n r : ℕ) (t₁ t₂ : DPTable) :
    (combinePointTable n r t₁ t₂).2 =
      (List.range (r + 1)).map fun d ↦
        minEntry (addEntry n (getEntry n t₁.2 d) (getEntry n t₂.2 d))
          (getEntry n (combinePointTable n r t₁ t₂).1 d) := rfl

lemma runPathTables_eq_foldl (n r dL : ℕ) (vs : List ℕ) (tables : List DPTable) :
    runPathTables n r dL vs tables =
      shiftEdgeTable n r (vs.foldl (fun cur v ↦
        combinePointTable n r (shiftEdgeTable n r cur) (tables.getD v (initVertexTable r v)))
        (dummyBoundaryTable n r dL)) := rfl

lemma peelCycleTable_fst (n r : ℕ) (vs : List ℕ) (tables : List DPTable) :
    (peelCycleTable n r vs tables).1 =
      (List.range (r + 1)).map fun e ↦
        (List.range (r - e)).foldl (fun best off ↦
          let k := e + off
          let f := getEntry n (((List.range (r + 1)).map
            fun j ↦ runPathTables n r j vs tables).getD k ([], [])).1 k
          let b := getEntry n (((List.range (r + 1)).map
            fun j ↦ runPathTables n r j vs.reverse tables).getD k ([], [])).1 k
          minEntry best (minEntry f b)) (infEntry n) := rfl

lemma peelCycleTable_snd (n r : ℕ) (vs : List ℕ) (tables : List DPTable) :
    (peelCycleTable n r vs tables).2 =
      (List.range (r + 1)).map fun d ↦
        minEntry (getEntry n (((List.range (r + 1)).map
          fun j ↦ runPathTables n r j vs tables).getD d ([], [])).2 d)
          (getEntry n (peelCycleTable n r vs tables).1 d) := rfl

lemma minEntry_fst (a b : DPEntry) : (minEntry a b).1 = min a.1 b.1 := by
  unfold minEntry
  split_ifs <;> omega

lemma minEntry_mem {P : DPEntry → Prop} {a b : DPEntry} (ha : P a) (hb : P b) :
    P (minEntry a b) := by
  unfold minEntry
  split_ifs <;> assumption

lemma foldl_minEntry_le {α : Type*} (f : α → DPEntry) (xs : List α) (init : DPEntry) :
    (xs.foldl (fun best x ↦ minEntry best (f x)) init).1 ≤ init.1 ∧
    ∀ x ∈ xs, (xs.foldl (fun best x ↦ minEntry best (f x)) init).1 ≤ (f x).1 := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (minEntry init (f a))
    rw [minEntry_fst] at h1
    refine ⟨le_trans h1 (min_le_left _ _), fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hxt

lemma foldl_minEntry_prop {α : Type*} {P : DPEntry → Prop} (f : α → DPEntry) (xs : List α)
    (init : DPEntry) (hinit : P init) (hf : ∀ x ∈ xs, P (f x)) :
    P (xs.foldl (fun best x ↦ minEntry best (f x)) init) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (minEntry init (f a))
      (minEntry_mem hinit (hf a List.mem_cons_self))
      (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

lemma getEntry_map_range (n m i : ℕ) (f : ℕ → DPEntry) (hi : i < m) :
    getEntry n ((List.range m).map f) i = f i := by
  simp [getEntry, List.getD_eq_getElem?_getD, hi]

lemma getEntry_replicate (n m i : ℕ) (e : DPEntry) (hi : i < m) :
    getEntry n (List.replicate m e) i = e := by
  simp [getEntry, List.getD_eq_getElem?_getD, hi]

lemma addEntry_fst_le {n : ℕ} {a b : DPEntry} {k : ℕ} (hk : k ≤ n) (h : a.1 + b.1 ≤ k) :
    (addEntry n a b).1 ≤ k := by
  unfold addEntry
  split_ifs with hle
  · exact h
  · omega

end EntryHelpers

/-! ### Semantic specification of `DPTable` on separated regions of a graph -/

section DPValidity

variable {n : ℕ}

/-- Total conversion of a list of raw vertex indices `< n` to `Finset (Fin n)`. -/
def listToVertSet (n : ℕ) (cs : List ℕ) : Finset (Fin n) :=
  (cs.filterMap fun x ↦ if h : x < n then some (⟨x, h⟩ : Fin n) else none).toFinset

lemma mem_listToVertSet {cs : List ℕ} {v : Fin n} :
    v ∈ listToVertSet n cs ↔ v.val ∈ cs := by
  simp only [listToVertSet, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hsome⟩
    split_ifs at hsome with hlt
    cases hsome; exact hx
  · intro hv
    exact ⟨v.val, hv, by simp [v.isLt]⟩

lemma listToVertSet_append (cs₁ cs₂ : List ℕ) :
    listToVertSet n (cs₁ ++ cs₂) = listToVertSet n cs₁ ∪ listToVertSet n cs₂ := by
  ext v
  simp [mem_listToVertSet]

lemma listToVertSet_nil : listToVertSet n [] = ∅ := by
  ext v; simp [mem_listToVertSet]

/-- Feasibility predicate for `prov(e)` on a region `R ⊆ Fin n` viewed from portal vertex `p`:
`S ⊆ R` covers every `w ∈ R` within `G`-distance `r`, and some `c ∈ S` satisfies
`G.dist c p + e ≤ r`. -/
@[expose]
def IsProvCover (G : SimpleGraph (Fin n)) (r : ℕ) (p : Fin n) (R S : Finset (Fin n))
    (e : ℕ) : Prop :=
  S ⊆ R ∧ (∀ w ∈ R, ∃ c ∈ S, G.dist c w ≤ r) ∧ (∃ c ∈ S, G.dist c p + e ≤ r)

/-- Feasibility predicate for `need(d)` on a region `R ⊆ Fin n` viewed from portal vertex `p`:
`S ⊆ R` covers every `w ∈ R` with `G.dist p w > d` within `G`-distance `r`. -/
@[expose]
def IsNeedCover (G : SimpleGraph (Fin n)) (r : ℕ) (p : Fin n) (R S : Finset (Fin n))
    (d : ℕ) : Prop :=
  S ⊆ R ∧ ∀ w ∈ R, d < G.dist p w → ∃ c ∈ S, G.dist c w ≤ r

/-- Exact semantic correctness of a `DPTable` `t` for region `R` viewed from portal `p`. -/
structure TableExact (G : SimpleGraph (Fin n)) (r : ℕ) (p : Fin n) (R : Finset (Fin n))
    (t : DPTable) : Prop where
  prov_len : t.1.length = r + 1
  need_len : t.2.length = r + 1
  prov_sound : ∀ e ≤ r,
    let ent := getEntry n t.1 e
    ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
      IsProvCover G r p R (listToVertSet n ent.2) e
  prov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
    IsProvCover G r p R S e → (getEntry n t.1 e).1 ≤ S.card
  need_sound : ∀ d ≤ r,
    let ent := getEntry n t.2 d
    ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
      IsNeedCover G r p R (listToVertSet n ent.2) d
  need_opt : ∀ d ≤ r, ∀ S : Finset (Fin n),
    IsNeedCover G r p R S d → (getEntry n t.2 d).1 ≤ S.card

/-- Helper: adding two valid entries yields a valid entry. -/
lemma addEntry_sound_aux {a b : DPEntry} {P : Finset (Fin n) → Prop}
    (ha_len : a.1 ≤ n → a.2.length = a.1 ∧ ∀ x ∈ a.2, x < n)
    (hb_len : b.1 ≤ n → b.2.length = b.1 ∧ ∀ x ∈ b.2, x < n)
    (hsum : (addEntry n a b).1 ≤ n)
    (hP : a.1 ≤ n → b.1 ≤ n → P (listToVertSet n a.2 ∪ listToVertSet n b.2)) :
    (addEntry n a b).2.length = (addEntry n a b).1 ∧
    (∀ x ∈ (addEntry n a b).2, x < n) ∧
    P (listToVertSet n (addEntry n a b).2) := by
  unfold addEntry at hsum ⊢
  split_ifs at hsum ⊢ with hle
  · have ha := ha_len (by omega)
    have hb := hb_len (by omega)
    refine ⟨by simp [ha.1, hb.1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ha.2 x hx
      · exact hb.2 x hx
    · rw [listToVertSet_append]
      exact hP (by omega) (by omega)
  · simp [infEntry] at hsum

lemma card_inter_add_inter_of_subset_union {S R₁ R₂ : Finset (Fin n)}
    (hdisj : Disjoint R₁ R₂) (hsub : S ⊆ R₁ ∪ R₂) :
    (S ∩ R₁).card + (S ∩ R₂).card = S.card := by
  have hdisjS : Disjoint (S ∩ R₁) (S ∩ R₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdisjS]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases Finset.mem_union.mp (hsub hx) with h1 | h2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h2⟩

lemma card_finset_le_n (S : Finset (Fin n)) : S.card ≤ n := by
  calc
    S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    _ = n := by simp

/-- Base case: `initVertexTable r v.val` is exact for singleton region `{v}` at portal `v`. -/
theorem tableExact_init (G : SimpleGraph (Fin n)) (r : ℕ) (v : Fin n) :
    TableExact G r v {v} (initVertexTable r v.val) where
  prov_len := by simp [initVertexTable]
  need_len := by simp [initVertexTable]
  prov_sound := by
    intro e he
    simp only [initVertexTable, getEntry_replicate _ _ _ _ (by omega : e < r + 1)]
    intro _
    refine ⟨rfl, by simp [v.isLt], ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_listToVertSet, List.mem_singleton] at hx
      exact Finset.mem_singleton.mpr (Fin.ext hx)
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact ⟨v, mem_listToVertSet.mpr List.mem_cons_self, by simp⟩
    · exact ⟨v, mem_listToVertSet.mpr List.mem_cons_self, by simp; omega⟩
  prov_opt := by
    intro e he S ⟨_, _, c, hc, _⟩
    simp only [initVertexTable, getEntry_replicate _ _ _ _ (by omega : e < r + 1)]
    exact Finset.one_le_card.mpr ⟨c, hc⟩
  need_sound := by
    intro d hd
    simp only [initVertexTable, getEntry_replicate _ _ _ _ (by omega : d < r + 1)]
    intro _
    refine ⟨rfl, by simp, Finset.empty_subset _, fun w hw hgt ↦ ?_⟩
    rw [Finset.mem_singleton.mp hw, SimpleGraph.dist_self] at hgt
    omega
  need_opt := by
    intro d hd S _
    simp only [initVertexTable, getEntry_replicate _ _ _ _ (by omega : d < r + 1)]
    exact Nat.zero_le _

/-- **Exactness of `shiftEdgeTable`**: if `t` is exact for region `R` at portal `u`, `u ∈ R`,
and `u` separates every `w ∈ R` from `p` (`G.dist p w = G.dist u w + 1`), then
`shiftEdgeTable n r t` is exact for `R` viewed from `p`. -/
theorem tableExact_shiftEdge {G : SimpleGraph (Fin n)} {r : ℕ} {u p : Fin n}
    {R : Finset (Fin n)} {t : DPTable}
    (ht : TableExact G r u R t) (huR : u ∈ R)
    (hsep : ∀ w ∈ R, G.dist p w = G.dist u w + 1) :
    TableExact G r p R (shiftEdgeTable n r t) where
  prov_len := by simp [shiftEdgeTable]
  need_len := by simp [shiftEdgeTable]
  prov_sound := by
    intro e he
    simp only [shiftEdgeTable, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    split_ifs with hlt
    · intro hle
      obtain ⟨hlen, hltV, hsub, hcov, c, hcS, hcd⟩ := ht.prov_sound (e + 1) (by omega) hle
      refine ⟨hlen, hltV, hsub, hcov, c, hcS, ?_⟩
      have h1 := hsep c (hsub hcS)
      have hc1 : G.dist p c = G.dist c p := G.dist_comm
      have hc2 : G.dist u c = G.dist c u := G.dist_comm
      omega
    · intro hle; simp [infEntry] at hle
  prov_opt := by
    intro e he S ⟨hsub, hcov, c, hcS, hcd⟩
    simp only [shiftEdgeTable, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    have h1 := hsep c (hsub hcS)
    have hc1 : G.dist p c = G.dist c p := G.dist_comm
    have hc2 : G.dist u c = G.dist c u := G.dist_comm
    have hlt : e < r := by omega
    simp only [hlt, ↓reduceIte]
    exact ht.prov_opt (e + 1) (by omega) S ⟨hsub, hcov, c, hcS, by omega⟩
  need_sound := by
    intro d hd
    simp only [shiftEdgeTable, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    split_ifs with hd0
    · subst hd0
      intro hle
      obtain ⟨hlen, hltV, hsub, hcov, -⟩ := ht.prov_sound 0 (Nat.zero_le r) hle
      exact ⟨hlen, hltV, hsub, fun w hw _ ↦ hcov w hw⟩
    · intro hle
      obtain ⟨hlen, hltV, hsub, hcov⟩ := ht.need_sound (d - 1) (by omega) hle
      refine ⟨hlen, hltV, hsub, fun w hw hgt ↦ hcov w hw ?_⟩
      have := hsep w hw
      omega
  need_opt := by
    intro d hd S ⟨hsub, hcov⟩
    simp only [shiftEdgeTable, getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    split_ifs with hd0
    · subst hd0
      have hall : ∀ w ∈ R, ∃ c ∈ S, G.dist c w ≤ r := fun w hw ↦
        hcov w hw (by have := hsep w hw; omega)
      obtain ⟨c, hcS, hcu⟩ := hall u huR
      exact ht.prov_opt 0 (Nat.zero_le r) S ⟨hsub, hall, c, hcS, by omega⟩
    · refine ht.need_opt (d - 1) (by omega) S ⟨hsub, fun w hw hgt ↦ hcov w hw ?_⟩
      have := hsep w hw
      omega

/-- **Exactness of `combinePointTable`**: if `G` is connected, `t₁` is exact for `R₁` at `v`,
`t₂` is exact for `R₂` at `v`, `R₁` and `R₂` are disjoint, and `v` separates `R₁` from `R₂`, then
`combinePointTable n r t₁ t₂` is exact for `R₁ ∪ R₂` at `v`. -/
theorem tableExact_combinePoint {G : SimpleGraph (Fin n)} (hconn : G.Connected) {r : ℕ} {v : Fin n}
    {R₁ R₂ : Finset (Fin n)} {t₁ t₂ : DPTable}
    (ht₁ : TableExact G r v R₁ t₁) (ht₂ : TableExact G r v R₂ t₂)
    (hdisj : Disjoint R₁ R₂)
    (hsep : ∀ x ∈ R₁, ∀ y ∈ R₂, G.dist x y = G.dist x v + G.dist v y) :
    TableExact G r v (R₁ ∪ R₂) (combinePointTable n r t₁ t₂) := by
  have hsep_symm : ∀ y ∈ R₂, ∀ x ∈ R₁, G.dist y x = G.dist y v + G.dist v x := by
    intro y hy x hx
    have h1 := hsep x hx y hy
    have hc1 : G.dist y x = G.dist x y := G.dist_comm
    have hc2 : G.dist y v = G.dist v y := G.dist_comm
    have hc3 : G.dist v x = G.dist x v := G.dist_comm
    omega
  have hprov_sound : ∀ e ≤ r,
      let ent := getEntry n (combinePointTable n r t₁ t₂).1 e
      ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r v (R₁ ∪ R₂) (listToVertSet n ent.2) e := by
    intro e he
    simp only [combinePointTable, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    refine foldl_minEntry_prop
      (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧ (∀ x ∈ ent.2, x < n) ∧
        IsProvCover G r v (R₁ ∪ R₂) (listToVertSet n ent.2) e)
      (fun off ↦
        let k := e + off
        minEntry (addEntry n (getEntry n t₁.1 k) (getEntry n t₂.2 k))
                 (addEntry n (getEntry n t₁.2 k) (getEntry n t₂.1 k)))
      (List.range (r + 1 - e)) (infEntry n)
      (fun h ↦ by simp [infEntry] at h) (fun off hoff ↦ ?_)
    have hoff_lt : off < r + 1 - e := List.mem_range.mp hoff
    have hk_le : e + off ≤ r := by omega
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ IsProvCover G r v (R₁ ∪ R₂) (listToVertSet n ent.2) e) ?_ ?_
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ IsProvCover G r v (R₁ ∪ R₂) S e)
        (fun h ↦ let x := ht₁.prov_sound _ hk_le h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := ht₂.need_sound _ hk_le h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hsub1, hcov1, c1, hc1, hd1⟩ := ht₁.prov_sound _ hk_le h1
      obtain ⟨_, _, hsub2, hcov2⟩ := ht₂.need_sound _ hk_le h2
      refine ⟨Finset.union_subset_union hsub1 hsub2, fun w hw ↦ ?_,
        ⟨c1, Finset.mem_union_left _ hc1, by omega⟩⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · obtain ⟨c, hc, hd⟩ := hcov1 w hw1
        exact ⟨c, Finset.mem_union_left _ hc, hd⟩
      · by_cases hgt : e + off < G.dist v w
        · obtain ⟨c, hc, hd⟩ := hcov2 w hw2 hgt
          exact ⟨c, Finset.mem_union_right _ hc, hd⟩
        · refine ⟨c1, Finset.mem_union_left _ hc1, ?_⟩
          rw [hsep c1 (hsub1 hc1) w hw2]; omega
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ IsProvCover G r v (R₁ ∪ R₂) S e)
        (fun h ↦ let x := ht₁.need_sound _ hk_le h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := ht₂.prov_sound _ hk_le h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hsub1, hcov1⟩ := ht₁.need_sound _ hk_le h1
      obtain ⟨_, _, hsub2, hcov2, c2, hc2, hd2⟩ := ht₂.prov_sound _ hk_le h2
      refine ⟨Finset.union_subset_union hsub1 hsub2, fun w hw ↦ ?_,
        ⟨c2, Finset.mem_union_right _ hc2, by omega⟩⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · by_cases hgt : e + off < G.dist v w
        · obtain ⟨c, hc, hd⟩ := hcov1 w hw1 hgt
          exact ⟨c, Finset.mem_union_left _ hc, hd⟩
        · refine ⟨c2, Finset.mem_union_right _ hc2, ?_⟩
          rw [hsep_symm c2 (hsub2 hc2) w hw1]; omega
      · obtain ⟨c, hc, hd⟩ := hcov2 w hw2
        exact ⟨c, Finset.mem_union_right _ hc, hd⟩
  have hprov_opt : ∀ e ≤ r, ∀ S : Finset (Fin n),
      IsProvCover G r v (R₁ ∪ R₂) S e →
      (getEntry n (combinePointTable n r t₁ t₂).1 e).1 ≤ S.card := by
    intro e he S ⟨hsub, hcov, c0, hc0, hd0⟩
    simp only [combinePointTable, getEntry_map_range _ _ _ _ (by omega : e < r + 1)]
    obtain ⟨cStar, hcStar, hmin⟩ := S.exists_min_image (fun c ↦ G.dist c v) ⟨c0, hc0⟩
    have hcdStar : G.dist cStar v ≤ G.dist c0 v := hmin c0 hc0
    set k := r - G.dist cStar v
    have hk_ge : e ≤ k := by omega
    have hk_le : k ≤ r := by omega
    have hoff_mem : k - e ∈ List.range (r + 1 - e) := List.mem_range.mpr (by omega)
    have hfold := (foldl_minEntry_le (fun off ↦
      let k' := e + off
      minEntry (addEntry n (getEntry n t₁.1 k') (getEntry n t₂.2 k'))
               (addEntry n (getEntry n t₁.2 k') (getEntry n t₂.1 k')))
      (List.range (r + 1 - e)) (infEntry n)).2 (k - e) hoff_mem
    have hkeq : e + (k - e) = k := by omega
    rw [hkeq, minEntry_fst] at hfold
    set S₁ := S ∩ R₁
    set S₂ := S ∩ R₂
    have hcardS : S₁.card + S₂.card = S.card :=
      card_inter_add_inter_of_subset_union hdisj hsub
    have hScard_le := card_finset_le_n S
    rcases Finset.mem_union.mp (hsub hcStar) with hc1 | hc2
    · have hS1_prov : IsProvCover G r v R₁ S₁ k := by
        refine ⟨Finset.inter_subset_right, fun w hw ↦ ?_,
          ⟨cStar, Finset.mem_inter.mpr ⟨hcStar, hc1⟩, by omega⟩⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_left _ hw)
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR1⟩, hdcw⟩
        · refine ⟨cStar, Finset.mem_inter.mpr ⟨hcStar, hc1⟩, ?_⟩
          rw [hsep_symm c hcR2 w hw] at hdcw
          have htri := hconn.dist_triangle (u := cStar) (v := v) (w := w)
          have hle := hmin c hcS
          omega
      have hS2_need : IsNeedCover G r v R₂ S₂ k := by
        refine ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_right _ hw)
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · rw [hsep c hcR1 w hw] at hdcw
          have hle := hmin c hcS
          omega
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR2⟩, hdcw⟩
      have h1 := ht₁.prov_opt k hk_le S₁ hS1_prov
      have h2 := ht₂.need_opt k hk_le S₂ hS2_need
      exact le_trans hfold (le_trans (min_le_left _ _) (addEntry_fst_le hScard_le (by omega)))
    · have hS2_prov : IsProvCover G r v R₂ S₂ k := by
        refine ⟨Finset.inter_subset_right, fun w hw ↦ ?_,
          ⟨cStar, Finset.mem_inter.mpr ⟨hcStar, hc2⟩, by omega⟩⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_right _ hw)
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · refine ⟨cStar, Finset.mem_inter.mpr ⟨hcStar, hc2⟩, ?_⟩
          rw [hsep c hcR1 w hw] at hdcw
          have htri := hconn.dist_triangle (u := cStar) (v := v) (w := w)
          have hle := hmin c hcS
          omega
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR2⟩, hdcw⟩
      have hS1_need : IsNeedCover G r v R₁ S₁ k := by
        refine ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_left _ hw)
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR1⟩, hdcw⟩
        · rw [hsep_symm c hcR2 w hw] at hdcw
          have hle := hmin c hcS
          omega
      have h1 := ht₁.need_opt k hk_le S₁ hS1_need
      have h2 := ht₂.prov_opt k hk_le S₂ hS2_prov
      exact le_trans hfold (le_trans (min_le_right _ _) (addEntry_fst_le hScard_le (by omega)))
  refine ⟨by simp [combinePointTable], by simp [combinePointTable], hprov_sound, hprov_opt, ?_, ?_⟩
  · intro d hd
    dsimp only [combinePointTable]
    rw [getEntry_map_range _ _ _ _ (by omega : d < r + 1)]
    refine minEntry_mem (P := fun ent ↦ ent.1 ≤ n → ent.2.length = ent.1 ∧
      (∀ x ∈ ent.2, x < n) ∧ IsNeedCover G r v (R₁ ∪ R₂) (listToVertSet n ent.2) d) ?_ ?_
    · intro hsum
      refine addEntry_sound_aux (P := fun S ↦ IsNeedCover G r v (R₁ ∪ R₂) S d)
        (fun h ↦ let x := ht₁.need_sound d hd h; ⟨x.1, x.2.1⟩)
        (fun h ↦ let x := ht₂.need_sound d hd h; ⟨x.1, x.2.1⟩) hsum ?_
      intro h1 h2
      obtain ⟨_, _, hsub1, hcov1⟩ := ht₁.need_sound d hd h1
      obtain ⟨_, _, hsub2, hcov2⟩ := ht₂.need_sound d hd h2
      refine ⟨Finset.union_subset_union hsub1 hsub2, fun w hw hgt ↦ ?_⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · obtain ⟨c, hc, hcd⟩ := hcov1 w hw1 hgt
        exact ⟨c, Finset.mem_union_left _ hc, hcd⟩
      · obtain ⟨c, hc, hcd⟩ := hcov2 w hw2 hgt
        exact ⟨c, Finset.mem_union_right _ hc, hcd⟩
    · intro hle
      obtain ⟨hlen, hltV, hsub, hcov, -⟩ := hprov_sound d hd hle
      exact ⟨hlen, hltV, hsub, fun w hw _ ↦ hcov w hw⟩
  · intro d hd S ⟨hsub, hcov⟩
    dsimp only [combinePointTable]
    rw [getEntry_map_range _ _ _ _ (by omega : d < r + 1), minEntry_fst]
    by_cases hreach : ∃ c ∈ S, G.dist c v + d ≤ r
    · obtain ⟨c0, hc0, hd0⟩ := hreach
      have hall : ∀ w ∈ R₁ ∪ R₂, ∃ c ∈ S, G.dist c w ≤ r := by
        intro w hw
        by_cases hgt : d < G.dist v w
        · exact hcov w hw hgt
        · refine ⟨c0, hc0, ?_⟩
          have htri := hconn.dist_triangle (u := c0) (v := v) (w := w)
          omega
      exact le_trans (min_le_right _ _) (hprov_opt d hd S ⟨hsub, hall, c0, hc0, hd0⟩)
    · push Not at hreach
      set S₁ := S ∩ R₁
      set S₂ := S ∩ R₂
      have hcardS : S₁.card + S₂.card = S.card :=
        card_inter_add_inter_of_subset_union hdisj hsub
      have hScard_le := card_finset_le_n S
      have hS1_need : IsNeedCover G r v R₁ S₁ d := by
        refine ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_left _ hw) hgt
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR1⟩, hdcw⟩
        · rw [hsep_symm c hcR2 w hw] at hdcw
          have := hreach c hcS
          omega
      have hS2_need : IsNeedCover G r v R₂ S₂ d := by
        refine ⟨Finset.inter_subset_right, fun w hw hgt ↦ ?_⟩
        obtain ⟨c, hcS, hdcw⟩ := hcov w (Finset.mem_union_right _ hw) hgt
        rcases Finset.mem_union.mp (hsub hcS) with hcR1 | hcR2
        · rw [hsep c hcR1 w hw] at hdcw
          have := hreach c hcS
          omega
        · exact ⟨c, Finset.mem_inter.mpr ⟨hcS, hcR2⟩, hdcw⟩
      have h1 := ht₁.need_opt d hd S₁ hS1_need
      have h2 := ht₂.need_opt d hd S₂ hS2_need
      exact le_trans (min_le_left _ _) (addEntry_fst_le hScard_le (by omega))


end DPValidity

end Papers.arxiv_2307_08505
