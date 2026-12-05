module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Staircase Game Engine and Primitive Recursive Avoidance Strategy

This module formalizes the shared board geometry, staircase red-cell counting, budget rounding
inequalities, bounded-monotone sequence stabilization, and the unified primitive recursive
staircase-avoidance strategy used in the proofs of Lemmas 1 and 2 from Section 3 of Nikolay
Vereshchagin's *"On information content in certain objects"* (`arXiv:2307.04530v1`).

## Main declarations

* `AliceRedMove`, `IsValidAliceMoves`, `allRedCells`, `applyAliceShift`: Alice's red-cell
  announcements, shift moves, and budget validity predicate.
* `redCountBelow`, `staircaseRedCount`, `bestStaircase`, `bestStaircase_lt_and_le`,
  `staircaseRedCount_le_card_div`: counting red cells along candidate staircases `A_j` and
  selecting a minimum-density staircase via averaging.
* `red_bob_budget_real_bound`, `monotone_prod_stabilizes`,
  `exists_eventually_not_of_filter_card_le`: real budget inequalities and stabilization helpers.
* `GenGameState`, `stepGenGame`, `playGenGame`, `genBobStrategy`, `primrec_genBobStrategy`:
  unified parameterized staircase game engine (`useDiag = false` for axis-parallel moves,
  `useDiag = true` for horizontal and diagonal `(1, 1)` moves) and Bob's primitive recursive
  avoidance strategy.
-/

@[expose] public section

namespace Papers.arxiv_2307_04530

/-! ### Shared Move Types, Staircase Counting, and Rounding Inequalities -/

/-- A move by Alice in either staircase game: an optional finite set of cells declared red,
together with an optional token shift (`none` for pass, `some true` for up `(0, 1)`, and
`some false` for right `(1, 0)`). -/
structure AliceRedMove where
  /-- Optional finite set of board cells declared red on this turn. -/
  redDecl : Option (Finset (ℕ × ℕ))
  /-- Optional token shift: `none` = pass, `some true` = up `(0, 1)`, `some false` = right. -/
  shift : Option Bool
  deriving DecidableEq

/-- Predicate asserting that Alice's play obeys budgets `mv` (up shifts), `mh` (right shifts),
`r` (maximum cells per declaration), and `p` (maximum number of declarations). -/
def IsValidAliceMoves (mv mh r p : ℕ) (alice : ℕ → AliceRedMove) : Prop :=
  (∀ t S, (alice t).redDecl = some S → S.card ≤ r) ∧
  (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).redDecl.isSome).card ≤ p) ∧
  (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).shift = some true).card ≤ mv) ∧
  (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).shift = some false).card ≤ mh)

theorem isValidAliceMoves_def (mv mh r p : ℕ) (alice : ℕ → AliceRedMove) :
    IsValidAliceMoves mv mh r p alice ↔
      (∀ t S, (alice t).redDecl = some S → S.card ≤ r) ∧
      (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).redDecl.isSome).card ≤ p) ∧
      (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).shift = some true).card ≤ mv) ∧
      (∀ N : ℕ, ((Finset.range N).filter fun t ↦ (alice t).shift = some false).card ≤ mh) :=
  Iff.rfl

/-- The set of all cells ever declared red by Alice during a play. -/
def allRedCells (alice : ℕ → AliceRedMove) : Set (ℕ × ℕ) :=
  { c | ∃ t S, (alice t).redDecl = some S ∧ c ∈ S }

theorem mem_allRedCells_iff (alice : ℕ → AliceRedMove) (c : ℕ × ℕ) :
    c ∈ allRedCells alice ↔ ∃ t S, (alice t).redDecl = some S ∧ c ∈ S :=
  Iff.rfl

/-- Apply Alice's optional shift to a board cell `(x, y)`. -/
def applyAliceShift (pos : ℕ × ℕ) (shift : Option Bool) : ℕ × ℕ :=
  match shift with
  | none => pos
  | some true => (pos.1, pos.2 + 1)
  | some false => (pos.1 + 1, pos.2)

@[simp, grind =]
theorem applyAliceShift_none (pos : ℕ × ℕ) : applyAliceShift pos none = pos := rfl

@[simp, grind =]
theorem applyAliceShift_up (pos : ℕ × ℕ) :
    applyAliceShift pos (some true) = (pos.1, pos.2 + 1) := rfl

@[simp, grind =]
theorem applyAliceShift_right (pos : ℕ × ℕ) :
    applyAliceShift pos (some false) = (pos.1 + 1, pos.2) := rfl

/-- Deduplicate a list of board cells while preserving membership. -/
def dedupCells (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldr (fun x acc ↦ if x ∈ acc then acc else x :: acc) []

@[simp]
theorem dedupCells_nil : dedupCells [] = [] := rfl

theorem mem_dedupCells (l : List (ℕ × ℕ)) (c : ℕ × ℕ) :
    c ∈ dedupCells l ↔ c ∈ l := by
  induction l with
  | nil => simp [dedupCells]
  | cons a t ih =>
    dsimp [dedupCells] at ih ⊢
    split_ifs with h
    · simp only [List.mem_cons]
      exact ⟨fun hc ↦ Or.inr (ih.1 hc), fun hc ↦ hc.elim (fun heq ↦ heq ▸ h) ih.2⟩
    · simp [ih]

private theorem nodup_dedupCells (l : List (ℕ × ℕ)) : (dedupCells l).Nodup := by
  induction l with
  | nil => simp [dedupCells]
  | cons a t ih =>
    dsimp [dedupCells] at ih ⊢
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.2 ⟨h, ih⟩

theorem length_dedupCells_dedupCells (l : List (ℕ × ℕ)) :
    (dedupCells (dedupCells l)).length = (dedupCells l).length := by
  classical
  have hset : (dedupCells (dedupCells l)).toFinset = (dedupCells l).toFinset := by
    ext c
    simp [mem_dedupCells]
  rw [← List.toFinset_card_of_nodup (nodup_dedupCells _),
    ← List.toFinset_card_of_nodup (nodup_dedupCells _), hset]

theorem length_dedupCells_append_le (S : Finset (ℕ × ℕ)) (l : List (ℕ × ℕ)) :
    (dedupCells (S.toList ++ l)).length ≤ S.card + (dedupCells l).length := by
  classical
  let U : Finset (ℕ × ℕ) := (dedupCells (S.toList ++ l)).toFinset
  let V : Finset (ℕ × ℕ) := (dedupCells l).toFinset
  have hU : U.card = (dedupCells (S.toList ++ l)).length :=
    List.toFinset_card_of_nodup (nodup_dedupCells _)
  have hV : V.card = (dedupCells l).length :=
    List.toFinset_card_of_nodup (nodup_dedupCells _)
  have hsub : U ⊆ S ∪ V := by
    intro c hc
    simp only [U, V, Finset.mem_union, List.mem_toFinset, mem_dedupCells, List.mem_append,
      Finset.mem_toList] at hc ⊢
    exact hc
  calc (dedupCells (S.toList ++ l)).length
      = U.card := hU.symm
    _ ≤ (S ∪ V).card := Finset.card_le_card hsub
    _ ≤ S.card + V.card := Finset.card_union_le S V
    _ = S.card + (dedupCells l).length := by rw [hV]

/-- Maximum first coordinate among a list of board cells (`0` if empty). -/
def maxFst (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun m c ↦ max m c.1) 0

private theorem fst_le_maxFst_aux (l : List (ℕ × ℕ)) (init : ℕ) :
    init ≤ l.foldl (fun m c ↦ max m c.1) init ∧
      ∀ c ∈ l, c.1 ≤ l.foldl (fun m c ↦ max m c.1) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rcases ih (max init a.1) with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, fun c hc ↦ ?_⟩
    rcases List.mem_cons.1 hc with rfl | ht
    · exact le_trans (le_max_right _ _) h1
    · exact h2 c ht

private theorem fst_le_maxFst {l : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ l) :
    c.1 ≤ maxFst l :=
  (fst_le_maxFst_aux l 0).2 c hc

/-- Number of indices `k < i` whose staircase cell `(ax + k, ay + k / f + j)` lies in `reds`. -/
def redCountBelow (reds : List (ℕ × ℕ)) (ax ay f j i : ℕ) : ℕ :=
  (List.range i).countP (fun k ↦ decide ((ax + k, ay + k / f + j) ∈ reds))

theorem redCountBelow_mono {reds : List (ℕ × ℕ)} {ax ay f j i₁ i₂ : ℕ}
    (h : i₁ ≤ i₂) :
    redCountBelow reds ax ay f j i₁ ≤ redCountBelow reds ax ay f j i₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [redCountBelow, List.range_add, List.countP_append]
  exact Nat.le_add_right _ _

private theorem redCountBelow_succ_of_mem {reds : List (ℕ × ℕ)} {ax ay f j i : ℕ}
    (h : (ax + i, ay + i / f + j) ∈ reds) :
    redCountBelow reds ax ay f j (i + 1) = redCountBelow reds ax ay f j i + 1 := by
  simp [redCountBelow, List.range_succ, h]

/-- Total number of red cells in staircase `A_j` anchored at `(ax, ay)` with step length `f`. -/
def staircaseRedCount (reds : List (ℕ × ℕ)) (ax ay f j : ℕ) : ℕ :=
  redCountBelow reds ax ay f j (maxFst reds + 1)

theorem redCountBelow_le_staircaseRedCount (reds : List (ℕ × ℕ)) (ax ay f j i : ℕ) :
    redCountBelow reds ax ay f j i ≤ staircaseRedCount reds ax ay f j := by
  dsimp [staircaseRedCount]
  rcases le_total i (maxFst reds + 1) with hi | hi
  · exact redCountBelow_mono hi
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [redCountBelow, List.range_add, List.countP_append]
    have hzero : (List.map (fun x ↦ maxFst reds + 1 + x) (List.range d)).countP
        (fun k ↦ decide ((ax + k, ay + k / f + j) ∈ reds)) = 0 := by
      rw [List.countP_eq_zero]
      intro k hk
      simp only [List.mem_map, List.mem_range, decide_eq_true_eq] at hk ⊢
      rcases hk with ⟨x, _, rfl⟩
      intro hmem
      have hle := fst_le_maxFst hmem
      omega
    omega

/-- Choose a staircase index `j < Δ` minimizing `staircaseRedCount reds ax ay f j`. -/
def bestStaircase (reds : List (ℕ × ℕ)) (ax ay f Δ : ℕ) : ℕ :=
  (List.range Δ).foldl
    (fun best j ↦
      if staircaseRedCount reds ax ay f j < staircaseRedCount reds ax ay f best
      then j else best)
    0

theorem bestStaircase_lt_and_le (reds : List (ℕ × ℕ)) (ax ay f Δ : ℕ) (hΔ : 0 < Δ) :
    bestStaircase reds ax ay f Δ < Δ ∧
      ∀ j < Δ, staircaseRedCount reds ax ay f (bestStaircase reds ax ay f Δ) ≤
        staircaseRedCount reds ax ay f j := by
  let cost (j : ℕ) : ℕ := staircaseRedCount reds ax ay f j
  suffices h : ∀ (l : List ℕ) (acc : ℕ), acc < Δ → (∀ x ∈ l, x < Δ) →
      l.foldl (fun best j ↦ if cost j < cost best then j else best) acc < Δ ∧
        cost (l.foldl (fun best j ↦ if cost j < cost best then j else best) acc) ≤ cost acc ∧
        ∀ x ∈ l, cost (l.foldl (fun best j ↦ if cost j < cost best then j else best) acc) ≤
          cost x by
    rcases h (List.range Δ) 0 hΔ (fun x hx ↦ List.mem_range.1 hx) with ⟨hlt, _, hmin⟩
    exact ⟨hlt, fun j hj ↦ hmin j (List.mem_range.2 hj)⟩
  intro l
  induction l with
  | nil =>
    intro acc hacc _
    exact ⟨hacc, le_rfl, fun x hx ↦ False.elim (List.not_mem_nil hx)⟩
  | cons a t ih =>
    intro acc hacc hl
    have ha : a < Δ := hl a List.mem_cons_self
    have ht : ∀ x ∈ t, x < Δ := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · rcases ih a ha ht with ⟨h1, h2, h3⟩
      refine ⟨h1, le_trans h2 (le_of_lt hlt), fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact h2
      · exact h3 x hxt
    · rcases ih acc hacc ht with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact le_trans h2 (not_lt.1 hlt)
      · exact h3 x hxt

private theorem card_filter_range_eq_countP (B : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range B).filter p).card = (List.range B).countP (fun k ↦ decide (p k)) := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      simp [h]
    · rw [ih]
      simp [h]

theorem staircaseRedCount_le_card_div (reds : List (ℕ × ℕ)) (ax ay f Δ j : ℕ)
    (hΔ : 0 < Δ)
    (hmin : ∀ j' < Δ, staircaseRedCount reds ax ay f j ≤ staircaseRedCount reds ax ay f j') :
    staircaseRedCount reds ax ay f j ≤ (dedupCells reds).length / Δ := by
  classical
  let B := maxFst reds + 1
  let S : Finset (ℕ × ℕ) := (dedupCells reds).toFinset
  have hScard : S.card = (dedupCells reds).length :=
    List.toFinset_card_of_nodup (nodup_dedupCells reds)
  let F : ℕ → Finset ℕ := fun j' ↦
    (Finset.range B).filter (fun k ↦ (ax + k, ay + k / f + j') ∈ reds)
  have hF_eq : ∀ j', (F j').card = staircaseRedCount reds ax ay f j' := fun j' ↦
    card_filter_range_eq_countP B (fun k ↦ (ax + k, ay + k / f + j') ∈ reds)
  let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (ax + p.2, ay + p.2 / f + p.1)
  have hinj : Set.InjOn g ((Finset.range Δ).sigma F : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h
    simp only [g, Prod.mk.injEq] at h
    have hk : k₁ = k₂ := by omega
    subst hk
    have hj : j₁ = j₂ := by omega
    subst hj
    rfl
  have himg : Set.MapsTo g ((Finset.range Δ).sigma F : Set (Σ _ : ℕ, ℕ)) (S : Set (ℕ × ℕ)) := by
    rintro ⟨j', k⟩ hjk
    simp only [Finset.coe_sigma, Finset.coe_range, Set.mem_sigma_iff, Finset.mem_coe, F,
      Finset.mem_filter, Finset.mem_range] at hjk
    simp only [S, Finset.mem_coe, List.mem_toFinset, mem_dedupCells, g]
    exact hjk.2.2
  have hsum_le : ∑ j' ∈ Finset.range Δ, (F j').card ≤ S.card := by
    rw [← Finset.card_sigma]
    exact Finset.card_le_card_of_injOn g himg hinj
  have hmul_le : Δ * staircaseRedCount reds ax ay f j ≤ (dedupCells reds).length := by
    calc Δ * staircaseRedCount reds ax ay f j
        = ∑ _j' ∈ Finset.range Δ, staircaseRedCount reds ax ay f j := by
            simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ j' ∈ Finset.range Δ, (F j').card := by
            refine Finset.sum_le_sum fun j' hj' ↦ ?_
            rw [hF_eq j']
            exact hmin j' (Finset.mem_range.1 hj')
      _ ≤ S.card := hsum_le
      _ = (dedupCells reds).length := hScard
  exact (Nat.le_div_iff_mul_le hΔ).2 (by simpa [Nat.mul_comm] using hmul_le)

private theorem primrec_dedupCells : Primrec dedupCells := by
  let step : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) → List (ℕ × ℕ) :=
    fun p ↦ if p.2.1 ∈ p.2.2 then p.2.2 else p.2.1 :: p.2.2
  have hmem : PrimrecRel (fun (x : ℕ × ℕ) (acc : List (ℕ × ℕ)) ↦ x ∈ acc) :=
    (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).swap.of_eq
      (fun x acc ↦ by simp)
  have hstep : Primrec step :=
    Primrec.ite
      (hmem.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr (Primrec.id (α := List (ℕ × ℕ)))
    (Primrec.const ([] : List (ℕ × ℕ))) (Primrec.to₂ hstep)

private theorem primrec_maxFst : Primrec maxFst :=
  Primrec.list_foldl (Primrec.id (α := List (ℕ × ℕ))) (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_max.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrec_listCountP {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).countP (p a) := by
  let g : α × β → Option β := fun q ↦ Option.guard (fun b ↦ p q.1 b = true) q.2
  have hg : Primrec g :=
    Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const (none : Option β))
  refine (Primrec.list_length.comp (Primrec.listFilterMap hf (Primrec.to₂ hg))).of_eq fun a ↦ ?_
  rw [List.countP_eq_length_filter, ← List.filterMap_eq_filter]
  rfl

private theorem primrec_listReplicate {α : Type*} [Primcodable α] (a : α) :
    Primrec (fun n : ℕ ↦ List.replicate n a) := by
  let step : ℕ × List α → List α := fun p ↦ a :: p.2
  have hstep : Primrec step := Primrec.list_cons.comp (Primrec.const a) Primrec.snd
  refine (Primrec.nat_rec₁ ([] : List α) (Primrec.to₂ hstep)).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [step, List.replicate_succ, ih]

private theorem primrec_staircaseRedCount (f : ℕ) :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ × ℕ ↦
      staircaseRedCount q.1 q.2.1 q.2.2.1 f q.2.2.2 := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ × ℕ
  have hreds : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hax : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hbound : Primrec fun q : Q ↦ maxFst q.1 + 1 := Primrec.succ.comp (primrec_maxFst.comp hreds)
  have hpred : Primrec₂ fun (q : Q) (k : ℕ) ↦
      decide ((q.2.1 + k, q.2.2.1 + k / f + q.2.2.2) ∈ q.1) := by
    change Primrec fun p : Q × ℕ ↦
      decide ((p.1.2.1 + p.2, p.1.2.2.1 + p.2 / f + p.1.2.2.2) ∈ p.1.1)
    have hx : Primrec fun p : Q × ℕ ↦ p.1.2.1 + p.2 :=
      Primrec.nat_add.comp (hax.comp Primrec.fst) Primrec.snd
    have hy : Primrec fun p : Q × ℕ ↦ p.1.2.2.1 + p.2 / f + p.1.2.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (hay.comp Primrec.fst)
          (Primrec.nat_div.comp Primrec.snd (Primrec.const f)))
        (hj.comp Primrec.fst)
    have hmem : PrimrecRel (fun (l : List (ℕ × ℕ)) (c : ℕ × ℕ) ↦ c ∈ l) :=
      (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).of_eq (fun l c ↦ by simp)
    exact hmem.decide.comp (hreds.comp Primrec.fst) (Primrec.pair hx hy)
  exact primrec_listCountP (Primrec.list_range.comp hbound) hpred

private theorem primrec_bestStaircase (f Δ : ℕ) :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ ↦ bestStaircase q.1 q.2.1 q.2.2 f Δ := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ
  let cost : Q → ℕ → ℕ := fun q j ↦ staircaseRedCount q.1 q.2.1 q.2.2 f j
  have hcost : Primrec₂ cost := by
    change Primrec fun p : Q × ℕ ↦ staircaseRedCount p.1.1 p.1.2.1 p.1.2.2 f p.2
    exact (primrec_staircaseRedCount f).comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
  let step : Q × ℕ × ℕ → ℕ :=
    fun p ↦ if cost p.1 p.2.2 < cost p.1 p.2.1 then p.2.2 else p.2.1
  have hstep : Primrec step :=
    Primrec.ite
      (Primrec.nat_lt.comp
        (hcost.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (hcost.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.const (List.range Δ)) (Primrec.const 0) (Primrec.to₂ hstep)

theorem div_add_div_le_div (a b c : ℕ) (hc : 0 < c) :
    a / c + b / c ≤ (a + b) / c :=
  (Nat.le_div_iff_mul_le hc).2
    (by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c))

private theorem div_succ_of_mod_eq_zero {i f : ℕ} (hf : 0 < f) (h : (i + 1) % f = 0) :
    (i + 1) / f = i / f + 1 := by
  have hmod_lt : i % f < f := Nat.mod_lt i hf
  have hadd_mod : (i % f + 1) % f = 0 := by simpa [Nat.add_mod] using h
  have hrem : i % f + 1 = f := by
    by_contra hne
    have hlt : i % f + 1 < f := by omega
    rw [Nat.mod_eq_of_lt hlt] at hadd_mod
    omega
  calc (i + 1) / f
      = ((i / f) * f + (i % f + 1)) / f := by rw [← Nat.add_assoc, Nat.div_add_mod']
    _ = ((i / f + 1) * f) / f := by rw [hrem, Nat.add_mul, Nat.one_mul]
    _ = i / f + 1 := Nat.mul_div_left _ hf

private theorem div_succ_of_mod_ne_zero {i f : ℕ} (hf : 0 < f) (h : (i + 1) % f ≠ 0) :
    (i + 1) / f = i / f := by
  have hmod_lt : i % f < f := Nat.mod_lt i hf
  have hadd_mod : (i % f + 1) % f ≠ 0 := by simpa [Nat.add_mod] using h
  have hlt : i % f + 1 < f := by
    by_contra hge
    have heq : i % f + 1 = f := by omega
    rw [heq, Nat.mod_self] at hadd_mod
    exact hadd_mod rfl
  calc (i + 1) / f
      = (f * (i / f) + (i % f + 1)) / f := by
          rw [Nat.mul_comm f (i / f), ← Nat.add_assoc, Nat.div_add_mod']
    _ = i / f + (i % f + 1) / f := Nat.mul_add_div hf _ _
    _ = i / f := by rw [Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem diag_step_bound {f δV δH δA j : ℕ} (hf : 1 < f)
    (h : δV ≤ (δH + δV + δA) / f + j) :
    δV ≤ (2 * (δH + δA)) / f + 2 * j := by
  have hf0 : 0 < f := by omega
  have hmul1 : f * δV ≤ f * ((δH + δV + δA) / f + j) := Nat.mul_le_mul_left f h
  rw [Nat.mul_add] at hmul1
  have hdiv : f * ((δH + δV + δA) / f) ≤ δH + δV + δA := Nat.mul_div_le _ f
  have hmul2 : f * δV ≤ δH + δV + δA + f * j := le_trans hmul1 (Nat.add_le_add_right hdiv _)
  have hsub : (f - 1) * δV ≤ δH + δA + f * j := by
    have h1 : f * δV = (f - 1) * δV + δV := by
      calc f * δV = ((f - 1) + 1) * δV := by rw [Nat.sub_add_cancel (by omega)]
        _ = (f - 1) * δV + δV := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hf2 : f ≤ 2 * (f - 1) := by omega
  have hmul3 : f * δV ≤ 2 * (δH + δA) + f * (2 * j) := by
    calc f * δV ≤ (2 * (f - 1)) * δV := Nat.mul_le_mul_right δV hf2
      _ = 2 * ((f - 1) * δV) := by rw [Nat.mul_assoc]
      _ ≤ 2 * (δH + δA + f * j) := Nat.mul_le_mul_left 2 hsub
      _ = 2 * (δH + δA) + f * (2 * j) := by ring
  calc δV = (f * δV) / f := (Nat.mul_div_right δV hf0).symm
    _ ≤ (2 * (δH + δA) + f * (2 * j)) / f := Nat.div_le_div_right hmul3
    _ = (2 * (δH + δA)) / f + 2 * j := Nat.add_mul_div_left _ _ hf0

private theorem natSqrt_bounds (r p f : ℕ) (hf : 0 < f) (hr : 0 < r) (hp : 0 < p) :
    (Nat.sqrt (r * p / f) : ℝ) * (p : ℝ) ≤ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
      (p : ℝ) * ((r * p / (Nat.sqrt (r * p / f) + 1) : ℕ) : ℝ) <
        Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 * f) := by
  have hfR : (0 : ℝ) < f := Nat.cast_pos.2 hf
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine ⟨?_, ?_⟩
  · have hsq : Nat.sqrt (r * p / f) ^ 2 ≤ r * p / f := Nat.sqrt_le' (r * p / f)
    have hdiv : ((r * p / f : ℕ) : ℝ) ≤ (r : ℝ) * p / f := by
      rw [le_div_iff₀ hfR]
      exact_mod_cast Nat.div_mul_le_self (r * p) f
    have hsqR : ((Nat.sqrt (r * p / f) : ℝ)) ^ 2 ≤ (r : ℝ) * p / f := by
      have : ((Nat.sqrt (r * p / f) ^ 2 : ℕ) : ℝ) ≤ (r * p / f : ℕ) := by exact_mod_cast hsq
      push_cast at this
      exact le_trans this hdiv
    refine Real.le_sqrt_of_sq_le ?_
    calc ((Nat.sqrt (r * p / f) : ℝ) * p) ^ 2
        = (Nat.sqrt (r * p / f) : ℝ) ^ 2 * (p : ℝ) ^ 2 := by ring
      _ ≤ ((r : ℝ) * p / f) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsqR (sq_nonneg _)
      _ = (r : ℝ) * (p : ℝ) ^ 3 / f := by ring
  · set Δ := Nat.sqrt (r * p / f) + 1
    have hΔR : (0 : ℝ) < Δ := Nat.cast_pos.2 (Nat.succ_pos _)
    have hlt_sq : r * p / f < Δ * Δ := by simpa [sq, Δ] using Nat.lt_succ_sqrt' (r * p / f)
    have hrp_lt : r * p < Δ * Δ * f := by
      have h1 : r * p / f + 1 ≤ Δ * Δ := hlt_sq
      calc r * p
          = (r * p / f) * f + r * p % f := (Nat.div_add_mod' (r * p) f).symm
        _ < (r * p / f + 1) * f := by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.add_lt_add_left (Nat.mod_lt (r * p) hf) _
        _ ≤ Δ * Δ * f := Nat.mul_le_mul_right f h1
    have hrp_ltR : (r : ℝ) * p < (Δ : ℝ) ^ 2 * f := by
      have : ((r * p : ℕ) : ℝ) < ((Δ * Δ * f : ℕ) : ℝ) := by exact_mod_cast hrp_lt
      push_cast at this
      linarith [show (Δ : ℝ) ^ 2 * f = (Δ : ℝ) * Δ * f by ring]
    have hdiv_le : ((r * p / Δ : ℕ) : ℝ) ≤ (r : ℝ) * p / Δ := by
      rw [le_div_iff₀ hΔR]
      exact_mod_cast Nat.div_mul_le_self (r * p) Δ
    refine Real.lt_sqrt_of_sq_lt ?_
    have h1 : (p : ℝ) * ((r * p / Δ : ℕ) : ℝ) ≤ (r : ℝ) * (p : ℝ) ^ 2 / Δ := by
      calc (p : ℝ) * ((r * p / Δ : ℕ) : ℝ)
          ≤ (p : ℝ) * ((r : ℝ) * p / Δ) := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hpR)
        _ = (r : ℝ) * (p : ℝ) ^ 2 / Δ := by ring
    have h2 : ((p : ℝ) * ((r * p / Δ : ℕ) : ℝ)) ^ 2 ≤ ((r : ℝ) * (p : ℝ) ^ 2 / Δ) ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ (p : ℝ) * ((r * p / Δ : ℕ) : ℝ) by positivity]) h1
    have h3 : ((r : ℝ) * (p : ℝ) ^ 2 / Δ) ^ 2 < (r : ℝ) * (p : ℝ) ^ 3 * f := by
      have hnum : (r : ℝ) ^ 2 * (p : ℝ) ^ 4 < ((r : ℝ) * (p : ℝ) ^ 3 * f) * (Δ : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_left hrp_ltR (by positivity : 0 < (r : ℝ) * (p : ℝ) ^ 3)
        linarith [show (r : ℝ) * (p : ℝ) ^ 3 * ((r : ℝ) * p) = (r : ℝ) ^ 2 * (p : ℝ) ^ 4 by ring,
          show (r : ℝ) * (p : ℝ) ^ 3 * ((Δ : ℝ) ^ 2 * f) =
            ((r : ℝ) * (p : ℝ) ^ 3 * f) * (Δ : ℝ) ^ 2 by ring]
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hΔR)]
      convert hnum using 1
      ring
    exact lt_of_le_of_lt h2 h3

theorem red_bob_budget_real_bound (useDiag : Bool) (r p f mv mh kv kh bh bv : ℕ)
    (hf : 0 < f) (hr : 0 < r) (hp : 0 < p)
    (hbh : bh ≤ p * (r * p / (Nat.sqrt (r * p / f) + 1)) + mv * f)
    (hbv : bv ≤ ((if useDiag then 2 else 1) * (bh + mh)) / f +
      (if useDiag then 2 else 1) * (p * Nat.sqrt (r * p / f)))
    (hkh : (kh : ℝ) / f - mv ≥ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f))
    (hkv : (kv : ℝ) - (if useDiag then 2 else 1) * mv -
      (if useDiag then 2 else 1) * (mh : ℝ) / f ≥
      (if useDiag then 4 else 2) * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f)) :
    bv ≤ kv ∧ bh ≤ kh := by
  have hfR : (0 : ℝ) < f := Nat.cast_pos.2 hf
  obtain ⟨hsqrt_le, hlt⟩ := natSqrt_bounds r p f hf hr hp
  have hsqrt_le' : (p : ℝ) * (Nat.sqrt (r * p / f) : ℝ) ≤
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) := by
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) := Real.sqrt_nonneg _
  set Δ := Nat.sqrt (r * p / f) + 1
  have hsqrt_eq : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 * f) =
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    field_simp
    rw [Real.sq_sqrt (le_of_lt hfR)]
  have hbh_ltR : (bh : ℝ) < Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f + (mv : ℝ) * f := by
    have h1 : (bh : ℝ) ≤ (p : ℝ) * ((r * p / Δ : ℕ) : ℝ) + (mv : ℝ) * f := by exact_mod_cast hbh
    linarith
  have hkh_mul : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f + (mv : ℝ) * f ≤ kh := by
    have h1 : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f ≤ ((kh : ℝ) / f - mv) * f :=
      mul_le_mul_of_nonneg_right hkh (le_of_lt hfR)
    have h2 : ((kh : ℝ) / f - mv) * f = (kh : ℝ) - (mv : ℝ) * f := by field_simp
    linarith
  have hbh_le : bh ≤ kh := by exact_mod_cast (by linarith : (bh : ℝ) ≤ kh)
  have hbase_lt : ((bh : ℝ) + mh) / f + (p : ℝ) * (Nat.sqrt (r * p / f) : ℝ) <
      2 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) + mv + (mh : ℝ) / f := by
    have h1 : ((bh : ℝ) + mh) / f <
        (Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f + (mv : ℝ) * f + mh) / f :=
      div_lt_div_of_pos_right (by linarith) hfR
    have h2 : (Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) * f + (mv : ℝ) * f + mh) / f =
        Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) + mv + (mh : ℝ) / f := by field_simp
    linarith
  refine ⟨?_, hbh_le⟩
  cases useDiag
  · have hdivR : (((1 * (bh + mh)) / f : ℕ) : ℝ) ≤ ((bh : ℝ) + mh) / f := by
      rw [le_div_iff₀ hfR]
      exact_mod_cast (by simpa using Nat.div_mul_le_self (bh + mh) f)
    have hbvR : (bv : ℝ) ≤ (((1 * (bh + mh)) / f : ℕ) : ℝ) +
        (p : ℝ) * (Nat.sqrt (r * p / f) : ℝ) := by
      have : (bv : ℝ) ≤
          (((1 * (bh + mh)) / f + 1 * (p * Nat.sqrt (r * p / f)) : ℕ) : ℝ) := by
        exact_mod_cast hbv
      push_cast at this
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hkv
    exact_mod_cast (by linarith : (bv : ℝ) ≤ kv)
  · have hdivR : (((2 * (bh + mh)) / f : ℕ) : ℝ) ≤ 2 * (((bh : ℝ) + mh) / f) := by
      rw [mul_div_assoc', le_div_iff₀ hfR]
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (2 * (bh + mh)) f)
    have hbvR : (bv : ℝ) ≤ (((2 * (bh + mh)) / f : ℕ) : ℝ) +
        2 * ((p : ℝ) * (Nat.sqrt (r * p / f) : ℝ)) := by
      have : (bv : ℝ) ≤
          (((2 * (bh + mh)) / f + 2 * (p * Nat.sqrt (r * p / f)) : ℕ) : ℝ) := by
        exact_mod_cast hbv
      push_cast at this
      linarith
    simp only [↓reduceIte] at hkv
    rw [mul_div_assoc] at hkv
    exact_mod_cast (by linarith : (bv : ℝ) ≤ kv)

theorem monotone_prod_stabilizes (pos : ℕ → ℕ × ℕ) (Bx By : ℕ)
    (hmono : ∀ t, (pos t).1 ≤ (pos (t + 1)).1 ∧ (pos t).2 ≤ (pos (t + 1)).2)
    (hbdd : ∀ t, (pos t).1 ≤ Bx ∧ (pos t).2 ≤ By) :
    ∃ T, ∀ t ≥ T, pos t = pos T := by
  classical
  have hle : ∀ {a b}, a ≤ b → (pos a).1 ≤ (pos b).1 ∧ (pos a).2 ≤ (pos b).2 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      exact ⟨le_trans ih.1 (hmono (a + d)).1, le_trans ih.2 (hmono (a + d)).2⟩
  let vals : Finset ℕ :=
    (Finset.range (Bx + By + 1)).filter (fun m ↦ ∃ t, (pos t).1 + (pos t).2 = m)
  have hne : vals.Nonempty := ⟨(pos 0).1 + (pos 0).2, Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.add_le_add (hbdd 0).1 (hbdd 0).2)), ⟨0, rfl⟩⟩⟩
  have hmax_mem : vals.max' hne ∈ vals := Finset.max'_mem vals hne
  obtain ⟨T, hT⟩ := (Finset.mem_filter.1 hmax_mem).2
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_mem : (pos t).1 + (pos t).2 ∈ vals := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.add_le_add (hbdd t).1 (hbdd t).2)), ⟨t, rfl⟩⟩
  have hsum_le : (pos t).1 + (pos t).2 ≤ (pos T).1 + (pos T).2 :=
    hT ▸ Finset.le_max' vals _ ht_mem
  have h1 := (hle ht).1
  have h2 := (hle ht).2
  ext <;> omega

theorem exists_eventually_not_of_filter_card_le (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hbdd : ∀ N : ℕ, ((Finset.range N).filter P).card ≤ B) :
    ∃ T : ℕ, ∀ t ≥ T, ¬ P t := by
  classical
  let F : ℕ → Finset ℕ := fun N ↦ (Finset.range N).filter P
  let vals : Finset ℕ := (Finset.range (B + 1)).filter (fun m ↦ ∃ N, (F N).card = m)
  have hne : vals.Nonempty := ⟨0, Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.succ_pos _), ⟨0, by simp [F]⟩⟩⟩
  obtain ⟨T, hT⟩ := (Finset.mem_filter.1 (Finset.max'_mem vals hne)).2
  refine ⟨T, fun t ht hPt ↦ ?_⟩
  have hsub : F T ⊆ F (t + 1) :=
    Finset.filter_subset_filter P (Finset.range_mono (by omega))
  have hmem : t ∈ F (t + 1) ∧ t ∉ F T := by
    simp only [F, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_self t, hPt⟩, fun h ↦ by omega⟩
  have hlt_card : (F T).card < (F (t + 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ⟨t, hmem.1, hmem.2⟩)
  have ht1_mem : (F (t + 1)).card ∈ vals := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hbdd (t + 1))), ⟨t + 1, rfl⟩⟩
  have hle_max : (F (t + 1)).card ≤ (F T).card := hT ▸ Finset.le_max' vals _ ht1_mem
  omega

/-! ### Unified Staircase Strategy and Primitive Recursiveness -/

/-- Tuple representation of a staircase game state for primitive recursive encoding. -/
abbrev RedGameStateTuple :=
  (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) × Option (ℕ × ℕ) ×
    Bool × Option Bool × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Unified observable state for the parameterized staircase game (`useDiag = false` for
axis-parallel moves, `useDiag = true` for horizontal and diagonal moves). -/
structure GenGameState where
  /-- Current token cell `(x, y)`. -/
  pos : ℕ × ℕ
  /-- Token cell before Alice's shift on the current turn. -/
  prevPos : ℕ × ℕ
  /-- Accumulated red cells declared so far. -/
  redCells : List (ℕ × ℕ)
  /-- Anchor cell `(ax, ay)` of the active staircase family, or `none` before first declaration. -/
  anchor : Option (ℕ × ℕ)
  /-- Whether Alice made a red declaration on the current turn. -/
  declThisTurn : Bool
  /-- Alice's shift on the current turn. -/
  lastAliceShift : Option Bool
  /-- Total vertical (or diagonal) shifts made by Bob so far. -/
  bobVert : ℕ
  /-- Total horizontal shifts made by Bob so far. -/
  bobHoriz : ℕ
  /-- Total up shifts made by Alice so far. -/
  aliceUp : ℕ
  /-- Total right shifts made by Alice so far. -/
  aliceRight : ℕ
  /-- Total red declarations made by Alice so far. -/
  declCount : ℕ
  deriving DecidableEq

/-- Equivalence between `GenGameState` and `RedGameStateTuple`. -/
def genGameStateEquiv : GenGameState ≃ RedGameStateTuple where
  toFun s := (s.pos, s.prevPos, s.redCells, s.anchor, s.declThisTurn, s.lastAliceShift,
    s.bobVert, s.bobHoriz, s.aliceUp, s.aliceRight, s.declCount)
  invFun t :=
    { pos := t.1, prevPos := t.2.1, redCells := t.2.2.1, anchor := t.2.2.2.1
      declThisTurn := t.2.2.2.2.1, lastAliceShift := t.2.2.2.2.2.1
      bobVert := t.2.2.2.2.2.2.1, bobHoriz := t.2.2.2.2.2.2.2.1
      aliceUp := t.2.2.2.2.2.2.2.2.1, aliceRight := t.2.2.2.2.2.2.2.2.2.1
      declCount := t.2.2.2.2.2.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv t := by rfl

instance : Primcodable GenGameState :=
  Primcodable.ofEquiv RedGameStateTuple genGameStateEquiv

/-- Initial state of the unified staircase game. -/
def initGenGameState : GenGameState where
  pos := (0, 0)
  prevPos := (0, 0)
  redCells := []
  anchor := none
  declThisTurn := false
  lastAliceShift := none
  bobVert := 0
  bobHoriz := 0
  aliceUp := 0
  aliceRight := 0
  declCount := 0

theorem initGenGameState_def :
    initGenGameState =
      { pos := (0, 0), prevPos := (0, 0), redCells := [], anchor := none
        declThisTurn := false, lastAliceShift := none, bobVert := 0, bobHoriz := 0
        aliceUp := 0, aliceRight := 0, declCount := 0 } := rfl

/-- Apply Bob's move list (`true` = vertical/diagonal depending on `useDiag`, `false` = right). -/
def applyGenBobMoves (useDiag : Bool) (pos : ℕ × ℕ) (moves : List Bool) : ℕ × ℕ :=
  moves.foldl
    (fun p b ↦ if b then (if useDiag then p.1 + 1 else p.1, p.2 + 1) else (p.1 + 1, p.2))
    pos

@[simp]
theorem applyGenBobMoves_nil (useDiag : Bool) (pos : ℕ × ℕ) :
    applyGenBobMoves useDiag pos [] = pos := rfl

theorem applyGenBobMoves_eq_add_count (useDiag : Bool) (pos : ℕ × ℕ) (ms : List Bool) :
    applyGenBobMoves useDiag pos ms =
      (pos.1 + ms.count false + (if useDiag then ms.count true else 0),
       pos.2 + ms.count true) := by
  induction ms generalizing pos with
  | nil => simp [applyGenBobMoves]
  | cons b ms ih =>
    cases b <;> cases useDiag
    · simp only [applyGenBobMoves, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih]
      ext <;> simp; omega
    · simp only [applyGenBobMoves, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih]
      ext <;> simp; omega
    · simp only [applyGenBobMoves, List.foldl_cons, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      rw [ih]
      ext <;> simp; omega
    · simp only [applyGenBobMoves, List.foldl_cons, ↓reduceIte] at ih ⊢
      rw [ih]
      ext <;> simp <;> omega

theorem applyGenBobMoves_append (useDiag : Bool) (pos : ℕ × ℕ) (ms₁ ms₂ : List Bool) :
    applyGenBobMoves useDiag pos (ms₁ ++ ms₂) =
      applyGenBobMoves useDiag (applyGenBobMoves useDiag pos ms₁) ms₂ :=
  List.foldl_append

/-- Advance the unified staircase game by one turn. -/
noncomputable def stepGenGame (useDiag : Bool) (aliceMove : AliceRedMove)
    (strat : GenGameState → List Bool) (s : GenGameState) : GenGameState :=
  let pos1 := applyAliceShift s.pos aliceMove.shift
  let red1 := match aliceMove.redDecl with
    | none => s.redCells
    | some S => dedupCells (S.toList ++ s.redCells)
  let anchor1 := if aliceMove.redDecl.isSome then some pos1 else s.anchor
  let sMid : GenGameState :=
    { pos := pos1, prevPos := s.pos, redCells := red1, anchor := anchor1
      declThisTurn := aliceMove.redDecl.isSome, lastAliceShift := aliceMove.shift
      bobVert := s.bobVert, bobHoriz := s.bobHoriz
      aliceUp := s.aliceUp + if aliceMove.shift = some true then 1 else 0
      aliceRight := s.aliceRight + if aliceMove.shift = some false then 1 else 0
      declCount := s.declCount + if aliceMove.redDecl.isSome then 1 else 0 }
  let moves := strat sMid
  { sMid with
    pos := applyGenBobMoves useDiag sMid.pos moves
    bobVert := sMid.bobVert + moves.count true
    bobHoriz := sMid.bobHoriz + moves.count false }

theorem stepGenGame_def (useDiag : Bool) (aliceMove : AliceRedMove)
    (strat : GenGameState → List Bool) (s : GenGameState) :
    stepGenGame useDiag aliceMove strat s =
      let pos1 := applyAliceShift s.pos aliceMove.shift
      let red1 := match aliceMove.redDecl with
        | none => s.redCells
        | some S => dedupCells (S.toList ++ s.redCells)
      let anchor1 := if aliceMove.redDecl.isSome then some pos1 else s.anchor
      let sMid : GenGameState :=
        { pos := pos1, prevPos := s.pos, redCells := red1, anchor := anchor1
          declThisTurn := aliceMove.redDecl.isSome, lastAliceShift := aliceMove.shift
          bobVert := s.bobVert, bobHoriz := s.bobHoriz
          aliceUp := s.aliceUp + if aliceMove.shift = some true then 1 else 0
          aliceRight := s.aliceRight + if aliceMove.shift = some false then 1 else 0
          declCount := s.declCount + if aliceMove.redDecl.isSome then 1 else 0 }
      let moves := strat sMid
      { sMid with
        pos := applyGenBobMoves useDiag sMid.pos moves
        bobVert := sMid.bobVert + moves.count true
        bobHoriz := sMid.bobHoriz + moves.count false } := rfl

/-- Execute the unified staircase game for `t` turns. -/
noncomputable def playGenGame (useDiag : Bool) (alice : ℕ → AliceRedMove)
    (strat : GenGameState → List Bool) : ℕ → GenGameState
  | 0 => initGenGameState
  | t + 1 => stepGenGame useDiag (alice t) strat (playGenGame useDiag alice strat t)

@[simp]
theorem playGenGame_zero (useDiag : Bool) (alice : ℕ → AliceRedMove)
    (strat : GenGameState → List Bool) :
    playGenGame useDiag alice strat 0 = initGenGameState := rfl

@[simp]
theorem playGenGame_succ (useDiag : Bool) (alice : ℕ → AliceRedMove)
    (strat : GenGameState → List Bool) (t : ℕ) :
    playGenGame useDiag alice strat (t + 1) =
      stepGenGame useDiag (alice t) strat (playGenGame useDiag alice strat t) := rfl

/-- One backward-induction step for staircase red-cell avoidance. -/
def genAvoidStep (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j i : ℕ)
    (ans1 ans2 : ℕ × List Bool) : ℕ × List Bool :=
  if (ax + i, ay + i / f + j) ∈ reds then
    if (i + 1) % f == 0 then
      ((if useDiag then ans2.1 else ans1.1),
       false :: true :: (if useDiag then ans2.2 else ans1.2))
    else
      (ans1.1, false :: ans1.2)
  else
    (i, [])

/-- Definitional characterization of `genAvoidStep`. -/
theorem genAvoidStep_def (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j i : ℕ)
    (ans1 ans2 : ℕ × List Bool) :
    genAvoidStep useDiag reds ax ay f j i ans1 ans2 =
      if (ax + i, ay + i / f + j) ∈ reds then
        if (i + 1) % f == 0 then
          ((if useDiag then ans2.1 else ans1.1),
           false :: true :: (if useDiag then ans2.2 else ans1.2))
        else
          (ans1.1, false :: ans1.2)
      else
        (i, []) := by rfl

/-- Two-step sliding recurrence for staircase red-cell avoidance. -/
def genAvoidPairAux (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j fuel i₀ : ℕ) :
    ℕ → (ℕ × List Bool) × (ℕ × List Bool) :=
  Nat.rec (motive := fun _ ↦ (ℕ × List Bool) × (ℕ × List Bool))
    ((i₀ + fuel, []), (i₀ + fuel + 1, []))
    (fun k ih ↦
      let p := i₀ + (fuel - (k + 1))
      (genAvoidStep useDiag reds ax ay f j p ih.1 ih.2, ih.1))

/-- Bounded-fuel staircase red-cell avoidance moves starting from index `i₀`. -/
def genAvoidMoves (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j fuel i₀ : ℕ) :
    ℕ × List Bool :=
  (genAvoidPairAux useDiag reds ax ay f j fuel i₀ fuel).1

private theorem genAvoidMoves_zero (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j i₀ : ℕ) :
    genAvoidMoves useDiag reds ax ay f j 0 i₀ = (i₀, []) := rfl

private theorem genAvoidPairAux_shift (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j : ℕ) :
    ∀ fuel i₀ k, k ≤ fuel →
      genAvoidPairAux useDiag reds ax ay f j (fuel + 1) i₀ k =
        genAvoidPairAux useDiag reds ax ay f j fuel (i₀ + 1) k := by
  intro fuel i₀ k hk
  induction k with
  | zero =>
    dsimp [genAvoidPairAux]
    have h1 : i₀ + (fuel + 1) = i₀ + 1 + fuel := by omega
    rw [h1]
  | succ k ih =>
    have hk' : k ≤ fuel := Nat.le_of_succ_le hk
    change (genAvoidStep useDiag reds ax ay f j (i₀ + ((fuel + 1) - (k + 1)))
        (genAvoidPairAux useDiag reds ax ay f j (fuel + 1) i₀ k).1
        (genAvoidPairAux useDiag reds ax ay f j (fuel + 1) i₀ k).2,
      (genAvoidPairAux useDiag reds ax ay f j (fuel + 1) i₀ k).1) =
      (genAvoidStep useDiag reds ax ay f j ((i₀ + 1) + (fuel - (k + 1)))
        (genAvoidPairAux useDiag reds ax ay f j fuel (i₀ + 1) k).1
        (genAvoidPairAux useDiag reds ax ay f j fuel (i₀ + 1) k).2,
      (genAvoidPairAux useDiag reds ax ay f j fuel (i₀ + 1) k).1)
    rw [ih hk']
    have hidx : i₀ + ((fuel + 1) - (k + 1)) = (i₀ + 1) + (fuel - (k + 1)) := by omega
    rw [hidx]

private theorem genAvoidMoves_one (useDiag : Bool) (reds : List (ℕ × ℕ)) (ax ay f j i₀ : ℕ) :
    genAvoidMoves useDiag reds ax ay f j 1 i₀ =
      genAvoidStep useDiag reds ax ay f j i₀ (i₀ + 1, []) (i₀ + 2, []) := rfl

private theorem genAvoidMoves_succ_succ (useDiag : Bool) (reds : List (ℕ × ℕ))
    (ax ay f j m i₀ : ℕ) :
    genAvoidMoves useDiag reds ax ay f j (m + 2) i₀ =
      genAvoidStep useDiag reds ax ay f j i₀
        (genAvoidMoves useDiag reds ax ay f j (m + 1) (i₀ + 1))
        (genAvoidMoves useDiag reds ax ay f j m (i₀ + 2)) := by
  dsimp [genAvoidMoves]
  have h1 : genAvoidPairAux useDiag reds ax ay f j (m + 2) i₀ (m + 1) =
      genAvoidPairAux useDiag reds ax ay f j (m + 1) (i₀ + 1) (m + 1) :=
    genAvoidPairAux_shift useDiag reds ax ay f j (m + 1) i₀ (m + 1) le_rfl
  have h2 : genAvoidPairAux useDiag reds ax ay f j (m + 1) (i₀ + 1) m =
      genAvoidPairAux useDiag reds ax ay f j m (i₀ + 2) m :=
    genAvoidPairAux_shift useDiag reds ax ay f j m (i₀ + 1) m le_rfl
  change (genAvoidStep useDiag reds ax ay f j (i₀ + ((m + 2) - (m + 2)))
      (genAvoidPairAux useDiag reds ax ay f j (m + 2) i₀ (m + 1)).1
      (genAvoidPairAux useDiag reds ax ay f j (m + 2) i₀ (m + 1)).2) = _
  rw [h1]
  have hidx : i₀ + ((m + 2) - (m + 2)) = i₀ := by omega
  rw [hidx]
  have h2' : (genAvoidPairAux useDiag reds ax ay f j (m + 1) (i₀ + 1) (m + 1)).2 =
      (genAvoidPairAux useDiag reds ax ay f j m (i₀ + 2) m).1 := by
    change (genAvoidPairAux useDiag reds ax ay f j (m + 1) (i₀ + 1) m).1 =
      (genAvoidPairAux useDiag reds ax ay f j m (i₀ + 2) m).1
    rw [h2]
  rw [h2']

private theorem genAvoidStep_spec (useDiag : Bool) (reds : List (ℕ × ℕ))
    (ax ay f j i₀ : ℕ) (hf : (if useDiag then 1 else 0) < f)
    (hmem : (ax + i₀, ay + i₀ / f + j) ∈ reds)
    (ans1 ans2 : ℕ × List Bool)
    (h1 : i₀ + 1 ≤ ans1.1 ∧ (ax + ans1.1, ay + ans1.1 / f + j) ∉ reds ∧
      ans1.2.count false ≤
        redCountBelow reds ax ay f j ans1.1 - redCountBelow reds ax ay f j (i₀ + 1) ∧
      applyGenBobMoves useDiag (ax + (i₀ + 1), ay + (i₀ + 1) / f + j) ans1.2 =
        (ax + ans1.1, ay + ans1.1 / f + j))
    (h2 : (if useDiag then i₀ + 2 else i₀ + 1) ≤
        (if useDiag then ans2.1 else ans1.1) ∧
      (ax + (if useDiag then ans2.1 else ans1.1),
       ay + (if useDiag then ans2.1 else ans1.1) / f + j) ∉ reds ∧
      (if useDiag then ans2.2 else ans1.2).count false ≤
        redCountBelow reds ax ay f j (if useDiag then ans2.1 else ans1.1) -
          redCountBelow reds ax ay f j (if useDiag then i₀ + 2 else i₀ + 1) ∧
      applyGenBobMoves useDiag
        (ax + (if useDiag then i₀ + 2 else i₀ + 1),
         ay + (if useDiag then i₀ + 2 else i₀ + 1) / f + j)
        (if useDiag then ans2.2 else ans1.2) =
        (ax + (if useDiag then ans2.1 else ans1.1),
         ay + (if useDiag then ans2.1 else ans1.1) / f + j)) :
    let res := genAvoidStep useDiag reds ax ay f j i₀ ans1 ans2
    i₀ ≤ res.1 ∧
      (ax + res.1, ay + res.1 / f + j) ∉ reds ∧
      res.2.count false ≤ redCountBelow reds ax ay f j res.1 - redCountBelow reds ax ay f j i₀ ∧
      applyGenBobMoves useDiag (ax + i₀, ay + i₀ / f + j) res.2 =
        (ax + res.1, ay + res.1 / f + j) := by
  have hf0 : 0 < f := by cases useDiag <;> omega
  dsimp only [genAvoidStep]
  simp only [hmem, ↓reduceIte]
  have hsucc := redCountBelow_succ_of_mem hmem
  by_cases hmod : (i₀ + 1) % f = 0
  · simp only [hmod, beq_self_eq_true, ↓reduceIte]
    set i₁ := if useDiag then i₀ + 2 else i₀ + 1
    set a1 := if useDiag then ans2.1 else ans1.1
    set a2 := if useDiag then ans2.2 else ans1.2
    have hi₁ : i₀ + 1 ≤ i₁ := by cases useDiag <;> dsimp [i₁] <;> omega
    have hmono1 : redCountBelow reds ax ay f j (i₀ + 1) ≤ redCountBelow reds ax ay f j i₁ :=
      redCountBelow_mono hi₁
    have hmono2 : redCountBelow reds ax ay f j i₁ ≤ redCountBelow reds ax ay f j a1 :=
      redCountBelow_mono h2.1
    have hcnt : (false :: true :: a2).count false = a2.count false + 1 := by simp
    have hdiv_step : i₁ / f = i₀ / f + 1 := by
      have hd1 := div_succ_of_mod_eq_zero hf0 hmod
      cases useDiag
      · exact hd1
      · have hmod2 : ((i₀ + 1) + 1) % f ≠ 0 := by
          have hf2 : 1 < f := by simpa using hf
          rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hf2]
          exact Nat.one_ne_zero
        rw [show i₁ = (i₀ + 1) + 1 by rfl, div_succ_of_mod_ne_zero hf0 hmod2, hd1]
    have hpos_step : applyGenBobMoves useDiag (ax + i₀, ay + i₀ / f + j) [false, true] =
        (ax + i₁, ay + i₁ / f + j) := by
      rw [hdiv_step]
      cases useDiag <;> simp [applyGenBobMoves, i₁] <;> omega
    refine ⟨by omega, h2.2.1, ?_, ?_⟩
    · rw [hcnt]
      omega
    · have hcons : false :: true :: a2 = [false, true] ++ a2 := rfl
      rw [hcons, applyGenBobMoves_append, hpos_step]
      exact h2.2.2.2
  · simp only [beq_iff_eq, hmod, ↓reduceIte]
    have hmono : redCountBelow reds ax ay f j (i₀ + 1) ≤ redCountBelow reds ax ay f j ans1.1 :=
      redCountBelow_mono h1.1
    have hcnt : (false :: ans1.2).count false = ans1.2.count false + 1 := by simp
    have hdiv_step := div_succ_of_mod_ne_zero hf0 hmod
    have hpos_step : applyGenBobMoves useDiag (ax + i₀, ay + i₀ / f + j) [false] =
        (ax + (i₀ + 1), ay + (i₀ + 1) / f + j) := by
      rw [hdiv_step]
      simp [applyGenBobMoves]
      omega
    refine ⟨by omega, h1.2.1, ?_, ?_⟩
    · rw [hcnt]
      omega
    · have hcons : false :: ans1.2 = [false] ++ ans1.2 := rfl
      rw [hcons, applyGenBobMoves_append, hpos_step]
      exact h1.2.2.2

theorem genAvoidMoves_spec (useDiag : Bool) (reds : List (ℕ × ℕ))
    (ax ay f j fuel i₀ : ℕ) (hf : (if useDiag then 1 else 0) < f)
    (hfuel : maxFst reds + 1 ≤ i₀ + fuel) :
    let res := genAvoidMoves useDiag reds ax ay f j fuel i₀
    i₀ ≤ res.1 ∧
      (ax + res.1, ay + res.1 / f + j) ∉ reds ∧
      res.2.count false ≤ redCountBelow reds ax ay f j res.1 - redCountBelow reds ax ay f j i₀ ∧
      applyGenBobMoves useDiag (ax + i₀, ay + i₀ / f + j) res.2 =
        (ax + res.1, ay + res.1 / f + j) := by
  induction fuel using Nat.strong_induction_on generalizing i₀ with
  | ind fuel ih =>
    rcases fuel with _ | _ | m
    · rw [genAvoidMoves_zero]
      refine ⟨le_rfl, ?_, by simp, by simp [applyGenBobMoves]⟩
      intro hmem
      have hle := fst_le_maxFst hmem
      omega
    · rw [genAvoidMoves_one]
      by_cases hmem : (ax + i₀, ay + i₀ / f + j) ∈ reds
      · refine genAvoidStep_spec useDiag reds ax ay f j i₀ hf hmem (i₀ + 1, []) (i₀ + 2, [])
          ⟨le_rfl, fun hm ↦ by have := fst_le_maxFst hm; omega, by simp,
            by simp [applyGenBobMoves]⟩
          ?_
        cases useDiag
        · exact ⟨le_rfl, fun hm ↦ by have := fst_le_maxFst hm; dsimp at this; omega, by simp,
            by simp [applyGenBobMoves]⟩
        · exact ⟨le_rfl, fun hm ↦ by have := fst_le_maxFst hm; dsimp at this; omega, by simp,
            by simp [applyGenBobMoves]⟩
      · dsimp only [genAvoidStep]
        simp only [hmem, ↓reduceIte]
        exact ⟨le_rfl, by simp, by simp, by simp [applyGenBobMoves]⟩
    · rw [genAvoidMoves_succ_succ]
      by_cases hmem : (ax + i₀, ay + i₀ / f + j) ∈ reds
      · have h1 := ih (m + 1) (by omega) (i₀ + 1) (by omega)
        have h2 := ih m (by omega) (i₀ + 2) (by omega)
        refine genAvoidStep_spec useDiag reds ax ay f j i₀ hf hmem _ _ h1 ?_
        cases useDiag
        · exact h1
        · exact h2
      · dsimp only [genAvoidStep]
        simp only [hmem, ↓reduceIte]
        exact ⟨le_rfl, by simp, by simp, by simp [applyGenBobMoves]⟩

/-- Number of initial vertical (or diagonal) shifts to enter staircase `j` from `(ax, ay)`. -/
def genEntrySteps (useDiag : Bool) (f j : ℕ) : ℕ :=
  if useDiag then (j / (f - 1)) * f + j % (f - 1) else j

/-- Definitional characterization of `genEntrySteps`. -/
theorem genEntrySteps_def (useDiag : Bool) (f j : ℕ) :
    genEntrySteps useDiag f j =
      if useDiag then (j / (f - 1)) * f + j % (f - 1) else j := by rfl

/-- Initial staircase index `i` after entering staircase `j`. -/
def genEntryIdx (useDiag : Bool) (f j : ℕ) : ℕ :=
  if useDiag then (j / (f - 1)) * f + j % (f - 1) else 0

/-- Definitional characterization of `genEntryIdx`. -/
theorem genEntryIdx_def (useDiag : Bool) (f j : ℕ) :
    genEntryIdx useDiag f j =
      if useDiag then (j / (f - 1)) * f + j % (f - 1) else 0 := by rfl

theorem genEntry_pos (useDiag : Bool) (ax ay f j : ℕ)
    (hf : (if useDiag then 1 else 0) < f) :
    applyGenBobMoves useDiag (ax, ay) (List.replicate (genEntrySteps useDiag f j) true) =
      (ax + genEntryIdx useDiag f j, ay + genEntryIdx useDiag f j / f + j) := by
  have hrep : ∀ x y k, applyGenBobMoves useDiag (x, y) (List.replicate k true) =
      (x + (if useDiag then k else 0), y + k) := by
    intro x y k
    rw [applyGenBobMoves_eq_add_count]
    ext <;> simp [List.count_replicate]
  rw [hrep]
  cases useDiag
  · simp [genEntrySteps, genEntryIdx]
  · simp only [↓reduceIte, genEntrySteps, genEntryIdx]
    have hf2 : 1 < f := by simpa using hf
    have hf0 : 0 < f := by omega
    have hf1 : 0 < f - 1 := by omega
    have hrem : j % (f - 1) < f := lt_trans (Nat.mod_lt j hf1) (by omega)
    have hdiv : ((j / (f - 1)) * f + j % (f - 1)) / f = j / (f - 1) := by
      rw [Nat.mul_comm, Nat.mul_add_div hf0, Nat.div_eq_of_lt hrem, Nat.add_zero]
    rw [hdiv]
    have hj_eq : j / (f - 1) + j = (j / (f - 1)) * f + j % (f - 1) := by
      have h1 : j = (j / (f - 1)) * (f - 1) + j % (f - 1) := (Nat.div_add_mod' j (f - 1)).symm
      have h2 : (j / (f - 1)) * f = (j / (f - 1)) * (f - 1) + j / (f - 1) := by
        calc (j / (f - 1)) * f
            = (j / (f - 1)) * ((f - 1) + 1) := by rw [Nat.sub_add_cancel hf0]
          _ = (j / (f - 1)) * (f - 1) + j / (f - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    ext <;> omega

/-- Returning shifts and updated staircase index on a non-declaration turn. -/
def genReturnMoves (useDiag : Bool) (f i₀ : ℕ) (shift : Option Bool) : ℕ × List Bool :=
  match shift with
  | none => (i₀, [])
  | some false =>
    if (i₀ + 1) % f == 0 then ((if useDiag then i₀ + 2 else i₀ + 1), [true])
    else (i₀ + 1, [])
  | some true =>
    let steps := f - i₀ % f
    (i₀ + steps, List.replicate steps false)

/-- Definitional characterization of `genReturnMoves`. -/
theorem genReturnMoves_def (useDiag : Bool) (f i₀ : ℕ) (shift : Option Bool) :
    genReturnMoves useDiag f i₀ shift =
      match shift with
      | none => (i₀, [])
      | some false =>
        if (i₀ + 1) % f == 0 then ((if useDiag then i₀ + 2 else i₀ + 1), [true])
        else (i₀ + 1, [])
      | some true =>
        let steps := f - i₀ % f
        (i₀ + steps, List.replicate steps false) := by rfl

theorem genReturnMoves_spec (useDiag : Bool) (ax ay f j i₀ : ℕ) (shift : Option Bool)
    (hf : (if useDiag then 1 else 0) < f) :
    let ret := genReturnMoves useDiag f i₀ shift
    i₀ ≤ ret.1 ∧
      ret.2.count false ≤ (if shift = some true then f else 0) ∧
      applyGenBobMoves useDiag (applyAliceShift (ax + i₀, ay + i₀ / f + j) shift) ret.2 =
        (ax + ret.1, ay + ret.1 / f + j) := by
  have hf0 : 0 < f := by cases useDiag <;> omega
  cases shift with
  | none =>
    simp [genReturnMoves, applyGenBobMoves]
  | some b =>
    cases b
    · dsimp [genReturnMoves]
      by_cases hmod : (i₀ + 1) % f = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        have hd1 := div_succ_of_mod_eq_zero hf0 hmod
        refine ⟨by cases useDiag <;> dsimp <;> omega, by simp, ?_⟩
        cases useDiag
        · simp [applyGenBobMoves, hd1]
          omega
        · have hmod2 : ((i₀ + 1) + 1) % f ≠ 0 := by
            have hf2 : 1 < f := by simpa using hf
            rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hf2]
            exact Nat.one_ne_zero
          have hd2 : (i₀ + 2) / f = i₀ / f + 1 := by
            rw [show i₀ + 2 = (i₀ + 1) + 1 by rfl, div_succ_of_mod_ne_zero hf0 hmod2, hd1]
          simp [applyGenBobMoves, hd2]
          omega
      · simp only [beq_iff_eq, hmod, ↓reduceIte]
        have hd1 := div_succ_of_mod_ne_zero hf0 hmod
        refine ⟨Nat.le_succ i₀, by simp, ?_⟩
        simp [applyGenBobMoves, hd1]
        omega
    · dsimp [genReturnMoves]
      set steps := f - i₀ % f
      have hmod_lt : i₀ % f < f := Nat.mod_lt i₀ hf0
      have hsteps_le : steps ≤ f := Nat.sub_le f (i₀ % f)
      have hdiv : (i₀ + steps) / f = i₀ / f + 1 := by
        have hmul : i₀ + steps = (i₀ / f + 1) * f := by
          have h1 : (i₀ / f) * f + i₀ % f = i₀ := Nat.div_add_mod' i₀ f
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hmul, Nat.mul_div_left _ hf0]
      refine ⟨Nat.le_add_right i₀ steps, by simp [hsteps_le], ?_⟩
      rw [applyGenBobMoves_eq_add_count]
      simp [List.count_replicate, hdiv]
      omega

/-- Declaration-turn branch of `genBobStrategy`. -/
def genDeclBranch (useDiag : Bool) (r p f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) : List Bool :=
  let reds := dedupCells s.redCells
  let Δ := Nat.sqrt (r * p / f) + 1
  let fuel := maxFst reds + 1
  let j := bestStaircase reds anchor.1 anchor.2 f Δ
  let entry := genEntrySteps useDiag f j
  let i₀ := genEntryIdx useDiag f j
  List.replicate entry true ++ (genAvoidMoves useDiag reds anchor.1 anchor.2 f j fuel i₀).2

theorem genDeclBranch_def (useDiag : Bool) (r p f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) :
    genDeclBranch useDiag r p f s anchor =
      let reds := dedupCells s.redCells
      let Δ := Nat.sqrt (r * p / f) + 1
      let fuel := maxFst reds + 1
      let j := bestStaircase reds anchor.1 anchor.2 f Δ
      let entry := genEntrySteps useDiag f j
      let i₀ := genEntryIdx useDiag f j
      List.replicate entry true ++
        (genAvoidMoves useDiag reds anchor.1 anchor.2 f j fuel i₀).2 := rfl

/-- Continuation-turn branch of `genBobStrategy`. -/
def genContBranch (useDiag : Bool) (f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) : List Bool :=
  let reds := dedupCells s.redCells
  let fuel := maxFst reds + 1
  let i₀ := s.prevPos.1 - anchor.1
  let j := s.prevPos.2 - anchor.2 - i₀ / f
  let ret := genReturnMoves useDiag f i₀ s.lastAliceShift
  ret.2 ++ (genAvoidMoves useDiag reds anchor.1 anchor.2 f j fuel ret.1).2

theorem genContBranch_def (useDiag : Bool) (f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) :
    genContBranch useDiag f s anchor =
      let reds := dedupCells s.redCells
      let fuel := maxFst reds + 1
      let i₀ := s.prevPos.1 - anchor.1
      let j := s.prevPos.2 - anchor.2 - i₀ / f
      let ret := genReturnMoves useDiag f i₀ s.lastAliceShift
      ret.2 ++ (genAvoidMoves useDiag reds anchor.1 anchor.2 f j fuel ret.1).2 := rfl

/-- Anchor-case dispatch for `genBobStrategy`. -/
def genAnchorAux (useDiag : Bool) (r p f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) : List Bool :=
  if s.declThisTurn then genDeclBranch useDiag r p f s anchor
  else genContBranch useDiag f s anchor

theorem genAnchorAux_def (useDiag : Bool) (r p f : ℕ) (s : GenGameState)
    (anchor : ℕ × ℕ) :
    genAnchorAux useDiag r p f s anchor =
      if s.declThisTurn then genDeclBranch useDiag r p f s anchor
      else genContBranch useDiag f s anchor := rfl

/-- Unified computable staircase-avoidance strategy for Bob. -/
def genBobStrategy (useDiag : Bool) (r p f : ℕ) (s : GenGameState) : List Bool :=
  if p = 0 ∨ r = 0 ∨ f ≤ (if useDiag then 1 else 0) then []
  else
    match s.anchor with
    | none => []
    | some anchor => genAnchorAux useDiag r p f s anchor

theorem genBobStrategy_def (useDiag : Bool) (r p f : ℕ) (s : GenGameState) :
    genBobStrategy useDiag r p f s =
      if p = 0 ∨ r = 0 ∨ f ≤ (if useDiag then 1 else 0) then []
      else
        match s.anchor with
        | none => []
        | some anchor => genAnchorAux useDiag r p f s anchor := rfl

private theorem primrec_genAvoidMoves (useDiag : Bool) (f : ℕ) :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      genAvoidMoves useDiag q.1 q.2.1 q.2.2.1 f q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ
  let S := (ℕ × List Bool) × (ℕ × List Bool)
  have hreds : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hax : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hfuel : Primrec (fun q : Q ↦ q.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hi₀ : Primrec (fun q : Q ↦ q.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hbase : Primrec fun q : Q ↦ ((q.2.2.2.2.2 + q.2.2.2.2.1, ([] : List Bool)),
      (q.2.2.2.2.2 + q.2.2.2.2.1 + 1, ([] : List Bool))) :=
    Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp hi₀ hfuel) (Primrec.const ([] : List Bool)))
      (Primrec.pair (Primrec.succ.comp (Primrec.nat_add.comp hi₀ hfuel))
        (Primrec.const ([] : List Bool)))
  let stepFn : Q × ℕ × S → S := fun p ↦
    let idx := p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))
    (genAvoidStep useDiag p.1.1 p.1.2.1 p.1.2.2.1 f p.1.2.2.2.1 idx p.2.2.1 p.2.2.2, p.2.2.1)
  have hstep : Primrec stepFn := by
    let P := Q × ℕ × S
    have hq : Primrec (fun p : P ↦ p.1) := Primrec.fst
    have hk : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
    have ha1 : Primrec (fun p : P ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha2 : Primrec (fun p : P ↦ p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hidx : Primrec fun p : P ↦ p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1)) :=
      Primrec.nat_add.comp (hi₀.comp hq)
        (Primrec.nat_sub.comp (hfuel.comp hq) (Primrec.succ.comp hk))
    have hx : Primrec fun p : P ↦ p.1.2.1 + (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))) :=
      Primrec.nat_add.comp (hax.comp hq) hidx
    have hy : Primrec fun p : P ↦
        p.1.2.2.1 + (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))) / f + p.1.2.2.2.1 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (hay.comp hq) (Primrec.nat_div.comp hidx (Primrec.const f)))
        (hj.comp hq)
    have hmem : PrimrecRel (fun (l : List (ℕ × ℕ)) (c : ℕ × ℕ) ↦ c ∈ l) :=
      (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).of_eq (fun l c ↦ by simp)
    have hcond1 : PrimrecPred fun p : P ↦
        (p.1.2.1 + (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))),
         p.1.2.2.1 + (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))) / f + p.1.2.2.2.1) ∈
          p.1.1 :=
      hmem.comp (hreds.comp hq) (Primrec.pair hx hy)
    have hcond2 : PrimrecPred fun p : P ↦
        (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1)) + 1) % f = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp hidx) (Primrec.const f))
        (Primrec.const 0)
    have hans : Primrec fun p : P ↦ if useDiag then p.2.2.2 else p.2.2.1 := by
      cases useDiag
      · exact ha1.of_eq fun _ ↦ rfl
      · exact ha2.of_eq fun _ ↦ rfl
    have hmodBranch : Primrec fun p : P ↦
        ((if useDiag then p.2.2.2 else p.2.2.1).1,
         false :: true :: (if useDiag then p.2.2.2 else p.2.2.1).2) :=
      Primrec.pair (Primrec.fst.comp hans)
        (Primrec.list_cons.comp (Primrec.const false)
          (Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp hans)))
    have hnoModBranch : Primrec fun p : P ↦ (p.2.2.1.1, false :: p.2.2.1.2) :=
      Primrec.pair (Primrec.fst.comp ha1)
        (Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp ha1))
    have hhead : Primrec fun p : P ↦
        genAvoidStep useDiag p.1.1 p.1.2.1 p.1.2.2.1 f p.1.2.2.2.1
          (p.1.2.2.2.2.2 + (p.1.2.2.2.2.1 - (p.2.1 + 1))) p.2.2.1 p.2.2.2 := by
      refine (Primrec.ite hcond1 (Primrec.ite hcond2 hmodBranch hnoModBranch)
        (Primrec.pair hidx (Primrec.const ([] : List Bool)))).of_eq fun p ↦ ?_
      dsimp [genAvoidStep]
      split_ifs <;> simp_all
    exact Primrec.pair hhead ha1
  exact Primrec.fst.comp (Primrec.nat_rec' hfuel hbase (Primrec.to₂ hstep))

private theorem primrec_gen_tuple :
    Primrec (genGameStateEquiv : GenGameState → RedGameStateTuple) :=
  @Primrec.of_equiv RedGameStateTuple _ GenGameState genGameStateEquiv

private theorem primrec_gen_prevPos : Primrec (fun s : GenGameState ↦ s.prevPos) :=
  Primrec.fst.comp (Primrec.snd.comp primrec_gen_tuple)

private theorem primrec_gen_redCells : Primrec (fun s : GenGameState ↦ s.redCells) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gen_tuple))

private theorem primrec_gen_anchor : Primrec (fun s : GenGameState ↦ s.anchor) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gen_tuple)))

private theorem primrec_gen_declThisTurn : Primrec (fun s : GenGameState ↦ s.declThisTurn) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gen_tuple))))

private theorem primrec_gen_lastAliceShift :
    Primrec (fun s : GenGameState ↦ s.lastAliceShift) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gen_tuple)))))

private theorem primrec_genReturnMoves (useDiag : Bool) (f : ℕ) :
    Primrec₂ (genReturnMoves useDiag f) := by
  let Q := ℕ × Option Bool
  change Primrec fun q : Q ↦ genReturnMoves useDiag f q.1 q.2
  have hi₀ : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hRetCond : PrimrecPred fun q : Q ↦ (q.1 + 1) % f = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp hi₀) (Primrec.const f))
      (Primrec.const 0)
  have hFalseIdx : Primrec fun q : Q ↦ if useDiag then q.1 + 2 else q.1 + 1 := by
    cases useDiag
    · exact (Primrec.succ.comp hi₀).of_eq fun _ ↦ rfl
    · exact (Primrec.succ.comp (Primrec.succ.comp hi₀)).of_eq fun _ ↦ rfl
  have hFalse : Primrec fun q : Q ↦
      if (q.1 + 1) % f == 0 then ((if useDiag then q.1 + 2 else q.1 + 1), [true])
      else (q.1 + 1, []) :=
    (Primrec.ite hRetCond
      (Primrec.pair hFalseIdx (Primrec.const [true]))
      (Primrec.pair (Primrec.succ.comp hi₀) (Primrec.const ([] : List Bool)))).of_eq
      fun q ↦ by simp
  have hSteps : Primrec fun q : Q ↦ f - q.1 % f :=
    Primrec.nat_sub.comp (Primrec.const f) (Primrec.nat_mod.comp hi₀ (Primrec.const f))
  have hTrue : Primrec fun q : Q ↦ (q.1 + (f - q.1 % f), List.replicate (f - q.1 % f) false) :=
    Primrec.pair (Primrec.nat_add.comp hi₀ hSteps) ((primrec_listReplicate false).comp hSteps)
  have hBool : Primrec₂ fun (q : Q) (b : Bool) ↦
      if b then (q.1 + (f - q.1 % f), List.replicate (f - q.1 % f) false)
      else if (q.1 + 1) % f == 0 then ((if useDiag then q.1 + 2 else q.1 + 1), [true])
      else (q.1 + 1, []) :=
    Primrec.to₂ (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (hTrue.comp Primrec.fst) (hFalse.comp Primrec.fst))
  refine (Primrec.option_casesOn Primrec.snd
    (Primrec.pair hi₀ (Primrec.const ([] : List Bool))) hBool).of_eq fun q ↦ ?_
  dsimp [genReturnMoves]
  cases q.2 with
  | none => rfl
  | some b => cases b <;> rfl

private theorem primrec_genAnchorAux (useDiag : Bool) (r p f : ℕ) :
    Primrec₂ (genAnchorAux useDiag r p f) := by
  let Q := GenGameState × (ℕ × ℕ)
  change Primrec fun q : Q ↦ genAnchorAux useDiag r p f q.1 q.2
  have hreds : Primrec fun q : Q ↦ dedupCells q.1.redCells :=
    primrec_dedupCells.comp (primrec_gen_redCells.comp Primrec.fst)
  have hfuel : Primrec fun q : Q ↦ maxFst (dedupCells q.1.redCells) + 1 :=
    Primrec.succ.comp (primrec_maxFst.comp hreds)
  have hax : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  let Δ := Nat.sqrt (r * p / f) + 1
  have hjDecl : Primrec fun q : Q ↦ bestStaircase (dedupCells q.1.redCells) q.2.1 q.2.2 f Δ :=
    (primrec_bestStaircase f Δ).comp (Primrec.pair hreds (Primrec.pair hax hay))
  have hentry : Primrec fun q : Q ↦
      genEntrySteps useDiag f (bestStaircase (dedupCells q.1.redCells) q.2.1 q.2.2 f Δ) := by
    cases useDiag
    · exact hjDecl.of_eq fun q ↦ by simp [genEntrySteps]
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_div.comp hjDecl (Primrec.const (f - 1)))
          (Primrec.const f))
        (Primrec.nat_mod.comp hjDecl (Primrec.const (f - 1)))).of_eq
        fun q ↦ by simp [genEntrySteps]
  have hi₀Decl : Primrec fun q : Q ↦
      genEntryIdx useDiag f (bestStaircase (dedupCells q.1.redCells) q.2.1 q.2.2 f Δ) := by
    cases useDiag
    · exact (Primrec.const 0).of_eq fun q ↦ by simp [genEntryIdx]
    · exact hentry.of_eq fun q ↦ by simp [genEntrySteps, genEntryIdx]
  have hDecl : Primrec fun q : Q ↦ genDeclBranch useDiag r p f q.1 q.2 :=
    Primrec.list_append.comp ((primrec_listReplicate true).comp hentry)
      (Primrec.snd.comp ((primrec_genAvoidMoves useDiag f).comp
        (Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay
          (Primrec.pair hjDecl (Primrec.pair hfuel hi₀Decl)))))))
  have hi₀Cont : Primrec fun q : Q ↦ q.1.prevPos.1 - q.2.1 :=
    Primrec.nat_sub.comp (Primrec.fst.comp (primrec_gen_prevPos.comp Primrec.fst)) hax
  have hjCont : Primrec fun q : Q ↦ q.1.prevPos.2 - q.2.2 - (q.1.prevPos.1 - q.2.1) / f :=
    Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (Primrec.snd.comp (primrec_gen_prevPos.comp Primrec.fst)) hay)
      (Primrec.nat_div.comp hi₀Cont (Primrec.const f))
  have hret : Primrec fun q : Q ↦
      genReturnMoves useDiag f (q.1.prevPos.1 - q.2.1) q.1.lastAliceShift :=
    (primrec_genReturnMoves useDiag f).comp hi₀Cont (primrec_gen_lastAliceShift.comp Primrec.fst)
  have hCont : Primrec fun q : Q ↦ genContBranch useDiag f q.1 q.2 :=
    Primrec.list_append.comp (Primrec.snd.comp hret)
      (Primrec.snd.comp ((primrec_genAvoidMoves useDiag f).comp
        (Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay
          (Primrec.pair hjCont (Primrec.pair hfuel (Primrec.fst.comp hret))))))))
  have hcond : PrimrecPred fun q : Q ↦ q.1.declThisTurn = true :=
    Primrec.eq.comp (primrec_gen_declThisTurn.comp Primrec.fst) (Primrec.const true)
  refine (Primrec.ite hcond hDecl hCont).of_eq fun q ↦ ?_
  dsimp [genAnchorAux]

/-- The unified staircase strategy `genBobStrategy useDiag r p f` is primitive recursive. -/
theorem primrec_genBobStrategy (useDiag : Bool) (r p f : ℕ) :
    Primrec (genBobStrategy useDiag r p f) := by
  by_cases htriv : p = 0 ∨ r = 0 ∨ f ≤ (if useDiag then 1 else 0)
  · have hconst : genBobStrategy useDiag r p f = fun _ ↦ [] := by
      ext s
      simp [genBobStrategy, htriv]
    rw [hconst]
    exact Primrec.const []
  · refine (Primrec.option_casesOn primrec_gen_anchor (Primrec.const ([] : List Bool))
      (primrec_genAnchorAux useDiag r p f)).of_eq fun s ↦ ?_
    simp only [genBobStrategy, htriv, ↓reduceIte]
    cases s.anchor <;> rfl

end Papers.arxiv_2307_04530
