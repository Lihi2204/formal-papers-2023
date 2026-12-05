module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10337.PHPTracePSem
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Semantic Functions and `BVar` Invariants for H-Bucket Elimination on `PHPₙ`

This module defines the semantic Boolean functions appearing during hole-major (H-bucket)
BDD-based bucket elimination on `phpCNF n`, proves the initial bucket partition under
`holeMajorOrder n`, establishes the unified algebraic existential-quantification step identity and
boundary identifications with `pigeonElimFn`, and proves the `BVar` persistence lemmas used by
`Papers.arxiv_2306_10337.PHPTraceH`.

## Main definitions

* `Papers.arxiv_2306_10337.remHoleUsed`, `Papers.arxiv_2306_10337.hUsedBefore`,
  `Papers.arxiv_2306_10337.hUsedFrom`, `Papers.arxiv_2306_10337.pigeonPlacedFrom`:
  combinatorial counters along the H-bucket elimination trace.
* `Papers.arxiv_2306_10337.pigeonElimFn`: post-pigeon-elimination function `G_t`.
* `Papers.arxiv_2306_10337.hStageFn`: unified intermediate semantic function along the H-bucket
  elimination trace.
* `Papers.arxiv_2306_10337.IsHTraceFn`: classification predicate for H-bucket trace functions.

## Main results

* `Papers.arxiv_2306_10337.initBuckets_phpCNF_holeMajor`: exact initial buckets of `phpCNF n`
  under `holeMajorOrder n`.
* `Papers.arxiv_2306_10337.exists_hStage_step`: unified existential-quantification step identity.
* `Papers.arxiv_2306_10337.pigeonElimFn_bvar`, `Papers.arxiv_2306_10337.hStage_acc_bvar`:
  `BVar` persistence lemmas under `holeMajorOrder n`.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

/-! ### Semantic functions along the H-bucket elimination trace -/

/-- Whether hole `i` is occupied by some strictly later pigeon `k > t`. -/
def remHoleUsed (n t : ℕ) (i : Fin n) (σ : PHPVar n → Bool) : Bool :=
  decide (∃ k : Fin (n + 1), t < k.val ∧ σ (i, k) = true)

/-- Number of holes `i < s` occupied by some strictly later pigeon `k > t`. -/
def hUsedBefore (n t s : ℕ) (σ : PHPVar n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < s ∧ remHoleUsed n t i σ = true).card

/-- Number of holes `i ≥ s` occupied by pigeon `t` or some strictly later pigeon `k > t`. -/
def hUsedFrom (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    s ≤ i.val ∧ (σ (i, t) = true ∨ remHoleUsed n t.val i σ = true)).card

/-- Whether pigeon `t` is placed in some hole `i ≥ s`. -/
def pigeonPlacedFrom (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide (∃ i : Fin n, s ≤ i.val ∧ σ (i, t) = true)

/-- **Post-pigeon-elimination function `G_t`**: after eliminating pigeons `0, ..., t - 1`, at most
`n - t` holes are occupied by remaining pigeons `k ≥ t` (equivalently at least `t` holes remain
free for the eliminated pigeons `0, ..., t - 1`). -/
def pigeonElimFn (n t : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n =>
    ∃ k : Fin (n + 1), t ≤ k.val ∧ σ (i, k) = true).card ≤ n - t)

/-- Unified intermediate semantic function along the H-bucket elimination trace at pigeon `t` and
hole threshold `s`. -/
def hStageFn (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide ((pigeonPlacedFrom n t s σ = true ∧
      hUsedBefore n t.val s σ + hUsedFrom n t s σ ≤ n - t.val) ∨
    (hUsedBefore n t.val s σ < s ∧
      hUsedBefore n t.val s σ + hUsedFrom n t s σ + 1 ≤ n - t.val))

/-- Classification of every Boolean function computed by an ROBDD in the H-bucket elimination
trace of `phpCNF n` (`2 ≤ n`). -/
inductive IsHTraceFn (n : ℕ) (f : (PHPVar n → Bool) → Bool) : Prop where
  | false (hf : ∀ σ, f σ = false)
  | pigeonClause (j : Fin (n + 1)) (hf : ∀ σ, f σ = (phpPigeonClause n j).eval σ)
  | holeClause (i : Fin n) (j k : Fin (n + 1)) (hjk : j < k)
      (hf : ∀ σ, f σ = (phpHoleClause n i j k).eval σ)
  | pigeonElim (t : ℕ) (hf : ∀ σ, f σ = pigeonElimFn n t σ)
  | stageAcc (t : Fin (n + 1)) (s : Fin n) (r : ℕ)
      (hf : ∀ σ, f σ = (hStageFn n t s.val σ && holeClausesPrefix n s t r σ))

theorem remHoleUsed_eq_decide (n t : ℕ) (i : Fin n) (σ : PHPVar n → Bool) :
    remHoleUsed n t i σ = decide (∃ k : Fin (n + 1), t < k.val ∧ σ (i, k) = true) := by
  rw [remHoleUsed]

theorem hUsedBefore_eq_card (n t s : ℕ) (σ : PHPVar n → Bool) :
    hUsedBefore n t s σ =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ remHoleUsed n t i σ = true).card := by
  rw [hUsedBefore]

theorem hUsedFrom_eq_card (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) :
    hUsedFrom n t s σ =
      (Finset.univ.filter fun i : Fin n =>
        s ≤ i.val ∧ (σ (i, t) = true ∨ remHoleUsed n t.val i σ = true)).card := by
  rw [hUsedFrom]

theorem pigeonPlacedFrom_eq_decide (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) :
    pigeonPlacedFrom n t s σ = decide (∃ i : Fin n, s ≤ i.val ∧ σ (i, t) = true) := by
  rw [pigeonPlacedFrom]

theorem pigeonElimFn_eq_decide (n t : ℕ) (σ : PHPVar n → Bool) :
    pigeonElimFn n t σ =
      decide ((Finset.univ.filter fun i : Fin n =>
        ∃ k : Fin (n + 1), t ≤ k.val ∧ σ (i, k) = true).card ≤ n - t) := by
  rw [pigeonElimFn]

theorem hStageFn_eq_decide (n : ℕ) (t : Fin (n + 1)) (s : ℕ) (σ : PHPVar n → Bool) :
    hStageFn n t s σ =
      decide ((pigeonPlacedFrom n t s σ = true ∧
          hUsedBefore n t.val s σ + hUsedFrom n t s σ ≤ n - t.val) ∨
        (hUsedBefore n t.val s σ < s ∧
          hUsedBefore n t.val s σ + hUsedFrom n t s σ + 1 ≤ n - t.val)) := by
  rw [hStageFn]

/-! ### Initial bucket decomposition under `holeMajorOrder n` -/

private theorem bvar_phpPigeonClause_holeMajor {n : ℕ} (hn : 0 < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) (j : Fin (n + 1)) :
    ∃ h : (OBDD.ofClause bddOrder (phpPigeonClause n j)).vars.Nonempty,
      holeMajorOrder n ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar
        (holeMajorOrder n) h) = holeMajorOrder n (⟨0, hn⟩, j) := by
  apply bvar_eq_of_depends_and_min (OBDD.isROBDD_ofClause bddOrder _) (⟨0, hn⟩, j)
  · refine ⟨fun _ => false, ?_⟩
    simp only [OBDD.eval_ofClause, ne_eq]
    have h0 : (phpPigeonClause n j).eval
        (Function.update (fun _ : PHPVar n => false) (⟨0, hn⟩, j) false) = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_phpPigeonClause]
      rintro ⟨i, hi⟩
      by_cases h : (i, j) = (⟨0, hn⟩, j)
      · rw [h, Function.update_self] at hi; exact Bool.false_ne_true hi
      · rw [Function.update_of_ne h] at hi; exact Bool.false_ne_true hi
    have h1 : (phpPigeonClause n j).eval
        (Function.update (fun _ : PHPVar n => false) (⟨0, hn⟩, j) true) = true := by
      rw [eval_phpPigeonClause]
      exact ⟨⟨0, hn⟩, by simp⟩
    rw [h0, h1]
    decide
  · intro y hy σ
    simp only [OBDD.eval_ofClause]
    rw [Bool.eq_iff_iff, eval_phpPigeonClause, eval_phpPigeonClause]
    have hy_ne : ∀ i : Fin n, (i, j) ≠ y := by
      intro i heq
      subst heq
      rw [holeMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩
      · exact lt_irrefl j h1
      · exact Nat.not_lt_zero i.val h2
    refine exists_congr fun i => ?_
    rw [Function.update_of_ne (hy_ne i), Function.update_of_ne (hy_ne i)]

private theorem bvar_phpHoleClause_holeMajor {n : ℕ}
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) (i : Fin n) {j k : Fin (n + 1)} (hjk : j < k) :
    ∃ h : (OBDD.ofClause bddOrder (phpHoleClause n i j k)).vars.Nonempty,
      holeMajorOrder n ((OBDD.ofClause bddOrder (phpHoleClause n i j k)).bvar
        (holeMajorOrder n) h) = holeMajorOrder n (i, j) := by
  apply bvar_eq_of_depends_and_min (OBDD.isROBDD_ofClause bddOrder _) (i, j)
  · refine ⟨fun _ => true, ?_⟩
    simp only [OBDD.eval_ofClause, ne_eq]
    have hne : (i, k) ≠ (i, j) := fun h => hjk.ne' (congrArg Prod.snd h)
    have h0 : (phpHoleClause n i j k).eval
        (Function.update (fun _ : PHPVar n => true) (i, j) false) = true := by
      rw [eval_phpHoleClause]
      exact Or.inl (by simp)
    have h1 : (phpHoleClause n i j k).eval
        (Function.update (fun _ : PHPVar n => true) (i, j) true) = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_phpHoleClause]
      simp [Function.update_of_ne hne]
    rw [h0, h1]
    decide
  · intro y hy σ
    simp only [OBDD.eval_ofClause]
    rw [Bool.eq_iff_iff, eval_phpHoleClause, eval_phpHoleClause]
    have hne1 : (i, j) ≠ y := fun h => by subst h; exact lt_irrefl _ hy
    have hne2 : (i, k) ≠ y := by
      intro h; subst h
      have hlt : holeMajorOrder n (i, j) < holeMajorOrder n (i, k) :=
        (holeMajorOrder_lt_iff n (i, j) (i, k)).mpr (Or.inl hjk)
      exact lt_asymm hy hlt
    rw [Function.update_of_ne hne1, Function.update_of_ne hne1,
      Function.update_of_ne hne2, Function.update_of_ne hne2]

private theorem flatMap_if_eq_singleton_h {α β : Type*} [DecidableEq α] (l : List α)
    (a : α) (v : List β) (hnd : l.Nodup) (hmem : a ∈ l) :
    (l.flatMap fun x => if x = a then v else []) = v := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : (xs.flatMap fun y => if y = x then v else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
        simp [hyx]
      simp [hrest]
    · simp only [hxa, ↓reduceIte, List.nil_append]
      exact ih hnd.2 (by simpa [Ne.symm hxa] using hmem)

/-- Exact initial bucket table of `phpCNF n` (`0 < n`) under `holeMajorOrder n`. Every clause of
`phpCNF n` has the same minimum variable under `holeMajorOrder n` as under `pigeonMajorOrder n`,
so the initial bucket contents are again `pBucketInitClauses n p`. -/
theorem initBuckets_phpCNF_holeMajor {n : ℕ} (hn : 0 < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∃ st : BucketState (PHPVar n) (n * (n + 1)),
      initBuckets bddOrder (holeMajorOrder n) (phpCNF n) = .active st ∧
      (∀ p : PHPVar n, st.buckets (holeMajorOrder n p) =
        (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)) ∧
      st.trace = (phpCNF n).map (OBDD.ofClause bddOrder) := by
  have hall : ∀ c ∈ phpCNF n, (OBDD.ofClause bddOrder c).vars.Nonempty := by
    intro c hc
    rw [phpCNF_eq] at hc
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
      phpHoleCNF_eq, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨j, rfl⟩ | ⟨i, j, k, hjk, rfl⟩
    · exact (bvar_phpPigeonClause_holeMajor hn bddOrder j).1
    · exact (bvar_phpHoleClause_holeMajor bddOrder i hjk).1
  obtain ⟨st, hst, hbuckets, htrace⟩ :=
    initBuckets_of_all_nonempty bddOrder (holeMajorOrder n) (phpCNF n) hall
  refine ⟨st, hst, fun p => ?_, htrace⟩
  rw [hbuckets (holeMajorOrder n p), Equiv.symm_apply_apply, phpCNF_eq]
  rw [List.map_append, List.filter_append]
  have h1 : (((List.finRange (n + 1)).map (phpPigeonClause n)).map (OBDD.ofClause bddOrder)).filter
      (fun u => decide (u.bvar? (holeMajorOrder n) = some p)) =
      if p.1.val = 0 then [OBDD.ofClause bddOrder (phpPigeonClause n p.2)] else [] := by
    rw [List.map_map, List.filter_map]
    have hfilt : ((List.finRange (n + 1)).filter fun j =>
        decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
          (holeMajorOrder n) = some p)) =
        if p.1.val = 0 then [p.2] else [] := by
      have hpred : (fun j : Fin (n + 1) =>
          decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
            (holeMajorOrder n) = some p)) =
          fun j => decide (p.1.val = 0 ∧ j = p.2) := by
        funext j
        rw [bvar?_eq_some_of_bvar_eq (holeMajorOrder n)
          (bvar_phpPigeonClause_holeMajor hn bddOrder j)]
        simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, decide_eq_decide]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
      rw [hpred]
      split_ifs with hp1
      · simp only [hp1, true_and]
        have hnodup : ((List.finRange (n + 1)).filter (fun j => decide (j = p.2))).Nodup :=
          (List.nodup_finRange (n + 1)).filter _
        have hmem : ∀ x, x ∈ (List.finRange (n + 1)).filter (fun j => decide (j = p.2)) ↔
            x = p.2 := by
          intro x; simp
        cases hl : (List.finRange (n + 1)).filter (fun j => decide (j = p.2)) with
        | nil => exact absurd ((hmem p.2).mpr rfl) (by simp [hl])
        | cons a l =>
          have ha : a = p.2 := (hmem a).mp (by simp [hl])
          subst ha
          cases l with
          | nil => rfl
          | cons b l' =>
            rw [hl, List.nodup_cons] at hnodup
            have hb : b = p.2 := (hmem b).mp (by simp [hl])
            subst hb
            exact absurd List.mem_cons_self hnodup.1
      · simp [hp1]
    change List.map (OBDD.ofClause bddOrder ∘ phpPigeonClause n)
      ((List.finRange (n + 1)).filter fun j =>
        decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
          (holeMajorOrder n) = some p)) = _
    rw [hfilt]
    split_ifs <;> rfl
  have h2 : (((List.finRange n).flatMap (phpHoleCNF n)).map (OBDD.ofClause bddOrder)).filter
      (fun u => decide (u.bvar? (holeMajorOrder n) = some p)) =
      (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
        (OBDD.ofClause bddOrder) := by
    rw [List.map_flatMap, List.filter_flatMap]
    have hinner : ∀ i : Fin n,
        ((phpHoleCNF n i).map (OBDD.ofClause bddOrder)).filter
          (fun u => decide (u.bvar? (holeMajorOrder n) = some p)) =
        if i = p.1 then
          (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
            (OBDD.ofClause bddOrder)
        else [] := by
      intro i
      rw [phpHoleCNF_eq, List.map_flatMap, List.filter_flatMap]
      have hj_inner : ∀ j : Fin (n + 1),
          ((((List.finRange (n + 1)).filter (j < ·)).map (phpHoleClause n i j)).map
            (OBDD.ofClause bddOrder)).filter
            (fun u => decide (u.bvar? (holeMajorOrder n) = some p)) =
          if i = p.1 ∧ j = p.2 then
            (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
              (OBDD.ofClause bddOrder)
          else [] := by
        intro j
        rw [List.map_map, List.filter_map]
        have hkeep : ∀ k ∈ (List.finRange (n + 1)).filter (j < ·),
            decide ((OBDD.ofClause bddOrder (phpHoleClause n i j k)).bvar?
              (holeMajorOrder n) = some p) = decide (i = p.1 ∧ j = p.2) := by
          intro k hk
          have hjk : j < k := by simpa using hk
          rw [bvar?_eq_some_of_bvar_eq (holeMajorOrder n)
            (bvar_phpHoleClause_holeMajor bddOrder i hjk)]
          simp [Prod.ext_iff]
        split_ifs with hij
        · obtain ⟨rfl, rfl⟩ := hij
          rw [List.filter_eq_self.mpr (fun k hk => by
            dsimp only [Function.comp_def]; rw [hkeep k hk]; simp), List.map_map]
        · rw [List.filter_eq_nil_iff.mpr (fun k hk => by
            dsimp only [Function.comp_def]; rw [hkeep k hk]; simp [hij])]
          rfl
      rw [List.flatMap_congr fun j _ => hj_inner j]
      split_ifs with hip
      · subst hip
        simp only [true_and]
        exact flatMap_if_eq_singleton_h (List.finRange (n + 1)) p.2 _
          (List.nodup_finRange (n + 1)) (List.mem_finRange _)
      · rw [List.flatMap_eq_nil_iff]
        intro j _
        simp [hip]
    rw [List.flatMap_congr fun i _ => hinner i]
    exact flatMap_if_eq_singleton_h (List.finRange n) p.1 _
      (List.nodup_finRange n) (List.mem_finRange _)
  rw [h1, h2]
  by_cases hp1 : p.1.val = 0
  · simp only [pBucketInitClauses_eq_zero hp1, hp1, ↓reduceIte, List.map_cons,
      List.singleton_append]
  · simp only [pBucketInitClauses_eq_ne_zero hp1, hp1, ↓reduceIte, List.nil_append]

/-! ### Algebraic transition identities for H-bucket elimination -/

private theorem holeClausesPrefix_full_h_iff {n : ℕ} (s : Fin n) (t : Fin (n + 1))
    (σ : PHPVar n → Bool) :
    holeClausesPrefix n s t ((List.finRange (n + 1)).filter (t < ·)).length σ = true ↔
      (σ (s, t) = true → remHoleUsed n t.val s σ = false) := by
  rw [holeClausesPrefix_eq_all, List.take_length, List.all_eq_true]
  unfold remHoleUsed
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, eval_phpHoleClause,
    decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h hst k htk hsk
    rcases h k htk with h1 | h2
    · exact Bool.noConfusion (hst.symm.trans h1)
    · exact Bool.noConfusion (hsk.symm.trans h2)
  · intro h k htk
    by_cases hst : σ (s, t) = true
    · exact Or.inr (Bool.eq_false_iff.mpr (h hst k htk))
    · exact Or.inl (Bool.eq_false_iff.mpr hst)

private theorem hUsedBefore_le (n t s : ℕ) (σ : PHPVar n → Bool) :
    hUsedBefore n t s σ ≤ s := by
  unfold hUsedBefore
  have hsub : (Finset.univ.filter fun i : Fin n => i.val < s ∧ remHoleUsed n t i σ = true) ⊆
      Finset.univ.filter fun i : Fin n => i.val < s := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  calc (Finset.univ.filter fun i : Fin n => i.val < s ∧ remHoleUsed n t i σ = true).card
      ≤ (Finset.univ.filter fun i : Fin n => i.val < s).card := Finset.card_le_card hsub
    _ ≤ s := by
      have hinj : ((Finset.univ.filter fun i : Fin n => i.val < s).image Fin.val) ⊆
          Finset.range s := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr hi
      have hcard := Finset.card_le_card hinj
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
      exact hcard

private theorem hUsedBefore_succ {n t : ℕ} (s : Fin n) (σ : PHPVar n → Bool) :
    hUsedBefore n t (s.val + 1) σ =
      hUsedBefore n t s.val σ + if remHoleUsed n t s σ = true then 1 else 0 := by
  unfold hUsedBefore
  have hdisj : (Finset.univ.filter fun i : Fin n =>
        i.val < s.val + 1 ∧ remHoleUsed n t i σ = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s.val ∧ remHoleUsed n t i σ = true) ∪
      (if remHoleUsed n t s σ = true then {s} else ∅) := by
    ext i
    split_ifs with hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact Or.inl ⟨h1, hr⟩
        · exact Or.inr (Fin.ext h2)
      · rintro (⟨h1, hr⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt h1, hr⟩
        · exact ⟨Nat.lt_succ_self _, hs⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨hlt, hr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact ⟨h1, hr⟩
        · exact absurd (Fin.ext h2 ▸ hr) hs
      · rintro ⟨h1, hr⟩
        exact ⟨Nat.lt_succ_of_lt h1, hr⟩
  rw [hdisj]
  split_ifs with hs
  · rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      simp
  · simp

private theorem hUsedFrom_eq_succ {n : ℕ} (t : Fin (n + 1)) (s : Fin n) (σ : PHPVar n → Bool) :
    hUsedFrom n t s.val σ =
      hUsedFrom n t (s.val + 1) σ +
        if σ (s, t) = true ∨ remHoleUsed n t.val s σ = true then 1 else 0 := by
  unfold hUsedFrom
  have hdisj : (Finset.univ.filter fun i : Fin n =>
        s.val ≤ i.val ∧ (σ (i, t) = true ∨ remHoleUsed n t.val i σ = true)) =
      (Finset.univ.filter fun i : Fin n =>
        s.val + 1 ≤ i.val ∧ (σ (i, t) = true ∨ remHoleUsed n t.val i σ = true)) ∪
      (if σ (s, t) = true ∨ remHoleUsed n t.val s σ = true then {s} else ∅) := by
    ext i
    split_ifs with hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hu⟩
        rcases eq_or_lt_of_le hle with h1 | h2
        · exact Or.inr (Fin.ext h1.symm)
        · exact Or.inl ⟨h2, hu⟩
      · rintro (⟨h1, hu⟩ | rfl)
        · exact ⟨Nat.le_of_succ_le h1, hu⟩
        · exact ⟨le_rfl, hs⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨hle, hu⟩
        rcases eq_or_lt_of_le hle with h1 | h2
        · exact absurd (Fin.ext h1.symm ▸ hu) hs
        · exact ⟨h2, hu⟩
      · rintro ⟨h1, hu⟩
        exact ⟨Nat.le_of_succ_le h1, hu⟩
  rw [hdisj]
  split_ifs with hs
  · rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      simp
  · simp

private theorem pigeonPlacedFrom_succ_iff {n : ℕ} (t : Fin (n + 1)) (s : Fin n)
    (σ : PHPVar n → Bool) :
    pigeonPlacedFrom n t s.val σ = true ↔
      σ (s, t) = true ∨ pigeonPlacedFrom n t (s.val + 1) σ = true := by
  unfold pigeonPlacedFrom
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hle, hval⟩
    rcases eq_or_lt_of_le hle with h1 | h2
    · exact Or.inl (Fin.ext h1.symm ▸ hval)
    · exact Or.inr ⟨i, h2, hval⟩
  · rintro (hs | ⟨i, hlt, hval⟩)
    · exact ⟨s, le_rfl, hs⟩
    · exact ⟨i, Nat.le_of_succ_le hlt, hval⟩

private theorem remHoleUsed_update_le {n t : ℕ} {j : Fin (n + 1)} (hj : j.val ≤ t)
    (i₁ i₂ : Fin n) (σ : PHPVar n → Bool) (b : Bool) :
    remHoleUsed n t i₂ (Function.update σ (i₁, j) b) = remHoleUsed n t i₂ σ := by
  unfold remHoleUsed
  simp only [decide_eq_decide]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have hne : (i₂, k) ≠ (i₁, j) := fun h => by
    have : k.val = j.val := congrArg (fun p => p.2.val) h
    omega
  rw [Function.update_of_ne hne]

private theorem hUsedBefore_update_le {n t s : ℕ} {j : Fin (n + 1)} (hj : j.val ≤ t)
    (i₁ : Fin n) (σ : PHPVar n → Bool) (b : Bool) :
    hUsedBefore n t s (Function.update σ (i₁, j) b) = hUsedBefore n t s σ := by
  unfold hUsedBefore
  congr 1; ext i
  simp [remHoleUsed_update_le hj]

private theorem hUsedFrom_update_lt {n : ℕ} {t : Fin (n + 1)} {s : ℕ} {i₁ : Fin n}
    {j₁ : Fin (n + 1)} (hlt : j₁.val < t.val ∨ (j₁ = t ∧ i₁.val < s))
    (σ : PHPVar n → Bool) (b : Bool) :
    hUsedFrom n t s (Function.update σ (i₁, j₁) b) = hUsedFrom n t s σ := by
  unfold hUsedFrom
  have hj_le : j₁.val ≤ t.val := by rcases hlt with h | ⟨rfl, _⟩ <;> omega
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, remHoleUsed_update_le hj_le]
  refine and_congr_right fun hi => or_congr_left ?_
  have hne : (i, t) ≠ (i₁, j₁) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨hi', ht'⟩
    have hi'' : i.val = i₁.val := congrArg Fin.val hi'
    have ht'' : t.val = j₁.val := congrArg Fin.val ht'
    rcases hlt with h1 | ⟨_, h2⟩ <;> omega
  rw [Function.update_of_ne hne]

private theorem pigeonPlacedFrom_update_lt {n : ℕ} {t : Fin (n + 1)} {s : ℕ} {i₁ : Fin n}
    {j₁ : Fin (n + 1)} (hlt : j₁ ≠ t ∨ i₁.val < s) (σ : PHPVar n → Bool) (b : Bool) :
    pigeonPlacedFrom n t s (Function.update σ (i₁, j₁) b) = pigeonPlacedFrom n t s σ := by
  unfold pigeonPlacedFrom
  simp only [decide_eq_decide]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hne : (i, t) ≠ (i₁, j₁) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨hi', ht'⟩
    have hi'' : i.val = i₁.val := congrArg Fin.val hi'
    rcases hlt with h1 | h2
    · exact h1 ht'.symm
    · omega
  rw [Function.update_of_ne hne]

/-- **Unified H-bucket step identity**: for any pigeon `t` and hole `s`, existentially quantifying
`(s, t)` from `hStageFn n t s ∧ HoleClauses(s, t)` yields `hStageFn n t (s + 1)`. -/
theorem exists_hStage_step {n : ℕ} (t : Fin (n + 1)) (s : Fin n) (σ : PHPVar n → Bool) :
    (∃ b : Bool,
      let σ' := Function.update σ (s, t) b
      hStageFn n t s.val σ' = true ∧
      holeClausesPrefix n s t ((List.finRange (n + 1)).filter (t < ·)).length σ' = true) ↔
      hStageFn n t (s.val + 1) σ = true := by
  have hC_le : hUsedBefore n t.val s.val σ ≤ s.val := hUsedBefore_le n t.val s.val σ
  simp only [Bool.exists_bool, hStageFn, decide_eq_true_eq, holeClausesPrefix_full_h_iff,
    pigeonPlacedFrom_succ_iff, Function.update_self,
    hUsedBefore_update_le (le_refl t.val), remHoleUsed_update_le (le_refl t.val),
    pigeonPlacedFrom_update_lt (Or.inr (Nat.lt_succ_self s.val))]
  have huf0 : hUsedFrom n t s.val (Function.update σ (s, t) false) =
      hUsedFrom n t (s.val + 1) σ + if remHoleUsed n t.val s σ = true then 1 else 0 := by
    rw [hUsedFrom_eq_succ t s, hUsedFrom_update_lt (Or.inr ⟨rfl, Nat.lt_succ_self s.val⟩),
      Function.update_self, remHoleUsed_update_le (le_refl t.val)]
    simp
  have huf1 : hUsedFrom n t s.val (Function.update σ (s, t) true) =
      hUsedFrom n t (s.val + 1) σ + 1 := by
    rw [hUsedFrom_eq_succ t s, hUsedFrom_update_lt (Or.inr ⟨rfl, Nat.lt_succ_self s.val⟩),
      Function.update_self]
    simp
  rw [huf0, huf1, hUsedBefore_succ s σ]
  cases hr : remHoleUsed n t.val s σ <;>
    cases hw : pigeonPlacedFrom n t (s.val + 1) σ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and,
      and_false, false_or, or_false, or_true, and_true, true_imp_iff, false_imp_iff,
      Nat.add_zero, eq_self] <;>
    omega

/-! ### Boundary identifications with `pigeonElimFn` and `phpPigeonClause` -/

theorem hStageFn_zero {n : ℕ} (t : Fin (n + 1)) (σ : PHPVar n → Bool) :
    hStageFn n t 0 σ = (pigeonElimFn n t.val σ && (phpPigeonClause n t).eval σ) := by
  unfold hStageFn pigeonElimFn hUsedBefore hUsedFrom pigeonPlacedFrom remHoleUsed
  have hC : (Finset.univ.filter fun i : Fin n =>
      i.val < 0 ∧ decide (∃ k : Fin (n + 1), t.val < k.val ∧ σ (i, k) = true) = true) = ∅ := by
    ext i; simp
  have hD : (Finset.univ.filter fun i : Fin n =>
      0 ≤ i.val ∧ (σ (i, t) = true ∨
        decide (∃ k : Fin (n + 1), t.val < k.val ∧ σ (i, k) = true) = true)) =
      (Finset.univ.filter fun i : Fin n =>
        ∃ k : Fin (n + 1), t.val ≤ k.val ∧ σ (i, k) = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, decide_eq_true_eq]
    constructor
    · rintro (ht | ⟨k, hlt, hval⟩)
      · exact ⟨t, le_rfl, ht⟩
      · exact ⟨k, Nat.le_of_lt hlt, hval⟩
    · rintro ⟨k, hle, hval⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (Fin.ext heq.symm ▸ hval)
      · exact Or.inr ⟨k, hlt, hval⟩
  rw [hC, Finset.card_empty, Nat.zero_add, hD, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, eval_phpPigeonClause, Nat.not_lt_zero,
    false_and, or_false, Nat.zero_le, true_and, and_comm]

theorem hStageFn_zero_pigeon0 {n : ℕ} (σ : PHPVar n → Bool) :
    hStageFn n ⟨0, Nat.zero_lt_succ n⟩ 0 σ =
      (phpPigeonClause n ⟨0, Nat.zero_lt_succ n⟩).eval σ := by
  rw [hStageFn_zero]
  have h0 : pigeonElimFn n 0 σ = true := by
    unfold pigeonElimFn
    rw [decide_eq_true_eq, Nat.sub_zero]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [h0, Bool.true_and]

theorem hStageFn_end {n : ℕ} {t : Fin (n + 1)} (ht : t.val < n) (σ : PHPVar n → Bool) :
    hStageFn n t n σ = pigeonElimFn n (t.val + 1) σ := by
  unfold hStageFn pigeonElimFn hUsedBefore hUsedFrom pigeonPlacedFrom remHoleUsed
  have hW : decide (∃ i : Fin n, n ≤ i.val ∧ σ (i, t) = true) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨i, hi, _⟩
    exact Nat.not_le_of_lt i.isLt hi
  have hD : (Finset.univ.filter fun i : Fin n =>
      n ≤ i.val ∧ (σ (i, t) = true ∨
        decide (∃ k : Fin (n + 1), t.val < k.val ∧ σ (i, k) = true) = true)) = ∅ := by
    ext i; simp [Nat.not_le_of_lt i.isLt]
  have hC : (Finset.univ.filter fun i : Fin n =>
      i.val < n ∧ decide (∃ k : Fin (n + 1), t.val < k.val ∧ σ (i, k) = true) = true) =
      (Finset.univ.filter fun i : Fin n =>
        ∃ k : Fin (n + 1), t.val + 1 ≤ k.val ∧ σ (i, k) = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, decide_eq_true_eq,
      Nat.succ_le_iff]
  rw [hW, hD, Finset.card_empty, Nat.add_zero, hC, Bool.eq_iff_iff]
  simp only [Bool.false_eq_true, false_and, false_or, decide_eq_true_eq]
  omega

/-- Final skip identity at `(s = n - 1, t = n - 1)`: conjoining `hStageFn n (n - 1) (n - 1)` with
the single remaining hole clause `(¬p_{n-1, n-1} ∨ ¬p_{n-1, n})` loses dependence on
`(n - 1, n - 1)` and equals `pigeonElimFn n n` (`∀ i, σ (i, n) = false`). -/
theorem hStageFn_last_and_holeClause {n : ℕ} (hn2 : 2 ≤ n) (σ : PHPVar n → Bool) :
    (hStageFn n ⟨n - 1, by omega⟩ (n - 1) σ &&
      (phpHoleClause n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩).eval σ) =
      pigeonElimFn n n σ := by
  let t : Fin (n + 1) := ⟨n - 1, by omega⟩
  let s : Fin n := ⟨n - 1, by omega⟩
  have hW_iff : pigeonPlacedFrom n t (n - 1) σ = true ↔ σ (s, t) = true := by
    unfold pigeonPlacedFrom
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hval⟩
      have his : i = s := Fin.ext (by have := i.isLt; dsimp only [s]; omega)
      exact his ▸ hval
    · intro h; exact ⟨s, le_rfl, h⟩
  have hrem_iff : ∀ i : Fin n, remHoleUsed n (n - 1) i σ = true ↔
      σ (i, ⟨n, Nat.lt_succ_self n⟩) = true := by
    intro i
    unfold remHoleUsed
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hval⟩
      have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := k.isLt; dsimp only; omega)
      exact hkn ▸ hval
    · intro h; exact ⟨⟨n, Nat.lt_succ_self n⟩, by dsimp only; omega, h⟩
  have hD_eq : hUsedFrom n t (n - 1) σ =
      if σ (s, t) = true ∨ σ (s, ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0 := by
    unfold hUsedFrom
    have hset : (Finset.univ.filter fun i : Fin n =>
        n - 1 ≤ i.val ∧ (σ (i, t) = true ∨ remHoleUsed n t.val i σ = true)) =
        if σ (s, t) = true ∨ σ (s, ⟨n, Nat.lt_succ_self n⟩) = true then {s} else ∅ := by
      ext i
      by_cases his : i = s
      · subst his
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          show t.val = n - 1 from rfl, hrem_iff s]
        split_ifs with h
        · simp [s, h]
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro _; exact h
      · have hilt : ¬ n - 1 ≤ i.val := by
          have := i.isLt
          have hne : i.val ≠ n - 1 := fun h => his (Fin.ext h)
          omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hilt, false_and]
        split_ifs <;> simp [his]
    rw [hset]
    split_ifs <;> simp
  have hGn_iff : pigeonElimFn n n σ = true ↔
      hUsedBefore n (n - 1) (n - 1) σ = 0 ∧ σ (s, ⟨n, Nat.lt_succ_self n⟩) = false := by
    unfold pigeonElimFn hUsedBefore
    rw [Nat.sub_self, decide_eq_true_eq, Nat.le_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro hall
      refine ⟨fun i _ ⟨_, hr⟩ => ?_, Bool.eq_false_iff.mpr fun hs =>
        hall (Finset.mem_univ s) ⟨⟨n, Nat.lt_succ_self n⟩, le_rfl, hs⟩⟩
      exact hall (Finset.mem_univ i) ⟨⟨n, Nat.lt_succ_self n⟩, le_rfl, (hrem_iff i).mp hr⟩
    · rintro ⟨hprev, hlast⟩ i _ ⟨k, hk, hval⟩
      have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := k.isLt; dsimp only; omega)
      subst hkn
      by_cases his : i = s
      · subst his; exact Bool.noConfusion (hval.symm.trans hlast)
      · have hilt : i.val < n - 1 := by
          have := i.isLt
          have hne : i.val ≠ n - 1 := fun h => his (Fin.ext h)
          omega
        exact hprev (Finset.mem_univ i) ⟨hilt, (hrem_iff i).mpr hval⟩
  rw [Bool.eq_iff_iff, Bool.and_eq_true, eval_phpHoleClause, hGn_iff]
  unfold hStageFn
  rw [decide_eq_true_eq, hW_iff, hD_eq]
  change ((σ (s, t) = true ∧
      hUsedBefore n (n - 1) (n - 1) σ +
        (if σ (s, t) = true ∨ σ (s, ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0) ≤ n - (n - 1)) ∨
    (hUsedBefore n (n - 1) (n - 1) σ < n - 1 ∧
      hUsedBefore n (n - 1) (n - 1) σ +
        (if σ (s, t) = true ∨ σ (s, ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0) + 1 ≤
          n - (n - 1))) ∧
    (σ (s, t) = false ∨ σ (s, ⟨n, Nat.lt_succ_self n⟩) = false) ↔
    hUsedBefore n (n - 1) (n - 1) σ = 0 ∧ σ (s, ⟨n, Nat.lt_succ_self n⟩) = false
  have hn1 : n - (n - 1) = 1 := by omega
  rw [hn1]
  cases hst : σ (s, t) <;> cases hsn : σ (s, ⟨n, Nat.lt_succ_self n⟩) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and,
      and_false, false_or, or_false, or_true, and_true, Nat.add_zero, eq_self, iff_false,
      iff_self]
  · omega
  · omega
  · omega

/-! ### `BVar` persistence lemmas under `holeMajorOrder n` -/

private theorem holeClausesPrefix_update_lt_h {n : ℕ} (s : Fin n) (t : Fin (n + 1)) (r : ℕ)
    {y : PHPVar n} (hy : holeMajorOrder n y < holeMajorOrder n (s, t))
    (σ : PHPVar n → Bool) (b : Bool) :
    holeClausesPrefix n s t r (Function.update σ y b) = holeClausesPrefix n s t r σ := by
  rw [holeClausesPrefix_eq_all, holeClausesPrefix_eq_all, Bool.eq_iff_iff, List.all_eq_true,
    List.all_eq_true]
  refine forall₂_congr fun k hk => ?_
  have htk : t < k := by
    have := List.mem_of_mem_take hk
    simpa using this
  have hne1 : (s, t) ≠ y := fun h => by subst h; exact lt_irrefl _ hy
  have hne2 : (s, k) ≠ y := fun h => by
    subst h
    exact lt_asymm hy ((holeMajorOrder_lt_iff n (s, t) (s, k)).mpr (Or.inl htk))
  rw [eval_phpHoleClause, eval_phpHoleClause, Function.update_of_ne hne1,
    Function.update_of_ne hne2]

/-- `BVar` of the post-pigeon-elimination function `pigeonElimFn n t` (`1 ≤ t ≤ n`). -/
theorem pigeonElimFn_bvar {n : ℕ} (hn : 0 < n) (t : Fin (n + 1)) (ht : 1 ≤ t.val)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ = pigeonElimFn n t.val σ) :
    ∃ h : u.vars.Nonempty,
      holeMajorOrder n (u.bvar (holeMajorOrder n) h) =
        holeMajorOrder n (⟨0, hn⟩, t) := by
  apply bvar_eq_of_depends_and_min hu (⟨0, hn⟩, t)
  · let σ : PHPVar n → Bool := fun p =>
      decide (p.2 = t ∧ 1 ≤ p.1.val ∧ p.1.val ≤ n - t.val)
    refine ⟨σ, ?_⟩
    have hcard : ∀ b : Bool,
        (Finset.univ.filter fun i : Fin n =>
          ∃ k : Fin (n + 1), t.val ≤ k.val ∧
            Function.update σ (⟨0, hn⟩, t) b (i, k) = true).card =
        (n - t.val) + if b = true then 1 else 0 := by
      intro b
      have hset : (Finset.univ.filter fun i : Fin n =>
          ∃ k : Fin (n + 1), t.val ≤ k.val ∧
            Function.update σ (⟨0, hn⟩, t) b (i, k) = true) =
          (Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ n - t.val) ∪
          (if b = true then {⟨0, hn⟩} else ∅) := by
        ext i
        by_cases hi0 : i = ⟨0, hn⟩
        · subst hi0
          cases b
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
              ↓reduceIte, Finset.union_empty]
            constructor
            · rintro ⟨k, _, hk⟩
              by_cases hkt : k = t
              · subst hkt; simp at hk
              · have hne : ((⟨0, hn⟩, k) : PHPVar n) ≠ (⟨0, hn⟩, t) :=
                  fun h => hkt (congrArg Prod.snd h)
                rw [Function.update_of_ne hne] at hk
                simp [σ, hkt] at hk
            · intro h; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
              Finset.mem_union, Finset.mem_singleton, or_true, iff_true]
            exact ⟨t, le_rfl, by simp⟩
        · have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
          have hne : ∀ k : Fin (n + 1), (i, k) ≠ (⟨0, hn⟩, t) :=
            fun k h => hi0 (congrArg Prod.fst h)
          cases b <;>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
              Bool.false_eq_true, Finset.mem_union, Finset.mem_singleton, hi0, or_false,
              Finset.union_empty, hi_pos]
          · constructor
            · rintro ⟨k, _, hk⟩
              rw [Function.update_of_ne (hne k)] at hk
              simp only [σ, decide_eq_true_eq] at hk
              exact hk.2.2
            · intro hle
              exact ⟨t, le_rfl, by rw [Function.update_of_ne (hne t)]; simp [σ, hi_pos, hle]⟩
          · constructor
            · rintro ⟨k, _, hk⟩
              rw [Function.update_of_ne (hne k)] at hk
              simp only [σ, decide_eq_true_eq] at hk
              exact hk.2.2
            · intro hle
              exact ⟨t, le_rfl, by rw [Function.update_of_ne (hne t)]; simp [σ, hi_pos, hle]⟩
      have hcard_mid :
          (Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ n - t.val).card = n - t.val := by
        have hbij : (Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ n - t.val) =
            (Finset.univ : Finset (Fin (n - t.val))).image (fun x => ⟨x.val + 1, by omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨x, rfl⟩
            exact ⟨Nat.succ_pos _, x.isLt⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Fin.ext (by simpa [Fin.ext_iff] using hab)
      rw [hset]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Nat.add_zero]
        exact hcard_mid
      · simp only [↓reduceIte]
        rw [Finset.card_union_of_disjoint]
        · rw [hcard_mid, Finset.card_singleton]
        · rw [Finset.disjoint_singleton_right]
          simp
    rw [hev, hev]
    unfold pigeonElimFn
    rw [hcard false, hcard true]
    simp
  · intro y hy σ
    rw [hev, hev]
    have hy_lt : y.2.val < t.val := by
      rw [holeMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (Nat.not_lt_zero _)
    unfold pigeonElimFn
    congr 1; congr 1; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have hne : (i, k) ≠ y := fun h => by
      have : k.val = y.2.val := congrArg (fun p => p.2.val) h
      omega
    rw [Function.update_of_ne hne, Function.update_of_ne hne]

/-- `BVar` persistence during H-bucket conjunctions at `(s, t)` (`t < n`, and excluding the final
skip step `t = n - 1, s = n - 1, r > 0`). -/
theorem hStage_acc_bvar {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (t : Fin (n + 1)) (ht : t.val < n) (s : Fin n) (r : ℕ)
    (hr : r ≤ ((List.finRange (n + 1)).filter (t < ·)).length)
    (hnotLastSkip : ¬ (t.val = n - 1 ∧ s.val = n - 1 ∧ 0 < r))
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ = (hStageFn n t s.val σ && holeClausesPrefix n s t r σ)) :
    ∃ h : u.vars.Nonempty,
      holeMajorOrder n (u.bvar (holeMajorOrder n) h) = holeMajorOrder n (s, t) := by
  apply bvar_eq_of_depends_and_min hu (s, t)
  · by_cases hr0 : r = 0
    · subst hr0
      -- `r = 0`: pick `S ⊆ Fin n` of cardinality `n - t` containing `s` (`s` plus `n - t - 1`
      -- other holes), and set `(i, n) = true` iff `i ∈ S`.
      let m := n - t.val - 1
      let S : Finset (Fin n) :=
        {s} ∪ (Finset.univ.filter fun i : Fin n =>
          (i.val < s.val ∧ i.val < m) ∨ (s.val < i.val ∧ i.val ≤ m))
      have hs_mem : s ∈ S := Finset.mem_union_left _ (Finset.mem_singleton_self s)
      have hS_card : S.card = n - t.val := by
        have hdisj : Disjoint ({s} : Finset (Fin n))
            (Finset.univ.filter fun i : Fin n =>
              (i.val < s.val ∧ i.val < m) ∨ (s.val < i.val ∧ i.val ≤ m)) := by
          rw [Finset.disjoint_singleton_left]
          simp
        have hother : (Finset.univ.filter fun i : Fin n =>
            (i.val < s.val ∧ i.val < m) ∨ (s.val < i.val ∧ i.val ≤ m)).card = m := by
          have hbij : (Finset.univ.filter fun i : Fin n =>
              (i.val < s.val ∧ i.val < m) ∨ (s.val < i.val ∧ i.val ≤ m)) =
              (Finset.univ : Finset (Fin m)).image fun x =>
                if x.val < s.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨⟨i.val, h2⟩, by simp [h1]⟩
              · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
                have hnot : ¬ i.val - 1 < s.val := by omega
                simp [hnot, Fin.ext_iff]; omega
            · rintro ⟨x, rfl⟩
              split_ifs with hx
              · exact Or.inl ⟨hx, x.isLt⟩
              · exact Or.inr ⟨by dsimp only; omega, x.isLt⟩
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            simp only at hab
            split_ifs at hab with ha hb hb <;>
              simp only [Fin.ext_iff] at hab <;>
              exact Fin.ext (by omega)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hother]
        dsimp only [m]
        omega
      let σ : PHPVar n → Bool := fun p => decide (p.2.val = n ∧ p.1 ∈ S)
      refine ⟨σ, ?_⟩
      have hrem : ∀ (b : Bool) (i : Fin n),
          remHoleUsed n t.val i (Function.update σ (s, t) b) = decide (i ∈ S) := by
        intro b i
        rw [remHoleUsed_update_le (le_refl t.val)]
        unfold remHoleUsed
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨k, _, hk⟩
          simp only [σ, decide_eq_true_eq] at hk
          exact hk.2
        · intro hi
          exact ⟨⟨n, Nat.lt_succ_self n⟩, ht, by simp [σ, hi]⟩
      have hW : ∀ b : Bool, pigeonPlacedFrom n t s.val (Function.update σ (s, t) b) = b := by
        intro b
        rw [Bool.eq_iff_iff]
        unfold pigeonPlacedFrom
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨i, _, hi⟩
          by_cases his : i = s
          · subst his; simpa using hi
          · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
            rw [Function.update_of_ne hne] at hi
            simp only [σ, decide_eq_true_eq] at hi
            omega
        · intro hb
          exact ⟨s, le_rfl, by simp [hb]⟩
      have hsum : ∀ b : Bool,
          hUsedBefore n t.val s.val (Function.update σ (s, t) b) +
            hUsedFrom n t s.val (Function.update σ (s, t) b) = n - t.val := by
        intro b
        have h1 : (Finset.univ.filter fun i : Fin n =>
            i.val < s.val ∧ remHoleUsed n t.val i (Function.update σ (s, t) b) = true) =
            S.filter (fun i : Fin n => i.val < s.val) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem b i, decide_eq_true_eq,
            and_comm]
        have h2 : (Finset.univ.filter fun i : Fin n =>
            s.val ≤ i.val ∧ (Function.update σ (s, t) b (i, t) = true ∨
              remHoleUsed n t.val i (Function.update σ (s, t) b) = true)) =
            S.filter (fun i : Fin n => s.val ≤ i.val) := by
          ext i
          by_cases his : i = s
          · subst his
            simp [hrem, hs_mem]
          · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_of_ne hne,
              hrem b i, decide_eq_true_eq, σ, show t.val ≠ n by omega, false_and, false_or,
              and_comm]
        unfold hUsedBefore hUsedFrom
        rw [h1, h2, ← Finset.card_union_of_disjoint]
        · have hunion : S.filter (fun i : Fin n => i.val < s.val) ∪
              S.filter (fun i : Fin n => s.val ≤ i.val) = S := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; rcases lt_or_ge i.val s.val with hlt | hge
              · exact Or.inl ⟨h, hlt⟩
              · exact Or.inr ⟨h, hge⟩
          rw [hunion, hS_card]
        · rw [Finset.disjoint_filter]
          intro i _ hlt hge; omega
      rw [hev, hev]
      unfold hStageFn
      rw [holeClausesPrefix_zero, holeClausesPrefix_zero, hW false, hW true, hsum false, hsum true]
      simp
    · -- `r > 0`: split on `t.val + 1 < n` (so `2 ≤ n - t`) vs `t.val = n - 1` (`s < n - 1`)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have htake_ne : (((List.finRange (n + 1)).filter (t < ·)).take r).length > 0 := by
        rw [List.length_take]; omega
      let k₀ := (((List.finRange (n + 1)).filter (t < ·)).take r)[0]'htake_ne
      have hk₀_mem : k₀ ∈ ((List.finRange (n + 1)).filter (t < ·)).take r :=
        List.getElem_mem htake_ne
      have htk₀ : t < k₀ := by simpa using List.mem_of_mem_take hk₀_mem
      by_cases ht2 : t.val + 1 < n
      · -- `2 ≤ n - t`: set `(s, k₀) = true`, and if `s = 0` also set `(1, t) = true`.
        let σ : PHPVar n → Bool := fun p =>
          decide (p = (s, k₀) ∨ (s.val = 0 ∧ p = (⟨1, hn2⟩, t)))
        refine ⟨σ, ?_⟩
        have hpre0 : holeClausesPrefix n s t r (Function.update σ (s, t) false) = true := by
          rw [holeClausesPrefix_eq_all, List.all_eq_true]
          intro k _
          rw [eval_phpHoleClause]
          exact Or.inl (by simp)
        have hpre1 : holeClausesPrefix n s t r (Function.update σ (s, t) true) = false := by
          rw [holeClausesPrefix_eq_all, Bool.eq_false_iff, ne_eq, List.all_eq_true]
          intro hall
          have hne : (s, k₀) ≠ (s, t) := fun h => htk₀.ne' (congrArg Prod.snd h)
          have hcl := hall k₀ hk₀_mem
          rw [eval_phpHoleClause] at hcl
          simp [Function.update_of_ne hne, σ] at hcl
        have hstage0 : hStageFn n t s.val (Function.update σ (s, t) false) = true := by
          have hrem : ∀ i : Fin n,
              remHoleUsed n t.val i (Function.update σ (s, t) false) = decide (i = s) := by
            intro i
            rw [remHoleUsed_update_le (le_refl t.val)]
            unfold remHoleUsed
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨k, htk, hk⟩
              simp only [σ, decide_eq_true_eq, Prod.ext_iff] at hk
              rcases hk with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
              · rfl
              · exact absurd htk (lt_irrefl _)
            · rintro rfl
              exact ⟨k₀, htk₀, by simp [σ]⟩
          have hC : hUsedBefore n t.val s.val (Function.update σ (s, t) false) = 0 := by
            unfold hUsedBefore
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ ⟨hilt, hr⟩
            rw [hrem i, decide_eq_true_eq] at hr
            subst hr; exact lt_irrefl _ hilt
          by_cases hs0 : s.val = 0
          · have hW : pigeonPlacedFrom n t s.val (Function.update σ (s, t) false) = true := by
              unfold pigeonPlacedFrom
              rw [decide_eq_true_eq]
              refine ⟨⟨1, hn2⟩, by omega, ?_⟩
              have hne : ((⟨1, hn2⟩, t) : PHPVar n) ≠ (s, t) := by
                intro h; have : (1 : ℕ) = s.val := congrArg (fun p => p.1.val) h; omega
              rw [Function.update_of_ne hne]
              simp [σ, hs0]
            have hD : hUsedFrom n t s.val (Function.update σ (s, t) false) ≤ 2 := by
              unfold hUsedFrom
              have hsub : (Finset.univ.filter fun i : Fin n =>
                  s.val ≤ i.val ∧ (Function.update σ (s, t) false (i, t) = true ∨
                    remHoleUsed n t.val i (Function.update σ (s, t) false) = true)) ⊆
                  {s, ⟨1, hn2⟩} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem i,
                  decide_eq_true_eq] at hi
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases hi.2 with hv | rfl
                · by_cases his : i = s
                  · exact Or.inl his
                  · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
                    rw [Function.update_of_ne hne] at hv
                    simp only [σ, decide_eq_true_eq, Prod.ext_iff] at hv
                    rcases hv with ⟨_, htk⟩ | ⟨_, hi1, _⟩
                    · exact absurd htk htk₀.ne
                    · exact Or.inr hi1
                · exact Or.inl rfl
              exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
            unfold hStageFn
            rw [decide_eq_true_eq, hW, hC, Nat.zero_add]
            exact Or.inl ⟨rfl, by omega⟩
          · have hD : hUsedFrom n t s.val (Function.update σ (s, t) false) ≤ 1 := by
              unfold hUsedFrom
              have hsub : (Finset.univ.filter fun i : Fin n =>
                  s.val ≤ i.val ∧ (Function.update σ (s, t) false (i, t) = true ∨
                    remHoleUsed n t.val i (Function.update σ (s, t) false) = true)) ⊆ {s} := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem i,
                  decide_eq_true_eq] at hi
                simp only [Finset.mem_singleton]
                rcases hi.2 with hv | rfl
                · by_cases his : i = s
                  · exact his
                  · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
                    rw [Function.update_of_ne hne] at hv
                    simp only [σ, decide_eq_true_eq, Prod.ext_iff, hs0, false_and, or_false] at hv
                    exact absurd hv.2 htk₀.ne
                · rfl
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s)
            unfold hStageFn
            rw [decide_eq_true_eq, hC, Nat.zero_add]
            exact Or.inr ⟨Nat.pos_of_ne_zero hs0, by omega⟩
        rw [hev, hev, hstage0, hpre0, hpre1]
        simp
      · -- `t.val = n - 1` and `s.val < n - 1`
        have ht_last : t.val = n - 1 := by omega
        have hs_lt : s.val < n - 1 := by
          by_contra hge
          exact hnotLastSkip ⟨ht_last, by omega, hr_pos⟩
        by_cases hs0 : s.val = 0
        · -- `s = 0`, `t = n - 1`: `σ = false` separates `b = false` from `b = true`
          let σ : PHPVar n → Bool := fun _ => false
          refine ⟨σ, ?_⟩
          have hrem : ∀ (b : Bool) (i : Fin n),
              remHoleUsed n t.val i (Function.update σ (s, t) b) = false := by
            intro b i
            rw [remHoleUsed_update_le (le_refl t.val)]
            unfold remHoleUsed; simp [σ]
          have hC : ∀ b : Bool, hUsedBefore n t.val s.val (Function.update σ (s, t) b) = 0 := by
            intro b; unfold hUsedBefore; simp [hs0]
          have hD : ∀ b : Bool, hUsedFrom n t s.val (Function.update σ (s, t) b) =
              if b = true then 1 else 0 := by
            intro b
            unfold hUsedFrom
            have hset : (Finset.univ.filter fun i : Fin n =>
                s.val ≤ i.val ∧ (Function.update σ (s, t) b (i, t) = true ∨
                  remHoleUsed n t.val i (Function.update σ (s, t) b) = true)) =
                if b = true then {s} else ∅ := by
              ext i
              by_cases his : i = s
              · subst his; cases b <;> simp [hrem]
              · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
                rw [Finset.mem_filter, hrem b i, Function.update_of_ne hne]
                cases b <;> simp [σ, his]
            rw [hset]; cases b <;> simp
          have hW : ∀ b : Bool, pigeonPlacedFrom n t s.val (Function.update σ (s, t) b) = b := by
            intro b
            rw [Bool.eq_iff_iff]; unfold pigeonPlacedFrom; rw [decide_eq_true_eq]
            constructor
            · rintro ⟨i, _, hi⟩
              by_cases his : i = s
              · subst his; simpa using hi
              · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
                rw [Function.update_of_ne hne] at hi; simp [σ] at hi
            · intro hb; exact ⟨s, le_rfl, by simp [hb]⟩
          have hpre1 : holeClausesPrefix n s t r (Function.update σ (s, t) true) = true := by
            rw [holeClausesPrefix_eq_all, List.all_eq_true]
            intro k hk
            have htk : t < k := by simpa using List.mem_of_mem_take hk
            have hne : (s, k) ≠ (s, t) := fun h => htk.ne' (congrArg Prod.snd h)
            rw [eval_phpHoleClause]
            exact Or.inr (by rw [Function.update_of_ne hne])
          rw [hev, hev, hpre1]
          unfold hStageFn
          rw [hW false, hW true, hC false, hC true, hD false, hD true, hs0, ht_last]
          simp [show 1 ≤ n - (n - 1) by omega]
        · -- `1 ≤ s < n - 1`, `t = n - 1`: set `(n - 1, t) = true`, all else `false`
          let sLast : Fin n := ⟨n - 1, by omega⟩
          have hss : sLast ≠ s := fun h => by
            have : n - 1 = s.val := congrArg Fin.val h; omega
          let σ : PHPVar n → Bool := fun p => decide (p = (sLast, t))
          refine ⟨σ, ?_⟩
          have hrem : ∀ (b : Bool) (i : Fin n),
              remHoleUsed n t.val i (Function.update σ (s, t) b) = false := by
            intro b i
            rw [remHoleUsed_update_le (le_refl t.val)]
            unfold remHoleUsed; rw [decide_eq_false_iff_not]
            rintro ⟨k, htk, hk⟩
            simp only [σ, decide_eq_true_eq, Prod.ext_iff] at hk
            exact htk.ne' (congrArg Fin.val hk.2)
          have hC : ∀ b : Bool, hUsedBefore n t.val s.val (Function.update σ (s, t) b) = 0 := by
            intro b; unfold hUsedBefore; simp [hrem]
          have hD : ∀ b : Bool, hUsedFrom n t s.val (Function.update σ (s, t) b) =
              1 + if b = true then 1 else 0 := by
            intro b
            unfold hUsedFrom
            have hset : (Finset.univ.filter fun i : Fin n =>
                s.val ≤ i.val ∧ (Function.update σ (s, t) b (i, t) = true ∨
                  remHoleUsed n t.val i (Function.update σ (s, t) b) = true)) =
                {sLast} ∪ if b = true then {s} else ∅ := by
              ext i
              by_cases his : i = s
              · rw [his]; cases b <;> simp [hrem, Ne.symm hss]
              · have hne : (i, t) ≠ (s, t) := fun h => his (congrArg Prod.fst h)
                rw [Finset.mem_filter, hrem b i]
                cases b <;> simp only [Finset.mem_univ, true_and,
                  Function.update_of_ne hne, Bool.false_eq_true, or_false, σ,
                  decide_eq_true_eq, Prod.ext_iff, and_true, Finset.mem_union,
                  Finset.mem_singleton, ↓reduceIte, Finset.union_empty, his]
                · exact ⟨fun h => h.2, fun h => ⟨h ▸ by dsimp only [sLast]; omega, h⟩⟩
                · exact ⟨fun h => h.2, fun h => ⟨h ▸ by dsimp only [sLast]; omega, h⟩⟩
            rw [hset]
            cases b
            · simp
            · simp only [↓reduceIte]
              rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hss)]
              simp
          have hW0 : pigeonPlacedFrom n t s.val (Function.update σ (s, t) false) = true := by
            unfold pigeonPlacedFrom; rw [decide_eq_true_eq]
            refine ⟨sLast, by dsimp only [sLast]; omega, ?_⟩
            have hne : (sLast, t) ≠ (s, t) := fun h => hss (congrArg Prod.fst h)
            rw [Function.update_of_ne hne]; simp [σ]
          have hpre0 : holeClausesPrefix n s t r (Function.update σ (s, t) false) = true := by
            rw [holeClausesPrefix_eq_all, List.all_eq_true]
            intro k _; rw [eval_phpHoleClause]; exact Or.inl (by simp)
          rw [hev, hev, hpre0]
          unfold hStageFn
          rw [hW0, hC false, hC true, hD false, hD true, ht_last]
          simp [show n - (n - 1) = 1 by omega]
  · intro y hy σ
    rw [hev, hev]
    have hlt : y.2.val < t.val ∨ (y.2 = t ∧ y.1.val < s.val) := by
      rw [holeMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
    have hjle : y.2.val ≤ t.val := by rcases hlt with h | ⟨h, _⟩ <;> [omega; exact h ▸ le_rfl]
    have hpl : y.2 ≠ t ∨ y.1.val < s.val := by
      rcases hlt with h | ⟨_, h⟩
      · exact Or.inl (fun heq => by rw [heq] at h; exact lt_irrefl _ h)
      · exact Or.inr h
    unfold hStageFn
    rw [hUsedBefore_update_le hjle, hUsedBefore_update_le hjle,
      hUsedFrom_update_lt hlt, hUsedFrom_update_lt hlt,
      pigeonPlacedFrom_update_lt hpl, pigeonPlacedFrom_update_lt hpl,
      holeClausesPrefix_update_lt_h _ _ _ hy, holeClausesPrefix_update_lt_h _ _ _ hy]

end Papers.arxiv_2306_10337
