module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_12059.TripathBase
public import Papers.arxiv_2309_12059.KeyLinear
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# `GF(2)` key-linear `BA`-start detours for `SAL` queries

This module implements the 2-step (infinite `r₀`) and 7-step (finite `r₀`) `GF(2)` key-linear
detours that ensure the stem, right branch (when length ≥ 2), and — in the triangle case — left
branch (when length ≥ 2) leave the center of a `VariableNice` tripath via `BA` edges.

## Main results

* `make_stem_ba_start`: replaces the stem so its center-incident edge is `AB` into the center.
* `make_right_ba_start`: replaces the right branch so its center-incident edge is `BA`.
* `make_left_ba_start_triangle`: on a triangle-tripath, replaces the left branch so its
  center-incident edge is `BA`.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Helper: lifting a fact/pair/branch to `α × Bool` with second coordinate `false` -/

private def liftF {α : Type*} : α → α × Bool := fun x => (x, false)

private theorem liftF_inj {α : Type*} : Function.Injective (@liftF α) := fun _ _ h =>
  (Prod.mk.inj h).1

private def liftPair {α : Type*} {S : Schema} (p : Fact α S.arity × Fact α S.arity) :
    Fact (α × Bool) S.arity × Fact (α × Bool) S.arity :=
  (liftF ∘ p.1, liftF ∘ p.2)

private theorem not_mem_key_of_fst_eq {α : Type*} [DecidableEq α] {S : Schema}
    {u : Fact (α × Bool) S.arity} {v : Fact α S.arity}
    (hfst : Prod.fst ∘ bkey S u = bkey S v) {x : α} (hx : x ∉ key S v) :
    liftF x ∉ key S u := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨i, -, hi⟩
  apply hx
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  have := congrFun hfst i
  simp only [Function.comp_apply, hi, liftF] at this
  exact this.symm

/-! ### Unified single-branch `BA`-start detour (infinite `r₀` and finite `r₀`) -/

/-- Branch-level specification for a `BA`-start detour `Q` replacing a branch `P` (`2 ≤ P.length`)
anchored at `P[0].2` with center predecessor `cPrev` (`MatchesPair q cPrev P[0].2`). -/
private theorem not_mem_key_liftF {α : Type*} [DecidableEq α] {S : Schema}
    {u : Fact (α × Bool) S.arity} {v : Fact α S.arity}
    (heq : u = liftF ∘ v) {w : α} (hw : w ∉ key S v) :
    liftF w ∉ key S u := by
  rw [heq, key_map]
  intro h
  rcases Finset.mem_image.mp h with ⟨a, ha, hae⟩
  exact hw (liftF_inj hae ▸ ha)

private def IsDetourBranch {α : Type*} {S : Schema} (q : Query S)
    (P : List (Fact α S.arity × Fact α S.arity)) (hP2 : 2 ≤ P.length)
    (Q : List (Fact (α × Bool) S.arity × Fact (α × Bool) S.arity)) : Prop :=
  ∃ hQ2 : 2 ≤ Q.length,
    (Q[0]'(by omega)).2 = liftF ∘ (P[0]'(by omega)).2 ∧
    (∀ j (hj : j < Q.length), j + 1 < Q.length →
      KeyEq S (Q[j]).1 (Q[j]).2 ∧ (Q[j]).1 ≠ (Q[j]).2) ∧
    (∀ j (hj : j + 1 < Q.length), MatchesUnord q (Q[j]).1 (Q[j + 1]).2) ∧
    MatchesPair q (Q[1]'(by omega)).2 (Q[0]'(by omega)).1 ∧
    (Q.map fun p => bkey S p.2).Nodup ∧
    (∀ j (hj : j < Q.length), (∀ i, (bkey S (Q[j]).2 i).2 = false) →
      Prod.fst ∘ bkey S (Q[j]).2 ∈ P.map fun p => bkey S p.2) ∧
    Prod.fst ∘ bkey S (Q[Q.length - 1]'(by omega)).2 =
      bkey S (P[P.length - 1]'(by omega)).2

/-- Universal 2-step `BA`-start detour for ANY branch `P` when `¬∃ r, ForcedAB q r`. -/
private theorem detourBranch_inf {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hinf : ¬∃ r : ℕ, ForcedAB q r)
    (P : List (Fact α S.arity × Fact α S.arity)) (hP2 : 2 ≤ P.length)
    (hP_blocks : ∀ i (hi : i < P.length), i + 1 < P.length →
      KeyEq S (P[i]).1 (P[i]).2 ∧ (P[i]).1 ≠ (P[i]).2)
    (hP_edges : ∀ i (hi : i + 1 < P.length), MatchesUnord q (P[i]).1 (P[i + 1]).2)
    (hP_nodup : (P.map fun p => bkey S p.2).Nodup)
    (cPrev : Fact α S.arity) (hcPrev_m : MatchesPair q cPrev (P[0]'(by omega)).2)
    (hcPrev_nm : bkey S cPrev ∉ P.map fun p => bkey S p.2) :
    ∃ Q, IsDetourBranch q P hP2 Q := by
  classical
  let k := P.length - 1
  have hk1 : 1 ≤ k := by omega
  let dirs : List Bool := (List.range k).map fun j =>
    if hj : j + 1 < P.length then decide (MatchesPair q (P[j]).1 (P[j + 1]).2) else true
  have hdirs_len : dirs.length = k := by simp [dirs]
  obtain ⟨w, hw0_ne, hw0_step, hw_step⟩ := exists_height_walk_of_not_forcedAB hinf dirs
  obtain ⟨b₀, hb0_ne, hb0_step⟩ := exists_nonzero_keyStep_zero_right htwd
  have hb0_w0 : KeyStep q b₀ (w 0) := by
    have h1 := keyStep_vxor hb0_step hw0_step
    rwa [vxor_zero, zero_vxor] at h1
  -- Lift center edges `(cPrev, P[0].2)` with `(b₀, 0)` and `(b₀, w 0)`
  obtain ⟨q1_b, q0_a, hq1b_q0a, hq1b_1, hq0a_1, hq1b_k, hq0a_k⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb0_step
  obtain ⟨q1_a, q2_b, hq1a_q2b, hq1a_1, hq2b_1, hq1a_k, hq2b_k⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb0_w0
  -- Lift each original branch edge `j` (`0 ≤ j < k`) with `(w j, w (j + 1))`
  let liftE (j : ℕ) (hj : j + 1 < P.length) :
      { p : Fact (α × Bool) S.arity × Fact (α × Bool) S.arity //
        MatchesUnord q p.1 p.2 ∧
        (∀ r, (p.1 r).1 = (P[j]).1 r) ∧ (∀ r, (p.2 r).1 = (P[j + 1]).2 r) ∧
        bkey S p.1 = (fun i => (bkey S (P[j]).1 i, w ⟨j, by omega⟩ i)) ∧
        bkey S p.2 = (fun i => (bkey S (P[j + 1]).2 i, w ⟨j + 1, by omega⟩ i)) } := by
    have hdj : dirs[j]'(by omega) = decide (MatchesPair q (P[j]).1 (P[j + 1]).2) := by
      simp [dirs, hj]
    by_cases hab : MatchesPair q (P[j]).1 (P[j + 1]).2
    · have hst : KeyStep q (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) :=
        (hw_step ⟨j, by omega⟩).1 (by rw [hdj]; simp [hab])
      have hex := exists_prod_matchesPair_of_keyStepA hab hst
      exact ⟨(hex.choose, hex.choose_spec.choose), Or.inl hex.choose_spec.choose_spec.1,
        hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.1,
        hex.choose_spec.choose_spec.2.2.2.1, hex.choose_spec.choose_spec.2.2.2.2⟩
    · have hba : MatchesPair q (P[j + 1]).2 (P[j]).1 := (hP_edges j hj).resolve_left hab
      have hst : KeyStep q (w ⟨j + 1, by omega⟩) (w ⟨j, by omega⟩) :=
        (hw_step ⟨j, by omega⟩).2 (by rw [hdj]; simp [hab])
      have hex := exists_prod_matchesPair_of_keyStepA hba hst
      exact ⟨(hex.choose_spec.choose, hex.choose), Or.inr hex.choose_spec.choose_spec.1,
        hex.choose_spec.choose_spec.2.2.1, hex.choose_spec.choose_spec.2.1,
        hex.choose_spec.choose_spec.2.2.2.2, hex.choose_spec.choose_spec.2.2.2.1⟩
  let Q : List (Fact (α × Bool) S.arity × Fact (α × Bool) S.arity) :=
    (q0_a, liftF ∘ (P[0]'(by omega)).2) ::
    (q1_a, q1_b) ::
    (List.range P.length).map fun j =>
      if hj : j + 1 < P.length then
        if hpos : 0 < j then
          ((liftE j hj).1.1, (liftE (j - 1) (by omega)).1.2)
        else ((liftE j hj).1.1, q2_b)
      else ((liftE (P.length - 2) (by omega)).1.2, (liftE (P.length - 2) (by omega)).1.2)
  have hQlen : Q.length = P.length + 2 := by simp [Q]
  have hQ0 : Q[0]'(by omega) = (q0_a, liftF ∘ (P[0]'(by omega)).2) := rfl
  have hQ1 : Q[1]'(by omega) = (q1_a, q1_b) := rfl
  have hQ2p : ∀ j (hj : j < P.length),
      Q[j + 2]'(by omega) =
        if hlt : j + 1 < P.length then
          if hpos : 0 < j then
            ((liftE j hlt).1.1, (liftE (j - 1) (by omega)).1.2)
          else ((liftE j hlt).1.1, q2_b)
        else ((liftE (P.length - 2) (by omega)).1.2, (liftE (P.length - 2) (by omega)).1.2) := by
    intro j hj
    simp only [Q, List.getElem_cons_succ, List.getElem_map]
    have hrg : (List.range P.length)[j]'(by simp; omega) = j := List.getElem_range (by simp; omega)
    generalize (List.range P.length)[j]'(by simp; omega) = m at hrg ⊢; subst hrg; rfl
  have hQbkey2 : ∀ j (hj : j < P.length),
      bkey S (Q[j + 2]'(by omega)).2 =
        fun i => (bkey S (P[j]).2 i, w ⟨j, by omega⟩ i) := by
    intro j hj
    rw [hQ2p j hj]; split_ifs with hlt hpos
    · have hsub : j - 1 + 1 = j := by omega
      have hk := (liftE (j - 1) (by omega)).2.2.2.2.2
      funext i; simp only [hk, hsub]
    · have hj0 : j = 0 := by omega
      subst hj0; exact hq2b_k
    · have hlast : P.length - 2 + 1 = j := by omega
      have hk := (liftE (P.length - 2) (by omega)).2.2.2.2.2
      funext i; simp only [hk, hlast]
  have hndP := List.nodup_iff_injective_getElem.mp hP_nodup
  refine ⟨Q, by omega, rfl, ?_, ?_, hq1b_q0a, ?_, ?_, ?_⟩
  · -- Blocks `KeyEq ∧ ≠`
    intro idx hi hlt
    rcases idx with _ | _ | j
    · rw [hQ0]; refine ⟨?_, ?_⟩
      · funext i; exact hq0a_k ▸ rfl
      · intro heq
        dsimp only at heq
        have hlift_m : MatchesPair q (liftF ∘ cPrev) (liftF ∘ (P[0]'(by omega)).2) :=
          matchesPair_map liftF hcPrev_m
        have hkeq := keyEq_left_of_twoWayDet htwd hlift_m (heq ▸ hq1b_q0a)
        apply hb0_ne; funext i
        have hi' := congrArg Prod.snd (congrFun hkeq i)
        rw [congrFun hq1b_k i] at hi'
        exact hi'
    · rw [hQ1]; refine ⟨hq1a_k.trans hq1b_k.symm, ?_⟩
      intro heq
      dsimp only at heq
      have hkeq := keyEq_right_of_twoWayDet htwd hq1b_q0a (heq ▸ hq1a_q2b)
      apply hw0_ne; funext i
      have hi' := congrArg Prod.snd (congrFun hkeq i)
      simpa [hq2b_k, hq0a_k, vzero_apply] using hi'
    · have hj_lt : j + 1 < P.length := by omega
      have hblk := hP_blocks j (by omega) hj_lt
      rw [hQ2p j (by omega)]
      simp only [hj_lt, ↓reduceDIte]
      split_ifs with hpos
      · refine ⟨?_, ?_⟩
        · have hk1 := (liftE j hj_lt).2.2.2.2.1
          have hk2 := (liftE (j - 1) (by omega)).2.2.2.2.2
          have hsub : j - 1 + 1 = j := by omega
          funext i; rw [congrFun hk1 i, congrFun hk2 i]
          exact Prod.ext (by simp only [hsub]; exact congrFun hblk.1 i) (by simp only [hsub])
        · intro heq; apply hblk.2; funext r
          have h1' := (liftE j hj_lt).2.2.1 r
          have h2' := (liftE (j - 1) (by omega)).2.2.2.1 r
          have hsub : j - 1 + 1 = j := by omega
          rw [← h1', heq, h2']; simp [hsub]
      · have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨?_, ?_⟩
        · have hk1 := (liftE 0 hj_lt).2.2.2.2.1
          funext i; rw [congrFun hk1 i, congrFun hq2b_k i]
          exact Prod.ext (congrFun hblk.1 i) rfl
        · intro heq; apply hblk.2; funext r
          have h1' := (liftE 0 hj_lt).2.2.1 r
          have h2' := hq2b_1 r
          rw [← h1', heq, h2']
  · -- Edges `MatchesUnord`
    intro idx hi
    rcases idx with _ | _ | j
    · rw [hQ0, hQ1]; exact Or.inr hq1b_q0a
    · rw [hQ1, hQ2p 0 (by omega)]
      simp only [show (0 : ℕ) + 1 < P.length by omega, ↓reduceDIte, Nat.lt_irrefl]
      exact Or.inl hq1a_q2b
    · have hj_lt : j + 1 < P.length := by omega
      rw [hQ2p j (by omega), hQ2p (j + 1) (by omega)]
      have h1 : (if hlt : j + 1 < P.length then
            if hpos : 0 < j then ((liftE j hlt).1.1, (liftE (j - 1) (by omega)).1.2)
            else ((liftE j hlt).1.1, q2_b)
          else ((liftE (P.length - 2) (by omega)).1.2,
            (liftE (P.length - 2) (by omega)).1.2)).1 = (liftE j hj_lt).1.1 := by
        split_ifs <;> rfl
      have h2 : (if hlt : j + 1 + 1 < P.length then
            if hpos : 0 < j + 1 then
              ((liftE (j + 1) hlt).1.1, (liftE (j + 1 - 1) (by omega)).1.2)
            else ((liftE (j + 1) hlt).1.1, q2_b)
          else ((liftE (P.length - 2) (by omega)).1.2,
            (liftE (P.length - 2) (by omega)).1.2)).2 = (liftE j hj_lt).1.2 := by
        split_ifs with hlt2 hpos2
        · have hsub : j + 1 - 1 = j := by omega
          have h' : ∀ {a b : ℕ} (ha : a + 1 < P.length) (hb : b + 1 < P.length), a = b →
              (liftE a ha).1.2 = (liftE b hb).1.2 := by rintro a _ ha _ rfl; rfl
          exact h' (by omega) hj_lt hsub
        · omega
        · have hsub : P.length - 2 = j := by omega
          have h' : ∀ {a b : ℕ} (ha : a + 1 < P.length) (hb : b + 1 < P.length), a = b →
              (liftE a ha).1.2 = (liftE b hb).1.2 := by rintro a _ ha _ rfl; rfl
          exact h' (by omega) hj_lt hsub
      rw [h1, h2]; exact (liftE j hj_lt).2.1
  · -- `Nodup` of `Q.map (bkey S ·.2)`
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha_lt : a.1 < Q.length := by simpa using a.2
    have hb_lt : b.1 < Q.length := by simpa using b.2
    simp only [List.getElem_map] at hab
    have hkey_Q : ∀ (idx : ℕ) (hidx : idx < Q.length),
        (idx = 0 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[0]'(by omega)).2 i, false)) ∨
        (idx = 1 ∧ bkey S (Q[idx]).2 = fun i => (bkey S cPrev i, b₀ i)) ∨
        (2 ≤ idx ∧ bkey S (Q[idx]).2 =
          fun i => (bkey S (P[idx - 2]'(by omega)).2 i, w ⟨idx - 2, by omega⟩ i)) := by
      intro idx hidx
      rcases idx with _ | _ | j
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hq1b_k⟩)
      · exact Or.inr (Or.inr ⟨by omega, hQbkey2 j (by omega)⟩)
    rcases hkey_Q a.1 ha_lt with ⟨ha0, hka⟩ | ⟨ha1, hka⟩ | ⟨ha2, hka⟩ <;>
    rcases hkey_Q b.1 hb_lt with ⟨hb0, hkb⟩ | ⟨hb1, hkb⟩ | ⟨hb2, hkb⟩ <;>
    rw [hka, hkb] at hab
    · exact Fin.ext (by omega)
    · exfalso; exact hb0_ne (funext fun i => (congrArg Prod.snd (congrFun hab i)).symm)
    · exfalso
      have h1 : bkey S (P[0]'(by omega)).2 = bkey S (P[b.1 - 2]'(by omega)).2 :=
        funext fun i => congrArg Prod.fst (congrFun hab i)
      have hb2_0 : b.1 - 2 = 0 := by
        have := congrArg Fin.val (hndP (a₁ := ⟨0, by simp; omega⟩)
          (a₂ := ⟨b.1 - 2, by simp; omega⟩) (by simpa using h1))
        simpa using this.symm
      apply hw0_ne; funext i
      have hi := (congrArg Prod.snd (congrFun hab i)).symm
      simpa [hb2_0, vzero_apply] using hi
    · exfalso; exact hb0_ne (funext fun i => congrArg Prod.snd (congrFun hab i))
    · exact Fin.ext (by omega)
    · exfalso
      have h1 : bkey S cPrev = bkey S (P[b.1 - 2]'(by omega)).2 :=
        funext fun i => congrArg Prod.fst (congrFun hab i)
      exact hcPrev_nm (List.mem_map.mpr ⟨P[b.1 - 2]'(by omega), List.getElem_mem _, h1.symm⟩)
    · exfalso
      have h1 : bkey S (P[a.1 - 2]'(by omega)).2 = bkey S (P[0]'(by omega)).2 :=
        funext fun i => congrArg Prod.fst (congrFun hab i)
      have ha2_0 : a.1 - 2 = 0 := by
        have := congrArg Fin.val (hndP (a₁ := ⟨a.1 - 2, by simp; omega⟩)
          (a₂ := ⟨0, by simp; omega⟩) (by simpa using h1))
        simpa using this
      apply hw0_ne; funext i
      have hi := congrArg Prod.snd (congrFun hab i)
      simpa [ha2_0, vzero_apply] using hi
    · exfalso
      have h1 : bkey S (P[a.1 - 2]'(by omega)).2 = bkey S cPrev :=
        funext fun i => congrArg Prod.fst (congrFun hab i)
      exact hcPrev_nm (List.mem_map.mpr ⟨P[a.1 - 2]'(by omega), List.getElem_mem _, h1⟩)
    · have h1 : bkey S (P[a.1 - 2]'(by omega)).2 = bkey S (P[b.1 - 2]'(by omega)).2 :=
        funext fun i => congrArg Prod.fst (congrFun hab i)
      have heq := congrArg Fin.val (hndP (a₁ := ⟨a.1 - 2, by simp; omega⟩)
        (a₂ := ⟨b.1 - 2, by simp; omega⟩) (by simpa using h1))
      exact Fin.ext (by simp at heq; omega)
  · -- Zero-layer keys live in `P.map (bkey S ·.2)`
    intro idx hidx hzero
    rcases idx with _ | _ | j
    · exact List.mem_map.mpr ⟨P[0]'(by omega), List.getElem_mem _, rfl⟩
    · exfalso; apply hb0_ne; funext i
      have := hzero i; rw [hQ1, congrFun hq1b_k i] at this; exact this
    · refine List.mem_map.mpr ⟨P[j]'(by omega), List.getElem_mem _, ?_⟩
      funext i; simp only [Function.comp_apply, hQbkey2 j (by omega)]
  · -- Terminal Coord 1 preservation
    have hidx : Q.length - 1 = (P.length - 1) + 2 := by omega
    have heq : Q[Q.length - 1]'(by omega) = Q[(P.length - 1) + 2]'(by omega) := by congr 1
    rw [heq]; funext i
    simp only [Function.comp_apply, hQbkey2 (P.length - 1) (by omega)]

/-- Universal 7-step `BA`-start detour for an `AB`-starting branch `P` when `∃ r, ForcedAB q r`,
`¬ForcedAB q 1`, and `¬ForcedBA q 1`. -/
private theorem detourBranch_fin {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hfin : ∃ r : ℕ, ForcedAB q r)
    (hnotAB1 : ¬ForcedAB q 1) (hnotBA1 : ¬ForcedBA q 1)
    (P : List (Fact α S.arity × Fact α S.arity)) (hP2 : 2 ≤ P.length)
    (hP_blocks : ∀ i (hi : i < P.length), i + 1 < P.length →
      KeyEq S (P[i]).1 (P[i]).2 ∧ (P[i]).1 ≠ (P[i]).2)
    (hP_edges : ∀ i (hi : i + 1 < P.length), MatchesUnord q (P[i]).1 (P[i + 1]).2)
    (hP_nodup : (P.map fun p => bkey S p.2).Nodup)
    (hfirst_ab : MatchesPair q (P[0]'(by omega)).1 (P[1]'(by omega)).2)
    (cPrev : Fact α S.arity) (hcPrev_m : MatchesPair q cPrev (P[0]'(by omega)).2)
    (hcPrev_nm : bkey S cPrev ∉ P.map fun p => bkey S p.2) :
    ∃ Q, IsDetourBranch q P hP2 Q := by
  obtain ⟨a₀, a₁, b₀, b₁, h0a0, ha0a1, hb1b0, hb00,
    hb0_ne0, hb1_ne0, hb1_ne_b0, ha0_ne0, ha0_ne_b0, hab_ne0, hab_ne_a0, hab_ne_b0, ha1_ne0⟩ :=
    exists_detour_vectors_of_finite_r0 hfin hnotAB1 hnotBA1
  have hb0a0 : KeyStep q b₀ a₀ := by
    have h := keyStep_vxor hb00 h0a0; rwa [vxor_zero, zero_vxor] at h
  have hab_a1 : KeyStep q (vxor a₀ b₀) a₁ := by
    have h := keyStep_vxor ha0a1 hb00; rwa [vxor_zero] at h
  have hb1_ab : KeyStep q b₁ (vxor a₀ b₀) := by
    have h := keyStep_vxor h0a0 hb1b0; rwa [zero_vxor] at h
  -- Lift the 7 detour edges
  obtain ⟨q1_b, q0_a, he0, -, -, hk_q1b, hk_q0a⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb00
  obtain ⟨q1_a, q2_b, he1, -, h1_q2b, hk_q1a, hk_q2b⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb0a0
  obtain ⟨q2_a, q3_b, he2, h1_q2a, -, hk_q2a, hk_q3b⟩ :=
    exists_prod_matchesPair_of_keyStepA hfirst_ab ha0a1
  obtain ⟨q4_b, q3_a, he3, h1_q4b, -, hk_q4b, hk_q3a⟩ :=
    exists_prod_matchesPair_of_keyStepA hfirst_ab hab_a1
  obtain ⟨q5_b, q4_a, he4, -, h1_q4a, hk_q5b, hk_q4a⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb1_ab
  obtain ⟨q5_a, q6_b, he5, -, h1_q6b, hk_q5a, hk_q6b⟩ :=
    exists_prod_matchesPair_of_keyStepA hcPrev_m hb1b0
  obtain ⟨q6_a, q7_b, he6, h1_q6a, h1_q7b, hk_q6a, hk_q7b⟩ :=
    exists_prod_matchesPair_of_keyStepA hfirst_ab hb00
  have hblk0 := hP_blocks 0 (by omega) (by omega)
  let p7 : Fact (α × Bool) S.arity × Fact (α × Bool) S.arity :=
    if h3 : 3 ≤ P.length then (liftF ∘ (P[1]'(by omega)).1, q7_b) else (q7_b, q7_b)
  let tail := (P.drop 2).map liftPair
  let Q : List (Fact (α × Bool) S.arity × Fact (α × Bool) S.arity) :=
    [(q0_a, liftF ∘ (P[0]'(by omega)).2), (q1_a, q1_b), (q2_a, q2_b), (q3_a, q3_b),
     (q4_a, q4_b), (q5_a, q5_b), (q6_a, q6_b), p7] ++ tail
  have hQlen : Q.length = P.length + 6 := by simp [Q, tail]; omega
  have hQt : ∀ j (hj : j < P.length - 2),
      Q[j + 8]'(by omega) = liftPair (P[j + 2]'(by omega)) := by
    intro j hj
    have hlt : j < tail.length := by simp [tail]; omega
    have h1 : Q[j + 8]'(by omega) = tail[j]'hlt := by
      have hpre : ([(q0_a, liftF ∘ (P[0]'(by omega)).2), (q1_a, q1_b), (q2_a, q2_b), (q3_a, q3_b),
          (q4_a, q4_b), (q5_a, q5_b), (q6_a, q6_b), p7]).length = 8 := rfl
      change ([(q0_a, liftF ∘ (P[0]'(by omega)).2), (q1_a, q1_b), (q2_a, q2_b), (q3_a, q3_b),
          (q4_a, q4_b), (q5_a, q5_b), (q6_a, q6_b), p7] ++ tail)[j + 8]'(by simp [tail]; omega) =
          tail[j]'hlt
      rw [List.getElem_append_right (by rw [hpre]; omega)]
      congr 1
    rw [h1]; simp [tail, Nat.add_comm]
  have hndP := List.nodup_iff_injective_getElem.mp hP_nodup
  have hP0_ne_P1 : bkey S (P[0]'(by omega)).2 ≠ bkey S (P[1]'(by omega)).2 := fun h => by
    have := congrArg Fin.val (hndP (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨1, by simp; omega⟩)
      (by simpa using h))
    simp at this
  have hQ_key2 : ∀ idx (hidx : idx < Q.length),
      (idx = 0 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[0]'(by omega)).2 i, false)) ∨
      (idx = 1 ∧ bkey S (Q[idx]).2 = fun i => (bkey S cPrev i, b₀ i)) ∨
      (idx = 2 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[0]'(by omega)).2 i, a₀ i)) ∨
      (idx = 3 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[1]'(by omega)).2 i, a₁ i)) ∨
      (idx = 4 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[0]'(by omega)).2 i, vxor a₀ b₀ i)) ∨
      (idx = 5 ∧ bkey S (Q[idx]).2 = fun i => (bkey S cPrev i, b₁ i)) ∨
      (idx = 6 ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[0]'(by omega)).2 i, b₀ i)) ∨
      (7 ≤ idx ∧ bkey S (Q[idx]).2 = fun i => (bkey S (P[idx - 6]'(by omega)).2 i, false)) := by
    intro idx hidx
    match idx with
    | 0 => exact Or.inl ⟨rfl, rfl⟩
    | 1 => exact Or.inr (Or.inl ⟨rfl, hk_q1b⟩)
    | 2 => exact Or.inr (Or.inr (Or.inl ⟨rfl, hk_q2b⟩))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk_q3b⟩)))
    | 4 =>
      right; right; right; right; left; refine ⟨rfl, ?_⟩
      change bkey S q4_b = _
      funext i; rw [congrFun hk_q4b i]; exact Prod.ext (congrFun hblk0.1 i) rfl
    | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk_q5b⟩)))))
    | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hk_q6b⟩))))))
    | 7 =>
      right; right; right; right; right; right; right; refine ⟨by omega, ?_⟩
      change bkey S p7.2 = _; dsimp only [p7]; split_ifs <;> exact hk_q7b
    | j + 8 =>
      right; right; right; right; right; right; right; refine ⟨by omega, ?_⟩
      rw [hQt j (by omega)]; rfl
  refine ⟨Q, by omega, rfl, ?_, ?_, he0, ?_, ?_, ?_⟩
  · -- Blocks `KeyEq ∧ ≠`
    intro idx hi hlt
    match idx with
    | 0 =>
      refine ⟨funext fun i => hk_q0a ▸ rfl, fun heq => ?_⟩
      change q0_a = liftF ∘ (P[0]'(by omega)).2 at heq
      have hlift_m : MatchesPair q (liftF ∘ cPrev) (liftF ∘ (P[0]'(by omega)).2) :=
        matchesPair_map liftF hcPrev_m
      have hkeq := keyEq_left_of_twoWayDet htwd hlift_m (heq ▸ he0)
      apply hb0_ne0; funext i
      have hi' := congrArg Prod.snd (congrFun hkeq i)
      rw [congrFun hk_q1b i] at hi'
      exact hi'
    | 1 =>
      refine ⟨hk_q1a.trans hk_q1b.symm, fun heq => ?_⟩
      change q1_a = q1_b at heq
      have hkeq := keyEq_right_of_twoWayDet htwd he0 (heq ▸ he1)
      apply ha0_ne0; funext i
      simpa [hk_q2b, hk_q0a, vzero_apply] using congrArg Prod.snd (congrFun hkeq i)
    | 2 =>
      change KeyEq S q2_a q2_b ∧ q2_a ≠ q2_b
      refine ⟨funext fun i => ?_, fun heq => hblk0.2 (funext fun r => ?_)⟩
      · rw [congrFun hk_q2a i, congrFun hk_q2b i]; exact Prod.ext (congrFun hblk0.1 i) rfl
      · rw [← h1_q2a r, heq, h1_q2b r]
    | 3 =>
      refine ⟨hk_q3a.trans hk_q3b.symm, fun heq => ?_⟩
      change q3_a = q3_b at heq
      have hkeq := keyEq_left_of_twoWayDet htwd he2 (heq ▸ he3)
      apply hab_ne_a0; funext i
      simpa [hk_q4b, hk_q2a] using congrArg Prod.snd (congrFun hkeq i)
    | 4 =>
      change KeyEq S q4_a q4_b ∧ q4_a ≠ q4_b
      refine ⟨funext fun i => ?_, fun heq => hblk0.2 (funext fun r => ?_)⟩
      · rw [congrFun hk_q4a i, congrFun hk_q4b i]; exact Prod.ext (congrFun hblk0.1 i).symm rfl
      · rw [← h1_q4b r, ← heq, h1_q4a r]
    | 5 =>
      refine ⟨hk_q5a.trans hk_q5b.symm, fun heq => ?_⟩
      change q5_a = q5_b at heq
      have hkeq := keyEq_right_of_twoWayDet htwd he5 (heq.symm ▸ he4)
      apply hab_ne_b0; funext i
      simpa [hk_q4a, hk_q6b] using congrArg Prod.snd (congrFun hkeq i)
    | 6 =>
      change KeyEq S q6_a q6_b ∧ q6_a ≠ q6_b
      refine ⟨funext fun i => ?_, fun heq => hblk0.2 (funext fun r => ?_)⟩
      · rw [congrFun hk_q6a i, congrFun hk_q6b i]; exact Prod.ext (congrFun hblk0.1 i) rfl
      · rw [← h1_q6a r, heq, h1_q6b r]
    | 7 =>
      have h3 : 3 ≤ P.length := by omega
      have hblk1 := hP_blocks 1 (by omega) (by omega)
      change KeyEq S p7.1 p7.2 ∧ p7.1 ≠ p7.2
      simp only [p7, h3, ↓reduceDIte]
      refine ⟨funext fun i => ?_, fun heq => hblk1.2 (funext fun r => ?_)⟩
      · rw [congrFun hk_q7b i]; exact Prod.ext (congrFun hblk1.1 i) rfl
      · have := congrArg Prod.fst (congrFun heq r); simpa [liftF, h1_q7b r] using this
    | j + 8 =>
      rw [hQt j (by omega)]
      have hblk := hP_blocks (j + 2) (by omega) (by omega)
      exact ⟨funext fun i => Prod.ext (congrFun hblk.1 i) rfl,
        fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
  · -- Edges `MatchesUnord`
    intro idx hi
    match idx with
    | 0 => exact Or.inr he0
    | 1 => exact Or.inl he1
    | 2 => exact Or.inl he2
    | 3 => exact Or.inr he3
    | 4 => exact Or.inr he4
    | 5 => exact Or.inl he5
    | 6 =>
      change MatchesUnord q q6_a p7.2
      dsimp only [p7]; split_ifs <;> exact Or.inl he6
    | 7 =>
      have h3 : 3 ≤ P.length := by omega
      rw [hQt 0 (by omega)]
      change MatchesUnord q p7.1 (liftF ∘ (P[2]'(by omega)).2)
      simp only [p7, h3, ↓reduceDIte]
      rcases hP_edges 1 (by omega) with hab | hba
      · exact Or.inl (matchesPair_map liftF hab)
      · exact Or.inr (matchesPair_map liftF hba)
    | j + 8 =>
      rw [hQt j (by omega), hQt (j + 1) (by omega)]
      rcases hP_edges (j + 2) (by omega) with hab | hba
      · exact Or.inl (matchesPair_map liftF hab)
      · exact Or.inr (matchesPair_map liftF hba)
  · -- `Nodup` of `Q.map (bkey S ·.2)`
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha_lt : a.1 < Q.length := by simpa using a.2
    have hb_lt : b.1 < Q.length := by simpa using b.2
    simp only [List.getElem_map] at hab
    have hP0_nc : bkey S (P[0]'(by omega)).2 ≠ bkey S cPrev := fun h =>
      hcPrev_nm (List.mem_map.mpr ⟨P[0]'(by omega), List.getElem_mem _, h⟩)
    have hP1_nc : bkey S (P[1]'(by omega)).2 ≠ bkey S cPrev := fun h =>
      hcPrev_nm (List.mem_map.mpr ⟨P[1]'(by omega), List.getElem_mem _, h⟩)
    have hfst : ∀ {k₁ k₂ : Fin S.keyArity → α} {v₁ v₂ : KeyVec S},
        (fun i => (k₁ i, v₁ i)) = (fun i => (k₂ i, v₂ i)) → k₁ = k₂ ∧ v₁ = v₂ := fun h =>
      ⟨funext fun i => congrArg Prod.fst (congrFun h i),
       funext fun i => congrArg Prod.snd (congrFun h i)⟩
    have h_inj_P : ∀ {x y : ℕ} (hx : x < P.length) (hy : y < P.length),
        bkey S (P[x]'hx).2 = bkey S (P[y]'hy).2 → x = y := fun hx hy h => by
      have := congrArg Fin.val (hndP (a₁ := ⟨_, by simp only [List.length_map]; exact hx⟩)
        (a₂ := ⟨_, by simp only [List.length_map]; exact hy⟩) (by simpa using h))
      simpa using this
    rcases hQ_key2 a.1 ha_lt with ⟨ha0, hka⟩ | ⟨ha1, hka⟩ | ⟨ha2, hka⟩ | ⟨ha3, hka⟩ |
        ⟨ha4, hka⟩ | ⟨ha5, hka⟩ | ⟨ha6, hka⟩ | ⟨ha7, hka⟩ <;>
    rcases hQ_key2 b.1 hb_lt with ⟨hb0, hkb⟩ | ⟨hb1, hkb⟩ | ⟨hb2, hkb⟩ | ⟨hb3, hkb⟩ |
        ⟨hb4, hkb⟩ | ⟨hb5, hkb⟩ | ⟨hb6, hkb⟩ | ⟨hb7, hkb⟩ <;>
    rw [hka, hkb] at hab <;>
    rcases hfst hab with ⟨h1, h2⟩
    all_goals first
      | exact Fin.ext (by omega)
      | exact False.elim (hP0_nc h1) | exact False.elim (hP0_nc h1.symm)
      | exact False.elim (hP1_nc h1) | exact False.elim (hP1_nc h1.symm)
      | exact False.elim (hP0_ne_P1 h1) | exact False.elim (hP0_ne_P1 h1.symm)
      | exact False.elim (hb0_ne0 h2) | exact False.elim (hb0_ne0 h2.symm)
      | exact False.elim (hb1_ne0 h2) | exact False.elim (hb1_ne0 h2.symm)
      | exact False.elim (hb1_ne_b0 h2) | exact False.elim (hb1_ne_b0 h2.symm)
      | exact False.elim (ha0_ne0 h2) | exact False.elim (ha0_ne0 h2.symm)
      | exact False.elim (ha0_ne_b0 h2) | exact False.elim (ha0_ne_b0 h2.symm)
      | exact False.elim (hab_ne0 h2) | exact False.elim (hab_ne0 h2.symm)
      | exact False.elim (hab_ne_a0 h2) | exact False.elim (hab_ne_a0 h2.symm)
      | exact False.elim (hab_ne_b0 h2) | exact False.elim (hab_ne_b0 h2.symm)
      | exact False.elim (ha1_ne0 h2) | exact False.elim (ha1_ne0 h2.symm)
      | (have := h_inj_P _ _ h1; exact Fin.ext (by omega))
  · -- Zero-layer keys live in `P.map (bkey S ·.2)`
    intro idx hidx hzero
    rcases hQ_key2 idx hidx with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
        ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨h7, hk⟩
    · exact List.mem_map.mpr ⟨P[0]'(by omega), List.getElem_mem _, rfl⟩
    · exact False.elim (hb0_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact False.elim (ha0_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact False.elim (ha1_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact False.elim (hab_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact False.elim (hb1_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact False.elim (hb0_ne0 (funext fun i => by simpa [hk, vzero_apply] using hzero i))
    · exact List.mem_map.mpr ⟨P[idx - 6]'(by omega), List.getElem_mem _,
        funext fun i => by simp [hk]⟩
  · -- Terminal Coord 1 preservation
    rcases hQ_key2 (Q.length - 1) (by omega) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ |
        ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ | ⟨_, hk⟩
    all_goals try omega
    funext i; simp only [Function.comp_apply, hk]; congr 3; omega

/-! ### Applying the `BA`-start detour to stem, right branch, and (on triangles) left branch -/

private theorem liftPair_left_zero {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.leftBranch.map liftPair)[0]'(by simp; have := T.left_len; omega)).2 = liftF ∘ T.d := by
  simp [liftPair, T.d_eq_leftBranch_zero]

private theorem liftPair_left_last {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.leftBranch.map liftPair)[(T.leftBranch.map liftPair).length - 1]'(
      by simp; have := T.left_len; omega)).2 = liftF ∘ T.u₁ := by
  simp [liftPair, T.u₁_eq_leftBranch_last]

private theorem liftPair_right_zero {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.rightBranch.map liftPair)[0]'(by simp; have := T.right_len; omega)).2 = liftF ∘ T.f := by
  simp [liftPair, T.f_eq_rightBranch_zero]

private theorem liftPair_right_last {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.rightBranch.map liftPair)[(T.rightBranch.map liftPair).length - 1]'(
      by simp; have := T.right_len; omega)).2 = liftF ∘ T.u₂ := by
  simp [liftPair, T.u₂_eq_rightBranch_last]

private theorem liftPair_stem_last {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
      by simp; have := T.stem_len; omega)).1 = liftF ∘ T.e := by
  simp [liftPair, T.e_eq_stem_last]

private theorem liftPair_stem_zero {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ((T.stem.map liftPair)[0]'(by simp; have := T.stem_len; omega)).1 = liftF ∘ T.u₀ := by
  simp [liftPair, T.u₀_eq_stem_zero]

private def liftTripath {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : Tripath (α := α × Bool) q where
  stem := T.stem.map liftPair
  leftBranch := T.leftBranch.map liftPair
  rightBranch := T.rightBranch.map liftPair
  stem_len := by simp only [List.length_map]; exact T.stem_len
  left_len := by simp only [List.length_map]; exact T.left_len
  right_len := by simp only [List.length_map]; exact T.right_len
  stem_blocks := fun i hi hpos => by
    simp only [List.length_map] at hi; simp only [List.getElem_map, liftPair]
    have hblk := T.stem_blocks i hi hpos
    exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
      fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
  left_blocks := fun i hi hlt => by
    simp only [List.length_map] at hi hlt; simp only [List.getElem_map, liftPair]
    have hblk := T.left_blocks i hi hlt
    exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
      fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
  right_blocks := fun i hi hlt => by
    simp only [List.length_map] at hi hlt; simp only [List.getElem_map, liftPair]
    have hblk := T.right_blocks i hi hlt
    exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
      fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
  keys_nodup := by
    have hinj_k : Function.Injective (fun k : Fin S.keyArity → α => liftF ∘ k) :=
      fun k₁ k₂ h => funext fun i => liftF_inj (congrFun h i)
    have h1 : ((T.stem.map liftPair).map fun p => bkey S p.1) ++
        ((T.leftBranch.map liftPair).map fun p => bkey S p.2) ++
        ((T.rightBranch.map liftPair).map fun p => bkey S p.2) =
        ((T.stem.map fun p => bkey S p.1) ++ (T.leftBranch.map fun p => bkey S p.2) ++
          (T.rightBranch.map fun p => bkey S p.2)).map (fun k => liftF ∘ k) := by
      simp [List.map_append, List.map_map]; rfl
    rw [h1]; exact T.keys_nodup.map hinj_k
  stem_edges := fun i hi => by
    simp only [List.length_map] at hi; simp only [List.getElem_map, liftPair]
    rcases T.stem_edges i hi with h1 | h2
    · exact Or.inl (matchesPair_map liftF h1)
    · exact Or.inr (matchesPair_map liftF h2)
  left_edges := fun i hi => by
    simp only [List.length_map] at hi; simp only [List.getElem_map, liftPair]
    rcases T.left_edges i hi with h1 | h2
    · exact Or.inl (matchesPair_map liftF h1)
    · exact Or.inr (matchesPair_map liftF h2)
  right_edges := fun i hi => by
    simp only [List.length_map] at hi; simp only [List.getElem_map, liftPair]
    rcases T.right_edges i hi with h1 | h2
    · exact Or.inl (matchesPair_map liftF h1)
    · exact Or.inr (matchesPair_map liftF h2)
  center_de := by
    change MatchesPair q ((T.leftBranch.map liftPair)[0]'(by simp; have := T.left_len; omega)).2
      ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
        by simp; have := T.stem_len; omega)).1
    rw [liftPair_left_zero, liftPair_stem_last]
    exact matchesPair_map liftF T.center_de
  center_ef := by
    change MatchesPair q ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
        by simp; have := T.stem_len; omega)).1
      ((T.rightBranch.map liftPair)[0]'(by simp; have := T.right_len; omega)).2
    rw [liftPair_stem_last, liftPair_right_zero]
    exact matchesPair_map liftF T.center_ef
  escape_root := by
    change ¬gSet S ((T.leftBranch.map liftPair)[0]'(by simp; have := T.left_len; omega)).2
      ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
        by simp; have := T.stem_len; omega)).1
      ((T.rightBranch.map liftPair)[0]'(by simp; have := T.right_len; omega)).2 ⊆
      key S ((T.stem.map liftPair)[0]'(by simp; have := T.stem_len; omega)).1
    rw [liftPair_left_zero, liftPair_stem_last, liftPair_right_zero, liftPair_stem_zero,
      gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
    exact T.escape_root
  escape_left := by
    change ¬gSet S ((T.leftBranch.map liftPair)[0]'(by simp; have := T.left_len; omega)).2
      ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
        by simp; have := T.stem_len; omega)).1
      ((T.rightBranch.map liftPair)[0]'(by simp; have := T.right_len; omega)).2 ⊆
      key S ((T.leftBranch.map liftPair)[(T.leftBranch.map liftPair).length - 1]'(
        by simp; have := T.left_len; omega)).2
    rw [liftPair_left_zero, liftPair_stem_last, liftPair_right_zero, liftPair_left_last,
      gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
    exact T.escape_left
  escape_right := by
    change ¬gSet S ((T.leftBranch.map liftPair)[0]'(by simp; have := T.left_len; omega)).2
      ((T.stem.map liftPair)[(T.stem.map liftPair).length - 1]'(
        by simp; have := T.stem_len; omega)).1
      ((T.rightBranch.map liftPair)[0]'(by simp; have := T.right_len; omega)).2 ⊆
      key S ((T.rightBranch.map liftPair)[(T.rightBranch.map liftPair).length - 1]'(
        by simp; have := T.right_len; omega)).2
    rw [liftPair_left_zero, liftPair_stem_last, liftPair_right_zero, liftPair_right_last,
      gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
    exact T.escape_right

private theorem liftTripath_d {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).d = liftF ∘ T.d := by
  rw [Tripath.d_eq_leftBranch_zero]; exact liftPair_left_zero T

private theorem liftTripath_e {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).e = liftF ∘ T.e := by
  rw [Tripath.e_eq_stem_last]; exact liftPair_stem_last T

private theorem liftTripath_f {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).f = liftF ∘ T.f := by
  rw [Tripath.f_eq_rightBranch_zero]; exact liftPair_right_zero T

private theorem liftTripath_u₀ {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).u₀ = liftF ∘ T.u₀ := by
  rw [Tripath.u₀_eq_stem_zero]; exact liftPair_stem_zero T

private theorem liftTripath_u₁ {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).u₁ = liftF ∘ T.u₁ := by
  rw [Tripath.u₁_eq_leftBranch_last]; exact liftPair_left_last T

private theorem liftTripath_u₂ {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : (liftTripath T).u₂ = liftF ∘ T.u₂ := by
  rw [Tripath.u₂_eq_rightBranch_last]; exact liftPair_right_last T

private theorem liftTripath_variableNice {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {T : Tripath (α := α) q} (hvn : T.VariableNice) : (liftTripath T).VariableNice := by
  rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
  refine ⟨liftF x, by rw [liftTripath_d, key_map]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩,
    liftF y, by rw [liftTripath_e, key_map]; exact Finset.mem_image.mpr ⟨y, hye, rfl⟩,
    liftF z, by rw [liftTripath_f, key_map]; exact Finset.mem_image.mpr ⟨z, hzf, rfl⟩,
    not_mem_key_liftF (liftTripath_u₀ T) hx0,
    not_mem_key_liftF (liftTripath_u₁ T) hx1,
    not_mem_key_liftF (liftTripath_u₂ T) hx2,
    not_mem_key_liftF (liftTripath_u₀ T) hy0,
    not_mem_key_liftF (liftTripath_u₁ T) hy1,
    not_mem_key_liftF (liftTripath_u₂ T) hy2,
    not_mem_key_liftF (liftTripath_u₀ T) hz0,
    not_mem_key_liftF (liftTripath_u₁ T) hz1,
    not_mem_key_liftF (liftTripath_u₂ T) hz2⟩

/-- Transform any `VariableNice` tripath `T` into a `VariableNice` tripath over `α × Bool` whose
stem leaves `e` via `BA` (preserving fork vs. triangle center type). -/
theorem make_stem_ba_start {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hvn : T.VariableNice) :
    ∃ T' : Tripath (α := α × Bool) q,
      T'.VariableNice ∧
      MatchesPair q (T'.stem[T'.stem.length - 2]'(by have := T'.stem_len; omega)).1
        (T'.stem[T'.stem.length - 1]'(by have := T'.stem_len; omega)).2 ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  have hmS2 : 2 ≤ T.stem.length := T.stem_len
  let P : List (Fact α S.arity × Fact α S.arity) := T.stem.reverse.map Prod.swap
  have hPlen : P.length = T.stem.length := by simp [P]
  have hPget : ∀ j (hj : j < P.length),
      P[j] = ((T.stem[T.stem.length - 1 - j]'(by omega)).2,
        (T.stem[T.stem.length - 1 - j]'(by omega)).1) := by
    intro j hj
    simp only [P, List.getElem_map, List.getElem_reverse]
    rfl
  have hP0_2 : (P[0]'(by omega)).2 = T.e := by
    rw [hPget 0 (by omega)]; rfl
  have hP_blocks : ∀ i (hi : i < P.length), i + 1 < P.length →
      KeyEq S (P[i]).1 (P[i]).2 ∧ (P[i]).1 ≠ (P[i]).2 := by
    intro i hi hlt
    rw [hPget i hi]
    have hblk := T.stem_blocks (T.stem.length - 1 - i) (by omega) (by omega)
    exact ⟨hblk.1.symm, hblk.2.symm⟩
  have hP_edges : ∀ i (hi : i + 1 < P.length), MatchesUnord q (P[i]).1 (P[i + 1]).2 := by
    intro i hi
    rw [hPget i (by omega), hPget (i + 1) hi]
    have hsub : T.stem.length - 1 - (i + 1) + 1 = T.stem.length - 1 - i := by omega
    have he := (T.stem_edges (T.stem.length - 1 - (i + 1)) (by omega)).symm
    simpa only [hsub] using he
  have hP_map_eq : P.map (fun p => bkey S p.2) = (T.stem.map fun p => bkey S p.1).reverse := by
    simp [P, List.map_reverse]
  have hndT := T.keys_nodup; rw [List.nodup_append, List.nodup_append] at hndT
  have hP_nodup : (P.map fun p => bkey S p.2).Nodup := by
    rw [hP_map_eq, List.nodup_reverse]; exact hndT.1.1
  have hcPrev_nm : bkey S T.d ∉ P.map fun p => bkey S p.2 := by
    rw [hP_map_eq, List.mem_reverse]
    intro hm
    exact hndT.1.2.2 _ hm _
      (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.left_len; omega), rfl⟩) rfl
  -- Obtain a `BA`-start branch `Q` replacing `P` (trivial lift if already `BA`, else detour!)
  have hQ_ex : ∃ Q, IsDetourBranch q P (by omega) Q := by
    by_cases hba : MatchesPair q (P[1]'(by omega)).2 (P[0]'(by omega)).1
    · refine ⟨P.map liftPair, by simp; omega, by simp [liftPair], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hlt
        simp only [List.length_map] at hj hlt
        simp only [List.getElem_map, liftPair]
        have hblk := hP_blocks j hj hlt
        exact ⟨funext fun i => Prod.ext (congrFun hblk.1 i) rfl,
          fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map, liftPair]
        rcases hP_edges j hj with h1 | h2
        · exact Or.inl (matchesPair_map liftF h1)
        · exact Or.inr (matchesPair_map liftF h2)
      · simp only [List.getElem_map, liftPair]; exact matchesPair_map liftF hba
      · have hmap : (P.map liftPair).map (fun p => bkey S p.2) =
            (P.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
          simp only [List.map_map]; rfl
        rw [hmap]; apply hP_nodup.map
        intro k₁ k₂ hk; funext i; exact liftF_inj (congrFun hk i)
      · intro j hj _; simp only [List.length_map] at hj
        exact List.mem_map.mpr
          ⟨P[j], List.getElem_mem hj, by funext i; simp [liftPair, liftF, bkey_apply]⟩
      · funext i; simp [liftPair, liftF, bkey_apply]
    · by_cases hfin : ∃ r : ℕ, ForcedAB q r
      · have hab : MatchesPair q (P[0]'(by omega)).1 (P[1]'(by omega)).2 :=
          (hP_edges 0 (by omega)).resolve_right hba
        exact detourBranch_fin htwd hfin (not_forcedAB_one_of_variableNice T hvn)
          (not_forcedBA_one_of_variableNice T hvn) P (by omega) hP_blocks hP_edges hP_nodup hab
          T.d (by rw [hP0_2]; exact T.center_de) hcPrev_nm
      · exact detourBranch_inf htwd hfin P (by omega) hP_blocks hP_edges hP_nodup
          T.d (by rw [hP0_2]; exact T.center_de) hcPrev_nm
  rcases hQ_ex with ⟨Q, hQ2, hQ0_2, hQ_blks, hQ_edges, hQ_ba, hQ_nodup, hQ_zero, hQ_term⟩
  let newStem := Q.reverse.map Prod.swap
  let newLeft := T.leftBranch.map liftPair
  let newRight := T.rightBranch.map liftPair
  have hSlen : newStem.length = Q.length := by simp [newStem]
  have hSget : ∀ i (hi : i < newStem.length),
      newStem[i] = ((Q[Q.length - 1 - i]'(by omega)).2, (Q[Q.length - 1 - i]'(by omega)).1) := by
    intro i hi; simp only [newStem, List.getElem_map, List.getElem_reverse]; rfl
  have hS_last : (newStem[newStem.length - 1]'(by omega)).1 = liftF ∘ T.e := by
    rw [hSget (newStem.length - 1) (by omega)]
    have h0 : Q.length - 1 - (newStem.length - 1) = 0 := by omega
    simp only [h0, hQ0_2, hP0_2]
  have hS_map : newStem.map (fun p => bkey S p.1) = (Q.map fun p => bkey S p.2).reverse := by
    simp [newStem, List.map_reverse]
  have hnd_new : ((newStem.map fun p => bkey S p.1) ++
      (newLeft.map fun p => bkey S p.2) ++ (newRight.map fun p => bkey S p.2)).Nodup := by
    have hinj_k : Function.Injective (fun k : Fin S.keyArity → α => liftF ∘ k) :=
      fun k₁ k₂ h => funext fun i => liftF_inj (congrFun h i)
    have hndL : (newLeft.map fun p => bkey S p.2).Nodup := by
      have hm : newLeft.map (fun p => bkey S p.2) =
          (T.leftBranch.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
        simp only [newLeft, List.map_map]; rfl
      rw [hm]; exact hndT.1.2.1.map hinj_k
    have hndR : (newRight.map fun p => bkey S p.2).Nodup := by
      have hm : newRight.map (fun p => bkey S p.2) =
          (T.rightBranch.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
        simp only [newRight, List.map_map]; rfl
      rw [hm]; exact hndT.2.1.map hinj_k
    have hS_disj : ∀ k₁ ∈ newStem.map (fun p => bkey S p.1),
        ∀ k₂, (k₂ ∈ T.leftBranch.map (fun p => bkey S p.2) ∨
               k₂ ∈ T.rightBranch.map (fun p => bkey S p.2)) → k₁ ≠ liftF ∘ k₂ := by
      intro k₁ hk1 k₂ hk2 heq
      rw [hS_map, List.mem_reverse] at hk1
      rcases List.mem_map.mp hk1 with ⟨p, hp, rfl⟩
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hz : ∀ i, (bkey S (Q[j]).2 i).2 = false := fun i => by
        rw [congrFun heq i]; rfl
      have hmP := hQ_zero j hj hz
      rw [hP_map_eq, List.mem_reverse] at hmP
      have hfst_eq : Prod.fst ∘ bkey S (Q[j]).2 = k₂ := funext fun i => by
        simp only [Function.comp_apply, congrFun heq i, liftF]
      rw [hfst_eq] at hmP
      rcases hk2 with hL | hR
      · exact hndT.1.2.2 _ hmP _ hL rfl
      · exact hndT.2.2 _ (List.mem_append_left _ hmP) _ hR rfl
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨by rw [hS_map, List.nodup_reverse]; exact hQ_nodup, hndL, fun k₁ hk1 k₂ hk2 => ?_⟩,
      hndR, fun k₁ hk1 k₂ hk2 => ?_⟩
    · rcases List.mem_map.mp hk2 with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
      exact hS_disj k₁ hk1 (bkey S p'.2) (Or.inl (List.mem_map.mpr ⟨p', hp', rfl⟩))
    · rcases List.mem_map.mp hk2 with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
      rcases List.mem_append.mp hk1 with hkS | hkL
      · exact hS_disj k₁ hkS (bkey S p'.2) (Or.inr (List.mem_map.mpr ⟨p', hp', rfl⟩))
      · rcases List.mem_map.mp hkL with ⟨q₁, hq1, rfl⟩
        rcases List.mem_map.mp hq1 with ⟨q₁', hq1', rfl⟩
        intro heq
        exact hndT.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨q₁', hq1', rfl⟩))
          _ (List.mem_map.mpr ⟨p', hp', rfl⟩) (hinj_k heq)
  have hu0_fst : Prod.fst ∘ bkey S (newStem[0]'(by omega)).1 = bkey S T.u₀ := by
    rw [hSget 0 (by omega)]; simp only [Nat.sub_zero]
    rw [hQ_term, hPget (P.length - 1) (by omega)]
    have h0 : T.stem.length - 1 - (P.length - 1) = 0 := by omega
    simp only [h0]; rfl
  let T' : Tripath (α := α × Bool) q := {
    stem := newStem, leftBranch := newLeft, rightBranch := newRight
    stem_len := by omega
    left_len := by simp only [newLeft, List.length_map]; exact T.left_len
    right_len := by simp only [newRight, List.length_map]; exact T.right_len
    stem_blocks := fun i hi hpos => by
      rw [hSget i hi]
      have hblk := hQ_blks (Q.length - 1 - i) (by omega) (by omega)
      exact ⟨hblk.1.symm, hblk.2.symm⟩
    left_blocks := fun i hi hlt => by
      simp only [newLeft, List.length_map] at hi hlt
      simp only [newLeft, List.getElem_map, liftPair]
      have hblk := T.left_blocks i hi hlt
      exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
        fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
    right_blocks := fun i hi hlt => by
      simp only [newRight, List.length_map] at hi hlt
      simp only [newRight, List.getElem_map, liftPair]
      have hblk := T.right_blocks i hi hlt
      exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
        fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
    keys_nodup := hnd_new
    stem_edges := fun i hi => by
      rw [hSget i (by omega), hSget (i + 1) hi]
      have hsub : Q.length - 1 - (i + 1) + 1 = Q.length - 1 - i := by omega
      have he := (hQ_edges (Q.length - 1 - (i + 1)) (by omega)).symm
      simpa only [hsub] using he
    left_edges := fun i hi => by
      simp only [newLeft, List.length_map] at hi
      simp only [newLeft, List.getElem_map, liftPair]
      rcases T.left_edges i hi with h1 | h2
      · exact Or.inl (matchesPair_map liftF h1)
      · exact Or.inr (matchesPair_map liftF h2)
    right_edges := fun i hi => by
      simp only [newRight, List.length_map] at hi
      simp only [newRight, List.getElem_map, liftPair]
      rcases T.right_edges i hi with h1 | h2
      · exact Or.inl (matchesPair_map liftF h1)
      · exact Or.inr (matchesPair_map liftF h2)
    center_de := by
      change MatchesPair q (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
        (newStem[newStem.length - 1]'(by omega)).1
      rw [hS_last, liftPair_left_zero T]
      exact matchesPair_map liftF T.center_de
    center_ef := by
      change MatchesPair q (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2
      rw [hS_last, liftPair_right_zero T]
      exact matchesPair_map liftF T.center_ef
    escape_root := by
      change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
        (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
        key S (newStem[0]'(by omega)).1
      rw [liftPair_left_zero T, hS_last, liftPair_right_zero T, gSet_map S liftF_inj]
      intro hsub; apply T.escape_root; intro w hw
      by_contra hnm
      exact not_mem_key_of_fst_eq hu0_fst hnm (hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
    escape_left := by
      change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
        (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
        key S (newLeft[newLeft.length - 1]'(by simp [newLeft]; have := T.left_len; omega)).2
      rw [liftPair_left_zero T, hS_last, liftPair_right_zero T, liftPair_left_last T,
        gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
      exact T.escape_left
    escape_right := by
      change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
        (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
        key S (newRight[newRight.length - 1]'(by simp [newRight]; have := T.right_len; omega)).2
      rw [liftPair_left_zero T, hS_last, liftPair_right_zero T, liftPair_right_last T,
        gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
      exact T.escape_right
  }
  have hT'd : T'.d = liftF ∘ T.d := by
    rw [Tripath.d_eq_leftBranch_zero]; exact liftPair_left_zero T
  have hT'e : T'.e = liftF ∘ T.e := by
    rw [Tripath.e_eq_stem_last]; exact hS_last
  have hT'f : T'.f = liftF ∘ T.f := by
    rw [Tripath.f_eq_rightBranch_zero]; exact liftPair_right_zero T
  have hT'u1 : T'.u₁ = liftF ∘ T.u₁ := by
    rw [Tripath.u₁_eq_leftBranch_last]; exact liftPair_left_last T
  have hT'u2 : T'.u₂ = liftF ∘ T.u₂ := by
    rw [Tripath.u₂_eq_rightBranch_last]; exact liftPair_right_last T
  refine ⟨T', ?_, ?_, ?_, ?_⟩
  · rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
    refine ⟨liftF x, by rw [hT'd, key_map]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩,
      liftF y, by rw [hT'e, key_map]; exact Finset.mem_image.mpr ⟨y, hye, rfl⟩,
      liftF z, by rw [hT'f, key_map]; exact Finset.mem_image.mpr ⟨z, hzf, rfl⟩,
      not_mem_key_of_fst_eq hu0_fst hx0,
      not_mem_key_liftF hT'u1 hx1,
      not_mem_key_liftF hT'u2 hx2,
      not_mem_key_of_fst_eq hu0_fst hy0,
      not_mem_key_liftF hT'u1 hy1,
      not_mem_key_liftF hT'u2 hy2,
      not_mem_key_of_fst_eq hu0_fst hz0,
      not_mem_key_liftF hT'u1 hz1,
      not_mem_key_liftF hT'u2 hz2⟩
  · change MatchesPair q (newStem[newStem.length - 2]'(by omega)).1
      (newStem[newStem.length - 1]'(by omega)).2
    rw [hSget (newStem.length - 2) (by omega), hSget (newStem.length - 1) (by omega)]
    have h1 : Q.length - 1 - (newStem.length - 2) = 1 := by omega
    have h0 : Q.length - 1 - (newStem.length - 1) = 0 := by omega
    simpa only [h1, h0] using hQ_ba
  · intro hf hm; apply hf
    change MatchesPair q T'.f T'.d at hm; rw [hT'f, hT'd] at hm
    have := matchesPair_map Prod.fst hm; simpa [Function.comp_def, liftF] using this
  · intro ht; change MatchesPair q T'.f T'.d; rw [hT'f, hT'd]; exact matchesPair_map liftF ht

/-- Transform a `VariableNice` tripath `T` (preserving stem `BA`-start and fork/triangle center)
so its right branch (when length ≥ 2) also leaves `f` via `BA`. -/
theorem make_right_ba_start {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hvn : T.VariableNice)
    (hba_stem : MatchesPair q (T.stem[T.stem.length - 2]'(by have := T.stem_len; omega)).1
      (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2) :
    ∃ T' : Tripath (α := α × Bool) q,
      T'.VariableNice ∧
      MatchesPair q (T'.stem[T'.stem.length - 2]'(by have := T'.stem_len; omega)).1
        (T'.stem[T'.stem.length - 1]'(by have := T'.stem_len; omega)).2 ∧
      (∀ h2 : 2 ≤ T'.rightBranch.length,
        MatchesPair q (T'.rightBranch[1]'(by omega)).2 (T'.rightBranch[0]'(by omega)).1) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  have hndT := T.keys_nodup; rw [List.nodup_append, List.nodup_append] at hndT
  by_cases hR2 : 2 ≤ T.rightBranch.length
  · have hcPrev_nm : bkey S T.e ∉ T.rightBranch.map fun p => bkey S p.2 := fun hm =>
      hndT.2.2 _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.stem_len; omega), rfl⟩)) _ hm rfl
    have hQ_ex : ∃ Q, IsDetourBranch q T.rightBranch hR2 Q := by
      by_cases hba : MatchesPair q (T.rightBranch[1]'(by omega)).2
          (T.rightBranch[0]'(by omega)).1
      · refine ⟨T.rightBranch.map liftPair, by simp; omega, by simp [liftPair], ?_, ?_, ?_, ?_,
          ?_, ?_⟩
        · intro j hj hlt
          simp only [List.length_map] at hj hlt; simp only [List.getElem_map, liftPair]
          have hblk := T.right_blocks j hj hlt
          exact ⟨funext fun i => Prod.ext (congrFun hblk.1 i) rfl,
            fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
        · intro j hj
          simp only [List.length_map] at hj; simp only [List.getElem_map, liftPair]
          rcases T.right_edges j hj with h1 | h2
          · exact Or.inl (matchesPair_map liftF h1)
          · exact Or.inr (matchesPair_map liftF h2)
        · simp only [List.getElem_map, liftPair]; exact matchesPair_map liftF hba
        · have hmap : (T.rightBranch.map liftPair).map (fun p => bkey S p.2) =
              (T.rightBranch.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
            simp only [List.map_map]; rfl
          rw [hmap]; apply hndT.2.1.map
          intro k₁ k₂ hk; funext i; exact liftF_inj (congrFun hk i)
        · intro j hj _; simp only [List.length_map] at hj
          exact List.mem_map.mpr ⟨T.rightBranch[j], List.getElem_mem hj,
            by funext i; simp [liftPair, liftF, bkey_apply]⟩
        · funext i; simp [liftPair, liftF, bkey_apply]
      · by_cases hfin : ∃ r : ℕ, ForcedAB q r
        · have hab : MatchesPair q (T.rightBranch[0]'(by omega)).1
              (T.rightBranch[1]'(by omega)).2 := (T.right_edges 0 (by omega)).resolve_right hba
          exact detourBranch_fin htwd hfin (not_forcedAB_one_of_variableNice T hvn)
            (not_forcedBA_one_of_variableNice T hvn) T.rightBranch hR2 T.right_blocks T.right_edges
            hndT.2.1 hab T.e T.center_ef hcPrev_nm
        · exact detourBranch_inf htwd hfin T.rightBranch hR2 T.right_blocks T.right_edges
            hndT.2.1 T.e T.center_ef hcPrev_nm
    rcases hQ_ex with ⟨Q, hQ2, hQ0_2, hQ_blks, hQ_edges, hQ_ba, hQ_nodup, hQ_zero, hQ_term⟩
    let newStem := T.stem.map liftPair
    let newLeft := T.leftBranch.map liftPair
    have hinj_k : Function.Injective (fun k : Fin S.keyArity → α => liftF ∘ k) :=
      fun k₁ k₂ h => funext fun i => liftF_inj (congrFun h i)
    have hnd_new : ((newStem.map fun p => bkey S p.1) ++
        (newLeft.map fun p => bkey S p.2) ++ (Q.map fun p => bkey S p.2)).Nodup := by
      have hmS : newStem.map (fun p => bkey S p.1) =
          (T.stem.map fun p => bkey S p.1).map (fun k => liftF ∘ k) := by
        simp only [newStem, List.map_map]; rfl
      have hmL : newLeft.map (fun p => bkey S p.2) =
          (T.leftBranch.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
        simp only [newLeft, List.map_map]; rfl
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨by rw [hmS]; exact hndT.1.1.map hinj_k,
        by rw [hmL]; exact hndT.1.2.1.map hinj_k, fun k₁ hk1 k₂ hk2 heq => ?_⟩,
        hQ_nodup, fun k₁ hk1 k₂ hk2 heq => ?_⟩
      · rcases List.mem_map.mp hk1 with ⟨p₁, hp1, rfl⟩
        rcases List.mem_map.mp hp1 with ⟨p₁', hp1', rfl⟩
        rcases List.mem_map.mp hk2 with ⟨p₂, hp2, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨p₂', hp2', rfl⟩
        exact hndT.1.2.2 _ (List.mem_map.mpr ⟨p₁', hp1', rfl⟩)
          _ (List.mem_map.mpr ⟨p₂', hp2', rfl⟩) (hinj_k heq)
      · rcases List.mem_map.mp hk2 with ⟨p₂, hp2, rfl⟩
        rcases List.mem_iff_getElem.mp hp2 with ⟨j, hj, rfl⟩
        have hlift1 : ∃ k₀, (k₀ ∈ T.stem.map (fun p => bkey S p.1) ∨
            k₀ ∈ T.leftBranch.map (fun p => bkey S p.2)) ∧ k₁ = liftF ∘ k₀ := by
          rcases List.mem_append.mp hk1 with hS | hL
          · rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
            rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
            exact ⟨bkey S p'.1, Or.inl (List.mem_map.mpr ⟨p', hp', rfl⟩), rfl⟩
          · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
            rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
            exact ⟨bkey S p'.2, Or.inr (List.mem_map.mpr ⟨p', hp', rfl⟩), rfl⟩
        rcases hlift1 with ⟨k₀, hk0, rfl⟩
        have hz : ∀ i, (bkey S (Q[j]).2 i).2 = false := fun i => by
          rw [← congrFun heq i]; rfl
        have hmR := hQ_zero j hj hz
        have hfst_eq : Prod.fst ∘ bkey S (Q[j]).2 = k₀ := funext fun i => by
          simp only [Function.comp_apply, ← congrFun heq i, liftF]
        rw [hfst_eq] at hmR
        exact hndT.2.2 k₀ (List.mem_append.mpr hk0) k₀ hmR rfl
    let T' : Tripath (α := α × Bool) q := {
      stem := newStem, leftBranch := newLeft, rightBranch := Q
      stem_len := by simp only [newStem, List.length_map]; exact T.stem_len
      left_len := by simp only [newLeft, List.length_map]; exact T.left_len
      right_len := by omega
      stem_blocks := fun i hi hpos => by
        simp only [newStem, List.length_map] at hi
        simp only [newStem, List.getElem_map, liftPair]
        have hblk := T.stem_blocks i hi hpos
        exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
          fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
      left_blocks := fun i hi hlt => by
        simp only [newLeft, List.length_map] at hi hlt
        simp only [newLeft, List.getElem_map, liftPair]
        have hblk := T.left_blocks i hi hlt
        exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
          fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
      right_blocks := hQ_blks
      keys_nodup := hnd_new
      stem_edges := fun i hi => by
        simp only [newStem, List.length_map] at hi
        simp only [newStem, List.getElem_map, liftPair]
        rcases T.stem_edges i hi with h1 | h2
        · exact Or.inl (matchesPair_map liftF h1)
        · exact Or.inr (matchesPair_map liftF h2)
      left_edges := fun i hi => by
        simp only [newLeft, List.length_map] at hi
        simp only [newLeft, List.getElem_map, liftPair]
        rcases T.left_edges i hi with h1 | h2
        · exact Or.inl (matchesPair_map liftF h1)
        · exact Or.inr (matchesPair_map liftF h2)
      right_edges := hQ_edges
      center_de := by
        change MatchesPair q (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
        rw [liftPair_left_zero T, liftPair_stem_last T]
        exact matchesPair_map liftF T.center_de
      center_ef := by
        change MatchesPair q
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (Q[0]'(by omega)).2
        rw [hQ0_2, liftPair_stem_last T]
        exact matchesPair_map liftF T.center_ef
      escape_root := by
        change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (Q[0]'(by omega)).2 ⊆
          key S (newStem[0]'(by simp [newStem]; have := T.stem_len; omega)).1
        rw [liftPair_left_zero T, liftPair_stem_last T, hQ0_2, liftPair_stem_zero T,
          gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
        exact T.escape_root
      escape_left := by
        change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (Q[0]'(by omega)).2 ⊆
          key S (newLeft[newLeft.length - 1]'(by simp [newLeft]; have := T.left_len; omega)).2
        rw [liftPair_left_zero T, liftPair_stem_last T, hQ0_2, liftPair_left_last T,
          gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
        exact T.escape_left
      escape_right := by
        change ¬gSet S (newLeft[0]'(by simp [newLeft]; have := T.left_len; omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (Q[0]'(by omega)).2 ⊆ key S (Q[Q.length - 1]'(by omega)).2
        rw [liftPair_left_zero T, liftPair_stem_last T, hQ0_2, gSet_map S liftF_inj]
        intro hsub; apply T.escape_right; intro w hw; by_contra hnm
        exact not_mem_key_of_fst_eq hQ_term hnm (hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
    }
    have hT'd : T'.d = liftF ∘ T.d := by
      rw [Tripath.d_eq_leftBranch_zero]; exact liftPair_left_zero T
    have hT'e : T'.e = liftF ∘ T.e := by
      rw [Tripath.e_eq_stem_last]; exact liftPair_stem_last T
    have hT'f : T'.f = liftF ∘ T.f := by
      rw [Tripath.f_eq_rightBranch_zero]; exact hQ0_2
    have hT'u0 : T'.u₀ = liftF ∘ T.u₀ := by
      rw [Tripath.u₀_eq_stem_zero]; exact liftPair_stem_zero T
    have hT'u1 : T'.u₁ = liftF ∘ T.u₁ := by
      rw [Tripath.u₁_eq_leftBranch_last]; exact liftPair_left_last T
    refine ⟨T', ?_, ?_, fun _ => hQ_ba, ?_, ?_⟩
    · rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
      refine ⟨liftF x, by rw [hT'd, key_map]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩,
        liftF y, by rw [hT'e, key_map]; exact Finset.mem_image.mpr ⟨y, hye, rfl⟩,
        liftF z, by rw [hT'f, key_map]; exact Finset.mem_image.mpr ⟨z, hzf, rfl⟩,
        not_mem_key_liftF hT'u0 hx0,
        not_mem_key_liftF hT'u1 hx1,
        not_mem_key_of_fst_eq hQ_term hx2,
        not_mem_key_liftF hT'u0 hy0,
        not_mem_key_liftF hT'u1 hy1,
        not_mem_key_of_fst_eq hQ_term hy2,
        not_mem_key_liftF hT'u0 hz0,
        not_mem_key_liftF hT'u1 hz1,
        not_mem_key_of_fst_eq hQ_term hz2⟩
    · simp only [T', newStem, List.length_map, List.getElem_map, liftPair]
      exact matchesPair_map liftF hba_stem
    · intro hf hm; apply hf; change MatchesPair q T'.f T'.d at hm; rw [hT'f, hT'd] at hm
      have := matchesPair_map Prod.fst hm; simpa [Function.comp_def, liftF] using this
    · intro ht; change MatchesPair q T'.f T'.d; rw [hT'f, hT'd]; exact matchesPair_map liftF ht
  · -- `T.rightBranch.length = 1`: trivial lift via `liftTripath`!
    refine ⟨liftTripath T, liftTripath_variableNice hvn, ?_,
      fun h2 => by simp [liftTripath] at h2; omega, ?_, ?_⟩
    · simp only [liftTripath, List.length_map, List.getElem_map, liftPair]
      exact matchesPair_map liftF hba_stem
    · intro hf hm; apply hf
      change MatchesPair q (liftTripath T).f (liftTripath T).d at hm
      rw [liftTripath_f, liftTripath_d] at hm
      have := matchesPair_map Prod.fst hm; simpa [Function.comp_def, liftF] using this
    · intro ht
      change MatchesPair q (liftTripath T).f (liftTripath T).d
      rw [liftTripath_f, liftTripath_d]; exact matchesPair_map liftF ht

/-- For a `VariableNice` triangle-tripath `T` whose stem and right branch already start with `BA`,
transform `T` (via `detourBranch_inf`, since `no_triangle_tripath_of_finite_r0` gives
`¬∃ r, ForcedAB q r`) so its left branch (when length ≥ 2) also leaves `d` via `BA`. -/
theorem make_left_ba_start_triangle {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hvn : T.VariableNice)
    (htri : T.IsTriangleTripath)
    (hba_stem : MatchesPair q (T.stem[T.stem.length - 2]'(by have := T.stem_len; omega)).1
      (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2)
    (hba_right : ∀ h2 : 2 ≤ T.rightBranch.length,
      MatchesPair q (T.rightBranch[1]'(by omega)).2 (T.rightBranch[0]'(by omega)).1) :
    ∃ T' : Tripath (α := α × Bool) q,
      T'.VariableNice ∧ T'.IsTriangleTripath ∧
      MatchesPair q (T'.stem[T'.stem.length - 2]'(by have := T'.stem_len; omega)).1
        (T'.stem[T'.stem.length - 1]'(by have := T'.stem_len; omega)).2 ∧
      (∀ h2 : 2 ≤ T'.rightBranch.length,
        MatchesPair q (T'.rightBranch[1]'(by omega)).2 (T'.rightBranch[0]'(by omega)).1) ∧
      (∀ h2 : 2 ≤ T'.leftBranch.length,
        MatchesPair q (T'.leftBranch[1]'(by omega)).2 (T'.leftBranch[0]'(by omega)).1) := by
  classical
  have hinf : ¬∃ r : ℕ, ForcedAB q r := fun hfin => no_triangle_tripath_of_finite_r0 hfin T htri
  have hndT := T.keys_nodup; rw [List.nodup_append, List.nodup_append] at hndT
  by_cases hL2 : 2 ≤ T.leftBranch.length
  · have hcPrev_nm : bkey S T.f ∉ T.leftBranch.map fun p => bkey S p.2 := fun hm =>
      hndT.2.2 _ (List.mem_append_right _ hm)
        _ (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.right_len; omega), rfl⟩) rfl
    obtain ⟨Q, hQ2, hQ0_2, hQ_blks, hQ_edges, hQ_ba, hQ_nodup, hQ_zero, hQ_term⟩ :=
      detourBranch_inf htwd hinf T.leftBranch hL2 T.left_blocks T.left_edges hndT.1.2.1
        T.f htri hcPrev_nm
    let newStem := T.stem.map liftPair
    let newRight := T.rightBranch.map liftPair
    have hinj_k : Function.Injective (fun k : Fin S.keyArity → α => liftF ∘ k) :=
      fun k₁ k₂ h => funext fun i => liftF_inj (congrFun h i)
    have hnd_new : ((newStem.map fun p => bkey S p.1) ++
        (Q.map fun p => bkey S p.2) ++ (newRight.map fun p => bkey S p.2)).Nodup := by
      have hQ_disj : ∀ k₁ ∈ Q.map (fun p => bkey S p.2),
          ∀ k₂, (k₂ ∈ T.stem.map (fun p => bkey S p.1) ∨
                 k₂ ∈ T.rightBranch.map (fun p => bkey S p.2)) → k₁ ≠ liftF ∘ k₂ := by
        intro k₁ hk1 k₂ hk2 heq
        rcases List.mem_map.mp hk1 with ⟨p, hp, rfl⟩
        rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
        have hz : ∀ i, (bkey S (Q[j]).2 i).2 = false := fun i => by rw [congrFun heq i]; rfl
        have hmL := hQ_zero j hj hz
        have hfst_eq : Prod.fst ∘ bkey S (Q[j]).2 = k₂ := funext fun i => by
          simp only [Function.comp_apply, congrFun heq i, liftF]
        rw [hfst_eq] at hmL
        rcases hk2 with hS | hR
        · exact hndT.1.2.2 _ hS _ hmL rfl
        · exact hndT.2.2 _ (List.mem_append_right _ hmL) _ hR rfl
      have hmS : newStem.map (fun p => bkey S p.1) =
          (T.stem.map fun p => bkey S p.1).map (fun k => liftF ∘ k) := by
        simp only [newStem, List.map_map]; rfl
      have hmR : newRight.map (fun p => bkey S p.2) =
          (T.rightBranch.map fun p => bkey S p.2).map (fun k => liftF ∘ k) := by
        simp only [newRight, List.map_map]; rfl
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨by rw [hmS]; exact hndT.1.1.map hinj_k, hQ_nodup,
        fun k₁ hk1 k₂ hk2 heq => ?_⟩,
        by rw [hmR]; exact hndT.2.1.map hinj_k, fun k₁ hk1 k₂ hk2 heq => ?_⟩
      · rcases List.mem_map.mp hk1 with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
        exact hQ_disj k₂ hk2 (bkey S p'.1) (Or.inl (List.mem_map.mpr ⟨p', hp', rfl⟩)) heq.symm
      · rcases List.mem_map.mp hk2 with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
        rcases List.mem_append.mp hk1 with hS | hQ
        · rcases List.mem_map.mp hS with ⟨s, hs, rfl⟩
          rcases List.mem_map.mp hs with ⟨s', hs', rfl⟩
          exact hndT.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨s', hs', rfl⟩))
            _ (List.mem_map.mpr ⟨p', hp', rfl⟩) (hinj_k heq)
        · exact hQ_disj k₁ hQ (bkey S p'.2) (Or.inr (List.mem_map.mpr ⟨p', hp', rfl⟩)) heq
    let T' : Tripath (α := α × Bool) q := {
      stem := newStem, leftBranch := Q, rightBranch := newRight
      stem_len := by simp only [newStem, List.length_map]; exact T.stem_len
      left_len := by omega
      right_len := by simp only [newRight, List.length_map]; exact T.right_len
      stem_blocks := fun i hi hpos => by
        simp only [newStem, List.length_map] at hi; simp only [newStem, List.getElem_map, liftPair]
        have hblk := T.stem_blocks i hi hpos
        exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
          fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
      left_blocks := hQ_blks
      right_blocks := fun i hi hlt => by
        simp only [newRight, List.length_map] at hi hlt
        simp only [newRight, List.getElem_map, liftPair]
        have hblk := T.right_blocks i hi hlt
        exact ⟨funext fun k => Prod.ext (congrFun hblk.1 k) rfl,
          fun heq => hblk.2 (funext fun r => congrArg Prod.fst (congrFun heq r))⟩
      keys_nodup := hnd_new
      stem_edges := fun i hi => by
        simp only [newStem, List.length_map] at hi; simp only [newStem, List.getElem_map, liftPair]
        rcases T.stem_edges i hi with h1 | h2
        · exact Or.inl (matchesPair_map liftF h1)
        · exact Or.inr (matchesPair_map liftF h2)
      left_edges := hQ_edges
      right_edges := fun i hi => by
        simp only [newRight, List.length_map] at hi
        simp only [newRight, List.getElem_map, liftPair]
        rcases T.right_edges i hi with h1 | h2
        · exact Or.inl (matchesPair_map liftF h1)
        · exact Or.inr (matchesPair_map liftF h2)
      center_de := by
        change MatchesPair q (Q[0]'(by omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
        rw [hQ0_2, liftPair_stem_last T]
        exact matchesPair_map liftF T.center_de
      center_ef := by
        change MatchesPair q
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2
        rw [liftPair_stem_last T, liftPair_right_zero T]
        exact matchesPair_map liftF T.center_ef
      escape_root := by
        change ¬gSet S (Q[0]'(by omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
          key S (newStem[0]'(by simp [newStem]; have := T.stem_len; omega)).1
        rw [hQ0_2, liftPair_stem_last T, liftPair_right_zero T, liftPair_stem_zero T,
          gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
        exact T.escape_root
      escape_left := by
        change ¬gSet S (Q[0]'(by omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
          key S (Q[Q.length - 1]'(by omega)).2
        rw [hQ0_2, liftPair_stem_last T, liftPair_right_zero T, gSet_map S liftF_inj]
        intro hsub; apply T.escape_left; intro w hw; by_contra hnm
        exact not_mem_key_of_fst_eq hQ_term hnm (hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
      escape_right := by
        change ¬gSet S (Q[0]'(by omega)).2
          (newStem[newStem.length - 1]'(by simp [newStem]; have := T.stem_len; omega)).1
          (newRight[0]'(by simp [newRight]; have := T.right_len; omega)).2 ⊆
          key S (newRight[newRight.length - 1]'(by simp [newRight]; have := T.right_len; omega)).2
        rw [hQ0_2, liftPair_stem_last T, liftPair_right_zero T, liftPair_right_last T,
          gSet_map S liftF_inj, key_map, Finset.image_subset_image_iff liftF_inj]
        exact T.escape_right
    }
    have hT'd : T'.d = liftF ∘ T.d := by
      rw [Tripath.d_eq_leftBranch_zero]; exact hQ0_2
    have hT'e : T'.e = liftF ∘ T.e := by
      rw [Tripath.e_eq_stem_last]; exact liftPair_stem_last T
    have hT'f : T'.f = liftF ∘ T.f := by
      rw [Tripath.f_eq_rightBranch_zero]; exact liftPair_right_zero T
    have hT'u0 : T'.u₀ = liftF ∘ T.u₀ := by
      rw [Tripath.u₀_eq_stem_zero]; exact liftPair_stem_zero T
    have hT'u2 : T'.u₂ = liftF ∘ T.u₂ := by
      rw [Tripath.u₂_eq_rightBranch_last]; exact liftPair_right_last T
    refine ⟨T', ?_, ?_, ?_, ?_, fun _ => hQ_ba⟩
    · rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
      refine ⟨liftF x, by rw [hT'd, key_map]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩,
        liftF y, by rw [hT'e, key_map]; exact Finset.mem_image.mpr ⟨y, hye, rfl⟩,
        liftF z, by rw [hT'f, key_map]; exact Finset.mem_image.mpr ⟨z, hzf, rfl⟩,
        not_mem_key_liftF hT'u0 hx0,
        not_mem_key_of_fst_eq hQ_term hx1,
        not_mem_key_liftF hT'u2 hx2,
        not_mem_key_liftF hT'u0 hy0,
        not_mem_key_of_fst_eq hQ_term hy1,
        not_mem_key_liftF hT'u2 hy2,
        not_mem_key_liftF hT'u0 hz0,
        not_mem_key_of_fst_eq hQ_term hz1,
        not_mem_key_liftF hT'u2 hz2⟩
    · change MatchesPair q T'.f T'.d; rw [hT'f, hT'd]; exact matchesPair_map liftF htri
    · simp only [T', newStem, List.length_map, List.getElem_map, liftPair]
      exact matchesPair_map liftF hba_stem
    · intro h2
      simp only [T', newRight, List.length_map] at h2 ⊢
      simp only [List.getElem_map, liftPair]; exact matchesPair_map liftF (hba_right h2)
  · -- `T.leftBranch.length = 1`: trivial lift via `liftTripath`!
    refine ⟨liftTripath T, liftTripath_variableNice hvn, ?_, ?_, ?_,
      fun h2 => by simp [liftTripath] at h2; omega⟩
    · change MatchesPair q (liftTripath T).f (liftTripath T).d
      rw [liftTripath_f, liftTripath_d]; exact matchesPair_map liftF htri
    · simp only [liftTripath, List.length_map, List.getElem_map, liftPair]
      exact matchesPair_map liftF hba_stem
    · intro h2
      simp only [liftTripath, List.length_map] at h2 ⊢
      simp only [List.getElem_map, liftPair]; exact matchesPair_map liftF (hba_right h2)


end Papers.arxiv_2309_12059
