module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.PolyTimeMatchingEnc
public import Papers.arxiv_2311_17010.WeightedMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost Symmetrization, Flattened Loop, and Size Invariants for Edmonds' Matching

Defines `symShiftCost` (table symmetrization and even-nonnegative shift), `edmondsFlatStep`
(single-loop flattening of `edmondsSolveEven`), and the polynomial state/dual size invariant
`EdmondsSizeInv`, proving single-step preservation under `edmondsPhaseStep`.

## Main definitions

* `Papers.arxiv_2311_17010.symShiftCost`: symmetrizes, shifts, and doubles an integer cost table.
* `Papers.arxiv_2311_17010.edmondsFlatStep`: flattened step combining `initPhase` and
  `edmondsPhaseStep`.
* `Papers.arxiv_2311_17010.EdmondsSizeInv`: structural and numerical size bounds for Edmonds
  states.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_symShiftCost`: polynomial-time certificate for
  `symShiftCost`.
* `Papers.arxiv_2311_17010.edmondsFlatStep_solveEven`: equivalence of the flattened loop with
  `edmondsPhase` iteration.
* `Papers.arxiv_2311_17010.edmondsPhaseStep_preserves_size`: single-step preservation of
  `EdmondsSizeInv`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Cost Table Symmetrization and Shifting -/

/-- Symmetrize, shift, and double an `n × n` integer cost table so all entries on `0, …, n - 1`
are symmetric, nonnegative, and even. -/
@[expose] def symShiftCost (cost : List (List ℤ)) : List (List ℤ) :=
  let n := cost.length
  let sym := (List.range n).map fun u =>
    (List.range n).map fun v => intCostAt cost (min u v) (max u v)
  let m := minCostEntry n (intCostAt sym)
  (List.range n).map fun u =>
    (List.range n).map fun v => 2 * (intCostAt sym u v - m)

theorem symShiftCost_eq (cost : List (List ℤ)) :
    symShiftCost cost =
      let n := cost.length
      let sym := (List.range n).map fun u =>
        (List.range n).map fun v => intCostAt cost (min u v) (max u v)
      let m := minCostEntry n (intCostAt sym)
      (List.range n).map fun u =>
        (List.range n).map fun v => 2 * (intCostAt sym u v - m) :=
  rfl

private lemma computableInPolyTime_minCostEntryTable :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => minCostEntry p.1 (intCostAt p.2))
      (encPair encUnary encIntTable) encIntBin := by
  let encIn := encPair encUnary encIntTable
  have hn : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.1) encIn encUnary :=
    fst encUnary encIntTable
  have hc : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.2) encIn encIntTable :=
    snd encUnary encIntTable
  have hcLen : ∀ (p : ℕ × List (List ℤ)) (u v : ℕ),
      (encIntBin (intCostAt p.2 u v)).length ≤ (encIn p).length + 1 := by
    intro p u v
    simp only [intCostAt_eq]
    rcases getD_mem_or_default p.2 u [] with hr | hdr
    · rcases getD_mem_or_default (p.2.getD u []) v 0 with hz | hdz
      · have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
          (encL := encList encIntBin) _ _ hz
        have h2 := SizedListEncoding.length_elem_le (encA := encList encIntBin)
          (encL := encIntTable) _ _ hr
        have h3 : (encIntTable p.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      · rw [hdz]; simp
    · rw [hdr]; simp
  let innerStep : (List (List ℤ) × ℕ) → ℤ → ℕ → ℤ := fun par acc v =>
    min acc (intCostAt par.1 par.2 v)
  have hinnerStep : ComputableInPolyTime
      (fun w : ((List (List ℤ) × ℕ) × ℤ) × ℕ => innerStep w.1.1 w.1.2 w.2)
      (encPair (encPair (encPair encIntTable encUnary) encIntBin) encUnary) encIntBin := by
    have hpar := (fst (encPair encIntTable encUnary) encIntBin).comp
      (fst (encPair (encPair encIntTable encUnary) encIntBin) encUnary)
    have hacc := (snd (encPair encIntTable encUnary) encIntBin).comp
      (fst (encPair (encPair encIntTable encUnary) encIntBin) encUnary)
    have hv := snd (encPair (encPair encIntTable encUnary) encIntBin) encUnary
    exact computableInPolyTime_intBin_min' hacc
      (computableInPolyTime_intCostAt ((fst encIntTable encUnary).comp hpar)
        ((snd encIntTable encUnary).comp hpar) hv)
  let outerStep : (ℕ × List (List ℤ)) → ℤ → ℕ → ℤ := fun p acc u =>
    (List.range p.1).foldl (innerStep (p.2, u)) acc
  have houterStep : ComputableInPolyTime
      (fun w : ((ℕ × List (List ℤ)) × ℤ) × ℕ => outerStep w.1.1 w.1.2 w.2)
      (encPair (encPair encIn encIntBin) encUnary) encIntBin := by
    let encW := encPair (encPair encIn encIntBin) encUnary
    have hp : ComputableInPolyTime (fun w : _ × ℕ => w.1.1) encW encIn :=
      (fst encIn encIntBin).comp (fst (encPair encIn encIntBin) encUnary)
    have hacc : ComputableInPolyTime (fun w : _ × ℕ => w.1.2) encW encIntBin :=
      (snd encIn encIntBin).comp (fst (encPair encIn encIntBin) encUnary)
    have hu : ComputableInPolyTime (fun w : _ × ℕ => w.2) encW encUnary :=
      snd (encPair encIn encIntBin) encUnary
    refine (foldlWith_spec (encIn := encW) (encP := encPair encIntTable encUnary) (encA := encUnary)
      (encB := encIntBin) (encL := encList encUnary)
      (par := fun w => (w.1.1.2, w.2)) (list := fun w => List.range w.1.1.1)
      (init := fun w => w.1.2) (step := innerStep)
      ((hc.comp hp).prod hu) (unary_range' (hn.comp hp)) hacc hinnerStep
      (fun w _ st =>
        (encIntBin st).length ≤ max (encIntBin w.1.2).length ((encIn w.1.1).length + 1))
      (fun _ => le_max_left _ _)
      (fun w _ st v _ hst => by
        unfold innerStep
        by_cases hle : st ≤ intCostAt w.1.1.2 w.2 v
        · rw [min_eq_left hle]; exact hst
        · rw [min_eq_right (le_of_not_ge hle)]
          exact (hcLen w.1.1 w.2 v).trans (le_max_right _ _))
      (size := fun w => (encW w).length + 1)
      (by
        refine PolyBounded.of_forall_le 2 1 fun w => ?_
        have : ((encW w).length + 1) ^ 1 = (encW w).length + 1 := pow_one _
        omega)
      (fun w _ st _ hst => by
        have h1 : (encIntBin w.1.2).length ≤ (encW w).length := by
          simp only [encW, length_encPair]; omega
        have h2 : (encIn w.1.1).length ≤ (encW w).length := by
          simp only [encW, length_encPair]; omega
        omega)).1
  exact (foldlWith_spec (encIn := encIn) (encP := encIn) (encA := encUnary) (encB := encIntBin)
    (encL := encList encUnary)
    (par := id) (list := fun p => List.range p.1) (init := fun _ => 0) (step := outerStep)
    id' (unary_range' hn) (const (0 : ℤ)) houterStep
    (fun p _ st => (encIntBin st).length ≤ (encIn p).length + 1)
    (fun _ => by simp)
    (fun p _ st u _ hst => by
      have haux : ∀ (vs : List ℕ) (acc : ℤ),
          (encIntBin acc).length ≤ (encIn p).length + 1 →
          (encIntBin (vs.foldl (innerStep (p.2, u)) acc)).length ≤ (encIn p).length + 1 := by
        intro vs
        induction vs with
        | nil => intro acc h; exact h
        | cons v rest ih =>
          intro acc hacc
          simp only [List.foldl_cons]
          refine ih _ ?_
          unfold innerStep
          by_cases hle : acc ≤ intCostAt p.2 u v
          · rw [min_eq_left hle]; exact hacc
          · rw [min_eq_right (le_of_not_ge hle)]; exact hcLen p u v
      exact haux _ st hst)
    (size := fun p => (encIn p).length + 1)
    (by
      refine PolyBounded.of_forall_le 2 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun _ _ _ _ h => h)).1

/-- `symShiftCost` is computable in polynomial time. -/
theorem computableInPolyTime_symShiftCost :
    ComputableInPolyTime symShiftCost encIntTable encIntTable := by
  have hn : ComputableInPolyTime (fun cost : List (List ℤ) => cost.length) encIntTable encUnary :=
    length_list (encList encIntBin)
  have hsym : ComputableInPolyTime (fun cost : List (List ℤ) =>
      (List.range cost.length).map fun u =>
        (List.range cost.length).map fun v => intCostAt cost (min u v) (max u v))
      encIntTable encIntTable := by
    refine mapWithInput (unary_range' hn) ?_
    let encP := encPair encIntTable encUnary
    refine mapWithInput (unary_range' (hn.comp (fst encIntTable encUnary))) ?_
    have hc := (fst encIntTable encUnary).comp (fst encP encUnary)
    have hu := (snd encIntTable encUnary).comp (fst encP encUnary)
    have hv := snd encP encUnary
    exact computableInPolyTime_intCostAt hc
      (computableInPolyTime_unary_min' hu hv) (computableInPolyTime_unary_max' hu hv)
  have hm := computableInPolyTime_minCostEntryTable.comp (hn.prod hsym)
  unfold symShiftCost
  refine mapWithInput (unary_range' hn) ?_
  let encP := encPair encIntTable encUnary
  refine mapWithInput (unary_range' (hn.comp (fst encIntTable encUnary))) ?_
  have hc := (fst encIntTable encUnary).comp (fst encP encUnary)
  have hu := (snd encIntTable encUnary).comp (fst encP encUnary)
  have hv := snd encP encUnary
  exact intBin_mul.comp ((const (2 : ℤ)).prod
    (intBin_sub' (computableInPolyTime_intCostAt (hsym.comp hc) hu hv) (hm.comp hc)))

/-! ### Flattened Single-Loop Execution -/

/-- Flattened single-loop step executing both `initPhase` (at `r = 0`) and `5 * n + 1` steps of
`edmondsPhaseStep` (at `r = 1, …, 5 * n + 1`). -/
@[expose] def edmondsFlatStep (par : ℕ × List (List ℤ)) (st : ℕ × EdmondsState) :
    ℕ × EdmondsState :=
  if st.1 == 0 then (1, initPhase par.1 st.2)
  else if st.1 == 5 * par.1 + 1 then (0, edmondsPhaseStep par.1 (intCostAt par.2) st.2)
  else (st.1 + 1, edmondsPhaseStep par.1 (intCostAt par.2) st.2)

theorem edmondsFlatStep_eq (par : ℕ × List (List ℤ)) (st : ℕ × EdmondsState) :
    edmondsFlatStep par st =
      if st.1 == 0 then (1, initPhase par.1 st.2)
      else if st.1 == 5 * par.1 + 1 then (0, edmondsPhaseStep par.1 (intCostAt par.2) st.2)
      else (st.1 + 1, edmondsPhaseStep par.1 (intCostAt par.2) st.2) :=
  rfl

/-- Executing `5 * n + 2` flattened steps executes exactly one `edmondsPhase`. -/
theorem edmondsFlatStep_phase (n : ℕ) (cTab : List (List ℤ)) (s : EdmondsState) :
    (edmondsFlatStep (n, cTab))^[5 * n + 2] (0, s) =
      (0, edmondsPhase n (intCostAt cTab) s) := by
  have hmid : ∀ k ≤ 5 * n,
      (edmondsFlatStep (n, cTab))^[k] (1, initPhase n s) =
        (k + 1, (edmondsPhaseStep n (intCostAt cTab))^[k] (initPhase n s)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold edmondsFlatStep; dsimp only
      have hne0 : (k + 1 == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (k + 1 == 5 * n + 1) = false := beq_false_of_ne (by omega)
      simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
  have hstep1 : edmondsFlatStep (n, cTab) (0, s) = (1, initPhase n s) := rfl
  have hsplit : 5 * n + 2 = (5 * n + 1) + 1 := by omega
  rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hstep1,
    Function.iterate_succ_apply', hmid (5 * n) le_rfl]
  unfold edmondsFlatStep; dsimp only
  have hne0 : (5 * n + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  simp only [edmondsPhase_eq]
  rw [Function.iterate_succ_apply']

/-- Executing `k * (5 * n + 2)` flattened steps executes `k` phases of `edmondsPhase`. -/
theorem edmondsFlatStep_solveEven (n : ℕ) (cTab : List (List ℤ)) :
    ∀ k, (edmondsFlatStep (n, cTab))^[k * (5 * n + 2)] (0, initEdmondsState n) =
      (0, (edmondsPhase n (intCostAt cTab))^[k] (initEdmondsState n)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih,
      edmondsFlatStep_phase, Function.iterate_succ_apply']

/-! ### Structural and Numerical Size Invariant -/

/-- Structural and numerical size invariant for intermediate states of `edmondsFlatStep`. -/
structure EdmondsSizeInv (n K : ℕ) (W : ℤ) (s : EdmondsState) : Prop where
  /-- Length of `mate` equals `n`. -/
  mate_len : s.mate.length = n
  /-- Every matched vertex stored in `mate` is `< n`. -/
  mate_lt : ∀ o ∈ s.mate, ∀ x, o = some x → x < n
  /-- Length of `y` equals `n`. -/
  y_len : s.y.length = n
  /-- Every vertex dual lies in `[-K * W, K * W]`. -/
  y_bnd : ∀ z ∈ s.y, -((K : ℤ) * W) ≤ z ∧ z ≤ (K : ℤ) * W
  /-- Number of blossoms is at most `K`. -/
  bloss_len : s.blossoms.length ≤ K
  /-- Per-blossom structural length, vertex/ID, and dual magnitude bounds. -/
  bloss_ok : ∀ B ∈ s.blossoms,
    B.subs.length ≤ 2 * n + 3 ∧ B.edges.length ≤ 2 * n + 3 ∧ B.verts.length ≤ n ∧
    (∀ b ∈ B.subs, b < n + K) ∧ (∀ e ∈ B.edges, e.1 < n ∧ e.2 < n) ∧
    (∀ x ∈ B.verts, x < n) ∧ -(2 * (K : ℤ) * W) ≤ B.dual ∧ B.dual ≤ 2 * (K : ℤ) * W
  /-- Length of `top` equals `n`. -/
  top_len : s.top.length = n
  /-- Every top-level blossom ID in `top` is `< n + blossoms.length`. -/
  top_lt : ∀ b ∈ s.top, b < n + s.blossoms.length
  /-- Length of `label` equals `n + blossoms.length`. -/
  lbl_len : s.label.length = n + s.blossoms.length
  /-- Every label lies in `{0, 1, 2}`. -/
  lbl_le : ∀ l ∈ s.label, l ≤ 2
  /-- Length of `treeEdge` equals `n + blossoms.length`. -/
  te_len : s.treeEdge.length = n + s.blossoms.length
  /-- Every endpoint stored in `treeEdge` is `< n`. -/
  te_lt : ∀ o ∈ s.treeEdge, ∀ e, o = some e → e.1 < n ∧ e.2 < n

/-- Monotonicity of `EdmondsSizeInv` in the step budget `K`. -/
theorem edmondsSizeInv_mono {n K K' : ℕ} {W : ℤ} {s : EdmondsState}
    (hW : 0 ≤ W) (hK : K ≤ K') (h : EdmondsSizeInv n K W s) :
    EdmondsSizeInv n K' W s := by
  have hKK' : (K : ℤ) ≤ (K' : ℤ) := Int.ofNat_le.mpr hK
  exact
    { mate_len := h.mate_len, mate_lt := h.mate_lt, y_len := h.y_len,
      y_bnd := fun z hz => let ⟨a, b⟩ := h.y_bnd z hz; ⟨by nlinarith, by nlinarith⟩,
      bloss_len := h.bloss_len.trans hK,
      bloss_ok := fun B hB =>
        let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.bloss_ok B hB
        ⟨h1, h2, h3, fun b hb => by have := h4 b hb; omega, h5, h6,
          by nlinarith, by nlinarith⟩,
      top_len := h.top_len, top_lt := h.top_lt,
      lbl_len := h.lbl_len, lbl_le := h.lbl_le, te_len := h.te_len, te_lt := h.te_lt }

/-- Initial state `initEdmondsState n` satisfies `EdmondsSizeInv n 0 W`. -/
theorem edmondsSizeInv_initEdmondsState (n : ℕ) (W : ℤ) :
    EdmondsSizeInv n 0 W (initEdmondsState n) where
  mate_len := by simp [initEdmondsState_eq]
  mate_lt := fun o ho _ hx => by
    simp only [initEdmondsState_eq, List.mem_replicate] at ho; rw [ho.2] at hx; cases hx
  y_len := by simp [initEdmondsState_eq]
  y_bnd := fun z hz => by simp [initEdmondsState_eq] at hz; simp [hz.2]
  bloss_len := by simp [initEdmondsState_eq]
  bloss_ok := fun _ hB => by simp [initEdmondsState_eq] at hB
  top_len := by simp [initEdmondsState_eq]
  top_lt := fun b hb => by simp [initEdmondsState_eq] at hb; omega
  lbl_len := by simp [initEdmondsState_eq]
  lbl_le := fun l hl => by simp [initEdmondsState_eq] at hl; omega
  te_len := by simp [initEdmondsState_eq]
  te_lt := fun o ho _ he => by
    simp only [initEdmondsState_eq, List.mem_replicate] at ho; rw [ho.2] at he; cases he

/-- `initPhase` preserves `EdmondsSizeInv`. -/
theorem edmondsSizeInv_initPhase {n K : ℕ} {W : ℤ} {s : EdmondsState}
    (h : EdmondsSizeInv n K W s) :
    EdmondsSizeInv n K W (initPhase n s) := by
  have hlbl : ∀ (vs : List ℕ) (acc : List ℕ),
      acc.length = n + s.blossoms.length → (∀ l ∈ acc, l ≤ 2) →
      let res := vs.foldl (fun l v =>
        match s.mate.getD v none with | none => l.set (s.top.getD v v) 1 | some _ => l) acc
      res.length = n + s.blossoms.length ∧ ∀ l ∈ res, l ≤ 2 := by
    intro vs
    induction vs with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons v rest ih =>
      intro acc h1 h2
      simp only [List.foldl_cons]
      cases s.mate.getD v none with
      | some _ => exact ih acc h1 h2
      | none =>
        refine ih _ (by simpa using h1) (fun l hl => ?_)
        rcases mem_set_or hl with h3 | rfl
        · exact h2 l h3
        · omega
  have hf := hlbl (List.range n) (List.replicate (n + s.blossoms.length) 0)
    (by simp) (fun l hl => by simp at hl; omega)
  exact
    { mate_len := h.mate_len, mate_lt := h.mate_lt, y_len := h.y_len, y_bnd := h.y_bnd,
      bloss_len := h.bloss_len, bloss_ok := h.bloss_ok, top_len := h.top_len, top_lt := h.top_lt,
      lbl_len := hf.1, lbl_le := hf.2, te_len := by simp [initPhase_eq],
      te_lt := fun o ho _ he => by
        simp only [initPhase_eq, List.mem_replicate] at ho; rw [ho.2] at he; cases he }

private lemma length_pathToRootAux_le (top : List ℕ) (te : List (Option (ℕ × ℕ))) :
    ∀ fuel b, (pathToRootAux top te fuel b).length ≤ fuel + 1 := by
  intro fuel
  induction fuel with
  | zero => intro b; simp [pathToRootAux_zero]
  | succ fuel ih =>
    intro b; rw [pathToRootAux_succ]
    cases te.getD b none with
    | none => simp
    | some pq => simp only [List.length_cons]; have := ih (top.getD pq.1 pq.1); omega

private lemma nodup_lt_length_le {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card := Finset.card_le_card fun x hx =>
        Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    _ = n := Finset.card_range n

private lemma expandStep_preserves_size {n K : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    {s : EdmondsState} {idx : ℕ} (hn_pos : 0 < n) (hph : EdmondsPhaseInv n c s)
    (hsz : EdmondsSizeInv n K W s) (hidx : idx < s.blossoms.length)
    (htop : isTopBlossom n s (n + idx) = true)
    (hbl' : (expandStep n s idx).blossoms.length = s.blossoms.length)
    (hy' : (expandStep n s idx).y = s.y) (hmate' : (expandStep n s idx).mate = s.mate) :
    EdmondsSizeInv n K W (expandStep n s idx) := by
  set s' := expandStep n s idx
  set B := s.blossoms.getD idx defaultBlossom
  have hBmem : B ∈ s.blossoms := by
    dsimp only [B]; rw [getD_eq_getElem_of_lt _ _ _ hidx]; exact List.getElem_mem _
  obtain ⟨hBs, hBe, hBv, hBslt, hBelt, hBvlt, hBd1, hBd2⟩ := hsz.bloss_ok B hBmem
  have hBsub_lt : ∀ sub ∈ B.subs, sub < n + s.blossoms.length := fun sub hsub => by
    have := (hph.base.bloss_valid idx hidx (by
      have hact := (hph.base.top_inv.2.1 _ (isTopBlossom_eq_true_iff.mp htop).choose_spec.1).1
      have heq := (isTopBlossom_eq_true_iff.mp htop).choose_spec.2
      rw [heq] at hact
      rcases hact with hlt | ⟨_, _, ha⟩
      · omega
      · simpa [Nat.add_sub_cancel_left] using ha)).2.2.2.2.1 sub hsub
    omega
  have hbl_ok' : ∀ B' ∈ s'.blossoms,
      B'.subs.length ≤ 2 * n + 3 ∧ B'.edges.length ≤ 2 * n + 3 ∧ B'.verts.length ≤ n ∧
      (∀ b ∈ B'.subs, b < n + K) ∧ (∀ e ∈ B'.edges, e.1 < n ∧ e.2 < n) ∧
      (∀ x ∈ B'.verts, x < n) ∧ -(2 * (K : ℤ) * W) ≤ B'.dual ∧ B'.dual ≤ 2 * (K : ℤ) * W := by
    intro B' hB'
    have hbl_eq : s'.blossoms = s.blossoms.set idx { B with active := false } := by
      unfold s'; simp only [expandStep_eq]
      cases s.treeEdge.getD (n + idx) none with
      | none => rfl
      | some _ => dsimp only; split_ifs <;> rfl
    rw [hbl_eq] at hB'
    rcases mem_set_or hB' with h1 | rfl
    · exact hsz.bloss_ok B' h1
    · exact ⟨hBs, hBe, hBv, hBslt, hBelt, hBvlt, hBd1, hBd2⟩
  have htop_ok : s'.top.length = n ∧ ∀ b ∈ s'.top, b < n + s'.blossoms.length := by
    have htop_eq : s'.top = B.subs.foldl (fun t sub =>
        (vertsOf n (s.blossoms.set idx { B with active := false }) sub).foldl
          (fun t' x => t'.set x sub) t) s.top := by
      unfold s'; simp only [expandStep_eq]
      cases s.treeEdge.getD (n + idx) none with
      | none => rfl
      | some _ => dsimp only; split_ifs <;> rfl
    rw [htop_eq, hbl']
    have haux : ∀ (subs : List ℕ) (acc : List ℕ),
        (∀ sub ∈ subs, sub < n + s.blossoms.length) →
        acc.length = n → (∀ b ∈ acc, b < n + s.blossoms.length) →
        (subs.foldl (fun t sub =>
          (vertsOf n (s.blossoms.set idx { B with active := false }) sub).foldl
            (fun t' x => t'.set x sub) t) acc).length = n ∧
        ∀ b ∈ subs.foldl (fun t sub =>
          (vertsOf n (s.blossoms.set idx { B with active := false }) sub).foldl
            (fun t' x => t'.set x sub) t) acc, b < n + s.blossoms.length := by
      intro subs
      induction subs with
      | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
      | cons sub rest ih =>
        intro acc hsub h1 h2
        simp only [List.foldl_cons]
        have hsub0 := hsub sub List.mem_cons_self
        have hinner : ∀ (vs : List ℕ) (t : List ℕ),
            t.length = n → (∀ b ∈ t, b < n + s.blossoms.length) →
            (vs.foldl (fun t' x => t'.set x sub) t).length = n ∧
            ∀ b ∈ vs.foldl (fun t' x => t'.set x sub) t, b < n + s.blossoms.length := by
          intro vs
          induction vs with
          | nil => intro t a b; exact ⟨a, b⟩
          | cons x r ihr =>
            intro t a b; simp only [List.foldl_cons]
            refine ihr _ (by simpa using a) fun y hy => ?_
            rcases mem_set_or hy with h3 | rfl
            · exact b y h3
            · exact hsub0
        have hin := hinner
          (vertsOf n (s.blossoms.set idx { B with active := false }) sub) acc h1 h2
        exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem sub hx)) hin.1 hin.2
    exact haux B.subs s.top hBsub_lt hsz.top_len hsz.top_lt
  have hlt_ok : s'.label.length = n + s'.blossoms.length ∧ (∀ l ∈ s'.label, l ≤ 2) ∧
      s'.treeEdge.length = n + s'.blossoms.length ∧
      (∀ o ∈ s'.treeEdge, ∀ e, o = some e → e.1 < n ∧ e.2 < n) := by
    have hclrL : ∀ (subs : List ℕ) (acc : List ℕ),
        acc.length = n + s.blossoms.length → (∀ l ∈ acc, l ≤ 2) →
        (subs.foldl (fun l sub => l.set sub 0) acc).length = n + s.blossoms.length ∧
        ∀ l ∈ subs.foldl (fun l sub => l.set sub 0) acc, l ≤ 2 := by
      intro subs; induction subs with
      | nil => intro acc a b; exact ⟨a, b⟩
      | cons sub r ih =>
        intro acc a b; simp only [List.foldl_cons]
        refine ih _ (by simpa using a) fun x hx => ?_
        rcases mem_set_or hx with h3 | rfl
        · exact b x h3
        · omega
    have hclrT : ∀ (subs : List ℕ) (acc : List (Option (ℕ × ℕ))),
        acc.length = n + s.blossoms.length →
        (∀ o ∈ acc, ∀ e, o = some e → e.1 < n ∧ e.2 < n) →
        (subs.foldl (fun t sub => t.set sub none) acc).length = n + s.blossoms.length ∧
        ∀ o ∈ subs.foldl (fun t sub => t.set sub none) acc,
          ∀ e, o = some e → e.1 < n ∧ e.2 < n := by
      intro subs; induction subs with
      | nil => intro acc a b; exact ⟨a, b⟩
      | cons sub r ih =>
        intro acc a b; simp only [List.foldl_cons]
        refine ih _ (by simpa using a) fun o ho e he => ?_
        rcases mem_set_or ho with h3 | h4
        · exact b o h3 e he
        · rw [h4] at he; cases he
    have hl0 := hclrL B.subs (s.label.set (n + idx) 0) (by simpa using hsz.lbl_len)
      (fun x hx => by
        rcases mem_set_or hx with h1 | rfl
        · exact hsz.lbl_le x h1
        · omega)
    have ht0 := hclrT B.subs (s.treeEdge.set (n + idx) none) (by simpa using hsz.te_len)
      (fun o ho e he => by
        rcases mem_set_or ho with h1 | h2
        · exact hsz.te_lt o h1 e he
        · rw [h2] at he; cases he)
    have hBed : ∀ m, (B.edges.getD m (0, 0)).1 < n ∧ (B.edges.getD m (0, 0)).2 < n := fun m => by
      rcases getD_mem_or_default B.edges m (0, 0) with hm | hd
      · exact hBelt _ hm
      · rw [hd]; exact ⟨hn_pos, hn_pos⟩
    rw [hbl']; unfold s'; simp only [expandStep_eq]
    cases hpe : s.treeEdge.getD (n + idx) none with
    | none => exact ⟨hl0.1, hl0.2, ht0.1, ht0.2⟩
    | some pe =>
      rcases pe with ⟨p, entry⟩; dsimp only
      have hpe_lt : p < n ∧ entry < n := by
        rcases getD_mem_or_default s.treeEdge (n + idx) none with hm | hd
        · rw [hpe] at hm; exact hsz.te_lt (some (p, entry)) hm (p, entry) rfl
        · rw [hpe] at hd; cases hd
      have hl1 : ∀ l ∈ (B.subs.foldl (fun l sub => l.set sub 0) (s.label.set (n + idx) 0)).set
          (B.subs.getD (findSubIdx n (s.blossoms.set idx { B with active := false }) B.subs entry)
            0) 2, l ≤ 2 := fun l hl => by
        rcases mem_set_or hl with h1 | rfl
        · exact hl0.2 l h1
        · omega
      have ht1 : ∀ o ∈ (B.subs.foldl (fun t sub => t.set sub none) (s.treeEdge.set (n +
        idx) none)).set
          (B.subs.getD (findSubIdx n (s.blossoms.set idx { B with active := false }) B.subs entry)
            0) (some (p, entry)),
          ∀ e, o = some e → e.1 < n ∧ e.2 < n := fun o ho e he => by
        rcases mem_set_or ho with h1 | h2
        · exact ht0.2 o h1 e he
        · cases Option.some.inj (he.symm.trans h2); exact hpe_lt
      split_ifs
      · have hfold : ∀ (steps : List ℕ) (acc : List ℕ × List (Option (ℕ × ℕ))),
            acc.1.length = n + s.blossoms.length → (∀ l ∈ acc.1, l ≤ 2) →
            acc.2.length = n + s.blossoms.length →
            (∀ o ∈ acc.2, ∀ e, o = some e → e.1 < n ∧ e.2 < n) →
            let res := steps.foldl (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := findSubIdx n (s.blossoms.set idx { B with active :=
                false }) B.subs entry / 2 - step
              let sS := B.subs.getD (2 * r - 1) 0
              let sT := B.subs.getD (2 * r - 2) 0
              let (a, b) := B.edges.getD (2 * r - 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r - 2) (0, 0)
              ((acc.1.set sS 1).set sT 2,
                (acc.2.set sS (some (b, a))).set sT (some (d', c')))) acc
            res.1.length = n + s.blossoms.length ∧ (∀ l ∈ res.1, l ≤ 2) ∧
            res.2.length = n + s.blossoms.length ∧
            (∀ o ∈ res.2, ∀ e, o = some e → e.1 < n ∧ e.2 < n) := by
          intro steps; induction steps with
          | nil => intro acc a b c d; exact ⟨a, b, c, d⟩
          | cons st rest ih =>
            intro acc a b c d; simp only [List.foldl_cons]
            refine ih _ (by simpa using a) (fun l hl => ?_) (by simpa using c)
              (fun o ho e he => ?_)
            · rcases mem_set_or hl with h1 | rfl
              · rcases mem_set_or h1 with h2 | rfl
                · exact b l h2
                · omega
              · omega
            · rcases mem_set_or ho with h1 | h2
              · rcases mem_set_or h1 with h3 | h4
                · exact d o h3 e he
                · cases Option.some.inj (he.symm.trans h4)
                  exact ⟨(hBed _).2, (hBed _).1⟩
              · cases Option.some.inj (he.symm.trans h2)
                exact ⟨(hBed _).2, (hBed _).1⟩
        exact hfold _ _ (by rw [List.length_set]; exact hl0.1) hl1
          (by rw [List.length_set]; exact ht0.1) ht1
      · have hfold : ∀ (steps : List ℕ) (acc : List ℕ × List (Option (ℕ × ℕ))),
            acc.1.length = n + s.blossoms.length → (∀ l ∈ acc.1, l ≤ 2) →
            acc.2.length = n + s.blossoms.length →
            (∀ o ∈ acc.2, ∀ e, o = some e → e.1 < n ∧ e.2 < n) →
            let res := steps.foldl (fun (acc : List ℕ × List (Option (ℕ × ℕ))) step =>
              let r := findSubIdx n (s.blossoms.set idx { B with active :=
                false }) B.subs entry / 2 + step
              let sS := B.subs.getD (2 * r + 2) 0
              let sT := B.subs.getD ((2 * r + 3) % B.subs.length) 0
              let (a, b) := B.edges.getD (2 * r + 1) (0, 0)
              let (c', d') := B.edges.getD (2 * r + 2) (0, 0)
              ((acc.1.set sS 1).set sT 2,
                (acc.2.set sS (some (a, b))).set sT (some (c', d')))) acc
            res.1.length = n + s.blossoms.length ∧ (∀ l ∈ res.1, l ≤ 2) ∧
            res.2.length = n + s.blossoms.length ∧
            (∀ o ∈ res.2, ∀ e, o = some e → e.1 < n ∧ e.2 < n) := by
          intro steps; induction steps with
          | nil => intro acc a b c d; exact ⟨a, b, c, d⟩
          | cons st rest ih =>
            intro acc a b c d; simp only [List.foldl_cons]
            refine ih _ (by simpa using a) (fun l hl => ?_) (by simpa using c)
              (fun o ho e he => ?_)
            · rcases mem_set_or hl with h1 | rfl
              · rcases mem_set_or h1 with h2 | rfl
                · exact b l h2
                · omega
              · omega
            · rcases mem_set_or ho with h1 | h2
              · rcases mem_set_or h1 with h3 | h4
                · exact d o h3 e he
                · cases Option.some.inj (he.symm.trans h4); exact hBed _
              · cases Option.some.inj (he.symm.trans h2); exact hBed _
        exact hfold _ _ (by rw [List.length_set]; exact hl0.1) hl1
          (by rw [List.length_set]; exact ht0.1) ht1
  exact
    { mate_len := by rw [hmate']; exact hsz.mate_len,
      mate_lt := by rw [hmate']; exact hsz.mate_lt,
      y_len := by rw [hy']; exact hsz.y_len,
      y_bnd := by rw [hy']; exact hsz.y_bnd,
      bloss_len := by rw [hbl']; exact hsz.bloss_len,
      bloss_ok := hbl_ok', top_len := htop_ok.1, top_lt := htop_ok.2,
      lbl_len := hlt_ok.1, lbl_le := hlt_ok.2.1,
      te_len := hlt_ok.2.2.1, te_lt := hlt_ok.2.2.2 }

private lemma dualUpdate_preserves_size {n K : ℕ} {W δ : ℤ} {s : EdmondsState}
    (hsz : EdmondsSizeInv n K W s) (hδ_pos : 0 < δ) (hδ_le : δ ≤ W)
    (hbl' : (applyDualUpdate n s δ).blossoms.length = s.blossoms.length)
    (hy_bnd : ∀ v < n, -δ ≤ (applyDualUpdate n s δ).y.getD v 0 - s.y.getD v 0 ∧
      (applyDualUpdate n s δ).y.getD v 0 - s.y.getD v 0 ≤ δ)
    (hb_bnd : ∀ i < s.blossoms.length,
      -(2 * δ) ≤ ((applyDualUpdate n s δ).blossoms.getD i defaultBlossom).dual -
        (s.blossoms.getD i defaultBlossom).dual ∧
      ((applyDualUpdate n s δ).blossoms.getD i defaultBlossom).dual -
        (s.blossoms.getD i defaultBlossom).dual ≤ 2 * δ) :
    EdmondsSizeInv n (K + 1) W (applyDualUpdate n s δ) :=
  { mate_len := hsz.mate_len, mate_lt := hsz.mate_lt,
    y_len := by simp [applyDualUpdate_eq],
    y_bnd := fun z hz => by
      simp only [applyDualUpdate_eq, List.mem_map, List.mem_range] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      have h1 := hy_bnd v hv
      have h0 : s.y.getD v 0 ∈ s.y := by
        rw [getD_eq_getElem_of_lt _ _ _ (by rw [hsz.y_len]; exact hv)]
        exact List.getElem_mem _
      have h2 := hsz.y_bnd _ h0
      have hget : (applyDualUpdate n s δ).y.getD v 0 =
          if s.label.getD (s.top.getD v v) 0 == 1 then s.y.getD v 0 + δ
          else if s.label.getD (s.top.getD v v) 0 == 2 then s.y.getD v 0 - δ
          else s.y.getD v 0 := by
        simp only [applyDualUpdate_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hv, Option.map_some, Option.getD_some]
      rw [hget] at h1; push_cast; constructor <;> linarith,
    bloss_len := by simp [applyDualUpdate_eq]; have := hsz.bloss_len; omega,
    bloss_ok := fun B' hB' => by
      simp only [applyDualUpdate_eq, List.mem_map, List.mem_range] at hB'
      obtain ⟨idx, hidx, rfl⟩ := hB'
      have hBm : s.blossoms.getD idx defaultBlossom ∈ s.blossoms := by
        rw [getD_eq_getElem_of_lt _ _ _ hidx]; exact List.getElem_mem _
      obtain ⟨a, b, c, d, e, f, g, h⟩ := hsz.bloss_ok _ hBm
      have hdb := hb_bnd idx hidx
      have hget : (applyDualUpdate n s δ).blossoms.getD idx defaultBlossom =
          if isTopBlossom n s (n + idx) = true then
            if s.label.getD (n + idx) 0 == 1 then
              { s.blossoms.getD idx defaultBlossom with
                dual := (s.blossoms.getD idx defaultBlossom).dual + 2 * δ }
            else if s.label.getD (n + idx) 0 == 2 then
              { s.blossoms.getD idx defaultBlossom with
                dual := (s.blossoms.getD idx defaultBlossom).dual - 2 * δ }
            else s.blossoms.getD idx defaultBlossom
          else s.blossoms.getD idx defaultBlossom := by
        simp only [applyDualUpdate_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hidx, Option.map_some, Option.getD_some]
      rw [hget] at hdb
      split_ifs at hdb ⊢ <;>
        exact ⟨a, b, c, fun x hx => by have := d x hx; omega, e, f,
          by push_cast; linarith, by push_cast; linarith⟩,
    top_len := hsz.top_len, top_lt := by rw [hbl']; exact hsz.top_lt,
    lbl_len := by rw [hbl']; exact hsz.lbl_len, lbl_le := hsz.lbl_le,
    te_len := by rw [hbl']; exact hsz.te_len, te_lt := hsz.te_lt }

/-- One step of `edmondsPhaseStep` from a valid non-augmented phase state with at least `2`
unmatched vertices advances `EdmondsSizeInv n K W` to `EdmondsSizeInv n (K + 1) W` and preserves
either `EdmondsBaseInv` (with `augmented = true`) or `EdmondsPhaseInv`. -/
theorem edmondsPhaseStep_preserves_size {n K : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hW : 0 ≤ W) (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v)) (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W)
    {s : EdmondsState} (hph : EdmondsPhaseInv n c s) (hunm : 2 ≤ unmatchedCount n s)
    (hsz : EdmondsSizeInv n K W s) :
    let s' := edmondsPhaseStep n c s
    EdmondsSizeInv n (K + 1) W s' ∧
    ((s'.augmented = true ∧ EdmondsBaseInv n c s') ∨
     (s'.augmented = false ∧ EdmondsPhaseInv n c s' ∧
       unmatchedCount n s' = unmatchedCount n s)) := by
  have hn_pos : 0 < n := by
    have : unmatchedCount n s ≤ n := (List.length_filter_le _ _).trans (by simp)
    omega
  have hnot_aug : s.augmented = false := hph.not_aug
  simp only [edmondsPhaseStep_eq]
  rw [hnot_aug]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hte : findTightEdge n c s with
  | some uv =>
    rcases uv with ⟨u, v⟩; dsimp only
    obtain ⟨hu, hv, hne, hlu, hlv, hrc⟩ := findTightEdge_some_spec hte
    by_cases hlv0 : (s.label.getD (s.top.getD v v) 0 == 0) = true
    · simp only [hlv0, ↓reduceIte]
      have hlv_eq0 := beq_iff_eq.mp hlv0
      obtain ⟨hph', _, _, hbl', hy', hmate'⟩ :=
        growStep_preserves hceven hph hu hv hne hlu hlv_eq0 hrc
      have hsz' : EdmondsSizeInv n K W (growStep n s u v) := by
        simp only [growStep_eq]
        cases hfb : findOutMatchedBase n s (s.top.getD v v) with
        | none => exact hsz
        | some bw =>
          rcases bw with ⟨baseV, w⟩; dsimp only
          have hbw_lt : baseV < n ∧ w < n := by
            simp only [findOutMatchedBase_eq] at hfb
            rw [Option.bind_eq_some_iff] at hfb
            obtain ⟨x, hf1, hm⟩ := hfb
            rw [Option.map_eq_some_iff] at hm
            obtain ⟨y, hm, hxy⟩ := hm
            obtain ⟨rfl, rfl⟩ := hxy
            have hx_mem := List.mem_of_find?_eq_some hf1
            have hx_lt := (active_verts_props hph.base _ (hph.base.top_inv.2.1 v hv).1).2.1
              baseV hx_mem
            exact ⟨hx_lt, (hph.base.mate_ok.2 baseV hx_lt w hm).1⟩
          exact
            { mate_len := hsz.mate_len, mate_lt := hsz.mate_lt,
              y_len := hsz.y_len, y_bnd := hsz.y_bnd,
              bloss_len := hsz.bloss_len, bloss_ok := hsz.bloss_ok,
              top_len := hsz.top_len, top_lt := hsz.top_lt,
              lbl_len := by simpa using hsz.lbl_len,
              lbl_le := fun l hl => by
                rcases mem_set_or hl with h1 | rfl
                · rcases mem_set_or h1 with h2 | rfl
                  · exact hsz.lbl_le l h2
                  · omega
                · omega,
              te_len := by simpa using hsz.te_len,
              te_lt := fun o ho e he => by
                rcases mem_set_or ho with h1 | h2
                · rcases mem_set_or h1 with h3 | h4
                  · exact hsz.te_lt o h3 e he
                  · cases Option.some.inj (he.symm.trans h4); exact ⟨hu, hv⟩
                · cases Option.some.inj (he.symm.trans h2); exact hbw_lt }
      exact ⟨edmondsSizeInv_mono hW (by omega) hsz',
        Or.inr ⟨hph'.not_aug, hph', by simp only [unmatchedCount_eq]; rw [hmate']⟩⟩
    · have hlv0f := Bool.eq_false_iff.mpr hlv0
      rw [hlv0f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlv_eq1 : s.label.getD (s.top.getD v v) 0 = 1 :=
        hlv.resolve_left fun h0 => hlv0 (beq_iff_eq.mpr h0)
      by_cases hrt : (treeRoot n s (s.top.getD u u) != treeRoot n s (s.top.getD v v)) = true
      · simp only [hrt, ↓reduceIte]
        obtain ⟨hbase', haug', _, hbl', hy', _⟩ :=
          augmentStep_preserves hcsym hph hu hv hne hlu hlv_eq1 hrc (bne_iff_ne.mp hrt)
        have hreroot_bl : ∀ (is : List ℕ) (acc : List (Option ℕ) × List Blossom × List (Option ℕ)),
            (∀ B ∈ acc.2.1,
              B.subs.length ≤ 2 * n + 3 ∧ B.edges.length ≤ 2 * n + 3 ∧ B.verts.length ≤ n ∧
              (∀ b ∈ B.subs, b < n + K) ∧ (∀ e ∈ B.edges, e.1 < n ∧ e.2 < n) ∧
              (∀ x ∈ B.verts, x < n) ∧ -(2 * (K : ℤ) * W) ≤ B.dual ∧ B.dual ≤ 2 * (K : ℤ) * W) →
            ∀ B ∈ (is.foldl (rerootStep n) acc).2.1,
              B.subs.length ≤ 2 * n + 3 ∧ B.edges.length ≤ 2 * n + 3 ∧ B.verts.length ≤ n ∧
              (∀ b ∈ B.subs, b < n + K) ∧ (∀ e ∈ B.edges, e.1 < n ∧ e.2 < n) ∧
              (∀ x ∈ B.verts, x < n) ∧ -(2 * (K : ℤ) * W) ≤ B.dual ∧ B.dual ≤ 2 * (K : ℤ) * W := by
          intro is
          induction is with
          | nil => intro acc h; exact h
          | cons idx rest ih =>
            intro acc hB
            simp only [List.foldl_cons]
            refine ih _ fun B' hB' => ?_
            rcases acc with ⟨m, bl, nd⟩
            simp only [rerootStep_eq] at hB'
            cases hnd : nd.getD (n + idx) none with
            | none => rw [hnd] at hB'; exact hB B' hB'
            | some x =>
              rw [hnd] at hB'; dsimp only at hB'
              rcases mem_set_or hB' with h1 | rfl
              · exact hB B' h1
              · rcases getD_mem_or_default bl idx defaultBlossom with hm | hd
                · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB _ hm
                  refine ⟨by rw [length_rotateLeft]; exact h1, by rw [length_rotateLeft]; exact h2,
                    h3, fun b hb => h4 b ((perm_rotateLeft _ _).subset hb),
                    fun e he => h5 e ((perm_rotateLeft _ _).subset he), h6, h7, h8⟩
                · rw [hd]; refine ⟨by simp [defaultBlossom_eq, rotateLeft_eq],
                    by simp [defaultBlossom_eq, rotateLeft_eq], by simp [defaultBlossom_eq],
                    fun _ h => by simp [defaultBlossom_eq, rotateLeft_eq] at h,
                    fun _ h => by simp [defaultBlossom_eq, rotateLeft_eq] at h,
                    fun _ h => by simp [defaultBlossom_eq] at h,
                    by simp [defaultBlossom_eq]; nlinarith, by simp [defaultBlossom_eq]; nlinarith⟩
        have hmate_lt' : ∀ o ∈ (augmentStep n s u v).mate, ∀ x, o = some x → x < n := by
          intro o ho x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
          have hmi : (augmentStep n s u v).mate.getD i none = some x := by
            rw [getD_eq_getElem_of_lt _ _ _ hi, hx]
          exact (hbase'.mate_ok.2 i (by have := hbase'.mate_ok.1; omega) x hmi).1
        have hsz' : EdmondsSizeInv n K W (augmentStep n s u v) :=
          { mate_len := hbase'.mate_ok.1, mate_lt := hmate_lt',
            y_len := hsz.y_len, y_bnd := hsz.y_bnd,
            bloss_len := by rw [hbl']; exact hsz.bloss_len,
            bloss_ok := hreroot_bl _ _ hsz.bloss_ok,
            top_len := hsz.top_len, top_lt := by rw [hbl']; exact hsz.top_lt,
            lbl_len := by rw [hbl']; exact hsz.lbl_len, lbl_le := hsz.lbl_le,
            te_len := by rw [hbl']; exact hsz.te_len, te_lt := hsz.te_lt }
        exact ⟨edmondsSizeInv_mono hW (by omega) hsz', Or.inl ⟨haug', hbase'⟩⟩
      · have hrtf := Bool.eq_false_iff.mpr hrt
        rw [hrtf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hrt_eq : treeRoot n s (s.top.getD u u) = treeRoot n s (s.top.getD v v) := by
          by_contra hne'; exact hrt (bne_iff_ne.mpr hne')
        obtain ⟨hph', _, _, hbl', hy', hmate', _, _⟩ :=
          shrinkStep_preserves hcsym hph hu hv hne hlu hlv_eq1 hrc hrt_eq
        have hsz' : EdmondsSizeInv n (K + 1) W (shrinkStep n s u v) := by
          set s' := shrinkStep n s u v
          have hnew_idx : s.blossoms.length < s'.blossoms.length := by omega
          have hnew_eq : s'.blossoms.getD s.blossoms.length defaultBlossom =
              let bu := s.top.getD u u; let bv := s.top.getD v v
              let pu := pathToRoot n s bu; let pv := pathToRoot n s bv
              let lca := (pu.find? fun b => pv.contains b).getD bu
              let armU := (pu.takeWhile fun b => decide (b ≠ lca)).reverse
              let armV := pv.takeWhile fun b => decide (b ≠ lca)
              let subs := lca :: (armU ++ armV)
              let edgesU := armU.map fun b => (s.treeEdge.getD b none).getD (0, 0)
              let edgesV := armV.map fun b =>
                let e := (s.treeEdge.getD b none).getD (0, 0); (e.2, e.1)
              { subs := subs, edges := edgesU ++ [(u, v)] ++ edgesV,
                verts := subs.flatMap (vertsOf n s.blossoms), dual := 0, active := true } := by
            simp only [s', shrinkStep_eq, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some]
          have hnew_bv := hph'.base.bloss_valid s.blossoms.length hnew_idx (by rw [hnew_eq])
          have hnew_av := active_verts_props hph'.base (n + s.blossoms.length)
            (Or.inr ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left, hnew_eq]⟩)
          rw [vertsOf_ge (by omega), Nat.add_sub_cancel_left] at hnew_av
          have hnew_ok :
              let newB := s'.blossoms.getD s.blossoms.length defaultBlossom
              newB.subs.length ≤ 2 * n + 3 ∧ newB.edges.length ≤ 2 * n + 3 ∧
              newB.verts.length ≤ n ∧ (∀ b ∈ newB.subs, b < n + (K + 1)) ∧
              (∀ e ∈ newB.edges, e.1 < n ∧ e.2 < n) ∧ (∀ x ∈ newB.verts, x < n) ∧
              -(2 * ((K + 1 : ℕ) : ℤ) * W) ≤ newB.dual ∧ newB.dual ≤ 2 * ((K + 1 : ℕ) : ℤ) * W := by
            dsimp only
            have hpu_len := length_pathToRootAux_le s.top s.treeEdge n (s.top.getD u u)
            have hpv_len := length_pathToRootAux_le s.top s.treeEdge n (s.top.getD v v)
            have hsubs_le : (s'.blossoms.getD s.blossoms.length defaultBlossom).subs.length ≤
                2 * n + 3 := by
              rw [hnew_eq]; dsimp only
              simp only [List.length_cons, List.length_append, List.length_reverse]
              have htw : ∀ (p : ℕ → Bool) (l : List ℕ), (l.takeWhile p).length ≤ l.length :=
                fun p l => (List.takeWhile_prefix p).sublist.length_le
              calc (List.takeWhile _ _).length + (List.takeWhile _ _).length + 1
                  ≤ (pathToRoot n s (s.top.getD u u)).length +
                    (pathToRoot n s (s.top.getD v v)).length + 1 := by
                    gcongr <;> exact htw _ _
                _ ≤ 2 * n + 3 := by simp only [pathToRoot_eq]; omega
            have hedges_le : (s'.blossoms.getD s.blossoms.length defaultBlossom).edges.length ≤
                2 * n + 3 := by
              have := hnew_bv.2.2.1; omega
            have hverts_le : (s'.blossoms.getD s.blossoms.length defaultBlossom).verts.length ≤ n :=
              nodup_lt_length_le hnew_av.1 hnew_av.2.1
            have hsubs_lt : ∀ b ∈ (s'.blossoms.getD s.blossoms.length defaultBlossom).subs,
                b < n + (K + 1) := fun b hb => by
              have := (hnew_bv.2.2.2.2.1 b hb).1; have := hsz.bloss_len; omega
            have hedges_lt : ∀ e ∈ (s'.blossoms.getD s.blossoms.length defaultBlossom).edges,
                e.1 < n ∧ e.2 < n := by
              intro e he; rw [hnew_eq] at he; dsimp only at he
              simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
              rcases he with (⟨b, _, rfl⟩ | rfl) | ⟨b, _, rfl⟩
              · cases htb : s.treeEdge.getD b none with
                | none => simp [hn_pos]
                | some pq =>
                  rcases getD_mem_or_default s.treeEdge b none with hm | hd
                  · rw [htb] at hm; exact hsz.te_lt (some pq) hm pq rfl
                  · rw [htb] at hd; cases hd
              · exact ⟨hu, hv⟩
              · cases htb : s.treeEdge.getD b none with
                | none => simp [hn_pos]
                | some pq =>
                  rcases getD_mem_or_default s.treeEdge b none with hm | hd
                  · rw [htb] at hm; have := hsz.te_lt (some pq) hm pq rfl; exact ⟨this.2, this.1⟩
                  · rw [htb] at hd; cases hd
            have hdual0 : (s'.blossoms.getD s.blossoms.length defaultBlossom).dual = 0 := by
              rw [hnew_eq]
            exact ⟨hsubs_le, hedges_le, hverts_le, hsubs_lt, hedges_lt, hnew_av.2.1,
              by rw [hdual0]; nlinarith, by rw [hdual0]; nlinarith⟩
          have htop_fold : ∀ (vs : List ℕ) (acc : List ℕ),
              acc.length = n → (∀ b ∈ acc, b < n + s'.blossoms.length) →
              (vs.foldl (fun t x => t.set x (n + s.blossoms.length)) acc).length = n ∧
              ∀ b ∈ vs.foldl (fun t x => t.set x (n + s.blossoms.length)) acc,
                b < n + s'.blossoms.length := by
            intro vs
            induction vs with
            | nil => intro acc h1 h2; exact ⟨h1, h2⟩
            | cons x rest ih =>
              intro acc h1 h2
              simp only [List.foldl_cons]
              refine ih _ (by simpa using h1) fun b hb => ?_
              rcases mem_set_or hb with h3 | rfl
              · exact h2 b h3
              · omega
          exact
            { mate_len := hsz.mate_len, mate_lt := hsz.mate_lt,
              y_len := hsz.y_len,
              y_bnd := fun z hz => let ⟨a, b⟩ := hsz.y_bnd z hz; ⟨by push_cast; nlinarith,
                by push_cast; nlinarith⟩,
              bloss_len := by have := hsz.bloss_len; omega,
              bloss_ok := fun B hB => by
                simp only [s', shrinkStep_eq, List.mem_append, List.mem_singleton] at hB
                rcases hB with h1 | rfl
                · obtain ⟨a, b, c, d, e, f, g, h⟩ := hsz.bloss_ok B h1
                  exact ⟨a, b, c, fun x hx => by have := d x hx; omega, e, f,
                    by push_cast; nlinarith, by push_cast; nlinarith⟩
                · rw [← hnew_eq]; exact hnew_ok,
              top_len := by
                simp only [s', shrinkStep_eq]
                exact (htop_fold _ s.top hsz.top_len
                  (fun b hb => by have := hsz.top_lt b hb; omega)).1,
              top_lt := by
                simp only [s', shrinkStep_eq]
                exact (htop_fold _ s.top hsz.top_len
                  (fun b hb => by have := hsz.top_lt b hb; omega)).2,
              lbl_len := by simp [s', shrinkStep_eq, hsz.lbl_len]; omega,
              lbl_le := fun l hl => by
                simp only [s', shrinkStep_eq, List.mem_append, List.mem_singleton] at hl
                rcases hl with h1 | rfl
                · exact hsz.lbl_le l h1
                · omega,
              te_len := by simp [s', shrinkStep_eq, hsz.te_len]; omega,
              te_lt := fun o ho e he => by
                simp only [s', shrinkStep_eq, List.mem_append, List.mem_singleton] at ho
                rcases ho with h1 | rfl
                · exact hsz.te_lt o h1 e he
                · rcases getD_mem_or_default s.treeEdge _ none with hm | hd
                  · exact hsz.te_lt _ hm e he
                  · rw [hd] at he; cases he }
        exact ⟨hsz', Or.inr ⟨hph'.not_aug, hph', by simp only [unmatchedCount_eq]; rw [hmate']⟩⟩
  | none =>
    dsimp only
    cases hzb : findZeroTBlossom n s with
    | some idx =>
      dsimp only
      obtain ⟨hidx, htop, hlbl, hdual⟩ := findZeroTBlossom_some_spec hzb
      obtain ⟨hph', _, _, hbl', hy', hmate', _⟩ :=
        expandStep_preserves hcsym hph hidx htop hlbl hdual
      have hsz' : EdmondsSizeInv n K W (expandStep n s idx) :=
        expandStep_preserves_size hn_pos hph hsz hidx htop hbl' hy' hmate'
      exact ⟨edmondsSizeInv_mono hW (by omega) hsz',
        Or.inr ⟨hph'.not_aug, hph', by simp only [unmatchedCount_eq]; rw [hmate']⟩⟩
    | none =>
      dsimp only
      obtain ⟨δ, hcomp, hδ_pos, hδ_le, hph', _, _, _, hbl', hmate', hy_bnd, hb_bnd⟩ :=
        applyDualUpdate_of_computeDelta hcsym hceven hcbound hph hte hzb hunm
      rw [hcomp]; dsimp only
      exact ⟨dualUpdate_preserves_size hsz hδ_pos hδ_le hbl' hy_bnd hb_bnd,
        Or.inr ⟨hph'.not_aug, hph', by simp only [unmatchedCount_eq]; rw [hmate']⟩⟩

/-- Encoded length bound for any blossom inside a state satisfying `EdmondsSizeInv`. -/
theorem length_encBlossom_of_sizeInv {n K Bw : ℕ} {W : ℤ} {s : EdmondsState}
    (hsz : EdmondsSizeInv n K W s) (hW : ∀ z : ℤ, -(2 * (K : ℤ) * W) ≤ z → z ≤ 2 * (K : ℤ) * W →
      z.natAbs.size ≤ Bw) (B : Blossom) (hB : B ∈ s.blossoms) :
    (encBlossom B).length ≤
      2 * ((2 * n + 3) * (2 * (n + K) + 1)) + 1 +
      (2 * ((2 * n + 3) * (2 * (3 * n + 1) + 1)) + 1 +
      (2 * (n * (2 * n + 1)) + 1 + (2 * (Bw + 1) + 2))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsz.bloss_ok B hB
  have hs := length_encList_unary_le B.subs (2 * n + 3) (n + K) h1
    (fun b hb => by have := h4 b hb; omega)
  have he := length_encEdgeList_le B.edges (2 * n + 3) n h2
    (fun e he => by have := h5 e he; omega)
  have hv := length_encList_unary_le B.verts n n h3 (fun x hx => by have := h6 x hx; omega)
  have hd : (encIntBin B.dual).length ≤ Bw + 1 := by
    rw [length_encIntBin]; have := hW B.dual h7 h8; omega
  have hbool : (encBool B.active).length = 1 := by cases B.active <;> rfl
  simp only [encBlossom_length_eq, hbool]
  omega

end Papers.arxiv_2311_17010
