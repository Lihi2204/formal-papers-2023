module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.PebbleMachineEquiv
public import Papers.arxiv_2301_09234.PebbleTreeDecomp
public import Papers.arxiv_2301_09234.EngelfrietBase
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# String-to-Tree Embedding of `k`-Pebble Transducers and Corollary of Section 5

This module embeds stack-based `k`-pebble string transducers (`PebbleTransducer`) into `k`-pebble
tree transducers (`PebbleTreeTransducer`) acting on unary string trees (`stringRankedAlphabet`),
establishing `Pebble k ⊆ SO(MTT^k)` for every `k ≥ 1` via Theorem `thm:pebble-to-macro`
(`pebble_tree_to_mtt`). Combining this with Theorem `thm:engelfrieteries` yields the immediate
corollary stated in `main.tex:945-946`: for every `k ≥ 1`, the 2D FO interpretation `Ψ^{k-1}(I_0)`
satisfies `f_k ∉ Pebble k` and `Image(f_k) ≠ Image(h)` for every `h ∈ Pebble k`.

## Main results

* `Papers.arxiv_2301_09234.pebbleTransducer_to_pebbleTree`: every total `k`-pebble string
  transducer induces a `k`-pebble tree transducer on unary string trees computing
  `stringToTree ∘ f ∘ treeToString`.
* `Papers.arxiv_2301_09234.pebble_subset_so_mttPow`: for every `k ≥ 1`, if `f ∈ Pebble k` then
  `IsSOMTTPow k (f ∘ treeToString)` (and hence `Set.range f ∈ ImageSOMTTPow k Δ`).
* `Papers.arxiv_2301_09234.iterInterp_not_mem_pebble` and
  `Papers.arxiv_2301_09234.engelfrieteries_not_mem_pebble`: Section 5 corollary
  (`main.tex:945-946`): for every `k ≥ 1`, `f_k := (iterInterp (k - 1)).eval` is outside
  `Pebble k` and its output language differs from `Set.range h` for every `h ∈ Pebble k`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Unary string-tree equations and position correspondence -/

private theorem stringToTree_nil {Ω : Type} [Fintype Ω] [DecidableEq Ω] :
    stringToTree ([] : List Ω) = .node none Fin.elim0 := by
  have h : treeToString (RankedTree.node (Γ := stringRankedAlphabet Ω) none Fin.elim0) = [] :=
    treeToString_node_none Fin.elim0
  rw [← h, stringToTree_treeToString]

private theorem stringToTree_cons {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : Ω) (w : List Ω) :
    stringToTree (c :: w) = .node (some c) (fun _ => stringToTree w) := by
  have h : treeToString
      (RankedTree.node (Γ := stringRankedAlphabet Ω) (some c) (fun _ => stringToTree w)) =
      c :: w :=
    (treeToString_node_some c (fun _ => stringToTree w)).trans
      (congrArg (c :: ·) (treeToString_stringToTree w))
  rw [← h, stringToTree_treeToString]

private noncomputable def strTreePos {Γ : Type} [Fintype Γ] [DecidableEq Γ] :
    (w : List Γ) → Fin (w.length + 1) → TreePos (stringToTree w)
  | [], _ => .root
  | _, ⟨0, _⟩ => .root
  | c :: w, ⟨i + 1, hi⟩ =>
    (stringToTree_cons c w).symm ▸
      @TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
        ⟨0, Nat.zero_lt_one⟩ (strTreePos w ⟨i, by simp at hi; omega⟩)

private theorem strTreePos_zero {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    strTreePos w ⟨0, Nat.zero_lt_succ _⟩ = .root := by
  cases w <;> rfl

private theorem strTreePos_symAt_lt {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    ∀ (i : Fin (w.length + 1)) (h : i.1 < w.length), (strTreePos w i).symAt = some w[i.1] := by
  induction w with
  | nil => intro i h; simp at h
  | cons c w ih =>
    intro i h
    rcases i with ⟨_ | i, hi⟩
    · have hsub : (TreePos.root (t := stringToTree (c :: w))).subtreeAt =
          .node (some c) (fun _ => stringToTree w) := stringToTree_cons c w
      exact symAt_of_subtreeAt_eq .root hsub
    · dsimp only [strTreePos]
      rw [cast_treePos_symAt]
      exact ih ⟨i, by simp at hi; omega⟩ (by simp at h; omega)

private theorem strTreePos_symAt_last {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    ∀ (i : Fin (w.length + 1)), i.1 = w.length → (strTreePos w i).symAt = none := by
  induction w with
  | nil =>
    intro i _
    have hsub : (TreePos.root (t := stringToTree ([] : List Γ))).subtreeAt =
        .node none Fin.elim0 := stringToTree_nil
    exact symAt_of_subtreeAt_eq .root hsub
  | cons c w ih =>
    intro i h
    rcases i with ⟨_ | i, hi⟩
    · simp at h
    · dsimp only [strTreePos]
      rw [cast_treePos_symAt]
      exact ih ⟨i, by simp at hi; omega⟩ (by simp at h; omega)

private theorem strTreePos_parentInfo_none_iff {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (w : List Γ) (i : Fin (w.length + 1)) :
    (strTreePos w i).parentInfo = none ↔ i.1 = 0 := by
  cases w with
  | nil =>
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
    exact ⟨fun _ => hi0, fun _ => rfl⟩
  | cons c w =>
    rcases i with ⟨_ | i, hi⟩
    · simp [strTreePos, TreePos.parentInfo_root]
    · dsimp only [strTreePos]
      rw [cast_treePos_parentInfo, TreePos.parentInfo_child (Γ := stringRankedAlphabet Γ)
        (s := some c) (ch := fun _ => stringToTree w) (i := ⟨0, Nat.zero_lt_one⟩)]
      simp only [Nat.add_one_ne_zero, iff_false]
      cases (strTreePos w ⟨i, by simp at hi; omega⟩).parentInfo <;> simp

private theorem strTreePos_moveDown {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    ∀ (i : Fin (w.length + 1)) (h : i.1 < w.length),
      (strTreePos w i).moveDown ⟨0, by rw [strTreePos_symAt_lt w i h]; exact Nat.zero_lt_one⟩ =
        strTreePos w ⟨i.1 + 1, by omega⟩ := by
  induction w with
  | nil => intro i h; simp at h
  | cons c w ih =>
    intro i h
    rcases i with ⟨_ | i, hi⟩
    · have hsub : (TreePos.root (t := stringToTree (c :: w))).subtreeAt =
          .node (some c) (fun _ => stringToTree w) := stringToTree_cons c w
      have hsym := symAt_of_subtreeAt_eq .root hsub
      have hmd := moveDown_of_subtreeAt_eq .root hsub ⟨0, Nat.zero_lt_one⟩ hsym
      dsimp only [strTreePos]
      have h0 : strTreePos w ⟨0, Nat.zero_lt_succ _⟩ = .root := strTreePos_zero w
      exact hmd.trans (congrArg (fun q => (stringToTree_cons c w).symm ▸
        @TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
          ⟨0, Nat.zero_lt_one⟩ q) h0.symm)
    · dsimp only [strTreePos]
      let p0 := @TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
        ⟨0, Nat.zero_lt_one⟩ (strTreePos w ⟨i, by simp at hi; omega⟩)
      have hsym : ((stringToTree_cons c w).symm ▸ p0 :
          TreePos (stringToTree (c :: w))).symAt = p0.symAt := cast_treePos_symAt _ _
      have hi_lt : i < w.length := by simp at h; omega
      have hsub := ih ⟨i, by simp at hi; omega⟩ hi_lt
      let j0 : Fin ((stringRankedAlphabet Γ).rank p0.symAt) :=
        ⟨0, by
          change 0 < (stringRankedAlphabet Γ).rank (strTreePos w ⟨i, by simp at hi; omega⟩).symAt
          rw [strTreePos_symAt_lt w ⟨i, by simp at hi; omega⟩ hi_lt]; exact Nat.zero_lt_one⟩
      have hcm := cast_treePos_moveDown (stringToTree_cons c w).symm p0 j0 hsym
      have hmd_eq : p0.moveDown j0 =
          @TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
            ⟨0, Nat.zero_lt_one⟩ (strTreePos w ⟨i + 1, by simp at hi; omega⟩) := by
        dsimp only [p0]
        exact (TreePos.moveDown_child _ _ _).trans
          (congrArg (TreePos.child ⟨0, Nat.zero_lt_one⟩) hsub)
      exact (moveDown_congr rfl _ _ rfl).trans (hcm.trans
        (congrArg (fun x => (stringToTree_cons c w).symm ▸ x) hmd_eq))

private theorem strTreePos_moveUp_pos {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    ∀ (i : Fin (w.length + 1)), 0 < i.1 →
      (strTreePos w i).moveUp = some (strTreePos w ⟨i.1 - 1, by omega⟩) := by
  induction w with
  | nil => intro i h; have := Nat.lt_one_iff.mp i.2; omega
  | cons c w ih =>
    intro i h
    rcases i with ⟨_ | i, hi⟩
    · simp at h
    · cases i with
      | zero =>
        dsimp only [strTreePos]
        rw [strTreePos_zero]
        have h1 : (@TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
            ⟨0, Nat.zero_lt_one⟩ .root).moveUp = some .root := rfl
        have h2 := cast_treePos_moveUp (stringToTree_cons c w).symm h1
        rwa [cast_treePos_root] at h2
      | succ i =>
        dsimp only [strTreePos]
        have h1 : (@TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
            ⟨0, Nat.zero_lt_one⟩ (strTreePos w ⟨i + 1, by simp at hi; omega⟩)).moveUp =
            some (@TreePos.child (stringRankedAlphabet Γ) (some c) (fun _ => stringToTree w)
              ⟨0, Nat.zero_lt_one⟩ (strTreePos w ⟨i, by simp at hi; omega⟩)) := by
          rw [TreePos.moveUp_child (Γ := stringRankedAlphabet Γ) (s := some c)
            (ch := fun _ => stringToTree w) (i := ⟨0, Nat.zero_lt_one⟩)]
          rw [ih ⟨i + 1, by simp at hi; omega⟩ (Nat.succ_pos i)]
          rfl
        exact cast_treePos_moveUp (stringToTree_cons c w).symm h1

private theorem strTreePos_injective {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    Function.Injective (strTreePos w) := by
  induction w with
  | nil => intro i j _; exact Fin.ext ((Nat.lt_one_iff.mp i.2).trans (Nat.lt_one_iff.mp j.2).symm)
  | cons c w ih =>
    intro i j heq
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
    · rfl
    · have hpi := congrArg TreePos.parentInfo heq
      have h0 : (strTreePos (c :: w) ⟨0, hi⟩).parentInfo = none :=
        (strTreePos_parentInfo_none_iff _ _).2 rfl
      have h1 : (strTreePos (c :: w) ⟨j + 1, hj⟩).parentInfo ≠ none := by
        intro hn; rw [strTreePos_parentInfo_none_iff] at hn; exact Nat.succ_ne_zero j hn
      exact absurd (h0.symm.trans hpi).symm h1
    · have hpi := congrArg TreePos.parentInfo heq
      have h0 : (strTreePos (c :: w) ⟨0, hj⟩).parentInfo = none :=
        (strTreePos_parentInfo_none_iff _ _).2 rfl
      have h1 : (strTreePos (c :: w) ⟨i + 1, hi⟩).parentInfo ≠ none := by
        intro hn; rw [strTreePos_parentInfo_none_iff] at hn; exact Nat.succ_ne_zero i hn
      exact absurd (hpi.trans h0) h1
    · dsimp only [strTreePos] at heq
      have hc := cast_treePos_eq (stringToTree_cons c w).symm heq
      injection hc with _ _ _ h'
      have hval := congrArg Fin.val (ih h')
      dsimp only at hval
      exact Fin.ext (congrArg Nat.succ hval)

private noncomputable def tapeToTreePos {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ)
    (p : Fin (w.length + 2)) : TreePos (stringToTree w) :=
  if p.1 = 0 then .root else strTreePos w ⟨p.1 - 1, by omega⟩

private def isLeftEnd {n : ℕ} (p : Fin (n + 2)) : Bool := decide (p.1 = 0)

private def stkLeftMask (k : ℕ) {n : ℕ} (stk : List (Fin (n + 2))) : Fin k → Bool :=
  fun r =>
    match stk.reverse[r.1]? with
    | none => false
    | some p => isLeftEnd p

private def reconCoincMask {k : ℕ} (atLeft : Bool) (leftMask tMask : Fin k → Bool) :
    Fin k → Bool :=
  fun r => if atLeft then leftMask r else (!leftMask r) && tMask r

private theorem stkLeftMask_append_singleton (k : ℕ) {n : ℕ} (stk : List (Fin (n + 2)))
    (p0 : Fin (n + 2)) :
    stkLeftMask (k + 1) (stk ++ [p0]) = Fin.cons (isLeftEnd p0) (stkLeftMask k stk) := by
  funext r
  refine Fin.cases ?_ ?_ r
  · simp [stkLeftMask]
  · intro j; simp [stkLeftMask]

private theorem reconCoincMask_eq {Γ : Type} [Fintype Γ] [DecidableEq Γ] (w : List Γ) :
    ∀ (k : ℕ) (stk : List (Fin (w.length + 2))) (pos : Fin (w.length + 2)),
      reconCoincMask (isLeftEnd pos) (stkLeftMask k stk)
        (treeCoincMask k (stk.map (tapeToTreePos w)) (tapeToTreePos w pos)) =
        coincMask k stk pos := by
  intro k
  induction k with
  | zero => intro stk pos; funext r; exact Fin.elim0 r
  | succ k ih =>
    intro stk pos
    refine List.reverseRecOn stk ?_ ?_
    · funext r
      rw [List.map_nil, treeCoincMask_nil]
      simp [reconCoincMask, stkLeftMask, coincMask_eq]
    · intro stk' p0 _
      rw [List.map_append, List.map_singleton, treeCoincMask_append_singleton,
        coincMask_append_singleton, stkLeftMask_append_singleton]
      funext r
      refine Fin.cases ?_ ?_ r
      · simp only [reconCoincMask, Fin.cons_zero, isLeftEnd]
        by_cases hpos : pos.1 = 0
        · simp only [hpos, decide_true, ↓reduceIte, decide_eq_decide]
          have hp0 : pos = 0 := Fin.ext hpos
          rw [hp0]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hp : p0.1 = 0
          · have hne : p0 ≠ pos := fun h => hpos (h ▸ hp)
            simp [hp, hne]
          · simp only [hp, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide,
              tapeToTreePos, hpos, ↓reduceIte]
            exact ⟨fun heq => by
              have hidx := strTreePos_injective w heq
              exact Fin.ext (by simp only [Fin.mk.injEq] at hidx; omega),
              fun heq => by subst heq; rfl⟩
      · intro j
        have hstep := congrFun (ih stk' pos) j
        simpa [reconCoincMask] using hstep

private theorem stkLeftMask_cons {k n : ℕ} (stk : List (Fin (n + 2))) (p : Fin (n + 2))
    (hlt : stk.length < k) :
    stkLeftMask k (p :: stk) =
      Function.update (stkLeftMask k stk) ⟨stk.length, hlt⟩ (isLeftEnd p) := by
  funext r
  simp only [stkLeftMask, List.reverse_cons, Function.update]
  by_cases hr : r = ⟨stk.length, hlt⟩
  · subst hr; simp
  · have hne : r.1 ≠ stk.length := fun h => hr (Fin.ext h)
    simp only [hr, ↓reduceDIte]
    by_cases hlt' : r.1 < stk.length
    · rw [List.getElem?_append_left (by simp [hlt'])]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem stkLeftMask_pop {k n : ℕ} (p : Fin (n + 2)) (rest : List (Fin (n + 2)))
    (hlt : rest.length < k) :
    stkLeftMask k rest = Function.update (stkLeftMask k (p :: rest)) ⟨rest.length, hlt⟩ false := by
  funext r
  rw [stkLeftMask_cons rest p hlt]
  simp only [Function.update]
  by_cases hr : r = ⟨rest.length, hlt⟩
  · subst hr
    simp only [↓reduceDIte, stkLeftMask]
    rw [List.getElem?_eq_none (by simp)]
  · simp [hr]

private theorem stkLeftMask_cons_top {k n : ℕ} (p : Fin (n + 2)) (rest : List (Fin (n + 2)))
    (hlt : rest.length < k) :
    stkLeftMask k (p :: rest) ⟨rest.length, hlt⟩ = isLeftEnd p := by
  rw [stkLeftMask_cons rest p hlt]; simp

/-! ## `PebbleTransducer` to `PebbleTreeTransducer` construction -/

private noncomputable def maxOutLen {Q Γ Δ : Type} [Fintype Q] [Fintype Γ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) : ℕ :=
  (Finset.univ : Finset (Fin k × Q × Γ × (Fin k → Bool))).sup fun x =>
    match M.deltaSym x.1 x.2.1 x.2.2.1 x.2.2.2 with
    | .move _ _ out => out.length
    | _ => 0

private theorem out_length_le_maxOutLen {Q Γ Δ : Type} [Fintype Q] [Fintype Γ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) (d : Fin k) (q : Q) (a : Γ) (mask : Fin k → Bool)
    {q' : Q} {dir : Move} {out : List Δ} (h : M.deltaSym d q a mask = .move q' dir out) :
    out.length ≤ maxOutLen M := by
  have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin k × Q × Γ × (Fin k → Bool))))
    (f := fun x => match M.deltaSym x.1 x.2.1 x.2.2.1 x.2.2.2 with
      | .move _ _ out => out.length
      | _ => 0)
    (Finset.mem_univ (d, q, a, mask))
  dsimp only [maxOutLen]
  rw [h] at hle
  exact hle

private inductive StrPebbleTreeQ (Q Γ : Type) (k B : ℕ) : Type
  | run (q : Q) (atLeft : Bool) (leftMask : Fin k → Bool)
  | goRoot (callee : Q) (leftMask : Fin k → Bool)
  | emit (d : Fin k) (q : Q) (a : Γ) (mask : Fin k → Bool) (idx : Fin (B + 1))
      (leftMask : Fin k → Bool)
  deriving DecidableEq

private noncomputable instance instFintypeStrPebbleTreeQ (Q Γ : Type) [Fintype Q] [Fintype Γ]
    (k B : ℕ) : Fintype (StrPebbleTreeQ Q Γ k B) :=
  Fintype.ofEquiv
    ((Q × Bool × (Fin k → Bool)) ⊕ (Q × (Fin k → Bool)) ⊕
      (Fin k × Q × Γ × (Fin k → Bool) × Fin (B + 1) × (Fin k → Bool)))
    { toFun
        | .inl (q, b, lm) => .run q b lm
        | .inr (.inl (q, lm)) => .goRoot q lm
        | .inr (.inr (d, q, a, m, i, lm)) => .emit d q a m i lm
      invFun
        | .run q b lm => .inl (q, b, lm)
        | .goRoot q lm => .inr (.inl (q, lm))
        | .emit d q a m i lm => .inr (.inr (d, q, a, m, i, lm))
      left_inv := fun x => by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _, _⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private noncomputable abbrev strToTreeTransducer {Q Γ Δ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Fintype Δ] [DecidableEq Δ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) :
    PebbleTreeTransducer (stringRankedAlphabet Γ) (stringRankedAlphabet Δ) k where
  Q := StrPebbleTreeQ Q Γ k (maxOutLen M)
  q₀ := .run M.start true (fun _ => false)
  delta d st sym pInfo tMask :=
    match st with
    | .goRoot callee leftMask =>
      match pInfo with
      | none => .stay (.run callee true leftMask)
      | some _ => .up (.goRoot callee leftMask)
    | .emit d0 q0 a0 mask0 idx leftMask =>
      match hds : M.deltaSym d0 q0 a0 mask0 with
      | .move q' dir out =>
        if hlt : idx.1 < out.length then
          have hle := out_length_le_maxOutLen M d0 q0 a0 mask0 hds
          .output (some out[idx.1]) (fun _ => .emit d0 q0 a0 mask0 ⟨idx.1 + 1, by omega⟩ leftMask)
        else
          match dir with
          | .stay => .stay (.run q' false leftMask)
          | .left =>
            match pInfo with
            | none => .stay (.run q' true leftMask)
            | some _ => .up (.run q' false leftMask)
          | .right =>
            match sym with
            | some _ => .down (.run q' false leftMask) ⟨0, Nat.zero_lt_one⟩
            | none => .output none Fin.elim0
      | _ => .output none Fin.elim0
    | .run q atLeft leftMask =>
      let mask := reconCoincMask atLeft leftMask tMask
      if atLeft then
        match M.deltaLeft d q mask with
        | .halt => .output none Fin.elim0
        | .move q' dir =>
          match dir with
          | .left => .output none Fin.elim0
          | .stay => .stay (.run q' true leftMask)
          | .right => .stay (.run q' false leftMask)
        | .push callee =>
          if hpush : d.1 + 1 < k then
            .drop (.run callee true (Function.update leftMask d true))
          else .output none Fin.elim0
        | .pop ret =>
          if h0 : 0 < d.1 then
            let prev : Fin k := ⟨d.1 - 1, by omega⟩
            .lift (.run ret (leftMask prev) (Function.update leftMask prev false))
          else .output none Fin.elim0
      else
        match sym with
        | some a =>
          match M.deltaSym d q a mask with
          | .halt => .output none Fin.elim0
          | .move _ _ _ => .stay (.emit d q a mask ⟨0, Nat.zero_lt_succ _⟩ leftMask)
          | .push callee =>
            if hpush : d.1 + 1 < k then
              .drop (.goRoot callee (Function.update leftMask d false))
            else .output none Fin.elim0
          | .pop ret =>
            if h0 : 0 < d.1 then
              let prev : Fin k := ⟨d.1 - 1, by omega⟩
              .lift (.run ret (leftMask prev) (Function.update leftMask prev false))
            else .output none Fin.elim0
        | none =>
          match M.deltaRight d q mask with
          | .halt => .output none Fin.elim0
          | .move q' dir =>
            match dir with
            | .right => .output none Fin.elim0
            | .stay => .stay (.run q' false leftMask)
            | .left =>
              match pInfo with
              | none => .stay (.run q' true leftMask)
              | some _ => .up (.run q' false leftMask)
          | .push callee =>
            if hpush : d.1 + 1 < k then
              .drop (.goRoot callee (Function.update leftMask d false))
            else .output none Fin.elim0
          | .pop ret =>
            if h0 : 0 < d.1 then
              let prev : Fin k := ⟨d.1 - 1, by omega⟩
              .lift (.run ret (leftMask prev) (Function.update leftMask prev false))
            else .output none Fin.elim0

private theorem strToTreeTransducer_goRoot {Q Γ Δ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Fintype Δ] [DecidableEq Δ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (stk : List (TreePos (stringToTree w)))
    (hstk : stk.length < k) (callee : Q) (leftMask : Fin k → Bool)
    (out : RankedTree (stringRankedAlphabet Δ)) (m : ℕ)
    (hroot : (strToTreeTransducer M).Deriv (stringToTree w) stk .root
      (.run callee true leftMask) out m) :
    ∀ (i : Fin (w.length + 1)),
      ∃ m', (strToTreeTransducer M).Deriv (stringToTree w) stk (strTreePos w i)
        (.goRoot callee leftMask) out m' := by
  intro i
  rcases i with ⟨idx, hidx⟩
  induction idx with
  | zero =>
    rw [strTreePos_zero]
    exact ⟨m + 1, .stay hstk (by rfl) hroot⟩
  | succ j ih =>
    rcases ih (by omega) with ⟨m', hm'⟩
    have hpi : (strTreePos w ⟨j + 1, hidx⟩).parentInfo ≠ none := by
      intro hn; rw [strTreePos_parentInfo_none_iff] at hn; exact Nat.succ_ne_zero j hn
    cases hpeq : (strTreePos w ⟨j + 1, hidx⟩).parentInfo with
    | none => exact absurd hpeq hpi
    | some pi =>
      have hact : (strToTreeTransducer M).delta ⟨stk.length, hstk⟩ (.goRoot callee leftMask)
          (strTreePos w ⟨j + 1, hidx⟩).symAt (strTreePos w ⟨j + 1, hidx⟩).parentInfo
          (treeCoincMask k stk (strTreePos w ⟨j + 1, hidx⟩)) = .up (.goRoot callee leftMask) := by
        dsimp only [strToTreeTransducer]; rw [hpeq]
      have hup : (strTreePos w ⟨j + 1, hidx⟩).moveUp = some (strTreePos w ⟨j, by omega⟩) :=
        strTreePos_moveUp_pos w ⟨j + 1, hidx⟩ (Nat.succ_pos j)
      exact ⟨m' + 1, .up hstk hact hup hm'⟩

private theorem strToTreeTransducer_emit {Q Γ Δ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Fintype Δ] [DecidableEq Δ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) (w : List Γ) (stk : List (TreePos (stringToTree w)))
    (hstk : stk.length < k) (j : Fin w.length)
    (d0 : Fin k) (q0 : Q) (mask0 : Fin k → Bool) (q' : Q) (dir : Move) (out : List Δ)
    (hds : M.deltaSym d0 q0 w[j] mask0 = .move q' dir out)
    (leftMask : Fin k → Bool) (restOut : List Δ)
    (hfin : ∃ m, (strToTreeTransducer M).Deriv (stringToTree w) stk
      (strTreePos w ⟨j.1, by omega⟩)
      (.emit d0 q0 w[j] mask0 ⟨out.length, by
        have := out_length_le_maxOutLen M d0 q0 w[j] mask0 hds; omega⟩ leftMask)
      (stringToTree restOut) m) :
    ∀ (r : ℕ) (hr : r ≤ out.length),
      ∃ m', (strToTreeTransducer M).Deriv (stringToTree w) stk
        (strTreePos w ⟨j.1, by omega⟩)
        (.emit d0 q0 w[j] mask0 ⟨out.length - r, by
          have := out_length_le_maxOutLen M d0 q0 w[j] mask0 hds; omega⟩ leftMask)
        (stringToTree (out.drop (out.length - r) ++ restOut)) m' := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa [List.drop_length] using hfin
  | succ r ih =>
    intro hr
    rcases ih (by omega) with ⟨m', hm'⟩
    have hlt : out.length - (r + 1) < out.length := by omega
    have hidx_eq : out.length - (r + 1) + 1 = out.length - r := by omega
    have hle := out_length_le_maxOutLen M d0 q0 w[j] mask0 hds
    have hact : (strToTreeTransducer M).delta ⟨stk.length, hstk⟩
        (.emit d0 q0 w[j] mask0 ⟨out.length - (r + 1), by omega⟩ leftMask)
        (strTreePos w ⟨j.1, by omega⟩).symAt (strTreePos w ⟨j.1, by omega⟩).parentInfo
        (treeCoincMask k stk (strTreePos w ⟨j.1, by omega⟩)) =
        .output (some out[out.length - (r + 1)])
          (fun _ => .emit d0 q0 w[j] mask0 ⟨out.length - r, by omega⟩ leftMask) := by
      dsimp only [strToTreeTransducer]
      split
      next q1 dir1 out1 h1 =>
        rw [hds] at h1; cases h1
        simp only [hlt, ↓reduceDIte]
        congr 1; funext _; simp only [hidx_eq]
      next h1 => exact absurd hds (h1 q' dir out)
    have htree : stringToTree (out.drop (out.length - (r + 1)) ++ restOut) =
        .node (some out[out.length - (r + 1)])
          (fun _ => stringToTree (out.drop (out.length - r) ++ restOut)) := by
      rw [List.drop_eq_getElem_cons hlt, hidx_eq, List.cons_append, stringToTree_cons]
    rw [htree]
    exact ⟨1 + Finset.univ.sup (fun _ : Fin 1 => m'),
      .output hstk hact (fun _ => hm')⟩

private theorem strToTreeTransducer_sim {Q Γ Δ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Fintype Δ] [DecidableEq Δ] {k : ℕ}
    (M : PebbleTransducer Q Γ Δ k) (w : List Γ) :
    ∀ (n : ℕ) (c : PebbleCfg Q w.length), c.stk.length < k → ∀ (qf : Q) (out : List Δ),
      M.runAux w n c = some (qf, out) →
      ∃ m, (strToTreeTransducer M).Deriv (stringToTree w)
        (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)
        (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk)) (stringToTree out) m := by
  let P := strToTreeTransducer M
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [PebbleTransducer.runAux_zero] at h
  | succ n ih =>
    intro c hstk qf out hrun
    have hstkP : (c.stk.map (tapeToTreePos w)).length < k := by simp [hstk]
    have hfinD : (⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩ : Fin k) =
        ⟨c.stk.length, hstk⟩ := Fin.ext (List.length_map _)
    have hmask : reconCoincMask (isLeftEnd c.pos) (stkLeftMask k c.stk)
        (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
        coincMask k c.stk c.pos :=
      reconCoincMask_eq w k c.stk c.pos
    have hhalt : ∀ (hact : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
        (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk))
        (tapeToTreePos w c.pos).symAt (tapeToTreePos w c.pos).parentInfo
        (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
        .output none Fin.elim0),
        M.step w c = none →
        ∃ m, P.Deriv (stringToTree w) (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)
          (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk)) (stringToTree out) m := by
      intro hact hstep
      rw [PebbleTransducer.runAux_succ, hstep] at hrun
      injection hrun with hpair; injection hpair with _ hout; subst hout
      rw [stringToTree_nil]
      exact ⟨1 + Finset.univ.sup Fin.elim0,
        .output hstkP hact (fun i => Fin.elim0 i)⟩
    have hpop : ∀ (ret : Q)
        (hact : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
          (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk))
          (tapeToTreePos w c.pos).symAt (tapeToTreePos w c.pos).parentInfo
          (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
          if h0 : 0 < c.stk.length then
            .lift (.run ret (stkLeftMask k c.stk ⟨c.stk.length - 1, by omega⟩)
              (Function.update (stkLeftMask k c.stk) ⟨c.stk.length - 1, by omega⟩ false))
          else .output none Fin.elim0),
        M.step w c = (match c.stk with
          | [] => none
          | p_top :: rest => some (⟨ret, rest, p_top⟩, [])) →
        ∃ m, P.Deriv (stringToTree w) (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)
          (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk)) (stringToTree out) m := by
      intro ret hact hstep
      rcases c with ⟨st, stk, pos⟩
      cases stk with
      | nil =>
        simp only [List.length_nil, lt_self_iff_false, ↓reduceDIte] at hact
        exact hhalt hact hstep
      | cons pTop rest =>
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hact
        rw [PebbleTransducer.runAux_succ, hstep] at hrun
        simp only [Option.map_eq_some_iff, List.nil_append] at hrun
        rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
        injection hpair with _ hout; subst hout
        have hrest_lt : rest.length < k := by simp at hstk; omega
        rcases ih ⟨ret, rest, pTop⟩ hrest_lt qf' out' hrun' with ⟨m, hm⟩
        rw [stkLeftMask_cons_top pTop rest hrest_lt, ← stkLeftMask_pop pTop rest hrest_lt] at hact
        exact ⟨m + 1, .lift hstkP hact hm⟩
    by_cases h0 : c.pos.1 = 0
    · have hleft : isLeftEnd c.pos = true := by simp [isLeftEnd, h0]
      have htreePos : tapeToTreePos w c.pos = .root := by simp [tapeToTreePos, h0]
      have hstep_eq : M.step w c =
          match M.deltaLeft ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
          | .halt => none
          | .move q' dir => (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
          | .push callee =>
            if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
          | .pop ret =>
            match c.stk with | [] => none | pTop :: rest => some (⟨ret, rest, pTop⟩, []) := by
        rw [PebbleTransducer.step_eq]; simp only [hstk, h0, ↓reduceDIte]
        cases M.deltaLeft ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) <;> rfl
      have hdelta_eq : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
          (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk))
          (tapeToTreePos w c.pos).symAt (tapeToTreePos w c.pos).parentInfo
          (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
          match M.deltaLeft ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
          | .halt => .output none Fin.elim0
          | .move q' dir =>
            match dir with
            | .left => .output none Fin.elim0
            | .stay => .stay (.run q' true (stkLeftMask k c.stk))
            | .right => .stay (.run q' false (stkLeftMask k c.stk))
          | .push callee =>
            if c.stk.length + 1 < k then
              .drop (.run callee true
                (Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ true))
            else .output none Fin.elim0
          | .pop ret =>
            if hpos : 0 < c.stk.length then
              .lift (.run ret (stkLeftMask k c.stk ⟨c.stk.length - 1, by omega⟩)
                (Function.update (stkLeftMask k c.stk) ⟨c.stk.length - 1, by omega⟩ false))
            else .output none Fin.elim0 := by
        rw [hfinD]
        dsimp only [P, strToTreeTransducer]
        rw [hmask, hleft]; simp
      cases hdl : M.deltaLeft ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
      | halt =>
        rw [hdl] at hstep_eq hdelta_eq; exact hhalt hdelta_eq hstep_eq
      | pop ret =>
        rw [hdl] at hstep_eq hdelta_eq; exact hpop ret hdelta_eq hstep_eq
      | push callee =>
        rw [hdl] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
        by_cases hpush : c.stk.length + 1 < k
        · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
          rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
          simp only [Option.map_eq_some_iff, List.nil_append] at hrun
          rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
          injection hpair with _ hout; subst hout
          rcases ih ⟨callee, c.pos :: c.stk, 0⟩ (by simp [hpush]) qf' out' hrun' with ⟨m, hm⟩
          have h0pos : tapeToTreePos w (0 : Fin (w.length + 2)) = tapeToTreePos w c.pos := by
            rw [htreePos]; simp [tapeToTreePos]
          have hlm : stkLeftMask k (c.pos :: c.stk) =
              Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ true := by
            rw [stkLeftMask_cons c.stk c.pos hstk, hleft]
          have hl0 : isLeftEnd (0 : Fin (w.length + 2)) = true := rfl
          rw [h0pos, hlm, hl0] at hm
          exact ⟨m + 1, .drop hstkP (by simp [hpush]) hdelta_eq hm⟩
        · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
          exact hhalt hdelta_eq hstep_eq
      | move q' dir =>
        rw [hdl] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
        cases dir with
        | left =>
          have hmv : movePos c.pos .left = none := by simp [movePos_eq, h0]
          rw [hmv] at hstep_eq; exact hhalt hdelta_eq hstep_eq
        | stay =>
          have hmv : movePos c.pos .stay = some c.pos := rfl
          rw [hmv] at hstep_eq; simp only [Option.map_some] at hstep_eq
          rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
          simp only [Option.map_eq_some_iff, List.nil_append] at hrun
          rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
          injection hpair with _ hout; subst hout
          rcases ih ⟨q', c.stk, c.pos⟩ hstk qf' out' hrun' with ⟨m, hm⟩
          rw [hleft] at hm
          exact ⟨m + 1, .stay hstkP hdelta_eq hm⟩
        | right =>
          have hmv : movePos c.pos .right = some ⟨1, by omega⟩ := by
            simp [movePos_eq, h0]
          rw [hmv] at hstep_eq; simp only [Option.map_some] at hstep_eq
          rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
          simp only [Option.map_eq_some_iff, List.nil_append] at hrun
          rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
          injection hpair with _ hout; subst hout
          rcases ih ⟨q', c.stk, ⟨1, by omega⟩⟩ hstk qf' out' hrun' with ⟨m, hm⟩
          have htp1 : tapeToTreePos w ⟨1, by omega⟩ = tapeToTreePos w c.pos := by
            rw [htreePos]; dsimp only [tapeToTreePos]
            simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
            exact strTreePos_zero w
          have hne1 : isLeftEnd (⟨1, by omega⟩ : Fin (w.length + 2)) = false := by
            simp [isLeftEnd]
          rw [htp1, hne1] at hm
          exact ⟨m + 1, .stay hstkP hdelta_eq hm⟩
    · have hnotLeft : isLeftEnd c.pos = false := by simp [isLeftEnd, h0]
      have htreePos : tapeToTreePos w c.pos = strTreePos w ⟨c.pos.1 - 1, by omega⟩ := by
        simp [tapeToTreePos, h0]
      by_cases hle : c.pos.1 ≤ w.length
      · let j : Fin w.length := ⟨c.pos.1 - 1, by omega⟩
        have hsym : (tapeToTreePos w c.pos).symAt = some w[j] := by
          rw [htreePos]; exact strTreePos_symAt_lt w ⟨c.pos.1 - 1, by omega⟩ (by dsimp only; omega)
        have hstep_eq : M.step w c =
            match M.deltaSym ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos) with
            | .halt => none
            | .move q' dir out1 => (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, out1)
            | .push callee =>
              if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
            | .pop ret =>
              match c.stk with | [] => none | pTop :: rest => some (⟨ret, rest, pTop⟩, []) := by
          rw [PebbleTransducer.step_eq]; simp only [hstk, h0, hle, ↓reduceDIte]
          cases M.deltaSym ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos) <;> rfl
        have hdelta_eq : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
            (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk))
            (tapeToTreePos w c.pos).symAt (tapeToTreePos w c.pos).parentInfo
            (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
            match M.deltaSym ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos) with
            | .halt => .output none Fin.elim0
            | .move _ _ _ =>
              .stay (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                ⟨0, Nat.zero_lt_succ _⟩ (stkLeftMask k c.stk))
            | .push callee =>
              if c.stk.length + 1 < k then
                .drop (.goRoot callee
                  (Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ false))
              else .output none Fin.elim0
            | .pop ret =>
              if hpos : 0 < c.stk.length then
                .lift (.run ret (stkLeftMask k c.stk ⟨c.stk.length - 1, by omega⟩)
                  (Function.update (stkLeftMask k c.stk) ⟨c.stk.length - 1, by omega⟩ false))
              else .output none Fin.elim0 := by
          rw [hfinD]
          dsimp only [P, strToTreeTransducer]
          rw [hmask, hnotLeft]
          generalize hs : (tapeToTreePos w c.pos).symAt = s0 at hsym ⊢
          subst hsym; simp
        cases hds : M.deltaSym ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos) with
        | halt => rw [hds] at hstep_eq hdelta_eq; exact hhalt hdelta_eq hstep_eq
        | pop ret => rw [hds] at hstep_eq hdelta_eq; exact hpop ret hdelta_eq hstep_eq
        | push callee =>
          rw [hds] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
          by_cases hpush : c.stk.length + 1 < k
          · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
            rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
            simp only [Option.map_eq_some_iff, List.nil_append] at hrun
            rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
            injection hpair with _ hout; subst hout
            rcases ih ⟨callee, c.pos :: c.stk, 0⟩ (by simp [hpush]) qf' out' hrun' with ⟨m, hm⟩
            have h0pos : tapeToTreePos w (0 : Fin (w.length + 2)) = .root := by
              simp [tapeToTreePos]
            have hlm : stkLeftMask k (c.pos :: c.stk) =
                Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ false := by
              rw [stkLeftMask_cons c.stk c.pos hstk, hnotLeft]
            have hl0 : isLeftEnd (0 : Fin (w.length + 2)) = true := rfl
            rw [h0pos, hlm, hl0] at hm
            rcases strToTreeTransducer_goRoot M w
              (tapeToTreePos w c.pos :: c.stk.map (tapeToTreePos w))
              (by simp [hpush]) callee _ (stringToTree out') m hm
              ⟨c.pos.1 - 1, by omega⟩ with ⟨m', hm'⟩
            rw [← htreePos] at hm'
            exact ⟨m' + 1, .drop hstkP (by simp [hpush]) hdelta_eq hm'⟩
          · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
            exact hhalt hdelta_eq hstep_eq
        | move q' dir out1 =>
          rw [hds] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
          have hpos_step : ∃ p' : Fin (w.length + 2), movePos c.pos dir = some p' := by
            cases dir with
            | stay => exact ⟨c.pos, rfl⟩
            | left => exact ⟨⟨c.pos.1 - 1, by omega⟩, by simp [movePos_eq, Nat.pos_of_ne_zero h0]⟩
            | right => exact ⟨⟨c.pos.1 + 1, by omega⟩, by simp [movePos_eq]; omega⟩
          rcases hpos_step with ⟨p', hmv⟩
          rw [hmv] at hstep_eq; simp only [Option.map_some] at hstep_eq
          rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
          simp only [Option.map_eq_some_iff] at hrun
          rcases hrun with ⟨⟨qf', out2⟩, hrun', hpair⟩
          injection hpair with _ hout; subst hout
          rcases ih ⟨q', c.stk, p'⟩ hstk qf' out2 hrun' with ⟨m, hm⟩
          have hleB := out_length_le_maxOutLen M ⟨c.stk.length, hstk⟩ c.state w[j]
            (coincMask k c.stk c.pos) hds
          have hfin_emit : ∃ mf, P.Deriv (stringToTree w) (c.stk.map (tapeToTreePos w))
              (strTreePos w ⟨j.1, by omega⟩)
              (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                ⟨out1.length, by omega⟩ (stkLeftMask k c.stk))
              (stringToTree out2) mf := by
            cases dir with
            | stay =>
              cases hmv
              have hact_f : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
                  (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                    ⟨out1.length, by omega⟩ (stkLeftMask k c.stk))
                  (strTreePos w ⟨j.1, by omega⟩).symAt (strTreePos w ⟨j.1, by omega⟩).parentInfo
                  (treeCoincMask k (c.stk.map (tapeToTreePos w)) (strTreePos w ⟨j.1, by omega⟩)) =
                  .stay (.run q' false (stkLeftMask k c.stk)) := by
                dsimp only [P, strToTreeTransducer]
                split
                next _ _ _ h1 => rw [hds] at h1; cases h1; simp
                next h1 => exact absurd hds (h1 q' .stay out1)
              rw [htreePos, hnotLeft] at hm
              exact ⟨m + 1, .stay hstkP hact_f hm⟩
            | left =>
              have hp'_eq : p' = ⟨c.pos.1 - 1, by omega⟩ := by
                simp only [movePos_eq, Nat.pos_of_ne_zero h0, ↓reduceDIte, Option.some.injEq] at hmv
                exact hmv.symm
              subst hp'_eq
              by_cases hc1 : c.pos.1 = 1
              · have hpi_n : (strTreePos w ⟨j.1, by omega⟩).parentInfo = none := by
                  rw [strTreePos_parentInfo_none_iff]; simp [j, hc1]
                have hact_f : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
                    (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                      ⟨out1.length, by omega⟩ (stkLeftMask k c.stk))
                    (strTreePos w ⟨j.1, by omega⟩).symAt (strTreePos w ⟨j.1, by omega⟩).parentInfo
                    (treeCoincMask k (c.stk.map (tapeToTreePos w))
                      (strTreePos w ⟨j.1, by omega⟩)) =
                    .stay (.run q' true (stkLeftMask k c.stk)) := by
                  dsimp only [P, strToTreeTransducer]
                  split
                  next _ _ _ h1 => rw [hds] at h1; cases h1; simp [hpi_n]
                  next h1 => exact absurd hds (h1 q' .left out1)
                have htp0 : tapeToTreePos w ⟨c.pos.1 - 1, by omega⟩ =
                    strTreePos w ⟨j.1, by omega⟩ := by
                  have h0' : c.pos.1 - 1 = 0 := by omega
                  have hj0 : (⟨j.1, by omega⟩ : Fin (w.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
                    Fin.ext (by dsimp only [j]; omega)
                  rw [hj0, strTreePos_zero]
                  simp [tapeToTreePos, h0']
                have hle0 : isLeftEnd (⟨c.pos.1 - 1, by omega⟩ : Fin (w.length + 2)) = true := by
                  simp [isLeftEnd, hc1]
                rw [htp0, hle0] at hm
                exact ⟨m + 1, .stay hstkP hact_f hm⟩
              · have hpi_s : (strTreePos w ⟨j.1, by omega⟩).parentInfo ≠ none := by
                  intro hn; rw [strTreePos_parentInfo_none_iff] at hn; simp [j] at hn; omega
                cases hpeq : (strTreePos w ⟨j.1, by omega⟩).parentInfo with
                | none => exact absurd hpeq hpi_s
                | some pi =>
                  have hact_f : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
                      (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                        ⟨out1.length, by omega⟩ (stkLeftMask k c.stk))
                      (strTreePos w ⟨j.1, by omega⟩).symAt (strTreePos w ⟨j.1, by omega⟩).parentInfo
                      (treeCoincMask k (c.stk.map (tapeToTreePos w))
                        (strTreePos w ⟨j.1, by omega⟩)) =
                      .up (.run q' false (stkLeftMask k c.stk)) := by
                    dsimp only [P, strToTreeTransducer]
                    split
                    next _ _ _ h1 => rw [hds] at h1; cases h1; simp [hpeq]
                    next h1 => exact absurd hds (h1 q' .left out1)
                  have hup : (strTreePos w ⟨j.1, by omega⟩).moveUp =
                      some (tapeToTreePos w ⟨c.pos.1 - 1, by omega⟩) := by
                    rw [strTreePos_moveUp_pos w ⟨j.1, by omega⟩ (by simp [j]; omega)]
                    congr 1; simp [tapeToTreePos, show c.pos.1 - 1 ≠ 0 by omega, j]
                  have hle0 : isLeftEnd (⟨c.pos.1 - 1, by omega⟩ : Fin (w.length + 2)) = false := by
                    simp [isLeftEnd]; omega
                  rw [hle0] at hm
                  exact ⟨m + 1, .up hstkP hact_f hup hm⟩
            | right =>
              have hp'_eq : p' = ⟨c.pos.1 + 1, by omega⟩ := by
                have hlt2 : c.pos.1 + 1 < w.length + 2 := by omega
                simp only [movePos_eq, hlt2, ↓reduceDIte, Option.some.injEq] at hmv
                exact hmv.symm
              subst hp'_eq
              have hsym_j : (strTreePos w ⟨j.1, by omega⟩).symAt = some w[j] :=
                strTreePos_symAt_lt w ⟨j.1, by omega⟩ j.2
              let i0 : Fin ((stringRankedAlphabet Γ).rank (strTreePos w ⟨j.1, by omega⟩).symAt) :=
                ⟨0, by rw [hsym_j]; exact Nat.zero_lt_one⟩
              have hact_f : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
                  (.emit ⟨c.stk.length, hstk⟩ c.state w[j] (coincMask k c.stk c.pos)
                    ⟨out1.length, by omega⟩ (stkLeftMask k c.stk))
                  (strTreePos w ⟨j.1, by omega⟩).symAt (strTreePos w ⟨j.1, by omega⟩).parentInfo
                  (treeCoincMask k (c.stk.map (tapeToTreePos w)) (strTreePos w ⟨j.1, by omega⟩)) =
                  .down (.run q' false (stkLeftMask k c.stk)) i0 := by
                dsimp only [P, strToTreeTransducer, i0]
                generalize hs : (strTreePos w ⟨j.1, by omega⟩).symAt = s0 at hsym_j ⊢
                subst hsym_j
                split
                next _ _ _ h1 => rw [hds] at h1; cases h1; simp
                next h1 => exact absurd hds (h1 q' .right out1)
              have hmd : (strTreePos w ⟨j.1, by omega⟩).moveDown i0 =
                  tapeToTreePos w ⟨c.pos.1 + 1, by omega⟩ := by
                rw [strTreePos_moveDown w ⟨j.1, by omega⟩ j.2]
                simp only [tapeToTreePos, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                congr 1; apply Fin.ext; dsimp only [j]; omega
              have hle0 : isLeftEnd (⟨c.pos.1 + 1, by omega⟩ : Fin (w.length + 2)) = false := by
                simp [isLeftEnd]
              rw [hle0, ← hmd] at hm
              exact ⟨m + 1, .down hstkP i0 hact_f hm⟩
          rcases strToTreeTransducer_emit M w (c.stk.map (tapeToTreePos w)) hstkP j
            ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) q' dir out1 hds
            (stkLeftMask k c.stk) out2 hfin_emit out1.length (le_refl _) with ⟨me, hme⟩
          have hsub0 : out1.length - out1.length = 0 := Nat.sub_self _
          simp only [hsub0, List.drop_zero] at hme
          rw [← htreePos] at hme
          exact ⟨me + 1, .stay hstkP hdelta_eq hme⟩
      · have hlast : c.pos.1 = w.length + 1 := by omega
        have hsym : (tapeToTreePos w c.pos).symAt = none := by
          rw [htreePos]
          exact strTreePos_symAt_last w ⟨c.pos.1 - 1, by omega⟩ (by dsimp only; omega)
        have hstep_eq : M.step w c =
            match M.deltaRight ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
            | .halt => none
            | .move q' dir => (movePos c.pos dir).map fun p' => (⟨q', c.stk, p'⟩, [])
            | .push callee =>
              if c.stk.length + 1 < k then some (⟨callee, c.pos :: c.stk, 0⟩, []) else none
            | .pop ret =>
              match c.stk with | [] => none | pTop :: rest => some (⟨ret, rest, pTop⟩, []) := by
          rw [PebbleTransducer.step_eq]; simp only [hstk, h0, hle, ↓reduceDIte]
          cases M.deltaRight ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) <;> rfl
        have hdelta_eq : P.delta ⟨(c.stk.map (tapeToTreePos w)).length, hstkP⟩
            (.run c.state (isLeftEnd c.pos) (stkLeftMask k c.stk))
            (tapeToTreePos w c.pos).symAt (tapeToTreePos w c.pos).parentInfo
            (treeCoincMask k (c.stk.map (tapeToTreePos w)) (tapeToTreePos w c.pos)) =
            match M.deltaRight ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
            | .halt => .output none Fin.elim0
            | .move q' dir =>
              match dir with
              | .right => .output none Fin.elim0
              | .stay => .stay (.run q' false (stkLeftMask k c.stk))
              | .left =>
                match (tapeToTreePos w c.pos).parentInfo with
                | none => .stay (.run q' true (stkLeftMask k c.stk))
                | some _ => .up (.run q' false (stkLeftMask k c.stk))
            | .push callee =>
              if c.stk.length + 1 < k then
                .drop (.goRoot callee
                  (Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ false))
              else .output none Fin.elim0
            | .pop ret =>
              if hpos : 0 < c.stk.length then
                .lift (.run ret (stkLeftMask k c.stk ⟨c.stk.length - 1, by omega⟩)
                  (Function.update (stkLeftMask k c.stk) ⟨c.stk.length - 1, by omega⟩ false))
              else .output none Fin.elim0 := by
          rw [hfinD]
          dsimp only [P, strToTreeTransducer]
          rw [hmask, hnotLeft]
          generalize hs : (tapeToTreePos w c.pos).symAt = s0 at hsym ⊢
          subst hsym; simp
        cases hdr : M.deltaRight ⟨c.stk.length, hstk⟩ c.state (coincMask k c.stk c.pos) with
        | halt => rw [hdr] at hstep_eq hdelta_eq; exact hhalt hdelta_eq hstep_eq
        | pop ret => rw [hdr] at hstep_eq hdelta_eq; exact hpop ret hdelta_eq hstep_eq
        | push callee =>
          rw [hdr] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
          by_cases hpush : c.stk.length + 1 < k
          · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
            rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
            simp only [Option.map_eq_some_iff, List.nil_append] at hrun
            rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
            injection hpair with _ hout; subst hout
            rcases ih ⟨callee, c.pos :: c.stk, 0⟩ (by simp [hpush]) qf' out' hrun' with ⟨m, hm⟩
            have h0pos : tapeToTreePos w (0 : Fin (w.length + 2)) = .root := by
              simp [tapeToTreePos]
            have hlm : stkLeftMask k (c.pos :: c.stk) =
                Function.update (stkLeftMask k c.stk) ⟨c.stk.length, hstk⟩ false := by
              rw [stkLeftMask_cons c.stk c.pos hstk, hnotLeft]
            have hl0 : isLeftEnd (0 : Fin (w.length + 2)) = true := rfl
            rw [h0pos, hlm, hl0] at hm
            rcases strToTreeTransducer_goRoot M w
              (tapeToTreePos w c.pos :: c.stk.map (tapeToTreePos w))
              (by simp [hpush]) callee _ (stringToTree out') m hm
              ⟨c.pos.1 - 1, by omega⟩ with ⟨m', hm'⟩
            rw [← htreePos] at hm'
            exact ⟨m' + 1, .drop hstkP (by simp [hpush]) hdelta_eq hm'⟩
          · simp only [hpush, ↓reduceIte] at hstep_eq hdelta_eq
            exact hhalt hdelta_eq hstep_eq
        | move q' dir =>
          rw [hdr] at hstep_eq hdelta_eq; dsimp only at hstep_eq hdelta_eq
          cases dir with
          | right =>
            have hmv : movePos c.pos .right = none := by simp [movePos_eq, hlast]
            rw [hmv] at hstep_eq; exact hhalt hdelta_eq hstep_eq
          | stay =>
            have hmv : movePos c.pos .stay = some c.pos := rfl
            rw [hmv] at hstep_eq; simp only [Option.map_some] at hstep_eq
            rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
            simp only [Option.map_eq_some_iff, List.nil_append] at hrun
            rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
            injection hpair with _ hout; subst hout
            rcases ih ⟨q', c.stk, c.pos⟩ hstk qf' out' hrun' with ⟨m, hm⟩
            rw [hnotLeft] at hm
            exact ⟨m + 1, .stay hstkP hdelta_eq hm⟩
          | left =>
            have hmv : movePos c.pos .left = some ⟨c.pos.1 - 1, by omega⟩ := by
              simp [movePos_eq, Nat.pos_of_ne_zero h0]
            rw [hmv] at hstep_eq; simp only [Option.map_some] at hstep_eq
            rw [PebbleTransducer.runAux_succ, hstep_eq] at hrun
            simp only [Option.map_eq_some_iff, List.nil_append] at hrun
            rcases hrun with ⟨⟨qf', out'⟩, hrun', hpair⟩
            injection hpair with _ hout; subst hout
            rcases ih ⟨q', c.stk, ⟨c.pos.1 - 1, by omega⟩⟩ hstk qf' out' hrun' with ⟨m, hm⟩
            by_cases hw0 : w.length = 0
            · have hpi_n : (tapeToTreePos w c.pos).parentInfo = none := by
                rw [htreePos, strTreePos_parentInfo_none_iff]; dsimp only; omega
              conv_rhs at hdelta_eq => rw [hpi_n]
              dsimp only at hdelta_eq
              have htp0 : tapeToTreePos w ⟨c.pos.1 - 1, by omega⟩ = tapeToTreePos w c.pos := by
                have hidx0 : (⟨c.pos.1 - 1, by omega⟩ : Fin (w.length + 1)) =
                    ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; omega)
                rw [htreePos, hidx0, strTreePos_zero]
                simp [tapeToTreePos, show c.pos.1 - 1 = 0 by omega]
              have hle0 : isLeftEnd (⟨c.pos.1 - 1, by omega⟩ : Fin (w.length + 2)) = true := by
                simp [isLeftEnd]; omega
              rw [htp0, hle0] at hm
              exact ⟨m + 1, .stay hstkP hdelta_eq hm⟩
            · have hpi_s : (tapeToTreePos w c.pos).parentInfo ≠ none := by
                intro hn
                rw [htreePos, strTreePos_parentInfo_none_iff] at hn; dsimp only at hn; omega
              cases hpeq : (tapeToTreePos w c.pos).parentInfo with
              | none => exact absurd hpeq hpi_s
              | some pi =>
                conv_rhs at hdelta_eq => rw [hpeq]
                dsimp only at hdelta_eq
                have hup : (tapeToTreePos w c.pos).moveUp =
                    some (tapeToTreePos w ⟨c.pos.1 - 1, by omega⟩) := by
                  rw [htreePos,
                    strTreePos_moveUp_pos w ⟨c.pos.1 - 1, by omega⟩ (by dsimp only; omega)]
                  congr 1; simp [tapeToTreePos, show c.pos.1 - 1 ≠ 0 by omega]
                have hle0 : isLeftEnd (⟨c.pos.1 - 1, by omega⟩ : Fin (w.length + 2)) = false := by
                  simp [isLeftEnd]; omega
                rw [hle0] at hm
                exact ⟨m + 1, .up hstkP hdelta_eq hup hm⟩

/-! ## Inclusion `Pebble k ⊆ SO(MTT^k)` and Section 5 Corollary -/

/-- Every total `k`-pebble string transducer (`k ≥ 1`) induces a `k`-pebble tree transducer on
unary string trees computing `stringToTree ∘ f ∘ treeToString`. -/
theorem pebbleTransducer_to_pebbleTree {Γ Δ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Δ] [DecidableEq Δ] {k : ℕ} (hk : 1 ≤ k) {f : List Γ → List Δ}
    (hf : IsPebbleTransducerFun k hk f) :
    IsPebbleTreeFun k (stringToTree ∘ f ∘ treeToString :
      RankedTree (stringRankedAlphabet Γ) → RankedTree (stringRankedAlphabet Δ)) := by
  classical
  rcases hf with ⟨Q, hfinQ, M, htot, hM⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let M₀ : PebbleTransducer (Fin (Fintype.card Q)) Γ Δ k :=
    { start := eQ M.start
      deltaLeft := fun d q mask =>
        match M.deltaLeft d (eQ.symm q) mask with
        | .halt => .halt
        | .move q' dir => .move (eQ q') dir
        | .push c => .push (eQ c)
        | .pop r => .pop (eQ r)
      deltaSym := fun d q a mask =>
        match M.deltaSym d (eQ.symm q) a mask with
        | .halt => .halt
        | .move q' dir out => .move (eQ q') dir out
        | .push c => .push (eQ c)
        | .pop r => .pop (eQ r)
      deltaRight := fun d q mask =>
        match M.deltaRight d (eQ.symm q) mask with
        | .halt => .halt
        | .move q' dir => .move (eQ q') dir
        | .push c => .push (eQ c)
        | .pop r => .pop (eQ r) }
  have hstep₀ : ∀ w (c : PebbleCfg Q w.length),
      M₀.step w ⟨eQ c.state, c.stk, c.pos⟩ =
        (M.step w c).map fun x => (⟨eQ x.1.state, x.1.stk, x.1.pos⟩, x.2) := by
    intro w c
    simp only [PebbleTransducer.step_eq]
    by_cases hdep : c.stk.length < k
    · simp only [hdep, ↓reduceDIte]
      by_cases h0 : c.pos.1 = 0
      · simp only [h0, ↓reduceDIte, M₀, Equiv.symm_apply_apply]
        cases M.deltaLeft ⟨c.stk.length, hdep⟩ c.state (coincMask k c.stk c.pos) with
        | halt => rfl
        | move q' dir => cases hm : movePos c.pos dir <;> simp [hm]
        | push callee => split_ifs <;> rfl
        | pop ret => cases c.stk <;> rfl
      · by_cases hle : c.pos.1 ≤ w.length
        · simp only [h0, hle, ↓reduceDIte, M₀, Equiv.symm_apply_apply]
          have hltw : c.pos.1 - 1 < w.length := by omega
          cases M.deltaSym ⟨c.stk.length, hdep⟩ c.state w[c.pos.1 - 1]
              (coincMask k c.stk c.pos) with
          | halt => rfl
          | move q' dir out => cases hm : movePos c.pos dir <;> simp [hm]
          | push callee => split_ifs <;> rfl
          | pop ret => cases c.stk <;> rfl
        · simp only [h0, hle, ↓reduceDIte, M₀, Equiv.symm_apply_apply]
          cases M.deltaRight ⟨c.stk.length, hdep⟩ c.state (coincMask k c.stk c.pos) with
          | halt => rfl
          | move q' dir => cases hm : movePos c.pos dir <;> simp [hm]
          | push callee => split_ifs <;> rfl
          | pop ret => cases c.stk <;> rfl
    · simp [hdep]
  have hrun₀ : ∀ w n (c : PebbleCfg Q w.length) qf out,
      M.runAux w n c = some (qf, out) →
      M₀.runAux w n ⟨eQ c.state, c.stk, c.pos⟩ = some (eQ qf, out) := by
    intro w n
    induction n with
    | zero => intro _ _ _ h; simp [PebbleTransducer.runAux_zero] at h
    | succ n ih =>
      intro c qf out h
      rw [PebbleTransducer.runAux_succ, hstep₀]
      rw [PebbleTransducer.runAux_succ] at h
      cases hs : M.step w c with
      | none => rw [hs] at h; cases h; rfl
      | some x =>
        rw [hs] at h
        simp only [Option.map_some, Option.map_eq_some_iff] at h ⊢
        rcases h with ⟨⟨q', out'⟩, h', hpair⟩
        injection hpair with hq hout; subst hq hout
        exact ⟨(eQ q', out'), ih x.1 q' out' h', rfl⟩
  rw [isPebbleTreeFun_iff]
  refine ⟨strToTreeTransducer M₀, (PebbleTreeTransducer.computes_iff _ _).2 fun t => ?_⟩
  let w := treeToString t
  have htw : t = stringToTree w := (stringToTree_treeToString t).symm
  rcases htot w with ⟨n, hn⟩
  rcases Option.isSome_iff_exists.1 hn with ⟨⟨qf, out⟩, hrun⟩
  have hout : out = f w := by rw [← hM w, M.eval_eq_of_runAux w hrun]
  have hrun' := hrun₀ w n ⟨M.start, [], 0⟩ qf out hrun
  rcases strToTreeTransducer_sim M₀ w n ⟨eQ M.start, [], 0⟩ (by simp; omega) (eQ qf) out hrun'
    with ⟨m, hm⟩
  have htp0 : tapeToTreePos w (0 : Fin (w.length + 2)) = .root := by simp [tapeToTreePos]
  have hlm0 : stkLeftMask k ([] : List (Fin (w.length + 2))) = fun _ => false := by
    funext r; simp [stkLeftMask]
  rw [htp0, hlm0, hout] at hm
  refine ⟨m, ?_⟩
  rw [htw]
  simpa [Function.comp_apply, treeToString_stringToTree, isLeftEnd, M₀] using hm

/-- Every `k`-pebble string-to-string function (`k ≥ 1`) belongs to `SO(MTT^k)` when input strings
are represented as unary trees, and its output language lies in `ImageSOMTTPow k Δ`. -/
theorem pebble_subset_so_mttPow {Γ Δ : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Δ] [DecidableEq Δ] {k : ℕ} (hk : 1 ≤ k) {f : List Γ → List Δ}
    (hf : f ∈ Pebble k) :
    IsSOMTTPow k (f ∘ treeToString : RankedTree (stringRankedAlphabet Γ) → List Δ) ∧
    Set.range f ∈ ImageSOMTTPow k Δ := by
  have hpt : IsPebbleTreeFun k (stringToTree ∘ f ∘ treeToString) :=
    pebbleTransducer_to_pebbleTree hk ((mem_pebble_iff_pebbleTransducer hk f).1 hf)
  have hmtt : IsMTTPow k (stringToTree ∘ f ∘ treeToString) :=
    pebble_tree_to_mtt hk hpt
  have hso : IsSOMTTPow k (f ∘ treeToString) := (isSOMTTPow_iff _).2 hmtt
  refine ⟨hso, ?_⟩
  rw [mem_imageSOMTTPow_iff]
  refine ⟨stringRankedAlphabet Γ, f ∘ treeToString, hso, ?_⟩
  ext v
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨treeToString t, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨stringToTree u, by rw [treeToString_stringToTree]⟩

/-- **Section 5 Corollary (`main.tex:945-946`)** (concrete witness): for every `k ≥ 1`, the
iterated two-dimensional FO interpretation `f_k := (iterInterp (k - 1)).eval` satisfies
`f_k ∉ Pebble k`, and moreover `Set.range f_k ≠ Set.range h` for any finite alphabet `Γ'` and any
`h ∈ Pebble k`. -/
theorem iterInterp_not_mem_pebble {k : ℕ} (hk : 1 ≤ k) :
    (iterInterp (k - 1)).eval ∉ Pebble k ∧
    ∀ {Γ' : Type} [Finite Γ'] (h : List Γ' → List (iterOutputAlpha (k - 1))),
      h ∈ Pebble k → Set.range h ≠ Set.range (iterInterp (k - 1)).eval := by
  classical
  have hrange : ∀ {Γ' : Type} [Finite Γ'] (h : List Γ' → List (iterOutputAlpha (k - 1))),
      h ∈ Pebble k → Set.range h ≠ Set.range (iterInterp (k - 1)).eval := by
    intro Γ' hfin h hh heq
    let _ : Fintype Γ' := Fintype.ofFinite Γ'
    let e := Fintype.equivFin Γ'
    let h₀ : List (Fin (Fintype.card Γ')) → List (iterOutputAlpha (k - 1)) :=
      fun u => h (u.map e.symm)
    have hh₀ : h₀ ∈ Pebble k := Pebble.comp_map e.symm hh
    have hmem_img : Set.range h₀ ∈ ImageSOMTTPow k (iterOutputAlpha (k - 1)) :=
      (pebble_subset_so_mttPow hk hh₀).2
    have hrange_eq : Set.range h₀ = Set.range h := by
      ext v
      simp only [Set.mem_range, h₀]
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.map e.symm, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨u.map e, by simp⟩
    rw [hrange_eq, heq] at hmem_img
    have himg : (iterInterp (k - 1)).image = Set.range (iterInterp (k - 1)).eval :=
      Set.ext fun v => (iterInterp (k - 1)).mem_image_iff v
    rw [← himg] at hmem_img
    have hk_eq : k - 1 + 1 = k := by omega
    rw [← hk_eq] at hmem_img
    exact iterInterp_not_mem_imageSOMTTPow (k - 1) hmem_img
  exact ⟨fun hmem => hrange (iterInterp (k - 1)).eval hmem rfl, hrange⟩

/-- **Section 5 Corollary (`main.tex:945-946`)** (existential form): for every `k ≥ 1`, there exist
finite alphabets and a two-sorted two-dimensional FO interpretation `I` whose evaluation `f_k` has
quadratic growth, is not in `Pebble k`, and has output language distinct from `Set.range h` for
every `h ∈ Pebble k`. -/
theorem engelfrieteries_not_mem_pebble {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Γ_in Ω_out : Type) (_ : Fintype Γ_in) (_ : DecidableEq Γ_in)
      (_ : Fintype Ω_out) (_ : DecidableEq Ω_out)
      (I : TwoDimFOInterp Γ_in Ω_out),
      I.IsTwoSorted ∧
      (∀ u, (I.eval u).length ≤ u.length ^ 2) ∧
      I.eval ∉ Pebble k ∧
      ∀ {Γ' : Type} [Finite Γ'] (h : List Γ' → List Ω_out),
        h ∈ Pebble k → Set.range h ≠ Set.range I.eval := by
  refine ⟨iterInputAlpha (k - 1), iterOutputAlpha (k - 1), inferInstance, inferInstance,
    inferInstance, inferInstance, iterInterp (k - 1), iterInterp_isTwoSorted (k - 1),
    (iterInterp (k - 1)).eval_length_le_sq, (iterInterp_not_mem_pebble hk).1,
    fun h hh => (iterInterp_not_mem_pebble hk).2 h hh⟩

end Papers.arxiv_2301_09234

end
