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

public import Papers.arxiv_2301_09234.Pebble
import Mathlib.Tactic.Ring

/-!
# Inner Squaring (`exa:innsq` and `exa:innsq-pebble`)

This module formalizes Example `exa:innsq` and Example `exa:innsq-pebble` of Kiefer–Nguyên–Pradic
(`arXiv:2301.09234`): the inner squaring function `innsq : {a, b, #}* → {a, b, #}*`, its quadratic
output-length bound `|innsq w| ≤ |w|^2`, and its membership in `Pebble 3`.

## Main definitions

* `Papers.arxiv_2301_09234.InnsqAlpha`: the 3-letter alphabet `{a, b, #}`.
* `Papers.arxiv_2301_09234.splitHash`: splits a word at `#` into `{a, b}`-blocks.
* `Papers.arxiv_2301_09234.innsq`: inner squaring (`exa:innsq`).

## Main results

* `Papers.arxiv_2301_09234.innsq_length_le_sq`: quadratic growth `|innsq w| ≤ |w|^2`.
* `Papers.arxiv_2301_09234.innsq_mem_pebble_three`: `innsq ∈ Pebble 3` (`exa:innsq-pebble`).
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Alphabet and inner squaring (`exa:innsq`) -/

/-- The 3-letter alphabet `{a, b, #}` for the inner squaring function. -/
inductive InnsqAlpha where
  | a
  | b
  | hash
  deriving DecidableEq

/-- Explicit equivalence between `InnsqAlpha` and `Fin 3`. -/
@[expose] def innsqAlphaEquivFin3 : InnsqAlpha ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .hash => 2
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .hash
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype InnsqAlpha :=
  Fintype.ofEquiv (Fin 3) innsqAlphaEquivFin3.symm

/-- Split a word over `{a, b, #}` at `#` into its list of `{a, b}`-blocks. -/
@[expose] def splitHash : List InnsqAlpha → List (List InnsqAlpha)
  | [] => [[]]
  | .hash :: ws => [] :: splitHash ws
  | .a :: ws =>
    match splitHash ws with
    | [] => [[.a]]
    | b :: bs => (.a :: b) :: bs
  | .b :: ws =>
    match splitHash ws with
    | [] => [[.b]]
    | b :: bs => (.b :: b) :: bs

theorem splitHash_nil : splitHash [] = [[]] := rfl

theorem splitHash_cons_hash (ws : List InnsqAlpha) :
    splitHash (.hash :: ws) = [] :: splitHash ws := rfl

theorem splitHash_cons_a (ws : List InnsqAlpha) :
    splitHash (.a :: ws) =
      match splitHash ws with | [] => [[.a]] | b :: bs => (.a :: b) :: bs := rfl

theorem splitHash_cons_b (ws : List InnsqAlpha) :
    splitHash (.b :: ws) =
      match splitHash ws with | [] => [[.b]] | b :: bs => (.b :: b) :: bs := rfl

/-- The inner squaring function (`exa:innsq` in `main.tex`):
`w₀ # w₁ # ... # wₙ ↦ w₀^n # w₁^n # ... # wₙ^n` where `wᵢ ∈ {a, b}*`. -/
@[expose] def innsq (w : List InnsqAlpha) : List InnsqAlpha :=
  let n := w.count .hash
  List.intercalate [InnsqAlpha.hash]
    ((splitHash w).map fun blk => (List.replicate n blk).flatten)

theorem innsq_eq (w : List InnsqAlpha) :
    innsq w = List.intercalate [InnsqAlpha.hash]
      ((splitHash w).map fun blk => (List.replicate (w.count .hash) blk).flatten) := rfl

theorem innsq_nil : innsq [] = [] := rfl

private theorem splitHash_ne_nil (w : List InnsqAlpha) : splitHash w ≠ [] := by
  induction w with
  | nil => simp [splitHash]
  | cons c ws ih =>
    cases c with
    | hash => simp [splitHash]
    | a => cases h : splitHash ws with | nil => exact absurd h ih | cons b bs => simp [splitHash, h]
    | b => cases h : splitHash ws with | nil => exact absurd h ih | cons b bs => simp [splitHash, h]

private theorem splitHash_length (w : List InnsqAlpha) :
    (splitHash w).length = w.count .hash + 1 := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    cases c with
    | hash => simp [splitHash, ih]
    | a =>
      cases h : splitHash ws with
      | nil => exact absurd h (splitHash_ne_nil ws)
      | cons b bs =>
        have : bs.length + 1 = ws.count .hash + 1 := by simpa [h] using ih
        simp [splitHash, h, this]
    | b =>
      cases h : splitHash ws with
      | nil => exact absurd h (splitHash_ne_nil ws)
      | cons b bs =>
        have : bs.length + 1 = ws.count .hash + 1 := by simpa [h] using ih
        simp [splitHash, h, this]

private theorem splitHash_sum_length (w : List InnsqAlpha) :
    ((splitHash w).map List.length).sum + w.count .hash = w.length := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    cases c with
    | hash => simp [splitHash]; omega
    | a =>
      cases h : splitHash ws with
      | nil => exact absurd h (splitHash_ne_nil ws)
      | cons b bs =>
        rw [h] at ih
        simp [splitHash, h] at ih ⊢
        omega
    | b =>
      cases h : splitHash ws with
      | nil => exact absurd h (splitHash_ne_nil ws)
      | cons b bs =>
        rw [h] at ih
        simp [splitHash, h] at ih ⊢
        omega

private theorem intercalate_length_singleton {α : Type*} (sep : α) (xs : List (List α))
    (hne : xs ≠ []) :
    (List.intercalate [sep] xs).length = (xs.map List.length).sum + (xs.length - 1) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [List.intercalate]
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil _ _)
      have hstep : List.intercalate [sep] (a :: b :: bs) =
          a ++ [sep] ++ List.intercalate [sep] (b :: bs) := by
        simp [List.intercalate, List.append_assoc]
      rw [hstep, List.length_append, List.length_append, List.length_singleton, ih']
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Exact output length bound for `innsq`, yielding the quadratic growth bound
`|innsq w| ≤ |w|^2`. -/
theorem innsq_length_le_sq (w : List InnsqAlpha) : (innsq w).length ≤ w.length ^ 2 := by
  have hne :
      ((splitHash w).map fun blk => (List.replicate (w.count .hash) blk).flatten) ≠ [] := by
    simp [splitHash_ne_nil]
  have hlen : (innsq w).length =
      w.count .hash * ((splitHash w).map List.length).sum + w.count .hash := by
    dsimp only [innsq]
    rw [intercalate_length_singleton .hash _ hne, List.length_map, splitHash_length]
    have hsum : (((splitHash w).map fun blk =>
        (List.replicate (w.count .hash) blk).flatten).map List.length).sum =
        w.count .hash * ((splitHash w).map List.length).sum := by
      rw [List.map_map]
      generalize splitHash w = blks
      induction blks with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_flatten,
          List.map_replicate, List.sum_replicate, smul_eq_mul, ih, Nat.mul_add]
    rw [hsum]; omega
  rw [hlen]
  have hcnt := splitHash_sum_length w
  cases hn : w.count .hash with
  | zero => simp
  | succ k =>
    have h1 : ((splitHash w).map List.length).sum + 1 ≤ w.length := by omega
    have h2 : k + 1 ≤ w.length := by omega
    calc (k + 1) * ((splitHash w).map List.length).sum + (k + 1)
        = (k + 1) * (((splitHash w).map List.length).sum + 1) := by ring
      _ ≤ w.length * w.length := Nat.mul_le_mul h2 h1
      _ = w.length ^ 2 := by ring

private theorem splitHash_append_no_hash {u v : List InnsqAlpha} (hu : .hash ∉ u) :
    splitHash (u ++ v) =
      match splitHash v with
      | [] => [u]
      | b :: bs => (u ++ b) :: bs := by
  induction u with
  | nil =>
    cases h : splitHash v with
    | nil => exact absurd h (splitHash_ne_nil v)
    | cons b bs => simp [h]
  | cons c cs ih =>
    have hc : c ≠ .hash := fun h => hu (by simp [h])
    have hcs : .hash ∉ cs := fun h => hu (List.mem_cons_of_mem _ h)
    have ih' := ih hcs
    cases h : splitHash v with
    | nil => exact absurd h (splitHash_ne_nil v)
    | cons b bs =>
      rw [h] at ih'
      cases c with
      | hash => exact absurd rfl hc
      | a => simp [splitHash, ih']
      | b => simp [splitHash, ih']

theorem splitHash_append_hash {u v : List InnsqAlpha} (hu : .hash ∉ u) :
    splitHash (u ++ .hash :: v) = u :: splitHash v := by
  rw [splitHash_append_no_hash hu]
  simp [splitHash]

/-! ## `innsq ∈ Pebble 3` (`exa:innsq-pebble`) -/

private theorem twoWayDFT_runAux_step {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ) (k : ℕ)
    {c : Q × Fin (w.length + 2)} {q' : Q} {p' : Fin (w.length + 2)}
    {out res : List (Δ × Fin w.length)}
    (hst : T.stepCfg w c = some (q', p', out))
    (hr : T.runAux w k (q', p') = some res) :
    T.runAux w (k + 1) c = some (out ++ res) := by
  rw [TwoWayDFT.runAux_succ, hst]; dsimp only; rw [hr]; rfl

private def innsqOriginSpec (w : List InnsqAlpha) : List (Bool × Fin w.length) :=
  (List.finRange w.length).flatMap fun i =>
    match w[i] with
    | .hash => [(false, i)]
    | .a | .b =>
      if h : i.1 = 0 then [(true, i)]
      else if w[i.1 - 1] = .hash then [(true, i)]
      else []

private theorem isRegularOriginFun_innsqOriginSpec : IsRegularOriginFun innsqOriginSpec := by
  let T : TwoWayDFT Bool InnsqAlpha Bool :=
    { start := true
      deltaLeft := fun _ => .step true .right
      deltaSym := fun atStart c =>
        match c with
        | .hash => .step true .right [false]
        | .a | .b => .step false .right (if atStart then [true] else [])
      deltaRight := fun _ => .halt }
  have hrun : ∀ (w : List InnsqAlpha) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d)
      (atStart : Bool)
      (hstart : atStart = decide (i = 0 ∨ ∃ h : 0 < i, w[i - 1]'(by omega) = .hash)),
      T.runAux w (d + 1) (atStart, ⟨i + 1, by omega⟩) =
        some (((List.finRange w.length).drop i).flatMap fun j =>
          match w[j] with
          | .hash => [(false, j)]
          | .a | .b =>
            if h : j.1 = 0 then [(true, j)]
            else if w[j.1 - 1] = .hash then [(true, j)]
            else []) := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd atStart _
      have hiw : i = w.length := by omega
      subst hiw
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right,
        List.drop_eq_nil_of_le (by simp : (List.finRange w.length).length ≤ w.length)]
      rfl
    | succ d ih =>
      intro i hi hd atStart hstart
      have hilt : i < w.length := by omega
      let idx : Fin w.length := ⟨i, hilt⟩
      have hdrop : (List.finRange w.length).drop i =
          idx :: (List.finRange w.length).drop (i + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp [hilt])]
        congr 1; exact Fin.ext (by simp [idx])
      rw [hdrop, List.flatMap_cons]
      cases hc : w[idx] with
      | hash =>
        have hst : T.stepCfg w (atStart, ⟨idx.1 + 1, by omega⟩) =
            some (true, ⟨i + 2, by omega⟩, [(false, idx)]) := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]; dsimp only
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by dsimp [idx]; omega)]
          rfl
        have hstart' : true =
            decide (i + 1 = 0 ∨ ∃ h : 0 < i + 1, w[i + 1 - 1]'(by omega) = .hash) := by
          simp [show w[i] = .hash from hc]
        have hr := ih (i + 1) (by omega) (by omega) true hstart'
        exact twoWayDFT_runAux_step T w (d + 1) hst hr
      | a =>
        have hst : T.stepCfg w (atStart, ⟨idx.1 + 1, by omega⟩) =
            some (false, ⟨i + 2, by omega⟩, (if atStart then [true] else []).map (·, idx)) := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]; dsimp only
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by dsimp [idx]; omega)]
          rfl
        have hstart' : false =
            decide (i + 1 = 0 ∨ ∃ h : 0 < i + 1, w[i + 1 - 1]'(by omega) = .hash) := by
          have : w[i] ≠ .hash := by rw [show w[i] = .a from hc]; decide
          simp [this]
        have hr := ih (i + 1) (by omega) (by omega) false hstart'
        have hout : (if atStart then [true] else []).map (·, idx) =
            (if h : idx.1 = 0 then [(true, idx)]
             else if w[idx.1 - 1] = .hash then [(true, idx)] else []) := by
          rw [hstart]
          by_cases hi0 : i = 0
          · simp [idx, hi0]
          · have hpos : 0 < i := by omega
            by_cases hp : w[i - 1]'(by omega) = .hash
            · simp [idx, hi0, hpos, hp]
            · simp [idx, hi0, hpos, hp]
        rw [hout] at hst
        exact twoWayDFT_runAux_step T w (d + 1) hst hr
      | b =>
        have hst : T.stepCfg w (atStart, ⟨idx.1 + 1, by omega⟩) =
            some (false, ⟨i + 2, by omega⟩, (if atStart then [true] else []).map (·, idx)) := by
          rw [T.stepCfg_sym]; dsimp only [T]; rw [hc]; dsimp only
          rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
            w.length + 2 by dsimp [idx]; omega)]
          rfl
        have hstart' : false =
            decide (i + 1 = 0 ∨ ∃ h : 0 < i + 1, w[i + 1 - 1]'(by omega) = .hash) := by
          have : w[i] ≠ .hash := by rw [show w[i] = .b from hc]; decide
          simp [this]
        have hr := ih (i + 1) (by omega) (by omega) false hstart'
        have hout : (if atStart then [true] else []).map (·, idx) =
            (if h : idx.1 = 0 then [(true, idx)]
             else if w[idx.1 - 1] = .hash then [(true, idx)] else []) := by
          rw [hstart]
          by_cases hi0 : i = 0
          · simp [idx, hi0]
          · have hpos : 0 < i := by omega
            by_cases hp : w[i - 1]'(by omega) = .hash
            · simp [idx, hi0, hpos, hp]
            · simp [idx, hi0, hpos, hp]
        rw [hout] at hst
        exact twoWayDFT_runAux_step T w (d + 1) hst hr
  have hrun0 : ∀ w : List InnsqAlpha,
      T.runAux w (w.length + 2) (T.start, 0) = some (innsqOriginSpec w) := by
    intro w
    have hst : T.stepCfg w (true, 0) = some (true, ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
      rfl
    have hr := hrun w w.length 0 (Nat.zero_le _) (Nat.sub_zero _) true (by simp)
    simpa [innsqOriginSpec] using twoWayDFT_runAux_step T w (w.length + 1) hst hr
  refine ⟨Bool, inferInstance, T, fun w => ⟨w.length + 2, by rw [hrun0]; rfl⟩,
    fun w => T.evalOrigin_eq_of_runAux w (hrun0 w)⟩

private def extractMarkedBlockAux : Fin 3 → List (Marked InnsqAlpha) → List InnsqAlpha
  | _, [] => []
  | ⟨0, _⟩, .inr .a :: ws => .a :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨0, _⟩, .inr .b :: ws => .b :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨0, _⟩, _ :: ws => extractMarkedBlockAux ⟨0, by decide⟩ ws
  | ⟨1, _⟩, .inl .a :: ws => .a :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨1, _⟩, .inr .a :: ws => .a :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨1, _⟩, .inl .b :: ws => .b :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨1, _⟩, .inr .b :: ws => .b :: extractMarkedBlockAux ⟨1, by decide⟩ ws
  | ⟨1, _⟩, _ :: ws => extractMarkedBlockAux ⟨2, by decide⟩ ws
  | ⟨2, _⟩, _ :: ws => extractMarkedBlockAux ⟨2, by decide⟩ ws

private def extractMarkedBlock (u : List (Marked InnsqAlpha)) : List InnsqAlpha :=
  extractMarkedBlockAux ⟨0, by decide⟩ u

private theorem isRegularFun_extractMarkedBlock : IsRegularFun extractMarkedBlock := by
  let stepQ (q : Fin 3) (c : Marked InnsqAlpha) : Fin 3 × List InnsqAlpha :=
    match q, c with
    | ⟨0, _⟩, .inr .a => (⟨1, by decide⟩, [.a])
    | ⟨0, _⟩, .inr .b => (⟨1, by decide⟩, [.b])
    | ⟨0, _⟩, _ => (⟨0, by decide⟩, [])
    | ⟨1, _⟩, .inl .a => (⟨1, by decide⟩, [.a])
    | ⟨1, _⟩, .inr .a => (⟨1, by decide⟩, [.a])
    | ⟨1, _⟩, .inl .b => (⟨1, by decide⟩, [.b])
    | ⟨1, _⟩, .inr .b => (⟨1, by decide⟩, [.b])
    | ⟨1, _⟩, _ => (⟨2, by decide⟩, [])
    | ⟨2, _⟩, _ => (⟨2, by decide⟩, [])
  let T : TwoWayDFT (Fin 3) (Marked InnsqAlpha) InnsqAlpha :=
    { start := ⟨0, by decide⟩
      deltaLeft := fun q => .step q .right
      deltaSym := fun q c => .step (stepQ q c).1 .right (stepQ q c).2
      deltaRight := fun _ => .halt }
  have hrun : ∀ (u : List (Marked InnsqAlpha)) (d i : ℕ) (hi : i ≤ u.length)
      (hd : u.length - i = d) (q : Fin 3),
      ∃ res, T.runAux u (d + 1) (q, ⟨i + 1, by omega⟩) = some res ∧
        res.map Prod.fst = extractMarkedBlockAux q (u.drop i) := by
    intro u d
    induction d with
    | zero =>
      intro i hi hd q
      have hiu : i = u.length := by omega
      subst hiu
      refine ⟨[], ?_, by simp [extractMarkedBlockAux]⟩
      have hlast : (⟨u.length + 1, by omega⟩ : Fin (u.length + 2)) = Fin.last (u.length + 1) := rfl
      rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right]
    | succ d ih =>
      intro i hi hd q
      have hilt : i < u.length := by omega
      let idx : Fin u.length := ⟨i, hilt⟩
      obtain ⟨res', hres', hmap'⟩ := ih (i + 1) (by omega) (by omega) (stepQ q u[idx]).1
      have hst : T.stepCfg u (q, ⟨idx.1 + 1, by omega⟩) =
          some ((stepQ q u[idx]).1, ⟨i + 2, by omega⟩, (stepQ q u[idx]).2.map (·, idx)) := by
        rw [T.stepCfg_sym]; dsimp only [T]
        rw [movePos_right_of_lt (show (⟨idx.1 + 1, by omega⟩ : Fin (u.length + 2)).1 + 1 <
          u.length + 2 by dsimp [idx]; omega)]
        rfl
      refine ⟨(stepQ q u[idx]).2.map (·, idx) ++ res',
        twoWayDFT_runAux_step T u (d + 1) hst hres', ?_⟩
      rw [List.map_append, List.map_map, hmap', ← List.cons_getElem_drop_succ (h := hilt)]
      have hfst : ((stepQ q u[idx]).2.map (Prod.fst ∘ fun x => (x, idx))) = (stepQ q u[idx]).2 := by
        simp [Function.comp_def]
      rw [hfst]
      have hget : u[idx] = u[i] := rfl
      rw [hget]
      fin_cases q <;> rcases huc : u[i] with (c | c) <;> cases c <;>
        simp [stepQ, extractMarkedBlockAux]
  have hrun0 : ∀ u, ∃ res, T.runAux u (u.length + 2) (T.start, 0) = some res ∧
      res.map Prod.fst = extractMarkedBlock u := by
    intro u
    obtain ⟨res, hres, hmap⟩ := hrun u u.length 0 (Nat.zero_le _) (Nat.sub_zero _) ⟨0, by decide⟩
    have hst : T.stepCfg u (⟨0, by decide⟩, 0) = some (⟨0, by decide⟩, ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin (u.length + 2)).1 + 1 < u.length + 2 by simp)]
      rfl
    refine ⟨res, twoWayDFT_runAux_step T u (u.length + 1) hst hres,
      by simpa [extractMarkedBlock] using hmap⟩
  refine ⟨Fin 3, inferInstance, T, fun u => ?_, fun u => ?_⟩
  · obtain ⟨res, hres, _⟩ := hrun0 u; exact ⟨u.length + 2, by rw [hres]; rfl⟩
  · obtain ⟨res, hres, hmap⟩ := hrun0 u
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux u hres, hmap]

private theorem extractMarkedBlock_aux2 (u : List (Marked InnsqAlpha)) :
    extractMarkedBlockAux ⟨2, by decide⟩ u = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih => rcases x with (c | c) <;> cases c <;> exact ih

theorem mem_takeWhile_eq_true {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.takeWhile_cons] at hx
    cases hp : p a with
    | false => rw [hp] at hx; simp at hx
    | true =>
      rw [hp] at hx; simp only [↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ih hx

theorem head_dropWhile_eq_false {α : Type*} {p : α → Bool} {l : List α} {a : α} {as : List α}
    (h : l.dropWhile p = a :: as) : p a = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    cases hp : p x with
    | true => rw [hp] at h; exact ih h
    | false =>
      rw [hp] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1]; exact hp

private theorem extractMarkedBlock_aux1_plain (u : List InnsqAlpha) :
    extractMarkedBlockAux ⟨1, by decide⟩ (u.map Sum.inl) =
      u.takeWhile (fun c => decide (c ≠ .hash)) := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | a =>
      change InnsqAlpha.a :: extractMarkedBlockAux ⟨1, by decide⟩ (cs.map Sum.inl) = _
      rw [ih]; rfl
    | b =>
      change InnsqAlpha.b :: extractMarkedBlockAux ⟨1, by decide⟩ (cs.map Sum.inl) = _
      rw [ih]; rfl
    | hash =>
      change extractMarkedBlockAux ⟨2, by decide⟩ (cs.map Sum.inl) = _
      rw [extractMarkedBlock_aux2]; rfl

private theorem extractMarkedBlock_aux0_plain (u : List InnsqAlpha) (v : List (Marked InnsqAlpha)) :
    extractMarkedBlockAux ⟨0, by decide⟩ (u.map Sum.inl ++ v) =
      extractMarkedBlockAux ⟨0, by decide⟩ v := by
  induction u with
  | nil => rfl
  | cons c cs ih => exact ih

private theorem extractMarkedBlock_markAt (w : List InnsqAlpha) (j : Fin w.length)
    (hne : w[j] ≠ .hash) :
    extractMarkedBlock (markAt w j) =
      w[j] :: (w.drop (j.1 + 1)).takeWhile (fun c => decide (c ≠ .hash)) := by
  dsimp only [extractMarkedBlock]
  rw [markAt_eq_append w j, List.append_assoc, extractMarkedBlock_aux0_plain]
  cases hc : w[j] with
  | hash => exact absurd hc hne
  | a =>
    change InnsqAlpha.a :: extractMarkedBlockAux ⟨1, by decide⟩ ((w.drop (j.1 + 1)).map Sum.inl) = _
    rw [extractMarkedBlock_aux1_plain]
  | b =>
    change InnsqAlpha.b :: extractMarkedBlockAux ⟨1, by decide⟩ ((w.drop (j.1 + 1)).map Sum.inl) = _
    rw [extractMarkedBlock_aux1_plain]

private theorem innsqOriginSpec_true_ne_hash {u : List InnsqAlpha} {p : Bool × Fin u.length}
    (hp : p ∈ innsqOriginSpec u) (ht : p.1 = true) : u[p.2] ≠ .hash := by
  simp only [innsqOriginSpec, List.mem_flatMap, List.mem_finRange, true_and] at hp
  rcases hp with ⟨j, hj⟩
  cases hcj : u[j] with
  | hash =>
    rw [hcj] at hj; simp only [List.mem_singleton] at hj
    have := congrArg Prod.fst hj; rw [ht] at this; cases this
  | a =>
    rw [hcj] at hj
    have hpeq : p = (true, j) := by
      split_ifs at hj
      · simpa using hj
      · simpa using hj
      · simp at hj
    subst hpeq; rw [hcj]; decide
  | b =>
    rw [hcj] at hj
    have hpeq : p = (true, j) := by
      split_ifs at hj
      · simpa using hj
      · simpa using hj
      · simp at hj
    subst hpeq; rw [hcj]; decide

private theorem innsq_eq_pebble_spec (w : List InnsqAlpha) :
    innsq w = (innsqOriginSpec w).flatMap fun p =>
      if p.1 then (List.replicate (w.count .hash) (extractMarkedBlock (markAt w p.2))).flatten
      else [.hash] := by
  have hgen : ∀ (n m : ℕ) (u : List InnsqAlpha), u.length ≤ m →
      List.intercalate [InnsqAlpha.hash]
        ((splitHash u).map fun blk => (List.replicate n blk).flatten) =
      (innsqOriginSpec u).flatMap fun p =>
        if p.1 then (List.replicate n (extractMarkedBlock (markAt u p.2))).flatten
        else [.hash] := by
    intro n m
    induction m with
    | zero =>
      intro u hu
      cases u with
      | nil => simp [splitHash, innsqOriginSpec]
      | cons _ _ => simp at hu
    | succ m ih =>
      intro u hu
      cases u with
      | nil => simp [splitHash, innsqOriginSpec]
      | cons c cs =>
        by_cases hc_hash : c = .hash
        · subst hc_hash
          have hih := ih cs (by simp at hu; omega)
          have hspec : innsqOriginSpec (.hash :: cs) =
              (false, ⟨0, by simp⟩) ::
                (innsqOriginSpec cs).map fun p => (p.1, p.2.succ) := by
            have hfin : List.finRange (InnsqAlpha.hash :: cs).length =
                ⟨0, by simp⟩ :: (List.finRange cs.length).map Fin.succ := List.finRange_succ
            rw [innsqOriginSpec, innsqOriginSpec, hfin, List.flatMap_cons, List.flatMap_map,
              List.map_flatMap]
            change (false, (⟨0, by simp⟩ : Fin (InnsqAlpha.hash :: cs).length)) :: _ =
              (false, (⟨0, by simp⟩ : Fin (InnsqAlpha.hash :: cs).length)) :: _
            congr 1
            refine List.flatMap_congr fun i _ => ?_
            have hsucc_get : (InnsqAlpha.hash :: cs)[i.succ] = cs[i] := rfl
            rw [hsucc_get]
            simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel]
            cases hci : cs[i] with
            | hash => rfl
            | a =>
              by_cases hi0 : i.1 = 0
              · simp [hi0]
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                have hget : (InnsqAlpha.hash :: cs)[i.1]'(by have := i.2; simp) =
                    cs[i.1 - 1]'(by have := i.2; omega) := by
                  simp [hk]
                simp only [hi0, ↓reduceDIte, hget]
                split_ifs <;> rfl
            | b =>
              by_cases hi0 : i.1 = 0
              · simp [hi0]
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                have hget : (InnsqAlpha.hash :: cs)[i.1]'(by have := i.2; simp) =
                    cs[i.1 - 1]'(by have := i.2; omega) := by
                  simp [hk]
                simp only [hi0, ↓reduceDIte, hget]
                split_ifs <;> rfl
          rw [hspec, List.flatMap_cons, List.flatMap_map]
          have htail : ((innsqOriginSpec cs).flatMap fun p =>
              if p.1 then
                (List.replicate n (extractMarkedBlock (markAt (.hash :: cs) p.2.succ))).flatten
              else [.hash]) =
              (innsqOriginSpec cs).flatMap fun p =>
                if p.1 then (List.replicate n (extractMarkedBlock (markAt cs p.2))).flatten
                else [.hash] := by
            refine List.flatMap_congr fun p hp => ?_
            cases hbool : p.1 with
            | false => rfl
            | true =>
              have hne : cs[p.2] ≠ .hash := innsqOriginSpec_true_ne_hash hp hbool
              rw [extractMarkedBlock_markAt (.hash :: cs) p.2.succ (by simpa using hne),
                extractMarkedBlock_markAt cs p.2 hne]
              simp
          have hlhs : List.intercalate [InnsqAlpha.hash]
              ((splitHash (.hash :: cs)).map fun blk => (List.replicate n blk).flatten) =
              .hash :: List.intercalate [InnsqAlpha.hash]
                ((splitHash cs).map fun blk => (List.replicate n blk).flatten) := by
            cases hs : splitHash cs with
            | nil => exact absurd hs (splitHash_ne_nil cs)
            | cons b bs =>
              simp [splitHash, hs, List.intercalate, List.flatten_replicate_nil]
          rw [hlhs, hih, ← htail]; rfl
        · let blk := (c :: cs).takeWhile (fun x => decide (x ≠ .hash))
          let rest := (c :: cs).dropWhile (fun x => decide (x ≠ .hash))
          have hsplit_eq : c :: cs = blk ++ rest :=
            (List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ .hash)) (l := c :: cs)).symm
          have hblk_cons : blk = c :: cs.takeWhile (fun x => decide (x ≠ .hash)) := by
            simp [blk, hc_hash]
          have hblk_ne : blk ≠ [] := by rw [hblk_cons]; exact List.cons_ne_nil _ _
          have hblk_no_hash : .hash ∉ blk := fun hm => by
            have := mem_takeWhile_eq_true hm; simp at this
          have hblk_eq : extractMarkedBlock (markAt (c :: cs) ⟨0, by simp⟩) = blk := by
            rw [extractMarkedBlock_markAt (c :: cs) ⟨0, by simp⟩ (by simpa using hc_hash),
              hblk_cons]
            rfl
          cases hrest : rest with
          | nil =>
            have hu_eq : c :: cs = blk := by rw [hsplit_eq, hrest, List.append_nil]
            have hsh : splitHash (c :: cs) = [blk] := by
              rw [hu_eq]
              have := splitHash_append_no_hash (v := []) hblk_no_hash
              simpa [splitHash] using this
            have hspec : innsqOriginSpec (c :: cs) = [(true, ⟨0, by simp⟩)] := by
              have hfin : List.finRange (c :: cs).length =
                  ⟨0, by simp⟩ :: (List.finRange cs.length).map Fin.succ := List.finRange_succ
              rw [innsqOriginSpec, hfin, List.flatMap_cons, List.flatMap_map]
              rw [List.flatMap_eq_nil_iff.2]
              · rw [List.append_nil]
                cases c with | hash => exact absurd rfl hc_hash | a => rfl | b => rfl
              · intro i _
                have hmem1 : (c :: cs)[i.succ] ∈ blk :=
                  hu_eq ▸ List.getElem_mem (l := c :: cs) i.succ.2
                have hne1 : (c :: cs)[i.succ] ≠ .hash := fun h => hblk_no_hash (h ▸ hmem1)
                have hmem2 : (c :: cs)[i.1]'(by have := i.2; simp) ∈ blk :=
                  hu_eq ▸ List.getElem_mem (l := c :: cs) (by have := i.2; simp)
                have hne2 : (c :: cs)[i.1]'(by have := i.2; simp) ≠ .hash :=
                  fun h => hblk_no_hash (h ▸ hmem2)
                cases hc1 : (c :: cs)[i.succ] with
                | hash => exact absurd hc1 hne1
                | a => simp [hne2]
                | b => simp [hne2]
            rw [hsh, hspec]
            simp only [List.map_singleton, List.intercalate, List.intersperse_singleton,
              List.flatten_singleton, List.flatMap_singleton, ↓reduceIte, hblk_eq]
          | cons r rs =>
            have hr_hash : r = .hash := by
              have hnot := head_dropWhile_eq_false (p := fun x : InnsqAlpha => decide (x ≠ .hash))
                (show (c :: cs).dropWhile (fun x : InnsqAlpha => decide (x ≠ .hash)) = r :: rs from
                  hrest)
              simpa using hnot
            subst hr_hash
            have hu_eq : c :: cs = blk ++ .hash :: rs := by rw [hsplit_eq, hrest]
            have hsh : splitHash (c :: cs) = blk :: splitHash rs := by
              rw [hu_eq, splitHash_append_hash hblk_no_hash]
            have hblk_pos : 0 < blk.length := List.length_pos_of_ne_nil hblk_ne
            have hlen_hu : (c :: cs).length = blk.length + (rs.length + 1) := by
              have := congrArg List.length hu_eq; simpa [List.length_append] using this
            have hih := ih (.hash :: rs) (by
              simp only [List.length_cons] at hu hlen_hu ⊢; omega)
            have hget_left : ∀ (k : ℕ) (hk : k < blk.length),
                (c :: cs)[k]'(by omega) = blk[k]'hk := fun k hk => by
              have h1 : (c :: cs)[k]? = (blk ++ .hash :: rs)[k]? := congrArg (·[k]?) hu_eq
              rw [List.getElem?_eq_getElem (by omega),
                List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at h1
              exact Option.some.inj h1
            have hget_right : ∀ (k : ℕ) (hk : k < (.hash :: rs).length),
                (c :: cs)[blk.length + k]'(by simp only [List.length_cons] at hk; omega) =
                  (.hash :: rs)[k]'hk := fun k hk => by
              have h1 : (c :: cs)[blk.length + k]? = (blk ++ .hash :: rs)[blk.length + k]? :=
                congrArg (·[blk.length + k]?) hu_eq
              rw [List.getElem?_eq_getElem (by simp only [List.length_cons] at hk; omega),
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem hk] at h1
              exact Option.some.inj h1
            have hspec : innsqOriginSpec (c :: cs) =
                (true, ⟨0, by simp⟩) ::
                  (innsqOriginSpec (.hash :: rs)).map fun p =>
                    (p.1, ⟨blk.length + p.2.1, by
                      have := p.2.2; simp only [List.length_cons] at this; omega⟩) := by
              have hfin : (List.finRange (c :: cs).length) =
                  (List.finRange blk.length).map (fun i => ⟨i.1, by have := i.2; omega⟩) ++
                  (List.finRange (.hash :: rs).length).map (fun i => ⟨blk.length + i.1, by
                    have := i.2; simp only [List.length_cons] at this; omega⟩) := by
                refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
                by_cases hlt : k < blk.length
                · rw [List.getElem_append_left (by simp [hlt])]; exact Fin.ext (by simp)
                · rw [List.getElem_append_right (by simp; omega)]; exact Fin.ext (by simp; omega)
              rw [innsqOriginSpec, hfin, List.flatMap_append, List.flatMap_map, List.flatMap_map]
              have hpart1 : ((List.finRange blk.length).flatMap fun i =>
                  let idx : Fin (c :: cs).length := ⟨i.1, by have := i.2; omega⟩
                  match (c :: cs)[idx] with
                  | .hash => [(false, idx)]
                  | .a | .b =>
                    if h : idx.1 = 0 then [(true, idx)]
                    else if (c :: cs)[idx.1 - 1] = .hash then [(true, idx)]
                    else []) = [(true, ⟨0, by simp⟩)] := by
                let bs0 := cs.takeWhile (fun x => decide (x ≠ .hash))
                have hbs0_len : blk.length = bs0.length + 1 := by simp [hblk_cons, bs0]
                have hfin1 : List.finRange blk.length =
                    ⟨0, hblk_pos⟩ ::
                      (List.finRange bs0.length).map fun i => ⟨i.1 + 1, by omega⟩ := by
                  refine List.ext_getElem (by simp [hbs0_len]) fun k hk1 hk2 => ?_
                  cases k with
                  | zero => exact Fin.ext (by simp)
                  | succ k => exact Fin.ext (by simp)
                rw [hfin1, List.flatMap_cons, List.flatMap_map]
                have hrest1 : ((List.finRange bs0.length).flatMap fun i =>
                    let idx : Fin (c :: cs).length := ⟨i.1 + 1, by omega⟩
                    match (c :: cs)[idx] with
                    | .hash => [(false, idx)]
                    | .a | .b =>
                      if h : idx.1 = 0 then [(true, idx)]
                      else if (c :: cs)[idx.1 - 1] = .hash then [(true, idx)]
                      else []) = [] := by
                  rw [List.flatMap_eq_nil_iff]
                  intro i _
                  have hi1 : i.1 + 1 < blk.length := by omega
                  have hi0 : i.1 < blk.length := by omega
                  have hne1 : (c :: cs)[i.1 + 1]'(by omega) ≠ .hash := fun h =>
                    hblk_no_hash (by rw [← h, hget_left (i.1 + 1) hi1]; exact List.getElem_mem hi1)
                  have hne2 : (c :: cs)[i.1]'(by omega) ≠ .hash := fun h =>
                    hblk_no_hash (by rw [← h, hget_left i.1 hi0]; exact List.getElem_mem hi0)
                  dsimp only
                  cases hc1 : (c :: cs)[i.1 + 1]'(by omega) with
                  | hash => exact absurd hc1 hne1
                  | a => simp [hne2]
                  | b => simp [hne2]
                change _ ++ ((List.finRange bs0.length).flatMap _) = _
                rw [hrest1, List.append_nil]
                cases c with | hash => exact absurd rfl hc_hash | a => rfl | b => rfl
              have hpart2 : ((List.finRange (.hash :: rs).length).flatMap fun i =>
                  let idx : Fin (c :: cs).length := ⟨blk.length + i.1, by
                    have := i.2; simp only [List.length_cons] at this; omega⟩
                  match (c :: cs)[idx] with
                  | .hash => [(false, idx)]
                  | .a | .b =>
                    if h : idx.1 = 0 then [(true, idx)]
                    else if (c :: cs)[idx.1 - 1] = .hash then [(true, idx)]
                    else []) =
                  (innsqOriginSpec (.hash :: rs)).map fun p =>
                    (p.1, ⟨blk.length + p.2.1, by
                      have := p.2.2; simp only [List.length_cons] at this; omega⟩) := by
                rw [innsqOriginSpec, List.map_flatMap]
                refine List.flatMap_congr fun i _ => ?_
                have hget := hget_right i.1 i.2
                dsimp only
                rw [show (c :: cs)[(⟨blk.length + i.1, _⟩ : Fin (c :: cs).length)] =
                    (.hash :: rs)[i] from hget]
                cases hci : (.hash :: rs)[i] with
                | hash => rfl
                | a =>
                  have hi0 : i.1 ≠ 0 := by intro h0; simp [h0] at hci
                  have hprev : (c :: cs)[blk.length + i.1 - 1]'(by
                      have := i.2; simp only [List.length_cons] at this; omega) =
                      (.hash :: rs)[i.1 - 1]'(by have := i.2; omega) := by
                    have := hget_right (i.1 - 1) (by have := i.2; omega)
                    simpa [show blk.length + (i.1 - 1) = blk.length + i.1 - 1 by omega] using this
                  have hne0 : blk.length + i.1 ≠ 0 := by omega
                  simp only [hi0, hne0, ↓reduceDIte, hprev]
                  split_ifs <;> rfl
                | b =>
                  have hi0 : i.1 ≠ 0 := by intro h0; simp [h0] at hci
                  have hprev : (c :: cs)[blk.length + i.1 - 1]'(by
                      have := i.2; simp only [List.length_cons] at this; omega) =
                      (.hash :: rs)[i.1 - 1]'(by have := i.2; omega) := by
                    have := hget_right (i.1 - 1) (by have := i.2; omega)
                    simpa [show blk.length + (i.1 - 1) = blk.length + i.1 - 1 by omega] using this
                  have hne0 : blk.length + i.1 ≠ 0 := by omega
                  simp only [hi0, hne0, ↓reduceDIte, hprev]
                  split_ifs <;> rfl
              rw [hpart1, hpart2]; rfl
            rw [hspec, List.flatMap_cons, List.flatMap_map]
            have htail : ((innsqOriginSpec (.hash :: rs)).flatMap fun p =>
                if p.1 then (List.replicate n (extractMarkedBlock (markAt (c :: cs)
                  ⟨blk.length + p.2.1, by
                    have := p.2.2; simp only [List.length_cons] at this; omega⟩))).flatten
                else [.hash]) =
                (innsqOriginSpec (.hash :: rs)).flatMap fun p =>
                  if p.1 then
                    (List.replicate n (extractMarkedBlock (markAt (.hash :: rs) p.2))).flatten
                  else [.hash] := by
              refine List.flatMap_congr fun p hp => ?_
              cases hbool : p.1 with
              | false => rfl
              | true =>
                have hne : (.hash :: rs)[p.2] ≠ .hash := innsqOriginSpec_true_ne_hash hp hbool
                have hget := hget_right p.2.1 p.2.2
                rw [extractMarkedBlock_markAt (c :: cs) _ (by simpa [hget] using hne),
                  extractMarkedBlock_markAt (.hash :: rs) p.2 hne]
                have hdrop : (c :: cs).drop (blk.length + p.2.1 + 1) =
                    (.hash :: rs).drop (p.2.1 + 1) := by
                  rw [hu_eq, show blk.length + p.2.1 + 1 = blk.length + (p.2.1 + 1) by omega,
                    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
                    List.nil_append, Nat.add_sub_cancel_left]
                simp [hget, hdrop]
            have hlhs : List.intercalate [InnsqAlpha.hash]
                ((splitHash (c :: cs)).map fun blk => (List.replicate n blk).flatten) =
                (List.replicate n blk).flatten ++
                  List.intercalate [InnsqAlpha.hash]
                    ((splitHash (.hash :: rs)).map fun blk => (List.replicate n blk).flatten) := by
              rw [hsh]
              cases hs : splitHash rs with
              | nil => exact absurd hs (splitHash_ne_nil rs)
              | cons b bs =>
                simp [splitHash, hs, List.intercalate, List.flatten_replicate_nil]
            rw [hlhs, hih, ← htail, hblk_eq]; rfl
  exact hgen (w.count .hash) w.length w (le_refl _)

/-- Example `exa:innsq-pebble`: inner squaring belongs to `Pebble 3`. -/
theorem innsq_mem_pebble_three : innsq ∈ Pebble 3 := by
  let countHash : List (Marked InnsqAlpha) → List Unit :=
    List.flatMap fun
      | .inl .hash => [()]
      | .inr .hash => [()]
      | _ => []
  have hcount_eq : ∀ u : List (Marked InnsqAlpha),
      countHash u = List.replicate ((unmark u).count .hash) () := by
    intro u
    induction u with
    | nil => rfl
    | cons x xs ih =>
      rcases x with (c | c) <;> cases c
      · simp [countHash, unmark_eq_map, ih]
      · simp [countHash, unmark_eq_map, ih]
      · simp [countHash, unmark_eq_map, ih, List.replicate_succ]
      · simp [countHash, unmark_eq_map, ih]
      · simp [countHash, unmark_eq_map, ih]
      · simp [countHash, unmark_eq_map, ih, List.replicate_succ]
  let g : Bool → List (Marked InnsqAlpha) → List InnsqAlpha
    | true => blind countHash (fun _ => extractMarkedBlock)
    | false => fun u => if u = [] then [] else [.hash]
  have hg_mem : ∀ b : Bool, g b ∈ Pebble 2 := by
    intro b
    cases b with
    | false =>
      refine Pebble.mono_le (show 0 ≤ 2 by decide) ?_
      refine ⟨IsRegularFun.const_of_ne_nil [InnsqAlpha.hash], ?_⟩
      refine (Set.finite_singleton ([] : List InnsqAlpha) |>.union
        (Set.finite_singleton ([InnsqAlpha.hash] : List InnsqAlpha))).subset ?_
      rintro y ⟨u, rfl⟩; by_cases hu : u = [] <;> simp [g, hu]
    | true =>
      refine Blind.subset_pebble ?_
      refine ⟨Unit, inferInstance, countHash, fun _ => extractMarkedBlock,
        IsRegularFun.flatMap _, fun _ => isRegularFun_extractMarkedBlock.mem_blind_one, rfl⟩
  refine ⟨Bool, inferInstance, innsqOriginSpec, g, isRegularOriginFun_innsqOriginSpec, hg_mem, ?_⟩
  funext w
  rw [innsq_eq_pebble_spec w, pebble_eq_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  cases p.1 with
  | false => simp [g, markAt_ne_nil]
  | true =>
    simp only [g, blind_eq_flatMap, hcount_eq, unmark_markAt, ↓reduceIte]
    have hrep : ∀ (k : ℕ) (v : List InnsqAlpha),
        (List.replicate k ()).flatMap (fun _ => v) = (List.replicate k v).flatten := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    exact (hrep _ _).symm

end Papers.arxiv_2301_09234
