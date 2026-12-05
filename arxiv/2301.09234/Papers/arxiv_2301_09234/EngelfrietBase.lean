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

public import Papers.arxiv_2301_09234.BridgeTheorem
public import Papers.arxiv_2301_09234.HD0LBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Engelfriet's Base Separation and Theorem `thm:engelfrieteries`

This module proves Engelfriet's (1982) Theorem 3.16 (`interp0.image ∉ Image(SO(MTT^1))`) directly
under standard Lean axioms via minimal-tree Ramsey contraction for `TDTT_R` and the HD0L
boundedness theorem `hd0l_not_abSqWord_unbounded`, and combines it with Lemma `lem:engelfrieteries`
(`psiInterp_isDComplete`) and Theorem `thm:bridge` (`bridge_theorem`) to prove Theorem
`thm:engelfrieteries` (`main.tex:927-934`).

## Main definitions

* `Papers.arxiv_2301_09234.iterInputAlpha`, `iterOutputAlpha`: iterated input and output
  alphabets for `Ψ^k(I_0)`.
* `Papers.arxiv_2301_09234.iterInterp`: iterated two-dimensional FO interpretation `Ψ^k(I_0)`.

## Main results

* `Papers.arxiv_2301_09234.interp0_not_mem_imageSOMTTPow_one`: Engelfriet (1982) Theorem 3.16:
  `{(a^m b)^m | m ∈ ℕ} ∉ Image(SO(MTT^1))`.
* `Papers.arxiv_2301_09234.iterInterp_isTwoSorted`: every `iterInterp k` is two-sorted.
* `Papers.arxiv_2301_09234.iterInterp_not_mem_imageSOMTTPow`:
  `(iterInterp k).image ∉ Image(SO(MTT^{k+1}))`.
* `Papers.arxiv_2301_09234.engelfrieteries_theorem`: Theorem `thm:engelfrieteries`
  (`main.tex:927-934`).
-/

public section

namespace Papers.arxiv_2301_09234

universe u v

/-! ## Single-hole tree contexts, `TDTT_R` context evaluation, and `PathElem` monoid -/

private inductive TreeCtx (Γ : RankedAlphabet.{u}) : Type u
  | hole : TreeCtx Γ
  | node (s : Γ.Sym) (idx : Fin (Γ.rank s))
      (sub : Fin (Γ.rank s) → RankedTree Γ) (inner : TreeCtx Γ) : TreeCtx Γ

private def TreeCtx.plug {Γ : RankedAlphabet.{u}} :
    TreeCtx Γ → RankedTree Γ → RankedTree Γ
  | .hole, t => t
  | .node s idx sub inner, t =>
    .node s (fun i => if i = idx then inner.plug t else sub i)

private def TreeCtx.comp {Γ : RankedAlphabet.{u}} :
    TreeCtx Γ → TreeCtx Γ → TreeCtx Γ
  | .hole, C₂ => C₂
  | .node s idx sub inner, C₂ => .node s idx sub (inner.comp C₂)

private theorem TreeCtx.plug_comp {Γ : RankedAlphabet.{u}} (C₁ C₂ : TreeCtx Γ)
    (t : RankedTree Γ) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole => rfl
  | node s idx sub inner ih =>
    simp only [TreeCtx.comp, TreeCtx.plug]
    congr 1; funext i; split_ifs <;> simp [ih]

private theorem TreeCtx.comp_assoc {Γ : RankedAlphabet.{u}} (C₁ C₂ C₃ : TreeCtx Γ) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ with
  | hole => rfl
  | node s idx sub inner ih => simp [TreeCtx.comp, ih]

private def TreeCtx.depth {Γ : RankedAlphabet.{u}} : TreeCtx Γ → ℕ
  | .hole => 0
  | .node _ _ _ inner => inner.depth + 1

private theorem TreeCtx.depth_comp {Γ : RankedAlphabet.{u}} (C₁ C₂ : TreeCtx Γ) :
    (C₁.comp C₂).depth = C₁.depth + C₂.depth := by
  induction C₁ with
  | hole => simp [TreeCtx.comp, TreeCtx.depth]
  | node _ _ _ inner ih => simp [TreeCtx.comp, TreeCtx.depth, ih]; omega

private theorem TreeCtx.size_plug_gt {Γ : RankedAlphabet.{u}} (C : TreeCtx Γ) (t : RankedTree Γ)
    (hd : 1 ≤ C.depth) : t.size < (C.plug t).size := by
  induction C with
  | hole => simp [TreeCtx.depth] at hd
  | node s idx sub inner ih =>
    simp only [TreeCtx.plug, RankedTree.size_node]
    have hmem : (inner.plug t).size ≤
        ((List.finRange (Γ.rank s)).map fun i =>
          (if i = idx then inner.plug t else sub i).size).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨idx, List.mem_finRange idx, by simp only [↓reduceIte]⟩)
    cases inner with
    | hole =>
      simp only [TreeCtx.plug] at hmem ⊢
      omega
    | node s' idx' sub' inner' =>
      have := ih (by simp [TreeCtx.depth])
      omega

private def TreeCtx.iter {Γ : RankedAlphabet.{u}} (C : TreeCtx Γ) : ℕ → TreeCtx Γ
  | 0 => .hole
  | n + 1 => C.comp (C.iter n)

private noncomputable def ctxLookahead {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) : TreeCtx Γ → T.lookahead.Q → T.lookahead.Q
  | .hole, a => a
  | .node s idx sub inner, a =>
    T.lookahead.step s
      (fun i => if i = idx then ctxLookahead T inner a else T.lookahead.run (sub i))

private theorem lookahead_plug {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (C : TreeCtx Γ) (t : RankedTree Γ) :
    T.lookahead.run (C.plug t) = ctxLookahead T C (T.lookahead.run t) := by
  induction C with
  | hole => rfl
  | node s idx sub inner ih =>
    simp only [TreeCtx.plug, BTA.run_node, ctxLookahead]
    congr 1; funext i; split_ifs <;> simp [ih]

private theorem ctxLookahead_comp {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (C₁ C₂ : TreeCtx Γ) (a : T.lookahead.Q) :
    ctxLookahead T (C₁.comp C₂) a = ctxLookahead T C₁ (ctxLookahead T C₂ a) := by
  induction C₁ with
  | hole => rfl
  | node s idx sub inner ih =>
    simp only [TreeCtx.comp, ctxLookahead]
    congr 1; funext i; split_ifs <;> simp [ih]

private noncomputable def dtExprWord {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (label : Δ.Sym → Option AB) (idx : Fin k)
    (onHole : Q → List (Q ⊕ AB)) (onOther : Q → Fin k → List AB) :
    DtExpr Q Δ k → List (Q ⊕ AB) :=
  DtExpr.rec
    (fun q' i => if i = idx then onHole q' else (onOther q' i).map Sum.inr)
    (fun d _ ih =>
      if Δ.rank d = 0 then
        match label d with
        | some c => [.inr c]
        | none => []
      else
        (List.finRange (Δ.rank d)).flatMap ih)

private theorem dtExprWord_yield {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (label : Δ.Sym → Option AB) (idx : Fin k)
    (onHole : Q → List (Q ⊕ AB)) (onOther : Q → Fin k → List AB)
    (f : Q → List AB) (sub : Q → Fin k → RankedTree Δ)
    (hhole : ∀ q', (onHole q').flatMap (Sum.elim f (fun c => [c])) = treeYield label (sub q' idx))
    (hother : ∀ q' i, i ≠ idx → onOther q' i = treeYield label (sub q' i))
    (e : DtExpr Q Δ k) :
    (dtExprWord label idx onHole onOther e).flatMap (Sum.elim f (fun c => [c])) =
      treeYield label (e.eval sub) := by
  induction e with
  | call q' i =>
    rw [DtExpr.eval_call]
    dsimp only [dtExprWord]
    split_ifs with hi
    · subst hi; exact hhole q'
    · rw [hother q' i hi, List.flatMap_map]
      simp
  | node d args ih =>
    rw [DtExpr.eval_node, treeYield_node]
    dsimp only [dtExprWord]
    split_ifs with h0
    · cases label d <;> simp
    · rw [List.flatMap_assoc]
      congr 1; funext c; exact ih c

private theorem dtExprWord_flatMap {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ}
    (label : Δ.Sym → Option AB) (idx : Fin k)
    (onHole₁ onHole₂ : Q → List (Q ⊕ AB)) (onOther : Q → Fin k → List AB)
    (g : Q → List (Q ⊕ AB))
    (hhole : ∀ q', (onHole₁ q').flatMap (Sum.elim g (fun c => [.inr c])) = onHole₂ q')
    (e : DtExpr Q Δ k) :
    (dtExprWord label idx onHole₁ onOther e).flatMap (Sum.elim g (fun c => [.inr c])) =
      dtExprWord label idx onHole₂ onOther e := by
  induction e with
  | call q' i =>
    dsimp only [dtExprWord]
    split_ifs with hi
    · exact hhole q'
    · induction onOther q' i <;> simp [*]
  | node d args ih =>
    dsimp only [dtExprWord]
    split_ifs with h0
    · cases label d <;> simp
    · rw [List.flatMap_assoc]
      congr 1; funext c; exact ih c

private noncomputable def ctxWord {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) :
    TreeCtx Γ → T.lookahead.Q → T.Q → List (T.Q ⊕ AB)
  | .hole, _, q => [.inl q]
  | .node s idx sub inner, a, q =>
    let lk := fun i => if i = idx then ctxLookahead T inner a else T.lookahead.run (sub i)
    dtExprWord label idx (ctxWord T label inner a)
      (fun q' i => treeYield label (T.eval (sub i) q')) (T.rule q s lk)

private theorem yield_eval_plug {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) (C : TreeCtx Γ) (t : RankedTree Γ)
    (q : T.Q) :
    treeYield label (T.eval (C.plug t) q) =
      (ctxWord T label C (T.lookahead.run t) q).flatMap
        (Sum.elim (fun q' => treeYield label (T.eval t q')) (fun c => [c])) := by
  induction C generalizing q with
  | hole => simp [TreeCtx.plug, ctxWord]
  | node s idx sub inner ih =>
    simp only [TreeCtx.plug, TDTT_R.eval_node, ctxWord]
    have hlk : (fun i => T.lookahead.run (if i = idx then inner.plug t else sub i)) =
        fun i => if i = idx then ctxLookahead T inner (T.lookahead.run t)
          else T.lookahead.run (sub i) := by
      funext i; split_ifs <;> simp [lookahead_plug]
    rw [hlk]
    refine (dtExprWord_yield label idx (ctxWord T label inner (T.lookahead.run t))
      (fun q' i => treeYield label (T.eval (sub i) q'))
      (fun q' => treeYield label (T.eval t q'))
      (fun q' i => T.eval (if i = idx then inner.plug t else sub i) q')
      (fun q' => by simp [ih q'])
      (fun q' i hi => by simp [hi])
      (T.rule q s _)).symm

private theorem ctxWord_comp {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) (C₁ C₂ : TreeCtx Γ)
    (a : T.lookahead.Q) (q : T.Q) :
    ctxWord T label (C₁.comp C₂) a q =
      (ctxWord T label C₁ (ctxLookahead T C₂ a) q).flatMap
        (Sum.elim (ctxWord T label C₂ a) (fun c => [.inr c])) := by
  induction C₁ generalizing q with
  | hole => simp [TreeCtx.comp, ctxWord]
  | node s idx sub inner ih =>
    simp only [TreeCtx.comp, ctxWord, ctxLookahead_comp]
    exact (dtExprWord_flatMap label idx
      (ctxWord T label inner (ctxLookahead T C₂ a))
      (ctxWord T label (inner.comp C₂) a)
      (fun q' i => treeYield label (T.eval (sub i) q'))
      (ctxWord T label C₂ a)
      (fun q' => (ih q').symm)
      (T.rule q s _)).symm

/-- Capped-at-2 transfer matrix + terminal-emission bit for a context `C` at look-ahead `a`. -/
private structure PathElem (Q : Type) where
  cnt : Q → Q → Fin 3
  emits : Q → Bool

private noncomputable instance instFintypePathElem (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype (PathElem Q) :=
  Fintype.ofEquiv ((Q → Q → Fin 3) × (Q → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.cnt, e.emits)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def cap2 (n : ℕ) : Fin 3 :=
  ⟨min 2 n, by omega⟩

private theorem cap2_add (a b : ℕ) : cap2 (a + b) = cap2 ((cap2 a).1 + (cap2 b).1) := by
  apply Fin.ext; dsimp only [cap2]; omega

private theorem cap2_mul (a b : ℕ) : cap2 (a * b) = cap2 ((cap2 a).1 * (cap2 b).1) := by
  apply Fin.ext; dsimp only [cap2]
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · by_cases ha1 : a = 1
      · subst ha1; simp
      · by_cases hb1 : b = 1
        · subst hb1; simp
        · have ha2 : 2 ≤ a := by omega
          have hb2 : 2 ≤ b := by omega
          have h1 : 2 ≤ a * b := by nlinarith
          have h2 : min 2 a = 2 := by omega
          have h3 : min 2 b = 2 := by omega
          rw [h2, h3]; omega

private noncomputable def PathElem.mul {Q : Type} [Fintype Q] (e₁ e₂ : PathElem Q) :
    PathElem Q where
  cnt q r := cap2 (∑ x : Q, (e₁.cnt q x).1 * (e₂.cnt x r).1)
  emits q := e₁.emits q || decide (∃ x : Q, 1 ≤ (e₁.cnt q x).1 ∧ e₂.emits x = true)

private noncomputable def ctxMat {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) (C : TreeCtx Γ) (a : T.lookahead.Q) :
    PathElem T.Q where
  cnt q r := cap2 ((ctxWord T label C a q).count (.inl r))
  emits q := decide (∃ c : AB, .inr c ∈ ctxWord T label C a q)

private theorem cap2_sum {Q : Type} [Fintype Q] (f g : Q → ℕ)
    (h : ∀ x, cap2 (f x) = cap2 (g x)) : cap2 (∑ x : Q, f x) = cap2 (∑ x : Q, g x) := by
  classical
  suffices ∀ s : Finset Q, cap2 (∑ x ∈ s, f x) = cap2 (∑ x ∈ s, g x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cap2_add, h a, ih, ← cap2_add]

private theorem ctxMat_comp {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) (C₁ C₂ : TreeCtx Γ) (a : T.lookahead.Q) :
    ctxMat T label (C₁.comp C₂) a =
      (ctxMat T label C₁ (ctxLookahead T C₂ a)).mul (ctxMat T label C₂ a) := by
  classical
  have hcnt_flat : ∀ (l : List (T.Q ⊕ AB)) (r : T.Q),
      (l.flatMap (Sum.elim (ctxWord T label C₂ a) (fun c => [.inr c]))).count (.inl r) =
        ∑ x : T.Q, l.count (.inl x) * (ctxWord T label C₂ a x).count (.inl r) := by
    intro l r
    induction l with
    | nil => simp
    | cons u us ih =>
      cases u with
      | inl y =>
        simp only [List.flatMap_cons, Sum.elim_inl, List.count_append, ih, List.count_cons,
          beq_iff_eq, Sum.inl.injEq]
        have hsum : ∑ x : T.Q, (us.count (.inl x) + if y = x then 1 else 0) *
            (ctxWord T label C₂ a x).count (.inl r) =
            (∑ x : T.Q, us.count (.inl x) * (ctxWord T label C₂ a x).count (.inl r)) +
              (ctxWord T label C₂ a y).count (.inl r) := by
          simp_rw [Nat.add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single y]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hsum, Nat.add_comm]
      | inr c =>
        simp only [List.flatMap_cons, Sum.elim_inr, List.count_append, ih, List.count_cons]
        simp
  cases hmat1 : ctxMat T label (C₁.comp C₂) a
  cases hmat2 : (ctxMat T label C₁ (ctxLookahead T C₂ a)).mul (ctxMat T label C₂ a)
  congr 1
  · funext q r
    have h1 := congrArg (fun e => e.cnt q r) hmat1
    have h2 := congrArg (fun e => e.cnt q r) hmat2
    dsimp only [ctxMat, PathElem.mul] at h1 h2
    rw [← h1, ← h2, ctxWord_comp, hcnt_flat]
    refine cap2_sum _ _ fun x => ?_
    rw [cap2_mul, ← cap2_mul]
  · funext q
    have h1 := congrArg (fun e => e.emits q) hmat1
    have h2 := congrArg (fun e => e.emits q) hmat2
    dsimp only [ctxMat, PathElem.mul] at h1 h2
    rw [← h1, ← h2, ctxWord_comp]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_flatMap, cap2]
    constructor
    · rintro ⟨c, u, hu, hcu⟩
      cases u with
      | inl x =>
        right
        refine ⟨x, ?_, c, hcu⟩
        have hpos : 0 < (ctxWord T label C₁ (ctxLookahead T C₂ a) q).count (.inl x) :=
          List.count_pos_iff.2 hu
        omega
      | inr c' =>
        simp only [Sum.elim_inr, List.mem_singleton, Sum.inr.injEq] at hcu
        left; exact ⟨c', hu⟩
    · rintro (⟨c, hc⟩ | ⟨x, hx, c, hc⟩)
      · exact ⟨c, .inr c, hc, by simp⟩
      · have hpos : 0 < (ctxWord T label C₁ (ctxLookahead T C₂ a) q).count (.inl x) := by omega
        exact ⟨c, .inl x, List.count_pos_iff.1 hpos, hc⟩

/-! ## Finite Ramsey theorem for monochromatic triangles and active-depth bound -/

private def ramsey3 : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * (ramsey3 c - 1) + 2

private theorem ramsey3_ge_two (c : ℕ) : 2 ≤ ramsey3 c := by
  cases c <;> simp [ramsey3]

private theorem exists_mono_triangle {C : Type*} [Fintype C] :
    ∀ {n : ℕ} (col : Fin n → Fin n → C), ramsey3 (Fintype.card C) ≤ n →
      ∃ i j k : Fin n, i < j ∧ j < k ∧ col i j = col j k ∧ col j k = col i k := by
  classical
  suffices ∀ (k : ℕ) (S : Finset C) (hS : S.card = k) {n : ℕ}
      (col : Fin n → Fin n → C) (hcol : ∀ i j, i < j → col i j ∈ S),
      ramsey3 k ≤ n →
      ∃ i j k' : Fin n, i < j ∧ j < k' ∧ col i j = col j k' ∧ col j k' = col i k' by
    intro n col hn
    exact this (Fintype.card C) Finset.univ rfl col (fun _ _ _ => Finset.mem_univ _) hn
  intro k
  induction k with
  | zero =>
    intro S hS n col hcol hn
    have h2 : 2 ≤ n := le_trans (ramsey3_ge_two 0) hn
    have hmem := hcol ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    rw [Finset.card_eq_zero.1 hS] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  | succ k ih =>
    intro S hS n col hcol hn
    have hn2 : 2 ≤ n := le_trans (ramsey3_ge_two (k + 1)) hn
    let v0 : Fin n := ⟨0, by omega⟩
    let rest : Finset (Fin n) := Finset.univ.erase v0
    have hrest_card : rest.card = n - 1 := by simp [rest]
    let fiber : C → Finset (Fin n) := fun c => rest.filter (fun j => col v0 j = c)
    have hsum : ∑ c ∈ S, (fiber c).card = rest.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hj, _⟩; exact hj
        · intro hj
          have hlt : v0 < j := by
            have hne : j ≠ v0 := (Finset.mem_erase.1 hj).1
            change (0 : ℕ) < j.1
            have : j.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
            omega
          exact ⟨col v0 j, hcol v0 j hlt, hj, rfl⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.2 fun j hj1 hj2 =>
          hne ((Finset.mem_filter.1 hj1).2.symm.trans (Finset.mem_filter.1 hj2).2)
    have hex_c : ∃ c ∈ S, ramsey3 k ≤ (fiber c).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ c ∈ S, (fiber c).card ≤ ∑ _c ∈ S, (ramsey3 k - 1) :=
        Finset.sum_le_sum fun c hc => by have := hall c hc; omega
      simp only [Finset.sum_const, smul_eq_mul, hS] at hle
      rw [hsum, hrest_card] at hle
      simp only [ramsey3] at hn
      omega
    rcases hex_c with ⟨c, hcS, hfc⟩
    by_cases hhit : ∃ x ∈ fiber c, ∃ y ∈ fiber c, x < y ∧ col x y = c
    · rcases hhit with ⟨x, hx, y, hy, hxy, hcolxy⟩
      have hxv : v0 < x := by
        have hne : x ≠ v0 := (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1
        change (0 : ℕ) < x.1
        have : x.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
        omega
      have hcx : col v0 x = c := (Finset.mem_filter.1 hx).2
      have hcy : col v0 y = c := (Finset.mem_filter.1 hy).2
      exact ⟨v0, x, y, hxv, hxy, by rw [hcx, hcolxy], by rw [hcolxy, hcy]⟩
    · push Not at hhit
      let m := (fiber c).card
      let emb : Fin m ↪o Fin n := (fiber c).orderEmbOfFin rfl
      have hsub_col : ∀ i j : Fin m, i < j → col (emb i) (emb j) ∈ S.erase c := by
        intro i j hij
        have hi : emb i ∈ fiber c := (fiber c).orderEmbOfFin_mem rfl i
        have hj : emb j ∈ fiber c := (fiber c).orderEmbOfFin_mem rfl j
        have hlt : emb i < emb j := emb.strictMono hij
        exact Finset.mem_erase.2 ⟨hhit (emb i) hi (emb j) hj hlt, hcol _ _ hlt⟩
      have hcard' : (S.erase c).card = k := by
        rw [Finset.card_erase_of_mem hcS, hS]; omega
      rcases ih (S.erase c) hcard' (fun i j => col (emb i) (emb j)) hsub_col hfc with
        ⟨i, j, k', hij, hjk, h1, h2⟩
      exact ⟨emb i, emb j, emb k', emb.strictMono hij, emb.strictMono hjk, h1, h2⟩

private noncomputable def dtExprCalled {Q : Type} [DecidableEq Q] {Δ : RankedAlphabet.{v}}
    {k : ℕ} (i : Fin k) : DtExpr Q Δ k → Finset Q :=
  DtExpr.rec
    (fun q' j => if j = i then {q'} else ∅)
    (fun d _ ih => if Δ.rank d = 0 then ∅ else Finset.univ.biUnion ih)

private noncomputable def dtExprWeight {Q : Type} {Δ : RankedAlphabet.{v}} {k : ℕ} :
    DtExpr Q Δ k → ℕ :=
  DtExpr.rec
    (fun _ _ => 1)
    (fun d _ ih => if Δ.rank d = 0 then 1 else ∑ c : Fin (Δ.rank d), ih c)

private theorem sum_map_finRange : ∀ {n : ℕ} (f : Fin n → ℕ),
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      sum_map_finRange (f ∘ Fin.succ)]
    rfl

private theorem yield_dtExpr_length_le {Q : Type} [DecidableEq Q] {Δ : RankedAlphabet.{v}}
    {k : ℕ} (label : Δ.Sym → Option AB) (sub : Q → Fin k → RankedTree Δ) (C : ℕ)
    (e : DtExpr Q Δ k)
    (hsub : ∀ i q', q' ∈ dtExprCalled i e → (treeYield label (sub q' i)).length ≤ C) :
    (treeYield label (e.eval sub)).length ≤ dtExprWeight e * max 1 C := by
  induction e with
  | call q' i =>
    rw [DtExpr.eval_call]
    have hmem : q' ∈ dtExprCalled i (.call q' i : DtExpr Q Δ k) := by simp [dtExprCalled]
    have h1 := hsub i q' hmem
    dsimp only [dtExprWeight]
    have h2 : C ≤ max 1 C := le_max_right 1 C
    omega
  | node d args ih =>
    rw [DtExpr.eval_node, treeYield_node]
    dsimp only [dtExprWeight]
    split_ifs with h0
    · cases label d <;> simp
    · have hsum : ((List.finRange (Δ.rank d)).flatMap
          (fun c => treeYield label ((args c).eval sub))).length ≤
          ∑ c : Fin (Δ.rank d), dtExprWeight (args c) * max 1 C := by
        rw [List.length_flatMap, sum_map_finRange]
        refine Finset.sum_le_sum fun c _ => ih c fun i q' hq' => hsub i q' ?_
        dsimp only [dtExprCalled]
        simp only [h0, ↓reduceIte]
        exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, hq'⟩
      rw [← Finset.sum_mul] at hsum
      exact hsum

private theorem mem_dtExprCalled_iff {Q : Type} [DecidableEq Q] {Δ : RankedAlphabet.{v}} {k : ℕ}
    (label : Δ.Sym → Option AB) (idx : Fin k) (onOther : Q → Fin k → List AB)
    (e : DtExpr Q Δ k) (q' : Q) :
    q' ∈ dtExprCalled idx e ↔
      .inl q' ∈ dtExprWord label idx (fun r => [.inl r]) onOther e := by
  induction e with
  | call r j =>
    dsimp only [dtExprCalled, dtExprWord]
    split_ifs with hj
    · simp
    · simp
  | node d args ih =>
    dsimp only [dtExprCalled, dtExprWord]
    split_ifs with h0
    · cases label d <;> simp
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_flatMap,
        List.mem_finRange]
      exact exists_congr fun c => ih c

private def HasActiveChain {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) :
    ℕ → RankedTree Γ → Finset T.Q → Prop
  | 0, t, S => ∃ q ∈ S, treeYield label (T.eval t q) ≠ []
  | d + 1, .node s ch, S =>
    ∃ i : Fin (Γ.rank s),
      HasActiveChain T label d (ch i)
        (S.biUnion fun q => dtExprCalled i (T.rule q s (fun j => T.lookahead.run (ch j))))

private theorem length_le_of_not_hasActiveChain {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) (B : ℕ) (hB1 : 1 ≤ B)
    (hB : ∀ q s lk, dtExprWeight (T.rule q s lk) ≤ B) :
    ∀ (d : ℕ) (t : RankedTree Γ) (S : Finset T.Q),
      ¬ HasActiveChain T label d t S →
        ∀ q ∈ S, (treeYield label (T.eval t q)).length ≤ B ^ d := by
  intro d
  induction d with
  | zero =>
    intro t S hno q hq
    have hnil : treeYield label (T.eval t q) = [] := by
      by_contra hne; exact hno ⟨q, hq, hne⟩
    simp [hnil]
  | succ d ih =>
    intro t S hno q hq
    cases t with
    | node s ch =>
      rw [TDTT_R.eval_node]
      let lk := fun j => T.lookahead.run (ch j)
      have hchild : ∀ i q', q' ∈ dtExprCalled i (T.rule q s lk) →
          (treeYield label (T.eval (ch i) q')).length ≤ B ^ d := by
        intro i q' hq'
        have hno_i : ¬ HasActiveChain T label d (ch i)
            (S.biUnion fun r => dtExprCalled i (T.rule r s lk)) :=
          fun hc => hno ⟨i, hc⟩
        exact ih (ch i) _ hno_i q' (Finset.mem_biUnion.2 ⟨q, hq, hq'⟩)
      have h1 := yield_dtExpr_length_le label (fun q' i => T.eval (ch i) q') (B ^ d)
        (T.rule q s lk) hchild
      have hmax : max 1 (B ^ d) = B ^ d := max_eq_right (Nat.one_le_pow d B hB1)
      rw [hmax] at h1
      calc (treeYield label ((T.rule q s lk).eval (fun q' i => T.eval (ch i) q'))).length
          ≤ dtExprWeight (T.rule q s lk) * B ^ d := h1
        _ ≤ B * B ^ d := Nat.mul_le_mul_right _ (hB q s lk)
        _ = B ^ (d + 1) := (pow_succ' B d).symm

private theorem extract_step_chain {Γ : RankedAlphabet.{u}} {Δ : RankedAlphabet.{v}}
    (T : TDTT_R Γ Δ) (label : Δ.Sym → Option AB) :
    ∀ (d : ℕ) (t : RankedTree Γ) (S : Finset T.Q),
      HasActiveChain T label d t S →
      ∃ (steps : Fin d → TreeCtx Γ) (subs : Fin (d + 1) → RankedTree Γ),
        subs 0 = t ∧
        (∀ i : Fin d, (steps i).depth = 1 ∧ (steps i).plug (subs i.succ) = subs i.castSucc) ∧
        (∃ q ∈ S, ∃ r : T.Q,
          .inl r ∈ ctxWord T label
            ((List.finRange d).foldr (fun i acc => (steps i).comp acc) .hole)
            (T.lookahead.run (subs (Fin.last d))) q ∧
          treeYield label (T.eval (subs (Fin.last d)) r) ≠ []) := by
  intro d
  induction d with
  | zero =>
    intro t S ⟨q, hq, hne⟩
    refine ⟨Fin.elim0, fun _ => t, rfl, fun i => Fin.elim0 i, q, hq, q, ?_, hne⟩
    simp [ctxWord]
  | succ d ih =>
    intro t S hact
    cases t with
    | node s ch =>
      rcases hact with ⟨idx, hsub⟩
      let lk := fun j => T.lookahead.run (ch j)
      let S' := S.biUnion fun q => dtExprCalled idx (T.rule q s lk)
      rcases ih (ch idx) S' hsub with
        ⟨steps', subs', hsub0, hsteps', q', hq'S', r, hr_mem, hr_ne⟩
      rcases Finset.mem_biUnion.1 hq'S' with ⟨q, hqS, hq'_called⟩
      let step0 : TreeCtx Γ := .node s idx ch .hole
      refine ⟨Fin.cons step0 steps', Fin.cons (.node s ch) subs', rfl, ?_, q, hqS, r, ?_, hr_ne⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · refine ⟨rfl, ?_⟩
          simp only [Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, Fin.castSucc_zero,
            step0, TreeCtx.plug, hsub0]
          congr 1; funext j; split_ifs with hj <;> simp [hj]
        · intro j
          simpa using hsteps' j
      · let Ctail := (List.finRange d).foldr (fun i acc => (steps' i).comp acc) .hole
        have hfold : (List.finRange (d + 1)).foldr
            (fun i acc => (Fin.cons (α := fun _ => TreeCtx Γ) step0 steps' i).comp acc) .hole =
            step0.comp Ctail := by
          rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
          rfl
        rw [hfold, ctxWord_comp]
        have hCtail_plug : Ctail.plug (subs' (Fin.last d)) = ch idx := by
          rw [← hsub0]
          suffices ∀ (k : ℕ) (hk : k ≤ d),
              TreeCtx.plug
                (((List.finRange d).drop k).foldr (fun i acc => (steps' i).comp acc) .hole)
                (subs' (Fin.last d)) = subs' ⟨k, by omega⟩ by
            simpa using this 0 (Nat.zero_le d)
          intro k hk
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
          induction m generalizing k with
          | zero =>
            have hkd : k = d := by omega
            subst hkd
            simp [List.drop_eq_nil_of_le, TreeCtx.plug, Fin.last]
          | succ m ihm =>
            have hlt : k < d := by omega
            have hdrop : (List.finRange d).drop k =
                ⟨k, hlt⟩ :: (List.finRange d).drop (k + 1) := by
              rw [List.drop_eq_getElem_cons (by simp; omega)]
              simp
            rw [hdrop, List.foldr_cons, TreeCtx.plug_comp, ihm (k + 1) (by omega) (by omega)]
            exact (hsteps' ⟨k, hlt⟩).2
        have hlk_tail : ctxLookahead T Ctail (T.lookahead.run (subs' (Fin.last d))) =
            T.lookahead.run (ch idx) := by
          rw [← lookahead_plug, hCtail_plug]
        simp only [Fin.cons_last]
        rw [List.mem_flatMap]
        refine ⟨.inl q', ?_, hr_mem⟩
        rw [hlk_tail]
        dsimp only [step0, ctxWord, ctxLookahead]
        have hlk_eq : (fun i => if i = idx then T.lookahead.run (ch idx)
            else T.lookahead.run (ch i)) = lk := by
          funext i; split_ifs with hi <;> simp [lk, hi]
        rw [hlk_eq]
        exact (mem_dtExprCalled_iff label idx _ _ _).1 hq'_called

private theorem idempotent_rel_cycle {Q : Type*} [Finite Q] (Rel : Q → Q → Prop)
    (hidem : ∀ a b, Rel a b ↔ ∃ c, Rel a c ∧ Rel c b) {a b : Q} (hab : Rel a b) :
    ∃ p : Q, Rel a p ∧ Rel p p ∧ Rel p b := by
  rcases nonempty_fintype Q with ⟨_⟩
  have htrans : ∀ x y z, Rel x y → Rel y z → Rel x z :=
    fun x y z h1 h2 => (hidem x z).2 ⟨y, h1, h2⟩
  have hwalk : ∀ m : ℕ, 1 ≤ m → ∀ x y, Rel x y →
      ∃ f : Fin (m + 1) → Q, f 0 = x ∧ f (Fin.last m) = y ∧
        ∀ i : Fin m, Rel (f i.castSucc) (f i.succ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ x y hxy
      cases m with
      | zero =>
        refine ⟨fun i => if i.1 = 0 then x else y, by simp, by simp, fun i => ?_⟩
        simp [hxy]
      | succ m =>
        rcases (hidem x y).1 hxy with ⟨z, hxz, hzy⟩
        rcases ih (Nat.succ_pos m) x z hxz with ⟨f, hf0, hfl, hstep⟩
        refine ⟨Fin.snoc f y, by simp [hf0], by simp, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_castSucc, Fin.snoc_last, hfl] using hzy
        · intro j
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hstep j
  have hreach : ∀ {m : ℕ} (f : Fin (m + 1) → Q),
      (∀ i : Fin m, Rel (f i.castSucc) (f i.succ)) →
      ∀ (i j : Fin (m + 1)), i.1 < j.1 → Rel (f i) (f j) := by
    intro m f hstep i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hij
    induction d generalizing i j with
    | zero =>
      have hidx : i.1 < m := by omega
      have h1 := hstep ⟨i.1, hidx⟩
      have he1 : (⟨i.1, hidx⟩ : Fin m).castSucc = i := Fin.ext rfl
      have he2 : (⟨i.1, hidx⟩ : Fin m).succ = j := Fin.ext (by simp; omega)
      rwa [he1, he2] at h1
    | succ d ih =>
      have hidx : i.1 < m := by omega
      have h1 := hstep ⟨i.1, hidx⟩
      have he1 : (⟨i.1, hidx⟩ : Fin m).castSucc = i := Fin.ext rfl
      rw [he1] at h1
      exact htrans _ _ _ h1 (ih ⟨i.1 + 1, by omega⟩ j (by simp; omega) (by simp; omega))
  let m := Fintype.card Q + 1
  rcases hwalk m (by omega) a b hab with ⟨f, hf0, hfl, hstep⟩
  have hlt : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij, hfeq⟩
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  refine ⟨f i, ?_, ?_, ?_⟩
  · by_cases hi0 : i.1 = 0
    · have : i = 0 := Fin.ext hi0
      rw [this] at hfeq ⊢
      rw [← hf0]
      conv_rhs => rw [hfeq]
      exact hreach f hstep 0 j (by omega)
    · rw [← hf0]
      exact hreach f hstep 0 i (by simp only [Fin.val_zero]; omega)
  · conv_rhs => rw [hfeq]
    exact hreach f hstep i j hlt_ij
  · by_cases hjm : j.1 = m
    · have hj_last : j = Fin.last m := Fin.ext hjm
      conv_rhs => rw [← hfl]
      exact hreach f hstep i (Fin.last m) (by rw [← hj_last]; exact hlt_ij)
    · rw [hfeq, ← hfl]
      exact hreach f hstep j (Fin.last m) (by simp; omega)

/-! ## Engelfriet (1982) Theorem 3.16: `{(a^m b)^m | m ∈ ℕ} ∉ Image(SO(MTT^1))` -/

/-- Engelfriet (1982), Theorem 3.16: the output language `{(a^m b)^m | m ∈ ℕ}` of Example
`exa:interp0` is not in `Image(SO(MTT^1))`. -/
theorem interp0_not_mem_imageSOMTTPow_one : interp0.image ∉ ImageSOMTTPow 1 AB := by
  classical
  intro hmem
  rcases (mem_imageSOMTTPow_iff interp0.image).1 hmem with ⟨Γ, φ, hφ, hrange⟩
  rcases (isSOMTTPow_one_iff φ).1 hφ with ⟨Δ, label, T, hφ_eq⟩
  have hrange_T : Set.range (treeYield label ∘ T.run) = interp0.image := by
    rw [← hrange, hφ_eq]
  let RuleIdx := (q : T.Q) × (s : Γ.Sym) × (Fin (Γ.rank s) → T.lookahead.Q)
  let B : ℕ := 1 + Finset.univ.sup (fun p : RuleIdx => dtExprWeight (T.rule p.1 p.2.1 p.2.2))
  have hB1 : 1 ≤ B := Nat.le_add_right 1 _
  have hB : ∀ q s lk, dtExprWeight (T.rule q s lk) ≤ B := fun q s lk =>
    le_trans (Finset.le_sup (f := fun p : RuleIdx => dtExprWeight (T.rule p.1 p.2.1 p.2.2))
      (Finset.mem_univ ⟨q, s, lk⟩)) (Nat.le_add_left _ 1)
  let Sig := T.lookahead.Q × (T.Q → Bool)
  let sig : RankedTree Γ → Sig := fun t =>
    (T.lookahead.run t, fun q => decide (treeYield label (T.eval t q) ≠ []))
  let R3 : ℕ := ramsey3 (Fintype.card (PathElem T.Q))
  let H : ℕ := Fintype.card Sig * R3
  let m : ℕ := B ^ H + 1
  have hm_mem : abSqWord m ∈ Set.range (treeYield label ∘ T.run) := by
    rw [hrange_T, interp0_image]; exact ⟨m, rfl⟩
  have hex_sz : ∃ sz, ∃ t : RankedTree Γ,
      t.size = sz ∧ treeYield label (T.run t) = abSqWord m := by
    rcases hm_mem with ⟨t, ht⟩
    exact ⟨t.size, t, rfl, ht⟩
  rcases Nat.find_spec hex_sz with ⟨t, ht_sz, ht_out⟩
  have ht_min : ∀ t' : RankedTree Γ,
      treeYield label (T.run t') = abSqWord m → t.size ≤ t'.size :=
    fun t' ht' => by rw [ht_sz]; exact Nat.find_min' hex_sz ⟨t', rfl, ht'⟩
  have hact : HasActiveChain T label H t {T.q₀} := by
    by_contra hno
    have hle := length_le_of_not_hasActiveChain T label B hB1 hB H t {T.q₀} hno T.q₀
      (Finset.mem_singleton_self T.q₀)
    rw [← TDTT_R.run_eq, ht_out, abSqWord_length_eq] at hle
    have hm1 : B ^ H < m := by dsimp only [m]; omega
    nlinarith
  rcases extract_step_chain T label H t {T.q₀} hact with
    ⟨steps, subs, hsub0, hsteps, _, _, _, _, _⟩
  let compRange : (a b : ℕ) → b ≤ H → TreeCtx Γ := fun a b _ =>
    (((List.finRange H).take b).drop a).foldr (fun i acc => (steps i).comp acc) .hole
  have hcompRange_eq : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ H),
      (compRange a b (le_trans hbc hc)).comp (compRange b c hc) = compRange a c hc := by
    intro a b c hab hbc hc
    have hsplit : ((List.finRange H).take c).drop a =
        ((List.finRange H).take b).drop a ++ ((List.finRange H).take c).drop b := by
      have h1 : (List.finRange H).take c =
          (List.finRange H).take b ++ ((List.finRange H).take c).drop b := by
        conv_lhs =>
          rw [← List.take_append_drop b ((List.finRange H).take c), List.take_take,
            Nat.min_eq_left hbc]
      conv_lhs => rw [h1, List.drop_append]
      have hlen : ((List.finRange H).take b).length = b := by
        simp [Nat.min_eq_left (le_trans hbc hc)]
      rw [hlen, show a - b = 0 by omega, List.drop_zero]
    dsimp only [compRange]
    rw [hsplit, List.foldr_append]
    suffices ∀ (l : List (Fin H)) (C : TreeCtx Γ),
        l.foldr (fun i acc => (steps i).comp acc) C =
          (l.foldr (fun i acc => (steps i).comp acc) .hole).comp C from
      (this _ _).symm
    intro l C
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, ih, TreeCtx.comp_assoc]
  have hcompRange_plug : ∀ a b (hab : a ≤ b) (hb : b ≤ H),
      (compRange a b hb).plug (subs ⟨b, by omega⟩) = subs ⟨a, by omega⟩ := by
    intro a b hab hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a with
    | zero =>
      have hab' : a = b := by omega
      subst hab'
      dsimp only [compRange]
      rw [List.drop_eq_nil_of_le (by simp [Nat.min_eq_left hb])]
      rfl
    | succ d ih =>
      have halt : a < b := by omega
      have haH : a < H := by omega
      have hdrop : ((List.finRange H).take b).drop a =
          ⟨a, haH⟩ :: ((List.finRange H).take b).drop (a + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_take]
      dsimp only [compRange]
      rw [hdrop, List.foldr_cons, TreeCtx.plug_comp, ih (a + 1) (by omega) (by omega)]
      exact (hsteps ⟨a, haH⟩).2
  have hcompRange_depth : ∀ a b (hab : a ≤ b) (hb : b ≤ H),
      (compRange a b hb).depth = b - a := by
    intro a b hab hb
    dsimp only [compRange]
    have hgen : ∀ l : List (Fin H),
        (l.foldr (fun i acc => (steps i).comp acc) .hole).depth = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [TreeCtx.depth_comp, (hsteps x).1, ih]; omega
    rw [hgen]
    simp [Nat.min_eq_left hb]
  have hex_sig : ∃ s0 : Sig,
      R3 ≤ (Finset.univ.filter fun r : Fin (H + 1) => sig (subs r) = s0).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ s0 : Sig,
        (Finset.univ.filter fun r : Fin (H + 1) => sig (subs r) = s0).card = H + 1 := by
      rw [← Finset.card_biUnion]
      · have hu : Finset.univ.biUnion (fun s0 : Sig =>
            Finset.univ.filter fun r : Fin (H + 1) => sig (subs r) = s0) = Finset.univ := by
          ext r; simp
        rw [hu]; simp
      · intro s1 _ s2 _ hne
        exact Finset.disjoint_left.2 fun r hr1 hr2 =>
          hne ((Finset.mem_filter.1 hr1).2.symm.trans (Finset.mem_filter.1 hr2).2)
    have hle : ∑ s0 : Sig,
        (Finset.univ.filter fun r : Fin (H + 1) => sig (subs r) = s0).card ≤
        ∑ _s0 : Sig, (R3 - 1) :=
      Finset.sum_le_sum fun s0 _ => by have := hall s0; omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [hsum] at hle
    have hR3 : 2 ≤ R3 := ramsey3_ge_two _
    have hsig_pos : 1 ≤ Fintype.card Sig := Fintype.card_pos_iff.2 ⟨sig t⟩
    dsimp only [H] at hle
    have : Fintype.card Sig * (R3 - 1) + 1 ≤ Fintype.card Sig * R3 := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have h1 : Fintype.card Sig ≤ Fintype.card Sig * R3 :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  rcases hex_sig with ⟨⟨a, ne⟩, hcard_sig⟩
  let Ssig := Finset.univ.filter fun r : Fin (H + 1) => sig (subs r) = (a, ne)
  let emb : Fin Ssig.card ↪o Fin (H + 1) := Ssig.orderEmbOfFin rfl
  have hemb_sig : ∀ u : Fin Ssig.card, sig (subs (emb u)) = (a, ne) := fun u =>
    (Finset.mem_filter.1 (Ssig.orderEmbOfFin_mem rfl u)).2
  let col : Fin Ssig.card → Fin Ssig.card → PathElem T.Q := fun u v =>
    if _ : u < v then ctxMat T label (compRange (emb u).1 (emb v).1 (Nat.lt_succ_iff.1 (emb v).2)) a
    else ctxMat T label .hole a
  rcases exists_mono_triangle col hcard_sig with ⟨u, v, w, huv, hvw, hcol1, hcol2⟩
  let ri := emb u
  let rj := emb v
  let rk := emb w
  have hij : ri.1 < rj.1 := emb.strictMono huv
  have hjk : rj.1 < rk.1 := emb.strictMono hvw
  have hri_le : ri.1 ≤ H := Nat.lt_succ_iff.1 ri.2
  have hrj_le : rj.1 ≤ H := Nat.lt_succ_iff.1 rj.2
  have hrk_le : rk.1 ≤ H := Nat.lt_succ_iff.1 rk.2
  let Di := compRange 0 ri.1 hri_le
  let Dj := compRange 0 rj.1 hrj_le
  let C₁ := compRange ri.1 rj.1 hrj_le
  let C₂ := compRange rj.1 rk.1 hrk_le
  let C₁₂ := compRange ri.1 rk.1 hrk_le
  let si := subs ri
  let sj := subs rj
  let sk := subs rk
  have hsig_i : sig si = (a, ne) := hemb_sig u
  have hsig_j : sig sj = (a, ne) := hemb_sig v
  have hsig_k : sig sk = (a, ne) := hemb_sig w
  have ha_i : T.lookahead.run si = a := congrArg Prod.fst hsig_i
  have ha_j : T.lookahead.run sj = a := congrArg Prod.fst hsig_j
  have ha_k : T.lookahead.run sk = a := congrArg Prod.fst hsig_k
  have hne_j : ∀ q, (treeYield label (T.eval sj q) ≠ []) ↔ ne q = true := fun q => by
    have h0 := congrFun (congrArg Prod.snd hsig_j) q
    dsimp only [sig] at h0
    rw [← h0, decide_eq_true_iff]
  have hne_k : ∀ q, (treeYield label (T.eval sk q) ≠ []) ↔ ne q = true := fun q => by
    have h0 := congrFun (congrArg Prod.snd hsig_k) q
    dsimp only [sig] at h0
    rw [← h0, decide_eq_true_iff]
  have hplug_Dj : Dj.plug sj = t := by
    have h := hcompRange_plug 0 rj.1 (Nat.zero_le _) hrj_le
    simpa [Dj, sj, hsub0] using h
  have hplug_C₁ : C₁.plug sj = si := by
    simpa [C₁, si, sj] using hcompRange_plug ri.1 rj.1 (le_of_lt hij) hrj_le
  have hplug_C₂ : C₂.plug sk = sj := by
    simpa [C₂, sj, sk] using hcompRange_plug rj.1 rk.1 (le_of_lt hjk) hrk_le
  have hcomp_Di_C₁ : Di.comp C₁ = Dj :=
    hcompRange_eq 0 ri.1 rj.1 (Nat.zero_le _) (le_of_lt hij) hrj_le
  have hcomp_C₁_C₂ : C₁.comp C₂ = C₁₂ :=
    hcompRange_eq ri.1 rj.1 rk.1 (le_of_lt hij) (le_of_lt hjk) hrk_le
  have hlk_C₁ : ctxLookahead T C₁ a = a := by
    conv_lhs => rw [← ha_j]
    rw [← lookahead_plug, hplug_C₁, ha_i]
  have hlk_C₂ : ctxLookahead T C₂ a = a := by
    conv_lhs => rw [← ha_k]
    rw [← lookahead_plug, hplug_C₂, ha_j]
  let E : PathElem T.Q := ctxMat T label C₂ a
  have hmat_C₁ : ctxMat T label C₁ a = E := by
    dsimp only [col] at hcol1
    simp only [huv, hvw, ↓reduceDIte] at hcol1
    exact hcol1
  have hmat_C₁₂ : ctxMat T label C₁₂ a = E := by
    dsimp only [col] at hcol2
    simp only [hvw, lt_trans huv hvw, ↓reduceDIte] at hcol2
    exact hcol2.symm
  have hE_idem : E.mul E = E := by
    calc E.mul E = (ctxMat T label C₁ (ctxLookahead T C₂ a)).mul (ctxMat T label C₂ a) := by
          rw [hlk_C₂, hmat_C₁]
      _ = ctxMat T label (C₁.comp C₂) a := (ctxMat_comp T label C₁ C₂ a).symm
      _ = ctxMat T label C₁₂ a := by rw [hcomp_C₁_C₂]
      _ = E := hmat_C₁₂
  let h_C : (T.Q ⊕ AB) → List (T.Q ⊕ AB) :=
    Sum.elim (ctxWord T label C₂ a) (fun c => [.inr c])
  let τ_k : (T.Q ⊕ AB) → List AB :=
    Sum.elim (fun q => treeYield label (T.eval sk q)) (fun c => [c])
  let w₀ : List (T.Q ⊕ AB) := ctxWord T label Dj a T.q₀
  have hiter_lk : ∀ n : ℕ, T.lookahead.run ((C₂.iter n).plug sk) = a := by
    intro n
    induction n with
    | zero => exact ha_k
    | succ n ih =>
      simp only [TreeCtx.iter, TreeCtx.plug_comp, lookahead_plug, ih, hlk_C₂]
  have hiter_yield : ∀ n q,
      treeYield label (T.eval ((C₂.iter n).plug sk) q) =
        ((hStep h_C)^[n] [.inl q]).flatMap τ_k := by
    intro n
    induction n with
    | zero => intro q; simp [TreeCtx.iter, TreeCtx.plug, τ_k]
    | succ n ih =>
      intro q
      simp only [TreeCtx.iter, TreeCtx.plug_comp]
      rw [yield_eval_plug, hiter_lk n]
      have hf : Sum.elim (fun q' => treeYield label (T.eval ((C₂.iter n).plug sk) q'))
          (fun c => [c]) = fun x => ((hStep h_C)^[n] [x]).flatMap τ_k := by
        funext x
        cases x with
        | inl q' => exact ih q'
        | inr c =>
          have hfix : ∀ m, (hStep h_C)^[m] [.inr c] = [.inr c] := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => simp [Function.iterate_succ_apply, hStep_eq, h_C, ihm]
          simp [hfix, τ_k]
      rw [hf, Function.iterate_succ_apply]
      have h1 : hStep h_C [.inl q] = ctxWord T label C₂ a q := by simp [hStep_eq, h_C]
      rw [h1, hStep_iter_flatMap, List.flatMap_assoc]
  have hiter_ne : ∀ n q,
      (treeYield label (T.eval ((C₂.iter n).plug sk) q) ≠ []) ↔ ne q = true := by
    intro n
    induction n with
    | zero => exact hne_k
    | succ n ih =>
      intro q
      simp only [TreeCtx.iter, TreeCtx.plug_comp]
      rw [yield_eval_plug, hiter_lk n]
      have h1 : treeYield label (T.eval sj q) =
          (ctxWord T label C₂ a q).flatMap
            (Sum.elim (fun q' => treeYield label (T.eval sk q')) (fun c => [c])) := by
        rw [← hplug_C₂, yield_eval_plug, ha_k]
      rw [← hne_j q, h1]
      simp only [ne_eq, List.flatMap_eq_nil_iff]
      push Not
      refine exists_congr fun u => and_congr_right fun _ => ?_
      cases u with
      | inl q' => exact (ih q').trans (hne_k q').symm
      | inr c => rfl
  have hhd0l_all : ∀ n : ℕ, ∃ m' : ℕ,
      ((hStep h_C)^[n] w₀).flatMap τ_k = abSqWord m' := by
    intro n
    have hrun : treeYield label (T.run (Dj.plug ((C₂.iter n).plug sk))) =
        ((hStep h_C)^[n] w₀).flatMap τ_k := by
      rw [TDTT_R.run_eq, yield_eval_plug, hiter_lk n]
      have hf : Sum.elim (fun q' => treeYield label (T.eval ((C₂.iter n).plug sk) q'))
          (fun c => [c]) = fun x => ((hStep h_C)^[n] [x]).flatMap τ_k := by
        funext x
        cases x with
        | inl q' => exact hiter_yield n q'
        | inr c =>
          have hfix : ∀ m, (hStep h_C)^[m] [.inr c] = [.inr c] := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => simp [Function.iterate_succ_apply, hStep_eq, h_C, ihm]
          simp [hfix, τ_k]
      rw [hf, hStep_iter_flatMap, List.flatMap_assoc]
    have hmem' : treeYield label (T.run (Dj.plug ((C₂.iter n).plug sk))) ∈ interp0.image := by
      rw [← hrange_T]; exact ⟨Dj.plug ((C₂.iter n).plug sk), rfl⟩
    rw [interp0_image] at hmem'
    rcases hmem' with ⟨m', hm'⟩
    exact ⟨m', hrun.symm.trans hm'⟩
  rcases hd0l_not_abSqWord_unbounded h_C τ_k w₀ hhd0l_all with ⟨Blen, hBlen⟩
  let W : T.Q → ℕ → List AB := fun q n => treeYield label (T.eval ((C₂.iter n).plug sk) q)
  have hW_step : ∀ q n, W q (n + 1) =
      (ctxWord T label C₂ a q).flatMap (Sum.elim (fun r => W r n) (fun c => [c])) := by
    intro q n
    dsimp only [W, TreeCtx.iter]
    rw [TreeCtx.plug_comp, yield_eval_plug, hiter_lk n]
  have hW_bd : ∀ r, .inl r ∈ w₀ → ∀ n, (W r n).length ≤ Blen := by
    intro r hr n
    have h1 := hBlen n
    have hrun : ((hStep h_C)^[n] w₀).flatMap τ_k =
        w₀.flatMap (Sum.elim (fun q => W q n) (fun c => [c])) := by
      rw [hStep_iter_flatMap, List.flatMap_assoc]
      congr 1; funext x
      cases x with
      | inl q => exact (hiter_yield n q).symm
      | inr c =>
        have hfix : ∀ m, (hStep h_C)^[m] [.inr c] = [.inr c] := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => simp [Function.iterate_succ_apply, hStep_eq, h_C, ihm]
        simp [hfix, τ_k]
    rw [hrun, List.length_flatMap] at h1
    have hle : (W r n).length ≤
        (w₀.map (fun x => (Sum.elim (fun q => W q n) (fun c => [c]) x).length)).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨.inl r, hr, rfl⟩)
    omega
  let Rel : T.Q → T.Q → Prop := fun q r => 1 ≤ (E.cnt q r).1
  have hRel_C₂ : ∀ q r, Rel q r ↔ .inl r ∈ ctxWord T label C₂ a q := by
    intro q r
    dsimp only [Rel, E, ctxMat, cap2]
    rw [← List.count_pos_iff]
    omega
  have hRel_C₁ : ∀ q r, Rel q r ↔ .inl r ∈ ctxWord T label C₁ a q := by
    intro q r
    dsimp only [Rel]
    rw [← hmat_C₁]
    dsimp only [ctxMat, cap2]
    rw [← List.count_pos_iff]
    omega
  have hRel_idem : ∀ q r, Rel q r ↔ ∃ x, Rel q x ∧ Rel x r := by
    intro q r
    have h := congrFun (congrFun (congrArg PathElem.cnt hE_idem) q) r
    dsimp only [PathElem.mul, cap2] at h
    have hval : min 2 (∑ x : T.Q, (E.cnt q x).1 * (E.cnt x r).1) = (E.cnt q r).1 :=
      congrArg Fin.val h
    dsimp only [Rel]
    constructor
    · intro hge
      have hpos : 0 < ∑ x : T.Q, (E.cnt q x).1 * (E.cnt x r).1 := by
        by_contra h0
        have heq0 : ∑ x : T.Q, (E.cnt q x).1 * (E.cnt x r).1 = 0 := by omega
        rw [heq0] at hval; simp at hval; omega
      rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos) with ⟨x, _, hx⟩
      have h1 : 1 ≤ (E.cnt q x).1 := by
        by_contra hlt
        have h0 : (E.cnt q x).1 = 0 := by omega
        rw [h0, zero_mul] at hx; exact hx rfl
      have h2 : 1 ≤ (E.cnt x r).1 := by
        by_contra hlt
        have h0 : (E.cnt x r).1 = 0 := by omega
        rw [h0, mul_zero] at hx; exact hx rfl
      exact ⟨x, h1, h2⟩
    · rintro ⟨x, h1, h2⟩
      have hle : 1 ≤ ∑ y : T.Q, (E.cnt q y).1 * (E.cnt y r).1 := by
        have hterm : 1 ≤ (E.cnt q x).1 * (E.cnt x r).1 := Nat.mul_le_mul h1 h2
        exact le_trans hterm
          (Finset.single_le_sum (f := fun y => (E.cnt q y).1 * (E.cnt y r).1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      omega
  have hw₀_iff : ∀ r, .inl r ∈ w₀ ↔
      ∃ q, .inl q ∈ ctxWord T label Di a T.q₀ ∧ Rel q r := by
    intro r
    dsimp only [w₀]
    rw [← hcomp_Di_C₁, ctxWord_comp, hlk_C₁, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hru⟩
      cases u with
      | inl q => exact ⟨q, hu, (hRel_C₁ q r).2 hru⟩
      | inr c => simp at hru
    · rintro ⟨q, hq, hqr⟩
      exact ⟨.inl q, hq, (hRel_C₁ q r).1 hqr⟩
  have hRel_ne : ∀ x r, Rel x r → ne r = true → ne x = true := by
    intro x r hxr hner
    rw [← hiter_ne 1 x]
    change W x 1 ≠ []
    rw [hW_step]
    intro hnil
    have hmem := (hRel_C₂ x r).1 hxr
    have h0 := List.flatMap_eq_nil_iff.1 hnil (.inl r) hmem
    exact (hiter_ne 0 r).2 hner h0
  have hsum_two : ∀ (l : List (T.Q ⊕ AB)) (f : (T.Q ⊕ AB) → ℕ) (x : T.Q ⊕ AB),
      x ∈ l → (∃ y ∈ l, y ≠ x ∧ 1 ≤ f y) → f x + 1 ≤ (l.map f).sum := by
    intro l f x hx ⟨y, hy, hne, hfy⟩
    induction l with
    | nil => cases hx
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact absurd rfl hne
        · have : f y ≤ (as.map f).sum := List.le_sum_of_mem (List.mem_map.2 ⟨y, hy', rfl⟩)
          omega
      · rcases List.mem_cons.1 hy with rfl | hy'
        · have : f x ≤ (as.map f).sum := List.le_sum_of_mem (List.mem_map.2 ⟨x, hx', rfl⟩)
          omega
        · have := ih hx' hy'
          omega
  have hno_emit : ∀ r, .inl r ∈ w₀ → ∀ c : AB, .inr c ∉ ctxWord T label C₂ a r := by
    intro r hr c hc
    rcases (hw₀_iff r).1 hr with ⟨q, hq, hqr⟩
    rcases idempotent_rel_cycle Rel hRel_idem hqr with ⟨p, hqp, hpp, hpr⟩
    have hp_w₀ : .inl p ∈ w₀ := (hw₀_iff p).2 ⟨q, hq, hqp⟩
    have hstep_inc : ∀ n, (W p n).length + 1 ≤ (W p (n + 1)).length := by
      intro n
      rw [hW_step, List.length_flatMap]
      by_cases hpeq : p = r
      · subst hpeq
        exact hsum_two (ctxWord T label C₂ a p)
          (fun x => (Sum.elim (fun s => W s n) (fun c => [c]) x).length)
          (.inl p) ((hRel_C₂ p p).1 hpp) ⟨.inr c, hc, by simp, by simp⟩
      · have hner : ne r = true := by
          rw [← hiter_ne 1 r]
          change W r 1 ≠ []
          rw [hW_step]
          intro hnil
          have := List.flatMap_eq_nil_iff.1 hnil (.inr c) hc
          simp at this
        have hW_r_pos : 1 ≤ (W r n).length :=
          List.length_pos_iff.2 ((hiter_ne n r).2 hner)
        exact hsum_two (ctxWord T label C₂ a p)
          (fun x => (Sum.elim (fun s => W s n) (fun c => [c]) x).length)
          (.inl p) ((hRel_C₂ p p).1 hpp)
          ⟨.inl r, (hRel_C₂ p r).1 hpr, fun h => hpeq (Sum.inl.inj h).symm, hW_r_pos⟩
    have hgrow : ∀ n, n ≤ (W p n).length := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn => have := hstep_inc n; omega
    have := hW_bd p hp_w₀ (Blen + 1)
    have := hgrow (Blen + 1)
    omega
  have hlive_le_one : ∀ r, .inl r ∈ w₀ → ne r = true →
      (ctxWord T label C₂ a r).countP
        (fun u => match u with | .inl x => ne x | .inr _ => false) ≤ 1 := by
    intro r hr hner
    by_contra hgt
    have hge2 : 2 ≤ (ctxWord T label C₂ a r).countP
        (fun u => match u with | .inl x => ne x | .inr _ => false) := by omega
    rcases (hw₀_iff r).1 hr with ⟨q, hq, hqr⟩
    rcases idempotent_rel_cycle Rel hRel_idem hqr with ⟨p, hqp, hpp, hpr⟩
    have hp_w₀ : .inl p ∈ w₀ := (hw₀_iff p).2 ⟨q, hq, hqp⟩
    have hstep_inc : ∀ n, (W p n).length + 1 ≤ (W p (n + 1)).length := by
      intro n
      rw [hW_step, List.length_flatMap]
      by_cases hpeq : p = r
      · subst hpeq
        rcases List.append_of_mem ((hRel_C₂ p p).1 hpp) with ⟨l₁, l₂, hl⟩
        have hcp := hge2
        rw [hl, List.countP_append, List.countP_cons] at hcp
        simp only [hner, ↓reduceIte] at hcp
        have hex_live : ∃ u ∈ l₁ ++ l₂,
            (match u with | .inl x => ne x | .inr _ => false) = true := by
          have hpos : 0 < (l₁ ++ l₂).countP
              (fun u => match u with | .inl x => ne x | .inr _ => false) := by
            rw [List.countP_append]; omega
          exact List.countP_pos_iff.1 hpos
        rcases hex_live with ⟨u, hu, hlive_u⟩
        have hu_pos : 1 ≤ (Sum.elim (fun s => W s n) (fun c => [c]) u).length := by
          cases u with
          | inl x => exact List.length_pos_iff.2 ((hiter_ne n x).2 hlive_u)
          | inr _ => simp at hlive_u
        rw [hl, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have h1 : 1 ≤ ((l₁ ++ l₂).map
            (fun u => (Sum.elim (fun s => W s n) (fun c => [c]) u).length)).sum :=
          le_trans hu_pos (List.le_sum_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩))
        rw [List.map_append, List.sum_append] at h1
        dsimp only [Sum.elim_inl]
        omega
      · have hW_r_pos : 1 ≤ (W r n).length :=
          List.length_pos_iff.2 ((hiter_ne n r).2 hner)
        exact hsum_two (ctxWord T label C₂ a p)
          (fun x => (Sum.elim (fun s => W s n) (fun c => [c]) x).length)
          (.inl p) ((hRel_C₂ p p).1 hpp)
          ⟨.inl r, (hRel_C₂ p r).1 hpr, fun h => hpeq (Sum.inl.inj h).symm, hW_r_pos⟩
    have hgrow : ∀ n, n ≤ (W p n).length := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn => have := hstep_inc n; omega
    have := hW_bd p hp_w₀ (Blen + 1)
    have := hgrow (Blen + 1)
    omega
  have hout_eq : ∀ r, .inl r ∈ w₀ →
      treeYield label (T.eval sj r) = treeYield label (T.eval sk r) := by
    intro r hr
    by_cases hner : ne r = true
    · rcases (hw₀_iff r).1 hr with ⟨q, hq, hqr⟩
      rcases (hRel_idem q r).1 hqr with ⟨x, hqx, hxr⟩
      have hx_w₀ : .inl x ∈ w₀ := (hw₀_iff x).2 ⟨q, hq, hqx⟩
      have hnex : ne x = true := hRel_ne x r hxr hner
      have huniq_live : ∀ y, .inl y ∈ w₀ → ne y = true →
          ∃! z : T.Q, Rel y z ∧ ne z = true := by
        intro y hy hney
        have hex : ∃ z, Rel y z ∧ ne z = true := by
          have hne1 : W y 1 ≠ [] := (hiter_ne 1 y).2 hney
          rw [hW_step] at hne1
          have hexu : ∃ u ∈ ctxWord T label C₂ a y,
              Sum.elim (fun s => W s 0) (fun c => [c]) u ≠ [] := by
            by_contra hall
            push Not at hall
            exact hne1 (List.flatMap_eq_nil_iff.2 hall)
          rcases hexu with ⟨u, hu, hune⟩
          cases u with
          | inl z => exact ⟨z, (hRel_C₂ y z).2 hu, (hiter_ne 0 z).1 hune⟩
          | inr c => exact absurd hu (hno_emit y hy c)
        rcases hex with ⟨z, hyz, hnez⟩
        refine ⟨z, ⟨hyz, hnez⟩, fun z' ⟨hyz', hnez'⟩ => ?_⟩
        by_contra hne_zz'
        have hcp := hlive_le_one y hy hney
        have hge2 : 2 ≤ (ctxWord T label C₂ a y).countP
            (fun u => match u with | .inl s => ne s | .inr _ => false) := by
          rcases List.append_of_mem ((hRel_C₂ y z).1 hyz) with ⟨l₁, l₂, hl⟩
          have hz'_mem : .inl z' ∈ l₁ ++ l₂ := by
            have hm := (hRel_C₂ y z').1 hyz'
            rw [hl, List.mem_append, List.mem_cons] at hm
            rcases hm with h1 | h2 | h3
            · exact List.mem_append_left _ h1
            · exact absurd (Sum.inl.inj h2) hne_zz'
            · exact List.mem_append_right _ h3
          rw [hl, List.countP_append, List.countP_cons]
          simp only [hnez, ↓reduceIte]
          have hpos : 0 < (l₁ ++ l₂).countP
              (fun u => match u with | .inl s => ne s | .inr _ => false) :=
            List.countP_pos_iff.2 ⟨.inl z', hz'_mem, hnez'⟩
          rw [List.countP_append] at hpos
          omega
        omega
      rcases huniq_live r hr hner with ⟨z, ⟨hrz, hnez⟩, _⟩
      have hxz : Rel x z := (hRel_idem x z).2 ⟨r, hxr, hrz⟩
      rcases huniq_live x hx_w₀ hnex with ⟨_, _, hx_uniq⟩
      have hzr : z = r := (hx_uniq z ⟨hxz, hnez⟩).trans (hx_uniq r ⟨hxr, hner⟩).symm
      rcases hzr with rfl
      have h1 : treeYield label (T.eval sj z) =
          (ctxWord T label C₂ a z).flatMap
            (Sum.elim (fun s => treeYield label (T.eval sk s)) (fun c => [c])) := by
        rw [← hplug_C₂, yield_eval_plug, ha_k]
      rw [h1]
      rcases List.append_of_mem ((hRel_C₂ z z).1 hrz) with ⟨l₁, l₂, hl⟩
      have hcp := hlive_le_one z hr hner
      rw [hl, List.countP_append, List.countP_cons] at hcp
      simp only [hner, ↓reduceIte] at hcp
      have hrest0 : (l₁ ++ l₂).countP
          (fun u => match u with | .inl s => ne s | .inr _ => false) = 0 := by
        rw [List.countP_append]; omega
      have hflat_nil : ∀ l : List (T.Q ⊕ AB),
          (∀ u ∈ l, u ∈ l₁ ++ l₂) →
          l.flatMap (Sum.elim (fun s => treeYield label (T.eval sk s)) (fun c => [c])) = [] := by
        intro l hlsub
        rw [List.flatMap_eq_nil_iff]
        intro u hu
        have hu' : u ∈ l₁ ++ l₂ := hlsub u hu
        have hu_mem : u ∈ ctxWord T label C₂ a z := by
          rw [hl]
          rcases List.mem_append.1 hu' with h1' | h2'
          · exact List.mem_append_left _ h1'
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2')
        cases u with
        | inl s =>
          have hnes : ne s = false := by
            by_contra hne_s
            have htrue : ne s = true := by
              cases h : ne s
              · exact absurd h hne_s
              · rfl
            have hpos : 0 < (l₁ ++ l₂).countP
                (fun u => match u with | .inl q => ne q | .inr _ => false) :=
              List.countP_pos_iff.2 ⟨Sum.inl s, hu', htrue⟩
            omega
          by_contra hnonnil
          have := (hne_k s).1 hnonnil
          rw [hnes] at this; cases this
        | inr c => exact absurd hu_mem (hno_emit z hr c)
      rw [hl, List.flatMap_append, List.flatMap_cons,
        hflat_nil l₁ (fun u hu => List.mem_append_left _ hu),
        hflat_nil l₂ (fun u hu => List.mem_append_right _ hu)]
      simp
    · have hj0 : treeYield label (T.eval sj r) = [] := by
        by_contra hne'; exact hner ((hne_j r).1 hne')
      have hk0 : treeYield label (T.eval sk r) = [] := by
        by_contra hne'; exact hner ((hne_k r).1 hne')
      rw [hj0, hk0]
  let t' : RankedTree Γ := Dj.plug sk
  have ht'_out : treeYield label (T.run t') = abSqWord m := by
    rw [← ht_out, ← hplug_Dj, TDTT_R.run_eq, TDTT_R.run_eq, yield_eval_plug, yield_eval_plug,
      ha_j, ha_k]
    refine List.flatMap_congr fun u hu => ?_
    cases u with
    | inl r => exact (hout_eq r hu).symm
    | inr c => rfl
  have hlt_size : t'.size < t.size := by
    rw [← hplug_Dj, ← hplug_C₂]
    have hdepth : 1 ≤ C₂.depth := by
      rw [hcompRange_depth rj.1 rk.1 (le_of_lt hjk) hrk_le]; omega
    have hsk_lt : sk.size < (C₂.plug sk).size := TreeCtx.size_plug_gt C₂ sk hdepth
    suffices ∀ (D : TreeCtx Γ) (a b : RankedTree Γ), a.size < b.size →
        (D.plug a).size < (D.plug b).size from this Dj sk (C₂.plug sk) hsk_lt
    intro D a b hab
    induction D with
    | hole => exact hab
    | node s idx sub inner ih =>
      simp only [TreeCtx.plug, RankedTree.size_node]
      have hsum_lt : ((List.finRange (Γ.rank s)).map fun i =>
            (if i = idx then inner.plug a else sub i).size).sum <
          ((List.finRange (Γ.rank s)).map fun i =>
            (if i = idx then inner.plug b else sub i).size).sum := by
        rw [sum_map_finRange, sum_map_finRange]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨idx, Finset.mem_univ idx, by simpa using ih⟩
        split_ifs
        · exact le_of_lt ih
        · exact le_rfl
      omega
  have hle_size := ht_min t' ht'_out
  omega

/-! ## Iterated two-dimensional FO interpretations `Ψ^k(I_0)` and Theorem `thm:engelfrieteries` -/

/-- Iterated input alphabet of `Ψ^k(I_0)`. -/
@[expose] def iterInputAlpha : ℕ → Type
  | 0 => Unit
  | k + 1 => Option (iterInputAlpha k)

instance instFintypeIterInputAlpha : ∀ k, Fintype (iterInputAlpha k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeOption _ (instFintypeIterInputAlpha k)

instance instDecidableEqIterInputAlpha : ∀ k, DecidableEq (iterInputAlpha k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    let _ := instDecidableEqIterInputAlpha k
    inferInstanceAs (DecidableEq (Option (iterInputAlpha k)))

/-- Iterated output alphabet of `Ψ^k(I_0)`. -/
@[expose] def iterOutputAlpha : ℕ → Type
  | 0 => AB
  | k + 1 => iterOutputAlpha k ⊕ PsiSep

instance instFintypeIterOutputAlpha : ∀ k, Fintype (iterOutputAlpha k)
  | 0 => inferInstanceAs (Fintype AB)
  | k + 1 => @instFintypeSum _ _ (instFintypeIterOutputAlpha k) inferInstance

instance instDecidableEqIterOutputAlpha : ∀ k, DecidableEq (iterOutputAlpha k)
  | 0 => inferInstanceAs (DecidableEq AB)
  | k + 1 =>
    let _ := instDecidableEqIterOutputAlpha k
    inferInstanceAs (DecidableEq (iterOutputAlpha k ⊕ PsiSep))

/-- Iterated two-dimensional FO interpretation `Ψ^k(I_0)` (`main.tex:1024-1102`). -/
noncomputable def iterInterp : (k : ℕ) → TwoDimFOInterp (iterInputAlpha k) (iterOutputAlpha k)
  | 0 => interp0
  | k + 1 => psiInterp (iterInterp k)

/-- Every iterated interpretation `Ψ^k(I_0)` is syntactically two-sorted. -/
theorem iterInterp_isTwoSorted : ∀ k : ℕ, (iterInterp k).IsTwoSorted
  | 0 => interp0_isTwoSorted
  | k + 1 => psiInterp_isTwoSorted (iterInterp k) (iterInterp_isTwoSorted k)

/-- Core inductive separation: for every `k : ℕ`, `Image(Ψ^k(I_0)) ∉ Image(SO(MTT^{k+1}))`. -/
theorem iterInterp_not_mem_imageSOMTTPow :
    ∀ k : ℕ, (iterInterp k).image ∉ ImageSOMTTPow (k + 1) (iterOutputAlpha k)
  | 0 => interp0_not_mem_imageSOMTTPow_one
  | k + 1 => fun hmem =>
      iterInterp_not_mem_imageSOMTTPow k
        (bridge_theorem (Nat.succ_pos k) hmem (psiInterp_isDComplete (iterInterp k)))

/-- Theorem `thm:engelfrieteries` (`main.tex:927-934`): for every `k ≥ 1`, there exist finite
alphabets `Γ_in, Ω_out` and a string-to-string function `f_k : List Γ_in → List Ω_out` such that:
1. `f_k` is computed by a (two-sorted) two-dimensional first-order interpretation;
2. `Set.range f_k ∉ Image(SO(MTT^k))`, i.e., for any ranked alphabet `Γ` and any `k`-fold
   composition `g` of macro tree transducers into `stringRankedAlphabet Ω_out`,
   `Set.range g ≠ Set.range (stringToTree ∘ f_k)` (equivalently
   `Set.range (treeToString ∘ g) ≠ Set.range f_k`). -/
theorem engelfrieteries_theorem {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Γ_in Ω_out : Type) (_ : Fintype Γ_in) (_ : DecidableEq Γ_in)
      (_ : Fintype Ω_out) (_ : DecidableEq Ω_out)
      (I : TwoDimFOInterp Γ_in Ω_out),
      I.IsTwoSorted ∧
      Set.range I.eval ∉ ImageSOMTTPow k Ω_out ∧
      ∀ (Γ : RankedAlphabet.{0})
        (g : RankedTree Γ → RankedTree (stringRankedAlphabet Ω_out)),
        IsMTTPow k g → Set.range g ≠ Set.range (stringToTree ∘ I.eval) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have himg : ((iterInterp k').image : Set (List (iterOutputAlpha k'))) =
      Set.range (iterInterp k').eval :=
    Set.ext fun v => (iterInterp k').mem_image_iff v
  refine ⟨iterInputAlpha k', iterOutputAlpha k', inferInstance, inferInstance,
    inferInstance, inferInstance, iterInterp k', iterInterp_isTwoSorted k', ?_, ?_⟩
  · rw [← himg]
    exact iterInterp_not_mem_imageSOMTTPow k'
  · intro Γ g hg heq
    have hmem_range : Set.range (iterInterp k').eval ∈
        ImageSOMTTPow (k' + 1) (iterOutputAlpha k') := by
      rw [mem_imageSOMTTPow_iff]
      refine ⟨Γ, treeToString ∘ g, ?_, ?_⟩
      · rw [isSOMTTPow_iff]
        have hst : stringToTree ∘ (treeToString ∘ g) = g := by
          funext t; exact stringToTree_treeToString (g t)
        rwa [hst]
      · ext w
        simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨t, rfl⟩
          have hmem : g t ∈ Set.range (stringToTree ∘ (iterInterp k').eval) := by
            rw [← heq]; exact ⟨t, rfl⟩
          rcases hmem with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          calc (iterInterp k').eval u = treeToString (stringToTree ((iterInterp k').eval u)) :=
                (treeToString_stringToTree _).symm
            _ = treeToString (g t) := congrArg treeToString hu
        · rintro ⟨u, rfl⟩
          have hmem : stringToTree ((iterInterp k').eval u) ∈ Set.range g := by
            rw [heq]; exact ⟨u, rfl⟩
          rcases hmem with ⟨t, ht⟩
          exact ⟨t, by rw [ht, treeToString_stringToTree]⟩
    exact iterInterp_not_mem_imageSOMTTPow k' (himg.symm ▸ hmem_range)

end Papers.arxiv_2301_09234

end
