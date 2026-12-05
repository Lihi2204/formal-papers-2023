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

public import Papers.arxiv_2301_09234.FOFormulas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Active-Type, Band, Slice, and `StepPlan` First-Order Formulas

This module builds on `FOFormulas` to express `ActiveSpec` realization at margin `52`,
top-level active pair membership, finite `StepPlan` summaries, band extremes (`min`/`max`),
prefix-maximum record slices, `48`-block windows, and the `MatchesPlan` FO sentence certifying
a valid band decomposition step.

## Main definitions

* `Papers.arxiv_2301_09234.RealizesCoord52`, `Realizes52At`, `TopActiveAt`: active realization
  and top-level active pair predicates on `List (RectAlpha Γ H R)`.
* `Papers.arxiv_2301_09234.StepPlan`, `MatchesPlan`: finite discrete summary of the active
  band decomposition on a word and its FO-definable matching predicate.
* `Papers.arxiv_2301_09234.BandRealAt`, `IsMinBandAt`, `IsMaxBandAt`, `BandBlockAt`,
  `BandPrefLtAt`, `BandPrefLeAt`, `IsStepStartAt`, `IsMaxPrefLtAt`, `IsMaxPrefLeAt`,
  `InSliceAt`, `InWin48At`: band/slice predicates and their matching `wf*` FO formulas.

## Main results

* `Papers.arxiv_2301_09234.wfSat_wfMatchesPlan`: exact semantics of `wfMatchesPlan`.
* `Papers.arxiv_2301_09234.isRegular_matchesPlan`: for every `plan : StepPlan`, the matching
  language `{ w | MatchesPlan ... plan w }` is regular.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## `Realizes52At` and `TopActiveAt` -/

private theorem snoc1_0 {α : Type*} (a : α) :
    Fin.snoc (α := fun _ => α) Fin.elim0 a 0 = a := by simp [Fin.snoc]

private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := by simp [Fin.snoc]

private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := by simp [Fin.snoc]

private theorem snoc3_0 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc Fin.elim0 a) b) c 0 = a := by simp [Fin.snoc]

private theorem snoc3_1 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc Fin.elim0 a) b) c 1 = b := by simp [Fin.snoc]

private theorem snoc3_2 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc Fin.elim0 a) b) c 2 = c := by simp [Fin.snoc]

private theorem snoc4_0 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 0 = a := by
  simp [Fin.snoc]

private theorem snoc4_1 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 1 = b := by
  simp [Fin.snoc]

private theorem snoc4_2 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 2 = c := by
  simp [Fin.snoc]

private theorem snoc4_3 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 3 = d := by
  simp [Fin.snoc]

private theorem vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private theorem fin_succ_iff_pred {n : ℕ} (a b : Fin n) :
    a.1 + 1 = b.1 ↔ a < b ∧ ∀ z : Fin n, a < z → ¬ z < b := by
  constructor
  · intro h
    exact ⟨by omega, fun z haz hzb => by omega⟩
  · rintro ⟨hab, hbet⟩
    by_contra hne
    have hlt : a.1 + 1 < b.1 := by omega
    exact hbet ⟨a.1 + 1, by omega⟩ (by change a.1 < a.1 + 1; omega) hlt

/-- Semantic predicate matching a single coordinate realization of `α` on chain `c` (level `k + 1`)
at margin `bandBuf = 52` with block `[bx, ex]` and rank-`q` 1-type `τ`. -/
@[expose] def RealizesCoord52 {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (q : ℕ) (w : List (RectAlpha Γ H R)) (c : ℕ) (k : Fin H)
    (τ : RankType (wordLanguage Γ) q 1) (x bx ex : Fin w.length) : Prop :=
  ∃ a b : Fin w.length,
    ChainBounds lvl₁ lvl₂ w c a b ∧ LongChainSpan lvl₁ lvl₂ w k a b ∧
    InMarginBlock w k.castSucc bandBuf a b x ∧
    BlockStart w k.castSucc bx ∧ BlockEnd w k.castSucc ex ∧
    SameBlock w k.castSucc bx x ∧ SameBlock w k.castSucc x ex ∧
    bx ≤ x ∧ x ≤ ex ∧
    let u := w.map Prod.fst
    let sub := (u.drop bx.1).take (ex.1 + 1 - bx.1)
    ∃ hx : x.1 - bx.1 < sub.length, wordRankType q sub ![⟨x.1 - bx.1, hx⟩] = τ

/-- FO formula for `RealizesCoord52` (free vars `(x, bx, ex)`). -/
noncomputable def wfRealizesCoord52 {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (q : ℕ) (c : ℕ) (k : Fin H)
    (τ : RankType (wordLanguage Γ) q 1) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  ∃' (∃' (wfCall2 (wfChainBounds lvl₁ lvl₂ c) (wfBVar 0) (wfBVar 1) ⊓
    wfCall2 (wfLongChainSpan lvl₁ lvl₂ k) (wfBVar 0) (wfBVar 1) ⊓
    wfCall3 (wfInMarginBlock k.castSucc bandBuf) (wfBVar 0) (wfBVar 1) (wfVar 0) ⊓
    wfCall1 (wfBlockStart k.castSucc) (wfVar 1) ⊓
    wfCall1 (wfBlockEnd k.castSucc) (wfVar 2) ⊓
    wfCall2 (wfSameBlock k.castSucc) (wfVar 1) (wfVar 0) ⊓
    wfCall2 (wfSameBlock k.castSucc) (wfVar 0) (wfVar 2) ⊓
    wfLe (wfVar 1) (wfVar 0) ⊓ wfLe (wfVar 0) (wfVar 2) ⊓
    wfCall3 (wfRelHintikka1 (Prod.fst : RectAlpha Γ H R → Γ) τ) (wfVar 1) (wfVar 2) (wfVar 0)))

theorem wfSat_wfRealizesCoord52 {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (q : ℕ) (c : ℕ) (k : Fin H)
    (τ : RankType (wordLanguage Γ) q 1) (w : List (RectAlpha Γ H R)) (x bx ex : Fin w.length) :
    wfSat w (wfRealizesCoord52 lvl₁ lvl₂ q c k τ) ![x, bx, ex] ↔
      RealizesCoord52 lvl₁ lvl₂ q w c k τ x bx ex := by
  rw [wfSat_iff_wfEval]
  simp only [wfRealizesCoord52, RealizesCoord52, wfEval_ex, wfEval_inf, wfEval_wfCall1,
    wfEval_wfCall2, wfEval_wfCall3, wfEval_wfLe, wfTermEval_wfVar, wfTermEval_wfBVar,
    snoc2_0, snoc2_1, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2,
    wfSat_wfChainBounds, wfSat_wfLongChainSpan, wfSat_wfInMarginBlock,
    wfSat_wfBlockStart, wfSat_wfBlockEnd, wfSat_wfSameBlock]
  refine exists_congr fun a => exists_congr fun b => ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hbx⟩, hxe⟩, hrt⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, hbx, hxe, ?_⟩
    have hlt : x.1 - bx.1 < (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length := by
      have hlen : (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length =
          ex.1 + 1 - bx.1 := by
        rw [List.length_take, List.length_drop, List.length_map, Nat.min_eq_left]; omega
      have : bx.1 ≤ x.1 := hbx; have : x.1 ≤ ex.1 := hxe; omega
    exact ⟨hlt, (wfSat_wfRelHintikka1 (Prod.fst : RectAlpha Γ H R → Γ) τ w hbx hxe).1 hrt⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hbx, hxe, _, hrt⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hbx⟩, hxe⟩,
      (wfSat_wfRelHintikka1 (Prod.fst : RectAlpha Γ H R → Γ) τ w hbx hxe).2 hrt⟩

/-- Semantic `RealizesMargin` at margin `bandBuf = 52` for all 8 `ActiveSpec` constructors. -/
@[expose] def Realizes52At {Γ : Type*} {H R q S E : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (chainLvl : Fin S → Fin H) (w : List (RectAlpha Γ H R)) :
    ActiveSpec Γ q S E → Fin w.length → Fin w.length → Prop
  | .rect c₁ c₂ _ τ₁ τ₂, x, y =>
      (∃ bx ex, RealizesCoord52 lvl₁ lvl₂ q w c₁.1 (chainLvl c₁) τ₁ x bx ex) ∧
      (∃ by_ ey, RealizesCoord52 lvl₁ lvl₂ q w c₂.1 (chainLvl c₂) τ₂ y by_ ey)
  | .upperTri c τ₁ τ₂, x, y =>
      ∃ bx ex by_ ey,
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₁ x bx ex ∧
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₂ y by_ ey ∧
        ex < by_ ∧ ¬ (ex < by_ ∧ ∀ z, ex < z → ¬ z < by_)
  | .lowerTri c τ₁ τ₂, x, y =>
      ∃ bx ex by_ ey,
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₁ x bx ex ∧
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₂ y by_ ey ∧
        ey < bx ∧ ¬ (ey < bx ∧ ∀ z, ey < z → ¬ z < bx)
  | .diag c τ, x, y =>
      let k := chainLvl c
      ∃ a b bx ex : Fin w.length,
        ChainBounds lvl₁ lvl₂ w c.1 a b ∧ LongChainSpan lvl₁ lvl₂ w k a b ∧
        InMarginBlock w k.castSucc bandBuf a b x ∧
        BlockStart w k.castSucc bx ∧ BlockEnd w k.castSucc ex ∧
        SameBlock w k.castSucc bx x ∧ SameBlock w k.castSucc x ex ∧
        SameBlock w k.castSucc bx y ∧ SameBlock w k.castSucc y ex ∧
        bx ≤ x ∧ x ≤ ex ∧ bx ≤ y ∧ y ≤ ex ∧
        let u := w.map Prod.fst
        let sub := (u.drop bx.1).take (ex.1 + 1 - bx.1)
        ∃ (hx : x.1 - bx.1 < sub.length) (hy : y.1 - bx.1 < sub.length),
          wordRankType q sub ![⟨x.1 - bx.1, hx⟩, ⟨y.1 - bx.1, hy⟩] = τ
  | .adjUp c τ₁ τ₂, x, y =>
      ∃ bx ex by_ ey,
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₁ x bx ex ∧
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₂ y by_ ey ∧
        (ex < by_ ∧ ∀ z, ex < z → ¬ z < by_)
  | .adjDown c τ₁ τ₂, x, y =>
      ∃ bx ex by_ ey,
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₁ x bx ex ∧
        RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ₂ y by_ ey ∧
        (ey < bx ∧ ∀ z, ey < z → ¬ z < bx)
  | .extRight c e τ, x, y =>
      (∃ bx ex, RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ x bx ex) ∧
      ExtNth lvl₁ lvl₂ w e.1 y
  | .extLeft c e τ, x, y =>
      ExtNth lvl₁ lvl₂ w e.1 x ∧
      (∃ by_ ey, RealizesCoord52 lvl₁ lvl₂ q w c.1 (chainLvl c) τ y by_ ey)

/-- FO formula for `Realizes52At`. -/
noncomputable def wfRealizes52 {Γ : Type*} [Fintype Γ] {H R q S E : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (chainLvl : Fin S → Fin H) :
    ActiveSpec Γ q S E → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)
  | .rect c₁ c₂ _ τ₁ τ₂ =>
      (∃' (∃' (wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c₁.1 (chainLvl c₁) τ₁)
        (wfVar 0) (wfBVar 0) (wfBVar 1)))) ⊓
      (∃' (∃' (wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c₂.1 (chainLvl c₂) τ₂)
        (wfVar 1) (wfBVar 0) (wfBVar 1))))
  | .upperTri c τ₁ τ₂ =>
      ∃' (∃' (∃' (∃' (
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₁)
          (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₂)
          (wfVar 1) (wfBVar 2) (wfBVar 3) ⊓
        wfLt (wfBVar 1) (wfBVar 2) ⊓ ∼(wfPred (wfBVar 1) (wfBVar 2))))))
  | .lowerTri c τ₁ τ₂ =>
      ∃' (∃' (∃' (∃' (
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₁)
          (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₂)
          (wfVar 1) (wfBVar 2) (wfBVar 3) ⊓
        wfLt (wfBVar 3) (wfBVar 0) ⊓ ∼(wfPred (wfBVar 3) (wfBVar 0))))))
  | .diag c τ =>
      let k := chainLvl c
      ∃' (∃' (∃' (∃' (
        wfCall2 (wfChainBounds lvl₁ lvl₂ c.1) (wfBVar 0) (wfBVar 1) ⊓
        wfCall2 (wfLongChainSpan lvl₁ lvl₂ k) (wfBVar 0) (wfBVar 1) ⊓
        wfCall3 (wfInMarginBlock k.castSucc bandBuf) (wfBVar 0) (wfBVar 1) (wfVar 0) ⊓
        wfCall1 (wfBlockStart k.castSucc) (wfBVar 2) ⊓
        wfCall1 (wfBlockEnd k.castSucc) (wfBVar 3) ⊓
        wfCall2 (wfSameBlock k.castSucc) (wfBVar 2) (wfVar 0) ⊓
        wfCall2 (wfSameBlock k.castSucc) (wfVar 0) (wfBVar 3) ⊓
        wfCall2 (wfSameBlock k.castSucc) (wfBVar 2) (wfVar 1) ⊓
        wfCall2 (wfSameBlock k.castSucc) (wfVar 1) (wfBVar 3) ⊓
        wfLe (wfBVar 2) (wfVar 0) ⊓ wfLe (wfVar 0) (wfBVar 3) ⊓
        wfLe (wfBVar 2) (wfVar 1) ⊓ wfLe (wfVar 1) (wfBVar 3) ⊓
        wfCall4 (wfRelHintikka2 (Prod.fst : RectAlpha Γ H R → Γ) τ)
          (wfBVar 2) (wfBVar 3) (wfVar 0) (wfVar 1)))))
  | .adjUp c τ₁ τ₂ =>
      ∃' (∃' (∃' (∃' (
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₁)
          (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₂)
          (wfVar 1) (wfBVar 2) (wfBVar 3) ⊓
        wfPred (wfBVar 1) (wfBVar 2)))))
  | .adjDown c τ₁ τ₂ =>
      ∃' (∃' (∃' (∃' (
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₁)
          (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
        wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ₂)
          (wfVar 1) (wfBVar 2) (wfBVar 3) ⊓
        wfPred (wfBVar 3) (wfBVar 0)))))
  | .extRight c e τ =>
      (∃' (∃' (wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ)
        (wfVar 0) (wfBVar 0) (wfBVar 1)))) ⊓
      wfCall1 (wfExtNth lvl₁ lvl₂ e.1) (wfVar 1)
  | .extLeft c e τ =>
      wfCall1 (wfExtNth lvl₁ lvl₂ e.1) (wfVar 0) ⊓
      (∃' (∃' (wfCall3 (wfRealizesCoord52 lvl₁ lvl₂ q c.1 (chainLvl c) τ)
        (wfVar 1) (wfBVar 0) (wfBVar 1))))

theorem wfSat_wfRealizes52 {Γ : Type*} [Fintype Γ] {H R q S E : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (chainLvl : Fin S → Fin H)
    (w : List (RectAlpha Γ H R)) (α : ActiveSpec Γ q S E) (x y : Fin w.length) :
    wfSat w (wfRealizes52 lvl₁ lvl₂ chainLvl α) ![x, y] ↔
      Realizes52At lvl₁ lvl₂ chainLvl w α x y := by
  cases α with
  | rect c₁ c₂ _ τ₁ τ₂ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_inf, wfEval_ex, wfEval_wfCall3,
      wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, wfSat_wfRealizesCoord52]
  | upperTri c τ₁ τ₂ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_ex, wfEval_inf, wfEval_not, wfEval_wfLt,
      wfEval_wfPred, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar, snoc4_0, snoc4_1,
      snoc4_2, snoc4_3, Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfRealizesCoord52,
      fin_succ_iff_pred, and_assoc]
  | lowerTri c τ₁ τ₂ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_ex, wfEval_inf, wfEval_not, wfEval_wfLt,
      wfEval_wfPred, wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar, snoc4_0, snoc4_1,
      snoc4_2, snoc4_3, Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfRealizesCoord52,
      fin_succ_iff_pred, and_assoc]
  | diag c τ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_ex, wfEval_inf, wfEval_wfCall1, wfEval_wfCall2,
      wfEval_wfCall3, wfEval_wfCall4, wfEval_wfLe, wfTermEval_wfVar, wfTermEval_wfBVar,
      snoc4_0, snoc4_1, snoc4_2, snoc4_3, Matrix.cons_val_zero, Matrix.cons_val_one,
      wfSat_wfChainBounds, wfSat_wfLongChainSpan, wfSat_wfInMarginBlock, wfSat_wfBlockStart,
      wfSat_wfBlockEnd, wfSat_wfSameBlock]
    refine exists_congr fun a => exists_congr fun b =>
      exists_congr fun bx => exists_congr fun ex => ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hbx⟩, hxe⟩, hby⟩, hye⟩, hrt⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hbx, hxe, hby, hye, ?_⟩
      have hlen : (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length =
          ex.1 + 1 - bx.1 := by
        rw [List.length_take, List.length_drop, List.length_map, Nat.min_eq_left]; omega
      have hx : x.1 - bx.1 < (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length := by
        have : bx.1 ≤ x.1 := hbx; have : x.1 ≤ ex.1 := hxe; omega
      have hy : y.1 - bx.1 < (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length := by
        have : bx.1 ≤ y.1 := hby; have : y.1 ≤ ex.1 := hye; omega
      exact ⟨hx, hy,
        (wfSat_wfRelHintikka2 (Prod.fst : RectAlpha Γ H R → Γ) τ w hbx hxe hby hye).1 hrt⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hbx, hxe, hby, hye, _, _, hrt⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hbx⟩, hxe⟩, hby⟩, hye⟩,
        (wfSat_wfRelHintikka2 (Prod.fst : RectAlpha Γ H R → Γ) τ w hbx hxe hby hye).2 hrt⟩
  | adjUp c τ₁ τ₂ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_ex, wfEval_inf, wfEval_wfPred, wfEval_wfCall3,
      wfTermEval_wfVar, wfTermEval_wfBVar, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfRealizesCoord52,
      fin_succ_iff_pred, and_assoc]
  | adjDown c τ₁ τ₂ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_ex, wfEval_inf, wfEval_wfPred, wfEval_wfCall3,
      wfTermEval_wfVar, wfTermEval_wfBVar, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfRealizesCoord52,
      fin_succ_iff_pred, and_assoc]
  | extRight c e τ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_inf, wfEval_ex, wfEval_wfCall1, wfEval_wfCall3,
      wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, wfSat_wfRealizesCoord52, wfSat_wfExtNth]
  | extLeft c e τ =>
    rw [wfSat_iff_wfEval]
    simp only [wfRealizes52, Realizes52At, wfEval_inf, wfEval_ex, wfEval_wfCall1, wfEval_wfCall3,
      wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, wfSat_wfRealizesCoord52, wfSat_wfExtNth]

/-- Top-level active pair predicate at step `N + 1`: `(x, y)` lies in `I.dom`, `InCurInt`, and some
top-level rectangle `r` (`lvl₁ r + lvl₂ r = N + 1`) outside both `Fixed₁(r)` and `Fixed₂(r)`. -/
@[expose] def TopActiveAt {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω) (N : ℕ)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) : Prop :=
  (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
      I.dom (w.map Prod.fst) ∧
  InCurInt I loStrict hiStrict hasLo hasHi w x y ∧
  ∃ r : Fin R, (lvl₁ r).1 + (lvl₂ r).1 = N + 1 ∧
    (w[x].2.2.1 r).1 = true ∧ (w[y].2.2.1 r).2 = true ∧
    (∀ k : Fin H, lvl₁ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k x) ∧
    (∀ k : Fin H, lvl₂ r = k.succ → ¬ FixedSide lvl₁ lvl₂ w k y)

/-- FO formula for `TopActiveAt`. -/
noncomputable def wfTopActive {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfInterpDom I ⊓ wfInCurInt I loStrict hiStrict hasLo hasHi ⊓
  wfFinDisj fun r : Fin R =>
    if (lvl₁ r).1 + (lvl₂ r).1 = N + 1 then
      wfLetterPred (fun c => (c.2.2.1 r).1) (wfVar 0) ⊓
      wfLetterPred (fun c => (c.2.2.1 r).2) (wfVar 1) ⊓
      (wfFinConj fun k : Fin H =>
        if lvl₁ r = k.succ then ∼(wfCall1 (wfFixedSide lvl₁ lvl₂ k) (wfVar 0)) else ⊤) ⊓
      (wfFinConj fun k : Fin H =>
        if lvl₂ r = k.succ then ∼(wfCall1 (wfFixedSide lvl₁ lvl₂ k) (wfVar 1)) else ⊤)
    else ⊥

theorem wfSat_wfTopActive {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfTopActive I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi) ![x, y] ↔
      TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfTopActive, TopActiveAt, wfEval_inf, wfEval_wfFinDisj]
  simp only [← wfSat_iff_wfEval, wfSat_wfInterpDom, wfSat_wfInCurInt]
  refine ⟨fun ⟨⟨hd, hi⟩, r, hr⟩ => ⟨hd, hi, r, ?_⟩, fun ⟨hd, hi, r, hr⟩ => ⟨⟨hd, hi⟩, r, ?_⟩⟩
  · by_cases heq : (lvl₁ r).1 + (lvl₂ r).1 = N + 1
    · rw [wfSat_iff_wfEval] at hr
      simp only [heq, ↓reduceIte, wfEval_inf, wfEval_wfLetterPred, wfEval_wfFinConj,
        wfTermEval_wfVar, Matrix.cons_val_zero, Matrix.cons_val_one] at hr
      refine ⟨heq, hr.1.1.1, hr.1.1.2, fun k hk => ?_, fun k hk => ?_⟩
      · have h1 := hr.1.2 k; simp only [hk, ↓reduceIte, wfEval_not, wfEval_wfCall1,
          wfTermEval_wfVar, Matrix.cons_val_zero, wfSat_wfFixedSide] at h1; exact h1
      · have h2 := hr.2 k; simp only [hk, ↓reduceIte, wfEval_not, wfEval_wfCall1,
          wfTermEval_wfVar, Matrix.cons_val_one, wfSat_wfFixedSide] at h2; exact h2
    · rw [wfSat_iff_wfEval] at hr; simp [heq] at hr
  · rcases hr with ⟨heq, hx, hy, hf1, hf2⟩
    rw [wfSat_iff_wfEval]
    simp only [heq, ↓reduceIte, wfEval_inf, wfEval_wfLetterPred, wfEval_wfFinConj,
      wfTermEval_wfVar, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨⟨hx, hy⟩, fun k => ?_⟩, fun k => ?_⟩
    · by_cases hk : lvl₁ r = k.succ
      · simp only [hk, ↓reduceIte, wfEval_not, wfEval_wfCall1, wfTermEval_wfVar,
          Matrix.cons_val_zero, wfSat_wfFixedSide]; exact hf1 k hk
      · simp [hk]
    · by_cases hk : lvl₂ r = k.succ
      · simp only [hk, ↓reduceIte, wfEval_not, wfEval_wfCall1, wfTermEval_wfVar,
          Matrix.cons_val_one, wfSat_wfFixedSide]; exact hf2 k hk
      · simp [hk]

/-! ## `StepPlan`, band/slice/window formulas, and `MatchesPlan` -/

/-- Finite discrete summary of chains, external positions, and ordered active bands on a word. -/
structure StepPlan (Γ Ω : Type*) [Finite Γ] [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (H R C : ℕ) where
  /-- Actual number of long chains (`≤ maxChains H R C`). -/
  numChains : Fin (maxChains H R C + 1)
  /-- Actual number of external level-`0` positions (`≤ maxExt R C`). -/
  numExt : Fin (maxExt R C + 1)
  /-- Colcombet level (`k : Fin H` represents level `k + 1`) of each chain slot. -/
  chainLvl : Fin (maxChains H R C) → Fin H
  /-- Number of nonempty ordered bands. -/
  numBands : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)) + 1)
  /-- Active type set of each band slot `m`. -/
  bandTypes : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))) →
    Finset (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))
  /-- Primary chain index of each band slot `m`. -/
  bandChain : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))) →
    Fin (maxChains H R C)
  /-- Scan direction (`false` = ascending, `true` = descending) of each band slot `m`. -/
  bandDesc : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))) → Bool
  /-- Whether the primary coordinate of `α` is the second coordinate (`p.2`). -/
  primUseSec : ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C) → Bool

/-- `StepPlan` is finite for finite `Γ` and `Ω`. -/
instance StepPlan.instFinite {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) (H R C : ℕ) : Finite (StepPlan Γ Ω I H R C) := by
  let S := maxChains H R C
  let E := maxExt R C
  let A := ActiveSpec Γ I.qRank S E
  let B := Nat.card A
  have _ : Finite A := inferInstance
  let _ := Fintype.ofFinite A
  let Enc := Fin (S + 1) × Fin (E + 1) × (Fin S → Fin H) × Fin (B + 1) ×
    (Fin B → Finset A) × (Fin B → Fin S) × (Fin B → Bool) × (A → Bool)
  let f : StepPlan Γ Ω I H R C → Enc := fun p =>
    (p.numChains, p.numExt, p.chainLvl, p.numBands, p.bandTypes, p.bandChain, p.bandDesc,
      p.primUseSec)
  refine Finite.of_injective f fun p q h => ?_
  cases p; cases q
  simp only [f] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- `(x, y)` realizes some active type in band `m` of `plan` (inside `I.dom` and `InCurInt`). -/
@[expose] def BandRealAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) : Prop :=
  (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
      I.dom (w.map Prod.fst) ∧
  InCurInt I loStrict hiStrict hasLo hasHi w x y ∧
  ∃ α ∈ plan.bandTypes m, Realizes52At lvl₁ lvl₂ plan.chainLvl w α x y

/-- FO formula for `BandRealAt`. -/
noncomputable def wfBandReal {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfInterpDom I ⊓ wfInCurInt I loStrict hiStrict hasLo hasHi ⊓
  wfFinsetDisj (plan.bandTypes m) (wfRealizes52 lvl₁ lvl₂ plan.chainLvl)

theorem wfSat_wfBandReal {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![x, y] ↔
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfBandReal, BandRealAt, wfEval_inf, wfEval_wfFinsetDisj]
  simp only [← wfSat_iff_wfEval, wfSat_wfInterpDom, wfSat_wfInCurInt, wfSat_wfRealizes52]
  tauto

/-- `(x, y)` is the `I.le`-minimum of band `m`. -/
@[expose] def IsMinBandAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) : Prop :=
  BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y ∧
  ∀ x' y' : Fin w.length, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x' y' →
    I.relLe (w.map Prod.fst)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)
      (x'.cast (List.length_map Prod.fst).symm, y'.cast (List.length_map Prod.fst).symm)

/-- `(x, y)` is the `I.le`-maximum of band `m`. -/
@[expose] def IsMaxBandAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) : Prop :=
  BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y ∧
  ∀ x' y' : Fin w.length, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x' y' →
    I.relLe (w.map Prod.fst)
      (x'.cast (List.length_map Prod.fst).symm, y'.cast (List.length_map Prod.fst).symm)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)

/-- FO formula for `IsMinBandAt`. -/
noncomputable def wfIsMinBand {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  let B := wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m
  B ⊓ ∀' (∀' (wfCall2 B (wfBVar 0) (wfBVar 1) ⟹
    wfCall4 (wfInterpLe I) (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1)))

theorem wfSat_wfIsMinBand {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfIsMinBand I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![x, y] ↔
      IsMinBandAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfIsMinBand, IsMinBandAt, wfEval_inf, wfEval_all, wfEval_imp, wfEval_wfCall2,
    wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfInterpLe]
  simp only [← wfSat_iff_wfEval, wfSat_wfBandReal]

/-- FO formula for `IsMaxBandAt`. -/
noncomputable def wfIsMaxBand {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  let B := wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m
  B ⊓ ∀' (∀' (wfCall2 B (wfBVar 0) (wfBVar 1) ⟹
    wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfVar 0) (wfVar 1)))

theorem wfSat_wfIsMaxBand {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfIsMaxBand I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![x, y] ↔
      IsMaxBandAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfIsMaxBand, IsMaxBandAt, wfEval_inf, wfEval_all, wfEval_imp, wfEval_wfCall2,
    wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfInterpLe]
  simp only [← wfSat_iff_wfEval, wfSat_wfBandReal]

/-- `(x, y)` realizes some `α ∈ plan.bandTypes m` with primary coordinate in the block starting at
`tStart` on `plan.bandChain m`. -/
@[expose] def BandBlockAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  let c := plan.bandChain m
  let k := plan.chainLvl c
  BlockStart w k.castSucc tStart ∧ InChainAt lvl₁ lvl₂ w c.1 tStart ∧
  (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
      I.dom (w.map Prod.fst) ∧
  InCurInt I loStrict hiStrict hasLo hasHi w x y ∧
  ∃ α ∈ plan.bandTypes m, Realizes52At lvl₁ lvl₂ plan.chainLvl w α x y ∧
    SameBlock w k.castSucc tStart (if plan.primUseSec α then y else x)

/-- FO formula for `BandBlockAt` (free vars `(tStart, x, y)`). -/
noncomputable def wfBandBlock {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  let c := plan.bandChain m
  let k := plan.chainLvl c
  wfCall1 (wfBlockStart k.castSucc) (wfVar 0) ⊓
  wfCall1 (wfInChain lvl₁ lvl₂ c.1) (wfVar 0) ⊓
  wfCall2 (wfInterpDom I) (wfVar 1) (wfVar 2) ⊓
  wfCall2 (wfInCurInt I loStrict hiStrict hasLo hasHi) (wfVar 1) (wfVar 2) ⊓
  wfFinsetDisj (plan.bandTypes m) fun α =>
    wfCall2 (wfRealizes52 lvl₁ lvl₂ plan.chainLvl α) (wfVar 1) (wfVar 2) ⊓
    wfCall2 (wfSameBlock k.castSucc) (wfVar 0) (if plan.primUseSec α then wfVar 2 else wfVar 1)

theorem wfSat_wfBandBlock {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfBandBlock, BandBlockAt, wfEval_inf, wfEval_wfCall1, wfEval_wfCall2,
    wfEval_wfFinsetDisj, wfTermEval_wfVar, Matrix.cons_val_zero, Matrix.cons_val_one,
    vec3_2, wfSat_wfBlockStart, wfSat_wfInChain, wfSat_wfInterpDom,
    wfSat_wfInCurInt, wfSat_wfRealizes52, wfSat_wfSameBlock]
  refine ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, α, hα, hr, hs⟩ => ⟨h1, h2, h3, h4, α, hα, hr, ?_⟩,
          fun ⟨h1, h2, h3, h4, α, hα, hr, hs⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, α, hα, hr, ?_⟩⟩
  · cases h : plan.primUseSec α <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, wfTermEval_wfVar, Matrix.cons_val_one,
        vec3_2] at hs ⊢ <;> exact hs
  · cases h : plan.primUseSec α <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, wfTermEval_wfVar, Matrix.cons_val_one,
        vec3_2] at hs ⊢ <;> exact hs

/-- `(x, y)` lies in the strict prefix (`< tStart` if asc, `> tStart` if desc) of band `m`. -/
@[expose] def BandPrefLtAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  ∃ sStart : Fin w.length,
    (if plan.bandDesc m then tStart < sStart else sStart < tStart) ∧
    BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y

theorem bandPrefLtAt_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ↔
      ∃ sStart : Fin w.length,
        (if plan.bandDesc m then tStart < sStart else sStart < tStart) ∧
        BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y := Iff.rfl

/-- `(x, y)` lies in the non-strict prefix (`≤ tStart` if asc, `≥ tStart` if desc) of band `m`. -/
@[expose] def BandPrefLeAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  ∃ sStart : Fin w.length,
    (if plan.bandDesc m then tStart ≤ sStart else sStart ≤ tStart) ∧
    BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y

theorem bandPrefLeAt_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ↔
      ∃ sStart : Fin w.length,
        (if plan.bandDesc m then tStart ≤ sStart else sStart ≤ tStart) ∧
        BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y := Iff.rfl

/-- FO formula for `BandPrefLtAt`. -/
noncomputable def wfBandPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  ∃' ((if plan.bandDesc m then wfLt (wfVar 0) (wfBVar 0) else wfLt (wfBVar 0) (wfVar 0)) ⊓
    wfCall3 (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfBVar 0) (wfVar 1) (wfVar 2))

theorem wfSat_wfBandPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfBandPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfBandPrefLt, BandPrefLtAt, wfEval_ex, wfEval_inf, wfEval_wfCall3, wfTermEval_wfVar,
    wfTermEval_wfBVar, Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, wfSat_wfBandBlock]
  refine exists_congr fun s => and_congr_left fun _ => ?_
  cases plan.bandDesc m <;> simp

/-- FO formula for `BandPrefLeAt`. -/
noncomputable def wfBandPrefLe {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  ∃' ((if plan.bandDesc m then wfLe (wfVar 0) (wfBVar 0) else wfLe (wfBVar 0) (wfVar 0)) ⊓
    wfCall3 (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfBVar 0) (wfVar 1) (wfVar 2))

theorem wfSat_wfBandPrefLe {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfBandPrefLe I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfBandPrefLe, BandPrefLeAt, wfEval_ex, wfEval_inf, wfEval_wfCall3, wfTermEval_wfVar,
    wfTermEval_wfBVar, Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, wfSat_wfBandBlock]
  refine exists_congr fun s => and_congr_left fun _ => ?_
  cases plan.bandDesc m <;> simp

/-- `tStart` is a record-maximum step block start of band `m`. -/
@[expose] def IsStepStartAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart : Fin w.length) : Prop :=
  ∃ x y : Fin w.length,
    BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ∧
    ∀ x' y' : Fin w.length,
      BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x' y' →
      I.relLt (w.map Prod.fst)
        (x'.cast (List.length_map Prod.fst).symm, y'.cast (List.length_map Prod.fst).symm)
        (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)

/-- FO formula for `IsStepStartAt`. -/
noncomputable def wfIsStepStart {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∃' (∃' (wfCall3 (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
    ∀' (∀' (wfCall3 (wfBandPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
        (wfVar 0) (wfBVar 2) (wfBVar 3) ⟹
      wfCall4 (wfInterpLt I) (wfBVar 2) (wfBVar 3) (wfBVar 0) (wfBVar 1)))))

theorem wfSat_wfIsStepStart {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart : Fin w.length) :
    wfSat w (wfIsStepStart I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart] ↔
      IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart := by
  rw [wfSat_iff_wfEval]
  simp only [wfIsStepStart, IsStepStartAt, wfEval_ex, wfEval_inf, wfEval_all, wfEval_imp,
    wfEval_wfCall3, wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    snoc4_0, snoc4_1, snoc4_2, snoc4_3, Matrix.cons_val_zero, wfSat_wfBandBlock,
    wfSat_wfBandPrefLt, wfSat_wfInterpLt]

/-- `(x, y)` is the maximum of `BandPrefLtAt tStart`. -/
@[expose] def IsMaxPrefLtAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ∧
  ∀ x' y' : Fin w.length,
    BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x' y' →
    I.relLe (w.map Prod.fst)
      (x'.cast (List.length_map Prod.fst).symm, y'.cast (List.length_map Prod.fst).symm)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)

/-- `(x, y)` is the maximum of `BandPrefLeAt tStart`. -/
@[expose] def IsMaxPrefLeAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ∧
  ∀ x' y' : Fin w.length,
    BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x' y' →
    I.relLe (w.map Prod.fst)
      (x'.cast (List.length_map Prod.fst).symm, y'.cast (List.length_map Prod.fst).symm)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)

/-- FO formula for `IsMaxPrefLtAt` (free vars `(tStart, x, y)`). -/
noncomputable def wfIsMaxPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  let P := wfBandPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m
  P ⊓ ∀' (∀' (wfCall3 P (wfVar 0) (wfBVar 0) (wfBVar 1) ⟹
    wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfVar 1) (wfVar 2)))

theorem wfSat_wfIsMaxPrefLt {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfIsMaxPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      IsMaxPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfIsMaxPrefLt, IsMaxPrefLtAt, wfEval_inf, wfEval_all, wfEval_imp, wfEval_wfCall3,
    wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, wfSat_wfInterpLe]
  simp only [← wfSat_iff_wfEval, wfSat_wfBandPrefLt]

/-- FO formula for `IsMaxPrefLeAt` (free vars `(tStart, x, y)`). -/
noncomputable def wfIsMaxPrefLe {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  let P := wfBandPrefLe I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m
  P ⊓ ∀' (∀' (wfCall3 P (wfVar 0) (wfBVar 0) (wfBVar 1) ⟹
    wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfVar 1) (wfVar 2)))

theorem wfSat_wfIsMaxPrefLe {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfIsMaxPrefLe I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      IsMaxPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfIsMaxPrefLe, IsMaxPrefLeAt, wfEval_inf, wfEval_all, wfEval_imp, wfEval_wfCall3,
    wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, wfSat_wfInterpLe]
  simp only [← wfSat_iff_wfEval, wfSat_wfBandPrefLe]

/-- `(x, y)` lies in the convex slice of band `m` at block start `tStart`. -/
@[expose] def InSliceAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) : Prop :=
  (∃ w₁ w₂ : Fin w.length,
    BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
    I.relLe (w.map Prod.fst)
      (w₁.cast (List.length_map Prod.fst).symm, w₂.cast (List.length_map Prod.fst).symm)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)) ∧
  (∀ y₁ y₂ : Fin w.length,
    BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart y₁ y₂ →
    I.relLt (w.map Prod.fst)
      (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)) ∧
  (∃ y₁ y₂ : Fin w.length,
    BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart y₁ y₂ ∧
    I.relLe (w.map Prod.fst)
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)
      (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm))

theorem inSliceAt_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ↔
      (∃ w₁ w₂ : Fin w.length,
        BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w w₁ w₂ ∧
        I.relLe (w.map Prod.fst)
          (w₁.cast (List.length_map Prod.fst).symm, w₂.cast (List.length_map Prod.fst).symm)
          (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)) ∧
      (∀ y₁ y₂ : Fin w.length,
        BandPrefLtAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart y₁ y₂ →
        I.relLt (w.map Prod.fst)
          (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm)
          (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)) ∧
      (∃ y₁ y₂ : Fin w.length,
        BandPrefLeAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart y₁ y₂ ∧
        I.relLe (w.map Prod.fst)
          (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm)
          (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm)) :=
  Iff.rfl

/-- FO formula for `InSliceAt` (free vars `(tStart, x, y)`). -/
noncomputable def wfInSlice {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C)))) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  (∃' (∃' (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfBVar 0) (wfBVar 1) ⊓
    wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfVar 1) (wfVar 2)))) ⊓
  (∀' (∀' (wfCall3 (wfBandPrefLt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfVar 0) (wfBVar 0) (wfBVar 1) ⟹
    wfCall4 (wfInterpLt I) (wfBVar 0) (wfBVar 1) (wfVar 1) (wfVar 2)))) ⊓
  (∃' (∃' (wfCall3 (wfBandPrefLe I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
      (wfVar 0) (wfBVar 0) (wfBVar 1) ⊓
    wfCall4 (wfInterpLe I) (wfVar 1) (wfVar 2) (wfBVar 0) (wfBVar 1))))

theorem wfSat_wfInSlice {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))))
    (w : List (RectAlpha Γ H R)) (tStart x y : Fin w.length) :
    wfSat w (wfInSlice I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) ![tStart, x, y] ↔
      InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfInSlice, InSliceAt, wfEval_inf, wfEval_ex, wfEval_all, wfEval_imp, wfEval_wfCall2,
    wfEval_wfCall3, wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_0, snoc2_1,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, wfSat_wfBandReal, wfSat_wfBandPrefLt,
    wfSat_wfBandPrefLe, wfSat_wfInterpLe, wfSat_wfInterpLt]
  tauto

/-- Position `z` lies in the `48`-block window starting at `tStart` (if `desc = false`) or ending
at `tStart` (if `desc = true`) on chain `c` at level `k + 1`. -/
@[expose] def InWin48At {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : ℕ) (k : Fin H) (desc : Bool) (w : List (RectAlpha Γ H R))
    (tStart z : Fin w.length) : Prop :=
  InChainAt lvl₁ lvl₂ w c z ∧
  ∃ zStart : Fin w.length,
    BlockStart w k.castSucc zStart ∧ SameBlock w k.castSucc zStart z ∧
    if desc then
      zStart ≤ tStart ∧
      ¬ bandGap ≤ finCard fun u : Fin w.length =>
        zStart ≤ u ∧ u < tStart ∧ BlockStart w k.castSucc u
    else
      tStart ≤ zStart ∧
      ¬ bandGap ≤ finCard fun u : Fin w.length =>
        tStart ≤ u ∧ u < zStart ∧ BlockStart w k.castSucc u

/-- FO formula for `InWin48At` (free vars `(tStart, z)`). -/
noncomputable def wfInWin48 {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (c : ℕ) (k : Fin H) (desc : Bool) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfCall1 (wfInChain lvl₁ lvl₂ c) (wfVar 1) ⊓
  ∃' (wfCall1 (wfBlockStart k.castSucc) (wfBVar 0) ⊓
    wfCall2 (wfSameBlock k.castSucc) (wfBVar 0) (wfVar 1) ⊓
    if desc then
      wfLe (wfBVar 0) (wfVar 0) ⊓
      ∼(wfCall2 (wfCountLt (wfBlockStart k.castSucc) bandGap) (wfBVar 0) (wfVar 0))
    else
      wfLe (wfVar 0) (wfBVar 0) ⊓
      ∼(wfCall2 (wfCountLt (wfBlockStart k.castSucc) bandGap) (wfVar 0) (wfBVar 0)))

theorem wfSat_wfInWin48 {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : ℕ) (k : Fin H) (desc : Bool) (w : List (RectAlpha Γ H R))
    (tStart z : Fin w.length) :
    wfSat w (wfInWin48 lvl₁ lvl₂ c k desc) ![tStart, z] ↔
      InWin48At lvl₁ lvl₂ c k desc w tStart z := by
  rw [wfSat_iff_wfEval]
  simp only [wfInWin48, InWin48At, wfEval_inf, wfEval_ex, wfEval_wfCall1, wfEval_wfCall2,
    wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    wfSat_wfInChain, wfSat_wfBlockStart, wfSat_wfSameBlock]
  refine and_congr_right fun _ => exists_congr fun zStart => ?_
  cases desc
  · simp only [Bool.false_eq_true, ↓reduceIte, wfEval_inf, wfEval_wfLe, wfEval_not,
      wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar, Matrix.cons_val_zero,
      wfSat_wfCountLt, and_assoc]
    have hfc : finCard (fun u : Fin w.length =>
          tStart ≤ u ∧ u < zStart ∧ wfSat w (wfBlockStart k.castSucc) ![u]) =
        finCard (fun u : Fin w.length => tStart ≤ u ∧ u < zStart ∧ BlockStart w k.castSucc u) :=
      finCard_congr fun u =>
        and_congr_right fun _ => and_congr_right fun _ => wfSat_wfBlockStart _ _ _
    rw [hfc]
  · simp only [↓reduceIte, wfEval_inf, wfEval_wfLe, wfEval_not, wfEval_wfCall2, wfTermEval_wfVar,
      wfTermEval_wfBVar, Matrix.cons_val_zero, wfSat_wfCountLt, and_assoc]
    have hfc : finCard (fun u : Fin w.length =>
          zStart ≤ u ∧ u < tStart ∧ wfSat w (wfBlockStart k.castSucc) ![u]) =
        finCard (fun u : Fin w.length => zStart ≤ u ∧ u < tStart ∧ BlockStart w k.castSucc u) :=
      finCard_congr fun u =>
        and_congr_right fun _ => and_congr_right fun _ => wfSat_wfBlockStart _ _ _
    rw [hfc]

/-- Direct FO-testable matching condition `MatchesPlan`: certifies exact chain/external counts and
levels, band coverage of `TopActiveAt`, nonemptiness and strict ordering of bands, and `48`-block
window localization of `TopActiveAt` on every record-maximum slice. -/
@[expose] def MatchesPlan {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (w : List (RectAlpha Γ H R)) : Prop :=
  finCard (fun a : Fin w.length => LongChainStart lvl₁ lvl₂ w a) = plan.numChains.1 ∧
  (∀ c : Fin (maxChains H R C), c.1 < plan.numChains.1 →
    ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c.1 a b →
      LongChainSpan lvl₁ lvl₂ w (plan.chainLvl c) a b) ∧
  finCard (fun z : Fin w.length => ExtAt lvl₁ lvl₂ w z) = plan.numExt.1 ∧
  (∀ x y : Fin w.length, TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
    ∃ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
      m.1 < plan.numBands.1 ∧
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y) ∧
  (∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
    m.1 < plan.numBands.1 →
    ∃ x y : Fin w.length, BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y) ∧
  (∀ m₁ m₂ : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
    m₁.1 < m₂.1 → m₂.1 < plan.numBands.1 →
    ∀ x₁ y₁ x₂ y₂ : Fin w.length,
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₁ w x₁ y₁ →
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₂ w x₂ y₂ →
      I.relLt (w.map Prod.fst)
        (x₁.cast (List.length_map Prod.fst).symm, y₁.cast (List.length_map Prod.fst).symm)
        (x₂.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm)) ∧
  (∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
    m.1 < plan.numBands.1 →
    ∀ tStart x y : Fin w.length,
      IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart →
      InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y →
      TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
      InWin48At lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
        (plan.bandDesc m) w tStart x ∨
      InWin48At lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
        (plan.bandDesc m) w tStart y) ∧
  (∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
    m.1 < plan.numBands.1 →
    ∀ x y : Fin w.length,
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y →
      ∃ sStart : Fin w.length,
        BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y)

/-- FO sentence for `MatchesPlan`. -/
noncomputable def wfMatchesPlan {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C) :
    (wordLanguage (RectAlpha Γ H R)).Sentence :=
  let B := Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))
  wfCardEq (wfLongChainStart lvl₁ lvl₂) plan.numChains.1 ⊓
  (wfFinConj fun c : Fin (maxChains H R C) =>
    if c.1 < plan.numChains.1 then
      ∀' (∀' (wfCall2 (wfChainBounds lvl₁ lvl₂ c.1) (wfBVar 0) (wfBVar 1) ⟹
        wfCall2 (wfLongChainSpan lvl₁ lvl₂ (plan.chainLvl c)) (wfBVar 0) (wfBVar 1)))
    else ⊤) ⊓
  wfCardEq (wfExt lvl₁ lvl₂) plan.numExt.1 ⊓
  (∀' (∀' (wfCall2 (wfTopActive I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi) (wfBVar 0) (wfBVar 1) ⟹
    wfFinDisj fun m : Fin B =>
      if m.1 < plan.numBands.1 then
        wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) (wfBVar 0) (wfBVar 1)
      else ⊥))) ⊓
  (wfFinConj fun m : Fin B =>
    if m.1 < plan.numBands.1 then
      ∃' (∃' (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
        (wfBVar 0) (wfBVar 1)))
    else ⊤) ⊓
  (wfFinConj fun m₁ : Fin B => wfFinConj fun m₂ : Fin B =>
    if m₁.1 < m₂.1 ∧ m₂.1 < plan.numBands.1 then
      ∀' (∀' (∀' (∀' (
        (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₁)
            (wfBVar 0) (wfBVar 1) ⊓
         wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₂)
            (wfBVar 2) (wfBVar 3)) ⟹
        wfCall4 (wfInterpLt I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))))
    else ⊤) ⊓
  (wfFinConj fun m : Fin B =>
    if m.1 < plan.numBands.1 then
      ∀' (∀' (∀' (
        (wfCall1 (wfIsStepStart I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) (wfBVar 0) ⊓
         wfCall3 (wfInSlice I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
            (wfBVar 0) (wfBVar 1) (wfBVar 2) ⊓
         wfCall2 (wfTopActive I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi)
            (wfBVar 1) (wfBVar 2)) ⟹
        (wfCall2 (wfInWin48 lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
            (plan.bandDesc m)) (wfBVar 0) (wfBVar 1) ⊔
         wfCall2 (wfInWin48 lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
            (plan.bandDesc m)) (wfBVar 0) (wfBVar 2)))))
    else ⊤) ⊓
  (wfFinConj fun m : Fin B =>
    if m.1 < plan.numBands.1 then
      ∀' (∀' (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
          (wfBVar 0) (wfBVar 1) ⟹
        ∃' (wfCall3 (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
          (wfBVar 2) (wfBVar 0) (wfBVar 1))))
    else ⊤)

theorem wfSat_wfMatchesPlan {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C)
    (w : List (RectAlpha Γ H R)) :
    wfSat w (wfMatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan) Empty.elim ↔
      MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w := by
  rw [wfSat_iff_wfEval]
  unfold wfMatchesPlan MatchesPlan
  simp only [wfEval_inf]
  have h1 : wfEval w (wfCardEq (wfLongChainStart lvl₁ lvl₂) plan.numChains.1) Empty.elim Fin.elim0 ↔
      finCard (fun a : Fin w.length => LongChainStart lvl₁ lvl₂ w a) = plan.numChains.1 := by
    rw [← wfSat_iff_wfEval, wfSat_wfCardEq,
      finCard_congr fun a => wfSat_wfLongChainStart lvl₁ lvl₂ w a]
  have h2 : wfEval w (wfFinConj fun c : Fin (maxChains H R C) =>
      if c.1 < plan.numChains.1 then
        ∀' (∀' (wfCall2 (wfChainBounds lvl₁ lvl₂ c.1) (wfBVar 0) (wfBVar 1) ⟹
          wfCall2 (wfLongChainSpan lvl₁ lvl₂ (plan.chainLvl c)) (wfBVar 0) (wfBVar 1)))
      else ⊤) Empty.elim Fin.elim0 ↔
      ∀ c : Fin (maxChains H R C), c.1 < plan.numChains.1 →
        ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c.1 a b →
          LongChainSpan lvl₁ lvl₂ w (plan.chainLvl c) a b := by
    simp only [wfEval_wfFinConj]
    refine forall_congr' fun c => ?_
    by_cases hc : c.1 < plan.numChains.1 <;>
      simp [hc, wfSat_wfChainBounds, wfSat_wfLongChainSpan, snoc1_0, snoc2_1]
  have h3 : wfEval w (wfCardEq (wfExt lvl₁ lvl₂) plan.numExt.1) Empty.elim Fin.elim0 ↔
      finCard (fun z : Fin w.length => ExtAt lvl₁ lvl₂ w z) = plan.numExt.1 := by
    rw [← wfSat_iff_wfEval, wfSat_wfCardEq, finCard_congr fun z => wfSat_wfExt lvl₁ lvl₂ w z]
  have h4 : wfEval w (∀' (∀' (wfCall2 (wfTopActive I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi)
        (wfBVar 0) (wfBVar 1) ⟹
      wfFinDisj fun m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))) =>
        if m.1 < plan.numBands.1 then
          wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
            (wfBVar 0) (wfBVar 1)
        else ⊥))) Empty.elim Fin.elim0 ↔
      ∀ x y : Fin w.length, TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
        ∃ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
          m.1 < plan.numBands.1 ∧
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y := by
    simp only [wfEval_all, wfEval_imp, wfEval_wfCall2, wfEval_wfFinDisj, wfTermEval_wfBVar,
      snoc2_0, snoc2_1, wfSat_wfTopActive]
    refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      exists_congr fun m => ?_
    by_cases hm : m.1 < plan.numBands.1 <;> simp [hm, wfSat_wfBandReal, snoc1_0, snoc2_1]
  have h5 : wfEval w (wfFinConj fun m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C)
        (maxExt R C))) =>
      if m.1 < plan.numBands.1 then
        ∃' (∃' (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
          (wfBVar 0) (wfBVar 1)))
      else ⊤) Empty.elim Fin.elim0 ↔
      ∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
        m.1 < plan.numBands.1 →
        ∃ x y : Fin w.length,
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y := by
    simp only [wfEval_wfFinConj]
    refine forall_congr' fun m => ?_
    by_cases hm : m.1 < plan.numBands.1 <;> simp [hm, wfSat_wfBandReal, snoc1_0, snoc2_1]
  have h6 : wfEval w (wfFinConj fun m₁ : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C)
        (maxExt R C))) =>
      wfFinConj fun m₂ : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))) =>
        if m₁.1 < m₂.1 ∧ m₂.1 < plan.numBands.1 then
          ∀' (∀' (∀' (∀' (
            (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₁)
                (wfBVar 0) (wfBVar 1) ⊓
             wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₂)
                (wfBVar 2) (wfBVar 3)) ⟹
            wfCall4 (wfInterpLt I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))))
        else ⊤) Empty.elim Fin.elim0 ↔
      ∀ m₁ m₂ : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
        m₁.1 < m₂.1 → m₂.1 < plan.numBands.1 →
        ∀ x₁ y₁ x₂ y₂ : Fin w.length,
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₁ w x₁ y₁ →
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m₂ w x₂ y₂ →
          I.relLt (w.map Prod.fst)
            (x₁.cast (List.length_map Prod.fst).symm, y₁.cast (List.length_map Prod.fst).symm)
            (x₂.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm) := by
    simp only [wfEval_wfFinConj]
    refine forall_congr' fun m₁ => forall_congr' fun m₂ => ?_
    by_cases hm : m₁.1 < m₂.1 ∧ m₂.1 < plan.numBands.1
    · simp only [hm.1, hm.2, and_self, ↓reduceIte, wfEval_all, wfEval_imp, wfEval_inf,
        wfEval_wfCall2, wfEval_wfCall4, wfTermEval_wfBVar, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
        wfSat_wfBandReal, wfSat_wfInterpLt]
      constructor
      · intro h _ _ x₁ y₁ x₂ y₂ hb1 hb2; exact h x₁ y₁ x₂ y₂ ⟨hb1, hb2⟩
      · intro h x₁ y₁ x₂ y₂ ⟨hb1, hb2⟩; exact h trivial trivial x₁ y₁ x₂ y₂ hb1 hb2
    · simp only [hm, ↓reduceIte, wfEval_top, true_iff]
      intro hlt1 hlt2; exact absurd ⟨hlt1, hlt2⟩ hm
  have h7 : wfEval w (wfFinConj fun m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C)
        (maxExt R C))) =>
      if m.1 < plan.numBands.1 then
        ∀' (∀' (∀' (
          (wfCall1 (wfIsStepStart I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m) (wfBVar 0) ⊓
           wfCall3 (wfInSlice I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
              (wfBVar 0) (wfBVar 1) (wfBVar 2) ⊓
           wfCall2 (wfTopActive I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi)
              (wfBVar 1) (wfBVar 2)) ⟹
          (wfCall2 (wfInWin48 lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
              (plan.bandDesc m)) (wfBVar 0) (wfBVar 1) ⊔
           wfCall2 (wfInWin48 lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
              (plan.bandDesc m)) (wfBVar 0) (wfBVar 2)))))
      else ⊤) Empty.elim Fin.elim0 ↔
      ∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
        m.1 < plan.numBands.1 →
        ∀ tStart x y : Fin w.length,
          IsStepStartAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart →
          InSliceAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y →
          TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y →
          InWin48At lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
            (plan.bandDesc m) w tStart x ∨
          InWin48At lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
            (plan.bandDesc m) w tStart y := by
    simp only [wfEval_wfFinConj]
    refine forall_congr' fun m => ?_
    by_cases hm : m.1 < plan.numBands.1
    · simp only [hm, ↓reduceIte, wfEval_all, wfEval_imp, wfEval_inf, wfEval_sup, wfEval_wfCall1,
        wfEval_wfCall2, wfEval_wfCall3, wfTermEval_wfBVar, snoc3_0, snoc3_1, snoc3_2,
        wfSat_wfIsStepStart, wfSat_wfInSlice, wfSat_wfTopActive, wfSat_wfInWin48]
      constructor
      · intro h _ t x y hs hsl ht; exact h t x y ⟨⟨hs, hsl⟩, ht⟩
      · intro h t x y ⟨⟨hs, hsl⟩, ht⟩; exact h trivial t x y hs hsl ht
    · simp only [hm, ↓reduceIte, wfEval_top, true_iff]
      intro hlt; exact False.elim hlt
  have h8 : wfEval w (wfFinConj fun m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C)
        (maxExt R C))) =>
      if m.1 < plan.numBands.1 then
        ∀' (∀' (wfCall2 (wfBandReal I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
            (wfBVar 0) (wfBVar 1) ⟹
          ∃' (wfCall3 (wfBandBlock I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m)
            (wfBVar 2) (wfBVar 0) (wfBVar 1))))
      else ⊤) Empty.elim Fin.elim0 ↔
      ∀ m : Fin (Nat.card (ActiveSpec Γ I.qRank (maxChains H R C) (maxExt R C))),
        m.1 < plan.numBands.1 →
        ∀ x y : Fin w.length,
          BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y →
          ∃ sStart : Fin w.length,
            BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w sStart x y := by
    simp only [wfEval_wfFinConj]
    refine forall_congr' fun m => ?_
    by_cases hm : m.1 < plan.numBands.1
    · simp only [hm, ↓reduceIte, wfEval_all, wfEval_imp, wfEval_ex, wfEval_wfCall2,
        wfEval_wfCall3, wfTermEval_wfBVar, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2,
        wfSat_wfBandReal, wfSat_wfBandBlock]
      exact ⟨fun h _ => h, fun h => h trivial⟩
    · simp only [hm, ↓reduceIte, wfEval_top, true_iff]
      intro hlt; exact False.elim hlt
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
         fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩⟩

/-- For every `plan : StepPlan`, `{ w | MatchesPlan ... plan w }` is regular. -/
theorem isRegular_matchesPlan {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool) (plan : StepPlan Γ Ω I H R C) :
    Language.IsRegular { w : List (RectAlpha Γ H R) |
      MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w } := by
  let _ := Fintype.ofFinite Γ
  exact isRegular_of_wfSat_sentence
    (wfMatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan)
    fun w => (wfSat_wfMatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w).symm

end Papers.arxiv_2301_09234
