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

public import Papers.arxiv_2301_09234.FOChainExtract
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Completeness of `StepPlan` Matching on Valid Rectangle Words

This module bridges `Realizes52At` and `TopActiveAt` on a `WordChainCtx` to `ActiveSpec` and
`FOBands`, proving that every `ValidRectWord` matches at least one finite `StepPlan`.

## Main results

* `Papers.arxiv_2301_09234.exists_matchesPlan`: every `ValidRectWord` with level sum `≤ N + 1`
  satisfies `MatchesPlan` for some `plan : StepPlan Γ Ω I H R C`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

/-! ## Bridging `Realizes52At`, `TopActiveAt`, and `PrimAt` on `WordChainCtx` -/

private theorem realizesCoord52_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    {I : TwoDimFOInterp Γ Ω} {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {w : List (RectAlpha Γ H R)}
    (W : WordChainCtx (C := C) I lvl₁ lvl₂ w)
    (c : Fin W.ctx.numChains) (τ : RankType (wordLanguage Γ) I.qRank 1)
    (x bx ex : Fin w.length) :
    RealizesCoord52 lvl₁ lvl₂ I.qRank w c.1 (W.kOf c) τ x bx ex ↔
      ∃ (i : Fin (W.ctx.chain c).len) (ox : Fin ((W.ctx.chain c).block i).length),
        bx = W.s c i ∧ ex = W.e c i ∧ InMargin (W.ctx.chain c) bandBuf i ∧
        x.cast (List.length_map Prod.fst).symm = W.ctx.posOf c i ox ∧
        wordRankType I.qRank ((W.ctx.chain c).block i) ![ox] = τ := by
  constructor
  · rintro ⟨a, b, hcb, _, hin, hbx_st, hex_end, hbx_x, hx_ex, _, _, hxlt, hrt⟩
    rcases (W.hcb_iff c a b).1 hcb with ⟨rfl, rfl⟩
    obtain ⟨i, ox, hsi_x, hsi_le, _, hxeq⟩ := W.locate c hin.1 hin.2.1
    have hbx_eq : bx = W.s c i :=
      blockStart_unique hbx_st (W.s_start c i) (sameBlock_trans hbx_x (sameBlock_symm hsi_x))
    have hex_eq : ex = W.e c i :=
      blockEnd_unique hex_end (W.e_end c i)
        (sameBlock_trans (sameBlock_symm hx_ex)
          (sameBlock_trans (sameBlock_symm hsi_x) (W.se_same c i)))
    subst hbx_eq hex_eq
    have hsub := W.block_eq c i
    have hox_val : ox.1 = x.1 - (W.s c i).1 := by
      have h1 := W.bdry_start c i; have : (W.s c i).1 ≤ x.1 := hsi_le; omega
    have hrt' : wordRankType I.qRank ((W.ctx.chain c).block i) ![ox] = τ := by
      rw [← hrt]
      have hcast : ∀ (v₁ v₂ : List Γ) (hv : v₁ = v₂) (p₁ : Fin v₁.length) (p₂ : Fin v₂.length),
          p₁.1 = p₂.1 → wordRankType I.qRank v₁ ![p₁] = wordRankType I.qRank v₂ ![p₂] := by
        rintro v₁ _ rfl p₁ p₂ hp; rw [Fin.ext hp]
      exact hcast _ _ hsub ox ⟨x.1 - (W.s c i).1, hxlt⟩ hox_val
    exact ⟨i, ox, rfl, rfl, (W.inMargin_iff c bandBuf i hin.1 hin.2.1 hsi_x).2 hin,
      Fin.ext hxeq, hrt'⟩
  · rintro ⟨i, ox, rfl, rfl, hmarg, hpos, hrt⟩
    have hxeq : x.1 = (W.s c i).1 + ox.1 := by
      have h1 := congrArg Fin.val hpos
      change x.1 = (W.ctx.chain c).bdry i.castSucc + ox.1 at h1
      rwa [W.bdry_start c i] at h1
    have hsub := W.block_eq c i
    have hlen_sub : ((W.ctx.chain c).block i).length = (W.e c i).1 + 1 - (W.s c i).1 := by
      rw [hsub, List.length_take, List.length_drop, List.length_map, Nat.min_eq_left]
      have := (W.e c i).2; have : (W.s c i).1 ≤ (W.e c i).1 := W.s_le_e c i; omega
    have hsi_le : W.s c i ≤ x := Fin.le_def.2 (by omega)
    have hx_ei : x ≤ W.e c i := Fin.le_def.2 (by have := ox.2; omega)
    have hsi_x := sameBlock_convex hsi_le hx_ei (W.se_same c i)
    have hxlt : x.1 - (W.s c i).1 <
        (((w.map Prod.fst).drop (W.s c i).1).take ((W.e c i).1 + 1 - (W.s c i).1)).length := by
      rw [← hsub]; have := ox.2; omega
    have hrt' : wordRankType I.qRank
        (((w.map Prod.fst).drop (W.s c i).1).take ((W.e c i).1 + 1 - (W.s c i).1))
        ![⟨x.1 - (W.s c i).1, hxlt⟩] = τ := by
      rw [← hrt]
      have hcast : ∀ (v₁ v₂ : List Γ) (hv : v₁ = v₂) (p₁ : Fin v₁.length) (p₂ : Fin v₂.length),
          p₁.1 = p₂.1 → wordRankType I.qRank v₁ ![p₁] = wordRankType I.qRank v₂ ![p₂] := by
        rintro v₁ _ rfl p₁ p₂ hp; rw [Fin.ext hp]
      exact hcast _ _ hsub.symm ⟨x.1 - (W.s c i).1, hxlt⟩ ox (by dsimp only; omega)
    exact ⟨W.aOf c, W.bOf c, (W.hcb_iff c _ _).2 ⟨rfl, rfl⟩, W.hspOf c,
      (W.inMargin_iff c bandBuf i (le_trans (W.s_bounds c i).1 hsi_le)
        (le_trans hx_ei (W.e_bounds c i).2) hsi_x).1 hmarg,
      W.s_start c i, W.e_end c i, hsi_x,
      sameBlock_trans (sameBlock_symm hsi_x) (W.se_same c i), hsi_le, hx_ei, hxlt, hrt'⟩

private theorem realizes52_iff_realizesMargin {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    {I : TwoDimFOInterp Γ Ω} {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {w : List (RectAlpha Γ H R)}
    (W : WordChainCtx (C := C) I lvl₁ lvl₂ w)
    (chainLvl : Fin (maxChains H R C) → Fin H)
    (hchainLvl : ∀ c : Fin W.ctx.numChains, chainLvl (c.castLE W.hS) = W.kOf c)
    (α : ActiveSpec Γ I.qRank W.ctx.numChains W.E) (x y : Fin w.length) :
    Realizes52At lvl₁ lvl₂ chainLvl w (α.castLE W.hS W.hE) x y ↔
      α.RealizesMargin W.ctx W.extPos bandBuf
        (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) := by
  have hpred_idx : ∀ (c : Fin W.ctx.numChains) (i j : Fin (W.ctx.chain c).len),
      (W.e c i < W.s c j ∧ ∀ z : Fin w.length, W.e c i < z → ¬ z < W.s c j) ↔ j.1 = i.1 + 1 := by
    intro c i j
    constructor
    · rintro ⟨hlt, hbet⟩
      have hij : i < j := (W.s_strict c).lt_iff_lt.1 (lt_of_le_of_lt (W.s_le_e c i) hlt)
      have hi1 : i.1 + 1 < (W.ctx.chain c).len := by have : i.1 < j.1 := hij; have := j.2; omega
      have hsucc : (W.e c i).1 + 1 = (W.s c ⟨i.1 + 1, hi1⟩).1 := W.e_succ c i.1 hi1
      by_contra hne
      have hgt : i.1 + 1 < j.1 := by have : i.1 < j.1 := hij; omega
      exact hbet (W.s c ⟨i.1 + 1, hi1⟩) (Fin.lt_def.2 (by omega))
        ((W.s_strict c) (Fin.mk_lt_mk.2 hgt))
    · intro hjeq
      have hi1 : i.1 + 1 < (W.ctx.chain c).len := by have := j.2; omega
      have hj' : j = ⟨i.1 + 1, hi1⟩ := Fin.ext hjeq
      have hsucc : (W.e c i).1 + 1 = (W.s c ⟨i.1 + 1, hi1⟩).1 := W.e_succ c i.1 hi1
      rw [← hj'] at hsucc
      exact ⟨Fin.lt_def.2 (by omega), fun z h1 h2 => by
        have : (W.e c i).1 < z.1 := h1; have : z.1 < (W.s c j).1 := h2; omega⟩
  have hsep_idx : ∀ (c : Fin W.ctx.numChains) (i j : Fin (W.ctx.chain c).len),
      (W.e c i < W.s c j ∧ ¬ (W.e c i < W.s c j ∧
        ∀ z : Fin w.length, W.e c i < z → ¬ z < W.s c j)) ↔ i.1 + 2 ≤ j.1 := by
    intro c i j
    rw [hpred_idx c i j]
    constructor
    · rintro ⟨hlt, hne⟩
      have hij : i < j := (W.s_strict c).lt_iff_lt.1 (lt_of_le_of_lt (W.s_le_e c i) hlt)
      have : i.1 < j.1 := hij; omega
    · intro hle
      have hi1 : i.1 + 1 < (W.ctx.chain c).len := by have := j.2; omega
      have hsucc : (W.e c i).1 + 1 = (W.s c ⟨i.1 + 1, hi1⟩).1 := W.e_succ c i.1 hi1
      have hs_lt : W.s c ⟨i.1 + 1, hi1⟩ < W.s c j := (W.s_strict c) (Fin.mk_lt_mk.2 (by omega))
      exact ⟨Fin.lt_def.2 (by have : (W.s c ⟨i.1 + 1, hi1⟩).1 < (W.s c j).1 := hs_lt; omega),
        by omega⟩
  cases α with
  | rect c₁ c₂ hne τ₁ τ₂ =>
    change ((∃ bx ex, RealizesCoord52 lvl₁ lvl₂ I.qRank w (c₁.castLE W.hS).1
        (chainLvl (c₁.castLE W.hS)) τ₁ x bx ex) ∧
      (∃ by_ ey, RealizesCoord52 lvl₁ lvl₂ I.qRank w (c₂.castLE W.hS).1
        (chainLvl (c₂.castLE W.hS)) τ₂ y by_ ey)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W]
    constructor
    · rintro ⟨⟨_, _, i, ox, rfl, rfl, hi, hpx, htx⟩, ⟨_, _, j, oy, rfl, rfl, hj, hpy, hty⟩⟩
      exact ⟨i, j, ox, oy, hi, hj, hpx, hpy, htx, hty⟩
    · rintro ⟨i, j, ox, oy, hi, hj, hpx, hpy, htx, hty⟩
      exact ⟨⟨_, _, i, ox, rfl, rfl, hi, hpx, htx⟩, ⟨_, _, j, oy, rfl, rfl, hj, hpy, hty⟩⟩
  | upperTri c τ₁ τ₂ =>
    change (∃ bx ex by_ ey,
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₁ x bx ex ∧
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₂ y by_ ey ∧
      ex < by_ ∧ ¬(ex < by_ ∧ ∀ z, ex < z → ¬z < by_)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W]
    constructor
    · rintro ⟨bx, ex, by_, ey, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hlt, hnp⟩
      exact ⟨i, j, ox, oy, hi, hj, (hsep_idx c i j).1 ⟨hlt, hnp⟩, hpx, hpy, htx, hty⟩
    · rintro ⟨i, j, ox, oy, hi, hj, hij, hpx, hpy, htx, hty⟩
      have hs := (hsep_idx c i j).2 hij
      exact ⟨_, _, _, _, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hs.1, hs.2⟩
  | lowerTri c τ₁ τ₂ =>
    change (∃ bx ex by_ ey,
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₁ x bx ex ∧
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₂ y by_ ey ∧
      ey < bx ∧ ¬(ey < bx ∧ ∀ z, ey < z → ¬z < bx)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W]
    constructor
    · rintro ⟨bx, ex, by_, ey, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hlt, hnp⟩
      exact ⟨i, j, ox, oy, hi, hj, (hsep_idx c j i).1 ⟨hlt, hnp⟩, hpx, hpy, htx, hty⟩
    · rintro ⟨i, j, ox, oy, hi, hj, hji, hpx, hpy, htx, hty⟩
      have hs := (hsep_idx c j i).2 hji
      exact ⟨_, _, _, _, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hs.1, hs.2⟩
  | adjUp c τ₁ τ₂ =>
    change (∃ bx ex by_ ey,
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₁ x bx ex ∧
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₂ y by_ ey ∧
      (ex < by_ ∧ ∀ z, ex < z → ¬z < by_)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W]
    constructor
    · rintro ⟨bx, ex, by_, ey, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hp⟩
      exact ⟨i, j, ox, oy, hi, hj, (hpred_idx c i j).1 hp, hpx, hpy, htx, hty⟩
    · rintro ⟨i, j, ox, oy, hi, hj, hij, hpx, hpy, htx, hty⟩
      exact ⟨_, _, _, _, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, (hpred_idx c i j).2 hij⟩
  | adjDown c τ₁ τ₂ =>
    change (∃ bx ex by_ ey,
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₁ x bx ex ∧
      RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1 (chainLvl (c.castLE W.hS)) τ₂ y by_ ey ∧
      (ey < bx ∧ ∀ z, ey < z → ¬z < bx)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W]
    constructor
    · rintro ⟨bx, ex, by_, ey, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, hp⟩
      exact ⟨i, j, ox, oy, hi, hj, (hpred_idx c j i).1 hp, hpx, hpy, htx, hty⟩
    · rintro ⟨i, j, ox, oy, hi, hj, hji, hpx, hpy, htx, hty⟩
      exact ⟨_, _, _, _, ⟨i, ox, rfl, rfl, hi, hpx, htx⟩,
        ⟨j, oy, rfl, rfl, hj, hpy, hty⟩, (hpred_idx c j i).2 hji⟩
  | extRight c e τ =>
    change ((∃ bx ex, RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1
        (chainLvl (c.castLE W.hS)) τ x bx ex) ∧
      ExtNth lvl₁ lvl₂ w (e.castLE W.hE).1 y) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W, W.hextNth_iff]
    constructor
    · rintro ⟨⟨_, _, i, ox, rfl, rfl, hi, hpx, htx⟩, rfl⟩
      exact ⟨i, ox, hi, hpx, (W.hextPos_eq e).symm, htx⟩
    · rintro ⟨i, ox, hi, hpx, hpy, htx⟩
      exact ⟨⟨_, _, i, ox, rfl, rfl, hi, hpx, htx⟩,
        Fin.ext (by simpa [W.hextPos_eq] using congrArg Fin.val hpy)⟩
  | extLeft c e τ =>
    change (ExtNth lvl₁ lvl₂ w (e.castLE W.hE).1 x ∧
      (∃ by_ ey, RealizesCoord52 lvl₁ lvl₂ I.qRank w (c.castLE W.hS).1
        (chainLvl (c.castLE W.hS)) τ y by_ ey)) ↔ _
    simp only [Fin.val_castLE, hchainLvl, realizesCoord52_iff W, W.hextNth_iff]
    constructor
    · rintro ⟨rfl, ⟨_, _, j, oy, rfl, rfl, hj, hpy, hty⟩⟩
      exact ⟨j, oy, hj, (W.hextPos_eq e).symm, hpy, hty⟩
    · rintro ⟨j, oy, hj, hpx, hpy, hty⟩
      exact ⟨Fin.ext (by simpa [W.hextPos_eq] using congrArg Fin.val hpx),
        ⟨_, _, j, oy, rfl, rfl, hj, hpy, hty⟩⟩
  | diag c τ =>
    change (∃ a b bx ex, ChainBounds lvl₁ lvl₂ w (c.castLE W.hS).1 a b ∧
      LongChainSpan lvl₁ lvl₂ w (chainLvl (c.castLE W.hS)) a b ∧
      InMarginBlock w (chainLvl (c.castLE W.hS)).castSucc bandBuf a b x ∧
      BlockStart w (chainLvl (c.castLE W.hS)).castSucc bx ∧
      BlockEnd w (chainLvl (c.castLE W.hS)).castSucc ex ∧
      SameBlock w (chainLvl (c.castLE W.hS)).castSucc bx x ∧
      SameBlock w (chainLvl (c.castLE W.hS)).castSucc x ex ∧
      SameBlock w (chainLvl (c.castLE W.hS)).castSucc bx y ∧
      SameBlock w (chainLvl (c.castLE W.hS)).castSucc y ex ∧
      bx ≤ x ∧ x ≤ ex ∧ bx ≤ y ∧ y ≤ ex ∧
      ∃ (hx : x.1 - bx.1 < (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length)
        (hy : y.1 - bx.1 < (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1)).length),
        wordRankType I.qRank (((w.map Prod.fst).drop bx.1).take (ex.1 + 1 - bx.1))
          ![⟨x.1 - bx.1, hx⟩, ⟨y.1 - bx.1, hy⟩] = τ) ↔ _
    simp only [Fin.val_castLE, hchainLvl]
    constructor
    · rintro ⟨a, b, bx, ex, hcb, _, hin, hbx_st, hex_end, hbx_x, hx_ex, hbx_y, hy_ex,
        _, _, hbx_le_y, _, hxlt, hylt, hrt⟩
      rcases (W.hcb_iff c a b).1 hcb with ⟨rfl, rfl⟩
      obtain ⟨i, ox, hsi_x, hsi_le_x, _, hxeq⟩ := W.locate c hin.1 hin.2.1
      have hbx_eq : bx = W.s c i :=
        blockStart_unique hbx_st (W.s_start c i) (sameBlock_trans hbx_x (sameBlock_symm hsi_x))
      have hex_eq : ex = W.e c i :=
        blockEnd_unique hex_end (W.e_end c i)
          (sameBlock_trans (sameBlock_symm hx_ex)
            (sameBlock_trans (sameBlock_symm hsi_x) (W.se_same c i)))
      subst hbx_eq hex_eq
      have hsub := W.block_eq c i
      have hoy : y.1 - (W.s c i).1 < ((W.ctx.chain c).block i).length := by rw [hsub]; exact hylt
      let oy : Fin ((W.ctx.chain c).block i).length := ⟨y.1 - (W.s c i).1, hoy⟩
      have hyeq : y.cast (List.length_map Prod.fst).symm = W.ctx.posOf c i oy := Fin.ext (by
        change y.1 = (W.ctx.chain c).bdry i.castSucc + oy.1
        rw [W.bdry_start c i]; dsimp only [oy]; have : (W.s c i).1 ≤ y.1 := hbx_le_y; omega)
      have hox_val : ox.1 = x.1 - (W.s c i).1 := by
        have := W.bdry_start c i; have : (W.s c i).1 ≤ x.1 := hsi_le_x; omega
      have hrt' : wordRankType I.qRank ((W.ctx.chain c).block i) ![ox, oy] = τ := by
        rw [← hrt]
        have hcast : ∀ (v₁ v₂ : List Γ) (hv : v₁ = v₂) (p₁ q₁ : Fin v₁.length)
            (p₂ q₂ : Fin v₂.length), p₁.1 = p₂.1 → q₁.1 = q₂.1 →
            wordRankType I.qRank v₁ ![p₁, q₁] = wordRankType I.qRank v₂ ![p₂, q₂] := by
          rintro v₁ _ rfl p₁ q₁ p₂ q₂ hp hq; rw [Fin.ext hp, Fin.ext hq]
        exact hcast _ _ hsub ox oy ⟨x.1 - (W.s c i).1, hxlt⟩ ⟨y.1 - (W.s c i).1, hylt⟩ hox_val rfl
      exact ⟨i, ox, oy, (W.inMargin_iff c bandBuf i hin.1 hin.2.1 hsi_x).2 hin,
        Fin.ext hxeq, hyeq, hrt'⟩
    · rintro ⟨i, ox, oy, hmarg, hpx, hpy, hrt⟩
      have hxeq : x.1 = (W.s c i).1 + ox.1 := by
        have h1 := congrArg Fin.val hpx
        change x.1 = (W.ctx.chain c).bdry i.castSucc + ox.1 at h1
        rwa [W.bdry_start c i] at h1
      have hyeq : y.1 = (W.s c i).1 + oy.1 := by
        have h1 := congrArg Fin.val hpy
        change y.1 = (W.ctx.chain c).bdry i.castSucc + oy.1 at h1
        rwa [W.bdry_start c i] at h1
      have hsub := W.block_eq c i
      have hlen_sub : ((W.ctx.chain c).block i).length = (W.e c i).1 + 1 - (W.s c i).1 := by
        rw [hsub, List.length_take, List.length_drop, List.length_map, Nat.min_eq_left]
        have := (W.e c i).2; have : (W.s c i).1 ≤ (W.e c i).1 := W.s_le_e c i; omega
      have hsi_x_le : W.s c i ≤ x := Fin.le_def.2 (by omega)
      have hx_ei_le : x ≤ W.e c i := Fin.le_def.2 (by have := ox.2; omega)
      have hsi_y_le : W.s c i ≤ y := Fin.le_def.2 (by omega)
      have hy_ei_le : y ≤ W.e c i := Fin.le_def.2 (by have := oy.2; omega)
      have hsi_x := sameBlock_convex hsi_x_le hx_ei_le (W.se_same c i)
      have hsi_y := sameBlock_convex hsi_y_le hy_ei_le (W.se_same c i)
      have hxlt : x.1 - (W.s c i).1 <
          (((w.map Prod.fst).drop (W.s c i).1).take ((W.e c i).1 + 1 - (W.s c i).1)).length := by
        rw [← hsub]; have := ox.2; omega
      have hylt : y.1 - (W.s c i).1 <
          (((w.map Prod.fst).drop (W.s c i).1).take ((W.e c i).1 + 1 - (W.s c i).1)).length := by
        rw [← hsub]; have := oy.2; omega
      have hrt' : wordRankType I.qRank
          (((w.map Prod.fst).drop (W.s c i).1).take ((W.e c i).1 + 1 - (W.s c i).1))
          ![⟨x.1 - (W.s c i).1, hxlt⟩, ⟨y.1 - (W.s c i).1, hylt⟩] = τ := by
        rw [← hrt]
        have hcast : ∀ (v₁ v₂ : List Γ) (hv : v₁ = v₂) (p₁ q₁ : Fin v₁.length)
            (p₂ q₂ : Fin v₂.length), p₁.1 = p₂.1 → q₁.1 = q₂.1 →
            wordRankType I.qRank v₁ ![p₁, q₁] = wordRankType I.qRank v₂ ![p₂, q₂] := by
          rintro v₁ _ rfl p₁ q₁ p₂ q₂ hp hq; rw [Fin.ext hp, Fin.ext hq]
        exact hcast _ _ hsub.symm ⟨x.1 - (W.s c i).1, hxlt⟩ ⟨y.1 - (W.s c i).1, hylt⟩
          ox oy (by dsimp only; omega) (by dsimp only; omega)
      exact ⟨W.aOf c, W.bOf c, W.s c i, W.e c i, (W.hcb_iff c _ _).2 ⟨rfl, rfl⟩, W.hspOf c,
        (W.inMargin_iff c bandBuf i (le_trans (W.s_bounds c i).1 hsi_x_le)
          (le_trans hx_ei_le (W.e_bounds c i).2) hsi_x).1 hmarg,
        W.s_start c i, W.e_end c i, hsi_x,
        sameBlock_trans (sameBlock_symm hsi_x) (W.se_same c i), hsi_y,
        sameBlock_trans (sameBlock_symm hsi_y) (W.se_same c i),
        hsi_x_le, hx_ei_le, hsi_y_le, hy_ei_le, hxlt, hylt, hrt'⟩

/-- Every `TopActiveAt` pair realizes some `α : ActiveSpec` at margin `bandBuf = 52`. -/
private theorem topActive_exists_activeSpec {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C N : ℕ}
    {I : TwoDimFOInterp Γ Ω} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {loStrict hiStrict hasLo hasHi : Bool} {w : List (RectAlpha Γ H R)}
    (W : WordChainCtx (C := C) I lvl₁ lvl₂ w)
    {x y : Fin w.length}
    (htop : TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y) :
    ∃ α : ActiveSpec Γ I.qRank W.ctx.numChains W.E,
      α.RealizesMargin W.ctx W.extPos bandBuf
        (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) := by
  let castP : Fin w.length → Fin (w.map Prod.fst).length :=
    fun i => i.cast (List.length_map Prod.fst).symm
  rcases htop with ⟨_, _, r, hsum, hx, hy, hnf1, hnf2⟩
  have hcoord : ∀ (z : Fin w.length) (L : Fin (H + 1)),
      (L.1 = 0 → ExtAt lvl₁ lvl₂ w z) →
      (∀ k : Fin H, L = k.succ → UnionAt lvl₁ lvl₂ w k z ∧ ¬ FixedSide lvl₁ lvl₂ w k z) →
      (L.1 = 0 ∧ ∃ e : Fin W.E, castP z = W.extPos e) ∨
      (∃ (c : Fin W.ctx.numChains) (i : Fin (W.ctx.chain c).len)
          (oz : Fin ((W.ctx.chain c).block i).length),
        InMargin (W.ctx.chain c) bandBuf i ∧ castP z = W.ctx.posOf c i oz) := by
    intro z L hext0 hposL
    cases L using Fin.cases with
    | zero =>
      left
      obtain ⟨e, he⟩ := W.hextAt_ex z (hext0 rfl)
      exact ⟨rfl, e, by rw [W.hextPos_eq e, he]⟩
    | succ k =>
      right
      rcases hposL k rfl with ⟨hu, hnf⟩
      have hex : ∃ a b : Fin w.length, LongChainSpan lvl₁ lvl₂ w k a b ∧
          InMarginBlock w k.castSucc bandBuf a b z := by
        by_contra h; exact hnf ⟨hu, h⟩
      rcases hex with ⟨a, b, hsp, hin⟩
      obtain ⟨c, ha_eq⟩ := W.hlcs_ex a ⟨k, b, hsp⟩
      have hsp' := W.hspOf c; rw [ha_eq] at hsp'
      rcases longChainSpan_disjoint hsp hsp' with ⟨hk_eq, _, hb_eq⟩ | hlt | hgt
      · subst hk_eq hb_eq
        rw [← ha_eq] at hin
        obtain ⟨i, oz, hsi_z, _, _, hzeq⟩ := W.locate c hin.1 hin.2.1
        exact ⟨c, i, oz, (W.inMargin_iff c bandBuf i hin.1 hin.2.1 hsi_z).2 hin, Fin.ext hzeq⟩
      · exact absurd (lt_of_le_of_lt hsp.1 hlt) (lt_irrefl _)
      · exact absurd (lt_of_le_of_lt hsp'.1 hgt) (lt_irrefl _)
  have hcx := hcoord x (lvl₁ r) (fun h0 => ⟨r, Or.inl ⟨h0, hx⟩⟩)
    (fun k hk => ⟨⟨r, Or.inl ⟨hk, hx⟩⟩, hnf1 k hk⟩)
  have hcy := hcoord y (lvl₂ r) (fun h0 => ⟨r, Or.inr ⟨h0, hy⟩⟩)
    (fun k hk => ⟨⟨r, Or.inr ⟨hk, hy⟩⟩, hnf2 k hk⟩)
  rcases hcx with ⟨h1, e₁, he₁⟩ | ⟨c₁, i, ox, hi, hpx⟩
  · rcases hcy with ⟨h2, _, _⟩ | ⟨c₂, j, oy, hj, hpy⟩
    · omega
    · exact ⟨.extLeft c₂ e₁ (wordRankType I.qRank ((W.ctx.chain c₂).block j) ![oy]),
        j, oy, hj, he₁, hpy, rfl⟩
  · rcases hcy with ⟨_, e₂, he₂⟩ | ⟨c₂, j, oy, hj, hpy⟩
    · exact ⟨.extRight c₁ e₂ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox]),
        i, ox, hi, hpx, he₂, rfl⟩
    · by_cases hcc : c₁ = c₂
      · subst hcc
        by_cases h1 : i.1 + 2 ≤ j.1
        · exact ⟨.upperTri c₁ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox])
            (wordRankType I.qRank ((W.ctx.chain c₁).block j) ![oy]),
            i, j, ox, oy, hi, hj, h1, hpx, hpy, rfl, rfl⟩
        · by_cases h2 : j.1 + 2 ≤ i.1
          · exact ⟨.lowerTri c₁ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox])
              (wordRankType I.qRank ((W.ctx.chain c₁).block j) ![oy]),
              i, j, ox, oy, hi, hj, h2, hpx, hpy, rfl, rfl⟩
          · by_cases h3 : j.1 = i.1 + 1
            · exact ⟨.adjUp c₁ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox])
                (wordRankType I.qRank ((W.ctx.chain c₁).block j) ![oy]),
                i, j, ox, oy, hi, hj, h3, hpx, hpy, rfl, rfl⟩
            · by_cases h4 : i.1 = j.1 + 1
              · exact ⟨.adjDown c₁ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox])
                  (wordRankType I.qRank ((W.ctx.chain c₁).block j) ![oy]),
                  i, j, ox, oy, hi, hj, h4, hpx, hpy, rfl, rfl⟩
              · have hij : i = j := Fin.ext (by omega)
                subst hij
                exact ⟨.diag c₁ (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox, oy]),
                  i, ox, oy, hi, hpx, hpy, rfl⟩
      · exact ⟨.rect c₁ c₂ hcc (wordRankType I.qRank ((W.ctx.chain c₁).block i) ![ox])
          (wordRankType I.qRank ((W.ctx.chain c₂).block j) ![oy]),
          i, j, ox, oy, hi, hj, hpx, hpy, rfl, rfl⟩

private theorem posOf_in_spanBlock {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    {I : TwoDimFOInterp Γ Ω} {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {w : List (RectAlpha Γ H R)}
    (W : WordChainCtx (C := C) I lvl₁ lvl₂ w)
    {c₁ c₂ : Fin W.ctx.numChains} (hch : c₁ = c₂)
    (b : Fin (W.ctx.chain c₂).len) (o : Fin ((W.ctx.chain c₁).block (b.cast (by rw [hch]))).length)
    {z : Fin w.length}
    (hz : z.cast (List.length_map Prod.fst).symm = W.ctx.posOf c₁ (b.cast (by rw [hch])) o) :
    W.s c₂ b ≤ z ∧ z ≤ W.e c₂ b ∧ SameBlock w (W.kOf c₂).castSucc (W.s c₂ b) z := by
  subst hch
  have hz_val : z.1 = (W.s c₁ b).1 + o.1 := by
    have h1 := congrArg Fin.val hz
    change z.1 = (W.ctx.chain c₁).bdry b.castSucc + o.1 at h1
    rwa [W.bdry_start c₁ b] at h1
  have ho_lt : o.1 < (W.e c₁ b).1 + 1 - (W.s c₁ b).1 := by
    have h1 : o.1 < ((W.ctx.chain c₁).block b).length := o.2
    rw [W.block_eq c₁ b, List.length_take, List.length_drop, List.length_map,
      Nat.min_eq_left] at h1
    · exact h1
    · have := (W.e c₁ b).2; have : (W.s c₁ b).1 ≤ (W.e c₁ b).1 := W.s_le_e c₁ b; omega
  have h1 : W.s c₁ b ≤ z := Fin.le_def.2 (by omega)
  have h2 : z ≤ W.e c₁ b := Fin.le_def.2 (by omega)
  exact ⟨h1, h2, sameBlock_convex h1 h2 (W.se_same c₁ b)⟩

/-! ## Main completeness theorem `exists_matchesPlan` -/

/-- Every valid rectangle word with total rectangle levels `≤ N + 1` matches some `StepPlan`. -/
theorem exists_matchesPlan {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (N : ℕ) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (loStrict hiStrict hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R))
    (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w) :
    ∃ plan : StepPlan Γ Ω I H R C,
      MatchesPlan I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan w := by
  classical
  have hrep : ∃ v, I.Represents (w.map Prod.fst) v := hvalid.1
  let W := buildWordChainCtx I colIso lvl₁ lvl₂ hasLo hasHi w hvalid
  let u := w.map Prod.fst
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  let uncastP : Fin u.length → Fin w.length := fun i => i.cast (List.length_map Prod.fst)
  let Smax := maxChains H R C
  let Emax := maxExt R C
  have hSmax_pos : 0 < Smax := Nat.mul_pos W.hH (by omega)
  let chainLvl : Fin Smax → Fin H := fun c =>
    if hc : c.1 < W.ctx.numChains then W.kOf ⟨c.1, hc⟩ else ⟨0, W.hH⟩
  have hchainLvl : ∀ c : Fin W.ctx.numChains, chainLvl (c.castLE W.hS) = W.kOf c := fun c => by
    simp only [chainLvl, Fin.val_castLE, c.2, ↓reduceDIte]
  -- Step 1: Build `Act`, verify `I.dom` & `InCurInt` constancy, and decompose into bands.
  let _ : Fintype (ActiveSpec Γ I.qRank W.ctx.numChains W.E) := Fintype.ofFinite _
  let Act : Finset (ActiveSpec Γ I.qRank W.ctx.numChains W.E) := Finset.univ.filter fun α =>
    ∃ x y : Fin w.length,
      TopActiveAt I N lvl₁ lvl₂ loStrict hiStrict hasLo hasHi w x y ∧
      α.RealizesMargin W.ctx W.extPos bandBuf (castP x, castP y)
  have hdomAct : ∀ α ∈ Act, ∀ p : Fin u.length × Fin u.length,
      α.RealizesMargin W.ctx W.extPos 2 p → p ∈ I.dom u := fun α hα p hp => by
    rcases (Finset.mem_filter.1 hα).2 with ⟨x₀, y₀, htop, hr0⟩
    exact (α.mem_dom_iff I W.ctx W.extPos W.hext_pos
      (hr0.mono (by rw [bandBuf_eq] at *; omega)) hp).1
      htop.1
  have hcurAct : ∀ α ∈ Act, ∀ x y : Fin w.length,
      α.RealizesMargin W.ctx W.extPos bandBuf (castP x, castP y) →
      InCurInt I loStrict hiStrict hasLo hasHi w x y := fun α hα x y hr => by
    rcases (Finset.mem_filter.1 hα).2 with ⟨x₀, y₀, htop, hr0⟩
    refine ⟨fun hL => ?_, fun hH' => ?_⟩
    · rcases htop.2.1.1 hL with ⟨l₁, l₂, hl₁, hl₂, hord0⟩
      refine ⟨l₁, l₂, hl₁, hl₂, ?_⟩
      have hiff := α.inInterval_iff I W.ctx W.extPos W.hext_pos loStrict hiStrict true false
        (castP l₁, castP l₂) (castP l₁, castP l₂)
        (fun _ => ⟨W.hend_ext l₁ 0 hl₁, W.hend_ext l₂ 1 hl₂⟩) (fun h => by cases h)
        (hr0.mono (by rw [bandBuf_eq] at *; omega)) (hr.mono (by rw [bandBuf_eq] at *; omega))
      exact (hiff.1 ⟨(fun _ => hord0), (fun h => by cases h)⟩).1 rfl
    · rcases htop.2.1.2 hH' with ⟨h₁, h₂, hh₁, hh₂, hord0⟩
      refine ⟨h₁, h₂, hh₁, hh₂, ?_⟩
      have hiff := α.inInterval_iff I W.ctx W.extPos W.hext_pos loStrict hiStrict false true
        (castP h₁, castP h₂) (castP h₁, castP h₂) (fun h => by cases h)
        (fun _ => ⟨W.hend_ext h₁ 2 hh₁, W.hend_ext h₂ 3 hh₂⟩)
        (hr0.mono (by rw [bandBuf_eq] at *; omega)) (hr.mono (by rw [bandBuf_eq] at *; omega))
      exact (hiff.1 ⟨(fun h => by cases h), (fun _ => hord0)⟩).2 rfl
  let info : ∀ α ∈ Act, α.PrimInfo I W.ctx W.extPos := fun α hα =>
    Classical.choice (α.exists_primInfo I hrep W.ctx W.hlen W.extPos W.hext_pos
      (let ⟨x₀, y₀, _, hr0⟩ := (Finset.mem_filter.1 hα).2
       ⟨(castP x₀, castP y₀), hr0.mono (by rw [bandBuf_eq] at *; omega)⟩)
      (hdomAct α hα))
  obtain ⟨bands, hsub, hcov, hord, hcd, hsync⟩ :=
    exists_band_decomp I hrep W.ctx W.hlen W.extPos W.hext_pos Act hdomAct info
  let Bmax := Nat.card (ActiveSpec Γ I.qRank Smax Emax)
  have hBlen : bands.length ≤ Bmax := by
    let _ : Fintype (ActiveSpec Γ I.qRank Smax Emax) := Fintype.ofFinite _
    let pick : Fin bands.length → ActiveSpec Γ I.qRank Smax Emax := fun m =>
      (Classical.choose bands[m].nonempty).castLE W.hS W.hE
    have hinj : Function.Injective pick := fun m₁ m₂ heq => by
      have hαeq := ActiveSpec.castLE_injective W.hS W.hE heq
      have hm1 := Classical.choose_spec bands[m₁].nonempty
      have hm2 := Classical.choose_spec bands[m₂].nonempty
      rw [← hαeq] at hm2
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exfalso; have hαAct := hsub bands[m₁] (List.getElem_mem m₁.2) hm1
        exact ActiveLt.irrefl hrep W.hlen (info _ hαAct) (hdomAct _ hαAct)
          (hord m₁ m₂ hlt _ hm1 _ hm2)
      · rfl
      · exfalso; have hαAct := hsub bands[m₁] (List.getElem_mem m₁.2) hm1
        exact ActiveLt.irrefl hrep W.hlen (info _ hαAct) (hdomAct _ hαAct)
          (hord m₂ m₁ hgt _ hm2 _ hm1)
    simpa [Bmax, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective pick hinj
  -- Step 2: Assemble `plan : StepPlan Γ Ω I H R C`.
  let plan : StepPlan Γ Ω I H R C :=
    { numChains := ⟨W.ctx.numChains, Nat.lt_succ_of_le W.hS⟩
      numExt := ⟨W.E, Nat.lt_succ_of_le W.hE⟩
      chainLvl := chainLvl
      numBands := ⟨bands.length, Nat.lt_succ_of_le hBlen⟩
      bandTypes := fun m =>
        if hm : m.1 < bands.length then (bands[m.1]'hm).types.image (ActiveSpec.castLE W.hS W.hE)
        else ∅
      bandChain := fun m =>
        if hm : m.1 < bands.length then (bands[m.1]'hm).chain.castLE W.hS else ⟨0, hSmax_pos⟩
      bandDesc := fun m => if hm : m.1 < bands.length then (bands[m.1]'hm).desc else false
      primUseSec := fun α' =>
        if h : ∃ α : ActiveSpec Γ I.qRank W.ctx.numChains W.E,
            α ∈ Act ∧ α.castLE W.hS W.hE = α' then
          (info (Classical.choose h) (Classical.choose_spec h).1).useSecond
        else false }
  have hprim_eq : ∀ α (hα : α ∈ Act),
      plan.primUseSec (α.castLE W.hS W.hE) = (info α hα).useSecond := by
    intro α hα
    have hex : ∃ β, β ∈ Act ∧ β.castLE W.hS W.hE = α.castLE W.hS W.hE := ⟨α, hα, rfl⟩
    simp only [plan, hex, ↓reduceDIte]
    have hβeq := ActiveSpec.castLE_injective W.hS W.hE (Classical.choose_spec hex).2
    have hdep : ∀ (β : ActiveSpec Γ I.qRank W.ctx.numChains W.E) (hβ : β ∈ Act), β = α →
        (info β hβ).useSecond = (info α hα).useSecond := by rintro _ _ rfl; rfl
    exact hdep (Classical.choose hex) (Classical.choose_spec hex).1 hβeq
  have hbandReal_iff : ∀ (m : Fin Bmax) (hm : m.1 < bands.length) (x y : Fin w.length),
      BandRealAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w x y ↔
        ∃ hdom : (castP x, castP y) ∈ I.dom u,
          (⟨(castP x, castP y), hdom⟩ : DomElem I u) ∈
            bandRealSet I W.ctx W.extPos (bands[m.1]'hm) := by
    intro m hm x y
    constructor
    · rintro ⟨hd, _, α', hα', hr⟩
      simp only [plan, hm, ↓reduceDIte, Finset.mem_image] at hα'
      rcases hα' with ⟨α, hαB, rfl⟩
      exact ⟨hd, (mem_bandRealSet I W.ctx W.extPos _ _).2
        ⟨α, hαB, (realizes52_iff_realizesMargin W chainLvl hchainLvl α x y).1 hr⟩⟩
    · rintro ⟨hd, hmem⟩
      rcases (mem_bandRealSet I W.ctx W.extPos _ _).1 hmem with ⟨α, hαB, hr⟩
      have hαAct := hsub (bands[m.1]'hm) (List.getElem_mem hm) hαB
      refine ⟨hd, hcurAct α hαAct x y hr, α.castLE W.hS W.hE, ?_,
        (realizes52_iff_realizesMargin W chainLvl hchainLvl α x y).2 hr⟩
      simp only [plan, hm, ↓reduceDIte, Finset.mem_image]; exact ⟨α, hαB, rfl⟩
  have hbandBlock_iff : ∀ (m : Fin Bmax) (hm : m.1 < bands.length) (tStart x y : Fin w.length),
      let B := bands[m.1]'hm
      let hBm : B ∈ bands := List.getElem_mem hm
      let infoB := fun α (hα : α ∈ B.types) => info α (hsub B hBm hα)
      let WB := bandBlockSet I W.ctx W.extPos B infoB (fun α hα => (hcd B hBm α hα).1)
      BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w tStart x y ↔
        ∃ (j : Fin (W.ctx.chain B.chain).len) (hdom : (castP x, castP y) ∈ I.dom u),
          tStart = W.s B.chain j ∧
          (⟨(castP x, castP y), hdom⟩ : DomElem I u) ∈ WB (if B.desc then j.rev else j) := by
    intro m hm tStart x y B hBm infoB WB
    have hc_eq : plan.bandChain m = B.chain.castLE W.hS := by simp [plan, hm, B]
    have hk_eq : plan.chainLvl (plan.bandChain m) = W.kOf B.chain := by
      rw [hc_eq]; exact hchainLvl B.chain
    have hrev_inv : ∀ j : Fin (W.ctx.chain B.chain).len,
        (if B.desc then (if B.desc then j.rev else j).rev else (if B.desc then j.rev else j)) = j :=
      fun j => by cases B.desc <;> simp
    constructor
    · rintro ⟨ht_st, ht_in, hd, _, α', hα', hr, hsame⟩
      rw [hk_eq] at ht_st hsame
      rw [hc_eq] at ht_in
      simp only [Fin.val_castLE] at ht_in
      rcases ht_in with ⟨a, b, hcb, hat, htb⟩
      rcases (W.hcb_iff B.chain a b).1 hcb with ⟨rfl, rfl⟩
      obtain ⟨j, hj⟩ := (W.mem_s_iff B.chain tStart).1 ⟨hat, htb, ht_st⟩
      subst hj
      simp only [plan, hm, ↓reduceDIte, Finset.mem_image] at hα'
      rcases hα' with ⟨α, hαB, rfl⟩
      have hαAct := hsub B hBm hαB
      have hr' := (realizes52_iff_realizesMargin W chainLvl hchainLvl α x y).1 hr
      rw [hprim_eq α hαAct] at hsame
      refine ⟨j, hd, rfl, (mem_bandBlockSet I W.ctx W.extPos B infoB _ _ _).2 ⟨α, hαB, hr', ?_⟩⟩
      obtain ⟨i, _, oi, hpi⟩ := (infoB α hαB).exists_primAt hr'
      have hch_eq : (infoB α hαB).chain = B.chain := (hcd B hBm α hαB).1
      let i' : Fin (W.ctx.chain B.chain).len := i.cast (by rw [hch_eq])
      have hi_back : i'.cast (by rw [hch_eq]) = i := Fin.ext rfl
      have hpi' : (if (infoB α hαB).useSecond then y else x).cast (List.length_map Prod.fst).symm =
          W.ctx.posOf (infoB α hαB).chain (i'.cast (by rw [hch_eq]))
            (oi.cast (by rw [hi_back])) := by
        have h1 : (if (infoB α hαB).useSecond then y else x).cast (List.length_map Prod.fst).symm =
            if (infoB α hαB).useSecond then castP y else castP x := by
          cases (infoB α hαB).useSecond <;> rfl
        rw [h1, hpi]
        have hdep : ∀ (a₁ a₂ : Fin (W.ctx.chain (infoB α hαB).chain).len) (he : a₁ = a₂)
            (o₁ : Fin ((W.ctx.chain _).block a₁).length),
            W.ctx.posOf _ a₁ o₁ = W.ctx.posOf _ a₂ (o₁.cast (by rw [he])) := by
          rintro _ _ rfl _; rfl
        exact hdep i (i'.cast (by rw [hch_eq])) hi_back.symm oi
      have hsi_z := (posOf_in_spanBlock W hch_eq i' (oi.cast (by rw [hi_back])) hpi').2.2
      have hjeq : j = i' := (W.s_strict B.chain).injective
        (blockStart_unique (W.s_start B.chain j) (W.s_start B.chain i')
          (sameBlock_trans hsame (sameBlock_symm hsi_z)))
      rw [hrev_inv j, hjeq]
      exact ⟨oi.cast (by rw [hi_back]), by
        have h1 : (if (infoB α hαB).useSecond then y else x).cast (List.length_map Prod.fst).symm =
            if (infoB α hαB).useSecond then castP y else castP x := by
          cases (infoB α hαB).useSecond <;> rfl
        rw [← h1]; exact hpi'⟩
    · rintro ⟨j, hd, rfl, hmem⟩
      rcases (mem_bandBlockSet I W.ctx W.extPos B infoB _ _ _).1 hmem with ⟨α, hαB, hr, hpi⟩
      have hαAct := hsub B hBm hαB
      rw [hrev_inv j] at hpi
      rcases hpi with ⟨oi, hpoi⟩
      have hch_eq : (infoB α hαB).chain = B.chain := (hcd B hBm α hαB).1
      have hpoi' : (if (infoB α hαB).useSecond then y else x).cast (List.length_map Prod.fst).symm =
          W.ctx.posOf (infoB α hαB).chain (j.cast (by rw [hch_eq])) oi := by
        cases h : (infoB α hαB).useSecond <;>
          simp only [h, Bool.false_eq_true, ↓reduceIte] at hpoi ⊢ <;> exact hpoi
      have hsj_z := (posOf_in_spanBlock W hch_eq j oi hpoi').2.2
      refine ⟨?_, ?_, hd, hcurAct α hαAct x y hr, α.castLE W.hS W.hE, ?_,
        (realizes52_iff_realizesMargin W chainLvl hchainLvl α x y).2 hr, ?_⟩
      · rw [hk_eq]; exact W.s_start B.chain j
      · rw [hc_eq]; simp only [Fin.val_castLE]
        exact ⟨W.aOf B.chain, W.bOf B.chain, (W.hcb_iff B.chain _ _).2 ⟨rfl, rfl⟩,
          W.s_bounds B.chain j⟩
      · simp only [plan, hm, ↓reduceDIte, Finset.mem_image]; exact ⟨α, hαB, rfl⟩
      · rw [hk_eq, hprim_eq α hαAct]; exact hsj_z
  -- Step 3: Verify all 8 clauses of `MatchesPlan`.
  refine ⟨plan, W.hS_card, ?_, W.hE_card, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 2: chain levels match.
    intro c hc a b hcb
    rcases (W.hcb_iff ⟨c.1, hc⟩ a b).1 hcb with ⟨rfl, rfl⟩
    simp only [plan, chainLvl, hc, ↓reduceDIte]; exact W.hspOf ⟨c.1, hc⟩
  · -- Clause 4: `TopActiveAt` is covered by the bands.
    intro x y htop
    obtain ⟨α, hαr⟩ := topActive_exists_activeSpec W htop
    have hαAct : α ∈ Act := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, htop, hαr⟩
    obtain ⟨B, hB, hαB⟩ := hcov α hαAct
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hB
    exact ⟨⟨m, Nat.lt_of_lt_of_le hm hBlen⟩, hm,
      (hbandReal_iff ⟨m, Nat.lt_of_lt_of_le hm hBlen⟩ hm x y).2
        ⟨htop.1, (mem_bandRealSet I W.ctx W.extPos _ _).2 ⟨α, hαB, hαr⟩⟩⟩
  · -- Clause 5: every active band is nonempty.
    intro m hm
    obtain ⟨d, hd⟩ := bandRealSet_nonempty I W.ctx W.hlen W.extPos (bands[m.1]'hm)
      (fun α hα => hdomAct α (hsub _ (List.getElem_mem hm) hα))
      (fun α hα => info α (hsub _ (List.getElem_mem hm) hα))
    exact ⟨uncastP d.val.1, uncastP d.val.2, (hbandReal_iff m hm _ _).2 ⟨d.mem, hd⟩⟩
  · -- Clause 6: bands are strictly ordered.
    intro m₁ m₂ hlt hm₂ x₁ y₁ x₂ y₂ hb1 hb2
    have hm₁ := Nat.lt_trans hlt hm₂
    rcases (hbandReal_iff m₁ hm₁ x₁ y₁).1 hb1 with ⟨_, h1⟩
    rcases (hbandReal_iff m₂ hm₂ x₂ y₂).1 hb2 with ⟨_, h2⟩
    rcases (mem_bandRealSet I W.ctx W.extPos _ _).1 h1 with ⟨α, hα, hr1⟩
    rcases (mem_bandRealSet I W.ctx W.extPos _ _).1 h2 with ⟨β, hβ, hr2⟩
    exact hord ⟨m₁.1, hm₁⟩ ⟨m₂.1, hm₂⟩ hlt α hα β hβ _ _ hr1 hr2
  · -- Clause 7: `48`-block primary-chain localization on every step slice.
    intro m hm tStart x y hstep hsl htop
    let _ := domElemLinearOrder I hrep
    let mF : Fin bands.length := ⟨m.1, hm⟩
    let B := bands[m.1]'hm
    let hBm : B ∈ bands := List.getElem_mem hm
    let infoB := fun α (hα : α ∈ B.types) => info α (hsub B hBm hα)
    let WB := bandBlockSet I W.ctx W.extPos B infoB (fun α hα => (hcd B hBm α hα).1)
    rcases hstep with ⟨xs, ys, hblk_s, _⟩
    obtain ⟨j₀, _, rfl, _⟩ := (hbandBlock_iff m hm tStart xs ys).1 hblk_s
    let t : Fin (W.ctx.chain B.chain).len := if B.desc then j₀.rev else j₀
    have hd_sl : bandSliceSet WB t ⟨(castP x, castP y), htop.1⟩ := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hsl.1 with ⟨w₁, w₂, hbr, hle⟩
        rcases (hbandReal_iff m hm w₁ w₂).1 hbr with ⟨hwdom, hwmem⟩
        rw [← windowTotal_bandBlockSet I W.ctx W.extPos B infoB
          (fun α hα => (hcd B hBm α hα).1)] at hwmem
        exact ⟨⟨(castP w₁, castP w₂), hwdom⟩, hwmem, hle⟩
      · intro d hd_pre
        rcases Finset.mem_biUnion.1 hd_pre with ⟨s, hs, hds⟩
        have hst : s < t := (Finset.mem_filter.1 hs).2
        let j : Fin (W.ctx.chain B.chain).len := if B.desc then s.rev else s
        have hsj : (if B.desc then j.rev else j) = s := by cases hdB : B.desc <;> simp [j, hdB]
        have hd_eq :
            (⟨(castP (uncastP d.val.1), castP (uncastP d.val.2)), d.mem⟩ : DomElem I u) = d :=
          DomElem.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        have hbb : BandBlockAt I lvl₁ lvl₂ loStrict hiStrict hasLo hasHi plan m w
            (W.s B.chain j) (uncastP d.val.1) (uncastP d.val.2) :=
          (hbandBlock_iff m hm _ _ _).2 ⟨j, d.mem, rfl, by rw [hd_eq, hsj]; exact hds⟩
        have hdesc_m : plan.bandDesc m = B.desc := by simp [plan, hm, B]
        have hcmp : if plan.bandDesc m then W.s B.chain j₀ < W.s B.chain j
            else W.s B.chain j < W.s B.chain j₀ := by
          rw [hdesc_m]
          cases hdB : B.desc <;> simp only [hdB, Bool.false_eq_true, ↓reduceIte, t, j] at hst ⊢
          · exact W.s_strict B.chain hst
          · have hrev : j₀ < s.rev := by simpa [Fin.rev_rev] using Fin.rev_lt_rev.2 hst
            exact W.s_strict B.chain hrev
        exact hsl.2.1 (uncastP d.val.1) (uncastP d.val.2) ⟨W.s B.chain j, hcmp, hbb⟩
      · rcases hsl.2.2 with ⟨y₁, y₂, ⟨sStart, hcmp, hbb⟩, hle⟩
        obtain ⟨j, hydom, rfl, hymem⟩ := (hbandBlock_iff m hm sStart y₁ y₂).1 hbb
        let s : Fin (W.ctx.chain B.chain).len := if B.desc then j.rev else j
        have hdesc_m : plan.bandDesc m = B.desc := by simp [plan, hm, B]
        rw [hdesc_m] at hcmp
        have hst : s ≤ t := by
          cases hdB : B.desc <;> simp only [hdB, Bool.false_eq_true, ↓reduceIte, t, s] at hcmp ⊢
          · exact (W.s_strict B.chain).le_iff_le.1 hcmp
          · exact Fin.rev_le_rev.2 ((W.s_strict B.chain).le_iff_le.1 hcmp)
        exact ⟨⟨(castP y₁, castP y₂), hydom⟩,
          Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩, hymem⟩, hle⟩
    obtain ⟨α, hαr⟩ := topActive_exists_activeSpec W htop
    have hαAct : α ∈ Act := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, htop, hαr⟩
    obtain ⟨hαB, b, hpi, hwin⟩ :=
      band_slice_localizes I hrep W.ctx W.extPos Act info bands hsub hcov
      hord hcd hsync mF t ⟨(castP x, castP y), htop.1⟩ hd_sl α hαAct hαr
    have hwin' : if B.desc then b.1 ≤ j₀.1 ∧ j₀.1 < b.1 + bandGap
        else j₀.1 ≤ b.1 ∧ b.1 < j₀.1 + bandGap := by
      change (if B.desc then b.1 ≤ t.rev.1 ∧ t.rev.1 < b.1 + bandGap
        else t.1 ≤ b.1 ∧ b.1 < t.1 + bandGap) at hwin
      cases hdB : B.desc <;> simp only [hdB, Bool.false_eq_true, ↓reduceIte, t] at hwin ⊢
      · exact hwin
      · simpa [Fin.rev_rev] using hwin
    rcases hpi with ⟨ob, hpob⟩
    have hch_eq : (info α hαAct).chain = B.chain := (hcd B hBm α hαB).1
    let z := if (info α hαAct).useSecond then y else x
    have hpob' : z.cast (List.length_map Prod.fst).symm =
        W.ctx.posOf (info α hαAct).chain (b.cast (by rw [hch_eq]; rfl)) ob := by
      cases h : (info α hαAct).useSecond <;>
        simp only [z, h, Bool.false_eq_true, ↓reduceIte] at hpob ⊢ <;> exact hpob
    obtain ⟨hb1, hb2, hsb_z⟩ := posOf_in_spanBlock W hch_eq b ob hpob'
    have hwin_z : InWin48At lvl₁ lvl₂ (plan.bandChain m).1 (plan.chainLvl (plan.bandChain m))
        (plan.bandDesc m) w (W.s B.chain j₀) z := by
      have hc_eq : plan.bandChain m = B.chain.castLE W.hS := by simp [plan, hm, B]
      have hk_eq : plan.chainLvl (plan.bandChain m) = W.kOf B.chain := by
        rw [hc_eq]; exact hchainLvl B.chain
      have hd_eq : plan.bandDesc m = B.desc := by simp [plan, hm, B]
      rw [hk_eq, hc_eq, hd_eq]
      refine ⟨⟨W.aOf B.chain, W.bOf B.chain, (W.hcb_iff B.chain _ _).2 ⟨rfl, rfl⟩,
          le_trans (W.s_bounds B.chain b).1 hb1, le_trans hb2 (W.e_bounds B.chain b).2⟩,
        W.s B.chain b, W.s_start B.chain b, hsb_z, ?_⟩
      cases hdB : B.desc <;> simp only [hdB, Bool.false_eq_true, ↓reduceIte] at hwin' ⊢
      · exact ⟨(W.s_strict B.chain).monotone (Fin.le_def.2 hwin'.1), by
          rw [W.count_starts B.chain (Fin.le_def.2 hwin'.1)]; omega⟩
      · exact ⟨(W.s_strict B.chain).monotone (Fin.le_def.2 hwin'.1), by
          rw [W.count_starts B.chain (Fin.le_def.2 hwin'.1)]; omega⟩
    cases h : (info α hαAct).useSecond <;>
      simp only [z, h, Bool.false_eq_true, ↓reduceIte] at hwin_z
    · exact Or.inl hwin_z
    · exact Or.inr hwin_z
  · -- Clause 8: every band realization belongs to some `BandBlockAt`.
    intro m hm x y hbr
    let _ := domElemDecEq I u
    let B := bands[m.1]'hm
    let hBm : B ∈ bands := List.getElem_mem hm
    let infoB := fun α (hα : α ∈ B.types) => info α (hsub B hBm hα)
    rcases (hbandReal_iff m hm x y).1 hbr with ⟨hd, hmem⟩
    rw [← windowTotal_bandBlockSet I W.ctx W.extPos B infoB
      (fun α hα => (hcd B hBm α hα).1)] at hmem
    rcases Finset.mem_biUnion.1 hmem with ⟨s, _, hds⟩
    let j : Fin (W.ctx.chain B.chain).len := if B.desc then s.rev else s
    have hsj : (if B.desc then j.rev else j) = s := by cases hdB : B.desc <;> simp [j, hdB]
    exact ⟨W.s B.chain j, (hbandBlock_iff m hm _ x y).2 ⟨j, hd, rfl, by rw [hsj]; exact hds⟩⟩

end Papers.arxiv_2301_09234
