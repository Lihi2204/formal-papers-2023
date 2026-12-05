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

public import Papers.arxiv_2301_09234.FOBlockAlgebra
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Homogeneous Chain Extraction from Valid Rectangle Words

This module extracts a `MultiChainCtx` and external-position enumeration (`WordChainCtx`) from any
`ValidRectWord`, proving exact alignment between FO-definable block/margin predicates on
`List (RectAlpha Γ H R)` and Ehrenfeucht–Fraïssé `HomogChain` coordinates.

## Main definitions

* `Papers.arxiv_2301_09234.ActiveSpec.castLE`: canonical injective embedding of
  `ActiveSpec Γ q S₁ E₁` into `ActiveSpec Γ q S₂ E₂`.
* `Papers.arxiv_2301_09234.SpanChainData`, `WordChainCtx`, `buildWordChainCtx`: extracted
  homogeneous chains and external positions for a `ValidRectWord`.

## Main results

* `Papers.arxiv_2301_09234.ActiveSpec.castLE_injective`: injectivity of `ActiveSpec.castLE`.
* `Papers.arxiv_2301_09234.spanChain_block_eq`, `spanChain_inMargin_iff`,
  `spanChain_count_starts`, `spanChain_locate`: exact block, margin, and offset correspondence.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

/-! ## `ActiveSpec.castLE` embedding -/

/-- Canonical embedding `ActiveSpec Γ q S₁ E₁ → ActiveSpec Γ q S₂ E₂` for `S₁ ≤ S₂`, `E₁ ≤ E₂`. -/
@[expose] def ActiveSpec.castLE {Γ : Type*} {q S₁ S₂ E₁ E₂ : ℕ}
    (hS : S₁ ≤ S₂) (hE : E₁ ≤ E₂) :
    ActiveSpec Γ q S₁ E₁ → ActiveSpec Γ q S₂ E₂
  | .rect c₁ c₂ hne τ₁ τ₂ =>
      .rect (c₁.castLE hS) (c₂.castLE hS)
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) τ₁ τ₂
  | .upperTri c τ₁ τ₂ => .upperTri (c.castLE hS) τ₁ τ₂
  | .lowerTri c τ₁ τ₂ => .lowerTri (c.castLE hS) τ₁ τ₂
  | .diag c τ => .diag (c.castLE hS) τ
  | .adjUp c τ₁ τ₂ => .adjUp (c.castLE hS) τ₁ τ₂
  | .adjDown c τ₁ τ₂ => .adjDown (c.castLE hS) τ₁ τ₂
  | .extRight c e τ => .extRight (c.castLE hS) (e.castLE hE) τ
  | .extLeft c e τ => .extLeft (c.castLE hS) (e.castLE hE) τ

theorem ActiveSpec.castLE_injective {Γ : Type*} {q S₁ S₂ E₁ E₂ : ℕ}
    (hS : S₁ ≤ S₂) (hE : E₁ ≤ E₂) :
    Function.Injective (ActiveSpec.castLE (Γ := Γ) (q := q) hS hE) := by
  intro α β h
  cases α <;> cases β <;> simp only [ActiveSpec.castLE] at h <;> try cases h
  · rename_i c₁ c₂ _ τ₁ τ₂ c₁' c₂' _ τ₁' τ₂'
    rcases ActiveSpec.rect.inj h with ⟨h1, h2, rfl, rfl⟩
    have hc1 : c₁ = c₁' := Fin.ext (by simpa using congrArg Fin.val h1)
    have hc2 : c₂ = c₂' := Fin.ext (by simpa using congrArg Fin.val h2)
    subst hc1 hc2; rfl
  · rename_i c _ _ c' _ _
    rcases ActiveSpec.upperTri.inj h with ⟨h1, rfl, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1); subst hc; rfl
  · rename_i c _ _ c' _ _
    rcases ActiveSpec.lowerTri.inj h with ⟨h1, rfl, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1); subst hc; rfl
  · rename_i c _ c' _
    rcases ActiveSpec.diag.inj h with ⟨h1, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1); subst hc; rfl
  · rename_i c _ _ c' _ _
    rcases ActiveSpec.adjUp.inj h with ⟨h1, rfl, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1); subst hc; rfl
  · rename_i c _ _ c' _ _
    rcases ActiveSpec.adjDown.inj h with ⟨h1, rfl, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1); subst hc; rfl
  · rename_i c e _ c' e' _
    rcases ActiveSpec.extRight.inj h with ⟨h1, h2, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1)
    have he : e = e' := Fin.ext (by simpa using congrArg Fin.val h2)
    subst hc he; rfl
  · rename_i c e _ c' e' _
    rcases ActiveSpec.extLeft.inj h with ⟨h1, h2, rfl⟩
    have hc : c = c' := Fin.ext (by simpa using congrArg Fin.val h1)
    have he : e = e' := Fin.ext (by simpa using congrArg Fin.val h2)
    subst hc he; rfl

/-! ## Extracting a `HomogChain` from a `LongChainSpan` -/

private theorem evalSlice_wordCon_local {Γ : Type*} (n : ℕ) (u : List Γ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ u.length) :
    evalSlice (wordConMap Γ n) u a b =
      (wordCon Γ n).mk' (FreeMonoid.ofList ((u.drop a).take (b - a))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp [evalSlice_eq]
  | succ d ih =>
    have hlt : a + d < u.length := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega, evalSlice_succ_right _ u (by omega) hlt,
      ih (by omega) (by omega)]
    let c := u[a + d]
    have htake : (u.drop a).take (a + d + 1 - a) =
        (u.drop a).take (a + d - a) ++ [c] := by
      rw [show a + d + 1 - a = (a + d - a) + 1 by omega,
        list_take_succ_eq (u.drop a) (by rw [List.length_drop]; omega), List.getElem_drop]
      simp only [c, show a + (a + d - a) = a + d by omega]
    rw [htake]
    have hcat : FreeMonoid.ofList ((u.drop a).take (a + d - a) ++ [c]) =
        FreeMonoid.ofList ((u.drop a).take (a + d - a)) * FreeMonoid.of c := rfl
    rw [hcat, map_mul]; rfl

/-- Packaged block enumeration and `HomogChain` extracted from a single `LongChainSpan`. -/
structure SpanChainData {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    (q : ℕ) (w : List (RectAlpha Γ H R)) (k : Fin H) (a b : Fin w.length) where
  /-- Extracted homogeneous idempotent chain in `w.map Prod.fst`. -/
  ch : HomogChain (w.map Prod.fst) (q + 2)
  /-- Minimum chain length `chainMinLen = 256`. -/
  hlen : chainMinLen ≤ ch.len
  /-- Start position of block `i` in `w`. -/
  s : Fin ch.len → Fin w.length
  /-- End position of block `i` in `w`. -/
  e : Fin ch.len → Fin w.length
  /-- Block starts are strictly increasing. -/
  s_strict : StrictMono s
  /-- Each `s i` is a `k.castSucc`-block start. -/
  s_start : ∀ i, BlockStart w k.castSucc (s i)
  /-- Each `e i` is a `k.castSucc`-block end. -/
  e_end : ∀ i, BlockEnd w k.castSucc (e i)
  /-- `s i` and `e i` belong to the same `k.castSucc`-block. -/
  se_same : ∀ i, SameBlock w k.castSucc (s i) (e i)
  /-- Every `s i` lies in `[a, b]`. -/
  s_bounds : ∀ i, a ≤ s i ∧ s i ≤ b
  /-- Every `e i` lies in `[a, b]`. -/
  e_bounds : ∀ i, a ≤ e i ∧ e i ≤ b
  /-- `s i ≤ e i` for every block. -/
  s_le_e : ∀ i, s i ≤ e i
  /-- Left boundary of block `i` in `ch` equals `s i`. -/
  bdry_start : ∀ i : Fin ch.len, ch.bdry i.castSucc = (s i).1
  /-- Right boundary of block `i` in `ch` equals `e i + 1`. -/
  bdry_end : ∀ i : Fin ch.len, ch.bdry i.succ = (e i).1 + 1
  /-- Left boundary of `ch` equals `a`. -/
  bdry_zero : ch.bdry 0 = a.1
  /-- Right boundary of `ch` equals `b + 1`. -/
  bdry_last : ch.bdry (Fin.last ch.len) = b.1 + 1
  /-- Consecutive blocks are contiguous: `(e i).1 + 1 = (s (i + 1)).1`. -/
  e_succ : ∀ i (hi : i + 1 < ch.len), (e ⟨i, by omega⟩).1 + 1 = (s ⟨i + 1, hi⟩).1
  /-- The `s i` enumerate all `k.castSucc`-block starts in `[a, b]`. -/
  mem_s_iff : ∀ z : Fin w.length, (a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z) ↔ ∃ i, s i = z

/-- Construct `SpanChainData` from any `LongChainSpan` on a valid Colcombet-colored word. -/
noncomputable def buildSpanChainData {Γ : Type*} {H R : ℕ} (q : ℕ)
    [Fintype (wordCon Γ (q + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (q + 2)).Quotient ≃o Fin H)
    {lvl₁ lvl₂ : Fin R → Fin (H + 1)} {w : List (RectAlpha Γ H R)}
    (hcol : ∀ i : Fin w.length,
      colIso (colcombetFull (wordConMap Γ (q + 2)) (w.map Prod.fst)
        (i.cast (List.length_map Prod.fst).symm)) = w[i].2.1)
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {a b : Fin w.length}
    (hsp : LongChainSpan lvl₁ lvl₂ w k a b) :
    SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) q w k a b := by
  classical
  let u := w.map Prod.fst
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  let BSet : Finset (Fin w.length) := Finset.univ.filter fun z =>
    a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z
  let m := BSet.card
  have hm_ge : chainMinLen ≤ m := by
    have h := hsp.2.2.2.2; rwa [finCard_eq_filter_card] at h
  have hm_pos : 0 < m := by rw [chainMinLen_eq] at *; omega
  let st : Fin m ≃o BSet := BSet.orderIsoOfFin rfl
  let s : Fin m → Fin w.length := fun i => (st i).1
  have hs_strict : StrictMono s := fun i j hij => st.strictMono hij
  have hs_mem : ∀ i, a ≤ s i ∧ s i ≤ b ∧ BlockStart w k.castSucc (s i) :=
    fun i => (Finset.mem_filter.1 (st i).2).2
  have ha_st : BlockStart w k.castSucc a := runStart_blockStart hblk hsp.2.1
  have hb_end : BlockEnd w k.castSucc b := runEnd_blockEnd hblk hsp.2.2.1
  have ha_mem : a ∈ BSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, hsp.1, ha_st⟩
  have hs0 : s ⟨0, hm_pos⟩ = a := by
    have hle1 : a ≤ s ⟨0, hm_pos⟩ := (hs_mem _).1
    have hle2 : s ⟨0, hm_pos⟩ ≤ a := by
      let i0 := st.symm ⟨a, ha_mem⟩
      have hmo : (st ⟨0, hm_pos⟩).1 ≤ (st i0).1 :=
        st.monotone (Fin.le_def.2 (Nat.zero_le _))
      have hst0 : (st i0).1 = a := congrArg Subtype.val (st.apply_symm_apply ⟨a, ha_mem⟩)
      rwa [hst0] at hmo
    exact le_antisymm hle2 hle1
  let e : Fin m → Fin w.length := fun i => Classical.choose (exists_blockEnd w k.castSucc (s i))
  have he_spec : ∀ i, BlockEnd w k.castSucc (e i) ∧ SameBlock w k.castSucc (s i) (e i) ∧
      s i ≤ e i := fun i => Classical.choose_spec (exists_blockEnd w k.castSucc (s i))
  have he_le_b : ∀ i, e i ≤ b := fun i => by
    by_contra h
    have hlt : b < e i := lt_of_not_ge h
    have hsb := sameBlock_convex (hs_mem i).2.1 (le_of_lt hlt) (he_spec i).2.1
    exact hb_end (e i) hlt (sameBlock_trans (sameBlock_symm hsb) (he_spec i).2.1)
  have he_lt_next : ∀ i (hi : i + 1 < m), e ⟨i, by omega⟩ < s ⟨i + 1, hi⟩ := fun i hi => by
    by_contra h
    have hle : s ⟨i + 1, hi⟩ ≤ e ⟨i, by omega⟩ := le_of_not_gt h
    have hlt : s ⟨i, by omega⟩ < s ⟨i + 1, hi⟩ := hs_strict (Fin.mk_lt_mk.2 (by omega))
    exact (hs_mem ⟨i + 1, hi⟩).2.2 (s ⟨i, by omega⟩) hlt
      (sameBlock_convex (le_of_lt hlt) hle (he_spec ⟨i, by omega⟩).2.1)
  have he_succ : ∀ i (hi : i + 1 < m), (e ⟨i, by omega⟩).1 + 1 = (s ⟨i + 1, hi⟩).1 := fun i hi => by
    have hlt := he_lt_next i hi
    have hz_lt : (e ⟨i, by omega⟩).1 + 1 < w.length := by have := (s ⟨i + 1, hi⟩).2; omega
    let z : Fin w.length := ⟨(e ⟨i, by omega⟩).1 + 1, hz_lt⟩
    have hz_st : BlockStart w k.castSucc z :=
      blockStart_of_succ_blockEnd w k.castSucc (he_spec ⟨i, by omega⟩).1 hz_lt
    have hz_mem : z ∈ BSet := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_trans (hs_mem ⟨i, by omega⟩).1 (le_trans (he_spec ⟨i, by omega⟩).2.2
        (Fin.le_def.2 (by dsimp only [z]; omega))),
      le_trans (Fin.le_def.2 (by
        dsimp only [z]; have : (e ⟨i, by omega⟩).1 < (s ⟨i + 1, hi⟩).1 := hlt; omega))
        (hs_mem ⟨i + 1, hi⟩).2.1, hz_st⟩
    let j := st.symm ⟨z, hz_mem⟩
    have hsj : s j = z := congrArg Subtype.val (st.apply_symm_apply ⟨z, hz_mem⟩)
    have hji : (⟨i, by omega⟩ : Fin m) < j := hs_strict.lt_iff_lt.1 (by
      rw [hsj]; exact lt_of_le_of_lt (he_spec ⟨i, by omega⟩).2.2
        (Fin.lt_def.2 (by dsimp only [z]; omega)))
    have hjle : j ≤ ⟨i + 1, hi⟩ := hs_strict.le_iff_le.1 (by
      rw [hsj]; exact Fin.le_def.2 (by
        dsimp only [z]; have : (e ⟨i, by omega⟩).1 < (s ⟨i + 1, hi⟩).1 := hlt; omega))
    have hjeq : j = ⟨i + 1, hi⟩ := Fin.ext (by
      have h1 : i < j.1 := Fin.lt_def.1 hji
      have h2 : j.1 ≤ i + 1 := Fin.le_def.1 hjle
      dsimp only; omega)
    rw [hjeq] at hsj
    exact congrArg Fin.val hsj.symm
  have he_last : e ⟨m - 1, by omega⟩ = b := by
    refine le_antisymm (he_le_b _) ?_
    by_contra h
    have hlt : e ⟨m - 1, by omega⟩ < b := lt_of_not_ge h
    have hz_lt : (e ⟨m - 1, by omega⟩).1 + 1 < w.length := by have := b.2; omega
    let z : Fin w.length := ⟨(e ⟨m - 1, by omega⟩).1 + 1, hz_lt⟩
    have hz_st : BlockStart w k.castSucc z :=
      blockStart_of_succ_blockEnd w k.castSucc (he_spec ⟨m - 1, by omega⟩).1 hz_lt
    have hz_mem : z ∈ BSet := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_trans (hs_mem ⟨m - 1, by omega⟩).1 (le_trans (he_spec ⟨m - 1, by omega⟩).2.2
        (Fin.le_def.2 (by dsimp only [z]; omega))),
      Fin.le_def.2 (by dsimp only [z]; have : (e ⟨m - 1, by omega⟩).1 < b.1 := hlt; omega), hz_st⟩
    let j := st.symm ⟨z, hz_mem⟩
    have hsj : s j = z := congrArg Subtype.val (st.apply_symm_apply ⟨z, hz_mem⟩)
    have hji : (⟨m - 1, by omega⟩ : Fin m) < j := hs_strict.lt_iff_lt.1 (by
      rw [hsj]; exact lt_of_le_of_lt (he_spec ⟨m - 1, by omega⟩).2.2
        (Fin.lt_def.2 (by dsimp only [z]; omega)))
    have h1 : m - 1 < j.1 := hji; have := j.2; omega
  have ha0 : 0 < a.1 := by
    by_contra h; exact goodAt_not_zero (by omega) (hsp.2.2.2.1 a (le_refl _) hsp.1)
  have hb_lt : b.1 + 1 < w.length := by
    by_contra h
    exact goodAt_not_last (by have := b.2; omega) (hsp.2.2.2.1 b hsp.1 (le_refl _))
  let p0 : Fin w.length := ⟨a.1 - 1, by omega⟩
  let cutsW : Fin (m + 1) → Fin w.length := Fin.cases p0 e
  let cuts : Fin (m + 1) → Fin u.length := fun i => castP (cutsW i)
  have hcutsW_strict : StrictMono cutsW := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, hm_pos⟩ := Fin.ext hi0
      rw [hi']
      have hcs : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := Fin.ext rfl
      have hsc : (⟨0, hm_pos⟩ : Fin m).succ = Fin.succ ⟨0, hm_pos⟩ := rfl
      rw [hcs, hsc]; simp only [cutsW, Fin.cases_zero, Fin.cases_succ]
      have h1 : a ≤ e ⟨0, hm_pos⟩ := hs0 ▸ (he_spec ⟨0, hm_pos⟩).2.2
      exact Fin.lt_def.2 (by dsimp only [p0]; have : a.1 ≤ (e ⟨0, hm_pos⟩).1 := h1; omega)
    · let j : Fin m := ⟨i.1 - 1, by have := i.2; omega⟩
      have hcs : i.castSucc = j.succ := Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_succ, j]; omega)
      rw [hcs]; simp only [cutsW, Fin.cases_succ]
      have hlt := he_lt_next j.1 (by dsimp only [j]; have := i.2; omega)
      have hj1 : (⟨j.1 + 1, by dsimp only [j]; have := i.2; omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp only [j]; omega)
      rw [hj1] at hlt
      exact lt_of_lt_of_le hlt (he_spec i).2.2
  have hcuts_strict : StrictMono cuts := fun i j hij => hcutsW_strict hij
  have hcol_cutsW : ∀ i : Fin (m + 1), w[cutsW i].2.1 = k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [cutsW, Fin.cases_zero]
      have hge : k.1 ≤ (w[p0].2.1).1 := (blockStart_iff_pred w k.castSucc a).1 ha_st ha0
      have hlt : (w[p0].2.1).1 < k.1 + 1 := by
        by_contra h
        have hst' : BlockStart w k.succ a :=
          (blockStart_iff_pred w k.succ a).2 fun _ => Nat.le_of_not_lt h
        exact (hsp.2.2.2.1 a (le_refl _) hsp.1).2 ⟨a, sameBlock_refl w k.castSucc a, Or.inl hst'⟩
      exact Fin.ext (by omega)
    | succ j =>
      simp only [cutsW, Fin.cases_succ]
      have he_lt : (e j).1 + 1 < w.length := by have : (e j).1 ≤ b.1 := he_le_b j; omega
      have hge : k.1 ≤ (w[e j].2.1).1 := (blockEnd_iff_col w k.castSucc (e j)).1 (he_spec j).1 he_lt
      have hlt : (w[e j].2.1).1 < k.1 + 1 := by
        by_contra h
        have hend' : BlockEnd w k.succ (e j) :=
          (blockEnd_iff_col w k.succ (e j)).2 fun _ => Nat.le_of_not_lt h
        have hge_a : a ≤ e j := le_trans (hs_mem j).1 (he_spec j).2.2
        exact (hsp.2.2.2.1 (e j) hge_a (he_le_b j)).2
          ⟨e j, sameBlock_refl w k.castSucc (e j), Or.inr (Or.inl hend')⟩
      exact Fin.ext (by omega)
  have hcol_cuts : ∀ i : Fin (m + 1),
      colcombetFull (wordConMap Γ (q + 2)) u (cuts i) =
      colcombetFull (wordConMap Γ (q + 2)) u (cuts 0) := fun i =>
    colIso.injective (by rw [hcol, hcol, hcol_cutsW i, hcol_cutsW 0])
  have hmax_cuts : ∀ t : Fin u.length, cuts 0 < t → t < cuts (Fin.last m) →
      colcombetFull (wordConMap Γ (q + 2)) u t ≤
      colcombetFull (wordConMap Γ (q + 2)) u (cuts 0) := by
    intro t h0t htl
    let tw : Fin w.length := t.cast (List.length_map Prod.fst)
    have htw_eq : castP tw = t := Fin.ext rfl
    have hlast_eq : cutsW (Fin.last m) = b := by
      have h1 : Fin.last m = Fin.succ ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [h1]; simp only [cutsW, Fin.cases_succ, he_last]
    have ha_le : a ≤ tw := Fin.le_def.2 (by
      have : a.1 - 1 < t.1 := h0t; change a.1 ≤ t.1; omega)
    have htw_lt : tw < b := Fin.lt_def.2 (by
      have : t.1 < (cutsW (Fin.last m)).1 := htl; rw [hlast_eq] at this; exact this)
    have htw_lt_len : tw.1 + 1 < w.length := by have : tw.1 < b.1 := htw_lt; omega
    have hlt_k : (w[tw].2.1).1 < k.1 + 1 := by
      by_contra h
      have hend' : BlockEnd w k.succ tw :=
        (blockEnd_iff_col w k.succ tw).2 fun _ => Nat.le_of_not_lt h
      exact (hsp.2.2.2.1 tw ha_le (le_of_lt htw_lt)).2
        ⟨tw, sameBlock_refl w k.castSucc tw, Or.inr (Or.inl hend')⟩
    refine colIso.le_iff_le.1 ?_
    rw [← htw_eq, hcol tw, hcol (cutsW 0), hcol_cutsW 0]
    exact Fin.le_def.2 (by omega)
  have hstep : ∀ i : Fin (m - 1),
      let ca := cuts ⟨i.1, by omega⟩
      let cb := cuts ⟨i.1 + 1, by omega⟩
      let cc := cuts ⟨i.1 + 2, by omega⟩
      evalSlice (wordConMap Γ (q + 2)) u (ca.1 + 1) (cb.1 + 1) =
        evalSlice (wordConMap Γ (q + 2)) u (cb.1 + 1) (cc.1 + 1) ∧
      evalSlice (wordConMap Γ (q + 2)) u (ca.1 + 1) (cb.1 + 1) *
        evalSlice (wordConMap Γ (q + 2)) u (ca.1 + 1) (cb.1 + 1) =
        evalSlice (wordConMap Γ (q + 2)) u (ca.1 + 1) (cb.1 + 1) := fun i => by
    refine colcombetFull_idempotent (wordConMap Γ (q + 2)) u
      (hcuts_strict (Fin.mk_lt_mk.2 (by omega))) (hcuts_strict (Fin.mk_lt_mk.2 (by omega)))
      ((hcol_cuts _).trans (hcol_cuts _).symm) ((hcol_cuts _).trans (hcol_cuts _).symm)
      fun t hat htc => ?_
    rw [hcol_cuts ⟨i.1, by omega⟩]
    exact hmax_cuts t (lt_of_le_of_lt (hcuts_strict.monotone (Fin.zero_le _)) hat)
      (lt_of_lt_of_le htc (hcuts_strict.monotone (Fin.le_last _)))
  let idem := evalSlice (wordConMap Γ (q + 2)) u ((cuts 0).1 + 1)
    ((cuts ⟨1, by rw [chainMinLen_eq] at *; omega⟩).1 + 1)
  have hidem_mul : idem * idem = idem :=
    (hstep ⟨0, by rw [chainMinLen_eq] at *; omega⟩).2
  have hall_blk : ∀ i : Fin m,
      evalSlice (wordConMap Γ (q + 2)) u ((cuts i.castSucc).1 + 1)
        ((cuts i.succ).1 + 1) = idem := by
    intro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih => exact (hstep ⟨i, by omega⟩).1.symm.trans (ih (by omega))
  let ch : HomogChain u (q + 2) :=
    { len := m
      bdry := fun i => (cuts i).1 + 1
      bdry_strictMono := fun _ _ hij => Nat.succ_lt_succ (hcuts_strict hij)
      bdry_last_le := Nat.succ_le_of_lt (cuts (Fin.last m)).2
      idem := idem
      idem_mul := hidem_mul
      block_mk := fun i => by
        have hle : (cuts i.castSucc).1 + 1 ≤ (cuts i.succ).1 + 1 :=
          Nat.succ_le_succ (le_of_lt (hcuts_strict (Fin.mk_lt_mk.2 (by simp))))
        rw [← evalSlice_wordCon_local (q + 2) u hle (Nat.succ_le_of_lt (cuts i.succ).2)]
        exact hall_blk i }
  refine
    { ch := ch
      hlen := hm_ge
      s := s
      e := e
      s_strict := hs_strict
      s_start := fun i => (hs_mem i).2.2
      e_end := fun i => (he_spec i).1
      se_same := fun i => (he_spec i).2.1
      s_bounds := fun i => ⟨(hs_mem i).1, (hs_mem i).2.1⟩
      e_bounds := fun i => ⟨le_trans (hs_mem i).1 (he_spec i).2.2, he_le_b i⟩
      s_le_e := fun i => (he_spec i).2.2
      bdry_start := fun i => by
        have hi_lt : i.1 < m := i.2
        by_cases hi0 : i.1 = 0
        · have hi' : i = ⟨0, hm_pos⟩ := Fin.ext hi0
          rw [hi', hs0]; change p0.1 + 1 = a.1; dsimp only [p0]; omega
        · let j : Fin m := ⟨i.1 - 1, by omega⟩
          have hcs : i.castSucc = j.succ := Fin.ext (by
            simp only [Fin.val_castSucc, Fin.val_succ, j]; omega)
          change (cutsW i.castSucc).1 + 1 = (s i).1
          rw [hcs]; simp only [cutsW, Fin.cases_succ]
          have h1 := he_succ j.1 (by dsimp only [j]; omega)
          have hj1 : (⟨j.1 + 1, by dsimp only [j]; omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp only [j]; omega)
          rwa [hj1] at h1
      bdry_end := fun i => by
        change (cutsW i.succ).1 + 1 = (e i).1 + 1; simp only [cutsW, Fin.cases_succ]
      bdry_zero := by change p0.1 + 1 = a.1; dsimp only [p0]; omega
      bdry_last := by
        change (cutsW (Fin.last m)).1 + 1 = b.1 + 1
        have h1 : Fin.last m = Fin.succ ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1]; simp only [cutsW, Fin.cases_succ, he_last]
      e_succ := he_succ
      mem_s_iff := fun z => by
        constructor
        · intro hz
          have hzB : z ∈ BSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
          exact ⟨st.symm ⟨z, hzB⟩, congrArg Subtype.val (st.apply_symm_apply ⟨z, hzB⟩)⟩
        · rintro ⟨i, rfl⟩; exact hs_mem i }

/-! ## Block, margin, and offset lemmas on `SpanChainData` -/

theorem spanChain_block_eq {Γ : Type*} {H R q : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {a b : Fin w.length}
    (D : SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) q w k a b) (i : Fin D.ch.len) :
    D.ch.block i = ((w.map Prod.fst).drop (D.s i).1).take ((D.e i).1 + 1 - (D.s i).1) := by
  rw [HomogChain.block_eq_slice, HomogChain.slice_eq]
  have h1 : D.ch.bdry ⟨i.1, by omega⟩ = (D.s i).1 := D.bdry_start i
  have h2 : D.ch.bdry ⟨i.1 + 1, by omega⟩ = (D.e i).1 + 1 := D.bdry_end i
  rw [h1, h2]

theorem spanChain_inMargin_iff {Γ : Type*} {H R q : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {a b : Fin w.length}
    (D : SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) q w k a b) (loB : ℕ)
    (i : Fin D.ch.len) {x : Fin w.length} (hax : a ≤ x) (hxb : x ≤ b)
    (hsame : SameBlock w k.castSucc (D.s i) x) :
    InMargin D.ch loB i ↔ InMarginBlock w k.castSucc loB a b x := by
  classical
  have hcntL : finCard (fun z : Fin w.length => a ≤ z ∧ z < D.s i ∧ BlockStart w k.castSucc z) =
      i.1 := by
    rw [finCard_eq_filter_card]
    let toIdx : ∀ z : Fin w.length, (a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z) → Fin D.ch.len :=
      fun z hz => Classical.choose ((D.mem_s_iff z).1 hz)
    have htoIdx : ∀ z hz, D.s (toIdx z hz) = z :=
      fun z hz => Classical.choose_spec ((D.mem_s_iff z).1 hz)
    have hbij : (Finset.univ.filter fun z : Fin w.length =>
          a ≤ z ∧ z < D.s i ∧ BlockStart w k.castSucc z).card =
        (Finset.univ : Finset (Fin i.1)).card := by
      refine Finset.card_bij
        (fun z hz =>
          have hmem : a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z :=
            ⟨(Finset.mem_filter.1 hz).2.1, le_trans (le_of_lt (Finset.mem_filter.1 hz).2.2.1)
              (D.s_bounds i).2, (Finset.mem_filter.1 hz).2.2.2⟩
          ⟨(toIdx z hmem).1, D.s_strict.lt_iff_lt.1 (by
            rw [htoIdx z hmem]; exact (Finset.mem_filter.1 hz).2.2.1)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h => by
          have h1 : a ≤ z₁ ∧ z₁ ≤ b ∧ BlockStart w k.castSucc z₁ :=
            ⟨(Finset.mem_filter.1 hz₁).2.1, le_trans (le_of_lt (Finset.mem_filter.1 hz₁).2.2.1)
              (D.s_bounds i).2, (Finset.mem_filter.1 hz₁).2.2.2⟩
          have h2 : a ≤ z₂ ∧ z₂ ≤ b ∧ BlockStart w k.castSucc z₂ :=
            ⟨(Finset.mem_filter.1 hz₂).2.1, le_trans (le_of_lt (Finset.mem_filter.1 hz₂).2.2.1)
              (D.s_bounds i).2, (Finset.mem_filter.1 hz₂).2.2.2⟩
          have hv := congrArg Fin.val h; dsimp only at hv
          have heq : toIdx z₁ h1 = toIdx z₂ h2 := Fin.ext hv
          rw [← htoIdx z₁ h1, heq, htoIdx z₂ h2])
        (fun r _ => by
          let j : Fin D.ch.len := ⟨r.1, by omega⟩
          refine ⟨D.s j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (D.s_bounds j).1,
              D.s_strict (Fin.mk_lt_mk.2 r.2), D.s_start j⟩, Fin.ext ?_⟩
          have hmem : a ≤ D.s j ∧ D.s j ≤ b ∧ BlockStart w k.castSucc (D.s j) :=
            ⟨(D.s_bounds j).1, (D.s_bounds j).2, D.s_start j⟩
          have heq : toIdx (D.s j) hmem = j := D.s_strict.injective (htoIdx (D.s j) hmem)
          dsimp only; exact congrArg Fin.val heq)
    simpa using hbij
  have hcntR : finCard (fun z : Fin w.length => D.s i < z ∧ z ≤ b ∧ BlockStart w k.castSucc z) =
      D.ch.len - 1 - i.1 := by
    rw [finCard_eq_filter_card]
    let toIdx : ∀ z : Fin w.length, (a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z) → Fin D.ch.len :=
      fun z hz => Classical.choose ((D.mem_s_iff z).1 hz)
    have htoIdx : ∀ z hz, D.s (toIdx z hz) = z :=
      fun z hz => Classical.choose_spec ((D.mem_s_iff z).1 hz)
    have hbij : (Finset.univ.filter fun z : Fin w.length =>
          D.s i < z ∧ z ≤ b ∧ BlockStart w k.castSucc z).card =
        (Finset.univ : Finset (Fin (D.ch.len - 1 - i.1))).card := by
      refine Finset.card_bij
        (fun z hz =>
          have hmem : a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z :=
            ⟨le_trans (D.s_bounds i).1 (le_of_lt (Finset.mem_filter.1 hz).2.1),
              (Finset.mem_filter.1 hz).2.2.1, (Finset.mem_filter.1 hz).2.2.2⟩
          ⟨(toIdx z hmem).1 - (i.1 + 1), by
            have hlt : i < toIdx z hmem := D.s_strict.lt_iff_lt.1 (by
              rw [htoIdx z hmem]; exact (Finset.mem_filter.1 hz).2.1)
            have : i.1 < (toIdx z hmem).1 := hlt; have := (toIdx z hmem).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h => by
          have h1 : a ≤ z₁ ∧ z₁ ≤ b ∧ BlockStart w k.castSucc z₁ :=
            ⟨le_trans (D.s_bounds i).1 (le_of_lt (Finset.mem_filter.1 hz₁).2.1),
              (Finset.mem_filter.1 hz₁).2.2.1, (Finset.mem_filter.1 hz₁).2.2.2⟩
          have h2 : a ≤ z₂ ∧ z₂ ≤ b ∧ BlockStart w k.castSucc z₂ :=
            ⟨le_trans (D.s_bounds i).1 (le_of_lt (Finset.mem_filter.1 hz₂).2.1),
              (Finset.mem_filter.1 hz₂).2.2.1, (Finset.mem_filter.1 hz₂).2.2.2⟩
          have hlt1 : i < toIdx z₁ h1 := D.s_strict.lt_iff_lt.1 (by
            rw [htoIdx z₁ h1]; exact (Finset.mem_filter.1 hz₁).2.1)
          have hlt2 : i < toIdx z₂ h2 := D.s_strict.lt_iff_lt.1 (by
            rw [htoIdx z₂ h2]; exact (Finset.mem_filter.1 hz₂).2.1)
          have hv := congrArg Fin.val h; dsimp only at hv
          have heq : toIdx z₁ h1 = toIdx z₂ h2 := Fin.ext (by
            have : i.1 < (toIdx z₁ h1).1 := hlt1; have : i.1 < (toIdx z₂ h2).1 := hlt2; omega)
          rw [← htoIdx z₁ h1, heq, htoIdx z₂ h2])
        (fun r _ => by
          let j : Fin D.ch.len := ⟨i.1 + 1 + r.1, by omega⟩
          refine ⟨D.s j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              D.s_strict (Fin.mk_lt_mk.2 (by omega)), (D.s_bounds j).2,
              D.s_start j⟩, Fin.ext ?_⟩
          have hmem : a ≤ D.s j ∧ D.s j ≤ b ∧ BlockStart w k.castSucc (D.s j) :=
            ⟨(D.s_bounds j).1, (D.s_bounds j).2, D.s_start j⟩
          have heq : toIdx (D.s j) hmem = j := D.s_strict.injective (htoIdx (D.s j) hmem)
          dsimp only; rw [heq]; dsimp only [j]; omega)
    simpa using hbij
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hax, hxb, D.s i, D.s_start i, hsame, by omega, by omega⟩
  · rintro ⟨_, _, sx, hsx_st, hsx_x, h1, h2⟩
    have heq : sx = D.s i := blockStart_unique hsx_st (D.s_start i)
      (sameBlock_trans hsx_x (sameBlock_symm hsame))
    subst heq
    exact ⟨by omega, by have := i.2; omega⟩

/-- Count of `BlockStart k.castSucc` positions in `[D.s i, D.s j)` equals `j.1 - i.1`. -/
theorem spanChain_count_starts {Γ : Type*} {H R q : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {a b : Fin w.length}
    (D : SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) q w k a b)
    {i j : Fin D.ch.len} (hij : i ≤ j) :
    finCard (fun u : Fin w.length => D.s i ≤ u ∧ u < D.s j ∧ BlockStart w k.castSucc u) =
      j.1 - i.1 := by
  classical
  rw [finCard_eq_filter_card]
  let toIdx : ∀ z : Fin w.length, (a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z) → Fin D.ch.len :=
    fun z hz => Classical.choose ((D.mem_s_iff z).1 hz)
  have htoIdx : ∀ z hz, D.s (toIdx z hz) = z :=
    fun z hz => Classical.choose_spec ((D.mem_s_iff z).1 hz)
  have hbij : (Finset.univ.filter fun u : Fin w.length =>
        D.s i ≤ u ∧ u < D.s j ∧ BlockStart w k.castSucc u).card =
      (Finset.univ : Finset (Fin (j.1 - i.1))).card := by
    refine Finset.card_bij
      (fun u hu =>
        have hmem : a ≤ u ∧ u ≤ b ∧ BlockStart w k.castSucc u :=
          ⟨le_trans (D.s_bounds i).1 (Finset.mem_filter.1 hu).2.1,
           le_trans (le_of_lt (Finset.mem_filter.1 hu).2.2.1) (D.s_bounds j).2,
           (Finset.mem_filter.1 hu).2.2.2⟩
        ⟨(toIdx u hmem).1 - i.1, by
          have h1 : i ≤ toIdx u hmem := D.s_strict.le_iff_le.1 (by
            rw [htoIdx u hmem]; exact (Finset.mem_filter.1 hu).2.1)
          have h2 : toIdx u hmem < j := D.s_strict.lt_iff_lt.1 (by
            rw [htoIdx u hmem]; exact (Finset.mem_filter.1 hu).2.2.1)
          have : i.1 ≤ (toIdx u hmem).1 := h1; have : (toIdx u hmem).1 < j.1 := h2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h => by
        have h1 : a ≤ u₁ ∧ u₁ ≤ b ∧ BlockStart w k.castSucc u₁ :=
          ⟨le_trans (D.s_bounds i).1 (Finset.mem_filter.1 hu₁).2.1,
           le_trans (le_of_lt (Finset.mem_filter.1 hu₁).2.2.1) (D.s_bounds j).2,
           (Finset.mem_filter.1 hu₁).2.2.2⟩
        have h2 : a ≤ u₂ ∧ u₂ ≤ b ∧ BlockStart w k.castSucc u₂ :=
          ⟨le_trans (D.s_bounds i).1 (Finset.mem_filter.1 hu₂).2.1,
           le_trans (le_of_lt (Finset.mem_filter.1 hu₂).2.2.1) (D.s_bounds j).2,
           (Finset.mem_filter.1 hu₂).2.2.2⟩
        have hir1 : i ≤ toIdx u₁ h1 := D.s_strict.le_iff_le.1 (by
          rw [htoIdx u₁ h1]; exact (Finset.mem_filter.1 hu₁).2.1)
        have hir2 : i ≤ toIdx u₂ h2 := D.s_strict.le_iff_le.1 (by
          rw [htoIdx u₂ h2]; exact (Finset.mem_filter.1 hu₂).2.1)
        have hv := congrArg Fin.val h; dsimp only at hv
        have heq : toIdx u₁ h1 = toIdx u₂ h2 := Fin.ext (by
          have : i.1 ≤ (toIdx u₁ h1).1 := hir1; have : i.1 ≤ (toIdx u₂ h2).1 := hir2; omega)
        rw [← htoIdx u₁ h1, heq, htoIdx u₂ h2])
      (fun d _ => by
        let r : Fin D.ch.len := ⟨i.1 + d.1, by have := d.2; have := j.2; omega⟩
        refine ⟨D.s r, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            D.s_strict.monotone (Fin.le_def.2 (by dsimp only [r]; omega)),
            D.s_strict (Fin.lt_def.2 (by dsimp only [r]; have := d.2; omega)),
            D.s_start r⟩, Fin.ext ?_⟩
        have hmem : a ≤ D.s r ∧ D.s r ≤ b ∧ BlockStart w k.castSucc (D.s r) :=
          ⟨(D.s_bounds r).1, (D.s_bounds r).2, D.s_start r⟩
        have heq : toIdx (D.s r) hmem = r := D.s_strict.injective (htoIdx (D.s r) hmem)
        dsimp only; rw [heq]; dsimp only [r]; omega)
  simpa using hbij

/-- Any position `x` inside `[a, b]` lies in a unique block `i` of `D` with exact offset. -/
theorem spanChain_locate {Γ : Type*} {H R q : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {a b : Fin w.length}
    (D : SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) q w k a b)
    {x : Fin w.length} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ (i : Fin D.ch.len) (ox : Fin (D.ch.block i).length),
      SameBlock w k.castSucc (D.s i) x ∧ D.s i ≤ x ∧ x ≤ D.e i ∧
      x.1 = D.ch.bdry i.castSucc + ox.1 := by
  obtain ⟨sx, hsx_st, hsx_x, hsx_le⟩ := exists_blockStart w k.castSucc x
  have ha_le_sx : a ≤ sx := by
    by_contra h
    have hlt : sx < a := lt_of_not_ge h
    have hpos : 0 < D.ch.len := by have := D.hlen; rw [chainMinLen_eq] at *; omega
    have h0 : a = D.s ⟨0, hpos⟩ := by
      have h1 := D.bdry_start ⟨0, hpos⟩
      have h2 := D.bdry_zero
      have h0eq : (⟨0, hpos⟩ : Fin D.ch.len).castSucc = 0 := Fin.ext rfl
      rw [h0eq, h2] at h1
      exact Fin.ext h1
    have ha_st : BlockStart w k.castSucc a := by rw [h0]; exact D.s_start ⟨0, hpos⟩
    exact ha_st sx hlt (sameBlock_convex (le_of_lt hlt) hax hsx_x)
  obtain ⟨i, hi⟩ := (D.mem_s_iff sx).1 ⟨ha_le_sx, le_trans hsx_le hxb, hsx_st⟩
  subst hi
  have hx_le : x ≤ D.e i :=
    le_blockEnd_of_sameBlock (D.e_end i) (sameBlock_trans (sameBlock_symm hsx_x) (D.se_same i))
  have hlen : (D.ch.block i).length = (D.e i).1 + 1 - (D.s i).1 := by
    rw [spanChain_block_eq D i, List.length_take, List.length_drop, List.length_map,
      Nat.min_eq_left]
    have := (D.e i).2; have : (D.s i).1 ≤ (D.e i).1 := D.s_le_e i; omega
  have hox : x.1 - (D.s i).1 < (D.ch.block i).length := by
    have : (D.s i).1 ≤ x.1 := hsx_le; have : x.1 ≤ (D.e i).1 := hx_le; omega
  refine ⟨i, ⟨x.1 - (D.s i).1, hox⟩, hsx_x, hsx_le, hx_le, ?_⟩
  dsimp only; rw [D.bdry_start i]; have : (D.s i).1 ≤ x.1 := hsx_le; omega

theorem finCard_lt_orderIso {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter P)
    (iso : Fin S.card ≃o S) (k : Fin S.card) :
    finCard (fun z : Fin n => z < (iso k).1 ∧ P z) = k.1 := by
  classical
  rw [finCard_eq_filter_card]
  have hmemS : ∀ z : Fin n, P z → z ∈ S := fun z hz => by
    rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
  have hbij : (Finset.univ.filter fun z : Fin n => z < (iso k).1 ∧ P z).card =
      (Finset.univ : Finset (Fin k.1)).card := by
    refine Finset.card_bij
      (fun z hz =>
        ⟨(iso.symm ⟨z, hmemS z (Finset.mem_filter.1 hz).2.2⟩).1, by
          have hlt : iso.symm ⟨z, hmemS z (Finset.mem_filter.1 hz).2.2⟩ < k :=
            iso.strictMono.lt_iff_lt.1 (by
              have h1 : (iso (iso.symm ⟨z, hmemS z (Finset.mem_filter.1 hz).2.2⟩)).1 = z :=
                congrArg Subtype.val (iso.apply_symm_apply _)
              exact show (iso (iso.symm _)).1 < (iso k).1 by
                rw [h1]; exact (Finset.mem_filter.1 hz).2.1)
          exact hlt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have hv : iso.symm ⟨z₁, hmemS z₁ (Finset.mem_filter.1 hz₁).2.2⟩ =
            iso.symm ⟨z₂, hmemS z₂ (Finset.mem_filter.1 hz₂).2.2⟩ :=
          Fin.ext (by simpa using congrArg Fin.val h)
        exact congrArg Subtype.val (iso.symm.injective hv))
      (fun r _ => by
        let j : Fin S.card := ⟨r.1, by omega⟩
        have hmemj : (iso j).1 ∈ Finset.univ.filter P := by rw [← hS]; exact (iso j).2
        have hjP : P (iso j).1 := (Finset.mem_filter.1 hmemj).2
        refine ⟨(iso j).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            iso.strictMono (Fin.mk_lt_mk.2 r.2), hjP⟩, Fin.ext ?_⟩
        dsimp only
        have heq : iso.symm ⟨(iso j).1, hmemS (iso j).1 hjP⟩ = j := iso.symm_apply_apply j
        exact congrArg Fin.val heq)
  simpa using hbij

/-! ## Bundled `WordChainCtx` (all block maps indexed directly by `Fin ctx.numChains`) -/

/-- Extracted multi-chain context and external positions for a `ValidRectWord`, with all block
arrays indexed directly by `Fin ctx.numChains` and `Fin (ctx.chain c).len` (zero casts). -/
structure WordChainCtx {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) where
  /-- Positivity of `H`. -/
  hH : 0 < H
  /-- Extracted multi-chain EF context. -/
  ctx : MultiChainCtx (w.map Prod.fst) (I.qRank + 2)
  /-- Number of external level-`0` positions. -/
  E : ℕ
  /-- Chain count bound `ctx.numChains ≤ maxChains H R C`. -/
  hS : ctx.numChains ≤ maxChains H R C
  /-- External count bound `E ≤ maxExt R C`. -/
  hE : E ≤ maxExt R C
  /-- Exact count of `LongChainStart` positions. -/
  hS_card : finCard (fun a : Fin w.length => LongChainStart lvl₁ lvl₂ w a) = ctx.numChains
  /-- Exact count of `ExtAt` positions. -/
  hE_card : finCard (fun z : Fin w.length => ExtAt lvl₁ lvl₂ w z) = E
  /-- Left endpoint of chain `c`. -/
  aOf : Fin ctx.numChains → Fin w.length
  /-- Right endpoint of chain `c`. -/
  bOf : Fin ctx.numChains → Fin w.length
  /-- Colcombet level (`k + 1`) of chain `c`. -/
  kOf : Fin ctx.numChains → Fin H
  /-- `LongChainSpan` witness for chain `c`. -/
  hspOf : ∀ c, LongChainSpan lvl₁ lvl₂ w (kOf c) (aOf c) (bOf c)
  /-- Exact characterization of `ChainBounds c`. -/
  hcb_iff : ∀ c (a b : Fin w.length), ChainBounds lvl₁ lvl₂ w c.1 a b ↔ a = aOf c ∧ b = bOf c
  /-- Every `LongChainStart` appears as `aOf c`. -/
  hlcs_ex : ∀ a : Fin w.length, LongChainStart lvl₁ lvl₂ w a → ∃ c, aOf c = a
  /-- Minimum chain length `chainMinLen`. -/
  hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len
  /-- Block start `s c i` for block `i` of chain `c`. -/
  s : ∀ c, Fin (ctx.chain c).len → Fin w.length
  /-- Block end `e c i` for block `i` of chain `c`. -/
  e : ∀ c, Fin (ctx.chain c).len → Fin w.length
  /-- Strict monotonicity of block starts. -/
  s_strict : ∀ c, StrictMono (s c)
  /-- Each `s c i` is a `BlockStart`. -/
  s_start : ∀ c i, BlockStart w (kOf c).castSucc (s c i)
  /-- Each `e c i` is a `BlockEnd`. -/
  e_end : ∀ c i, BlockEnd w (kOf c).castSucc (e c i)
  /-- `s c i` and `e c i` share a `k.castSucc`-block. -/
  se_same : ∀ c i, SameBlock w (kOf c).castSucc (s c i) (e c i)
  /-- Bounds `aOf c ≤ s c i ≤ bOf c`. -/
  s_bounds : ∀ c i, aOf c ≤ s c i ∧ s c i ≤ bOf c
  /-- Bounds `aOf c ≤ e c i ≤ bOf c`. -/
  e_bounds : ∀ c i, aOf c ≤ e c i ∧ e c i ≤ bOf c
  /-- `s c i ≤ e c i`. -/
  s_le_e : ∀ c i, s c i ≤ e c i
  /-- Left boundary of block `i` equals `s c i`. -/
  bdry_start : ∀ c (i : Fin (ctx.chain c).len), (ctx.chain c).bdry i.castSucc = (s c i).1
  /-- Right boundary of block `i` equals `e c i + 1`. -/
  bdry_end : ∀ c (i : Fin (ctx.chain c).len), (ctx.chain c).bdry i.succ = (e c i).1 + 1
  /-- Exact block subword formula. -/
  block_eq : ∀ c (i : Fin (ctx.chain c).len),
    (ctx.chain c).block i =
      ((w.map Prod.fst).drop (s c i).1).take ((e c i).1 + 1 - (s c i).1)
  /-- Contiguous blocks `(e c i).1 + 1 = (s c (i + 1)).1`. -/
  e_succ : ∀ c i (hi : i + 1 < (ctx.chain c).len), (e c ⟨i, by omega⟩).1 + 1 = (s c ⟨i + 1, hi⟩).1
  /-- Exact membership of block starts in `[aOf c, bOf c]`. -/
  mem_s_iff : ∀ c (z : Fin w.length),
    (aOf c ≤ z ∧ z ≤ bOf c ∧ BlockStart w (kOf c).castSucc z) ↔ ∃ i, s c i = z
  /-- Exact `InMargin` ↔ `InMarginBlock` bridge. -/
  inMargin_iff : ∀ c loB (i : Fin (ctx.chain c).len) {x : Fin w.length},
    aOf c ≤ x → x ≤ bOf c → SameBlock w (kOf c).castSucc (s c i) x →
    (InMargin (ctx.chain c) loB i ↔ InMarginBlock w (kOf c).castSucc loB (aOf c) (bOf c) x)
  /-- Exact count of block starts between `s c i` and `s c j`. -/
  count_starts : ∀ c {i j : Fin (ctx.chain c).len}, i ≤ j →
    finCard (fun u : Fin w.length => s c i ≤ u ∧ u < s c j ∧ BlockStart w (kOf c).castSucc u) =
      j.1 - i.1
  /-- Block location of any `x ∈ [aOf c, bOf c]`. -/
  locate : ∀ c {x : Fin w.length}, aOf c ≤ x → x ≤ bOf c →
    ∃ (i : Fin (ctx.chain c).len) (ox : Fin ((ctx.chain c).block i).length),
      SameBlock w (kOf c).castSucc (s c i) x ∧ s c i ≤ x ∧ x ≤ e c i ∧
      x.1 = (ctx.chain c).bdry i.castSucc + ox.1
  /-- External positions in `Fin w.length`. -/
  extW : Fin E → Fin w.length
  /-- External positions in `Fin (w.map Prod.fst).length`. -/
  extPos : Fin E → Fin (w.map Prod.fst).length
  /-- Cast agreement `extPos e = (extW e).cast _`. -/
  hextPos_eq : ∀ e : Fin E, extPos e = (extW e).cast (List.length_map Prod.fst).symm
  /-- Exact `ExtNth` characterization. -/
  hextNth_iff : ∀ (e : Fin E) (z : Fin w.length), ExtNth lvl₁ lvl₂ w e.1 z ↔ z = extW e
  /-- Every `ExtAt` appears as `extW e`. -/
  hextAt_ex : ∀ z : Fin w.length, ExtAt lvl₁ lvl₂ w z → ∃ e : Fin E, extW e = z
  /-- Every external position lies outside all chains. -/
  hext_pos : ∀ e : Fin E, ctx.IsExtPos (extPos e)
  /-- Every marked endpoint lies outside all chains. -/
  hend_ext : ∀ (z : Fin w.length) (e : Fin 4), w[z].2.2.2 e = true →
    ctx.IsExtPos (z.cast (List.length_map Prod.fst).symm)

/-- Build `WordChainCtx` from any `ValidRectWord`. -/
noncomputable def buildWordChainCtx {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R C : ℕ}
    (I : TwoDimFOInterp Γ Ω) [Fintype (wordCon Γ (I.qRank + 2)).Quotient]
    (colIso : FullCol (wordCon Γ (I.qRank + 2)).Quotient ≃o Fin H)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R))
    (hvalid : ValidRectWord I colIso C lvl₁ lvl₂ hasLo hasHi w) :
    WordChainCtx (C := C) I lvl₁ lvl₂ w := by
  classical
  let u := w.map Prod.fst
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  rcases hvalid with ⟨_, hcol, hblk, hcard, hloT, hloF, hhiT, hhiF⟩
  have hH : 0 < H := Fin.pos (colIso (Classical.choice nonempty_fullCol))
  have hend : ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1 := by
    intro e
    rw [finCard_eq_filter_card]
    fin_cases e
    · cases h : hasLo
      · exact Finset.card_le_one.2 fun a ha => by
          have := (Finset.mem_filter.1 ha).2; have h0 := (hloF h a).1; simp_all
      · rcases (hloT h).1 with ⟨l, _, huniq⟩
        exact Finset.card_le_one.2 fun a ha b hb =>
          (huniq a (Finset.mem_filter.1 ha).2).trans (huniq b (Finset.mem_filter.1 hb).2).symm
    · cases h : hasLo
      · exact Finset.card_le_one.2 fun a ha => by
          have := (Finset.mem_filter.1 ha).2; have h0 := (hloF h a).2; simp_all
      · rcases (hloT h).2.1 with ⟨l, _, huniq⟩
        exact Finset.card_le_one.2 fun a ha b hb =>
          (huniq a (Finset.mem_filter.1 ha).2).trans (huniq b (Finset.mem_filter.1 hb).2).symm
    · cases h : hasHi
      · exact Finset.card_le_one.2 fun a ha => by
          have := (Finset.mem_filter.1 ha).2; have h0 := (hhiF h a).1; simp_all
      · rcases (hhiT h).1 with ⟨l, _, huniq⟩
        exact Finset.card_le_one.2 fun a ha b hb =>
          (huniq a (Finset.mem_filter.1 ha).2).trans (huniq b (Finset.mem_filter.1 hb).2).symm
    · cases h : hasHi
      · exact Finset.card_le_one.2 fun a ha => by
          have := (Finset.mem_filter.1 ha).2; have h0 := (hhiF h a).2; simp_all
      · rcases (hhiT h).2.1 with ⟨l, _, huniq⟩
        exact Finset.card_le_one.2 fun a ha b hb =>
          (huniq a (Finset.mem_filter.1 ha).2).trans (huniq b (Finset.mem_filter.1 hb).2).symm
  let ChainStarts : Finset (Fin w.length) := Finset.univ.filter (LongChainStart lvl₁ lvl₂ w)
  let S := ChainStarts.card
  have hS : S ≤ maxChains H R C := by
    have h := longChainStart_card_le hblk hcard hend; rwa [finCard_eq_filter_card] at h
  let csIso : Fin S ≃o ChainStarts := ChainStarts.orderIsoOfFin rfl
  let aOf : Fin S → Fin w.length := fun c => (csIso c).1
  have ha_lcs : ∀ c : Fin S, LongChainStart lvl₁ lvl₂ w (aOf c) :=
    fun c => (Finset.mem_filter.1 (csIso c).2).2
  let kOf : Fin S → Fin H := fun c => Classical.choose (ha_lcs c)
  let bOf : Fin S → Fin w.length := fun c => Classical.choose (Classical.choose_spec (ha_lcs c))
  have hspOf : ∀ c : Fin S, LongChainSpan lvl₁ lvl₂ w (kOf c) (aOf c) (bOf c) :=
    fun c => Classical.choose_spec (Classical.choose_spec (ha_lcs c))
  have hcb_iff : ∀ (c : Fin S) (a b : Fin w.length),
      ChainBounds lvl₁ lvl₂ w c.1 a b ↔ a = aOf c ∧ b = bOf c := by
    intro c a b
    constructor
    · rintro ⟨ha_st, hcnt, k, hsp⟩
      have ha_mem : a ∈ ChainStarts := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_st⟩
      let c' := csIso.symm ⟨a, ha_mem⟩
      have ha_eq : aOf c' = a := congrArg Subtype.val (csIso.apply_symm_apply ⟨a, ha_mem⟩)
      have hcnt' := finCard_lt_orderIso (LongChainStart lvl₁ lvl₂ w) ChainStarts rfl csIso c'
      rw [show (csIso c').1 = a from ha_eq] at hcnt'
      have hceq : c' = c := Fin.ext (hcnt'.symm.trans hcnt)
      subst hceq
      have hsp' := hspOf c'; rw [ha_eq] at hsp'
      rcases longChainSpan_disjoint hsp hsp' with ⟨_, _, hb⟩ | hlt | hgt
      · exact ⟨ha_eq.symm, hb⟩
      · exact absurd (lt_of_le_of_lt hsp.1 hlt) (lt_irrefl _)
      · exact absurd (lt_of_le_of_lt hsp'.1 hgt) (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩
      exact ⟨ha_lcs c, finCard_lt_orderIso (LongChainStart lvl₁ lvl₂ w) ChainStarts rfl csIso c,
        kOf c, hspOf c⟩
  let D : ∀ c : Fin S, SpanChainData (lvl₁ := lvl₁) (lvl₂ := lvl₂) I.qRank w
      (kOf c) (aOf c) (bOf c) := fun c => buildSpanChainData I.qRank colIso hcol hblk (hspOf c)
  have hdisj_lt : ∀ c₁ c₂ : Fin S, c₁ < c₂ →
      (D c₁).ch.bdry (Fin.last (D c₁).ch.len) ≤ (D c₂).ch.bdry 0 := by
    intro c₁ c₂ hlt
    rw [(D c₁).bdry_last, (D c₂).bdry_zero]
    have ha_lt : aOf c₁ < aOf c₂ := csIso.strictMono hlt
    rcases longChainSpan_disjoint (hspOf c₁) (hspOf c₂) with ⟨_, ha, _⟩ | h1 | h2
    · exact absurd ha (ne_of_lt ha_lt)
    · have : (bOf c₁).1 < (aOf c₂).1 := h1; omega
    · exact absurd (lt_trans (lt_of_le_of_lt (hspOf c₂).1 h2) ha_lt) (lt_irrefl _)
  let ctx : MultiChainCtx u (I.qRank + 2) :=
    { numChains := S, chain := fun c => (D c).ch, disjoint_lt := hdisj_lt }
  let ExtSet : Finset (Fin w.length) := Finset.univ.filter (ExtAt lvl₁ lvl₂ w)
  let E := ExtSet.card
  have hE : E ≤ maxExt R C := by
    have h := extAt_card_le hcard; rwa [finCard_eq_filter_card] at h
  let extIso : Fin E ≃o ExtSet := ExtSet.orderIsoOfFin rfl
  let extW : Fin E → Fin w.length := fun e => (extIso e).1
  let extPos : Fin E → Fin u.length := fun e => castP (extW e)
  refine
    { hH := hH, ctx := ctx, E := E, hS := hS, hE := hE
      hS_card := by rw [finCard_eq_filter_card]
      hE_card := by rw [finCard_eq_filter_card]
      aOf := aOf, bOf := bOf, kOf := kOf, hspOf := hspOf, hcb_iff := hcb_iff
      hlcs_ex := fun a ha =>
        let ha_mem : a ∈ ChainStarts := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
        ⟨csIso.symm ⟨a, ha_mem⟩, congrArg Subtype.val (csIso.apply_symm_apply ⟨a, ha_mem⟩)⟩
      hlen := fun c => (D c).hlen
      s := fun c => (D c).s, e := fun c => (D c).e
      s_strict := fun c => (D c).s_strict
      s_start := fun c => (D c).s_start, e_end := fun c => (D c).e_end
      se_same := fun c => (D c).se_same
      s_bounds := fun c => (D c).s_bounds, e_bounds := fun c => (D c).e_bounds
      s_le_e := fun c => (D c).s_le_e
      bdry_start := fun c => (D c).bdry_start, bdry_end := fun c => (D c).bdry_end
      block_eq := fun c => spanChain_block_eq (D c)
      e_succ := fun c => (D c).e_succ
      mem_s_iff := fun c => (D c).mem_s_iff
      inMargin_iff := fun c loB i _ h1 h2 hs => spanChain_inMargin_iff (D c) loB i h1 h2 hs
      count_starts := fun c _ _ hij => spanChain_count_starts (D c) hij
      locate := fun c _ h1 h2 => spanChain_locate (D c) h1 h2
      extW := extW, extPos := extPos, hextPos_eq := fun _ => rfl
      hextNth_iff := fun e z => by
        constructor
        · rintro ⟨hz, hcnt⟩
          have hz_mem : z ∈ ExtSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
          let e' := extIso.symm ⟨z, hz_mem⟩
          have hz_eq : extW e' = z := congrArg Subtype.val (extIso.apply_symm_apply ⟨z, hz_mem⟩)
          have hcnt' := finCard_lt_orderIso (ExtAt lvl₁ lvl₂ w) ExtSet rfl extIso e'
          rw [show (extIso e').1 = z from hz_eq] at hcnt'
          have heeq : e' = e := Fin.ext (hcnt'.symm.trans hcnt)
          subst heeq; exact hz_eq.symm
        · rintro rfl
          exact ⟨(Finset.mem_filter.1 (extIso e).2).2,
            finCard_lt_orderIso (ExtAt lvl₁ lvl₂ w) ExtSet rfl extIso e⟩
      hextAt_ex := fun z hz =>
        let hz_mem : z ∈ ExtSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
        ⟨extIso.symm ⟨z, hz_mem⟩, congrArg Subtype.val (extIso.apply_symm_apply ⟨z, hz_mem⟩)⟩
      hext_pos := fun e c => by
        have hne : ¬ InChainAt lvl₁ lvl₂ w c.1 (extW e) := fun h =>
          inChain_not_extAt h (Finset.mem_filter.1 (extIso e).2).2
        change (extW e).1 < (D c).ch.bdry 0 ∨ (D c).ch.bdry (Fin.last (D c).ch.len) ≤ (extW e).1
        rw [(D c).bdry_zero, (D c).bdry_last]
        by_contra h; rw [not_or, not_lt, not_le] at h
        exact hne ⟨aOf c, bOf c, (hcb_iff c _ _).2 ⟨rfl, rfl⟩,
          Fin.le_def.2 h.1, Fin.le_def.2 (by omega)⟩
      hend_ext := fun z e hze c => by
        change z.1 < (D c).ch.bdry 0 ∨ (D c).ch.bdry (Fin.last (D c).ch.len) ≤ z.1
        rw [(D c).bdry_zero, (D c).bdry_last]
        by_contra h; rw [not_or, not_lt, not_le] at h
        exact ((hspOf c).2.2.2.1 z (Fin.le_def.2 h.1) (Fin.le_def.2 (by omega))).2
          ⟨z, sameBlock_refl w (kOf c).castSucc z, Or.inr (Or.inr (Or.inl ⟨e, hze⟩))⟩ }

end Papers.arxiv_2301_09234
