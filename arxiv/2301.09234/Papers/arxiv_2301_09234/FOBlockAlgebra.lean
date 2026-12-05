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

public import Papers.arxiv_2301_09234.FORectEval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Colcombet Block Algebra and Combinatorial Cardinality Bounds

This module proves the equivalence, convexity, start/end uniqueness, and Colcombet color-boundary
properties of `SameBlock`, `BlockStart`, and `BlockEnd`, proves `SameBlock`-invariance of
`UnionAt`, `CutAt`, `GoodAt`, `InMarginBlock`, `FixedSide`, `InChainAt`, and `InWin48At`, and
establishes the quantitative cardinality bounds required for Theorem `thm:interp-polyreg`.

## Main results

* `Papers.arxiv_2301_09234.sameBlock_refl`, `sameBlock_symm`, `sameBlock_trans`,
  `sameBlock_convex`, `exists_blockStart`, `exists_blockEnd`, `blockStart_iff_pred`,
  `blockEnd_iff_col`: Colcombet block equivalence and endpoint characterizations.
* `Papers.arxiv_2301_09234.longChainSpan_disjoint`: cross-level disjointness of long chains.
* `Papers.arxiv_2301_09234.cutAt_blocks_le`, `runStart_card_le`, `longChainStart_card_le`,
  `extAt_card_le`, `fixedSide_blocks_le`, `inWin48_blocks_le`, `evalRects_length_le_of_zero`:
  combinatorial cardinality bounds for the inductive step and base case.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## `SameBlock`, `BlockStart`, and `BlockEnd` algebra -/

theorem sameBlock_refl {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    (x : Fin w.length) : SameBlock w L x x := by
  intro z hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

theorem sameBlock_symm {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {x y : Fin w.length} (h : SameBlock w L x y) : SameBlock w L y x :=
  fun z hz => h z hz.symm

theorem sameBlock_trans {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {x y z : Fin w.length} (h1 : SameBlock w L x y) (h2 : SameBlock w L y z) :
    SameBlock w L x z := by
  intro t ht
  rcases ht with ⟨hxt, htz⟩ | ⟨hzt, htx⟩
  · by_cases hty : t < y
    · exact h1 t (Or.inl ⟨hxt, hty⟩)
    · exact h2 t (Or.inl ⟨le_of_not_gt hty, htz⟩)
  · by_cases hty : t < y
    · exact h2 t (Or.inr ⟨hzt, hty⟩)
    · exact h1 t (Or.inr ⟨le_of_not_gt hty, htx⟩)

theorem sameBlock_mono {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L₁ L₂ : Fin (H + 1)}
    (hL : L₁ ≤ L₂) {x y : Fin w.length} (h : SameBlock w L₁ x y) : SameBlock w L₂ x y :=
  fun z hz => lt_of_lt_of_le (h z hz) hL

theorem sameBlock_zero_iff {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (x y : Fin w.length) : SameBlock w 0 x y ↔ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd (h x (Or.inl ⟨le_refl _, hlt⟩)) (Nat.not_lt_zero _)
    · exact heq
    · exact absurd (h y (Or.inr ⟨le_refl _, hgt⟩)) (Nat.not_lt_zero _)
  · rintro rfl; exact sameBlock_refl w 0 x

theorem blockStart_zero_lvl {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (x : Fin w.length) : BlockStart w 0 x := by
  intro y hy hs
  exact absurd ((sameBlock_zero_iff w y x).1 hs) (ne_of_lt hy)

theorem sameBlock_convex {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {a z b : Fin w.length} (haz : a ≤ z) (hzb : z ≤ b) (hab : SameBlock w L a b) :
    SameBlock w L a z := by
  intro t ht
  rcases ht with ⟨hat, htz⟩ | ⟨hzt, hta⟩
  · exact hab t (Or.inl ⟨hat, lt_of_lt_of_le htz hzb⟩)
  · exact absurd (lt_of_le_of_lt haz (lt_of_le_of_lt hzt hta)) (lt_irrefl _)

theorem exists_blockStart {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    (x : Fin w.length) :
    ∃ sx : Fin w.length, BlockStart w L sx ∧ SameBlock w L sx x ∧ sx ≤ x := by
  classical
  let S := Finset.univ.filter fun y : Fin w.length => SameBlock w L y x
  have hne : S.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, sameBlock_refl w L x⟩⟩
  let sx := S.min' hne
  have hsx : SameBlock w L sx x := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
  have hle : sx ≤ x :=
    Finset.min'_le S x (Finset.mem_filter.2 ⟨Finset.mem_univ _, sameBlock_refl w L x⟩)
  refine ⟨sx, ?_, hsx, hle⟩
  intro y hy hysx
  have hyx : SameBlock w L y x := sameBlock_trans hysx hsx
  exact not_lt_of_ge (Finset.min'_le S y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyx⟩)) hy

theorem exists_blockEnd {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    (x : Fin w.length) :
    ∃ ex : Fin w.length, BlockEnd w L ex ∧ SameBlock w L x ex ∧ x ≤ ex := by
  classical
  let S := Finset.univ.filter fun y : Fin w.length => SameBlock w L x y
  have hne : S.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, sameBlock_refl w L x⟩⟩
  let ex := S.max' hne
  have hex : SameBlock w L x ex := (Finset.mem_filter.1 (Finset.max'_mem S hne)).2
  have hle : x ≤ ex :=
    Finset.le_max' S x (Finset.mem_filter.2 ⟨Finset.mem_univ _, sameBlock_refl w L x⟩)
  refine ⟨ex, ?_, hex, hle⟩
  intro y hy hexy
  have hxy : SameBlock w L x y := sameBlock_trans hex hexy
  exact not_lt_of_ge (Finset.le_max' S y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩)) hy

theorem blockStart_unique {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {s₁ s₂ : Fin w.length} (h1 : BlockStart w L s₁) (h2 : BlockStart w L s₂)
    (hs : SameBlock w L s₁ s₂) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exact absurd hs (h2 s₁ hlt)
  · exact heq
  · exact absurd (sameBlock_symm hs) (h1 s₂ hgt)

theorem blockEnd_unique {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {e₁ e₂ : Fin w.length} (h1 : BlockEnd w L e₁) (h2 : BlockEnd w L e₂)
    (hs : SameBlock w L e₁ e₂) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
  · exact absurd hs (h1 e₂ hlt)
  · exact heq
  · exact absurd (sameBlock_symm hs) (h2 e₁ hgt)

theorem blockStart_le_of_sameBlock {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)}
    {L : Fin (H + 1)} {sx x : Fin w.length} (hs : BlockStart w L sx)
    (hsame : SameBlock w L sx x) : sx ≤ x := by
  by_contra h
  exact hs x (lt_of_not_ge h) (sameBlock_symm hsame)

theorem le_blockEnd_of_sameBlock {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)}
    {L : Fin (H + 1)} {x ex : Fin w.length} (he : BlockEnd w L ex)
    (hsame : SameBlock w L x ex) : x ≤ ex := by
  by_contra h
  exact he x (lt_of_not_ge h) (sameBlock_symm hsame)

theorem sameBlock_iff_between {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {sx ex y : Fin w.length} (hs : BlockStart w L sx) (he : BlockEnd w L ex)
    (hse : SameBlock w L sx ex) : SameBlock w L sx y ↔ sx ≤ y ∧ y ≤ ex := by
  constructor
  · intro hsy
    exact ⟨blockStart_le_of_sameBlock hs hsy,
      le_blockEnd_of_sameBlock he (sameBlock_trans (sameBlock_symm hsy) hse)⟩
  · rintro ⟨h1, h2⟩
    exact sameBlock_convex h1 h2 hse

theorem blockStart_iff_pred {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    (x : Fin w.length) :
    BlockStart w L x ↔ ∀ (h : 0 < x.1), L.1 ≤ (w[x.1 - 1].2.1).1 := by
  constructor
  · intro h hx
    by_contra hlt
    have hlt' : (w[x.1 - 1].2.1).1 < L.1 := Nat.lt_of_not_le hlt
    let p : Fin w.length := ⟨x.1 - 1, by omega⟩
    have hpx : p < x := Fin.mk_lt_mk.2 (by omega)
    refine h p hpx fun z hz => ?_
    rcases hz with ⟨hpz, hzx⟩ | ⟨hxz, hzp⟩
    · have hzp' : z = p := Fin.ext (by
        have h1 : x.1 - 1 ≤ z.1 := hpz; have h2 : z.1 < x.1 := hzx; simp [p]; omega)
      subst hzp'; exact hlt'
    · exact absurd (lt_of_lt_of_le hpx (le_trans hxz (le_of_lt hzp))) (lt_irrefl _)
  · intro h y hy hsame
    have hx : 0 < x.1 := by have : y.1 < x.1 := hy; omega
    let p : Fin w.length := ⟨x.1 - 1, by omega⟩
    have hp_lt : (w[p].2.1).1 < L.1 := hsame p
      (Or.inl ⟨Fin.le_def.2 (by have : y.1 < x.1 := hy; dsimp [p]; omega),
        Fin.mk_lt_mk.2 (by omega)⟩)
    exact not_lt_of_ge (h hx) hp_lt

theorem blockEnd_iff_col {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    (x : Fin w.length) :
    BlockEnd w L x ↔ ∀ (h : x.1 + 1 < w.length), L.1 ≤ (w[x].2.1).1 := by
  constructor
  · intro h hx
    by_contra hlt
    have hlt' : (w[x].2.1).1 < L.1 := Nat.lt_of_not_le hlt
    let s : Fin w.length := ⟨x.1 + 1, hx⟩
    have hxs : x < s := Fin.mk_lt_mk.2 (by omega)
    refine h s hxs fun z hz => ?_
    rcases hz with ⟨hxz, hzs⟩ | ⟨hsz, hzx⟩
    · have hzx' : z = x := Fin.ext (by
        have h1 : x.1 ≤ z.1 := hxz; have h2 : z.1 < x.1 + 1 := hzs; omega)
      subst hzx'; exact hlt'
    · exact absurd (lt_of_lt_of_le hxs (le_trans hsz (le_of_lt hzx))) (lt_irrefl _)
  · intro h y hy hsame
    have hx : x.1 + 1 < w.length := by have : x.1 < y.1 := hy; have := y.2; omega
    exact not_lt_of_ge (h hx) (hsame x (Or.inl ⟨le_refl _, hy⟩))

theorem blockStart_of_zero {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    {x : Fin w.length} (hx : x.1 = 0) : BlockStart w L x :=
  (blockStart_iff_pred w L x).2 fun h => by omega

theorem blockEnd_of_last {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R)) (L : Fin (H + 1))
    {x : Fin w.length} (hx : x.1 + 1 = w.length) : BlockEnd w L x :=
  (blockEnd_iff_col w L x).2 fun h => by omega

theorem blockStart_of_succ_blockEnd {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) {e : Fin w.length} (he : BlockEnd w L e) (h : e.1 + 1 < w.length) :
    BlockStart w L ⟨e.1 + 1, h⟩ :=
  (blockStart_iff_pred w L ⟨e.1 + 1, h⟩).2 fun _ => (blockEnd_iff_col w L e).1 he h

theorem blockEnd_of_pred_blockStart {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) {s : Fin w.length} (hs : BlockStart w L s) (h : 0 < s.1) :
    BlockEnd w L ⟨s.1 - 1, by omega⟩ :=
  (blockEnd_iff_col w L ⟨s.1 - 1, by omega⟩).2 fun _ => (blockStart_iff_pred w L s).1 hs h

theorem blockStart_mono_rev {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)}
    {L₁ L₂ : Fin (H + 1)} (hL : L₁ ≤ L₂) {x : Fin w.length} (h : BlockStart w L₂ x) :
    BlockStart w L₁ x :=
  fun y hy hs => h y hy (sameBlock_mono hL hs)

theorem blockEnd_mono_rev {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)}
    {L₁ L₂ : Fin (H + 1)} (hL : L₁ ≤ L₂) {x : Fin w.length} (h : BlockEnd w L₂ x) :
    BlockEnd w L₁ x :=
  fun y hy hs => h y hy (sameBlock_mono hL hs)

/-! ## `SameBlock` invariance of `UnionAt`, `CutAt`, `GoodAt`, `FixedSide`, `InWin48At` -/

theorem unionAt_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {x y : Fin w.length} (hs : SameBlock w k.succ x y) :
    UnionAt lvl₁ lvl₂ w k x ↔ UnionAt lvl₁ lvl₂ w k y := by
  refine exists_congr fun r => or_congr ?_ ?_
  · refine and_congr_right fun hr => ?_
    rw [(hblk r).1 x y (hr ▸ hs)]
  · refine and_congr_right fun hr => ?_
    rw [(hblk r).2 x y (hr ▸ hs)]

theorem cutAt_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {x y : Fin w.length}
    (hs : SameBlock w k.castSucc x y) :
    CutAt lvl₁ lvl₂ w k x ↔ CutAt lvl₁ lvl₂ w k y := by
  refine exists_congr fun z => and_congr_left fun _ => ?_
  exact ⟨fun h => sameBlock_trans (sameBlock_symm hs) h, fun h => sameBlock_trans hs h⟩

theorem goodAt_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {x y : Fin w.length} (hs : SameBlock w k.castSucc x y) :
    GoodAt lvl₁ lvl₂ w k x ↔ GoodAt lvl₁ lvl₂ w k y :=
  and_congr (unionAt_congr hblk (sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp)) hs))
    (not_congr (cutAt_congr hs))

theorem goodAt_not_zero {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {x : Fin w.length} (hx : x.1 = 0) :
    ¬ GoodAt lvl₁ lvl₂ w k x := fun h =>
  h.2 ⟨x, sameBlock_refl w k.castSucc x, Or.inl (blockStart_of_zero w k.succ hx)⟩

theorem goodAt_not_last {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {x : Fin w.length} (hx : x.1 + 1 = w.length) :
    ¬ GoodAt lvl₁ lvl₂ w k x := fun h =>
  h.2 ⟨x, sameBlock_refl w k.castSucc x, Or.inr (Or.inl (blockEnd_of_last w k.succ hx))⟩

theorem runStart_blockStart {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {a : Fin w.length} (ha : RunStartAt lvl₁ lvl₂ w k a) :
    BlockStart w k.castSucc a := by
  rcases ha with ⟨hg, h0⟩ | ⟨hg, p, hpa, hbet, hng⟩
  · exact fun y hy _ => h0 y hy
  · refine (blockStart_iff_pred w k.castSucc a).2 fun ha0 => ?_
    have hp_eq : p = ⟨a.1 - 1, by omega⟩ := by
      apply Fin.ext
      by_contra hne
      dsimp only at hne
      have hlt : p.1 < a.1 - 1 := by have : p.1 < a.1 := hpa; omega
      exact hbet ⟨a.1 - 1, by omega⟩ (Fin.mk_lt_mk.2 hlt) (Fin.mk_lt_mk.2 (by omega))
    by_contra hlt
    have hsame : SameBlock w k.castSucc p a := fun z hz => by
      rcases hz with ⟨hpz, hza⟩ | ⟨haz, hzp⟩
      · have hzp' : z = p := Fin.ext (by
          rw [hp_eq] at hpz ⊢
          have h1 : a.1 - 1 ≤ z.1 := hpz; have h2 : z.1 < a.1 := hza; dsimp only; omega)
        subst hzp'; simp only [hp_eq]; exact Nat.lt_of_not_le hlt
      · exact absurd (lt_of_lt_of_le hpa (le_trans haz (le_of_lt hzp))) (lt_irrefl _)
    exact hng ((goodAt_congr hblk hsame).2 hg)

theorem runEnd_blockEnd {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {b : Fin w.length} (hb : RunEndAt lvl₁ lvl₂ w k b) :
    BlockEnd w k.castSucc b := by
  rcases hb with ⟨hg, hmax⟩ | ⟨hg, s, hbs, hbet, hng⟩
  · exact fun y hy _ => not_lt_of_ge (hmax y) hy
  · refine (blockEnd_iff_col w k.castSucc b).2 fun hb_lt => ?_
    have hs_eq : s = ⟨b.1 + 1, hb_lt⟩ := by
      apply Fin.ext
      by_contra hne
      dsimp only at hne
      have hlt : b.1 + 1 < s.1 := by have : b.1 < s.1 := hbs; omega
      exact hbet ⟨b.1 + 1, hb_lt⟩ (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 hlt)
    by_contra hlt
    have hsame : SameBlock w k.castSucc b s := fun z hz => by
      rcases hz with ⟨hbz, hzs⟩ | ⟨hsz, hzb⟩
      · have hzb' : z = b := Fin.ext (by
          rw [hs_eq] at hzs
          have h1 : b.1 ≤ z.1 := hbz; have h2 : z.1 < b.1 + 1 := hzs; omega)
        subst hzb'; exact Nat.lt_of_not_le hlt
      · exact absurd (lt_of_lt_of_le hbs (le_trans hsz (le_of_lt hzb))) (lt_irrefl _)
    exact hng ((goodAt_congr hblk hsame).1 hg)

theorem inMarginBlock_congr {Γ : Type*} {H R : ℕ} {w : List (RectAlpha Γ H R)} {L : Fin (H + 1)}
    {loB : ℕ} {a b x y : Fin w.length} (ha : BlockStart w L a) (hb : BlockEnd w L b)
    (hs : SameBlock w L x y) : InMarginBlock w L loB a b x ↔ InMarginBlock w L loB a b y := by
  have hdir : ∀ u v : Fin w.length, SameBlock w L u v →
      InMarginBlock w L loB a b u → InMarginBlock w L loB a b v := by
    intro u v huv ⟨hau, hub, su, hsu_st, hsu_u, hc1, hc2⟩
    obtain ⟨eu, heu_end, heu_u, _⟩ := exists_blockEnd w L u
    have hsu_v : SameBlock w L su v := sameBlock_trans hsu_u huv
    have hv_ge : su ≤ v := blockStart_le_of_sameBlock hsu_st hsu_v
    have hv_le : v ≤ eu :=
      le_blockEnd_of_sameBlock heu_end (sameBlock_trans (sameBlock_symm huv) heu_u)
    have ha_le_su : a ≤ su := by
      by_contra h
      have hlt : su < a := lt_of_not_ge h
      exact ha su hlt (sameBlock_convex (le_of_lt hlt) hau hsu_u)
    have heu_le_b : eu ≤ b := by
      by_contra h
      have hlt : b < eu := lt_of_not_ge h
      exact hb eu hlt
        (sameBlock_trans (sameBlock_symm (sameBlock_convex hub (le_of_lt hlt) heu_u)) heu_u)
    exact ⟨le_trans ha_le_su hv_ge, le_trans hv_le heu_le_b, su, hsu_st, hsu_v, hc1, hc2⟩
  exact ⟨hdir x y hs, hdir y x (sameBlock_symm hs)⟩

theorem fixedSide_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {k : Fin H} {x y : Fin w.length} (hs : SameBlock w k.castSucc x y) :
    FixedSide lvl₁ lvl₂ w k x ↔ FixedSide lvl₁ lvl₂ w k y := by
  refine and_congr (unionAt_congr hblk (sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp)) hs))
    (not_congr (exists_congr fun a => exists_congr fun b => and_congr_right fun hsp => ?_))
  exact inMarginBlock_congr (runStart_blockStart hblk hsp.2.1) (runEnd_blockEnd hblk hsp.2.2.1) hs

theorem inChainAt_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {c : ℕ} {k : Fin H}
    (hlvl : ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c a b → LongChainSpan lvl₁ lvl₂ w k a b)
    {x y : Fin w.length} (hs : SameBlock w k.castSucc x y) :
    InChainAt lvl₁ lvl₂ w c x ↔ InChainAt lvl₁ lvl₂ w c y := by
  have hdir : ∀ u v : Fin w.length, SameBlock w k.castSucc u v →
      InChainAt lvl₁ lvl₂ w c u → InChainAt lvl₁ lvl₂ w c v := by
    rintro u v huv ⟨a, b, hcb, hau, hub⟩
    have hsp := hlvl a b hcb
    have ha_st := runStart_blockStart hblk hsp.2.1
    have hb_end := runEnd_blockEnd hblk hsp.2.2.1
    obtain ⟨su, hsu_st, hsu_u, _⟩ := exists_blockStart w k.castSucc u
    obtain ⟨eu, heu_end, heu_u, _⟩ := exists_blockEnd w k.castSucc u
    have ha_le_su : a ≤ su := by
      by_contra h
      exact ha_st su (lt_of_not_ge h) (sameBlock_convex (le_of_lt (lt_of_not_ge h)) hau hsu_u)
    have heu_le_b : eu ≤ b := by
      by_contra h
      have hlt : b < eu := lt_of_not_ge h
      exact hb_end eu hlt
        (sameBlock_trans (sameBlock_symm (sameBlock_convex hub (le_of_lt hlt) heu_u)) heu_u)
    exact ⟨a, b, hcb,
      le_trans ha_le_su (blockStart_le_of_sameBlock hsu_st (sameBlock_trans hsu_u huv)),
      le_trans (le_blockEnd_of_sameBlock heu_end (sameBlock_trans (sameBlock_symm huv) heu_u))
        heu_le_b⟩
  exact ⟨hdir x y hs, hdir y x (sameBlock_symm hs)⟩

theorem inWin48At_congr {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    {c : ℕ} {k : Fin H} (desc : Bool)
    (hlvl : ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c a b → LongChainSpan lvl₁ lvl₂ w k a b)
    (tStart : Fin w.length) {x y : Fin w.length} (hs : SameBlock w k.castSucc x y) :
    InWin48At lvl₁ lvl₂ c k desc w tStart x ↔ InWin48At lvl₁ lvl₂ c k desc w tStart y := by
  refine and_congr (inChainAt_congr hblk hlvl hs) (exists_congr fun zStart =>
    and_congr_right fun _ => and_congr_left fun _ => ?_)
  exact ⟨fun h => sameBlock_trans h hs, fun h => sameBlock_trans h (sameBlock_symm hs)⟩

/-! ## Disjointness of `LongChainSpan`s and combinatorial bounds -/

/-- Two `LongChainSpan`s (even at different levels!) are either identical or strictly disjoint. -/
theorem longChainSpan_disjoint {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k₁ k₂ : Fin H} {a₁ b₁ a₂ b₂ : Fin w.length}
    (h1 : LongChainSpan lvl₁ lvl₂ w k₁ a₁ b₁) (h2 : LongChainSpan lvl₁ lvl₂ w k₂ a₂ b₂) :
    (k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂) ∨ b₁ < a₂ ∨ b₂ < a₁ := by
  by_cases hov : a₁ ≤ b₂ ∧ a₂ ≤ b₁
  · left
    let z : Fin w.length := max a₁ a₂
    have hz1 : a₁ ≤ z ∧ z ≤ b₁ := ⟨le_max_left _ _, max_le h1.1 hov.2⟩
    have hz2 : a₂ ≤ z ∧ z ≤ b₂ := ⟨le_max_right _ _, max_le hov.1 h2.1⟩
    have hg1 : GoodAt lvl₁ lvl₂ w k₁ z := h1.2.2.2.1 z hz1.1 hz1.2
    have hg2 : GoodAt lvl₁ lvl₂ w k₂ z := h2.2.2.2.1 z hz2.1 hz2.2
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · exfalso
        rcases hg1.1 with ⟨r, ⟨hr, hx⟩ | ⟨hr, hx⟩⟩
        · exact hg2.2 ⟨z, sameBlock_refl w k₂.castSucc z,
            Or.inr (Or.inr (Or.inr ⟨r, Or.inl ⟨by rw [hr]; exact Nat.succ_lt_succ hlt, hx⟩⟩))⟩
        · exact hg2.2 ⟨z, sameBlock_refl w k₂.castSucc z,
            Or.inr (Or.inr (Or.inr ⟨r, Or.inr ⟨by rw [hr]; exact Nat.succ_lt_succ hlt, hx⟩⟩))⟩
      · exact heq
      · exfalso
        rcases hg2.1 with ⟨r, ⟨hr, hx⟩ | ⟨hr, hx⟩⟩
        · exact hg1.2 ⟨z, sameBlock_refl w k₁.castSucc z,
            Or.inr (Or.inr (Or.inr ⟨r, Or.inl ⟨by rw [hr]; exact Nat.succ_lt_succ hgt, hx⟩⟩))⟩
        · exact hg1.2 ⟨z, sameBlock_refl w k₁.castSucc z,
            Or.inr (Or.inr (Or.inr ⟨r, Or.inr ⟨by rw [hr]; exact Nat.succ_lt_succ hgt, hx⟩⟩))⟩
    subst hk
    have ha : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · exfalso
        rcases h2.2.1 with ⟨_, h0⟩ | ⟨_, p, hpa, hbet, hng⟩
        · exact h0 a₁ hlt
        · have hp_ge : a₁ ≤ p := by
            by_contra hnot; exact hbet a₁ (lt_of_not_ge hnot) hlt
          exact hng (h1.2.2.2.1 p hp_ge (le_trans (le_of_lt hpa) hov.2))
      · exact heq
      · exfalso
        rcases h1.2.1 with ⟨_, h0⟩ | ⟨_, p, hpa, hbet, hng⟩
        · exact h0 a₂ hgt
        · have hp_ge : a₂ ≤ p := by
            by_contra hnot; exact hbet a₂ (lt_of_not_ge hnot) hgt
          exact hng (h2.2.2.2.1 p hp_ge (le_trans (le_of_lt hpa) hov.1))
    have hb : b₁ = b₂ := by
      rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
      · exfalso
        rcases h1.2.2.1 with ⟨_, hmax⟩ | ⟨_, s, hbs, hbet, hng⟩
        · exact not_lt_of_ge (hmax b₂) hlt
        · have hs_le : s ≤ b₂ := by
            by_contra hnot; exact hbet b₂ hlt (lt_of_not_ge hnot)
          exact hng (h2.2.2.2.1 s (le_trans hov.2 (le_of_lt hbs)) hs_le)
      · exact heq
      · exfalso
        rcases h2.2.2.1 with ⟨_, hmax⟩ | ⟨_, s, hbs, hbet, hng⟩
        · exact not_lt_of_ge (hmax b₁) hgt
        · have hs_le : s ≤ b₁ := by
            by_contra hnot; exact hbet b₁ hgt (lt_of_not_ge hnot)
          exact hng (h1.2.2.2.1 s (le_trans hov.1 (le_of_lt hbs)) hs_le)
    exact ⟨rfl, ha, hb⟩
  · right
    by_cases h : b₁ < a₂
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge fun hle => hov ⟨hle, le_of_not_gt h⟩)

/-- A position in any long chain cannot satisfy `ExtAt`. -/
theorem inChain_not_extAt {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {c : ℕ} {z : Fin w.length}
    (hc : InChainAt lvl₁ lvl₂ w c z) : ¬ ExtAt lvl₁ lvl₂ w z := by
  rintro ⟨r, ⟨hr, hx⟩ | ⟨hr, hx⟩⟩
  · rcases hc with ⟨a, b, ⟨_, _, k, hsp⟩, haz, hzb⟩
    exact (hsp.2.2.2.1 z haz hzb).2 ⟨z, sameBlock_refl w k.castSucc z,
      Or.inr (Or.inr (Or.inr ⟨r, Or.inl ⟨by rw [hr]; exact Nat.succ_pos _, hx⟩⟩))⟩
  · rcases hc with ⟨a, b, ⟨_, _, k, hsp⟩, haz, hzb⟩
    exact (hsp.2.2.2.1 z haz hzb).2 ⟨z, sameBlock_refl w k.castSucc z,
      Or.inr (Or.inr (Or.inr ⟨r, Or.inr ⟨by rw [hr]; exact Nat.succ_pos _, hx⟩⟩))⟩

/-- A position in a chain of level `k_m` that is also in `U_i(r)` at level `k.succ` outside
`FixedSide k` must have `k = k_m`. -/
theorem inChain_same_level {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {c : ℕ} {k k_m : Fin H} {z : Fin w.length}
    (hc : InChainAt lvl₁ lvl₂ w c z)
    (hlvl : ∀ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c a b → LongChainSpan lvl₁ lvl₂ w k_m a b)
    (hu : UnionAt lvl₁ lvl₂ w k z) (hnf : ¬ FixedSide lvl₁ lvl₂ w k z) : k = k_m := by
  rcases hc with ⟨a_m, b_m, hcb, ha_m, hb_m⟩
  have hsp_m := hlvl a_m b_m hcb
  have hnf' : ∃ a b : Fin w.length, LongChainSpan lvl₁ lvl₂ w k a b ∧
      InMarginBlock w k.castSucc bandBuf a b z := by
    by_contra hnot; exact hnf ⟨hu, hnot⟩
  rcases hnf' with ⟨a, b, hsp, hin⟩
  rcases longChainSpan_disjoint hsp hsp_m with ⟨hk, _, _⟩ | hlt | hgt
  · exact hk
  · exact absurd (lt_of_le_of_lt hin.2.1 (lt_of_lt_of_le hlt ha_m)) (lt_irrefl _)
  · exact absurd (lt_of_le_of_lt hb_m (lt_of_lt_of_le hgt hin.1)) (lt_irrefl _)

/-- Cardinality of `CutAt k` blocks inside `UnionAt k` is `≤ 6 * R * C + 4`. -/
theorem cutAt_blocks_le {Γ : Type*} {H R C : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C)
    (hend : ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1)
    (k : Fin H) :
    finCard (fun x : Fin w.length =>
      BlockStart w k.castSucc x ∧ UnionAt lvl₁ lvl₂ w k x ∧ CutAt lvl₁ lvl₂ w k x) ≤
      6 * R * C + 4 := by
  classical
  rw [finCard_eq_filter_card]
  let S := Finset.univ.filter fun x : Fin w.length =>
    BlockStart w k.castSucc x ∧ UnionAt lvl₁ lvl₂ w k x ∧ CutAt lvl₁ lvl₂ w k x
  let bStart : Fin w.length → Fin w.length := fun z =>
    Classical.choose (exists_blockStart w k.castSucc z)
  have hbStart_spec : ∀ z,
      BlockStart w k.castSucc (bStart z) ∧ SameBlock w k.castSucc (bStart z) z :=
    fun z => let h := Classical.choose_spec (exists_blockStart w k.castSucc z); ⟨h.1, h.2.1⟩
  let A₁ : Finset (Fin w.length) := Finset.univ.filter fun z =>
    BlockStart w k.succ z ∧ UnionAt lvl₁ lvl₂ w k z
  let A₂ : Finset (Fin w.length) := Finset.univ.filter fun z =>
    BlockEnd w k.succ z ∧ UnionAt lvl₁ lvl₂ w k z
  let A₃ : Finset (Fin w.length) := Finset.univ.filter fun z => ∃ e : Fin 4, w[z].2.2.2 e = true
  let A₄ : Finset (Fin w.length) := Finset.univ.filter fun z =>
    ∃ r : Fin R, (lvl₁ r).1 < k.succ.1 ∧ BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true
  let A₅ : Finset (Fin w.length) := Finset.univ.filter fun z =>
    ∃ r : Fin R, (lvl₂ r).1 < k.succ.1 ∧ BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true
  have hsub : S ⊆ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅).image bStart := by
    intro x hx
    rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, hx_u, z, hxz, hcut⟩
    have hbx : bStart z = x :=
      blockStart_unique (hbStart_spec z).1 hx_st
        (sameBlock_trans (hbStart_spec z).2 (sameBlock_symm hxz))
    have hzu : UnionAt lvl₁ lvl₂ w k z :=
      (unionAt_congr hblk (sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp)) hxz)).1 hx_u
    rcases hcut with h1 | h2 | h3 | ⟨r, ⟨hr, hz1⟩ | ⟨hr, hz2⟩⟩
    · exact Finset.mem_image.2 ⟨z, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hzu⟩)))))))), hbx⟩
    · exact Finset.mem_image.2 ⟨z, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hzu⟩)))))))), hbx⟩
    · exact Finset.mem_image.2 ⟨z, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)))))), hbx⟩
    · obtain ⟨sz, hsz_st, hsz_same, _⟩ := exists_blockStart w (lvl₁ r) z
      have hsz_true : (w[sz].2.2.1 r).1 = true := by rw [(hblk r).1 sz z hsz_same]; exact hz1
      have hsz_k : SameBlock w k.castSucc sz z :=
        sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp at hr ⊢; omega)) hsz_same
      have hbsz : bStart sz = x :=
        blockStart_unique (hbStart_spec sz).1 hx_st
          (sameBlock_trans (hbStart_spec sz).2 (sameBlock_trans hsz_k (sameBlock_symm hxz)))
      exact Finset.mem_image.2 ⟨sz, Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr, hsz_st, hsz_true⟩)))), hbsz⟩
    · obtain ⟨sz, hsz_st, hsz_same, _⟩ := exists_blockStart w (lvl₂ r) z
      have hsz_true : (w[sz].2.2.1 r).2 = true := by rw [(hblk r).2 sz z hsz_same]; exact hz2
      have hsz_k : SameBlock w k.castSucc sz z :=
        sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp at hr ⊢; omega)) hsz_same
      have hbsz : bStart sz = x :=
        blockStart_unique (hbStart_spec sz).1 hx_st
          (sameBlock_trans (hbStart_spec sz).2 (sameBlock_trans hsz_k (sameBlock_symm hxz)))
      exact Finset.mem_image.2 ⟨sz, Finset.mem_union.2 (Or.inr
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hr, hsz_st, hsz_true⟩)), hbsz⟩
  have hcA1 : A₁.card ≤ 2 * R * C := by
    have hsub1 : A₁ ⊆ Finset.univ.biUnion fun r : Fin R =>
        (Finset.univ.filter fun z : Fin w.length =>
          BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true) ∪
        (Finset.univ.filter fun z : Fin w.length =>
          BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true) := by
      intro z hz
      rcases (Finset.mem_filter.1 hz).2 with ⟨hzst, r, ⟨hr, h1⟩ | ⟨hr, h2⟩⟩
      · exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_union.2 (Or.inl
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr ▸ hzst, h1⟩))⟩
      · exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_union.2 (Or.inr
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr ▸ hzst, h2⟩))⟩
    calc A₁.card ≤ _ := Finset.card_le_card hsub1
      _ ≤ ∑ r : Fin R, ((Finset.univ.filter fun z : Fin w.length =>
            BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true) ∪
            (Finset.univ.filter fun z : Fin w.length =>
            BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin R, (C + C) := Finset.sum_le_sum fun r _ => by
          have h1 := (hcard r).1; have h2 := (hcard r).2
          rw [finCard_eq_filter_card] at h1 h2
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
      _ = 2 * R * C := by simp [Finset.sum_const]; ring
  have hcA2 : A₂.card ≤ 2 * R * C := by
    let sOf : Fin w.length → Fin w.length := fun z =>
      Classical.choose (exists_blockStart w k.succ z)
    have hsOf_spec : ∀ z, BlockStart w k.succ (sOf z) ∧ SameBlock w k.succ (sOf z) z :=
      fun z => let h := Classical.choose_spec (exists_blockStart w k.succ z); ⟨h.1, h.2.1⟩
    have hinj : Set.InjOn sOf A₂ := fun z₁ hz₁ z₂ hz₂ heq => by
      have hs1 := (hsOf_spec z₁).2; have hs2 := (hsOf_spec z₂).2
      rw [heq] at hs1
      exact blockEnd_unique (Finset.mem_filter.1 hz₁).2.1 (Finset.mem_filter.1 hz₂).2.1
        (sameBlock_trans (sameBlock_symm hs1) hs2)
    have himg : A₂.image sOf ⊆ A₁ := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsOf_spec z).1,
        (unionAt_congr hblk (hsOf_spec z).2).2 (Finset.mem_filter.1 hz).2.2⟩
    calc A₂.card = (A₂.image sOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ A₁.card := Finset.card_le_card himg
      _ ≤ 2 * R * C := hcA1
  have hcA3 : A₃.card ≤ 4 := by
    have hsub3 : A₃ ⊆ Finset.univ.biUnion fun e : Fin 4 =>
        Finset.univ.filter fun z : Fin w.length => w[z].2.2.2 e = true := by
      intro z hz
      rcases (Finset.mem_filter.1 hz).2 with ⟨e, he⟩
      exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    calc A₃.card ≤ _ := Finset.card_le_card hsub3
      _ ≤ ∑ e : Fin 4, (Finset.univ.filter fun z : Fin w.length => w[z].2.2.2 e = true).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e : Fin 4, 1 := Finset.sum_le_sum fun e _ => by
          have := hend e; rwa [finCard_eq_filter_card] at this
      _ = 4 := by simp
  have hcA4 : A₄.card ≤ R * C := by
    have hsub4 : A₄ ⊆ Finset.univ.biUnion fun r : Fin R =>
        Finset.univ.filter fun z : Fin w.length =>
          BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true := by
      intro z hz
      rcases (Finset.mem_filter.1 hz).2 with ⟨r, _, hst, ht⟩
      exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hst, ht⟩⟩
    calc A₄.card ≤ _ := Finset.card_le_card hsub4
      _ ≤ ∑ r : Fin R, (Finset.univ.filter fun z : Fin w.length =>
            BlockStart w (lvl₁ r) z ∧ (w[z].2.2.1 r).1 = true).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin R, C := Finset.sum_le_sum fun r _ => by
          have := (hcard r).1; rwa [finCard_eq_filter_card] at this
      _ = R * C := by simp [Finset.sum_const]
  have hcA5 : A₅.card ≤ R * C := by
    have hsub5 : A₅ ⊆ Finset.univ.biUnion fun r : Fin R =>
        Finset.univ.filter fun z : Fin w.length =>
          BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true := by
      intro z hz
      rcases (Finset.mem_filter.1 hz).2 with ⟨r, _, hst, ht⟩
      exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hst, ht⟩⟩
    calc A₅.card ≤ _ := Finset.card_le_card hsub5
      _ ≤ ∑ r : Fin R, (Finset.univ.filter fun z : Fin w.length =>
            BlockStart w (lvl₂ r) z ∧ (w[z].2.2.1 r).2 = true).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin R, C := Finset.sum_le_sum fun r _ => by
          have := (hcard r).2; rwa [finCard_eq_filter_card] at this
      _ = R * C := by simp [Finset.sum_const]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) (f := bStart)
  have h3 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
  have h4 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
  have h5 := Finset.card_union_le (A₁ ∪ A₂) A₃
  have h6 := Finset.card_union_le A₁ A₂
  have hm2 : 2 * R * C = 2 * (R * C) := Nat.mul_assoc 2 R C
  have hm6 : 6 * R * C = 6 * (R * C) := Nat.mul_assoc 6 R C
  change S.card ≤ 6 * R * C + 4
  omega

/-- Number of maximal runs of `GoodAt k` is `≤ 6 * R * C + 4`. -/
theorem runStart_card_le {Γ : Type*} {H R C : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C)
    (hend : ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1)
    (k : Fin H) :
    finCard (fun a : Fin w.length => RunStartAt lvl₁ lvl₂ w k a) ≤ 6 * R * C + 4 := by
  classical
  have hcut := cutAt_blocks_le hblk hcard hend k
  rw [finCard_eq_filter_card] at hcut ⊢
  let RS := Finset.univ.filter fun a : Fin w.length => RunStartAt lvl₁ lvl₂ w k a
  let CB := Finset.univ.filter fun x : Fin w.length =>
    BlockStart w k.castSucc x ∧ UnionAt lvl₁ lvl₂ w k x ∧ CutAt lvl₁ lvl₂ w k x
  let predStart : Fin w.length → Fin w.length := fun a =>
    if h : 0 < a.1 then Classical.choose (exists_blockStart w k.castSucc ⟨a.1 - 1, by omega⟩)
    else a
  have hpred_mem : ∀ a ∈ RS, predStart a ∈ CB := by
    intro a ha
    have hra : RunStartAt lvl₁ lvl₂ w k a := (Finset.mem_filter.1 ha).2
    have hga : GoodAt lvl₁ lvl₂ w k a := hra.elim And.left And.left
    have ha0 : 0 < a.1 := by by_contra h0; exact goodAt_not_zero (by omega) hga
    let p : Fin w.length := ⟨a.1 - 1, by omega⟩
    have hng_p : ¬ GoodAt lvl₁ lvl₂ w k p := by
      rcases hra with ⟨_, hmin⟩ | ⟨_, p', hp'a, hbet, hng⟩
      · exact absurd (Fin.mk_lt_mk.2 (by omega) : p < a) (hmin p)
      · have hpeq : p' = p := by
          apply Fin.ext; by_contra hne
          dsimp only [p] at hne
          have hlt : p'.1 < a.1 - 1 := by have : p'.1 < a.1 := hp'a; omega
          exact hbet p (Fin.mk_lt_mk.2 hlt) (Fin.mk_lt_mk.2 (by omega))
        rwa [← hpeq]
    have hnot_st_succ : ¬ BlockStart w k.succ a := fun hst =>
      hga.2 ⟨a, sameBlock_refl w k.castSucc a, Or.inl hst⟩
    have hcol_p : (w[p].2.1).1 < k.succ.1 := by
      by_contra hge
      exact hnot_st_succ ((blockStart_iff_pred w k.succ a).2 fun _ => Nat.le_of_not_lt hge)
    have hsame_succ : SameBlock w k.succ p a := fun z hz => by
      rcases hz with ⟨hpz, hza⟩ | ⟨haz, hzp⟩
      · have hzp' : z = p := Fin.ext (by
          have h1 : a.1 - 1 ≤ z.1 := hpz; have h2 : z.1 < a.1 := hza; simp [p]; omega)
        subst hzp'; exact hcol_p
      · exact absurd (lt_of_lt_of_le (Fin.mk_lt_mk.2 (by omega) : p < a)
          (le_trans haz (le_of_lt hzp))) (lt_irrefl _)
    have hup : UnionAt lvl₁ lvl₂ w k p := (unionAt_congr hblk hsame_succ).2 hga.1
    have hcp : CutAt lvl₁ lvl₂ w k p := by by_contra hnc; exact hng_p ⟨hup, hnc⟩
    simp only [predStart, ha0, ↓reduceDIte]
    have hspec := Classical.choose_spec (exists_blockStart w k.castSucc p)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec.1,
      (unionAt_congr hblk (sameBlock_mono (Fin.le_iff_val_le_val.2 (by simp)) hspec.2.1)).2 hup,
      (cutAt_congr hspec.2.1).2 hcp⟩
  have hinj : Set.InjOn predStart RS := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hra₁ := (Finset.mem_filter.1 ha₁).2
    have hra₂ := (Finset.mem_filter.1 ha₂).2
    have h1_pos : 0 < a₁.1 := by
      by_contra h; exact goodAt_not_zero (by omega) (hra₁.elim And.left And.left)
    have h2_pos : 0 < a₂.1 := by
      by_contra h; exact goodAt_not_zero (by omega) (hra₂.elim And.left And.left)
    simp only [predStart, h1_pos, h2_pos, ↓reduceDIte] at heq
    let p₁ : Fin w.length := ⟨a₁.1 - 1, by omega⟩
    let p₂ : Fin w.length := ⟨a₂.1 - 1, by omega⟩
    have hs1 := (Classical.choose_spec (exists_blockStart w k.castSucc p₁)).2.1
    have hs2 := (Classical.choose_spec (exists_blockStart w k.castSucc p₂)).2.1
    rw [heq] at hs1
    have hp12 : SameBlock w k.castSucc p₁ p₂ := sameBlock_trans (sameBlock_symm hs1) hs2
    have he1 : BlockEnd w k.castSucc p₁ :=
      blockEnd_of_pred_blockStart w k.castSucc (runStart_blockStart hblk hra₁) h1_pos
    have he2 : BlockEnd w k.castSucc p₂ :=
      blockEnd_of_pred_blockStart w k.castSucc (runStart_blockStart hblk hra₂) h2_pos
    have hv : a₁.1 - 1 = a₂.1 - 1 := congrArg Fin.val (blockEnd_unique he1 he2 hp12)
    exact Fin.ext (by omega)
  change RS.card ≤ 6 * R * C + 4
  calc RS.card = (RS.image predStart).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ CB.card := Finset.card_le_card (Finset.image_subset_iff.2 hpred_mem)
    _ ≤ 6 * R * C + 4 := hcut

/-- Total number of `LongChainStart`s across all levels `k : Fin H` is `≤ maxChains H R C`. -/
theorem longChainStart_card_le {Γ : Type*} {H R C : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C)
    (hend : ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1) :
    finCard (LongChainStart lvl₁ lvl₂ w) ≤ maxChains H R C := by
  classical
  rw [finCard_eq_filter_card]
  have hsub : (Finset.univ.filter (LongChainStart lvl₁ lvl₂ w)) ⊆
      Finset.univ.biUnion fun k : Fin H => Finset.univ.filter (RunStartAt lvl₁ lvl₂ w k) := by
    intro a ha
    rcases (Finset.mem_filter.1 ha).2 with ⟨k, _, hsp⟩
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.2.1⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k : Fin H, (Finset.univ.filter (RunStartAt lvl₁ lvl₂ w k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin H, (6 * R * C + 4) := Finset.sum_le_sum fun k _ => by
        have := runStart_card_le hblk hcard hend k; rwa [finCard_eq_filter_card] at this
    _ = maxChains H R C := by simp [maxChains_eq, Finset.sum_const]

/-- Total number of external level-`0` positions (`ExtAt`) is `≤ maxExt R C`. -/
theorem extAt_card_le {Γ : Type*} {H R C : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C) :
    finCard (ExtAt lvl₁ lvl₂ w) ≤ maxExt R C := by
  classical
  rw [finCard_eq_filter_card]
  have hsub : (Finset.univ.filter (ExtAt lvl₁ lvl₂ w)) ⊆
      Finset.univ.biUnion fun r : Fin R =>
        (Finset.univ.filter fun x : Fin w.length =>
          BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ∪
        (Finset.univ.filter fun x : Fin w.length =>
          BlockStart w (lvl₂ r) x ∧ (w[x].2.2.1 r).2 = true) := by
    intro x hx
    rcases (Finset.mem_filter.1 hx).2 with ⟨r, ⟨hr, h1⟩ | ⟨hr, h2⟩⟩
    · have h0 : lvl₁ r = 0 := Fin.ext hr
      exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_union.2 (Or.inl
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0 ▸ blockStart_zero_lvl w x, h1⟩))⟩
    · have h0 : lvl₂ r = 0 := Fin.ext hr
      exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_union.2 (Or.inr
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0 ▸ blockStart_zero_lvl w x, h2⟩))⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r : Fin R, ((Finset.univ.filter fun x : Fin w.length =>
          BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ∪
          (Finset.univ.filter fun x : Fin w.length =>
          BlockStart w (lvl₂ r) x ∧ (w[x].2.2.1 r).2 = true)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin R, (C + C) := Finset.sum_le_sum fun r _ => by
        have h1 := (hcard r).1; have h2 := (hcard r).2
        rw [finCard_eq_filter_card] at h1 h2
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
    _ = maxExt R C := by simp [maxExt_eq, Finset.sum_const]; ring

/-- Every `GoodAt k` position belongs to a maximal run `[a, b]` of `GoodAt k`. -/
theorem exists_goodRun {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)} {k : Fin H} {x : Fin w.length}
    (hx : GoodAt lvl₁ lvl₂ w k x) :
    ∃ a b : Fin w.length, a ≤ x ∧ x ≤ b ∧ RunStartAt lvl₁ lvl₂ w k a ∧ RunEndAt lvl₁ lvl₂ w k b ∧
      ∀ z : Fin w.length, a ≤ z → z ≤ b → GoodAt lvl₁ lvl₂ w k z := by
  classical
  let L := Finset.univ.filter fun a : Fin w.length =>
    a ≤ x ∧ ∀ z, a ≤ z → z ≤ x → GoodAt lvl₁ lvl₂ w k z
  let U := Finset.univ.filter fun b : Fin w.length =>
    x ≤ b ∧ ∀ z, x ≤ z → z ≤ b → GoodAt lvl₁ lvl₂ w k z
  have hL : L.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, fun z h1 h2 =>
    (le_antisymm h2 h1) ▸ hx⟩⟩
  have hU : U.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, fun z h1 h2 =>
    (le_antisymm h2 h1) ▸ hx⟩⟩
  let a := L.min' hL
  let b := U.max' hU
  rcases (Finset.mem_filter.1 (Finset.min'_mem L hL)).2 with ⟨hax, hallL⟩
  rcases (Finset.mem_filter.1 (Finset.max'_mem U hU)).2 with ⟨hxb, hallU⟩
  refine ⟨a, b, hax, hxb, ?_, ?_, fun z haz hzb => ?_⟩
  · by_cases ha0 : a.1 = 0
    · exact Or.inl ⟨hallL a (le_refl _) hax, fun y hy => by have : y.1 < a.1 := hy; omega⟩
    · let p : Fin w.length := ⟨a.1 - 1, by omega⟩
      have hpa : p < a := Fin.lt_def.2 (by dsimp only [p]; omega)
      refine Or.inr ⟨hallL a (le_refl _) hax, p, hpa,
        fun z h1 h2 => by have : a.1 - 1 < z.1 := h1; have : z.1 < a.1 := h2; omega, ?_⟩
      intro hgp
      have hpL : p ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (le_of_lt hpa) hax,
        fun z hpz hzx => by
          by_cases hza : a ≤ z
          · exact hallL z hza hzx
          · have hzp : z = p := Fin.ext (by
              have : a.1 - 1 ≤ z.1 := hpz; have : z.1 < a.1 := lt_of_not_ge hza; simp [p]; omega)
            subst hzp; exact hgp⟩
      exact absurd (Finset.min'_le L p hpL) (not_le.2 hpa)
  · by_cases hbl : b.1 + 1 = w.length
    · exact Or.inl ⟨hallU b hxb (le_refl _), fun y => Fin.le_def.2 (by have := y.2; omega)⟩
    · let s : Fin w.length := ⟨b.1 + 1, by have := b.2; omega⟩
      have hbs : b < s := Fin.lt_def.2 (by dsimp only [s]; omega)
      refine Or.inr ⟨hallU b hxb (le_refl _), s, hbs,
        fun z h1 h2 => by have : b.1 < z.1 := h1; have : z.1 < b.1 + 1 := h2; omega, ?_⟩
      intro hgs
      have hsU : s ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans hxb (le_of_lt hbs),
        fun z hxz hzs => by
          by_cases hzb : z ≤ b
          · exact hallU z hxz hzb
          · have hzs' : z = s := Fin.ext (by
              have : z.1 ≤ b.1 + 1 := hzs; have : b.1 < z.1 := lt_of_not_ge hzb; simp [s]; omega)
            subst hzs'; exact hgs⟩
      exact absurd (Finset.le_max' U s hsU) (not_le.2 hbs)
  · by_cases hzx : z ≤ x
    · exact hallL z haz hzx
    · exact hallU z (le_of_lt (lt_of_not_ge hzx)) hzb

/-- Elements of `Fin n` with `< K` predecessors in `P` have cardinality `≤ K`. -/
private theorem card_filter_lt_count {n K : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin n =>
      P x ∧ (Finset.univ.filter fun z : Fin n => z < x ∧ P z).card < K).card ≤ K := by
  let S := Finset.univ.filter fun x : Fin n =>
    P x ∧ (Finset.univ.filter fun z : Fin n => z < x ∧ P z).card < K
  by_cases hK : K = 0
  · subst hK; simp
  · let f : Fin n → Fin K := fun x =>
      if h : (Finset.univ.filter fun z : Fin n => z < x ∧ P z).card < K then
        ⟨(Finset.univ.filter fun z : Fin n => z < x ∧ P z).card, h⟩
      else ⟨0, by omega⟩
    have hinj : Set.InjOn f S := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.1 hx₁).2
      have h2 := (Finset.mem_filter.1 hx₂).2
      simp only [f, h1.2, h2.2, ↓reduceDIte, Fin.mk.injEq] at heq
      rcases lt_trichotomy x₁ x₂ with hlt | heq' | hgt
      · exfalso
        have hss : (Finset.univ.filter fun z : Fin n => z < x₁ ∧ P z) ⊂
            (Finset.univ.filter fun z : Fin n => z < x₂ ∧ P z) :=
          Finset.ssubset_iff_subset_ne.2
            ⟨fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.1 hz).2.1 hlt, (Finset.mem_filter.1 hz).2.2⟩,
             fun hEq => by
                have hx1 : x₁ ∈ Finset.univ.filter fun z : Fin n => z < x₂ ∧ P z :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h1.1⟩
                rw [← hEq] at hx1
                exact lt_irrefl x₁ (Finset.mem_filter.1 hx1).2.1⟩
        exact ne_of_lt (Finset.card_lt_card hss) heq
      · exact heq'
      · exfalso
        have hss : (Finset.univ.filter fun z : Fin n => z < x₂ ∧ P z) ⊂
            (Finset.univ.filter fun z : Fin n => z < x₁ ∧ P z) :=
          Finset.ssubset_iff_subset_ne.2
            ⟨fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.1 hz).2.1 hgt, (Finset.mem_filter.1 hz).2.2⟩,
             fun hEq => by
                have hx2 : x₂ ∈ Finset.univ.filter fun z : Fin n => z < x₁ ∧ P z :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, h2.1⟩
                rw [← hEq] at hx2
                exact lt_irrefl x₂ (Finset.mem_filter.1 hx2).2.1⟩
        exact ne_of_gt (Finset.card_lt_card hss) heq
    have hle := Finset.card_le_univ (S.image f)
    rw [Finset.card_image_of_injOn hinj, Fintype.card_fin] at hle
    exact hle

/-- Symmetric version: elements of `Fin n` with `< K` successors in `P` have cardinality `≤ K`. -/
private theorem card_filter_gt_count {n K : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin n =>
      P x ∧ (Finset.univ.filter fun z : Fin n => x < z ∧ P z).card < K).card ≤ K := by
  let S := Finset.univ.filter fun x : Fin n =>
    P x ∧ (Finset.univ.filter fun z : Fin n => x < z ∧ P z).card < K
  let S' := Finset.univ.filter fun x : Fin n =>
    P x.rev ∧ (Finset.univ.filter fun z : Fin n => z < x ∧ P z.rev).card < K
  have hle : S'.card ≤ K := card_filter_lt_count (fun x => P x.rev)
  have heq : S.card = S'.card := by
    refine Finset.card_bij (fun x _ => x.rev) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => Fin.rev_injective h) (fun y hy => ⟨y.rev, ?_, Fin.rev_rev y⟩)
    · rcases (Finset.mem_filter.1 hx).2 with ⟨hPx, hlt⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hPx, ?_⟩
      have hc : (Finset.univ.filter fun z : Fin n => z < x.rev ∧ P z.rev).card =
          (Finset.univ.filter fun z : Fin n => x < z ∧ P z).card :=
        Finset.card_bij (fun z _ => z.rev)
          (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.rev_lt_rev.1 (by simpa using (Finset.mem_filter.1 hz).2.1),
            (Finset.mem_filter.1 hz).2.2⟩)
          (fun _ _ _ _ h => Fin.rev_injective h)
          (fun w hw => ⟨w.rev, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.rev_lt_rev.2 (Finset.mem_filter.1 hw).2.1,
            by simpa using (Finset.mem_filter.1 hw).2.2⟩, Fin.rev_rev w⟩)
      omega
    · rcases (Finset.mem_filter.1 hy).2 with ⟨hPy, hlt⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hPy, ?_⟩
      have hc : (Finset.univ.filter fun z : Fin n => y.rev < z ∧ P z).card =
          (Finset.univ.filter fun z : Fin n => z < y ∧ P z.rev).card :=
        Finset.card_bij (fun z _ => z.rev)
          (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.rev_lt_rev.1 (by simpa using (Finset.mem_filter.1 hz).2.1),
            by simpa using (Finset.mem_filter.1 hz).2.2⟩)
          (fun _ _ _ _ h => Fin.rev_injective h)
          (fun w hw => ⟨w.rev, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.rev_lt_rev.2 (Finset.mem_filter.1 hw).2.1, (Finset.mem_filter.1 hw).2.2⟩,
            Fin.rev_rev w⟩)
      omega
  change S.card ≤ K
  omega

/-- Number of `k.castSucc`-blocks in `FixedSide k` is `≤ 256 * (6 * R * C + 4)`. -/
theorem fixedSide_blocks_le {Γ : Type*} {H R C : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    {w : List (RectAlpha Γ H R)}
    (hblk : ∀ r : Fin R,
      (∀ x y : Fin w.length, SameBlock w (lvl₁ r) x y → (w[x].2.2.1 r).1 = (w[y].2.2.1 r).1) ∧
      (∀ x y : Fin w.length, SameBlock w (lvl₂ r) x y → (w[x].2.2.1 r).2 = (w[y].2.2.1 r).2))
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C)
    (hend : ∀ e : Fin 4, finCard (fun z : Fin w.length => w[z].2.2.2 e = true) ≤ 1)
    (k : Fin H) :
    finCard (fun x : Fin w.length => BlockStart w k.castSucc x ∧ FixedSide lvl₁ lvl₂ w k x) ≤
      256 * (6 * R * C + 4) := by
  classical
  have hcut := cutAt_blocks_le hblk hcard hend k
  have hruns := runStart_card_le hblk hcard hend k
  rw [finCard_eq_filter_card] at hcut hruns ⊢
  let F := Finset.univ.filter fun x : Fin w.length =>
    BlockStart w k.castSucc x ∧ FixedSide lvl₁ lvl₂ w k x
  let CB := Finset.univ.filter fun x : Fin w.length =>
    BlockStart w k.castSucc x ∧ UnionAt lvl₁ lvl₂ w k x ∧ CutAt lvl₁ lvl₂ w k x
  let RS := Finset.univ.filter fun a : Fin w.length => RunStartAt lvl₁ lvl₂ w k a
  let endOf : Fin w.length → Fin w.length := fun a =>
    if h : GoodAt lvl₁ lvl₂ w k a then
      (Finset.univ.filter fun b : Fin w.length =>
        a ≤ b ∧ ∀ z, a ≤ z → z ≤ b → GoodAt lvl₁ lvl₂ w k z).max'
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, fun z h1 h2 =>
          (le_antisymm h2 h1) ▸ h⟩⟩
    else a
  let RBlocks : Fin w.length → Finset (Fin w.length) := fun a =>
    Finset.univ.filter fun x : Fin w.length =>
      BlockStart w k.castSucc x ∧ a ≤ x ∧ x ≤ endOf a ∧ FixedSide lvl₁ lvl₂ w k x
  have hsub : F ⊆ CB ∪ RS.biUnion RBlocks := by
    intro x hx
    rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, hx_u, hx_nf⟩
    by_cases hcx : CutAt lvl₁ lvl₂ w k x
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_st, hx_u, hcx⟩))
    · refine Finset.mem_union.2 (Or.inr ?_)
      obtain ⟨a, b, hax, hxb, hra, hrb, hall⟩ := exists_goodRun ⟨hx_u, hcx⟩
      have hga : GoodAt lvl₁ lvl₂ w k a := hra.elim And.left And.left
      have hbe : endOf a = b := by
        simp only [endOf, hga, ↓reduceDIte]
        have hne : (Finset.univ.filter fun b' : Fin w.length =>
            a ≤ b' ∧ ∀ z, a ≤ z → z ≤ b' → GoodAt lvl₁ lvl₂ w k z).Nonempty :=
          ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, fun z h1 h2 =>
            (le_antisymm h2 h1) ▸ hga⟩⟩
        refine le_antisymm ?_ (Finset.le_max' _ b (Finset.mem_filter.2
          ⟨Finset.mem_univ _, le_trans hax hxb, hall⟩))
        have hmem := Finset.max'_mem (Finset.univ.filter fun b' : Fin w.length =>
          a ≤ b' ∧ ∀ z, a ≤ z → z ≤ b' → GoodAt lvl₁ lvl₂ w k z) hne
        set b' := (Finset.univ.filter fun b' : Fin w.length =>
          a ≤ b' ∧ ∀ z, a ≤ z → z ≤ b' → GoodAt lvl₁ lvl₂ w k z).max' hne
        rcases (Finset.mem_filter.1 hmem).2 with ⟨_, hall'⟩
        by_contra hgt
        have hlt : b < b' := lt_of_not_ge hgt
        rcases hrb with ⟨_, hmax⟩ | ⟨_, s, hbs, hbet, hng⟩
        · exact not_lt_of_ge (hmax b') hlt
        · have hsle : s ≤ b' := by
            by_contra hnot; exact hbet b' hlt (lt_of_not_ge hnot)
          exact hng (hall' s (le_trans (le_trans hax hxb) (le_of_lt hbs)) hsle)
      exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hra⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_st, hax, hbe.symm ▸ hxb, hx_u, hx_nf⟩⟩
  have hrb_card : ∀ a ∈ RS, (RBlocks a).card ≤ 255 := by
    intro a ha
    have hra : RunStartAt lvl₁ lvl₂ w k a := (Finset.mem_filter.1 ha).2
    have hga : GoodAt lvl₁ lvl₂ w k a := hra.elim And.left And.left
    let b := endOf a
    have hb_mem : b ∈ Finset.univ.filter fun b' : Fin w.length =>
        a ≤ b' ∧ ∀ z, a ≤ z → z ≤ b' → GoodAt lvl₁ lvl₂ w k z := by
      simp only [b, endOf, hga, ↓reduceDIte]
      exact Finset.max'_mem _ _
    rcases (Finset.mem_filter.1 hb_mem).2 with ⟨hab, hall⟩
    have hrb : RunEndAt lvl₁ lvl₂ w k b := by
      by_cases hbl : b.1 + 1 = w.length
      · exact Or.inl ⟨hall b hab (le_refl _), fun y => Fin.le_def.2 (by have := y.2; omega)⟩
      · let s : Fin w.length := ⟨b.1 + 1, by have := b.2; omega⟩
        have hbs : b < s := Fin.lt_def.2 (by dsimp only [s]; omega)
        refine Or.inr ⟨hall b hab (le_refl _), s, hbs,
          fun z h1 h2 => by have : b.1 < z.1 := h1; have : z.1 < b.1 + 1 := h2; omega,
          fun hgs => ?_⟩
        have hs_in : s ∈ Finset.univ.filter fun b' : Fin w.length =>
            a ≤ b' ∧ ∀ z, a ≤ z → z ≤ b' → GoodAt lvl₁ lvl₂ w k z :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans hab (le_of_lt hbs),
            fun z haz hzs => by
              by_cases hzb : z ≤ b
              · exact hall z haz hzb
              · have hzs' : z = s := Fin.ext (by
                  have : z.1 ≤ b.1 + 1 := hzs
                  have : b.1 < z.1 := lt_of_not_ge hzb
                  simp [s]; omega)
                subst hzs'; exact hgs⟩
        have hle : s ≤ b := by
          simp only [b, endOf, hga, ↓reduceDIte]; exact Finset.le_max' _ s hs_in
        exact absurd hle (not_le.2 hbs)
    let P : Fin w.length → Prop := fun z => a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z
    by_cases hlong : chainMinLen ≤ finCard P
    · have hsp : LongChainSpan lvl₁ lvl₂ w k a b := ⟨hab, hra, hrb, hall, hlong⟩
      let S₁ := Finset.univ.filter fun x : Fin w.length =>
        P x ∧ (Finset.univ.filter fun z : Fin w.length => z < x ∧ P z).card < bandBuf
      let S₂ := Finset.univ.filter fun x : Fin w.length =>
        P x ∧ (Finset.univ.filter fun z : Fin w.length => x < z ∧ P z).card < bandBuf
      have hsub_m : RBlocks a ⊆ S₁ ∪ S₂ := by
        intro x hx
        rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, hax, hxb, _, hx_nf⟩
        have hP_x : P x := ⟨hax, hxb, hx_st⟩
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 : bandBuf ≤ (Finset.univ.filter fun z : Fin w.length => z < x ∧ P z).card := by
          by_contra hlt
          exact hnot.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP_x, Nat.lt_of_not_le hlt⟩)
        have h2 : bandBuf ≤ (Finset.univ.filter fun z : Fin w.length => x < z ∧ P z).card := by
          by_contra hlt
          exact hnot.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP_x, Nat.lt_of_not_le hlt⟩)
        have h1' : bandBuf ≤ finCard fun z : Fin w.length =>
            a ≤ z ∧ z < x ∧ BlockStart w k.castSucc z := by
          rw [finCard_eq_filter_card]
          convert h1 using 2; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, le_trans (le_of_lt h2) hxb, h3⟩,
            fun ⟨h1, h2, _, h3⟩ => ⟨h2, h1, h3⟩⟩
        have h2' : bandBuf ≤ finCard fun z : Fin w.length =>
            x < z ∧ z ≤ b ∧ BlockStart w k.castSucc z := by
          rw [finCard_eq_filter_card]
          convert h2 using 2; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, le_trans hax (le_of_lt h1), h2, h3⟩,
            fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
        exact hx_nf ⟨a, b, hsp, hax, hxb, x, hx_st, sameBlock_refl w k.castSucc x, h1', h2'⟩
      have hc1 : S₁.card ≤ bandBuf := card_filter_lt_count P
      have hc2 : S₂.card ≤ bandBuf := card_filter_gt_count P
      have hu := Finset.card_union_le S₁ S₂
      have hm := Finset.card_le_card hsub_m
      rw [bandBuf_eq] at *; omega
    · have hsub_s : RBlocks a ⊆ Finset.univ.filter P := fun x hx => by
        rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, hax, hxb, _⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hax, hxb, hx_st⟩
      rw [finCard_eq_filter_card] at hlong
      have hm := Finset.card_le_card hsub_s
      rw [chainMinLen_eq] at *; omega
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_union_le CB (RS.biUnion RBlocks)
  have hle3 : (RS.biUnion RBlocks).card ≤ 255 * RS.card := by
    calc (RS.biUnion RBlocks).card ≤ ∑ a ∈ RS, (RBlocks a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ RS, 255 := Finset.sum_le_sum hrb_card
      _ = 255 * RS.card := by simp [Finset.sum_const, mul_comm]
  change F.card ≤ 256 * (6 * R * C + 4)
  change CB.card ≤ 6 * R * C + 4 at hcut
  change RS.card ≤ 6 * R * C + 4 at hruns
  omega

/-- Number of `k.castSucc`-blocks in `InWin48At c k desc tStart` is `≤ bandGap = 48`. -/
theorem inWin48_blocks_le {Γ : Type*} {H R : ℕ} {lvl₁ lvl₂ : Fin R → Fin (H + 1)}
    (c : ℕ) (k : Fin H) (desc : Bool) (w : List (RectAlpha Γ H R)) (tStart : Fin w.length) :
    finCard (fun x : Fin w.length =>
      BlockStart w k.castSucc x ∧ InWin48At lvl₁ lvl₂ c k desc w tStart x) ≤ bandGap := by
  classical
  rw [finCard_eq_filter_card]
  cases desc
  · let P : Fin w.length → Prop := fun u => tStart ≤ u ∧ BlockStart w k.castSucc u
    have hsub : (Finset.univ.filter fun x : Fin w.length =>
          BlockStart w k.castSucc x ∧ InWin48At lvl₁ lvl₂ c k false w tStart x) ⊆
        (Finset.univ.filter fun x : Fin w.length =>
          P x ∧ (Finset.univ.filter fun u : Fin w.length => u < x ∧ P u).card < bandGap) := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, _, zStart, hz_st, hzx, ht, hnot⟩
      have heq : zStart = x := blockStart_unique hz_st hx_st hzx
      subst heq
      rw [finCard_eq_filter_card] at hnot
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ht, hx_st⟩, ?_⟩
      have hc : (Finset.univ.filter fun u : Fin w.length => u < zStart ∧ P u).card =
          (Finset.univ.filter fun u : Fin w.length =>
            tStart ≤ u ∧ u < zStart ∧ BlockStart w k.castSucc u).card := by
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]; tauto
      omega
    exact le_trans (Finset.card_le_card hsub) (card_filter_lt_count P)
  · let P : Fin w.length → Prop := fun u => u ≤ tStart ∧ BlockStart w k.castSucc u
    have hsub : (Finset.univ.filter fun x : Fin w.length =>
          BlockStart w k.castSucc x ∧ InWin48At lvl₁ lvl₂ c k true w tStart x) ⊆
        (Finset.univ.filter fun x : Fin w.length =>
          P x ∧ (Finset.univ.filter fun u : Fin w.length => x < u ∧ P u).card < bandGap) := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨hx_st, _, zStart, hz_st, hzx, ht, hnot⟩
      have heq : zStart = x := blockStart_unique hz_st hx_st hzx
      subst heq
      rw [finCard_eq_filter_card] at hnot
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ht, hx_st⟩, ?_⟩
      by_cases hlt : zStart < tStart
      · let A := Finset.univ.filter fun u : Fin w.length =>
          zStart ≤ u ∧ u < tStart ∧ BlockStart w k.castSucc u
        let B := Finset.univ.filter fun u : Fin w.length => zStart < u ∧ P u
        have hltA : A.card < bandGap := Nat.lt_of_not_le hnot
        have hsubB : B.erase tStart ⊆ A := by
          intro u hu
          have hne : u ≠ tStart := (Finset.mem_erase.1 hu).1
          rcases (Finset.mem_filter.1 (Finset.mem_erase.1 hu).2).2 with ⟨hzu, hut, hust⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_lt hzu, lt_of_le_of_ne hut hne, hust⟩
        have hzA : zStart ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _, hlt, hz_st⟩
        have hznot : zStart ∉ B.erase tStart := fun h =>
          lt_irrefl zStart (Finset.mem_filter.1 (Finset.mem_erase.1 h).2).2.1
        have hss : B.erase tStart ⊆ A.erase zStart :=
          fun u hu => Finset.mem_erase.2 ⟨fun h => hznot (h ▸ hu), hsubB hu⟩
        have hc1 := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem hzA] at hc1
        have hc2 : B.card ≤ (B.erase tStart).card + 1 := by
          by_cases hm : tStart ∈ B
          · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.2 ⟨tStart, hm⟩; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        change B.card < bandGap
        have hposA : 0 < A.card := Finset.card_pos.2 ⟨zStart, hzA⟩
        omega
      · have heq : zStart = tStart := le_antisymm ht (le_of_not_gt hlt)
        subst heq
        have hem : (Finset.univ.filter fun u : Fin w.length => zStart < u ∧ P u) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun u hu => by
            rcases (Finset.mem_filter.1 hu).2 with ⟨h1, h2, _⟩
            exact not_lt_of_ge h2 h1
        rw [hem, Finset.card_empty]; rw [bandGap_eq] at *; omega
    exact le_trans (Finset.card_le_card hsub) (card_filter_gt_count P)

/-- Base-case cardinality bound: when all levels are `0`, `evalRects` has length `≤ R * C * C`. -/
theorem evalRects_length_le_of_zero {Γ Ω : Type*} {H R C : ℕ} (I : TwoDimFOInterp Γ Ω)
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (loStrict hiStrict hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R))
    (hzero : ∀ r : Fin R, (lvl₁ r).1 = 0 ∧ (lvl₂ r).1 = 0)
    (hcard : ∀ r : Fin R,
      finCard (fun x : Fin w.length => BlockStart w (lvl₁ r) x ∧ (w[x].2.2.1 r).1 = true) ≤ C ∧
      finCard (fun y : Fin w.length => BlockStart w (lvl₂ r) y ∧ (w[y].2.2.1 r).2 = true) ≤ C) :
    (evalRects I loStrict hiStrict hasLo hasHi w).length ≤ R * C * C := by
  classical
  by_cases hvalid : ∃ v, I.Represents (w.map Prod.fst) v
  · rw [evalRects_eq_of_valid I loStrict hiStrict hasLo hasHi w hvalid, evalDomSet_length]
    let _ := domElemFintype I (w.map Prod.fst)
    let U₁ : Fin R → Finset (Fin w.length) := fun r =>
      Finset.univ.filter fun x => (w[x].2.2.1 r).1 = true
    let U₂ : Fin R → Finset (Fin w.length) := fun r =>
      Finset.univ.filter fun y => (w[y].2.2.1 r).2 = true
    have hc1 : ∀ r, (U₁ r).card ≤ C := fun r => by
      have h0 : lvl₁ r = 0 := Fin.ext (hzero r).1
      have h := (hcard r).1; rw [finCard_eq_filter_card] at h
      convert h using 2; ext x; simp [U₁, h0, blockStart_zero_lvl]
    have hc2 : ∀ r, (U₂ r).card ≤ C := fun r => by
      have h0 : lvl₂ r = 0 := Fin.ext (hzero r).2
      have h := (hcard r).2; rw [finCard_eq_filter_card] at h
      convert h using 2; ext y; simp [U₂, h0, blockStart_zero_lvl]
    let f : DomElem I (w.map Prod.fst) → Fin w.length × Fin w.length := fun d =>
      (d.val.1.cast (List.length_map Prod.fst), d.val.2.cast (List.length_map Prod.fst))
    have hinj : Function.Injective f := fun d₁ d₂ h => by
      apply DomElem.ext; apply Prod.ext
      · exact Fin.ext (congrArg (fun p => p.1.1) h)
      · exact Fin.ext (congrArg (fun p => p.2.1) h)
    have hsub : (rectDomSet I loStrict hiStrict hasLo hasHi w).image f ⊆
        Finset.univ.biUnion fun r : Fin R => U₁ r ×ˢ U₂ r := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨d, hd, rfl⟩
      rcases ((mem_rectDomSet ..).1 hd).2.2 with ⟨r, hx, hy⟩
      exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩⟩
    calc (rectDomSet I loStrict hiStrict hasLo hasHi w).card
        = ((rectDomSet I loStrict hiStrict hasLo hasHi w).image f).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ r : Fin R, (U₁ r ×ˢ U₂ r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin R, (C * C) := Finset.sum_le_sum fun r _ => by
          rw [Finset.card_product]; exact Nat.mul_le_mul (hc1 r) (hc2 r)
      _ = R * C * C := by simp [Finset.sum_const, mul_assoc]
  · rw [evalRects_eq_nil_of_invalid I loStrict hiStrict hasLo hasHi w hvalid]; simp

end Papers.arxiv_2301_09234
