module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v2),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Level Edge Coloring $\psi_\beta$ and Palette Size Bound

This module formalizes the three-level edge coloring $\psi_\beta$ of $K_{2^{\beta^3}}$
introduced in Section 3.1 of Ge, Xu, and Zhang (`arXiv:2306.14682v2`), proves its hierarchical
block, lexicographic, and bitwise-complementation properties, exports the level-2 and
orientation-coordinate projection API, and establishes an explicit upper bound on the number of
colors used by $\psi_\beta$.

## Main declarations

- `Papers.«arxiv-2306.14682».blockVec`, `Papers.«arxiv-2306.14682».subBlock`,
  `Papers.«arxiv-2306.14682».blk2`, `Papers.«arxiv-2306.14682».lexLt`,
  `Papers.«arxiv-2306.14682».bitFlip`: hierarchical block decomposition, strict lexicographic
  order, and bitwise complementation on binary vectors.
- `Papers.«arxiv-2306.14682».eta`, `Papers.«arxiv-2306.14682».xi`,
  `Papers.«arxiv-2306.14682».cColor`, `Papers.«arxiv-2306.14682».deltaCoord`,
  `Papers.«arxiv-2306.14682».deltaVec`, `Papers.«arxiv-2306.14682».PsiColor`,
  `Papers.«arxiv-2306.14682».psiVal`, `Papers.«arxiv-2306.14682».psi`: auxiliary level maps and
  the complete-graph edge coloring $\psi_\beta$.
- `Papers.«arxiv-2306.14682».card_psiColor_le`: upper bound on the palette size of $\psi_\beta$.
- `Papers.«arxiv-2306.14682».psiVal_eq_eta2`,
  `Papers.«arxiv-2306.14682».psiVal_eq_xi1_blk2`,
  `Papers.«arxiv-2306.14682».psiVal_eq_deltaCoord`,
  `Papers.«arxiv-2306.14682».exists_eta2_some`, `Papers.«arxiv-2306.14682».eta2_some_unpack`,
  `Papers.«arxiv-2306.14682».eta2_idx_le_of_blk2_ne`: level-2 and orientation projection API.

## Source correspondence

- `main.tex` (`arXiv:2306.14682v2`, Section 3.1):
  block partition, auxiliary functions $\eta_d, \xi_d, c, \delta_i, \Delta$, coloring $\psi$, and
  the color-count estimate.
-/

public section

namespace Papers.arxiv_2306_14682

/-! ### Block decomposition, lexicographic order, and bitwise complementation -/

section BlockAndLex

private lemma blockVec_idx_lt {β d : ℕ} (hd : d ≤ 3)
    (i : Fin (β ^ (3 - d))) (j : Fin (β ^ d)) :
    i.1 * β ^ d + j.1 < β ^ 3 := by
  calc
    i.1 * β ^ d + j.1 < i.1 * β ^ d + β ^ d := Nat.add_lt_add_left j.2 _
    _ = (i.1 + 1) * β ^ d := by ring
    _ ≤ β ^ (3 - d) * β ^ d := Nat.mul_le_mul_right _ i.2
    _ = β ^ (3 - d + d) := (pow_add β (3 - d) d).symm
    _ = β ^ 3 := by rw [Nat.sub_add_cancel hd]

private lemma subBlock_idx_lt {β d : ℕ} (i : Fin β) (j : Fin (β ^ d)) :
    i.1 * β ^ d + j.1 < β ^ (d + 1) := by
  calc
    i.1 * β ^ d + j.1 < i.1 * β ^ d + β ^ d := Nat.add_lt_add_left j.2 _
    _ = (i.1 + 1) * β ^ d := by ring
    _ ≤ β * β ^ d := Nat.mul_le_mul_right _ i.2
    _ = β ^ (d + 1) := (pow_succ' β d).symm

/-- Partition a binary vector `v : Fin (β ^ 3) → Bool` into `β ^ (3 - d)` blocks of length
`β ^ d` (`0 ≤ d ≤ 3`), returning the `i`-th block `v_i^(d)`. -/
def blockVec (β d : ℕ) (hd : d ≤ 3) (v : Fin (β ^ 3) → Bool)
    (i : Fin (β ^ (3 - d))) : Fin (β ^ d) → Bool :=
  fun j ↦ v ⟨i.1 * β ^ d + j.1, blockVec_idx_lt hd i j⟩

/-- Partition a binary vector `x : Fin (β ^ (d + 1)) → Bool` into `β` sub-blocks of length
`β ^ d`, returning the `i`-th sub-block `x_i^(d)`. -/
def subBlock (β d : ℕ) (x : Fin (β ^ (d + 1)) → Bool) (i : Fin β) :
    Fin (β ^ d) → Bool :=
  fun j ↦ x ⟨i.1 * β ^ d + j.1, subBlock_idx_lt i j⟩

/-- Sub-blocking the `k`-th `(d + 1)`-level block of `v` at index `i` yields the
`(k * β + i)`-th `d`-level block of `v`. -/
theorem subBlock_blockVec {β d : ℕ} (hd : d ≤ 2) (v : Fin (β ^ 3) → Bool)
    (k : Fin (β ^ (3 - (d + 1)))) (i : Fin β) :
    subBlock β d (blockVec β (d + 1) (by omega) v k) i =
      blockVec β d (by omega) v ⟨k.1 * β + i.1, by
        have hsub : 3 - d = 3 - (d + 1) + 1 := by omega
        calc
          k.1 * β + i.1 < k.1 * β + β := Nat.add_lt_add_left i.2 _
          _ = (k.1 + 1) * β := by ring
          _ ≤ β ^ (3 - (d + 1)) * β := Nat.mul_le_mul_right _ k.2
          _ = β ^ (3 - (d + 1) + 1) := (pow_succ β (3 - (d + 1))).symm
          _ = β ^ (3 - d) := by rw [← hsub]⟩ := by
  funext j
  simp only [subBlock, blockVec]
  congr 1
  ext
  change k.1 * β ^ (d + 1) + (i.1 * β ^ d + j.1) = (k.1 * β + i.1) * β ^ d + j.1
  rw [pow_succ']
  ring

/-- Equality of all `d`-level blocks implies equality of the full vector in `Fin (β ^ 3) → Bool`. -/
theorem eq_of_blockVec_eq {β d : ℕ} (hd : d ≤ 3) {v w : Fin (β ^ 3) → Bool}
    (h : ∀ i : Fin (β ^ (3 - d)), blockVec β d hd v i = blockVec β d hd w i) : v = w := by
  funext idx
  have hpos : 0 < β ^ d := by
    have h3 : 0 < β ^ 3 := lt_of_le_of_lt (Nat.zero_le _) idx.2
    rcases eq_or_ne β 0 with rfl | hβ
    · simp at h3
    · exact pow_pos (Nat.pos_of_ne_zero hβ) d
  have hq : idx.1 / β ^ d < β ^ (3 - d) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hd]
    exact idx.2
  have hr : idx.1 % β ^ d < β ^ d := Nat.mod_lt _ hpos
  have heq : (idx.1 / β ^ d) * β ^ d + idx.1 % β ^ d = idx.1 := by
    have hdm := Nat.div_add_mod idx.1 (β ^ d)
    linarith
  have hidx : (⟨(⟨idx.1 / β ^ d, hq⟩ : Fin (β ^ (3 - d))).1 * β ^ d +
      (⟨idx.1 % β ^ d, hr⟩ : Fin (β ^ d)).1,
      blockVec_idx_lt hd ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩⟩ : Fin (β ^ 3)) = idx :=
    Fin.ext heq
  calc
    v idx = blockVec β d hd v ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩ := by
      simp only [blockVec, hidx]
    _ = blockVec β d hd w ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩ :=
      congrFun (h _) _
    _ = w idx := by simp only [blockVec, hidx]

/-- Strict lexicographic order `x ≺ y` on binary vectors `Fin L → Bool` (`false < true`). -/
def lexLt {L : ℕ} (x y : Fin L → Bool) : Prop :=
  ∃ idx : Fin L, (∀ j < idx, x j = y j) ∧ x idx = false ∧ y idx = true

/-- Decidability of strict lexicographic order on `Fin L → Bool`. -/
scoped instance instDecidableRelLexLt {L : ℕ} : DecidableRel (@lexLt L) := fun x y ↦
  inferInstanceAs
    (Decidable (∃ idx : Fin L, (∀ j < idx, x j = y j) ∧ x idx = false ∧ y idx = true))

/-- Strict lexicographic order is irreflexive. -/
theorem lexLt_irrefl {L : ℕ} (x : Fin L → Bool) : ¬ lexLt x x := by
  rintro ⟨idx, _, h1, h2⟩
  rw [h1] at h2
  cases h2

scoped instance instIrreflLexLt {L : ℕ} : Std.Irrefl (@lexLt L) :=
  ⟨lexLt_irrefl⟩

/-- Strict lexicographic order is transitive. -/
theorem lexLt_trans {L : ℕ} {x y z : Fin L → Bool}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  obtain ⟨i₁, hp₁, hx₁, hy₁⟩ := hxy
  obtain ⟨i₂, hp₂, hy₂, hz₂⟩ := hyz
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₁, fun j hj ↦ (hp₁ j hj).trans (hp₂ j (lt_trans hj hlt)), hx₁, ?_⟩
    rw [← hp₂ i₁ hlt, hy₁]
  · rw [hy₁] at hy₂
    cases hy₂
  · refine ⟨i₂, fun j hj ↦ (hp₁ j (lt_trans hj hgt)).trans (hp₂ j hj), ?_, hz₂⟩
    rw [hp₁ i₂ hgt, hy₂]

scoped instance instIsTransLexLt {L : ℕ} : IsTrans (Fin L → Bool) (@lexLt L) :=
  ⟨fun _ _ _ ↦ lexLt_trans⟩

/-- Strict lexicographic order is asymmetric. -/
theorem lexLt_asymm {L : ℕ} {x y : Fin L → Bool} (hxy : lexLt x y) : ¬ lexLt y x :=
  fun hyx ↦ lexLt_irrefl x (lexLt_trans hxy hyx)

scoped instance instAsymmLexLt {L : ℕ} : Std.Asymm (@lexLt L) :=
  ⟨fun _ _ ↦ lexLt_asymm⟩

/-- Trichotomy of strict lexicographic order on `Fin L → Bool`. -/
theorem lexLt_trichotomy {L : ℕ} (x y : Fin L → Bool) :
    lexLt x y ∨ x = y ∨ lexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hex : ∃ idx : Fin L, x idx ≠ y idx := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    let S : Finset (Fin L) := Finset.univ.filter (fun j ↦ x j ≠ y j)
    have hS : S.Nonempty := by
      obtain ⟨idx, hidx⟩ := hex
      exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩⟩
    let idx := S.min' hS
    have hprev : ∀ j < idx, x j = y j := by
      intro j hj
      have hnot : j ∉ S := fun hmem ↦ not_le_of_gt hj (Finset.min'_le S j hmem)
      simpa [S] using hnot
    have hdiff : x idx ≠ y idx := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    cases hx : x idx
    · cases hy : y idx
      · rw [hx, hy] at hdiff
        exact absurd rfl hdiff
      · exact Or.inl ⟨idx, hprev, hx, hy⟩
    · cases hy : y idx
      · exact Or.inr (Or.inr ⟨idx, fun j hj ↦ (hprev j hj).symm, hy, hx⟩)
      · rw [hx, hy] at hdiff
        exact absurd rfl hdiff

private lemma lexLt_of_blockVec_first_aux {β d : ℕ} (hd : d ≤ 3) {v w : Fin (β ^ 3) → Bool}
    (i : Fin (β ^ (3 - d)))
    (hprev : ∀ i' < i, blockVec β d hd v i' = blockVec β d hd w i')
    (hb : lexLt (blockVec β d hd v i) (blockVec β d hd w i)) :
    lexLt v w := by
  obtain ⟨j, hjprev, hjv, hjw⟩ := hb
  have hpos : 0 < β ^ d := lt_of_le_of_lt (Nat.zero_le _) j.2
  let idx : Fin (β ^ 3) := ⟨i.1 * β ^ d + j.1, blockVec_idx_lt hd i j⟩
  refine ⟨idx, fun idx' hlt ↦ ?_, hjv, hjw⟩
  have hqlt : idx'.1 / β ^ d ≤ i.1 := by
    have hbound : idx'.1 < (i.1 + 1) * β ^ d := by
      calc
        idx'.1 < i.1 * β ^ d + j.1 := hlt
        _ < i.1 * β ^ d + β ^ d := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * β ^ d := by ring
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hbound)
  have hqfin : idx'.1 / β ^ d < β ^ (3 - d) := lt_of_le_of_lt hqlt i.2
  have hrfin : idx'.1 % β ^ d < β ^ d := Nat.mod_lt _ hpos
  have heq : (idx'.1 / β ^ d) * β ^ d + idx'.1 % β ^ d = idx'.1 := by
    have hdm := Nat.div_add_mod idx'.1 (β ^ d)
    linarith
  have hdecomp : (⟨(⟨idx'.1 / β ^ d, hqfin⟩ : Fin (β ^ (3 - d))).1 * β ^ d +
      (⟨idx'.1 % β ^ d, hrfin⟩ : Fin (β ^ d)).1,
      blockVec_idx_lt hd ⟨idx'.1 / β ^ d, hqfin⟩ ⟨idx'.1 % β ^ d, hrfin⟩⟩ : Fin (β ^ 3)) =
      idx' :=
    Fin.ext heq
  rcases lt_or_eq_of_le hqlt with hq_strict | hq_eq
  · have hblk := congrFun (hprev ⟨idx'.1 / β ^ d, hqfin⟩ hq_strict) ⟨idx'.1 % β ^ d, hrfin⟩
    simpa only [blockVec, hdecomp] using hblk
  · have hrlt : idx'.1 % β ^ d < j.1 := by
      change idx'.1 < i.1 * β ^ d + j.1 at hlt
      rw [hq_eq] at heq
      omega
    have hblk := hjprev ⟨idx'.1 % β ^ d, hrfin⟩ hrlt
    have hfin_i : (⟨idx'.1 / β ^ d, hqfin⟩ : Fin (β ^ (3 - d))) = i := Fin.ext hq_eq
    have hblk' : blockVec β d hd v ⟨idx'.1 / β ^ d, hqfin⟩ ⟨idx'.1 % β ^ d, hrfin⟩ =
        blockVec β d hd w ⟨idx'.1 / β ^ d, hqfin⟩ ⟨idx'.1 % β ^ d, hrfin⟩ := by
      rw [hfin_i]
      exact hblk
    simpa only [blockVec, hdecomp] using hblk'

/-- General block-level characterization of `lexLt`: if `i` is the first `d`-level block where
`v` and `w` differ, then `lexLt v w ↔ lexLt (blockVec β d hd v i) (blockVec β d hd w i)`. -/
theorem lexLt_iff_blockVec_general {β d : ℕ} (hd : d ≤ 3) {v w : Fin (β ^ 3) → Bool}
    (i : Fin (β ^ (3 - d)))
    (hprev : ∀ i' < i, blockVec β d hd v i' = blockVec β d hd w i')
    (hne : blockVec β d hd v i ≠ blockVec β d hd w i) :
    lexLt v w ↔ lexLt (blockVec β d hd v i) (blockVec β d hd w i) := by
  refine ⟨fun hvw ↦ ?_, lexLt_of_blockVec_first_aux hd i hprev⟩
  rcases lexLt_trichotomy (blockVec β d hd v i) (blockVec β d hd w i) with h | heq | hgt
  · exact h
  · exact absurd heq hne
  · have hwv : lexLt w v :=
      lexLt_of_blockVec_first_aux hd i (fun i' hi' ↦ (hprev i' hi').symm) hgt
    exact absurd hwv (lexLt_asymm hvw)

/-- Level-2 block compatibility of `lexLt`: at the first index `i : Fin β` where the level-2
blocks of `v` and `w` differ, `lexLt v w` agrees with `lexLt` on those level-2 blocks. -/
theorem lexLt_iff_blockVec {β : ℕ} {v w : Fin (β ^ 3) → Bool} (i : Fin β)
    (hprev : ∀ i' < i, blockVec β 2 (by decide) v (i'.cast (pow_one β).symm) =
      blockVec β 2 (by decide) w (i'.cast (pow_one β).symm))
    (hne : blockVec β 2 (by decide) v (i.cast (pow_one β).symm) ≠
      blockVec β 2 (by decide) w (i.cast (pow_one β).symm)) :
    lexLt v w ↔
      lexLt (blockVec β 2 (by decide) v (i.cast (pow_one β).symm))
        (blockVec β 2 (by decide) w (i.cast (pow_one β).symm)) :=
  lexLt_iff_blockVec_general (by decide) (i.cast (pow_one β).symm)
    (fun i' hi' ↦ by
      have hi'' : i'.cast (pow_one β) < i := hi'
      simpa using hprev (i'.cast (pow_one β)) hi'')
    hne

/-- Bitwise complementation on binary vectors `Fin L → Bool`. -/
def bitFlip {L : ℕ} (x : Fin L → Bool) : Fin L → Bool :=
  fun j ↦ !(x j)

/-- Bitwise complementation is involutive. -/
theorem bitFlip_involutive {L : ℕ} : Function.Involutive (@bitFlip L) := by
  intro x
  funext j
  simp [bitFlip]

@[simp]
theorem bitFlip_bitFlip {L : ℕ} (x : Fin L → Bool) : bitFlip (bitFlip x) = x :=
  bitFlip_involutive x

@[simp]
theorem bitFlip_blockVec (β d : ℕ) (hd : d ≤ 3) (v : Fin (β ^ 3) → Bool)
    (i : Fin (β ^ (3 - d))) :
    blockVec β d hd (bitFlip v) i = bitFlip (blockVec β d hd v i) := by
  unfold blockVec bitFlip
  rfl

@[simp]
theorem bitFlip_subBlock (β d : ℕ) (x : Fin (β ^ (d + 1)) → Bool) (i : Fin β) :
    subBlock β d (bitFlip x) i = bitFlip (subBlock β d x i) := by
  unfold subBlock bitFlip
  rfl

/-- Bitwise complementation reverses strict lexicographic order. -/
theorem bitFlip_lexLt_iff {L : ℕ} (x y : Fin L → Bool) :
    lexLt (bitFlip x) (bitFlip y) ↔ lexLt y x := by
  constructor
  · rintro ⟨idx, hp, hx, hy⟩
    refine ⟨idx, fun j hj ↦ ?_, ?_, ?_⟩
    · have h := hp j hj
      simp only [bitFlip, Bool.not_inj_iff] at h
      exact h.symm
    · simpa [bitFlip] using hy
    · simpa [bitFlip] using hx
  · rintro ⟨idx, hp, hy, hx⟩
    refine ⟨idx, fun j hj ↦ ?_, ?_, ?_⟩
    · simp only [bitFlip, Bool.not_inj_iff]
      exact (hp j hj).symm
    · simp [bitFlip, hx]
    · simp [bitFlip, hy]

end BlockAndLex

/-! ### Auxiliary level functions and the edge coloring $\psi_\beta$ -/

section ColoringDef

private lemma exists_subBlock_ne {β d : ℕ} {x y : Fin (β ^ (d + 1)) → Bool} (hxy : x ≠ y) :
    ∃ i : Fin β, subBlock β d x i ≠ subBlock β d y i := by
  by_contra hall
  push Not at hall
  apply hxy
  funext idx
  rcases eq_or_ne β 0 with rfl | hβ
  · exact Fin.elim0 (idx.cast (zero_pow (Nat.succ_ne_zero d)))
  · have hβpos : 0 < β := Nat.pos_of_ne_zero hβ
    have hdpos : 0 < β ^ d := pow_pos hβpos d
    have hq : idx.1 / β ^ d < β := by
      rw [Nat.div_lt_iff_lt_mul hdpos, ← pow_succ']
      exact idx.2
    have hr : idx.1 % β ^ d < β ^ d := Nat.mod_lt _ hdpos
    have heq : (idx.1 / β ^ d) * β ^ d + idx.1 % β ^ d = idx.1 := by
      have hdm := Nat.div_add_mod idx.1 (β ^ d)
      linarith
    have hidx : (⟨(⟨idx.1 / β ^ d, hq⟩ : Fin β).1 * β ^ d +
        (⟨idx.1 % β ^ d, hr⟩ : Fin (β ^ d)).1,
        subBlock_idx_lt ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩⟩ : Fin (β ^ (d + 1))) = idx :=
      Fin.ext heq
    calc
      x idx = subBlock β d x ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩ := by
        simp only [subBlock, hidx]
      _ = subBlock β d y ⟨idx.1 / β ^ d, hq⟩ ⟨idx.1 % β ^ d, hr⟩ := congrFun (hall _) _
      _ = y idx := by simp only [subBlock, hidx]

/-- Auxiliary map $\eta_d(x, y)$ returning `none` when `x = y` and otherwise
`some (i, s(subBlock β d x i, subBlock β d y i))` at the minimum index `i : Fin β` where the
`d`-level sub-blocks of `x` and `y` differ. -/
def eta (β d : ℕ) (x y : Fin (β ^ (d + 1)) → Bool) :
    Option (Fin β × Sym2 (Fin (β ^ d) → Bool)) :=
  if h : x = y then none
  else
    let S := Finset.univ.filter (fun i : Fin β ↦ subBlock β d x i ≠ subBlock β d y i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := exists_subBlock_ne h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.min' hS
    some (i, s(subBlock β d x i, subBlock β d y i))

@[simp]
theorem eta_self (β d : ℕ) (x : Fin (β ^ (d + 1)) → Bool) : eta β d x x = none := by
  simp [eta]

@[simp]
theorem eta_eq_none_iff {β d : ℕ} {x y : Fin (β ^ (d + 1)) → Bool} :
    eta β d x y = none ↔ x = y := by
  unfold eta
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `eta β d x y = some (i, p)` if and only if `i` is the first sub-block index where `x` and `y`
differ and `p = s(subBlock β d x i, subBlock β d y i)`. -/
theorem eta_eq_some_iff {β d : ℕ} {x y : Fin (β ^ (d + 1)) → Bool}
    {i : Fin β} {p : Sym2 (Fin (β ^ d) → Bool)} :
    eta β d x y = some (i, p) ↔
      (∀ j < i, subBlock β d x j = subBlock β d y j) ∧
        subBlock β d x i ≠ subBlock β d y i ∧
        p = s(subBlock β d x i, subBlock β d y i) := by
  unfold eta
  split_ifs with hxy
  · simp only [false_iff, not_and]
    intro _ hne
    exact absurd (congrArg (fun z ↦ subBlock β d z i) hxy) hne
  · simp only [Option.some.injEq, Prod.mk.injEq]
    set S := Finset.univ.filter (fun j : Fin β ↦ subBlock β d x j ≠ subBlock β d y j)
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := exists_subBlock_ne hxy
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun j hj ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, rfl⟩
      have hnot : j ∉ S := fun hmem ↦ not_le_of_gt hj (Finset.min'_le S j hmem)
      simpa [S] using hnot
    · rintro ⟨hprev, hne, rfl⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hmin : S.min' hS = i := by
        refine le_antisymm (Finset.min'_le S i hiS) ?_
        by_contra hlt
        push Not at hlt
        exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2 (hprev _ hlt)
      refine ⟨hmin, ?_⟩
      change s(subBlock β d x (S.min' hS), subBlock β d y (S.min' hS)) =
        s(subBlock β d x i, subBlock β d y i)
      rw [hmin]

/-- Symmetry of $\eta_d$ in its two vector arguments. -/
theorem eta_symm (β d : ℕ) (x y : Fin (β ^ (d + 1)) → Bool) :
    eta β d x y = eta β d y x := by
  by_cases hxy : x = y
  · subst hxy
    rfl
  · obtain ⟨i, hi⟩ := exists_subBlock_ne hxy
    have hex : ∃ i₀ : Fin β, (∀ j < i₀, subBlock β d x j = subBlock β d y j) ∧
        subBlock β d x i₀ ≠ subBlock β d y i₀ := by
      let S := Finset.univ.filter (fun j : Fin β ↦ subBlock β d x j ≠ subBlock β d y j)
      have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨S.min' hS, fun j hj ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
      have hnot : j ∉ S := fun hmem ↦ not_le_of_gt hj (Finset.min'_le S j hmem)
      simpa [S] using hnot
    obtain ⟨i₀, hprev, hne⟩ := hex
    have h1 : eta β d x y = some (i₀, s(subBlock β d x i₀, subBlock β d y i₀)) :=
      eta_eq_some_iff.mpr ⟨hprev, hne, rfl⟩
    have h2 : eta β d y x = some (i₀, s(subBlock β d y i₀, subBlock β d x i₀)) :=
      eta_eq_some_iff.mpr ⟨fun j hj ↦ (hprev j hj).symm, hne.symm, rfl⟩
    rw [h1, h2, Sym2.eq_swap]

/-- `eta` preserves equality under bitwise complementation. -/
theorem eta_bitFlip_eq_iff {β d : ℕ} (x y x' y' : Fin (β ^ (d + 1)) → Bool) :
    eta β d (bitFlip x) (bitFlip y) = eta β d (bitFlip x') (bitFlip y') ↔
      eta β d x y = eta β d x' y' := by
  have hmap : ∀ u w : Fin (β ^ (d + 1)) → Bool,
      eta β d (bitFlip u) (bitFlip w) =
        (eta β d u w).map (fun p ↦ (p.1, Sym2.map bitFlip p.2)) := by
    intro u w
    cases he : eta β d u w with
    | none =>
      rw [eta_eq_none_iff] at he
      subst he
      simp
    | some p =>
      rcases p with ⟨i, q⟩
      rw [eta_eq_some_iff] at he
      rcases he with ⟨hprev, hne, rfl⟩
      simp only [Option.map_some]
      rw [eta_eq_some_iff]
      refine ⟨fun j hj ↦ ?_, ?_, rfl⟩
      · simp only [bitFlip_subBlock, hprev j hj]
      · simp only [bitFlip_subBlock, ne_eq, bitFlip_involutive.injective.eq_iff]
        exact hne
  rw [hmap x y, hmap x' y']
  have hinj : Function.Injective
      (fun p : Fin β × Sym2 (Fin (β ^ d) → Bool) ↦ (p.1, Sym2.map bitFlip p.2)) := by
    rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Sym2.map.injective bitFlip_involutive.injective h.2)
  exact (Option.map_injective hinj).eq_iff

/-- Level-`d` auxiliary vector map $\xi_d(\boldsymbol{v}, \boldsymbol{w})$ (`d ∈ {0, 1, 2}`),
applying $\eta_d$ to each `(d + 1)`-level block of $\boldsymbol{v}$ and $\boldsymbol{w}$. -/
def xi (β d : ℕ) (hd : d ≤ 2) (v w : Fin (β ^ 3) → Bool) :
    Fin (β ^ (3 - (d + 1))) → Option (Fin β × Sym2 (Fin (β ^ d) → Bool)) :=
  fun k ↦ eta β d (blockVec β (d + 1) (by omega) v k) (blockVec β (d + 1) (by omega) w k)

@[simp]
theorem xi_self (β d : ℕ) (hd : d ≤ 2) (v : Fin (β ^ 3) → Bool) :
    xi β d hd v v = fun _ ↦ none := by
  funext k
  simp [xi]

/-- Symmetry of $\xi_d$ in its two vector arguments. -/
theorem xi_symm (β d : ℕ) (hd : d ≤ 2) (v w : Fin (β ^ 3) → Bool) :
    xi β d hd v w = xi β d hd w v := by
  funext k
  exact eta_symm β d _ _

@[simp]
theorem xi_two_apply_zero (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    xi β 2 (by decide) v w ⟨0, Nat.zero_lt_one⟩ = eta β 2 v w := by
  have hb : ∀ u : Fin (β ^ 3) → Bool,
      blockVec β 3 (by decide) u ⟨0, Nat.zero_lt_one⟩ = u := by
    intro u
    funext j
    simp [blockVec]
  simp only [xi, hb]

/-- `xi` preserves equality under bitwise complementation. -/
theorem xi_bitFlip_eq_iff {β d : ℕ} (hd : d ≤ 2) (v w v' w' : Fin (β ^ 3) → Bool) :
    xi β d hd (bitFlip v) (bitFlip w) = xi β d hd (bitFlip v') (bitFlip w') ↔
      xi β d hd v w = xi β d hd v' w' := by
  simp only [funext_iff, xi, bitFlip_blockVec, eta_bitFlip_eq_iff]

/-- Codomain of the three-level tuple
$c(\boldsymbol{v}, \boldsymbol{w}) = (\xi_2, \xi_1, \xi_0)$. -/
abbrev CColor (β : ℕ) :=
  (Fin (β ^ (3 - 3)) → Option (Fin β × Sym2 (Fin (β ^ 2) → Bool))) ×
  (Fin (β ^ (3 - 2)) → Option (Fin β × Sym2 (Fin (β ^ 1) → Bool))) ×
  (Fin (β ^ (3 - 1)) → Option (Fin β × Sym2 (Fin (β ^ 0) → Bool)))

/-- Three-level symmetric tuple $c(\boldsymbol{v}, \boldsymbol{w}) =
(\xi_2(\boldsymbol{v}, \boldsymbol{w}), \xi_1(\boldsymbol{v}, \boldsymbol{w}),
\xi_0(\boldsymbol{v}, \boldsymbol{w}))$. -/
def cColor (β : ℕ) (v w : Fin (β ^ 3) → Bool) : CColor β :=
  (xi β 2 (by decide) v w, xi β 1 (by decide) v w, xi β 0 (by decide) v w)

/-- Symmetry of $c(\boldsymbol{v}, \boldsymbol{w})$ in its two vector arguments. -/
theorem cColor_symm (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    cColor β v w = cColor β w v := by
  simp only [cColor, xi_symm]

/-- `cColor` preserves equality under bitwise complementation. -/
theorem cColor_bitFlip_eq_iff {β : ℕ} (v w v' w' : Fin (β ^ 3) → Bool) :
    cColor β (bitFlip v) (bitFlip w) = cColor β (bitFlip v') (bitFlip w') ↔
      cColor β v w = cColor β v' w' := by
  simp only [cColor, Prod.mk.injEq, xi_bitFlip_eq_iff]

/-- Relative orientation coordinate $\delta_i(\boldsymbol{v}, \boldsymbol{w}) \in \{+1, 0, -1\}$
(encoded as `.lt`, `.eq`, `.gt` in `Ordering`) comparing the `i`-th level-2 blocks of the
lexicographically sorted pair `{v, w}`. -/
def deltaCoord (β : ℕ) (i : Fin β) (v w : Fin (β ^ 3) → Bool) : Ordering :=
  let u := if lexLt v w ∨ v = w then v else w
  let z := if lexLt v w ∨ v = w then w else v
  let bu := blockVec β 2 (by decide) u (i.cast (pow_one β).symm)
  let bz := blockVec β 2 (by decide) z (i.cast (pow_one β).symm)
  if lexLt bu bz then .lt else if bu = bz then .eq else .gt

@[simp]
theorem deltaCoord_self (β : ℕ) (i : Fin β) (v : Fin (β ^ 3) → Bool) :
    deltaCoord β i v v = .eq := by
  simp [deltaCoord, lexLt_irrefl]

/-- Symmetry of $\delta_i(\boldsymbol{v}, \boldsymbol{w})$ in its two vector arguments. -/
theorem deltaCoord_symm (β : ℕ) (i : Fin β) (v w : Fin (β ^ 3) → Bool) :
    deltaCoord β i v w = deltaCoord β i w v := by
  by_cases hvw : v = w
  · subst hvw
    rfl
  · rcases lexLt_trichotomy v w with hlt | rfl | hgt
    · have hnot : ¬ (lexLt w v ∨ w = v) := by
        rintro (hwv | hwv)
        · exact lexLt_asymm hlt hwv
        · exact hvw hwv.symm
      simp [deltaCoord, hlt, hnot]
    · exact absurd rfl hvw
    · have hnot : ¬ (lexLt v w ∨ v = w) := by
        rintro (hvw' | hvw')
        · exact lexLt_asymm hgt hvw'
        · exact hvw hvw'
      simp [deltaCoord, hgt, hnot]

private lemma deltaCoord_of_lexLt_aux {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) :
    deltaCoord β i v w =
      if lexLt (blockVec β 2 (by decide) v (i.cast (pow_one β).symm))
          (blockVec β 2 (by decide) w (i.cast (pow_one β).symm)) then .lt
      else if blockVec β 2 (by decide) v (i.cast (pow_one β).symm) =
          blockVec β 2 (by decide) w (i.cast (pow_one β).symm) then .eq
      else .gt := by
  unfold deltaCoord
  simp [hvw]

/-- Bitwise complementation leaves $\delta_i(\boldsymbol{v}, \boldsymbol{w})$ unchanged. -/
@[simp]
theorem deltaCoord_bitFlip (β : ℕ) (i : Fin β) (v w : Fin (β ^ 3) → Bool) :
    deltaCoord β i (bitFlip v) (bitFlip w) = deltaCoord β i v w := by
  rcases lexLt_trichotomy v w with hlt | rfl | hgt
  · have hbf : lexLt (bitFlip w) (bitFlip v) := (bitFlip_lexLt_iff w v).mpr hlt
    rw [deltaCoord_symm β i (bitFlip v) (bitFlip w),
      deltaCoord_of_lexLt_aux hbf, deltaCoord_of_lexLt_aux hlt]
    simp only [bitFlip_blockVec, bitFlip_lexLt_iff, bitFlip_involutive.injective.eq_iff, eq_comm]
  · simp
  · have hbf : lexLt (bitFlip v) (bitFlip w) := (bitFlip_lexLt_iff v w).mpr hgt
    rw [deltaCoord_symm β i v w,
      deltaCoord_of_lexLt_aux hbf, deltaCoord_of_lexLt_aux hgt]
    simp only [bitFlip_blockVec, bitFlip_lexLt_iff, bitFlip_involutive.injective.eq_iff, eq_comm]

/-- Orientation vector
$\Delta(\boldsymbol{v}, \boldsymbol{w}) = (\delta_i(\boldsymbol{v}, \boldsymbol{w}))_i$. -/
def deltaVec (β : ℕ) (v w : Fin (β ^ 3) → Bool) : Fin β → Ordering :=
  fun i ↦ deltaCoord β i v w

@[simp]
theorem deltaVec_self (β : ℕ) (v : Fin (β ^ 3) → Bool) :
    deltaVec β v v = fun _ ↦ .eq := by
  funext i
  exact deltaCoord_self β i v

/-- Symmetry of $\Delta(\boldsymbol{v}, \boldsymbol{w})$ in its two vector arguments. -/
theorem deltaVec_symm (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    deltaVec β v w = deltaVec β w v := by
  funext i
  exact deltaCoord_symm β i v w

/-- Bitwise complementation leaves $\Delta(\boldsymbol{v}, \boldsymbol{w})$ unchanged. -/
@[simp]
theorem deltaVec_bitFlip (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    deltaVec β (bitFlip v) (bitFlip w) = deltaVec β v w := by
  funext i
  exact deltaCoord_bitFlip β i v w

/-- Palette type for the edge coloring $\psi_\beta$, pairing the three-level block-difference
tuple $c(\boldsymbol{v}, \boldsymbol{w})$ with the orientation vector
$\Delta(\boldsymbol{v}, \boldsymbol{w})$. -/
structure PsiColor (β : ℕ) where
  /-- Three-level symmetric block-difference tuple $c(\boldsymbol{v}, \boldsymbol{w})$. -/
  c : CColor β
  /-- Level-2 block orientation vector $\Delta(\boldsymbol{v}, \boldsymbol{w})$. -/
  delta : Fin β → Ordering

/-- Equivalence between `PsiColor β` and the product `CColor β × (Fin β → Ordering)`. -/
def psiColorEquiv (β : ℕ) : (CColor β × (Fin β → Ordering)) ≃ PsiColor β where
  toFun p := ⟨p.1, p.2⟩
  invFun q := (q.c, q.delta)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on the palette type `PsiColor β`. -/
noncomputable scoped instance instDecidableEqPsiColor (β : ℕ) : DecidableEq (PsiColor β) :=
  Classical.decEq (PsiColor β)

/-- Finite-type structure on the palette type `PsiColor β`. -/
scoped instance instFintypePsiColor (β : ℕ) : Fintype (PsiColor β) :=
  Fintype.ofEquiv (CColor β × (Fin β → Ordering)) (psiColorEquiv β)

/-- Color value $\psi_\beta(\boldsymbol{v}, \boldsymbol{w}) =
(c(\boldsymbol{v}, \boldsymbol{w}), \Delta(\boldsymbol{v}, \boldsymbol{w}))$. -/
def psiVal (β : ℕ) (v w : Fin (β ^ 3) → Bool) : PsiColor β :=
  ⟨cColor β v w, deltaVec β v w⟩

/-- Symmetry of $\psi_\beta(\boldsymbol{v}, \boldsymbol{w})$ in its two vector arguments. -/
theorem psiVal_symm (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    psiVal β v w = psiVal β w v := by
  simp only [psiVal, cColor_symm, deltaVec_symm]

/-- Bitwise complementation preserves color equalities under $\psi_\beta$. -/
theorem psiVal_bitFlip_eq_iff {β : ℕ} (v w v' w' : Fin (β ^ 3) → Bool) :
    psiVal β (bitFlip v) (bitFlip w) = psiVal β (bitFlip v') (bitFlip w') ↔
      psiVal β v w = psiVal β v' w' := by
  simp only [psiVal, PsiColor.mk.injEq, cColor_bitFlip_eq_iff, deltaVec_bitFlip]

/-- The edge coloring $\psi_\beta$ of $K_{2^{\beta^3}}$ (`Fin (β ^ 3) → Bool`). -/
def psi (β : ℕ) : SimpleGraph.TopEdgeLabeling (Fin (β ^ 3) → Bool) (PsiColor β) :=
  SimpleGraph.EdgeLabeling.mk (fun v w _ ↦ psiVal β v w) (fun v w _ ↦ psiVal_symm β w v)

@[simp]
theorem psi_get (β : ℕ) (v w : Fin (β ^ 3) → Bool)
    (h : (⊤ : SimpleGraph (Fin (β ^ 3) → Bool)).Adj v w) :
    (psi β).get v w h = psiVal β v w := by
  unfold psi
  exact SimpleGraph.EdgeLabeling.get_mk _ _ v w h

private lemma card_option_sym2_le {β m : ℕ} (hβ : 1 ≤ β) (hm : 1 ≤ m) :
    Fintype.card (Option (Fin β × Sym2 (Fin m → Bool))) ≤ β * 2 ^ (2 * m) := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Sym2.card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have h2m : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hdvd : 2 ∣ 2 ^ m * (2 ^ m + 1) := by
    refine dvd_mul_of_dvd_left ⟨2 ^ (m - 1), ?_⟩ _
    cases m with
    | zero => omega
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ']
  have hchoose : 2 * (2 ^ m + 1).choose 2 = 2 ^ (2 * m) + 2 ^ m := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (2 ^ m + 1),
      Nat.mul_div_cancel' hdvd, two_mul, pow_add]
    ring
  have hstep : 2 * (1 + β * (2 ^ m + 1).choose 2) ≤ 2 * (β * 2 ^ (2 * m)) := by
    calc
      2 * (1 + β * (2 ^ m + 1).choose 2) = 2 + β * (2 * (2 ^ m + 1).choose 2) := by ring
      _ = 2 + β * (2 ^ (2 * m) + 2 ^ m) := by rw [hchoose]
      _ = (2 + β * 2 ^ m) + β * 2 ^ (2 * m) := by ring
      _ ≤ (β * 2 ^ m + β * 2 ^ m) + β * 2 ^ (2 * m) := by
        have h2β : 2 ≤ β * 2 ^ m := by nlinarith
        omega
      _ = β * (2 ^ m * 2) + β * 2 ^ (2 * m) := by ring
      _ ≤ β * (2 ^ m * 2 ^ m) + β * 2 ^ (2 * m) := by
        gcongr
      _ = 2 * (β * 2 ^ (2 * m)) := by
        rw [← pow_add, ← two_mul]
        ring
  omega

private lemma le_two_pow_of_two_le {β : ℕ} (hβ : 2 ≤ β) : β ≤ 2 ^ β := by
  induction β, hβ using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    calc
      k + 1 ≤ 2 ^ k + 2 ^ k := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      _ = 2 ^ (k + 1) := by
        rw [pow_succ]
        ring

/-- Explicit palette-size upper bound for $\psi_\beta$ when `β ≥ 2`:
`Fintype.card (PsiColor β) ≤ 2 ^ (7 * β ^ 2 + 3 * β) * (β + 1) ^ (β ^ 2)`. -/
theorem card_psiColor_le {β : ℕ} (hβ : 2 ≤ β) :
    Fintype.card (PsiColor β) ≤ 2 ^ (7 * β ^ 2 + 3 * β) * (β + 1) ^ (β ^ 2) := by
  have hβ1 : 1 ≤ β := by omega
  have hβ2_pos : 1 ≤ β ^ 2 := Nat.one_le_pow 2 β hβ1
  have hcard : Fintype.card (PsiColor β) =
      (Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 2) → Bool)))) ^ (β ^ 0) *
      ((Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 1) → Bool)))) ^ (β ^ 1) *
        (Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 0) → Bool)))) ^ (β ^ 2)) *
      (Fintype.card Ordering) ^ β := by
    rw [(Fintype.card_congr (psiColorEquiv β)).symm]
    simp only [CColor, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hd2 : Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 2) → Bool))) ^ (β ^ 0) ≤
      β * 2 ^ (2 * β ^ 2) := by
    rw [pow_zero, pow_one]
    exact card_option_sym2_le hβ1 hβ2_pos
  have hd1 : Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 1) → Bool))) ^ (β ^ 1) ≤
      β ^ β * 2 ^ (2 * β ^ 2) := by
    rw [pow_one]
    calc
      Fintype.card (Option (Fin β × Sym2 (Fin β → Bool))) ^ β ≤
          (β * 2 ^ (2 * β)) ^ β :=
        Nat.pow_le_pow_left (card_option_sym2_le hβ1 hβ1) β
      _ = β ^ β * (2 ^ (2 * β)) ^ β := mul_pow _ _ _
      _ = β ^ β * 2 ^ (2 * β ^ 2) := by
        rw [← pow_mul]
        congr 2
        ring
  have hd0 : Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 0) → Bool))) ^ (β ^ 2) ≤
      2 ^ (2 * β ^ 2) * (β + 1) ^ (β ^ 2) := by
    have hbase : Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 0) → Bool))) ≤ 4 * (β + 1) := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Sym2.card,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      simp only [pow_zero, pow_one]
      have hc : (2 + 1).choose 2 = 3 := by decide
      rw [hc]
      omega
    calc
      Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 0) → Bool))) ^ (β ^ 2) ≤
          (4 * (β + 1)) ^ (β ^ 2) := Nat.pow_le_pow_left hbase _
      _ = (2 ^ 2) ^ (β ^ 2) * (β + 1) ^ (β ^ 2) := by
        rw [mul_pow]
        norm_num
      _ = 2 ^ (2 * β ^ 2) * (β + 1) ^ (β ^ 2) := by rw [← pow_mul]
  have hord : (Fintype.card Ordering) ^ β ≤ 2 ^ (2 * β) := by
    have ho : Fintype.card Ordering = 3 := rfl
    rw [ho]
    calc
      3 ^ β ≤ (2 ^ 2) ^ β := Nat.pow_le_pow_left (by decide) β
      _ = 2 ^ (2 * β) := by rw [← pow_mul]
  have hβpow : β * β ^ β ≤ 2 ^ (β ^ 2 + β) := by
    calc
      β * β ^ β = β ^ (β + 1) := (pow_succ' β β).symm
      _ ≤ (2 ^ β) ^ (β + 1) := Nat.pow_le_pow_left (le_two_pow_of_two_le hβ) (β + 1)
      _ = 2 ^ (β ^ 2 + β) := by
        rw [← pow_mul]
        congr 1
        ring
  rw [hcard]
  calc
    Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 2) → Bool))) ^ (β ^ 0) *
        (Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 1) → Bool))) ^ (β ^ 1) *
          Fintype.card (Option (Fin β × Sym2 (Fin (β ^ 0) → Bool))) ^ (β ^ 2)) *
        Fintype.card Ordering ^ β ≤
      (β * 2 ^ (2 * β ^ 2)) *
        ((β ^ β * 2 ^ (2 * β ^ 2)) * (2 ^ (2 * β ^ 2) * (β + 1) ^ (β ^ 2))) *
        2 ^ (2 * β) := by
      gcongr
    _ = (β * β ^ β) *
        (2 ^ (2 * β ^ 2) * 2 ^ (2 * β ^ 2) * 2 ^ (2 * β ^ 2) * 2 ^ (2 * β)) *
        (β + 1) ^ (β ^ 2) := by ring
    _ ≤ 2 ^ (β ^ 2 + β) *
        (2 ^ (2 * β ^ 2) * 2 ^ (2 * β ^ 2) * 2 ^ (2 * β ^ 2) * 2 ^ (2 * β)) *
        (β + 1) ^ (β ^ 2) := by gcongr
    _ = 2 ^ (7 * β ^ 2 + 3 * β) * (β + 1) ^ (β ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 2
      ring

end ColoringDef

/-! ### Level-2 and orientation projection API -/

section Level2API

/-- The `i`-th level-2 block `v_i^(2) : Fin (β ^ 2) → Bool` of `v : Fin (β ^ 3) → Bool`. -/
def blk2 (β : ℕ) (v : Fin (β ^ 3) → Bool) (i : Fin β) : Fin (β ^ 2) → Bool :=
  blockVec β 2 (by decide) v (i.cast (pow_one β).symm)

@[simp]
theorem bitFlip_blk2 (β : ℕ) (v : Fin (β ^ 3) → Bool) (i : Fin β) :
    blk2 β (bitFlip v) i = bitFlip (blk2 β v i) := by
  unfold blk2
  exact bitFlip_blockVec β 2 (by decide) v (i.cast (pow_one β).symm)

/-- Equality of all level-2 blocks implies equality of the full binary vector. -/
theorem eq_of_blk2_eq {β : ℕ} {v w : Fin (β ^ 3) → Bool}
    (h : ∀ i : Fin β, blk2 β v i = blk2 β w i) : v = w := by
  refine eq_of_blockVec_eq (d := 2) (by decide) fun i' ↦ ?_
  have h1 := h (i'.cast (pow_one β))
  simpa [blk2] using h1

/-- Equal $\psi_\beta$-colors imply equal $\eta_2$ values. -/
theorem psiVal_eq_eta2 {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (h : psiVal β a b = psiVal β c d) :
    eta β 2 a b = eta β 2 c d := by
  have hc : cColor β a b = cColor β c d := congrArg PsiColor.c h
  have h2 : xi β 2 (by decide) a b ⟨0, Nat.zero_lt_one⟩ =
      xi β 2 (by decide) c d ⟨0, Nat.zero_lt_one⟩ :=
    congrFun (Prod.mk.inj hc).1 ⟨0, Nat.zero_lt_one⟩
  simpa only [xi_two_apply_zero] using h2

/-- Equal $\psi_\beta$-colors imply equal $\eta_1$ values on every level-2 block index `i`. -/
theorem psiVal_eq_xi1_blk2 {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (h : psiVal β a b = psiVal β c d) (i : Fin β) :
    eta β 1 (blk2 β a i) (blk2 β b i) = eta β 1 (blk2 β c i) (blk2 β d i) := by
  have hc : cColor β a b = cColor β c d := congrArg PsiColor.c h
  have h1 : xi β 1 (by decide) a b (i.cast (pow_one β).symm) =
      xi β 1 (by decide) c d (i.cast (pow_one β).symm) :=
    congrFun (Prod.mk.inj (Prod.mk.inj hc).2).1 (i.cast (pow_one β).symm)
  simpa only [xi, blk2] using h1

/-- Equal $\psi_\beta$-colors imply equal orientation coordinates $\delta_i$ at every `i`. -/
theorem psiVal_eq_deltaCoord {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (h : psiVal β a b = psiVal β c d) (i : Fin β) :
    deltaCoord β i a b = deltaCoord β i c d :=
  congrFun (congrArg PsiColor.delta h) i

/-- Characterization of `eta β 2 v w = some (i, p)` in terms of `blk2`. -/
theorem eta2_eq_some_iff {β : ℕ} {v w : Fin (β ^ 3) → Bool} {i : Fin β}
    {p : Sym2 (Fin (β ^ 2) → Bool)} :
    eta β 2 v w = some (i, p) ↔
      (∀ j < i, blk2 β v j = blk2 β w j) ∧
      blk2 β v i ≠ blk2 β w i ∧
      p = s(blk2 β v i, blk2 β w i) :=
  eta_eq_some_iff

/-- Projection of the top-level $\xi_2$ entry of `psiVal β v w` to `eta β 2 v w`. -/
theorem psiVal_c_fst_zero (β : ℕ) (v w : Fin (β ^ 3) → Bool) :
    (psiVal β v w).c.1 ⟨0, Nat.zero_lt_one⟩ = eta β 2 v w :=
  xi_two_apply_zero β v w

/-- Distinct vertices `a ≠ b` have `eta β 2 a b = some (i, s(x, y))` at their first differing
level-2 block `i`. -/
theorem exists_eta2_some {β : ℕ} {a b : Fin (β ^ 3) → Bool} (hab : a ≠ b) :
    ∃ (i : Fin β) (x y : Fin (β ^ 2) → Bool),
      eta β 2 a b = some (i, s(x, y)) ∧
      (∀ j < i, blk2 β a j = blk2 β b j) ∧
      blk2 β a i ≠ blk2 β b i ∧
      s(blk2 β a i, blk2 β b i) = s(x, y) := by
  cases he : eta β 2 a b with
  | none =>
    rw [eta_eq_none_iff] at he
    exact absurd he hab
  | some p =>
    rcases p with ⟨i, q⟩
    rw [eta_eq_some_iff] at he
    rcases he with ⟨hprev, hne, rfl⟩
    exact ⟨i, blk2 β a i, blk2 β b i, rfl, hprev, hne, rfl⟩

/-- Unpack `eta β 2 a b = some (i, s(x, y))` into level-2 block agreement before `i`,
inequality at `i`, and unordered-pair equality at `i`. -/
theorem eta2_some_unpack {β : ℕ} {a b : Fin (β ^ 3) → Bool}
    {i : Fin β} {x y : Fin (β ^ 2) → Bool}
    (he : eta β 2 a b = some (i, s(x, y))) :
    (∀ j < i, blk2 β a j = blk2 β b j) ∧
      blk2 β a i ≠ blk2 β b i ∧
      s(blk2 β a i, blk2 β b i) = s(x, y) := by
  rw [eta_eq_some_iff] at he
  exact ⟨he.1, he.2.1, he.2.2.symm⟩

/-- If `eta β 2 a b = some (i, s(x, y))` and `blk2 β a k ≠ blk2 β b k`, then `i ≤ k`. -/
theorem eta2_idx_le_of_blk2_ne {β : ℕ} {a b : Fin (β ^ 3) → Bool}
    {i k : Fin β} {x y : Fin (β ^ 2) → Bool}
    (he : eta β 2 a b = some (i, s(x, y))) (hk : blk2 β a k ≠ blk2 β b k) :
    i ≤ k := by
  by_contra hlt
  push Not at hlt
  exact hk ((eta2_some_unpack he).1 k hlt)

/-- If `v` and `w` agree on all level-2 blocks `< i` and `blk2 β v i ≺ blk2 β w i`, then
`lexLt v w`. -/
theorem lexLt_of_blk2_first {β : ℕ} {v w : Fin (β ^ 3) → Bool} {i : Fin β}
    (hprev : ∀ j < i, blk2 β v j = blk2 β w j)
    (hb : lexLt (blk2 β v i) (blk2 β w i)) :
    lexLt v w := by
  have hne : blk2 β v i ≠ blk2 β w i := fun h ↦ lexLt_irrefl _ (h ▸ hb)
  unfold blk2 at hprev hb hne
  exact (lexLt_iff_blockVec i hprev hne).mpr hb

/-- Explicit formula for `deltaCoord` when `lexLt v w`. -/
theorem deltaCoord_of_lexLt {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) :
    deltaCoord β i v w =
      if lexLt (blk2 β v i) (blk2 β w i) then .lt
      else if blk2 β v i = blk2 β w i then .eq
      else .gt := by
  unfold blk2
  exact deltaCoord_of_lexLt_aux hvw

/-- When `lexLt v w` and `lexLt (blk2 β v i) (blk2 β w i)`, `deltaCoord β i v w = .lt`. -/
theorem deltaCoord_eq_lt_of_lexLt {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) (hb : lexLt (blk2 β v i) (blk2 β w i)) :
    deltaCoord β i v w = .lt := by
  rw [deltaCoord_of_lexLt hvw]
  simp [hb]

/-- When `lexLt v w` and `lexLt (blk2 β w i) (blk2 β v i)`, `deltaCoord β i v w = .gt`. -/
theorem deltaCoord_eq_gt_of_lexLt {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) (hb : lexLt (blk2 β w i) (blk2 β v i)) :
    deltaCoord β i v w = .gt := by
  have hnot1 : ¬ lexLt (blk2 β v i) (blk2 β w i) := lexLt_asymm hb
  have hnot2 : blk2 β v i ≠ blk2 β w i := fun h ↦ lexLt_irrefl _ (h ▸ hb)
  rw [deltaCoord_of_lexLt hvw]
  simp [hnot1, hnot2]

/-- `deltaCoord β i v w = .eq` if and only if `blk2 β v i = blk2 β w i`. -/
theorem deltaCoord_eq_eq_iff {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool} :
    deltaCoord β i v w = .eq ↔ blk2 β v i = blk2 β w i := by
  rcases lexLt_trichotomy v w with hlt | rfl | hgt
  · rw [deltaCoord_of_lexLt hlt]
    split_ifs with hb heq
    · simp only [false_iff]
      exact fun h ↦ lexLt_irrefl _ (h ▸ hb)
    · simp [heq]
    · simp [heq]
  · simp
  · rw [deltaCoord_symm β i v w, deltaCoord_of_lexLt hgt]
    split_ifs with hb heq
    · simp only [false_iff]
      exact fun h ↦ lexLt_irrefl _ (h ▸ hb)
    · simp [heq.symm]
    · simp [Ne.symm heq]

/-- When `lexLt v w`, `deltaCoord β i v w = .lt` if and only if
`lexLt (blk2 β v i) (blk2 β w i)`. -/
theorem deltaCoord_eq_lt_iff_of_lexLt {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) :
    deltaCoord β i v w = .lt ↔ lexLt (blk2 β v i) (blk2 β w i) := by
  rw [deltaCoord_of_lexLt hvw]
  split_ifs with hlt heq
  · simp [hlt]
  · simp [hlt]
  · simp [hlt]

/-- When `lexLt v w`, `deltaCoord β i v w = .gt` if and only if
`lexLt (blk2 β w i) (blk2 β v i)`. -/
theorem deltaCoord_eq_gt_iff_of_lexLt {β : ℕ} {i : Fin β} {v w : Fin (β ^ 3) → Bool}
    (hvw : lexLt v w) :
    deltaCoord β i v w = .gt ↔ lexLt (blk2 β w i) (blk2 β v i) := by
  rw [deltaCoord_of_lexLt hvw]
  rcases lexLt_trichotomy (blk2 β v i) (blk2 β w i) with hlt | heq | hgt
  · simp [hlt, lexLt_asymm hlt]
  · simp [heq, lexLt_irrefl]
  · have hnot1 : ¬ lexLt (blk2 β v i) (blk2 β w i) := lexLt_asymm hgt
    have hnot2 : blk2 β v i ≠ blk2 β w i := fun h ↦ lexLt_irrefl _ (h ▸ hgt)
    simp [hnot1, hnot2, hgt]

end Level2API

end Papers.arxiv_2306_14682
