module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06432.LiuCharacterization
public import Papers.arxiv_2303_06432.StarDoubleStarBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Double-Star Lower Bound Tree Theorem (`thm:TDk`)

Formalization of Algorithm 3 and Theorem 3.4 from Section 3
of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio number*
(`arXiv:2303.06432`):

1. **Double-star leaf indexing (`doubleStarLeaf`, `doubleStarLeafEquiv`)**: alternates leaves of
   `doubleStar k k` between the right star center `w₂ = .inr none` (0-based even `s`,
   representing 1-based odd `1, 3, …, 2k - 1`) and the left star center `w₁ = .inl none`
   (0-based odd `s`, representing 1-based even `2, 4, …, 2k`).
2. **Algorithm 3 ordering (`doubleStarTreeOrder`)**: places `w₁` at index `0`, `w₂` at index
   `2 * k * |V| + 1`, and at index `p * (2 * k) + s + 1` places copy `s` of `u (p + 1)`
   for `p < |V| - 1` and of `w₀ = u 0` for `p = |V| - 1`.
3. **Characterization preservation and radio number (`doubleStarTreeOrder_isLowerBoundOrder`,
   `doubleStarTree_isLowerBoundTree`, `radioNumber_doubleStarTree`)**: for `k ≥ 2`, if
   `T ∈ 𝒯_{lb}` with unique weight center `{w₀}`, then `doubleStarTree k T w₀ ∈ 𝒯_{lb}` and
   `rn(T_{D_k}) = 2 * k * (rn(T) + |V| * (diam(T_{D_k}) - diam(T) - 3) + diam(T)) +`
   `diam(T_{D_k})`.

## Main declarations

- `Papers.arxiv_2303_06432.doubleStarLeaf`,
  `Papers.arxiv_2303_06432.doubleStarLeafEquiv`
- `Papers.arxiv_2303_06432.doubleStarTreeOrder`,
  `Papers.arxiv_2303_06432.doubleStarTreeOrder_zero`,
  `Papers.arxiv_2303_06432.doubleStarTreeOrder_last`,
  `Papers.arxiv_2303_06432.doubleStarTreeOrder_apply_step`
- `Papers.arxiv_2303_06432.doubleStarTreeOrder_isLowerBoundOrder`,
  `Papers.arxiv_2303_06432.doubleStarTree_isLowerBoundTree`,
  `Papers.arxiv_2303_06432.radioNumber_doubleStarTree`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3:
  Algorithm 3 and Theorem 3.4; standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the `(l - m)` sign typo in condition `(b)`
(`NCETDM_Paper_DM-275.tex:323`, also `:352`) and the omitted final center-copy layer `x^s`
case (`p₂ = |V| - 1`, corresponding to index `0` of `T`) in Theorem 3.4's proof
(`NCETDM_Paper_DM-275.tex:351–352`), handled directly here via
`(doubleStarTree k T w₀).centroidDist (U i) + (doubleStarTree k T w₀).centroidDist (U j) + 1 =`
`(doubleStarTree k T w₀).dist (U i) (U j) + 3` and `j - i - 1 = 2 * k * m - 1 ≥ 3` (`k ≥ 2`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Double-Star Leaf Indexing and Distance Helpers -/

section DoubleStarLeaves

private theorem not_isLeaf_doubleStar_none {k : ℕ} (hk : 1 ≤ k) :
    ¬ (doubleStar k k).IsLeaf (.inl none) ∧ ¬ (doubleStar k k).IsLeaf (.inr none) := by
  rw [isLeaf_iff_degree_eq_one, isLeaf_iff_degree_eq_one,
    degree_doubleStar_inl_none, degree_doubleStar_inr_none]
  omega

private theorem doubleStar_dist_inl_none_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inl none) (.inl (some s)) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private theorem doubleStar_dist_inr_none_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inr none) (.inr (some s)) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private theorem doubleStar_dist_inl_none_inr_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inl none) (.inr (some s)) = 2 := by
  have hconn := (isTree_doubleStar k k).connected
  refine le_antisymm ((hconn.dist_triangle (v := .inr none)).trans (by
    rw [dist_eq_one_iff_adj.mpr (by simp), doubleStar_dist_inr_none_some])) ?_
  have := hconn.one_lt_dist_of_ne_of_not_adj (by simp)
    (by simp : ¬ (doubleStar k k).Adj (.inl none) (.inr (some s)))
  omega

private theorem doubleStar_dist_inr_none_inl_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inr none) (.inl (some s)) = 2 := by
  rw [← doubleStarCommIso_apply_inl k k none, ← doubleStarCommIso_apply_inr k k (some s),
    (doubleStarCommIso k k).dist_eq]
  exact doubleStar_dist_inl_none_inr_some k s

private theorem doubleStar_dist_inl_some_ne {k : ℕ} {s₁ s₂ : Fin k} (hne : s₁ ≠ s₂) :
    (doubleStar k k).dist (.inl (some s₁)) (.inl (some s₂)) = 2 := by
  have hconn := (isTree_doubleStar k k).connected
  apply le_antisymm
  · have h1 : (doubleStar k k).dist (.inl (some s₁)) (.inl none) = 1 := by
      rw [SimpleGraph.dist_comm]; exact doubleStar_dist_inl_none_some k s₁
    exact (hconn.dist_triangle (v := .inl none)).trans (by rw [h1, doubleStar_dist_inl_none_some])
  · have := hconn.one_lt_dist_of_ne_of_not_adj (by simp [hne])
      (by simp : ¬ (doubleStar k k).Adj (.inl (some s₁)) (.inl (some s₂)))
    omega

private theorem doubleStar_dist_inr_some_ne {k : ℕ} {s₁ s₂ : Fin k} (hne : s₁ ≠ s₂) :
    (doubleStar k k).dist (.inr (some s₁)) (.inr (some s₂)) = 2 := by
  rw [← doubleStarCommIso_apply_inl k k (some s₁), ← doubleStarCommIso_apply_inl k k (some s₂),
    (doubleStarCommIso k k).dist_eq]
  exact doubleStar_dist_inl_some_ne hne

/-- Alternating leaf indexing of `doubleStar k k`:
- even `s : Fin (2 * k)` (`s.1 % 2 = 0`) gives right leaf `.inr (some ⟨s.1 / 2, _⟩)` at `w₂`;
- odd `s : Fin (2 * k)` (`s.1 % 2 = 1`) gives left leaf `.inl (some ⟨s.1 / 2, _⟩)` at `w₁`. -/
def doubleStarLeaf {k : ℕ} (s : Fin (2 * k)) : (doubleStar k k).leafSet :=
  if _h : s.1 % 2 = 0 then
    ⟨.inr (some ⟨s.1 / 2, by have := s.isLt; omega⟩), isLeaf_doubleStar_inr_some k k _⟩
  else
    ⟨.inl (some ⟨s.1 / 2, by have := s.isLt; omega⟩), isLeaf_doubleStar_inl_some k k _⟩

/-- On even indices `s.1 % 2 = 0`, `doubleStarLeaf` yields `.inr (some ⟨s.1 / 2, _⟩)`. -/
theorem doubleStarLeaf_val_even {k : ℕ} {s : Fin (2 * k)} (hs : s.1 % 2 = 0) :
    (doubleStarLeaf s).1 = .inr (some ⟨s.1 / 2, by have := s.isLt; omega⟩) := by
  simp [doubleStarLeaf, hs]

/-- On odd indices `s.1 % 2 = 1`, `doubleStarLeaf` yields `.inl (some ⟨s.1 / 2, _⟩)`. -/
theorem doubleStarLeaf_val_odd {k : ℕ} {s : Fin (2 * k)} (hs : s.1 % 2 = 1) :
    (doubleStarLeaf s).1 = .inl (some ⟨s.1 / 2, by have := s.isLt; omega⟩) := by
  simp [doubleStarLeaf, hs]

/-- Bijection between `Fin (2 * k)` and `(doubleStar k k).leafSet` for `1 ≤ k`. -/
def doubleStarLeafEquiv {k : ℕ} (hk : 1 ≤ k) : Fin (2 * k) ≃ (doubleStar k k).leafSet where
  toFun := doubleStarLeaf
  invFun l := match hl : l.1 with
    | .inl none => absurd (hl ▸ l.2) (not_isLeaf_doubleStar_none hk).1
    | .inr none => absurd (hl ▸ l.2) (not_isLeaf_doubleStar_none hk).2
    | .inr (some j) => ⟨2 * j.1, by have := j.isLt; omega⟩
    | .inl (some i) => ⟨2 * i.1 + 1, by have := i.isLt; omega⟩
  left_inv s := by
    by_cases hs : s.1 % 2 = 0
    · have hval := doubleStarLeaf_val_even hs
      dsimp only; split
      · simp_all
      · simp_all
      · rename_i j heq
        have hj := (congrArg Fin.val (Option.some.inj (Sum.inr.inj (hval.symm.trans heq)))).symm
        dsimp at hj; exact Fin.ext (by dsimp; omega)
      · rename_i i heq; exfalso; have := hval.symm.trans heq; simp at this
    · have hs1 : s.1 % 2 = 1 := by omega
      have hval := doubleStarLeaf_val_odd hs1
      dsimp only; split
      · simp_all
      · simp_all
      · rename_i j heq; exfalso; have := hval.symm.trans heq; simp at this
      · rename_i i heq
        have hi := (congrArg Fin.val (Option.some.inj (Sum.inl.inj (hval.symm.trans heq)))).symm
        dsimp at hi; exact Fin.ext (by dsimp; omega)
  right_inv l := by
    apply Subtype.ext
    rcases l with ⟨(_ | i) | (_ | j), hl⟩ <;> dsimp only
    · exact absurd hl (not_isLeaf_doubleStar_none hk).1
    · rw [doubleStarLeaf_val_odd (by omega : (2 * i.1 + 1) % 2 = 1)]
      congr 2; exact Fin.ext (by dsimp; omega)
    · exact absurd hl (not_isLeaf_doubleStar_none hk).2
    · rw [doubleStarLeaf_val_even (by omega : (2 * j.1) % 2 = 0)]
      congr 2; exact Fin.ext (by dsimp; omega)

@[simp] theorem doubleStarLeafEquiv_apply {k : ℕ} (hk : 1 ≤ k) (s : Fin (2 * k)) :
    doubleStarLeafEquiv hk s = doubleStarLeaf s := by rfl

private theorem doubleStarLeaf_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (doubleStarLeaf (k := k)) :=
  (doubleStarLeafEquiv hk).injective

end DoubleStarLeaves

/-! ### 2. Algorithm 3 Ordering for `doubleStarTree` -/

section Algorithm3

private def cyclicShiftEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun p := if h : p.1 + 1 < n then ⟨p.1 + 1, h⟩ else ⟨0, hn⟩
  invFun q := if h : q.1 = 0 then ⟨n - 1, Nat.sub_lt hn one_pos⟩ else ⟨q.1 - 1, by omega⟩
  left_inv p := by
    dsimp only; by_cases h1 : p.1 + 1 < n
    · rw [dite_eq_left h1, dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp)
    · rw [dite_eq_right h1, dite_eq_left rfl]; exact Fin.ext (by have := p.isLt; dsimp; omega)
  right_inv q := by
    dsimp only; by_cases h1 : q.1 = 0
    · rw [dite_eq_left h1, dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right h1, dite_eq_left (by have := q.isLt; dsimp; omega)]
      exact Fin.ext (by dsimp; omega)

private def cyclicValueEquiv {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀) :
    Fin (Fintype.card V) ≃ V where
  toFun p := if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀
  invFun v := (cyclicShiftEquiv (Fintype.card_pos_iff.mpr ⟨w₀⟩)).symm (u.symm v)
  left_inv p := by
    have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
    dsimp only; by_cases h1 : p.1 + 1 < Fintype.card V
    · rw [dite_eq_left h1, Equiv.symm_apply_apply]
      have hs : cyclicShiftEquiv h0 p = ⟨p.1 + 1, h1⟩ := by
        change (if h : p.1 + 1 < Fintype.card V then (⟨p.1 + 1, h⟩ : Fin _) else ⟨0, h0⟩) = _
        rw [dite_eq_left h1]
      rw [← hs, Equiv.symm_apply_apply]
    · rw [dite_eq_right h1, u.symm_apply_eq.mpr hu0.symm]
      have hs : cyclicShiftEquiv h0 p = ⟨0, h0⟩ := by
        change (if h : p.1 + 1 < Fintype.card V then (⟨p.1 + 1, h⟩ : Fin _) else ⟨0, h0⟩) = _
        rw [dite_eq_right h1]
      rw [← hs, Equiv.symm_apply_apply]
  right_inv v := by
    have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
    have hu_symm : u.symm w₀ = ⟨0, h0⟩ := u.symm_apply_eq.mpr hu0.symm
    let q := (cyclicShiftEquiv h0).symm (u.symm v)
    have hshift : cyclicShiftEquiv h0 q = u.symm v := Equiv.apply_symm_apply _ _
    dsimp only; change (if h : q.1 + 1 < Fintype.card V then u ⟨q.1 + 1, h⟩ else w₀) = v
    by_cases h1 : q.1 + 1 < Fintype.card V
    · rw [dite_eq_left h1]
      have hs : cyclicShiftEquiv h0 q = ⟨q.1 + 1, h1⟩ := by
        change (if h : q.1 + 1 < Fintype.card V then (⟨q.1 + 1, h⟩ : Fin _) else ⟨0, h0⟩) = _
        rw [dite_eq_left h1]
      rw [← hs, hshift, Equiv.apply_symm_apply]
    · rw [dite_eq_right h1]
      have hs : cyclicShiftEquiv h0 q = ⟨0, h0⟩ := by
        change (if h : q.1 + 1 < Fintype.card V then (⟨q.1 + 1, h⟩ : Fin _) else ⟨0, h0⟩) = _
        rw [dite_eq_right h1]
      rw [hs, ← hu_symm] at hshift
      exact u.symm.injective hshift

private def doubleStarNonLeafSplitEquiv {k : ℕ} (hk : 1 ≤ k) {α : Type*} :
    Option (Option α) ≃
      {x : Option (Fin k) ⊕ Option (Fin k) // ¬ (doubleStar k k).IsLeaf x} ⊕ α where
  toFun
    | none => .inl ⟨.inl none, (not_isLeaf_doubleStar_none hk).1⟩
    | some none => .inl ⟨.inr none, (not_isLeaf_doubleStar_none hk).2⟩
    | some (some a) => .inr a
  invFun
    | .inl ⟨.inl none, _⟩ => none
    | .inl ⟨.inl (some s), h⟩ => absurd (isLeaf_doubleStar_inl_some k k s) h
    | .inl ⟨.inr none, _⟩ => some none
    | .inl ⟨.inr (some s), h⟩ => absurd (isLeaf_doubleStar_inr_some k k s) h
    | .inr a => some (some a)
  left_inv
    | none => rfl | some none => rfl | some (some _) => rfl
  right_inv
    | .inl ⟨.inl none, _⟩ => rfl
    | .inl ⟨.inl (some s), h⟩ => absurd (isLeaf_doubleStar_inl_some k k s) h
    | .inl ⟨.inr none, _⟩ => rfl
    | .inl ⟨.inr (some s), h⟩ => absurd (isLeaf_doubleStar_inr_some k k s) h
    | .inr _ => rfl

private theorem card_doubleStarTree_eq {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V] (w₀ : V) :
    Fintype.card (LeafAttachVert (doubleStar k k) w₀) =
      (Fintype.card V * (2 * k) + 1) + 1 := by
  rw [card_doubleStarTree hk w₀]; ring

/-- Alternating double-star leaf-attachment linear ordering of
`LeafAttachVert (doubleStar k k) w₀` induced by a base ordering `u` of `V` with `u 0 = w₀`. -/
noncomputable def doubleStarTreeOrder {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (w₀ : V) (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀) :
    Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀)) ≃
      LeafAttachVert (doubleStar k k) w₀ :=
  (finCongr (card_doubleStarTree_eq hk w₀)).trans
    ((finSuccEquiv (Fintype.card V * (2 * k) + 1)).trans
      ((Equiv.optionCongr (finSuccEquivLast (n := Fintype.card V * (2 * k)))).trans
        ((Equiv.optionCongr (Equiv.optionCongr finProdFinEquiv.symm)).trans
          ((Equiv.optionCongr (Equiv.optionCongr
            ((Equiv.prodCongr (cyclicValueEquiv w₀ u hu0) (doubleStarLeafEquiv hk)).trans
              (Equiv.prodComm V (doubleStar k k).leafSet)))).trans
            ((doubleStarNonLeafSplitEquiv hk).trans
              (leafAttachVertSplitEquiv (doubleStar k k) w₀).symm)))))

/-- At index `0`, `doubleStarTreeOrder` yields the left weight center `.inl (.inl none)`. -/
theorem doubleStarTreeOrder_zero {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (w₀ : V) (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    (h0 : 0 < Fintype.card (LeafAttachVert (doubleStar k k) w₀)) :
    doubleStarTreeOrder hk w₀ u hu0 ⟨0, h0⟩ = .inl (.inl none) := by
  simp only [doubleStarTreeOrder, Equiv.trans_apply]
  have hcast : finCongr (card_doubleStarTree_eq hk w₀) ⟨0, h0⟩ =
      (0 : Fin ((Fintype.card V * (2 * k) + 1) + 1)) := Fin.ext rfl
  rw [hcast, finSuccEquiv_zero]
  simp only [Equiv.optionCongr_apply, Option.map_none]
  change (leafAttachVertSplitEquiv (doubleStar k k) w₀).symm
    (.inl ⟨.inl none, (not_isLeaf_doubleStar_none hk).1⟩) = _
  rw [leafAttachVertSplitEquiv_symm_inl]

/-- At the last index `2 * k * Fintype.card V + 1`, `doubleStarTreeOrder` yields the right
weight center `.inl (.inr none)`. -/
theorem doubleStarTreeOrder_last {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (w₀ : V) (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    (hlast : 2 * k * Fintype.card V + 1 <
      Fintype.card (LeafAttachVert (doubleStar k k) w₀)) :
    doubleStarTreeOrder hk w₀ u hu0 ⟨2 * k * Fintype.card V + 1, hlast⟩ =
      .inl (.inr none) := by
  simp only [doubleStarTreeOrder, Equiv.trans_apply]
  have hcast : finCongr (card_doubleStarTree_eq hk w₀)
      ⟨2 * k * Fintype.card V + 1, hlast⟩ =
      Fin.last (Fintype.card V * (2 * k) + 1) := Fin.ext (by dsimp; ring)
  rw [hcast, finSuccEquiv_last]
  simp only [Equiv.optionCongr_apply, Option.map_some, Option.map_none, finSuccEquivLast_last]
  change (leafAttachVertSplitEquiv (doubleStar k k) w₀).symm
    (.inl ⟨.inr none, (not_isLeaf_doubleStar_none hk).2⟩) = _
  rw [leafAttachVertSplitEquiv_symm_inl]

/-- At interior index `p.1 * (2 * k) + s.1 + 1`, `doubleStarTreeOrder` yields copy `s` of
`u ⟨p.1 + 1, _⟩` when `p.1 + 1 < Fintype.card V` and copy `s` of `w₀` when `p.1 + 1 = |V|`. -/
theorem doubleStarTreeOrder_apply_step {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (w₀ : V) (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    (p : Fin (Fintype.card V)) (s : Fin (2 * k))
    (ht : p.1 * (2 * k) + s.1 + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀)) :
    doubleStarTreeOrder hk w₀ u hu0 ⟨p.1 * (2 * k) + s.1 + 1, ht⟩ =
      leafAttachEmbed (doubleStarLeaf s)
        (if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀) := by
  simp only [doubleStarTreeOrder, Equiv.trans_apply]
  let idx := finProdFinEquiv (p, s)
  have hcast : finCongr (card_doubleStarTree_eq hk w₀)
      ⟨p.1 * (2 * k) + s.1 + 1, ht⟩ =
      (Fin.castSucc idx).succ := Fin.ext (by dsimp [idx, finProdFinEquiv]; ring)
  rw [hcast, finSuccEquiv_succ]
  simp only [Equiv.optionCongr_apply, Option.map_some, finSuccEquivLast_castSucc,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply]
  rw [show finProdFinEquiv.symm idx = (p, s) from Equiv.symm_apply_apply _ _]
  simp only [Prod.map_apply, Prod.swap_prod_mk, doubleStarLeafEquiv_apply]
  change (leafAttachVertSplitEquiv (doubleStar k k) w₀).symm
    (.inr (doubleStarLeaf s, cyclicValueEquiv w₀ u hu0 p)) = _
  rw [leafAttachVertSplitEquiv_symm_inr]
  rfl

private theorem exists_doubleStar_step_of_pos_lt {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (w₀ : V) {r : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀))}
    (hr1 : 0 < r.1) (hr2 : r.1 ≤ 2 * k * Fintype.card V) :
    ∃ (p : Fin (Fintype.card V)) (s : Fin (2 * k)), r.1 = p.1 * (2 * k) + s.1 + 1 := by
  have hk0 : 0 < 2 * k := by omega
  have hsub : r.1 - 1 < 2 * k * Fintype.card V := by omega
  refine ⟨⟨(r.1 - 1) / (2 * k), Nat.div_lt_of_lt_mul hsub⟩,
    ⟨(r.1 - 1) % (2 * k), Nat.mod_lt _ hk0⟩, ?_⟩
  dsimp only
  have hmod := Nat.div_add_mod (r.1 - 1) (2 * k)
  rw [mul_comm] at hmod
  omega

end Algorithm3

/-! ### 3. Lower-Bound Order Verification (`thm:TDk`) -/

section LowerBoundOrder

private theorem two_mul_centroidDist_le_diam_doubleStarTree {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {w₀ : V} (hw : T.weightCenterSet = {w₀}) {u : Fin (Fintype.card V) ≃ V}
    (hu : IsLowerBoundOrder T u) (x : LeafAttachVert (doubleStar k k) w₀) :
    2 * (doubleStarTree k T w₀).centroidDist x ≤ (doubleStarTree k T w₀).diam := by
  have hdiam := diam_add_three_le_doubleStarTree hk hT w₀
  have h2L := IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one hT hw hu
  rcases x with ((_ | s) | (_ | s)) | ⟨l, v⟩
  · rw [centroidDist_doubleStarTree_root_left hk hT w₀]; omega
  · have heq : (LeafAttachVert.inl (.inl (some s)) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed ⟨.inl (some s), isLeaf_doubleStar_inl_some k k s⟩ w₀ := by
      rw [leafAttachEmbed_root]
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]; have := h2L w₀; omega
  · rw [centroidDist_doubleStarTree_root_right hk hT w₀]; omega
  · have heq : (LeafAttachVert.inl (.inr (some s)) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed ⟨.inr (some s), isLeaf_doubleStar_inr_some k k s⟩ w₀ := by
      rw [leafAttachEmbed_root]
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]; have := h2L w₀; omega
  · have heq : (LeafAttachVert.inr (l, v) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed l v.1 := (leafAttachEmbed_of_ne l v.2).symm
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]; have := h2L v.1; omega

private theorem two_mul_centroidDist_add_one_le_diam_doubleStarTree {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V}
    (hw : T.weightCenterSet = {w₀}) (x : LeafAttachVert (doubleStar k k) w₀) :
    2 * (doubleStarTree k T w₀).centroidDist x + 1 ≤ (doubleStarTree k T w₀).diam := by
  have h3 := three_le_diam_doubleStarTree hk hT w₀
  rcases x with ((_ | s) | (_ | s)) | ⟨l, v⟩
  · rw [centroidDist_doubleStarTree_root_left hk hT w₀]; omega
  · have heq : (LeafAttachVert.inl (.inl (some s)) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed ⟨.inl (some s), isLeaf_doubleStar_inl_some k k s⟩ w₀ := by
      rw [leafAttachEmbed_root]
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]
    have := two_mul_centroidDist_add_three_le_diam_doubleStarTree hk hT hw w₀; omega
  · rw [centroidDist_doubleStarTree_root_right hk hT w₀]; omega
  · have heq : (LeafAttachVert.inl (.inr (some s)) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed ⟨.inr (some s), isLeaf_doubleStar_inr_some k k s⟩ w₀ := by
      rw [leafAttachEmbed_root]
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]
    have := two_mul_centroidDist_add_three_le_diam_doubleStarTree hk hT hw w₀; omega
  · have heq : (LeafAttachVert.inr (l, v) : LeafAttachVert (doubleStar k k) w₀) =
        leafAttachEmbed l v.1 := (leafAttachEmbed_of_ne l v.2).symm
    rw [heq, centroidDist_doubleStarTree_embed hk hT hw]
    have := two_mul_centroidDist_add_three_le_diam_doubleStarTree hk hT hw v.1; omega

private theorem sum_Ico_add_succ (g : ℕ → ℕ) {l m : ℕ} (hlm : l < m) :
    (∑ t ∈ Finset.Ico l m, (g t + g (t + 1))) =
      g l + g m + 2 * ∑ t ∈ Finset.Ico (l + 1) m, g t := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hlm' : l = m
    · subst hlm'; simp [Nat.Ico_succ_singleton]
    · have hlt : l < m := by omega
      have ih' := ih hlt
      rw [Finset.sum_Ico_succ_top (Nat.le_of_lt hlt),
        Finset.sum_Ico_succ_top (by omega : l + 1 ≤ m)]
      omega

private theorem sum_Ico_centroidDist {W : Type*} [Fintype W] (G : SimpleGraph W)
    (U : Fin (Fintype.card W) ≃ W) {l m : Fin (Fintype.card W)} (hlm : l < m) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card W then
        G.centroidDist (U ⟨t, by omega⟩) + G.centroidDist (U ⟨t + 1, h⟩) else 0)) =
      G.centroidDist (U l) + G.centroidDist (U m) +
        2 * ∑ t ∈ Finset.Ico (l.1 + 1) m.1,
          (if h : t < Fintype.card W then G.centroidDist (U ⟨t, h⟩) else 0) := by
  let g : ℕ → ℕ := fun t ↦ if h : t < Fintype.card W then G.centroidDist (U ⟨t, h⟩) else 0
  have hsum :
      (∑ t ∈ Finset.Ico l.1 m.1,
        (if h : t + 1 < Fintype.card W then
          G.centroidDist (U ⟨t, by omega⟩) + G.centroidDist (U ⟨t + 1, h⟩) else 0)) =
      ∑ t ∈ Finset.Ico l.1 m.1, (g t + g (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have htN : t < Fintype.card W := lt_trans ht.2 m.isLt
    have ht1N : t + 1 < Fintype.card W := Nat.lt_of_le_of_lt ht.2 m.isLt
    rw [dite_eq_left ht1N]; simp only [g, dite_eq_left htN, dite_eq_left ht1N]
  have hgl : g l.1 = G.centroidDist (U l) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd l.isLt h
  have hgm : g m.1 = G.centroidDist (U m) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd m.isLt h
  rw [hsum, sum_Ico_add_succ g hlm, hgl, hgm]

private theorem sum_subset_two_mul_centroidDist_add_one {W : Type*} [Fintype W]
    (G : SimpleGraph W) (U : Fin (Fintype.card W) ≃ W)
    (hbound : ∀ x : W, 2 * G.centroidDist x + 1 ≤ G.diam)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < Fintype.card W) :
    2 * (∑ t ∈ S, (if h : t < Fintype.card W then G.centroidDist (U ⟨t, h⟩) else 0)) + S.card ≤
      S.card * G.diam := by
  rw [Finset.mul_sum]
  calc
    (∑ t ∈ S, 2 * (if h : t < Fintype.card W then G.centroidDist (U ⟨t, h⟩) else 0)) + S.card
        = ∑ t ∈ S,
            (2 * (if h : t < Fintype.card W then G.centroidDist (U ⟨t, h⟩) else 0) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ _t ∈ S, G.diam := Finset.sum_le_sum fun t ht ↦ by
          rw [dite_eq_left (hS t ht)]; exact hbound (U ⟨t, hS t ht⟩)
    _ = S.card * G.diam := by rw [Finset.sum_const, smul_eq_mul]

private theorem lowerBoundOrderDist_opposite {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V}
    {U : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀)) ≃
      LeafAttachVert (doubleStar k k) w₀}
    (hbound : ∀ x : LeafAttachVert (doubleStar k k) w₀,
      2 * (doubleStarTree k T w₀).centroidDist x ≤ (doubleStarTree k T w₀).diam)
    {l m : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀))} (hlm : l < m)
    (hdist : (doubleStarTree k T w₀).dist (U l) (U m) =
      (doubleStarTree k T w₀).centroidDist (U l) +
        (doubleStarTree k T w₀).centroidDist (U m) + 1) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
        (doubleStarTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (doubleStarTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((doubleStarTree k T w₀).diam + 1) ≤
      (doubleStarTree k T w₀).dist (U l) (U m) +
        (m.1 - l.1) * ((doubleStarTree k T w₀).diam + centerParity (doubleStarTree k T w₀)) := by
  have hmid :
      2 * ∑ t ∈ Finset.Ico (l.1 + 1) m.1,
        (if h : t < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
          (doubleStarTree k T w₀).centroidDist (U ⟨t, h⟩) else 0) ≤
      (m.1 - (l.1 + 1)) * (doubleStarTree k T w₀).diam := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.Ico (l.1 + 1) m.1, 2 *
          (if h : t < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
            (doubleStarTree k T w₀).centroidDist (U ⟨t, h⟩) else 0)
          ≤ ∑ _t ∈ Finset.Ico (l.1 + 1) m.1, (doubleStarTree k T w₀).diam :=
            Finset.sum_le_sum fun t ht ↦ by
              have htN : t < Fintype.card (LeafAttachVert (doubleStar k k) w₀) :=
                lt_trans (Finset.mem_Ico.mp ht).2 m.isLt
              rw [dite_eq_left htN]; exact hbound (U ⟨t, htN⟩)
      _ = (m.1 - (l.1 + 1)) * (doubleStarTree k T w₀).diam := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hmul : (m.1 - (l.1 + 1)) * (doubleStarTree k T w₀).diam + (doubleStarTree k T w₀).diam =
      (m.1 - l.1) * (doubleStarTree k T w₀).diam := by
    have : m.1 - l.1 = (m.1 - (l.1 + 1)) + 1 := by have : l.1 < m.1 := hlm; omega
    rw [this, add_mul, one_mul]
  rw [sum_Ico_centroidDist (doubleStarTree k T w₀) U hlm, centerParity_doubleStarTree hk hT w₀,
    add_zero, hdist]
  omega

private theorem lowerBoundOrderDist_diff_branch {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V}
    {U : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀)) ≃
      LeafAttachVert (doubleStar k k) w₀}
    (hbound : ∀ x : LeafAttachVert (doubleStar k k) w₀,
      2 * (doubleStarTree k T w₀).centroidDist x + 1 ≤ (doubleStarTree k T w₀).diam)
    {l m : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀))} (hlm : l < m)
    (hgap : 2 ≤ m.1 - l.1)
    (hdist : (doubleStarTree k T w₀).dist (U l) (U m) =
      (doubleStarTree k T w₀).centroidDist (U l) + (doubleStarTree k T w₀).centroidDist (U m)) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
        (doubleStarTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (doubleStarTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((doubleStarTree k T w₀).diam + 1) ≤
      (doubleStarTree k T w₀).dist (U l) (U m) +
        (m.1 - l.1) * ((doubleStarTree k T w₀).diam + centerParity (doubleStarTree k T w₀)) := by
  have hmid := sum_subset_two_mul_centroidDist_add_one (doubleStarTree k T w₀) U hbound
    (Finset.Ico (l.1 + 1) m.1) fun t ht ↦ lt_trans (Finset.mem_Ico.mp ht).2 m.isLt
  rw [Nat.card_Ico] at hmid
  have hmul : (m.1 - (l.1 + 1)) * (doubleStarTree k T w₀).diam + (doubleStarTree k T w₀).diam =
      (m.1 - l.1) * (doubleStarTree k T w₀).diam := by
    have : m.1 - l.1 = (m.1 - (l.1 + 1)) + 1 := by omega
    rw [this, add_mul, one_mul]
  rw [sum_Ico_centroidDist (doubleStarTree k T w₀) U hlm, centerParity_doubleStarTree hk hT w₀,
    add_zero, hdist]
  omega

private theorem lowerBoundOrderDist_same_branch_end {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V}
    {U : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀)) ≃
      LeafAttachVert (doubleStar k k) w₀}
    (hU_step : ∀ (p : Fin (Fintype.card V)) (s : Fin (2 * k))
      (ht : p.1 * (2 * k) + s.1 + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀)),
      U ⟨p.1 * (2 * k) + s.1 + 1, ht⟩ = leafAttachEmbed (doubleStarLeaf s)
        (if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀))
    (hbound : ∀ x : LeafAttachVert (doubleStar k k) w₀,
      2 * (doubleStarTree k T w₀).centroidDist x + 1 ≤ (doubleStarTree k T w₀).diam)
    {p₁ p₂ : Fin (Fintype.card V)} (hp : p₁ < p₂) (hp₂ : ¬ p₂.1 + 1 < Fintype.card V)
    (s : Fin (2 * k))
    {l m : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀))}
    (hl_val : l.1 = p₁.1 * (2 * k) + s.1 + 1)
    (hm_val : m.1 = p₂.1 * (2 * k) + s.1 + 1) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
        (doubleStarTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (doubleStarTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((doubleStarTree k T w₀).diam + 1) ≤
      (doubleStarTree k T w₀).dist (U l) (U m) +
        (m.1 - l.1) * ((doubleStarTree k T w₀).diam + centerParity (doubleStarTree k T w₀)) := by
  have hk1 : 1 ≤ k := by omega
  have hp_lt : p₁.1 < p₂.1 := hp
  have hp₁ : p₁.1 + 1 < Fintype.card V := by have := p₂.isLt; omega
  have hml_eq : m.1 - l.1 = (p₂.1 - p₁.1) * (2 * k) := by
    have : p₂.1 * (2 * k) - p₁.1 * (2 * k) = (p₂.1 - p₁.1) * (2 * k) :=
      (Nat.sub_mul p₂.1 p₁.1 (2 * k)).symm
    omega
  have hpd : 1 ≤ p₂.1 - p₁.1 := by omega
  have h4 : 4 ≤ m.1 - l.1 := by rw [hml_eq]; nlinarith
  have hlm : l < m := Fin.mk_lt_mk.mpr (by omega)
  have hUl : U l = leafAttachEmbed (doubleStarLeaf s) (u ⟨p₁.1 + 1, hp₁⟩) := by
    rw [show l = ⟨p₁.1 * (2 * k) + s.1 + 1, by omega⟩ from Fin.ext hl_val,
      hU_step p₁ s _, dite_eq_left hp₁]
  have hUm : U m = leafAttachEmbed (doubleStarLeaf s) w₀ := by
    rw [show m = ⟨p₂.1 * (2 * k) + s.1 + 1, by omega⟩ from Fin.ext hm_val,
      hU_step p₂ s _, dite_eq_right hp₂]
  have hdist : (doubleStarTree k T w₀).dist (U l) (U m) = T.dist (u ⟨p₁.1 + 1, hp₁⟩) w₀ := by
    rw [hUl, hUm, leafAttach_dist_same (isTree_doubleStar k k).connected hT.connected]
  have hLl : (doubleStarTree k T w₀).centroidDist (U l) = T.dist (u ⟨p₁.1 + 1, hp₁⟩) w₀ + 1 := by
    rw [hUl, centroidDist_doubleStarTree_embed hk1 hT hw,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
  have hLm : (doubleStarTree k T w₀).centroidDist (U m) = 1 := by
    rw [hUm, centroidDist_doubleStarTree_embed hk1 hT hw,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw, SimpleGraph.dist_self]
  have hmid := sum_subset_two_mul_centroidDist_add_one (doubleStarTree k T w₀) U hbound
    (Finset.Ico (l.1 + 1) m.1) fun t ht ↦ lt_trans (Finset.mem_Ico.mp ht).2 m.isLt
  rw [Nat.card_Ico] at hmid
  have hmul : (m.1 - (l.1 + 1)) * (doubleStarTree k T w₀).diam + (doubleStarTree k T w₀).diam =
      (m.1 - l.1) * (doubleStarTree k T w₀).diam := by
    have : m.1 - l.1 = (m.1 - (l.1 + 1)) + 1 := by omega
    rw [this, add_mul, one_mul]
  rw [sum_Ico_centroidDist (doubleStarTree k T w₀) U hlm, centerParity_doubleStarTree hk1 hT w₀,
    add_zero, hdist, hLl, hLm]
  omega

private theorem lowerBoundOrderDist_same_branch_lt {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u)
    {U : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀)) ≃
      LeafAttachVert (doubleStar k k) w₀}
    (hU_step : ∀ (p : Fin (Fintype.card V)) (s : Fin (2 * k))
      (ht : p.1 * (2 * k) + s.1 + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀)),
      U ⟨p.1 * (2 * k) + s.1 + 1, ht⟩ = leafAttachEmbed (doubleStarLeaf s)
        (if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀))
    (hbound : ∀ x : LeafAttachVert (doubleStar k k) w₀,
      2 * (doubleStarTree k T w₀).centroidDist x + 1 ≤ (doubleStarTree k T w₀).diam)
    {p₁ p₂ : Fin (Fintype.card V)} (hp : p₁ < p₂) (hp₂ : p₂.1 + 1 < Fintype.card V)
    (s : Fin (2 * k))
    {l m : Fin (Fintype.card (LeafAttachVert (doubleStar k k) w₀))}
    (hl_val : l.1 = p₁.1 * (2 * k) + s.1 + 1)
    (hm_val : m.1 = p₂.1 * (2 * k) + s.1 + 1) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (doubleStar k k) w₀) then
        (doubleStarTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (doubleStarTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((doubleStarTree k T w₀).diam + 1) ≤
      (doubleStarTree k T w₀).dist (U l) (U m) +
        (m.1 - l.1) * ((doubleStarTree k T w₀).diam + centerParity (doubleStarTree k T w₀)) := by
  have hk1 : 1 ≤ k := by omega
  have hp_lt : p₁.1 < p₂.1 := hp
  have hp₁ : p₁.1 + 1 < Fintype.card V := by omega
  let rdiff := p₂.1 - p₁.1
  have hrd_pos : 1 ≤ rdiff := by omega
  have hml_eq : m.1 - l.1 = rdiff * (2 * k) := by
    have : p₂.1 * (2 * k) - p₁.1 * (2 * k) = (p₂.1 - p₁.1) * (2 * k) :=
      (Nat.sub_mul p₂.1 p₁.1 (2 * k)).symm
    dsimp [rdiff]; omega
  have h4 : 4 ≤ m.1 - l.1 := by rw [hml_eq]; nlinarith
  have hlm : l < m := Fin.mk_lt_mk.mpr (by omega)
  have hUl : U l = leafAttachEmbed (doubleStarLeaf s) (u ⟨p₁.1 + 1, hp₁⟩) := by
    rw [show l = ⟨p₁.1 * (2 * k) + s.1 + 1, by omega⟩ from Fin.ext hl_val,
      hU_step p₁ s _, dite_eq_left hp₁]
  have hUm : U m = leafAttachEmbed (doubleStarLeaf s) (u ⟨p₂.1 + 1, hp₂⟩) := by
    rw [show m = ⟨p₂.1 * (2 * k) + s.1 + 1, by omega⟩ from Fin.ext hm_val,
      hU_step p₂ s _, dite_eq_left hp₂]
  have hdist : (doubleStarTree k T w₀).dist (U l) (U m) =
      T.dist (u ⟨p₁.1 + 1, hp₁⟩) (u ⟨p₂.1 + 1, hp₂⟩) := by
    rw [hUl, hUm, leafAttach_dist_same (isTree_doubleStar k k).connected hT.connected]
  have hLl :
      (doubleStarTree k T w₀).centroidDist (U l) = T.centroidDist (u ⟨p₁.1 + 1, hp₁⟩) + 1 := by
    rw [hUl, centroidDist_doubleStarTree_embed hk1 hT hw]
  have hLm :
      (doubleStarTree k T w₀).centroidDist (U m) = T.centroidDist (u ⟨p₂.1 + 1, hp₂⟩) + 1 := by
    rw [hUm, centroidDist_doubleStarTree_embed hk1 hT hw]
  let φ : ℕ → ℕ := fun q ↦ (p₁.1 + q) * (2 * k) + s.1 + 1
  let matched : Finset ℕ := (Finset.Ico 1 rdiff).image φ
  let unmatched : Finset ℕ := Finset.Ico (l.1 + 1) m.1 \ matched
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hq ↦ by
    dsimp [φ] at hq
    have hmul := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * k) (by omega :
      (p₁.1 + q₁) * (2 * k) = (p₁.1 + q₂) * (2 * k))
    omega
  have hsub : matched ⊆ Finset.Ico (l.1 + 1) m.1 := by
    rintro r hr; rw [Finset.mem_image] at hr; rcases hr with ⟨q, hq, rfl⟩
    rw [Finset.mem_Ico] at hq ⊢
    have h1 : (p₁.1 + 1) * (2 * k) ≤ (p₁.1 + q) * (2 * k) :=
      Nat.mul_le_mul_right (2 * k) (by omega)
    have h2 : (p₁.1 + q + 1) * (2 * k) ≤ p₂.1 * (2 * k) := Nat.mul_le_mul_right (2 * k) (by omega)
    have hp1k : (p₁.1 + 1) * (2 * k) = p₁.1 * (2 * k) + 2 * k := by ring
    have hq1k : (p₁.1 + q + 1) * (2 * k) = (p₁.1 + q) * (2 * k) + 2 * k := by ring
    dsimp [φ]; omega
  have hcard_matched : matched.card = rdiff - 1 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Nat.card_Ico]
  have hcard_sum : matched.card + unmatched.card = m.1 - (l.1 + 1) := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub, Nat.card_Ico]
  have hcard_unmatched : rdiff + unmatched.card = m.1 - l.1 := by omega
  have hunmatched_ge3 : 3 ≤ unmatched.card := by
    have : 4 * rdiff ≤ rdiff * (2 * k) := by nlinarith
    omega
  let N := Fintype.card (LeafAttachVert (doubleStar k k) w₀)
  let g : ℕ → ℕ :=
    fun t ↦ if h : t < N then (doubleStarTree k T w₀).centroidDist (U ⟨t, h⟩) else 0
  have hsum_part : ∑ t ∈ Finset.Ico (l.1 + 1) m.1, g t =
      (∑ t ∈ matched, g t) + ∑ t ∈ unmatched, g t := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hmatched_eq : ∑ t ∈ matched, g t =
      (∑ q ∈ Finset.Ico (p₁.1 + 2) (p₂.1 + 1),
        (if h : q < Fintype.card V then T.centroidDist (u ⟨q, h⟩) else 0)) + (rdiff - 1) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hφ_inj h)]
    have hbij : ∑ q ∈ Finset.Ico 1 rdiff, g (φ q) =
        ∑ q ∈ Finset.Ico (p₁.1 + 2) (p₂.1 + 1),
          ((if h : q < Fintype.card V then T.centroidDist (u ⟨q, h⟩) else 0) + 1) := by
      refine Finset.sum_bij (fun q _ ↦ p₁.1 + q + 1) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Ico] at hq ⊢; omega
      · intro q₁ _ q₂ _ h; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r - p₁.1 - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q hq; rw [Finset.mem_Ico] at hq
        have hlt_pq : p₁.1 + q < Fintype.card V := by omega
        have hlt_pq1 : p₁.1 + q + 1 < Fintype.card V := by omega
        have hφN : φ q < N := lt_trans (Finset.mem_Ico.mp (hsub (Finset.mem_image_of_mem φ
          (Finset.mem_Ico.mpr hq)))).2 m.isLt
        have hUφ : U ⟨φ q, hφN⟩ =
            leafAttachEmbed (doubleStarLeaf s) (u ⟨p₁.1 + q + 1, hlt_pq1⟩) := by
          rw [hU_step ⟨p₁.1 + q, hlt_pq⟩ s hφN, dite_eq_left hlt_pq1]
        simp only [g, dite_eq_left hφN, dite_eq_left hlt_pq1]
        rw [hUφ, centroidDist_doubleStarTree_embed hk1 hT hw]
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    congr 1; omega
  have hT_bound :
      T.centroidDist (u ⟨p₁.1 + 1, hp₁⟩) + T.centroidDist (u ⟨p₂.1 + 1, hp₂⟩) +
        2 * (∑ q ∈ Finset.Ico (p₁.1 + 2) (p₂.1 + 1),
          (if h : q < Fintype.card V then T.centroidDist (u ⟨q, h⟩) else 0)) + (T.diam + 1) ≤
      T.dist (u ⟨p₁.1 + 1, hp₁⟩) (u ⟨p₂.1 + 1, hp₂⟩) + rdiff * (T.diam + 1) := by
    have hstepT := (isLowerBoundOrderDist_def T u).mp ((isLowerBoundOrder_def T u).mp hu).2
      ⟨p₁.1 + 1, hp₁⟩ ⟨p₂.1 + 1, hp₂⟩ (Fin.mk_lt_mk.mpr (by omega))
    rw [sum_Ico_centroidDist T u (Fin.mk_lt_mk.mpr (by omega)),
      centerParity_eq_one_of_weightCenterSet_eq_singleton hw] at hstepT
    have hsub_eq : (p₂.1 + 1) - (p₁.1 + 1) = rdiff := by omega
    change _ ≤ _ at hstepT
    rwa [hsub_eq] at hstepT
  have hunm_bound : 2 * (∑ t ∈ unmatched, g t) + unmatched.card ≤
      unmatched.card * (doubleStarTree k T w₀).diam :=
    sum_subset_two_mul_centroidDist_add_one (doubleStarTree k T w₀) U hbound
      unmatched fun t ht ↦ lt_trans (Finset.mem_Ico.mp (Finset.sdiff_subset ht)).2 m.isLt
  have hdiam_gap : T.diam + 3 ≤ (doubleStarTree k T w₀).diam :=
    diam_add_three_le_doubleStarTree hk1 hT w₀
  have hm_succ : (rdiff - 1) + 1 = rdiff := Nat.sub_add_cancel hrd_pos
  have hm_le : (rdiff - 1) * (T.diam + 3) ≤ (rdiff - 1) * (doubleStarTree k T w₀).diam :=
    Nat.mul_le_mul_left (rdiff - 1) hdiam_gap
  have hmul_split1 : rdiff * (T.diam + 3) = (rdiff - 1) * (T.diam + 3) + (T.diam + 3) := by
    conv_lhs => rw [← hm_succ, add_mul, one_mul]
  have hmul_split2 : rdiff * (doubleStarTree k T w₀).diam =
      (rdiff - 1) * (doubleStarTree k T w₀).diam + (doubleStarTree k T w₀).diam := by
    conv_lhs => rw [← hm_succ, add_mul, one_mul]
  have hmul_split3 : rdiff * (T.diam + 3) = rdiff * (T.diam + 1) + 2 * rdiff := by ring
  have hmul_mc : (m.1 - l.1) * (doubleStarTree k T w₀).diam =
      rdiff * (doubleStarTree k T w₀).diam + unmatched.card * (doubleStarTree k T w₀).diam := by
    rw [← hcard_unmatched, add_mul]
  rw [sum_Ico_centroidDist (doubleStarTree k T w₀) U hlm, centerParity_doubleStarTree hk1 hT w₀,
    add_zero, hdist, hLl, hLm]
  change (T.centroidDist (u ⟨p₁.1 + 1, hp₁⟩) + 1) +
        (T.centroidDist (u ⟨p₂.1 + 1, hp₂⟩) + 1) +
      2 * ∑ t ∈ Finset.Ico (l.1 + 1) m.1, g t + ((doubleStarTree k T w₀).diam + 1) ≤
    T.dist (u ⟨p₁.1 + 1, hp₁⟩) (u ⟨p₂.1 + 1, hp₂⟩) + (m.1 - l.1) * (doubleStarTree k T w₀).diam
  rw [hsum_part, hmatched_eq]
  omega

/-- The alternating double-star ordering `doubleStarTreeOrder` is a valid lower-bound ordering
(`IsLowerBoundOrder`) for `doubleStarTree k T w₀` when `2 ≤ k` and
`T.weightCenterSet = {w₀}`. -/
theorem doubleStarTreeOrder_isLowerBoundOrder {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hT : T.IsTree) (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    IsLowerBoundOrder (doubleStarTree k T w₀)
      (doubleStarTreeOrder (by omega : 1 ≤ k) w₀ u
        (((isLowerBoundOrderEndpoints_def T u).mp
          ((isLowerBoundOrder_def T u).mp hu).1).2.1 w₀ hw).1) := by
  have hk1 : 1 ≤ k := by omega
  let hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀ :=
    (((isLowerBoundOrderEndpoints_def T u).mp ((isLowerBoundOrder_def T u).mp hu).1).2.1 w₀ hw).1
  let U := doubleStarTreeOrder hk1 w₀ u hu0
  have h0_ds : 0 < Fintype.card (LeafAttachVert (doubleStar k k) w₀) :=
    Fintype.card_pos_iff.mpr ⟨.inl (.inl none)⟩
  have hW_ds :
      (doubleStarTree k T w₀).weightCenterSet = {.inl (.inl none), .inl (.inr none)} :=
    weightCenterSet_doubleStarTree hk1 hT w₀
  have hcard_ds : Fintype.card (LeafAttachVert (doubleStar k k) w₀) =
      2 * k * Fintype.card V + 2 := by rw [card_doubleStarTree hk1 w₀]; ring
  have hlast_lt : 2 * k * Fintype.card V + 1 <
      Fintype.card (LeafAttachVert (doubleStar k k) w₀) := by omega
  have hU0 : U ⟨0, h0_ds⟩ = .inl (.inl none) := doubleStarTreeOrder_zero hk1 w₀ u hu0 h0_ds
  have hUlast : U ⟨Fintype.card (LeafAttachVert (doubleStar k k) w₀) - 1,
      Nat.sub_lt h0_ds one_pos⟩ = .inl (.inr none) := by
    have hfin : (⟨Fintype.card (LeafAttachVert (doubleStar k k) w₀) - 1,
        Nat.sub_lt h0_ds one_pos⟩ : Fin _) = ⟨2 * k * Fintype.card V + 1, hlast_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]; exact doubleStarTreeOrder_last hk1 w₀ u hu0 hlast_lt
  refine (isLowerBoundOrder_def _ _).mpr
    ⟨(isLowerBoundOrderEndpoints_def _ _).mpr ⟨h0_ds, ?_, ?_⟩,
      (isLowerBoundOrderDist_def _ _).mpr ?_⟩
  · intro w hW_sing; exfalso
    have h1 : (.inl (.inl none) : LeafAttachVert (doubleStar k k) w₀) ∈
        (doubleStarTree k T w₀).weightCenterSet := by rw [hW_ds]; simp
    have h2 : (.inl (.inr none) : LeafAttachVert (doubleStar k k) w₀) ∈
        (doubleStarTree k T w₀).weightCenterSet := by rw [hW_ds]; simp
    rw [hW_sing, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) (by simp)
  · intro w₁ w₂ _ hW_pair; rw [hU0, hUlast, ← hW_ds, hW_pair]
  · have hbound_opp := two_mul_centroidDist_le_diam_doubleStarTree hk1 hT hw hu
    have hbound := two_mul_centroidDist_add_one_le_diam_doubleStarTree hk1 hT hw
    have hconn := (isTree_doubleStar k k).connected
    have hc := hT.connected
    have hd_s : ∀ (s : Fin (2 * k)) (v : V),
        (s.1 % 2 = 0 →
          (doubleStarTree k T w₀).dist (.inl (.inl none))
              (leafAttachEmbed (doubleStarLeaf s) v) =
            (doubleStarTree k T w₀).centroidDist (.inl (.inl none)) +
              (doubleStarTree k T w₀).centroidDist (leafAttachEmbed (doubleStarLeaf s) v) + 1 ∧
          (doubleStarTree k T w₀).dist (leafAttachEmbed (doubleStarLeaf s) v)
              (.inl (.inr none)) =
            (doubleStarTree k T w₀).centroidDist (leafAttachEmbed (doubleStarLeaf s) v) +
              (doubleStarTree k T w₀).centroidDist (.inl (.inr none))) ∧
        (s.1 % 2 = 1 →
          (doubleStarTree k T w₀).dist (.inl (.inl none))
              (leafAttachEmbed (doubleStarLeaf s) v) =
            (doubleStarTree k T w₀).centroidDist (.inl (.inl none)) +
              (doubleStarTree k T w₀).centroidDist (leafAttachEmbed (doubleStarLeaf s) v) ∧
          (doubleStarTree k T w₀).dist (leafAttachEmbed (doubleStarLeaf s) v)
              (.inl (.inr none)) =
            (doubleStarTree k T w₀).centroidDist (leafAttachEmbed (doubleStarLeaf s) v) +
              (doubleStarTree k T w₀).centroidDist (.inl (.inr none)) + 1) := fun s v ↦ by
      rw [centroidDist_doubleStarTree_root_left hk1 hT w₀,
        centroidDist_doubleStarTree_root_right hk1 hT w₀,
        centroidDist_doubleStarTree_embed hk1 hT hw,
        centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
      refine ⟨fun hs0 ↦ ?_, fun hs1 ↦ ?_⟩
      · rw [leafAttach_dist_base_copy hconn hc (.inl none),
          SimpleGraph.dist_comm (u := leafAttachEmbed _ v),
          leafAttach_dist_base_copy hconn hc (.inr none), doubleStarLeaf_val_even hs0,
          doubleStar_dist_inl_none_inr_some, doubleStar_dist_inr_none_some]; omega
      · rw [leafAttach_dist_base_copy hconn hc (.inl none),
          SimpleGraph.dist_comm (u := leafAttachEmbed _ v),
          leafAttach_dist_base_copy hconn hc (.inr none), doubleStarLeaf_val_odd hs1,
          doubleStar_dist_inl_none_some, doubleStar_dist_inr_none_inl_some]; omega
    intro i j hij
    have hij_val : i.1 < j.1 := hij
    have hj_lt : j.1 ≤ 2 * k * Fintype.card V + 1 := by have := j.isLt; omega
    by_cases hi0 : i.1 = 0
    · have hUi : U i = .inl (.inl none) := by rw [show i = ⟨0, h0_ds⟩ from Fin.ext hi0, hU0]
      by_cases hj_last : j.1 = 2 * k * Fintype.card V + 1
      · have hUj : U j = .inl (.inr none) := by
          rw [show j = ⟨2 * k * Fintype.card V + 1, hlast_lt⟩ from Fin.ext hj_last]
          exact doubleStarTreeOrder_last hk1 w₀ u hu0 hlast_lt
        refine lowerBoundOrderDist_opposite hk1 hT hbound_opp hij ?_
        rw [hUi, hUj, centroidDist_doubleStarTree_root_left hk1 hT w₀,
          centroidDist_doubleStarTree_root_right hk1 hT w₀, leafAttach_dist_base hconn hc]
        exact dist_eq_one_iff_adj.mpr (by simp)
      · obtain ⟨p₂, s₂, hj_val⟩ := exists_doubleStar_step_of_pos_lt hk1 w₀
          (by omega : 0 < j.1) (by omega : j.1 ≤ 2 * k * Fintype.card V)
        let v₂ := if h : p₂.1 + 1 < Fintype.card V then u ⟨p₂.1 + 1, h⟩ else w₀
        have hUj : U j = leafAttachEmbed (doubleStarLeaf s₂) v₂ := by
          rw [show j = ⟨p₂.1 * (2 * k) + s₂.1 + 1, by omega⟩ from Fin.ext hj_val]
          exact doubleStarTreeOrder_apply_step hk1 w₀ u hu0 p₂ s₂ _
        by_cases hs₂ : s₂.1 % 2 = 0
        · refine lowerBoundOrderDist_opposite hk1 hT hbound_opp hij ?_
          rw [hUi, hUj]; exact (hd_s s₂ v₂).1 hs₂ |>.1
        · have hs₂1 : s₂.1 % 2 = 1 := by omega
          refine lowerBoundOrderDist_diff_branch hk1 hT hbound hij (by omega : 2 ≤ j.1 - i.1) ?_
          rw [hUi, hUj]; exact (hd_s s₂ v₂).2 hs₂1 |>.1
    · obtain ⟨p₁, s₁, hi_val⟩ := exists_doubleStar_step_of_pos_lt hk1 w₀
          (by omega : 0 < i.1) (by omega : i.1 ≤ 2 * k * Fintype.card V)
      let v₁ := if h : p₁.1 + 1 < Fintype.card V then u ⟨p₁.1 + 1, h⟩ else w₀
      have hUi : U i = leafAttachEmbed (doubleStarLeaf s₁) v₁ := by
        rw [show i = ⟨p₁.1 * (2 * k) + s₁.1 + 1, by omega⟩ from Fin.ext hi_val]
        exact doubleStarTreeOrder_apply_step hk1 w₀ u hu0 p₁ s₁ _
      by_cases hj_last : j.1 = 2 * k * Fintype.card V + 1
      · have hUj : U j = .inl (.inr none) := by
          rw [show j = ⟨2 * k * Fintype.card V + 1, hlast_lt⟩ from Fin.ext hj_last]
          exact doubleStarTreeOrder_last hk1 w₀ u hu0 hlast_lt
        by_cases hs₁ : s₁.1 % 2 = 0
        · have hs₁_le : s₁.1 ≤ 2 * k - 2 := by have := s₁.isLt; omega
          have h1 : (p₁.1 + 1) * (2 * k) ≤ Fintype.card V * (2 * k) :=
            Nat.mul_le_mul_right (2 * k) p₁.isLt
          have h2 : (p₁.1 + 1) * (2 * k) = p₁.1 * (2 * k) + 2 * k := by ring
          have h3 : Fintype.card V * (2 * k) = 2 * k * Fintype.card V := by ring
          refine lowerBoundOrderDist_diff_branch hk1 hT hbound hij (by omega : 2 ≤ j.1 - i.1) ?_
          rw [hUi, hUj]; exact (hd_s s₁ v₁).1 hs₁ |>.2
        · have hs₁1 : s₁.1 % 2 = 1 := by omega
          refine lowerBoundOrderDist_opposite hk1 hT hbound_opp hij ?_
          rw [hUi, hUj]; exact (hd_s s₁ v₁).2 hs₁1 |>.2
      · obtain ⟨p₂, s₂, hj_val⟩ := exists_doubleStar_step_of_pos_lt hk1 w₀
            (by omega : 0 < j.1) (by omega : j.1 ≤ 2 * k * Fintype.card V)
        let v₂ := if h : p₂.1 + 1 < Fintype.card V then u ⟨p₂.1 + 1, h⟩ else w₀
        have hUj : U j = leafAttachEmbed (doubleStarLeaf s₂) v₂ := by
          rw [show j = ⟨p₂.1 * (2 * k) + s₂.1 + 1, by omega⟩ from Fin.ext hj_val]
          exact doubleStarTreeOrder_apply_step hk1 w₀ u hu0 p₂ s₂ _
        by_cases hpar : s₁.1 % 2 = s₂.1 % 2
        · by_cases hs_eq : s₁ = s₂
          · subst hs_eq
            have hp_lt : p₁ < p₂ := by
              change p₁.1 < p₂.1; by_contra hle; rw [not_lt] at hle
              have : p₂.1 * (2 * k) ≤ p₁.1 * (2 * k) := Nat.mul_le_mul_right (2 * k) hle
              omega
            by_cases hp₂ : p₂.1 + 1 < Fintype.card V
            · exact lowerBoundOrderDist_same_branch_lt hk hT hw hu
                (doubleStarTreeOrder_apply_step hk1 w₀ u hu0) hbound hp_lt hp₂ s₁ hi_val hj_val
            · exact lowerBoundOrderDist_same_branch_end hk hT hw
                (doubleStarTreeOrder_apply_step hk1 w₀ u hu0) hbound hp_lt hp₂ s₁ hi_val hj_val
          · have hne_l : doubleStarLeaf s₁ ≠ doubleStarLeaf s₂ :=
              (doubleStarLeaf_injective hk1).ne hs_eq
            have hdist : (doubleStarTree k T w₀).dist (U i) (U j) =
                (doubleStarTree k T w₀).centroidDist (U i) +
                  (doubleStarTree k T w₀).centroidDist (U j) := by
              rw [hUi, hUj, leafAttach_dist_diff hconn hc hne_l,
                centroidDist_doubleStarTree_embed hk1 hT hw,
                centroidDist_doubleStarTree_embed hk1 hT hw,
                centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw,
                centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
              have hd2 : (doubleStar k k).dist (doubleStarLeaf s₁).1
                  (doubleStarLeaf s₂).1 = 2 := by
                have hs_div : s₁.1 / 2 ≠ s₂.1 / 2 := fun h ↦ hs_eq (Fin.ext (by omega))
                by_cases h0 : s₁.1 % 2 = 0
                · rw [doubleStarLeaf_val_even h0, doubleStarLeaf_val_even (by omega)]
                  exact doubleStar_dist_inr_some_ne (Fin.ne_of_val_ne hs_div)
                · rw [doubleStarLeaf_val_odd (by omega), doubleStarLeaf_val_odd (by omega)]
                  exact doubleStar_dist_inl_some_ne (Fin.ne_of_val_ne hs_div)
              omega
            have hgap : 2 ≤ j.1 - i.1 := by
              have hs_ne_val : s₁.1 ≠ s₂.1 := Fin.val_ne_of_ne hs_eq
              by_cases hp_eq : p₁.1 = p₂.1
              · rw [hi_val, hj_val, hp_eq] at hij_val ⊢; omega
              · have hp_lt : p₁.1 < p₂.1 := by
                  by_contra hle; rw [not_lt] at hle
                  have hlt2 : p₂.1 + 1 ≤ p₁.1 := by omega
                  have : (p₂.1 + 1) * (2 * k) ≤ p₁.1 * (2 * k) :=
                    Nat.mul_le_mul_right (2 * k) hlt2
                  have h2 : (p₂.1 + 1) * (2 * k) = p₂.1 * (2 * k) + 2 * k := by ring
                  have := s₁.isLt; have := s₂.isLt; omega
                have hmul : (p₁.1 + 1) * (2 * k) ≤ p₂.1 * (2 * k) :=
                  Nat.mul_le_mul_right (2 * k) hp_lt
                have hmul2 : (p₁.1 + 1) * (2 * k) = p₁.1 * (2 * k) + 2 * k := by ring
                have := s₁.isLt; have := s₂.isLt; omega
            exact lowerBoundOrderDist_diff_branch hk1 hT hbound hij hgap hdist
        · have hne_l : doubleStarLeaf s₁ ≠ doubleStarLeaf s₂ :=
            (doubleStarLeaf_injective hk1).ne (fun h ↦ hpar (by rw [h]))
          refine lowerBoundOrderDist_opposite hk1 hT hbound_opp hij ?_
          rw [hUi, hUj, leafAttach_dist_diff hconn hc hne_l,
            centroidDist_doubleStarTree_embed hk1 hT hw,
            centroidDist_doubleStarTree_embed hk1 hT hw,
            centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw,
            centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
          have hd3 : (doubleStar k k).dist (doubleStarLeaf s₁).1
              (doubleStarLeaf s₂).1 = 3 := by
            by_cases h0 : s₁.1 % 2 = 0
            · rw [doubleStarLeaf_val_even h0, doubleStarLeaf_val_odd (by omega),
                SimpleGraph.dist_comm]
              exact doubleStar_dist_inl_inr k _ _
            · rw [doubleStarLeaf_val_odd (by omega), doubleStarLeaf_val_even (by omega)]
              exact doubleStar_dist_inl_inr k _ _
          omega

end LowerBoundOrder

/-! ### 4. Theorem 3.4 (`thm:TDk` and `rn:TDk`) -/

section DoubleStarTheorem

/-- Double-star leaf-attachment preserves lower-bound trees (`doubleStarTree k T w₀ ∈ 𝒯_{lb}`
whenever `2 ≤ k`, `T ∈ 𝒯_{lb}`, and `T.weightCenterSet = {w₀}`). -/
theorem doubleStarTree_isLowerBoundTree {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hlb : IsLowerBoundTree T)
    (hw : T.weightCenterSet = {w₀}) :
    IsLowerBoundTree (doubleStarTree k T w₀) := by
  obtain ⟨hT, hrn⟩ := (isLowerBoundTree_def T).mp hlb
  have : Nontrivial V := hlb.nontrivial
  obtain ⟨u, hu⟩ := (IsTree.radioNumber_eq_treeRadioLowerBound_iff hT).mp hrn
  have hlb_ds := doubleStarTreeOrder_isLowerBoundOrder hk hT hw hu
  have hT_ds : (doubleStarTree k T w₀).IsTree := doubleStarTree_isTree hT w₀
  exact (isLowerBoundTree_def _).mpr
    ⟨hT_ds, (IsTree.isRadioLabeling_of_lowerBoundOrder hT_ds hlb_ds).2.2⟩

/-- Radio-number recursion for `doubleStarTree k T w₀` when `2 ≤ k`, `T ∈ 𝒯_{lb}`, and
`T.weightCenterSet = {w₀}`: `rn(T_{D_k}) = 2 * k * (rn(T) + |V| *`
`(diam(T_{D_k}) - diam(T) - 3) + diam(T)) + diam(T_{D_k})`. -/
theorem radioNumber_doubleStarTree {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hlb : IsLowerBoundTree T)
    (hw : T.weightCenterSet = {w₀}) :
    (doubleStarTree k T w₀).radioNumber (doubleStarTree k T w₀).diam =
      2 * k * (T.radioNumber T.diam +
        Fintype.card V * ((doubleStarTree k T w₀).diam - T.diam - 3) + T.diam) +
        (doubleStarTree k T w₀).diam := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hT, hrn⟩ := (isLowerBoundTree_def T).mp hlb
  have hds := doubleStarTree_isLowerBoundTree hk hlb hw
  let n₀ := Fintype.card V
  let d₀ := T.diam
  let d := (doubleStarTree k T w₀).diam
  let δ := d - d₀ - 3
  have h0V : 0 < n₀ := Fintype.card_pos_iff.mpr ⟨w₀⟩
  have hle_T : 2 * T.totalCentroidDist ≤ (n₀ - 1) * (d₀ + 1) :=
    two_mul_totalCentroidDist_le_of_singleton_lowerBound hT hw hrn
  have hT_eq : T.radioNumber T.diam + 2 * T.totalCentroidDist = (n₀ - 1) * (d₀ + 1) + 1 := by
    have hlb_T := hrn
    rw [treeRadioLowerBound_def,
      centerParity_eq_one_of_weightCenterSet_eq_singleton hw] at hlb_T
    change T.radioNumber T.diam =
        (n₀ - 1) * (d₀ + 1) + 1 - 2 * T.totalCentroidDist at hlb_T
    omega
  have hdiam_le : d₀ + 3 ≤ d := diam_add_three_le_doubleStarTree hk1 hT w₀
  have htot_ds :
      (doubleStarTree k T w₀).totalCentroidDist = 2 * k * (T.totalCentroidDist + n₀) :=
    totalCentroidDist_doubleStarTree hk1 hT hw
  have hcard_ds := card_doubleStarTree hk1 w₀
  have hcp_ds := centerParity_doubleStarTree hk1 hT w₀
  have hd_eq : d = δ + d₀ + 3 := by dsimp [δ]; omega
  have hn_succ : n₀ = (n₀ - 1) + 1 := by omega
  have h2L_ds : 2 * (doubleStarTree k T w₀).totalCentroidDist ≤ (2 * k * n₀ + 1) * d := by
    have hbound1 : (n₀ - 1) * (d₀ + 1) + 2 * n₀ ≤ n₀ * (d₀ + 3) := by
      conv_rhs => rw [hn_succ]
      ring_nf; omega
    have hbound2 : n₀ * (d₀ + 3) ≤ n₀ * d := Nat.mul_le_mul_left n₀ hdiam_le
    have hbound3 : 2 * k * n₀ * d ≤ (2 * k * n₀ + 1) * d := by rw [add_mul, one_mul]; omega
    calc 2 * (doubleStarTree k T w₀).totalCentroidDist
        = 2 * k * (2 * T.totalCentroidDist + 2 * n₀) := by rw [htot_ds]; ring
      _ ≤ 2 * k * ((n₀ - 1) * (d₀ + 1) + 2 * n₀) := Nat.mul_le_mul_left (2 * k) (by omega)
      _ ≤ 2 * k * (n₀ * (d₀ + 3)) := Nat.mul_le_mul_left (2 * k) hbound1
      _ ≤ 2 * k * (n₀ * d) := Nat.mul_le_mul_left (2 * k) hbound2
      _ = 2 * k * n₀ * d := by ring
      _ ≤ (2 * k * n₀ + 1) * d := hbound3
  have hds_eq :
      (doubleStarTree k T w₀).radioNumber (doubleStarTree k T w₀).diam +
        2 * (doubleStarTree k T w₀).totalCentroidDist = (2 * k * n₀ + 1) * d := by
    have hlb_ds := ((isLowerBoundTree_def _).mp hds).2
    rw [treeRadioLowerBound_def, hcard_ds, hcp_ds, add_zero, add_zero] at hlb_ds
    change (doubleStarTree k T w₀).radioNumber (doubleStarTree k T w₀).diam =
        (2 * (k * n₀ + 1) - 1) * d - 2 * (doubleStarTree k T w₀).totalCentroidDist at hlb_ds
    have hcoeff : 2 * (k * n₀ + 1) - 1 = 2 * k * n₀ + 1 := by
      have : 2 * (k * n₀ + 1) = 2 * k * n₀ + 2 := by ring
      omega
    rw [hcoeff] at hlb_ds
    omega
  have hkey_rhs :
      2 * k * (T.radioNumber T.diam + n₀ * δ + d₀) + d +
        2 * (doubleStarTree k T w₀).totalCentroidDist = (2 * k * n₀ + 1) * d := by
    have hinner :
        T.radioNumber T.diam + 2 * T.totalCentroidDist + n₀ * δ + 2 * n₀ + d₀ = n₀ * d := by
      rw [hT_eq, hd_eq]
      have hmul_d : n₀ * (δ + d₀ + 3) = (n₀ - 1) * (δ + d₀ + 3) + (δ + d₀ + 3) := by
        conv_lhs => rw [hn_succ, add_mul, one_mul]
      have hmul_δ : n₀ * δ = (n₀ - 1) * δ + δ := by
        conv_lhs => rw [hn_succ, add_mul, one_mul]
      have h2n : 2 * n₀ = 2 * (n₀ - 1) + 2 := by omega
      rw [hmul_d, hmul_δ, h2n]; ring
    calc
      2 * k * (T.radioNumber T.diam + n₀ * δ + d₀) + d +
          2 * (doubleStarTree k T w₀).totalCentroidDist
          = 2 * k * (T.radioNumber T.diam + 2 * T.totalCentroidDist +
              n₀ * δ + 2 * n₀ + d₀) + d := by
            rw [htot_ds]; ring
      _ = 2 * k * (n₀ * d) + d := by rw [hinner]
      _ = (2 * k * n₀ + 1) * d := by ring
  change (doubleStarTree k T w₀).radioNumber (doubleStarTree k T w₀).diam =
    2 * k * (T.radioNumber T.diam + n₀ * δ + d₀) + d
  omega


end DoubleStarTheorem

end Papers.arxiv_2303_06432
