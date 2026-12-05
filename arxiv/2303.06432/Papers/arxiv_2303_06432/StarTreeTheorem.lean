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
# Star-Attachment Lower Bound Tree Theorem (`thm:TSk`)

Formalization of Algorithm 2 and Theorem 3.3 from Section 3
of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio number*
(`arXiv:2303.06432`):

1. **Algorithm 2 ordering (`starTreeOrder`)**: given a linear ordering `u` of `V` with `u 0 = w₀`,
   places the star center `.inl none` at index `0`, cycles through the `k` copies of
   `u 1, …, u (n₀ - 1)` at indices `p * k + s + 1` (`0 ≤ p < n₀ - 1`, `0 ≤ s < k`), and places
   the `k` star leaves `.inl (some s)` at indices `(n₀ - 1) * k + s + 1`.
2. **Characterization preservation (`starTreeOrder_isLowerBoundOrder`)**: if `3 ≤ k`, `T` is a
   tree with unique weight center `{w₀}`, and lower-bound ordering `u`, then `starTreeOrder`
   satisfies `IsLowerBoundOrder` for `starTree k T w₀`.
3. **Theorem 3.3 (`starTree_isLowerBoundTree`, `radioNumber_starTree`)**: if `3 ≤ k` and
   `T ∈ 𝒯_{lb}` with unique weight center `{w₀}`, then `T_{S_k} ∈ 𝒯_{lb}` and
   `rn(T_{S_k}) = k * (rn(T) + |V| * (diam(T_{S_k}) - diam(T) - 2) + diam(T)) + 1`.

## Main declarations

- `Papers.arxiv_2303_06432.starTreeOrder`,
  `Papers.arxiv_2303_06432.starTreeOrder_zero`,
  `Papers.arxiv_2303_06432.starTreeOrder_apply_step`,
  `Papers.arxiv_2303_06432.starTreeOrder_apply_copy`,
  `Papers.arxiv_2303_06432.starTreeOrder_apply_last`,
  `Papers.arxiv_2303_06432.starTreeOrder_isLowerBoundOrder`
- `Papers.arxiv_2303_06432.starTree_isLowerBoundTree`,
  `Papers.arxiv_2303_06432.radioNumber_starTree`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3:
  Algorithm 2 and Theorem 3.3; standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the sign/index typos `(l - m)` in the proof of
Theorem 3.3 (`NCETDM_Paper_DM-275.tex:270, :298`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Algorithm 2 Ordering for `starTree` -/

section Algorithm2

private noncomputable def starShiftOrder {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀) :
    Fin (Fintype.card V) ≃ V where
  toFun p := if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀
  invFun v := by
    classical
    exact if v = w₀ then ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨w₀⟩) one_pos⟩
      else ⟨(u.symm v).1 - 1, by have := (u.symm v).isLt; omega⟩
  left_inv p := by
    classical
    dsimp only
    by_cases hp : p.1 + 1 < Fintype.card V
    · rw [dite_eq_left hp]
      have hne : u ⟨p.1 + 1, hp⟩ ≠ w₀ := fun h ↦ by
        have hval := congrArg Fin.val (u.injective (h.trans hu0.symm))
        dsimp at hval; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      apply Fin.ext
      dsimp only
      rw [Equiv.symm_apply_apply]
      dsimp
    · rw [dite_eq_right hp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have := p.isLt
      exact Fin.ext (by dsimp; omega)
  right_inv v := by
    classical
    dsimp only
    by_cases hv : v = w₀
    · subst hv
      have h0 := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        dite_eq_right (by change ¬ (Fintype.card V - 1 + 1 < Fintype.card V); omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      have hne0 : (u.symm v).1 ≠ 0 := fun h ↦ hv (by
        have hidx : u.symm v = ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ := Fin.ext h
        calc v = u (u.symm v) := (u.apply_symm_apply v).symm
          _ = u ⟨0, _⟩ := congrArg u hidx
          _ = w₀ := hu0)
      have hlt : ((u.symm v).1 - 1) + 1 < Fintype.card V := by
        have := (u.symm v).isLt; omega
      rw [dite_eq_left hlt]
      have hidx : (⟨(u.symm v).1 - 1 + 1, hlt⟩ : Fin (Fintype.card V)) = u.symm v :=
        Fin.ext (by dsimp; omega)
      rw [hidx, Equiv.apply_symm_apply]

private def optionSumUnitEquiv (α : Type*) : Option α ≃ Unit ⊕ α where
  toFun | none => .inl () | some a => .inr a
  invFun | .inl () => none | .inr a => some a
  left_inv | none => rfl | some _ => rfl
  right_inv | .inl () => rfl | .inr _ => rfl

private def starNonLeafEquiv {k : ℕ} (hk : 2 ≤ k) :
    Unit ≃ {x : Option (Fin k) // ¬ (starGraph (none : Option (Fin k))).IsLeaf x} where
  toFun _ := ⟨none, starGraph_not_isLeaf_none hk⟩
  invFun _ := ()
  left_inv | () => rfl
  right_inv | ⟨none, _⟩ => rfl | ⟨some s, h⟩ => absurd (starGraph_isLeaf_some k s) h

private def starLeafEquiv {k : ℕ} (hk : 2 ≤ k) :
    Fin k ≃ (starGraph (none : Option (Fin k))).leafSet where
  toFun s := ⟨some s, starGraph_isLeaf_some k s⟩
  invFun l := Option.get l.1 (Option.isSome_iff_ne_none.mpr fun h ↦ by
    have hl : (starGraph (none : Option (Fin k))).IsLeaf l.1 := l.2
    rw [h] at hl
    exact starGraph_not_isLeaf_none hk hl)
  left_inv _ := rfl
  right_inv l := Subtype.ext (Option.some_get _)

/-- Algorithm 2 linear ordering of `LeafAttachVert (starGraph (none : Option (Fin k))) w₀`
induced by a branch ordering `u` of `V` satisfying `u 0 = w₀`. -/
noncomputable def starTreeOrder {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀) :
    Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) ≃
      LeafAttachVert (starGraph (none : Option (Fin k))) w₀ :=
  (finCongr (show Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) =
      Fintype.card V * k + 1 from (card_starTree hk w₀).trans (by ring))).trans
    ((finSuccEquiv (Fintype.card V * k)).trans
      ((Equiv.optionCongr finProdFinEquiv.symm).trans
        ((optionSumUnitEquiv _).trans
          ((Equiv.sumCongr (starNonLeafEquiv hk)
            ((Equiv.prodComm _ _).trans
              (Equiv.prodCongr (starLeafEquiv hk) (starShiftOrder w₀ u hu0)))).trans
            (leafAttachVertSplitEquiv (starGraph (none : Option (Fin k))) w₀).symm))))

/-- At index `0`, `starTreeOrder` produces the star center `.inl none`. -/
theorem starTreeOrder_zero {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    (h0 : 0 < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) :
    starTreeOrder hk w₀ u hu0 ⟨0, h0⟩ = .inl none := by
  have hcast :
      finCongr (show Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) =
        Fintype.card V * k + 1 from (card_starTree hk w₀).trans (by ring)) ⟨0, h0⟩ = 0 :=
    Fin.ext rfl
  simp only [starTreeOrder, Equiv.trans_apply, hcast, finSuccEquiv_zero,
    Equiv.optionCongr_apply, Option.map_none]
  exact leafAttachVertSplitEquiv_symm_inl (starGraph (none : Option (Fin k))) w₀ _

/-- At index `p * k + s + 1`, `starTreeOrder` produces the `s`-th copy of `u ⟨p + 1, _⟩`
when `p + 1 < |V|`, or the `s`-th star leaf (`leafAttachEmbed _ w₀ = .inl (some s)`) when
`p = |V| - 1`. -/
theorem starTreeOrder_apply_step {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    (p : Fin (Fintype.card V)) (s : Fin k)
    (ht : p.1 * k + s.1 + 1 <
      Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) :
    starTreeOrder hk w₀ u hu0 ⟨p.1 * k + s.1 + 1, ht⟩ =
      leafAttachEmbed ⟨some s, starGraph_isLeaf_some k s⟩
        (if h : p.1 + 1 < Fintype.card V then u ⟨p.1 + 1, h⟩ else w₀) := by
  let idx : Fin (Fintype.card V * k) := finProdFinEquiv (p, s)
  have hidx_val : idx.1 = p.1 * k + s.1 := by
    change s.1 + k * p.1 = p.1 * k + s.1; ring
  have hcast :
      finCongr (show Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) =
        Fintype.card V * k + 1 from (card_starTree hk w₀).trans (by ring))
        ⟨p.1 * k + s.1 + 1, ht⟩ = idx.succ :=
    Fin.ext (by dsimp [finCongr, Fin.succ]; omega)
  simp only [starTreeOrder, Equiv.trans_apply, hcast, finSuccEquiv_succ,
    Equiv.optionCongr_apply, Option.map_some,
    show finProdFinEquiv.symm idx = (p, s) from Equiv.symm_apply_apply _ _]
  exact leafAttachVertSplitEquiv_symm_inr (starGraph (none : Option (Fin k))) w₀ _

/-- At index `p * k + s + 1` with `p + 1 < |V|`, `starTreeOrder` produces
`leafAttachEmbed ⟨some s, _⟩ (u ⟨p + 1, hp⟩)`. -/
theorem starTreeOrder_apply_copy {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀)
    {p : ℕ} (hp : p + 1 < Fintype.card V) (s : Fin k)
    (ht : p * k + s.1 + 1 <
      Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) :
    starTreeOrder hk w₀ u hu0 ⟨p * k + s.1 + 1, ht⟩ =
      leafAttachEmbed ⟨some s, starGraph_isLeaf_some k s⟩ (u ⟨p + 1, hp⟩) := by
  have hp_lt : p < Fintype.card V := by omega
  have h := starTreeOrder_apply_step hk w₀ u hu0 ⟨p, hp_lt⟩ s ht
  simpa only [dite_eq_left hp] using h

/-- At index `(|V| - 1) * k + s + 1`, `starTreeOrder` produces the `s`-th star leaf
`.inl (some s)`. -/
theorem starTreeOrder_apply_last {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    (u : Fin (Fintype.card V) ≃ V)
    (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀) (s : Fin k)
    (ht : (Fintype.card V - 1) * k + s.1 + 1 <
      Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) :
    starTreeOrder hk w₀ u hu0 ⟨(Fintype.card V - 1) * k + s.1 + 1, ht⟩ = .inl (some s) := by
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
  have h := starTreeOrder_apply_step hk w₀ u hu0 ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ s ht
  rw [dite_eq_right (by dsimp; omega), leafAttachEmbed_root] at h
  exact h

private theorem exists_star_block_of_pos {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V] (w₀ : V)
    {x : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀))}
    (hx : 0 < x.1) :
    ∃ (p : Fin (Fintype.card V)) (s : Fin k), x.1 = p.1 * k + s.1 + 1 := by
  have hN := card_starTree hk w₀
  have hk_pos : 0 < k := by omega
  have hp_lt : (x.1 - 1) / k < Fintype.card V :=
    Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
  refine ⟨⟨(x.1 - 1) / k, hp_lt⟩, ⟨(x.1 - 1) % k, Nat.mod_lt _ hk_pos⟩, ?_⟩
  have hdm := Nat.div_add_mod (x.1 - 1) k
  rw [Nat.mul_comm] at hdm
  dsimp only
  omega

end Algorithm2

/-! ### 2. Lower-Bound Order Verification (`thm:TSk`) -/

section LowerBoundOrder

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

private theorem sum_Ico_centroidDist_eq {α : Type*} [Fintype α] (G : SimpleGraph α)
    (U : Fin (Fintype.card α) ≃ α) (g : ℕ → ℕ)
    (hg : ∀ t (ht : t < Fintype.card α), g t = G.centroidDist (U ⟨t, ht⟩))
    {l m : Fin (Fintype.card α)} (hlm : l < m) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card α then
        G.centroidDist (U ⟨t, by omega⟩) + G.centroidDist (U ⟨t + 1, h⟩)
      else 0)) =
      g l.1 + g m.1 + 2 * ∑ t ∈ Finset.Ico (l.1 + 1) m.1, g t := by
  have hsum :
      (∑ t ∈ Finset.Ico l.1 m.1,
        (if h : t + 1 < Fintype.card α then
          G.centroidDist (U ⟨t, by omega⟩) + G.centroidDist (U ⟨t + 1, h⟩)
        else 0)) =
      ∑ t ∈ Finset.Ico l.1 m.1, (g t + g (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have htN : t < Fintype.card α := lt_trans ht.2 m.isLt
    have ht1N : t + 1 < Fintype.card α := Nat.lt_of_le_of_lt ht.2 m.isLt
    rw [dite_eq_left ht1N, hg t htN, hg (t + 1) ht1N]
  rw [hsum, sum_Ico_add_succ g hlm]

private theorem centroidDist_starTree_le_diam {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hw : T.weightCenterSet = {w₀})
    (x : LeafAttachVert (starGraph (none : Option (Fin k))) w₀) :
    2 * (starTree k T w₀).centroidDist x ≤ (starTree k T w₀).diam := by
  rcases x with (_ | s) | ⟨l, v⟩
  · rw [centroidDist_starTree_root hk hT w₀]; omega
  · rw [← leafAttachEmbed_root (T' := starGraph (none : Option (Fin k))) (w₀ := w₀)
      ⟨some s, starGraph_isLeaf_some k s⟩, centroidDist_starTree_embed hk hT hw]
    exact two_mul_centroidDist_add_two_le_diam_starTree hk hT hw w₀
  · rw [← leafAttachEmbed_of_ne l v.2, centroidDist_starTree_embed hk hT hw]
    exact two_mul_centroidDist_add_two_le_diam_starTree hk hT hw v.1

private theorem starTreeOrder_dist_of_eq_add {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V}
    (U : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) ≃
      LeafAttachVert (starGraph (none : Option (Fin k))) w₀)
    (hbound : ∀ x, 2 * (starTree k T w₀).centroidDist x ≤ (starTree k T w₀).diam)
    {i j : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀))}
    (hij : i < j)
    (hdist : (starTree k T w₀).dist (U i) (U j) =
      (starTree k T w₀).centroidDist (U i) + (starTree k T w₀).centroidDist (U j)) :
    (∑ t ∈ Finset.Ico i.1 j.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) then
        (starTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (starTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((starTree k T w₀).diam + 1) ≤
      (starTree k T w₀).dist (U i) (U j) +
        (j.1 - i.1) * ((starTree k T w₀).diam + centerParity (starTree k T w₀)) := by
  let N := Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)
  let g : ℕ → ℕ := fun t ↦ if h : t < N then (starTree k T w₀).centroidDist (U ⟨t, h⟩) else 0
  have htel := sum_Ico_centroidDist_eq (starTree k T w₀) U g
    (fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]) hij
  have hgi : g i.1 = (starTree k T w₀).centroidDist (U i) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hgj : g j.1 = (starTree k T w₀).centroidDist (U j) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
  have hmid : 2 * ∑ t ∈ Finset.Ico (i.1 + 1) j.1, g t ≤
      (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.Ico (i.1 + 1) j.1, 2 * g t
          ≤ ∑ _t ∈ Finset.Ico (i.1 + 1) j.1, ((starTree k T w₀).diam + 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht
            have htN : t < N := lt_trans ht.2 j.isLt
            have := hbound (U ⟨t, htN⟩)
            dsimp only [g]; rw [dite_eq_left htN]; omega
      _ = (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hcp := centerParity_starTree hk hT w₀
  have hmul_sub :
      (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) + ((starTree k T w₀).diam + 1) =
      (j.1 - i.1) * ((starTree k T w₀).diam + 1) := by
    have : j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 := by have : i.1 < j.1 := hij; omega
    rw [this, add_mul, one_mul]
  rw [htel, hgi, hgj, hcp, hdist]
  omega

private theorem starTreeOrder_dist_same_last {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V} {hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀}
    {U : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) ≃
      LeafAttachVert (starGraph (none : Option (Fin k))) w₀}
    (hU : U = starTreeOrder (by omega : 2 ≤ k) w₀ u hu0)
    (hbound : ∀ x, 2 * (starTree k T w₀).centroidDist x ≤ (starTree k T w₀).diam)
    {i j : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀))}
    (hij : i < j) (p₁ : Fin (Fintype.card V)) (s : Fin k)
    (hi_val : i.1 = p₁.1 * k + s.1 + 1) (hj_val : j.1 = (Fintype.card V - 1) * k + s.1 + 1) :
    (∑ t ∈ Finset.Ico i.1 j.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) then
        (starTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (starTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((starTree k T w₀).diam + 1) ≤
      (starTree k T w₀).dist (U i) (U j) +
        (j.1 - i.1) * ((starTree k T w₀).diam + centerParity (starTree k T w₀)) := by
  have hk2 : 2 ≤ k := by omega
  let N := Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)
  let g : ℕ → ℕ := fun t ↦ if h : t < N then (starTree k T w₀).centroidDist (U ⟨t, h⟩) else 0
  have hiN : i.1 < N := i.isLt
  have hjN : j.1 < N := j.isLt
  have htel := sum_Ico_centroidDist_eq (starTree k T w₀) U g
    (fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]) hij
  have hp1_lt : p₁.1 < Fintype.card V - 1 := by
    by_contra hge
    have hle : (Fintype.card V - 1) * k ≤ p₁.1 * k :=
      Nat.mul_le_mul_right k (by omega)
    have : i.1 < j.1 := hij
    omega
  have hp1_succ : p₁.1 + 1 < Fintype.card V := by omega
  let ls : (starGraph (none : Option (Fin k))).leafSet := ⟨some s, starGraph_isLeaf_some k s⟩
  have hUi : U i = leafAttachEmbed ls (u ⟨p₁.1 + 1, hp1_succ⟩) := by
    have hi_eq : i = ⟨p₁.1 * k + s.1 + 1, by rw [← hi_val]; exact i.isLt⟩ := Fin.ext hi_val
    rw [hU, hi_eq]; exact starTreeOrder_apply_copy hk2 w₀ u hu0 hp1_succ s _
  have hUj : U j = leafAttachEmbed ls w₀ := by
    have hj_eq : j = ⟨(Fintype.card V - 1) * k + s.1 + 1, by rw [← hj_val]; exact j.isLt⟩ :=
      Fin.ext hj_val
    rw [hU, hj_eq, starTreeOrder_apply_last hk2 w₀ u hu0 s _, leafAttachEmbed_root]
  have hgi : g i.1 = T.centroidDist (u ⟨p₁.1 + 1, hp1_succ⟩) + 1 := by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hiN h]
    rw [hUi, centroidDist_starTree_embed hk2 hT hw]
  have hgj : g j.1 = 1 := by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h]
    rw [hUj, centroidDist_starTree_embed hk2 hT hw,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw, SimpleGraph.dist_self]
  have hdist : (starTree k T w₀).dist (U i) (U j) =
      T.centroidDist (u ⟨p₁.1 + 1, hp1_succ⟩) := by
    rw [hUi, hUj, leafAttach_dist_same (connected_starGraph none) hT.connected,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
  have hmid :
      2 * ∑ t ∈ Finset.Ico (i.1 + 1) j.1, g t + (j.1 - (i.1 + 1)) ≤
        (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) := by
    calc
      2 * ∑ t ∈ Finset.Ico (i.1 + 1) j.1, g t + (j.1 - (i.1 + 1))
          = (∑ t ∈ Finset.Ico (i.1 + 1) j.1, 2 * g t) +
              ∑ _t ∈ Finset.Ico (i.1 + 1) j.1, 1 := by
            rw [Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      _ = ∑ t ∈ Finset.Ico (i.1 + 1) j.1, (2 * g t + 1) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _t ∈ Finset.Ico (i.1 + 1) j.1, ((starTree k T w₀).diam + 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht
            have htN : t < N := lt_trans ht.2 j.isLt
            have := hbound (U ⟨t, htN⟩)
            dsimp only [g]; rw [dite_eq_left htN]; omega
      _ = (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hgap : 2 ≤ j.1 - (i.1 + 1) := by
    have hmul : 1 * k ≤ (Fintype.card V - 1 - p₁.1) * k :=
      Nat.mul_le_mul_right k (by omega)
    have hsub : (Fintype.card V - 1) * k = (Fintype.card V - 1 - p₁.1) * k + p₁.1 * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hcp := centerParity_starTree hk2 hT w₀
  have hmul_sub :
      (j.1 - (i.1 + 1)) * ((starTree k T w₀).diam + 1) + ((starTree k T w₀).diam + 1) =
      (j.1 - i.1) * ((starTree k T w₀).diam + 1) := by
    have : j.1 - i.1 = (j.1 - (i.1 + 1)) + 1 := by have : i.1 < j.1 := hij; omega
    rw [this, add_mul, one_mul]
  rw [htel, hgi, hgj, hcp, hdist]
  omega

private theorem starTree_Ico_split_bound {k s p₁ p₂ i j d : ℕ} (hk : 3 ≤ k) (hs : s < k)
    (hp : p₁ < p₂) (hi : i = p₁ * k + s + 1) (hj : j = p₂ * k + s + 1)
    (g gT : ℕ → ℕ)
    (hmatch : ∀ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), g ((r - 1) * k + s + 1) = gT r + 1)
    (hother : ∀ t ∈ Finset.Ico (i + 1) j, (t - 1) % k ≠ s → 2 * g t ≤ d) :
    2 * ∑ t ∈ Finset.Ico (i + 1) j, g t + 2 ≤
      2 * ∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r + 2 * (p₂ - p₁ - 1) +
        (k - 1) * (p₂ - p₁) * (d + 1) := by
  let P : ℕ → Prop := fun t ↦ (t - 1) % k = s
  let M := (Finset.Ico (i + 1) j).filter P
  let O := (Finset.Ico (i + 1) j).filter (fun t ↦ ¬ P t)
  have hbij_hi : ∀ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), (r - 1) * k + s + 1 ∈ M := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · have : (p₁ + 1) * k ≤ (r - 1) * k := Nat.mul_le_mul_right k (by omega)
      have hmul : (p₁ + 1) * k = p₁ * k + k := by ring
      omega
    · have : r * k ≤ p₂ * k := Nat.mul_le_mul_right k (by omega)
      have hmul : r * k = (r - 1) * k + k := by
        have : r = (r - 1) + 1 := by omega
        calc r * k = ((r - 1) + 1) * k := by rw [← this]
          _ = (r - 1) * k + k := by ring
      omega
    · dsimp only [P]
      rw [Nat.add_sub_cancel, add_comm ((r - 1) * k) s,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hbij_inj : ∀ r₁ ∈ Finset.Ico (p₁ + 2) (p₂ + 1), ∀ r₂ ∈ Finset.Ico (p₁ + 2) (p₂ + 1),
      (r₁ - 1) * k + s + 1 = (r₂ - 1) * k + s + 1 → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_Ico] at hr₁ hr₂
    have : (r₁ - 1) * k = (r₂ - 1) * k := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) this
    omega
  have hbij_surj : ∀ t ∈ M, ∃ r, ∃ (_ : r ∈ Finset.Ico (p₁ + 2) (p₂ + 1)),
      (r - 1) * k + s + 1 = t := by
    intro t ht
    obtain ⟨ht_ico, ht_mod⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_Ico] at ht_ico
    have hdm := Nat.div_add_mod (t - 1) k
    rw [Nat.mul_comm] at hdm
    have ht_eq : (t - 1) / k * k + s + 1 = t := by
      dsimp only [P] at ht_mod
      rw [ht_mod] at hdm; omega
    have hq_gt : p₁ < (t - 1) / k := by
      by_contra hle
      have : (t - 1) / k * k ≤ p₁ * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hq_lt : (t - 1) / k < p₂ := by
      by_contra hge
      have : p₂ * k ≤ (t - 1) / k * k := Nat.mul_le_mul_right k (by omega)
      omega
    refine ⟨(t - 1) / k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [Nat.add_sub_cancel] using ht_eq
  have hM_sum : ∑ t ∈ M, g t = (∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r) + (p₂ - p₁ - 1) := by
    have h1 : ∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), (gT r + 1) = ∑ t ∈ M, g t :=
      Finset.sum_bij (fun r _ ↦ (r - 1) * k + s + 1) hbij_hi hbij_inj hbij_surj
        fun r hr ↦ (hmatch r hr).symm
    rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have : p₂ + 1 - (p₁ + 2) = p₂ - p₁ - 1 := by omega
    rw [this]
  have hM_card : M.card = p₂ - p₁ - 1 := by
    have hc := Finset.card_bij (fun r _ ↦ (r - 1) * k + s + 1) hbij_hi hbij_inj hbij_surj
    rw [Nat.card_Ico] at hc
    omega
  have hji : j - (i + 1) = k * (p₂ - p₁) - 1 := by
    have hmul : p₂ * k = k * (p₂ - p₁) + p₁ * k := by
      rw [Nat.mul_comm k (p₂ - p₁), ← Nat.add_mul, Nat.sub_add_cancel hp.le]
    omega
  have hO_card : O.card = (k - 1) * (p₂ - p₁) := by
    have hc := Finset.card_filter_add_card_filter_not P (s := Finset.Ico (i + 1) j)
    change M.card + O.card = (Finset.Ico (i + 1) j).card at hc
    rw [Nat.card_Ico, hM_card, hji] at hc
    have hkm : (k - 1) * (p₂ - p₁) + (p₂ - p₁) = k * (p₂ - p₁) := by
      have : (k - 1) + 1 = k := by omega
      calc (k - 1) * (p₂ - p₁) + (p₂ - p₁) = ((k - 1) + 1) * (p₂ - p₁) := by ring
        _ = k * (p₂ - p₁) := by rw [this]
    omega
  have hO_bound : 2 * ∑ t ∈ O, g t + O.card ≤ O.card * (d + 1) := by
    calc
      2 * ∑ t ∈ O, g t + O.card
          = (∑ t ∈ O, 2 * g t) + ∑ _t ∈ O, 1 := by
            rw [Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ t ∈ O, (2 * g t + 1) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _t ∈ O, (d + 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            obtain ⟨ht_ico, ht_n⟩ := Finset.mem_filter.mp ht
            have := hother t ht_ico ht_n
            omega
      _ = O.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico (i + 1) j) P g
  change (∑ t ∈ M, g t) + ∑ t ∈ O, g t = ∑ t ∈ Finset.Ico (i + 1) j, g t at hsplit
  have hc_ge2 : 2 ≤ O.card := by
    rw [hO_card]
    have h2 : 2 ≤ k - 1 := by omega
    have h1 : 1 ≤ p₂ - p₁ := by omega
    calc 2 = 2 * 1 := (mul_one 2).symm
      _ ≤ (k - 1) * (p₂ - p₁) := Nat.mul_le_mul h2 h1
  calc
    2 * ∑ t ∈ Finset.Ico (i + 1) j, g t + 2
        = 2 * ∑ t ∈ M, g t + (2 * ∑ t ∈ O, g t + 2) := by
          rw [← hsplit, mul_add]; ring
    _ ≤ 2 * ((∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r) + (p₂ - p₁ - 1)) +
          (2 * ∑ t ∈ O, g t + O.card) := by
          rw [hM_sum]; exact Nat.add_le_add_left (Nat.add_le_add_left hc_ge2 _) _
    _ = 2 * ∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r + 2 * (p₂ - p₁ - 1) +
          (2 * ∑ t ∈ O, g t + O.card) := by ring
    _ ≤ 2 * ∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r + 2 * (p₂ - p₁ - 1) + O.card * (d + 1) :=
          Nat.add_le_add_left hO_bound _
    _ = 2 * ∑ r ∈ Finset.Ico (p₁ + 2) (p₂ + 1), gT r + 2 * (p₂ - p₁ - 1) +
          (k - 1) * (p₂ - p₁) * (d + 1) := by rw [hO_card]

private theorem starTreeOrder_dist_same_copy {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V} {hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀}
    {U : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)) ≃
      LeafAttachVert (starGraph (none : Option (Fin k))) w₀}
    (hU : U = starTreeOrder (by omega : 2 ≤ k) w₀ u hu0)
    (hu_dist : IsLowerBoundOrderDist T u)
    (hbound : ∀ x, 2 * (starTree k T w₀).centroidDist x ≤ (starTree k T w₀).diam)
    {i j : Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀))}
    (hij : i < j) (p₁ p₂ : Fin (Fintype.card V)) (s : Fin k)
    (hi_val : i.1 = p₁.1 * k + s.1 + 1) (hj_val : j.1 = p₂.1 * k + s.1 + 1)
    (hp₂ : p₂.1 < Fintype.card V - 1) :
    (∑ t ∈ Finset.Ico i.1 j.1,
      (if h : t + 1 < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) then
        (starTree k T w₀).centroidDist (U ⟨t, by omega⟩) +
          (starTree k T w₀).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((starTree k T w₀).diam + 1) ≤
      (starTree k T w₀).dist (U i) (U j) +
        (j.1 - i.1) * ((starTree k T w₀).diam + centerParity (starTree k T w₀)) := by
  have hk2 : 2 ≤ k := by omega
  let N := Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀)
  let g : ℕ → ℕ := fun t ↦ if h : t < N then (starTree k T w₀).centroidDist (U ⟨t, h⟩) else 0
  let gT : ℕ → ℕ := fun r ↦
    if h : r < Fintype.card V then T.centroidDist (u ⟨r, h⟩) else 0
  have hiN : i.1 < N := i.isLt
  have hjN : j.1 < N := j.isLt
  have hp12 : p₁.1 < p₂.1 := by
    by_contra hge
    have hle : p₂.1 * k ≤ p₁.1 * k := Nat.mul_le_mul_right k (by omega)
    have : i.1 < j.1 := hij
    omega
  let a : Fin (Fintype.card V) := ⟨p₁.1 + 1, by omega⟩
  let b : Fin (Fintype.card V) := ⟨p₂.1 + 1, by omega⟩
  have haV : a.1 < Fintype.card V := a.isLt
  have hbV : b.1 < Fintype.card V := b.isLt
  have hab : a < b := Fin.mk_lt_mk.mpr (by omega)
  let m := p₂.1 - p₁.1
  have hm_pos : 1 ≤ m := by omega
  have hji_eq : j.1 - i.1 = k * m := by
    have hmul : p₂.1 * k = k * m + p₁.1 * k := by
      rw [Nat.mul_comm k m, ← Nat.add_mul, Nat.sub_add_cancel hp12.le]
    omega
  let ls : (starGraph (none : Option (Fin k))).leafSet := ⟨some s, starGraph_isLeaf_some k s⟩
  have hUi : U i = leafAttachEmbed ls (u a) := by
    have hi_eq : i = ⟨p₁.1 * k + s.1 + 1, by rw [← hi_val]; exact i.isLt⟩ := Fin.ext hi_val
    rw [hU, hi_eq]; exact starTreeOrder_apply_copy hk2 w₀ u hu0 a.isLt s _
  have hUj : U j = leafAttachEmbed ls (u b) := by
    have hj_eq : j = ⟨p₂.1 * k + s.1 + 1, by rw [← hj_val]; exact j.isLt⟩ := Fin.ext hj_val
    rw [hU, hj_eq]; exact starTreeOrder_apply_copy hk2 w₀ u hu0 b.isLt s _
  have hdist : (starTree k T w₀).dist (U i) (U j) = T.dist (u a) (u b) := by
    rw [hUi, hUj, leafAttach_dist_same (connected_starGraph none) hT.connected]
  have hgi : g i.1 = gT a.1 + 1 := by
    dsimp [g, gT]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hiN h, ite_eq_left_iff.mpr fun h ↦ absurd haV h]
    rw [hUi, centroidDist_starTree_embed hk2 hT hw]
  have hgj : g j.1 = gT b.1 + 1 := by
    dsimp [g, gT]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h, ite_eq_left_iff.mpr fun h ↦ absurd hbV h]
    rw [hUj, centroidDist_starTree_embed hk2 hT hw]
  have htel := sum_Ico_centroidDist_eq (starTree k T w₀) U g
    (fun t ht ↦ by dsimp only [g]; rw [dite_eq_left ht]) hij
  have htel_T := sum_Ico_centroidDist_eq T u gT
    (fun r hr ↦ by dsimp only [gT]; rw [dite_eq_left hr]) hab
  have hsplit_bound := starTree_Ico_split_bound hk s.isLt hp12 hi_val hj_val g gT
    (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      have hrV : r < Fintype.card V := by omega
      have htN : (r - 1) * k + s.1 + 1 < N := by
        have hr_le : r - 1 ≤ p₂.1 := by omega
        have hmul : (r - 1) * k ≤ p₂.1 * k := Nat.mul_le_mul_right k hr_le
        have : j.1 < N := hjN
        omega
      dsimp only [g, gT]
      rw [dite_eq_left htN, dite_eq_left hrV, hU]
      have hr_eq : (⟨r, hrV⟩ : Fin (Fintype.card V)) = ⟨(r - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hr_eq, starTreeOrder_apply_copy hk2 w₀ u hu0 (by omega) s htN,
        centroidDist_starTree_embed hk2 hT hw])
    (fun t ht _ ↦ by
      rw [Finset.mem_Ico] at ht
      have htN : t < N := lt_trans ht.2 hjN
      dsimp only [g]; rw [dite_eq_left htN]
      exact hbound (U ⟨t, htN⟩))
  have hT_bound := (isLowerBoundOrderDist_def T u).mp hu_dist a b hab
  have hcp_T := centerParity_eq_one_of_weightCenterSet_eq_singleton hw
  have hcp_st := centerParity_starTree hk2 hT w₀
  have hdiam_st := diam_add_two_le_starTree hk2 hT w₀
  rw [htel_T, hcp_T] at hT_bound
  have hba : b.1 - a.1 = (m - 1) + 1 := by dsimp [a, b, m]; omega
  rw [hba, add_mul, one_mul] at hT_bound
  have hST_le : gT a.1 + gT b.1 + 2 * ∑ r ∈ Finset.Ico (a.1 + 1) b.1, gT r ≤
      (starTree k T w₀).dist (U i) (U j) + (m - 1) * (T.diam + 1) := by
    rw [hdist]; omega
  have hmul_diam : (m - 1) * (T.diam + 1) + 2 * (m - 1) ≤
      (m - 1) * ((starTree k T w₀).diam + 1) := by
    calc
      (m - 1) * (T.diam + 1) + 2 * (m - 1) = (m - 1) * (T.diam + 3) := by ring
      _ ≤ (m - 1) * ((starTree k T w₀).diam + 1) := Nat.mul_le_mul_left _ (by omega)
  have hkm_eq : (m - 1) * ((starTree k T w₀).diam + 1) + ((starTree k T w₀).diam + 1) +
      (k - 1) * m * ((starTree k T w₀).diam + 1) =
      (j.1 - i.1) * ((starTree k T w₀).diam + 1) := by
    rw [hji_eq]
    have hcoeff : (m - 1) + 1 + (k - 1) * m = k * m := by
      have hk_id : (k - 1) + 1 = k := by omega
      calc (m - 1) + 1 + (k - 1) * m = m + (k - 1) * m := by omega
        _ = ((k - 1) + 1) * m := by ring
        _ = k * m := by rw [hk_id]
    calc
      (m - 1) * ((starTree k T w₀).diam + 1) + ((starTree k T w₀).diam + 1) +
          (k - 1) * m * ((starTree k T w₀).diam + 1)
          = ((m - 1) + 1 + (k - 1) * m) * ((starTree k T w₀).diam + 1) := by ring
      _ = k * m * ((starTree k T w₀).diam + 1) := by rw [hcoeff]
  rw [htel, hgi, hgj, hcp_st]
  have ha_eq : p₁.1 + 2 = a.1 + 1 := rfl
  have hb_eq : p₂.1 + 1 = b.1 := rfl
  calc
    gT a.1 + 1 + (gT b.1 + 1) + 2 * ∑ t ∈ Finset.Ico (i.1 + 1) j.1, g t +
        ((starTree k T w₀).diam + 1)
        = gT a.1 + gT b.1 + (2 * ∑ t ∈ Finset.Ico (i.1 + 1) j.1, g t + 2) +
            ((starTree k T w₀).diam + 1) := by omega
    _ ≤ gT a.1 + gT b.1 +
          (2 * ∑ r ∈ Finset.Ico (a.1 + 1) b.1, gT r + 2 * (m - 1) +
            (k - 1) * m * ((starTree k T w₀).diam + 1)) +
          ((starTree k T w₀).diam + 1) := by
          rw [← ha_eq, ← hb_eq]; exact Nat.add_le_add_right (Nat.add_le_add_left hsplit_bound _) _
    _ = (gT a.1 + gT b.1 + 2 * ∑ r ∈ Finset.Ico (a.1 + 1) b.1, gT r) + 2 * (m - 1) +
          ((starTree k T w₀).diam + 1) + (k - 1) * m * ((starTree k T w₀).diam + 1) := by omega
    _ ≤ (starTree k T w₀).dist (U i) (U j) + (m - 1) * (T.diam + 1) + 2 * (m - 1) +
          ((starTree k T w₀).diam + 1) + (k - 1) * m * ((starTree k T w₀).diam + 1) := by
          omega
    _ ≤ (starTree k T w₀).dist (U i) (U j) + (m - 1) * ((starTree k T w₀).diam + 1) +
          ((starTree k T w₀).diam + 1) + (k - 1) * m * ((starTree k T w₀).diam + 1) := by
          omega
    _ = (starTree k T w₀).dist (U i) (U j) + (j.1 - i.1) * ((starTree k T w₀).diam + 1) := by
          rw [← hkm_eq]; omega

/-- Algorithm 2 produces a valid lower-bound ordering (`IsLowerBoundOrder`) for
`starTree k T w₀` when `3 ≤ k`. -/
theorem starTreeOrder_isLowerBoundOrder {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hT : T.IsTree) (hw : T.weightCenterSet = {w₀})
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    IsLowerBoundOrder (starTree k T w₀)
      (starTreeOrder (by omega : 2 ≤ k) w₀ u
        (((isLowerBoundOrderEndpoints_def T u).mp
          ((isLowerBoundOrder_def T u).mp hu).1).elim fun _ h ↦ (h.1 w₀ hw).1)) := by
  have hk2 : 2 ≤ k := by omega
  let hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩ = w₀ :=
    ((isLowerBoundOrderEndpoints_def T u).mp
      ((isLowerBoundOrder_def T u).mp hu).1).elim fun _ h ↦ (h.1 w₀ hw).1
  let U := starTreeOrder hk2 w₀ u hu0
  have : Nonempty (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) := ⟨.inl none⟩
  have h0_st : 0 < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) :=
    Fintype.card_pos
  have hW_st : (starTree k T w₀).weightCenterSet = {.inl none} :=
    weightCenterSet_starTree hk2 hT w₀
  have h0_V : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
  rw [isLowerBoundOrder_def, isLowerBoundOrderEndpoints_def]
  refine ⟨⟨h0_st, ?_, ?_⟩, ?_⟩
  · intro w hW'
    have hw_eq : w = .inl none := by
      have : w ∈ (starTree k T w₀).weightCenterSet := by simp [hW']
      rw [hW_st, Set.mem_singleton_iff] at this
      exact this
    subst hw_eq
    refine ⟨starTreeOrder_zero hk2 w₀ u hu0 h0_st, ?_⟩
    have hN := card_starTree hk2 w₀
    let slast : Fin k := ⟨k - 1, by omega⟩
    have hlast_eq : (Fintype.card V - 1) * k + slast.1 + 1 =
        Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) - 1 := by
      have hmul : (Fintype.card V - 1) * k + k = k * Fintype.card V := by
        have : (Fintype.card V - 1) + 1 = Fintype.card V := by omega
        calc (Fintype.card V - 1) * k + k = ((Fintype.card V - 1) + 1) * k := by ring
          _ = Fintype.card V * k := by rw [this]
          _ = k * Fintype.card V := mul_comm _ _
      dsimp [slast]; omega
    have hltN : (Fintype.card V - 1) * k + slast.1 + 1 <
        Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) := by omega
    have hfin_last : (⟨Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) - 1,
          Nat.sub_lt h0_st one_pos⟩ :
        Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀))) =
        ⟨(Fintype.card V - 1) * k + slast.1 + 1, hltN⟩ := Fin.ext hlast_eq.symm
    rw [hfin_last, starTreeOrder_apply_last hk2 w₀ u hu0 slast hltN, leafAttach_adj_inl_inl]
    exact starGraph_center_adj (by simp)
  · intro w₁ w₂ hadj hW_pair
    exfalso
    have hw₁ : w₁ = .inl none := by
      have : w₁ ∈ (starTree k T w₀).weightCenterSet := by simp [hW_pair]
      rw [hW_st, Set.mem_singleton_iff] at this; exact this
    have hw₂ : w₂ = .inl none := by
      have : w₂ ∈ (starTree k T w₀).weightCenterSet := by simp [hW_pair]
      rw [hW_st, Set.mem_singleton_iff] at this; exact this
    exact hadj.ne (hw₁.trans hw₂.symm)
  · rw [isLowerBoundOrderDist_def]
    have hbound : ∀ x, 2 * (starTree k T w₀).centroidDist x ≤ (starTree k T w₀).diam :=
      centroidDist_starTree_le_diam hk2 hT hw
    intro i j hij
    have hj_pos : 0 < j.1 := by have : i.1 < j.1 := hij; omega
    obtain ⟨p₂, s₂, hj_val⟩ := exists_star_block_of_pos hk2 w₀ hj_pos
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, h0_st⟩ := Fin.ext hi0
      refine starTreeOrder_dist_of_eq_add hk2 hT U hbound hij ?_
      rw [hi_eq, starTreeOrder_zero hk2 w₀ u hu0 h0_st, centroidDist_starTree_root hk2 hT w₀,
        zero_add, centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW_st,
        SimpleGraph.dist_comm]
    · obtain ⟨p₁, s₁, hi_val⟩ := exists_star_block_of_pos hk2 w₀ (Nat.pos_of_ne_zero hi0)
      by_cases hs : s₁ = s₂
      · subst hs
        by_cases hp2 : p₂.1 = Fintype.card V - 1
        · exact starTreeOrder_dist_same_last hk hT hw rfl hbound hij p₁ s₁ hi_val
            (by rw [hj_val, hp2])
        · have hp2_lt : p₂.1 < Fintype.card V - 1 := by have := p₂.isLt; omega
          exact starTreeOrder_dist_same_copy hk hT hw rfl
            ((isLowerBoundOrder_def T u).mp hu).2 hbound hij p₁ p₂ s₁ hi_val
            hj_val hp2_lt
      · refine starTreeOrder_dist_of_eq_add hk2 hT U hbound hij ?_
        have hi_eq : i = ⟨p₁.1 * k + s₁.1 + 1, by rw [← hi_val]; exact i.isLt⟩ :=
          Fin.ext hi_val
        have hj_eq : j = ⟨p₂.1 * k + s₂.1 + 1, by rw [← hj_val]; exact j.isLt⟩ :=
          Fin.ext hj_val
        let l₁ : (starGraph (none : Option (Fin k))).leafSet :=
          ⟨some s₁, starGraph_isLeaf_some k s₁⟩
        let l₂ : (starGraph (none : Option (Fin k))).leafSet :=
          ⟨some s₂, starGraph_isLeaf_some k s₂⟩
        have hl_ne : l₁ ≠ l₂ := fun h ↦ hs (Option.some.inj (congrArg Subtype.val h))
        rw [hi_eq, hj_eq, starTreeOrder_apply_step hk2 w₀ u hu0 p₁ s₁ _,
          starTreeOrder_apply_step hk2 w₀ u hu0 p₂ s₂ _,
          leafAttach_dist_diff (connected_starGraph none) hT.connected hl_ne,
          starGraph_dist_some_ne hs, centroidDist_starTree_embed hk2 hT hw,
          centroidDist_starTree_embed hk2 hT hw,
          centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw,
          centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw]
        omega

end LowerBoundOrder

/-! ### 3. Theorem 3.3 (`thm:TSk` and `rn:TSk`) -/

section StarTreeTheorem

/-- **Theorem 3.3 (`thm:TSk`, part 1)**: If `k ≥ 3` and `T` is a lower-bound tree with unique
weight center `w₀`, then `starTree k T w₀` is also a lower-bound tree. -/
theorem starTree_isLowerBoundTree {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hlb : IsLowerBoundTree T)
    (hw : T.weightCenterSet = {w₀}) :
    IsLowerBoundTree (starTree k T w₀) := by
  have : Nontrivial V := hlb.nontrivial
  obtain ⟨hT, hrn⟩ := (isLowerBoundTree_def T).mp hlb
  obtain ⟨u, hu⟩ := (IsTree.radioNumber_eq_treeRadioLowerBound_iff hT).mp hrn
  have hlb_st := starTreeOrder_isLowerBoundOrder hk hT hw hu
  have hT_st : (starTree k T w₀).IsTree := starTree_isTree hT w₀
  exact (isLowerBoundTree_def _).mpr
    ⟨hT_st, (IsTree.isRadioLabeling_of_lowerBoundOrder hT_st hlb_st).2.2⟩

/-- **Theorem 3.3 (`rn:TSk`)**: If `k ≥ 3` and `T` is a lower-bound tree with unique weight center
`w₀`, then `rn(T_{S_k}) = k * (rn(T) + |V| * (diam(T_{S_k}) - diam(T) - 2) + diam(T)) + 1`. -/
theorem radioNumber_starTree {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w₀ : V} (hlb : IsLowerBoundTree T)
    (hw : T.weightCenterSet = {w₀}) :
    (starTree k T w₀).radioNumber (starTree k T w₀).diam =
      k * (T.radioNumber T.diam + Fintype.card V * ((starTree k T w₀).diam - T.diam - 2) +
        T.diam) + 1 := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hT, hrn⟩ := (isLowerBoundTree_def T).mp hlb
  have hst := starTree_isLowerBoundTree hk hlb hw
  have h0_V : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
  have hdiam_st : T.diam + 2 ≤ (starTree k T w₀).diam := diam_add_two_le_starTree hk2 hT w₀
  have hle_T : 2 * T.totalCentroidDist ≤ (Fintype.card V - 1) * (T.diam + 1) :=
    two_mul_totalCentroidDist_le_of_singleton_lowerBound hT hw hrn
  have hrn_T_eq : T.radioNumber T.diam + 2 * T.totalCentroidDist =
      (Fintype.card V - 1) * (T.diam + 1) + 1 := by
    have hlb_T := hrn
    rw [treeRadioLowerBound_def,
      centerParity_eq_one_of_weightCenterSet_eq_singleton hw] at hlb_T
    omega
  have hcard_st : Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) =
      k * Fintype.card V + 1 := card_starTree hk2 w₀
  have htot_st : (starTree k T w₀).totalCentroidDist =
      k * (T.totalCentroidDist + Fintype.card V) :=
    totalCentroidDist_starTree hk2 hT hw
  have hle_st : 2 * (starTree k T w₀).totalCentroidDist ≤
      (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) - 1) *
        ((starTree k T w₀).diam + 1) := by
    calc
      2 * (starTree k T w₀).totalCentroidDist
          = k * (2 * T.totalCentroidDist + 2 * Fintype.card V) := by rw [htot_st]; ring
      _ ≤ k * ((Fintype.card V - 1) * (T.diam + 1) + 2 * Fintype.card V) :=
            Nat.mul_le_mul_left k (by omega)
      _ ≤ k * (Fintype.card V * (T.diam + 1) + 2 * Fintype.card V) := by
            refine Nat.mul_le_mul_left k (Nat.add_le_add_right ?_ _)
            exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = k * (Fintype.card V * (T.diam + 3)) := by ring
      _ ≤ k * (Fintype.card V * ((starTree k T w₀).diam + 1)) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ (by omega))
      _ = (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin k))) w₀) - 1) *
            ((starTree k T w₀).diam + 1) := by
            rw [hcard_st, Nat.add_sub_cancel]; ring
  have hrn_st_eq : (starTree k T w₀).radioNumber (starTree k T w₀).diam +
      2 * (starTree k T w₀).totalCentroidDist =
      k * Fintype.card V * ((starTree k T w₀).diam + 1) + 1 := by
    have hlb_st := ((isLowerBoundTree_def _).mp hst).2
    rw [treeRadioLowerBound_def, centerParity_starTree hk2 hT w₀] at hlb_st
    rw [hcard_st, Nat.add_sub_cancel] at hlb_st hle_st
    omega
  let δ := (starTree k T w₀).diam - T.diam - 2
  have hdiam_eq : (starTree k T w₀).diam + 1 = δ + T.diam + 3 := by dsimp [δ]; omega
  have hV_mul : (Fintype.card V - 1) * (T.diam + 1) + 1 + T.diam =
      Fintype.card V * (T.diam + 1) := by
    have : (Fintype.card V - 1) + 1 = Fintype.card V := by omega
    calc (Fintype.card V - 1) * (T.diam + 1) + 1 + T.diam
        = ((Fintype.card V - 1) + 1) * (T.diam + 1) := by ring
      _ = Fintype.card V * (T.diam + 1) := by rw [this]
  have hmain :
      k * (T.radioNumber T.diam + Fintype.card V * δ + T.diam) + 1 +
          2 * (starTree k T w₀).totalCentroidDist =
      (starTree k T w₀).radioNumber (starTree k T w₀).diam +
        2 * (starTree k T w₀).totalCentroidDist := by
    calc
      k * (T.radioNumber T.diam + Fintype.card V * δ + T.diam) + 1 +
          2 * (starTree k T w₀).totalCentroidDist
          = k * ((T.radioNumber T.diam + 2 * T.totalCentroidDist) + Fintype.card V * δ +
              T.diam + 2 * Fintype.card V) + 1 := by rw [htot_st]; ring
      _ = k * (((Fintype.card V - 1) * (T.diam + 1) + 1 + T.diam) + Fintype.card V * δ +
              2 * Fintype.card V) + 1 := by rw [hrn_T_eq]; ring
      _ = k * (Fintype.card V * (T.diam + 1) + Fintype.card V * δ + 2 * Fintype.card V) +
            1 := by rw [hV_mul]
      _ = k * Fintype.card V * (δ + T.diam + 3) + 1 := by ring
      _ = k * Fintype.card V * ((starTree k T w₀).diam + 1) + 1 := by rw [hdiam_eq]
      _ = (starTree k T w₀).radioNumber (starTree k T w₀).diam +
            2 * (starTree k T w₀).totalCentroidDist := hrn_st_eq.symm
  dsimp only [δ] at hmain
  omega

end StarTreeTheorem

end Papers.arxiv_2303_06432
