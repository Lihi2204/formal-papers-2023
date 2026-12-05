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
public import Papers.arxiv_2303_06432.RootWedge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Root-Wedge Lower Bound Tree Theorem (`thm:Twk`)

Formalization of Algorithm 1 and Theorem 3.2 from Section 3
of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio number*
(`arXiv:2303.06432`), built on `SimpleGraph.multiWedge` over `SimpleGraph.PointedWedgeVertex`:

1. **Algorithm 1 ordering (`multiWedgeOrder`)**: given linear orderings `u i` of `V i` with
   `u i 0 = w i`, concatenates the non-root vertices `(u i)₁, …, (u i)_{n_i - 1}` block by block
   after the shared center `none`.
2. **Characterization preservation (`multiWedgeOrder_isLowerBoundOrder`)**: if each `T i` has
   unique weight center `{w i}` and lower-bound ordering `u i`, then `multiWedgeOrder` satisfies
   `IsLowerBoundOrder` for `multiWedge T w`.
3. **Theorem 3.2 (`multiWedge_isLowerBoundTree`, `radioNumber_multiWedge_add`,
   `radioNumber_multiWedge`)**: if `k ≥ 2` and each `T i ∈ 𝒯_{lb}` with unique weight center
   `{w i}`, then `multiWedge T w ∈ 𝒯_{lb}` and
   `rn(T_{w_k}) = ∑ i, (rn(T i) + (|V i| - 1) * (diam(T_{w_k}) - diam(T i))) - k + 1`.

## Main declarations

- `Papers.arxiv_2303_06432.multiWedgeOrder`,
  `Papers.arxiv_2303_06432.multiWedgeOrder_zero`,
  `Papers.arxiv_2303_06432.multiWedgeOrder_apply_block`,
  `Papers.arxiv_2303_06432.multiWedgeOrder_isLowerBoundOrder`
- `Papers.arxiv_2303_06432.multiWedge_isLowerBoundTree`,
  `Papers.arxiv_2303_06432.radioNumber_multiWedge_add`,
  `Papers.arxiv_2303_06432.radioNumber_multiWedge`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3:
  Algorithm 1 and Theorem 3.2; standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2303_06432/Errata.lean` for
`NCETDM_Paper_DM-275.tex:218` (`(l - m)` sign typo in Theorem 2.3(b)), `:229` (Algorithm 1
`t ← j + ∑ n_{z-1}` index offset missing `- (i - 1)`), and `:242` (`2α ≤ d` false on
odd-diameter asymmetric single-center trees; only `2α ≤ d + 1` holds via
`IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Algorithm 1 Ordering for `multiWedge` -/

section Algorithm1

private noncomputable def branchOrderEquiv {V : Type*} [Fintype V] (w : V)
    (u : Fin (Fintype.card V) ≃ V) (hu0 : u ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ = w) :
    Fin (Fintype.card V - 1) ≃ {v : V // v ≠ w} where
  toFun j := ⟨u ⟨j.1 + 1, by have := j.isLt; omega⟩, fun h ↦ by
    have hval := congrArg Fin.val (u.injective (h.trans hu0.symm))
    dsimp at hval; omega⟩
  invFun v := ⟨(u.symm v.1).1 - 1, by
    have hne0 : (u.symm v.1).1 ≠ 0 := fun h ↦ v.2 (by
      have hidx : u.symm v.1 = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ := Fin.ext h
      calc v.1 = u (u.symm v.1) := (u.apply_symm_apply v.1).symm
        _ = u ⟨0, _⟩ := congrArg u hidx
        _ = w := hu0)
    have := (u.symm v.1).isLt; omega⟩
  left_inv j := by ext; dsimp; rw [Equiv.symm_apply_apply]; rfl
  right_inv v := by
    ext; dsimp
    have hne0 : (u.symm v.1).1 ≠ 0 := fun h ↦ v.2 (by
      have hidx : u.symm v.1 = ⟨0, Fintype.card_pos_iff.mpr ⟨w⟩⟩ := Fin.ext h
      calc v.1 = u (u.symm v.1) := (u.apply_symm_apply v.1).symm
        _ = u ⟨0, _⟩ := congrArg u hidx
        _ = w := hu0)
    have hidx : (⟨(u.symm v.1).1 - 1 + 1, by have := (u.symm v.1).isLt; omega⟩ :
        Fin (Fintype.card V)) = u.symm v.1 := Fin.ext (by dsimp; omega)
    rw [hidx, Equiv.apply_symm_apply]

private def blockOffset {k : ℕ} (V : Fin k → Type*) [∀ i, Fintype (V i)] (i : Fin k) : ℕ :=
  ∑ r : Fin i.1, (Fintype.card (V (Fin.castLE i.2.le r)) - 1)

private theorem blockOffset_eq_sum_range {k : ℕ} (V : Fin k → Type*) [∀ i, Fintype (V i)]
    (i : Fin k) :
    blockOffset V i =
      ∑ r ∈ Finset.range i.1, (if hr : r < k then Fintype.card (V ⟨r, hr⟩) - 1 else 0) := by
  rw [blockOffset, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hrk : r < k := lt_trans hr i.2
  rw [dite_eq_left hr, dite_eq_left hrk]; rfl

private theorem blockOffset_zero {k : ℕ} (V : Fin k → Type*) [∀ i, Fintype (V i)]
    (h0 : 0 < k) : blockOffset V ⟨0, h0⟩ = 0 := by
  rw [blockOffset_eq_sum_range]; simp

private theorem blockOffset_add_le_of_lt {k : ℕ} (V : Fin k → Type*) [∀ i, Fintype (V i)]
    {i₁ i₂ : Fin k} (h : i₁ < i₂) :
    blockOffset V i₁ + (Fintype.card (V i₁) - 1) ≤ blockOffset V i₂ := by
  rw [blockOffset_eq_sum_range, blockOffset_eq_sum_range]
  have hsub : Finset.range (i₁.1 + 1) ⊆ Finset.range i₂.1 :=
    Finset.range_mono (Nat.succ_le_of_lt h)
  calc
    (∑ r ∈ Finset.range i₁.1,
        (if hr : r < k then Fintype.card (V ⟨r, hr⟩) - 1 else 0)) +
        (Fintype.card (V i₁) - 1)
        = ∑ r ∈ Finset.range (i₁.1 + 1),
            (if hr : r < k then Fintype.card (V ⟨r, hr⟩) - 1 else 0) := by
          rw [Finset.sum_range_succ, dite_eq_left i₁.isLt]
    _ ≤ ∑ r ∈ Finset.range i₂.1,
            (if hr : r < k then Fintype.card (V ⟨r, hr⟩) - 1 else 0) :=
          Finset.sum_le_sum_of_subset hsub

private theorem blockOffset_last_add {k : ℕ} (hk : 1 ≤ k) (V : Fin k → Type*)
    [∀ i, Fintype (V i)] :
    blockOffset V ⟨k - 1, Nat.sub_lt hk one_pos⟩ +
        (Fintype.card (V ⟨k - 1, Nat.sub_lt hk one_pos⟩) - 1) =
      ∑ i : Fin k, (Fintype.card (V i) - 1) := by
  rw [blockOffset_eq_sum_range, Finset.sum_fin_eq_sum_range,
    show Finset.range k = Finset.range ((k - 1) + 1) from congrArg Finset.range (by omega),
    Finset.sum_range_succ, dite_eq_left (Nat.sub_lt hk one_pos)]

/-- Algorithm 1 linear ordering of `PointedWedgeVertex w` induced by branch orderings `u i`
satisfying `u i 0 = w i`. -/
noncomputable def multiWedgeOrder {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, V i) (u : ∀ i, Fin (Fintype.card (V i)) ≃ V i)
    (hu0 : ∀ i, u i ⟨0, Fintype.card_pos_iff.mpr ⟨w i⟩⟩ = w i) :
    Fin (Fintype.card (PointedWedgeVertex w)) ≃ PointedWedgeVertex w :=
  let b : Fin k → ℕ := fun i ↦ Fintype.card (V i) - 1
  (finCongr (sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w).symm).trans
    ((finSuccEquiv (∑ i : Fin k, b i)).trans
      (Equiv.optionCongr
        (finSigmaFinEquiv.symm.trans
          (Equiv.sigmaCongrRight fun i ↦ branchOrderEquiv (w i) (u i) (hu0 i)))))

/-- At index `0`, `multiWedgeOrder` produces the shared center `none`. -/
theorem multiWedgeOrder_zero {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, V i) (u : ∀ i, Fin (Fintype.card (V i)) ≃ V i)
    (hu0 : ∀ i, u i ⟨0, Fintype.card_pos_iff.mpr ⟨w i⟩⟩ = w i)
    (h0 : 0 < Fintype.card (PointedWedgeVertex w)) :
    multiWedgeOrder w u hu0 ⟨0, h0⟩ = none := by
  have hzero : (⟨0, h0⟩ : Fin (Fintype.card (PointedWedgeVertex w))) = 0 := rfl
  rw [hzero]
  dsimp [multiWedgeOrder]
  have hcast : (finCongr (sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w).symm 0) =
      (0 : Fin ((∑ i : Fin k, (Fintype.card (V i) - 1)) + 1)) := Fin.ext rfl
  rw [hcast, finSuccEquiv_zero, Equiv.optionCongr_apply, Option.map_none]

/-- On block `i` and offset `j`, `multiWedgeOrder` yields
`multiWedgeVertexMap w i (u i ⟨j + 1, _⟩)`. -/
theorem multiWedgeOrder_apply_block {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, V i) (u : ∀ i, Fin (Fintype.card (V i)) ≃ V i)
    (hu0 : ∀ i, u i ⟨0, Fintype.card_pos_iff.mpr ⟨w i⟩⟩ = w i)
    (i : Fin k) (j : Fin (Fintype.card (V i) - 1))
    (ht : (∑ r : Fin i.1, (Fintype.card (V (Fin.castLE i.2.le r)) - 1)) + j.1 + 1 <
      Fintype.card (PointedWedgeVertex w)) :
    multiWedgeOrder w u hu0
        ⟨(∑ r : Fin i.1, (Fintype.card (V (Fin.castLE i.2.le r)) - 1)) + j.1 + 1, ht⟩ =
      multiWedgeVertexMap w i (u i ⟨j.1 + 1, by have := j.isLt; omega⟩) := by
  let s : Fin (∑ r : Fin k, (Fintype.card (V r) - 1)) :=
    finSigmaFinEquiv (n := fun r : Fin k ↦ Fintype.card (V r) - 1) ⟨i, j⟩
  have hs_val : s.1 =
      (∑ r : Fin i.1, (Fintype.card (V (Fin.castLE i.2.le r)) - 1)) + j.1 := by
    rw [finSigmaFinEquiv_apply]
  have hfin : (⟨(∑ r : Fin i.1, (Fintype.card (V (Fin.castLE i.2.le r)) - 1)) + j.1 + 1,
        ht⟩ : Fin (Fintype.card (PointedWedgeVertex w))) = ⟨s.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin]
  dsimp [multiWedgeOrder]
  have hcast :
      (⟨s.1 + 1, by have := s.isLt; omega⟩ :
        Fin ((∑ r : Fin k, (Fintype.card (V r) - 1)) + 1)) = s.succ :=
    Fin.ext rfl
  rw [hcast, finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_some, Equiv.trans_apply,
    show finSigmaFinEquiv.symm s = ⟨i, j⟩ from Equiv.symm_apply_apply _ _,
    Equiv.sigmaCongrRight_apply]
  exact (multiWedgeVertexMap_of_ne w i _).symm

private theorem multiWedgeOrder_apply_offset {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, V i) (u : ∀ i, Fin (Fintype.card (V i)) ≃ V i)
    (hu0 : ∀ i, u i ⟨0, Fintype.card_pos_iff.mpr ⟨w i⟩⟩ = w i)
    (i : Fin k) (j : Fin (Fintype.card (V i) - 1))
    (ht : blockOffset V i + j.1 + 1 < Fintype.card (PointedWedgeVertex w)) :
    multiWedgeOrder w u hu0 ⟨blockOffset V i + j.1 + 1, ht⟩ =
      multiWedgeVertexMap w i (u i ⟨j.1 + 1, by have := j.isLt; omega⟩) :=
  multiWedgeOrder_apply_block w u hu0 i j ht

private theorem exists_block_of_pos {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (w : ∀ i, V i)
    {x : Fin (Fintype.card (PointedWedgeVertex w))} (hx : 0 < x.1) :
    ∃ (i : Fin k) (j : Fin (Fintype.card (V i) - 1)), x.1 = blockOffset V i + j.1 + 1 := by
  have hN := sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w
  have hx1 : x.1 - 1 < ∑ i : Fin k, (Fintype.card (V i) - 1) := by have := x.isLt; omega
  let p := finSigmaFinEquiv (n := fun r : Fin k ↦ Fintype.card (V r) - 1).symm ⟨x.1 - 1, hx1⟩
  refine ⟨p.1, p.2, ?_⟩
  have hval := congrArg Fin.val (Equiv.apply_symm_apply
    (finSigmaFinEquiv (n := fun r : Fin k ↦ Fintype.card (V r) - 1)) ⟨x.1 - 1, hx1⟩)
  rw [finSigmaFinEquiv_apply] at hval
  change blockOffset V p.1 + p.2.1 = x.1 - 1 at hval
  omega

end Algorithm1

/-! ### 2. Lower-Bound Order Verification (`thm:Twk`) -/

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

private theorem lowerBoundOrderDist_same_block {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hT : ∀ i, (T i).IsTree) (hw : ∀ i, (T i).weightCenterSet = {w i})
    {u : ∀ i, Fin (Fintype.card (V i)) ≃ V i} (hu : ∀ i, IsLowerBoundOrder (T i) (u i))
    {U : Fin (Fintype.card (PointedWedgeVertex w)) ≃ PointedWedgeVertex w}
    {l m : Fin (Fintype.card (PointedWedgeVertex w))} (hlm : l < m)
    (i : Fin k) {a b : Fin (Fintype.card (V i))} (hab : a < b) (hlen : m.1 - l.1 = b.1 - a.1)
    (hU : ∀ t : ℕ, l.1 ≤ t → t ≤ m.1 →
      ∃ (htN : t < Fintype.card (PointedWedgeVertex w))
        (hti : (t - l.1) + a.1 < Fintype.card (V i)),
        U ⟨t, htN⟩ = multiWedgeVertexMap w i (u i ⟨(t - l.1) + a.1, hti⟩)) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (PointedWedgeVertex w) then
        (multiWedge T w).centroidDist (U ⟨t, by omega⟩) +
          (multiWedge T w).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((multiWedge T w).diam + 1) ≤
      (multiWedge T w).dist (U l) (U m) +
        (m.1 - l.1) * ((multiWedge T w).diam + centerParity (multiWedge T w)) := by
  have hc : ∀ r, (T r).Connected := fun r ↦ (hT r).connected
  have hsum :
      (∑ t ∈ Finset.Ico l.1 m.1,
        (if h : t + 1 < Fintype.card (PointedWedgeVertex w) then
          (multiWedge T w).centroidDist (U ⟨t, by omega⟩) +
            (multiWedge T w).centroidDist (U ⟨t + 1, h⟩)
        else 0)) =
      ∑ s ∈ Finset.Ico a.1 b.1,
        (if h : s + 1 < Fintype.card (V i) then
          (T i).centroidDist (u i ⟨s, by omega⟩) + (T i).centroidDist (u i ⟨s + 1, h⟩)
        else 0) := by
    refine Finset.sum_bij (fun t _ ↦ (t - l.1) + a.1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro s hs; rw [Finset.mem_Ico] at hs
      refine ⟨(s - a.1) + l.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      obtain ⟨htN, hti, hUt⟩ := hU t ht.1 (by omega)
      obtain ⟨htN1, hti1, hUt1⟩ := hU (t + 1) (by omega) (by omega)
      have hts : (t + 1 - l.1) + a.1 = ((t - l.1) + a.1) + 1 := by omega
      have hti1' : ((t - l.1) + a.1) + 1 < Fintype.card (V i) := by omega
      rw [dite_eq_left htN1, dite_eq_left hti1']
      have hUt' : U ⟨t, by omega⟩ = multiWedgeVertexMap w i (u i ⟨(t - l.1) + a.1, hti⟩) := hUt
      have hUt1' : U ⟨t + 1, htN1⟩ =
          multiWedgeVertexMap w i (u i ⟨((t - l.1) + a.1) + 1, hti1'⟩) := by
        simpa only [hts] using hUt1
      rw [hUt', hUt1', centroidDist_multiWedge_map hc hw i, centroidDist_multiWedge_map hc hw i]
  obtain ⟨htNl, htil, hUl⟩ := hU l.1 le_rfl (Nat.le_of_lt hlm)
  obtain ⟨htNm, htim, hUm⟩ := hU m.1 (Nat.le_of_lt hlm) le_rfl
  have hUl' : U l = multiWedgeVertexMap w i (u i a) := by
    have hl_eq : (⟨l.1, htNl⟩ : Fin (Fintype.card (PointedWedgeVertex w))) = l := Fin.ext rfl
    have ha_eq : (⟨(l.1 - l.1) + a.1, htil⟩ : Fin (Fintype.card (V i))) = a :=
      Fin.ext (by dsimp; omega)
    rw [← hl_eq, hUl, ha_eq]
  have hUm' : U m = multiWedgeVertexMap w i (u i b) := by
    have hm_eq : (⟨m.1, htNm⟩ : Fin (Fintype.card (PointedWedgeVertex w))) = m := Fin.ext rfl
    have hb_eq : (⟨(m.1 - l.1) + a.1, htim⟩ : Fin (Fintype.card (V i))) = b :=
      Fin.ext (by dsimp; omega)
    rw [← hm_eq, hUm, hb_eq]
  have hdist : (multiWedge T w).dist (U l) (U m) = (T i).dist (u i a) (u i b) := by
    rw [hUl', hUm', multiWedge_dist_map_same (hc i)]
  have hb_i :=
    (isLowerBoundOrderDist_def (T i) (u i)).mp ((isLowerBoundOrder_def (T i) (u i)).mp (hu i)).2
      a b hab
  have hcp_i := centerParity_eq_one_of_weightCenterSet_eq_singleton (hw i)
  have hcp_mw := centerParity_multiWedge hc hw
  have hdiam_le := diam_le_multiWedge_diam hc i (w := w)
  have hmul : (m.1 - l.1) * ((T i).diam + 1) + ((multiWedge T w).diam + 1) ≤
      (m.1 - l.1) * ((multiWedge T w).diam + 1) + ((T i).diam + 1) := by
    have hpos : 1 ≤ m.1 - l.1 := by have : l.1 < m.1 := hlm; omega
    obtain ⟨r, hr⟩ : ∃ r, m.1 - l.1 = r + 1 := ⟨m.1 - l.1 - 1, by omega⟩
    rw [hr, add_mul, one_mul, add_mul, one_mul]
    have hmul_r : r * ((T i).diam + 1) ≤ r * ((multiWedge T w).diam + 1) :=
      Nat.mul_le_mul_left r (by omega)
    omega
  rw [hsum, hdist, hcp_mw]; rw [hcp_i, ← hlen] at hb_i; omega

private theorem lowerBoundOrderDist_diff_block {k : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hw : ∀ i, (T i).weightCenterSet = {w i})
    {U : Fin (Fintype.card (PointedWedgeVertex w)) ≃ PointedWedgeVertex w}
    (hbound : ∀ x : Fin (Fintype.card (PointedWedgeVertex w)),
      2 * (multiWedge T w).centroidDist (U x) ≤ (multiWedge T w).diam + 1)
    {l m : Fin (Fintype.card (PointedWedgeVertex w))} (hlm : l < m)
    (hdist : (multiWedge T w).dist (U l) (U m) =
      (multiWedge T w).centroidDist (U l) + (multiWedge T w).centroidDist (U m)) :
    (∑ t ∈ Finset.Ico l.1 m.1,
      (if h : t + 1 < Fintype.card (PointedWedgeVertex w) then
        (multiWedge T w).centroidDist (U ⟨t, by omega⟩) +
          (multiWedge T w).centroidDist (U ⟨t + 1, h⟩)
      else 0)) + ((multiWedge T w).diam + 1) ≤
      (multiWedge T w).dist (U l) (U m) +
        (m.1 - l.1) * ((multiWedge T w).diam + centerParity (multiWedge T w)) := by
  let N := Fintype.card (PointedWedgeVertex w)
  let g : ℕ → ℕ := fun t ↦ if h : t < N then (multiWedge T w).centroidDist (U ⟨t, h⟩) else 0
  have hsum :
      (∑ t ∈ Finset.Ico l.1 m.1,
        (if h : t + 1 < N then
          (multiWedge T w).centroidDist (U ⟨t, by omega⟩) +
            (multiWedge T w).centroidDist (U ⟨t + 1, h⟩)
        else 0)) =
      ∑ t ∈ Finset.Ico l.1 m.1, (g t + g (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have htN : t < N := lt_trans ht.2 m.isLt
    have ht1N : t + 1 < N := Nat.lt_of_le_of_lt ht.2 m.isLt
    rw [dite_eq_left ht1N]; simp only [g, dite_eq_left htN, dite_eq_left ht1N]
  have htel := sum_Ico_add_succ g hlm
  have hgl : g l.1 = (multiWedge T w).centroidDist (U l) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd l.isLt h
  have hgm : g m.1 = (multiWedge T w).centroidDist (U m) := by
    dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd m.isLt h
  have hmid : 2 * ∑ t ∈ Finset.Ico (l.1 + 1) m.1, g t ≤
      (m.1 - (l.1 + 1)) * ((multiWedge T w).diam + 1) := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.Ico (l.1 + 1) m.1, 2 * g t
          ≤ ∑ _t ∈ Finset.Ico (l.1 + 1) m.1, ((multiWedge T w).diam + 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht
            have htN : t < N := lt_trans ht.2 m.isLt
            simpa only [g, dite_eq_left htN] using hbound ⟨t, htN⟩
      _ = (m.1 - (l.1 + 1)) * ((multiWedge T w).diam + 1) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hcp := centerParity_multiWedge hc hw
  have hmul_sub : (m.1 - (l.1 + 1)) * ((multiWedge T w).diam + 1) +
      ((multiWedge T w).diam + 1) = (m.1 - l.1) * ((multiWedge T w).diam + 1) := by
    have : m.1 - l.1 = (m.1 - (l.1 + 1)) + 1 := by have : l.1 < m.1 := hlm; omega
    rw [this, add_mul, one_mul]
  rw [hsum, htel, hgl, hgm, hcp, hdist]
  omega

/-- Algorithm 1 produces a valid lower-bound ordering (`IsLowerBoundOrder`) for `multiWedge T w`.
-/
theorem multiWedgeOrder_isLowerBoundOrder {k : ℕ} (hk : 1 ≤ k) {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hT : ∀ i, (T i).IsTree) (hw : ∀ i, (T i).weightCenterSet = {w i})
    {u : ∀ i, Fin (Fintype.card (V i)) ≃ V i} (hu : ∀ i, IsLowerBoundOrder (T i) (u i)) :
    IsLowerBoundOrder (multiWedge T w)
      (multiWedgeOrder w u fun i ↦
        (((isLowerBoundOrderEndpoints_def (T i) (u i)).mp
          ((isLowerBoundOrder_def (T i) (u i)).mp (hu i)).1).2.1 (w i) (hw i)).1) := by
  have hc : ∀ i, (T i).Connected := fun i ↦ (hT i).connected
  have hcard2 : ∀ i, 2 ≤ Fintype.card (V i) := fun i ↦ by
    have : Nontrivial (V i) := (hu i).nontrivial (hT i)
    exact Fintype.one_lt_card
  let hu0 : ∀ i, u i ⟨0, Fintype.card_pos_iff.mpr ⟨w i⟩⟩ = w i := fun i ↦
    (((isLowerBoundOrderEndpoints_def (T i) (u i)).mp
      ((isLowerBoundOrder_def (T i) (u i)).mp (hu i)).1).2.1 (w i) (hw i)).1
  let U := multiWedgeOrder w u hu0
  have h0_mw : 0 < Fintype.card (PointedWedgeVertex w) := Fintype.card_pos
  have hW_mw : (multiWedge T w).weightCenterSet = {none} := weightCenterSet_multiWedge hc hw
  rw [isLowerBoundOrder_def, isLowerBoundOrderEndpoints_def, isLowerBoundOrderDist_def]
  refine ⟨⟨h0_mw, ?_, ?_⟩, ?_⟩
  · intro w₀ hW₀
    have hw₀ : w₀ = none := by
      have : w₀ ∈ (multiWedge T w).weightCenterSet := by simp [hW₀]
      rw [hW_mw, Set.mem_singleton_iff] at this
      exact this
    subst hw₀
    refine ⟨multiWedgeOrder_zero w u hu0 h0_mw, ?_⟩
    let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
    let jlast : Fin (Fintype.card (V ilast) - 1) :=
      ⟨Fintype.card (V ilast) - 2, by have := hcard2 ilast; omega⟩
    have hN := sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w
    have hcard_ilast := hcard2 ilast
    have hlast_eq :
        blockOffset V ilast + jlast.1 + 1 = Fintype.card (PointedWedgeVertex w) - 1 := by
      have hbl := blockOffset_last_add hk V
      change blockOffset V ilast + (Fintype.card (V ilast) - 1) =
        ∑ i : Fin k, (Fintype.card (V i) - 1) at hbl
      change blockOffset V ilast + (Fintype.card (V ilast) - 2) + 1 =
        Fintype.card (PointedWedgeVertex w) - 1
      omega
    have hltN : blockOffset V ilast + jlast.1 + 1 < Fintype.card (PointedWedgeVertex w) := by
      omega
    have hfin_last : (⟨Fintype.card (PointedWedgeVertex w) - 1, Nat.sub_lt h0_mw one_pos⟩ :
        Fin (Fintype.card (PointedWedgeVertex w))) =
        ⟨blockOffset V ilast + jlast.1 + 1, hltN⟩ :=
      Fin.ext hlast_eq.symm
    have hj1_lt : jlast.1 + 1 < Fintype.card (V ilast) := by have := jlast.isLt; omega
    have hadj_last : (T ilast).Adj (w ilast) (u ilast ⟨jlast.1 + 1, hj1_lt⟩) := by
      have hfin_i : (⟨jlast.1 + 1, hj1_lt⟩ : Fin (Fintype.card (V ilast))) =
          ⟨Fintype.card (V ilast) - 1,
            Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨w ilast⟩) one_pos⟩ := by
        apply Fin.ext
        change Fintype.card (V ilast) - 2 + 1 = Fintype.card (V ilast) - 1
        omega
      rw [hfin_i]
      exact (((isLowerBoundOrderEndpoints_def (T ilast) (u ilast)).mp
        ((isLowerBoundOrder_def (T ilast) (u ilast)).mp (hu ilast)).1).2.1
        (w ilast) (hw ilast)).2
    rw [hfin_last, multiWedgeOrder_apply_offset w u hu0 ilast jlast hltN,
      ← multiWedgeVertexMap_base w ilast, multiWedge_adj_map_map]
    exact hadj_last
  · intro w₁ w₂ hadj hW_pair
    exfalso
    have hw₁ : w₁ = none := by
      have : w₁ ∈ (multiWedge T w).weightCenterSet := by simp [hW_pair]
      rw [hW_mw, Set.mem_singleton_iff] at this; exact this
    have hw₂ : w₂ = none := by
      have : w₂ ∈ (multiWedge T w).weightCenterSet := by simp [hW_pair]
      rw [hW_mw, Set.mem_singleton_iff] at this; exact this
    exact hadj.ne (hw₁.trans hw₂.symm)
  · -- Note: uses `2 * centroidDist ≤ diam + 1` (paper line 242 stated `2α ≤ d` in passing).
    have hbound : ∀ x : Fin (Fintype.card (PointedWedgeVertex w)),
        2 * (multiWedge T w).centroidDist (U x) ≤ (multiWedge T w).diam + 1 := by
      intro x
      by_cases hx0 : x.1 = 0
      · have hx_eq : x = ⟨0, h0_mw⟩ := Fin.ext hx0
        rw [hx_eq, multiWedgeOrder_zero w u hu0 h0_mw, centroidDist_multiWedge_root hc hw]
        omega
      · obtain ⟨i, j, hx_val⟩ := exists_block_of_pos w (Nat.pos_of_ne_zero hx0)
        have hltN : blockOffset V i + j.1 + 1 < Fintype.card (PointedWedgeVertex w) := by
          have := x.isLt; omega
        have hx_eq : x = ⟨blockOffset V i + j.1 + 1, hltN⟩ := Fin.ext hx_val
        rw [hx_eq, multiWedgeOrder_apply_offset w u hu0 i j hltN,
          centroidDist_multiWedge_map hc hw i]
        have h2L := IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one
          (hT i) (hw i) (hu i) (u i ⟨j.1 + 1, by have := j.isLt; omega⟩)
        have hdiam := diam_le_multiWedge_diam hc i (w := w)
        omega
    intro l m hlm
    have hm_pos : 0 < m.1 := by have : l.1 < m.1 := hlm; omega
    obtain ⟨i₂, j₂, hm_val⟩ := exists_block_of_pos w hm_pos
    have hm_ltN : blockOffset V i₂ + j₂.1 + 1 < Fintype.card (PointedWedgeVertex w) := by
      have := m.isLt; omega
    have hm_eq : m = ⟨blockOffset V i₂ + j₂.1 + 1, hm_ltN⟩ := Fin.ext hm_val
    have hUm :
        U m = multiWedgeVertexMap w i₂ (u i₂ ⟨j₂.1 + 1, by have := j₂.isLt; omega⟩) := by
      rw [hm_eq, multiWedgeOrder_apply_offset w u hu0 i₂ j₂ hm_ltN]
    by_cases hl0 : l.1 = 0
    · have hl_eq : l = ⟨0, h0_mw⟩ := Fin.ext hl0
      have hUl : U l = none := by rw [hl_eq]; exact multiWedgeOrder_zero w u hu0 h0_mw
      by_cases hi₂0 : i₂.1 = 0
      · have hi₂_eq : i₂ = ⟨0, hk⟩ := Fin.ext hi₂0
        have hbo : blockOffset V i₂ = 0 := by rw [hi₂_eq]; exact blockOffset_zero V hk
        have hm_le : m.1 = j₂.1 + 1 := by omega
        refine lowerBoundOrderDist_same_block hT hw hu hlm i₂
          (a := ⟨0, Fintype.card_pos_iff.mpr ⟨w i₂⟩⟩)
          (b := ⟨j₂.1 + 1, by have := j₂.isLt; omega⟩)
          (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) fun t ht1 ht2 ↦ ?_
        have htN : t < Fintype.card (PointedWedgeVertex w) := lt_of_le_of_lt ht2 m.isLt
        have hti : (t - l.1) + 0 < Fintype.card (V i₂) := by have := j₂.isLt; omega
        refine ⟨htN, hti, ?_⟩
        by_cases ht0 : t = 0
        · subst ht0
          have ht_eq : (⟨0, htN⟩ : Fin (Fintype.card (PointedWedgeVertex w))) = ⟨0, h0_mw⟩ := rfl
          have hs_eq : (⟨(0 - l.1) + 0, hti⟩ : Fin (Fintype.card (V i₂))) =
              ⟨0, Fintype.card_pos_iff.mpr ⟨w i₂⟩⟩ := Fin.ext (by dsimp; omega)
          rw [ht_eq, multiWedgeOrder_zero w u hu0 h0_mw, hs_eq, hu0 i₂,
            multiWedgeVertexMap_base]
        · let jt : Fin (Fintype.card (V i₂) - 1) := ⟨t - 1, by have := j₂.isLt; omega⟩
          have ht_val : t = blockOffset V i₂ + jt.1 + 1 := by
            change t = blockOffset V i₂ + (t - 1) + 1; omega
          have ht_eq : (⟨t, htN⟩ : Fin (Fintype.card (PointedWedgeVertex w))) =
              ⟨blockOffset V i₂ + jt.1 + 1, by omega⟩ := Fin.ext ht_val
          have hs_eq : (⟨(t - l.1) + 0, hti⟩ : Fin (Fintype.card (V i₂))) =
              ⟨jt.1 + 1, by have := jt.isLt; omega⟩ := Fin.ext (by dsimp [jt]; omega)
          rw [ht_eq, multiWedgeOrder_apply_offset w u hu0 i₂ jt (by omega), hs_eq]
      · refine lowerBoundOrderDist_diff_block hc hw hbound hlm ?_
        rw [hUl, hUm, centroidDist_multiWedge_root hc hw, zero_add,
          centroidDist_multiWedge_map hc hw i₂,
          centroidDist_eq_dist_of_weightCenterSet_eq_singleton (hw i₂), dist_comm,
          multiWedge_dist_map_root (hc i₂)]
    · obtain ⟨i₁, j₁, hl_val⟩ := exists_block_of_pos w (Nat.pos_of_ne_zero hl0)
      have hl_ltN : blockOffset V i₁ + j₁.1 + 1 < Fintype.card (PointedWedgeVertex w) := by
        have := l.isLt; omega
      have hl_eq : l = ⟨blockOffset V i₁ + j₁.1 + 1, hl_ltN⟩ := Fin.ext hl_val
      have hUl :
          U l = multiWedgeVertexMap w i₁ (u i₁ ⟨j₁.1 + 1, by have := j₁.isLt; omega⟩) := by
        rw [hl_eq, multiWedgeOrder_apply_offset w u hu0 i₁ j₁ hl_ltN]
      have hi_le : i₁ ≤ i₂ := by
        by_contra hlt; rw [not_le] at hlt
        have hbo := blockOffset_add_le_of_lt V hlt
        have := j₂.isLt
        omega
      by_cases hi_eq : i₁ = i₂
      · subst hi_eq
        have hj_lt : j₁.1 < j₂.1 := by omega
        refine lowerBoundOrderDist_same_block hT hw hu hlm i₁
          (a := ⟨j₁.1 + 1, by have := j₁.isLt; omega⟩)
          (b := ⟨j₂.1 + 1, by have := j₂.isLt; omega⟩)
          (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) fun t ht1 ht2 ↦ ?_
        have htN : t < Fintype.card (PointedWedgeVertex w) := lt_of_le_of_lt ht2 m.isLt
        have hti : (t - l.1) + (j₁.1 + 1) < Fintype.card (V i₁) := by
          have := j₂.isLt; omega
        let jt : Fin (Fintype.card (V i₁) - 1) :=
          ⟨t - blockOffset V i₁ - 1, by have := j₂.isLt; omega⟩
        have ht_val : t = blockOffset V i₁ + jt.1 + 1 := by
          change t = blockOffset V i₁ + (t - blockOffset V i₁ - 1) + 1; omega
        have ht_eq : (⟨t, htN⟩ : Fin (Fintype.card (PointedWedgeVertex w))) =
            ⟨blockOffset V i₁ + jt.1 + 1, by omega⟩ := Fin.ext ht_val
        have hs_eq : (⟨(t - l.1) + (j₁.1 + 1), hti⟩ : Fin (Fintype.card (V i₁))) =
            ⟨jt.1 + 1, by have := jt.isLt; omega⟩ := Fin.ext (by dsimp [jt]; omega)
        refine ⟨htN, hti, ?_⟩
        rw [ht_eq, multiWedgeOrder_apply_offset w u hu0 i₁ jt (by omega), hs_eq]
      · refine lowerBoundOrderDist_diff_block hc hw hbound hlm ?_
        rw [hUl, hUm, multiWedge_dist_map_diff (hc i₁) (hc i₂) hi_eq,
          centroidDist_multiWedge_map hc hw i₁, centroidDist_multiWedge_map hc hw i₂,
          centroidDist_eq_dist_of_weightCenterSet_eq_singleton (hw i₁),
          centroidDist_eq_dist_of_weightCenterSet_eq_singleton (hw i₂)]

end LowerBoundOrder

/-! ### 3. Theorem 3.2 (`thm:Twk` and `rn:Twk`) -/

section MultiWedgeTheorem

/-- **Theorem 3.2 (`thm:Twk`, part 1)**: If `k ≥ 2` and every `T i` (`i : Fin k`) is a lower-bound
tree with unique weight center `w i`, then `multiWedge T w` is also a lower-bound tree. -/
theorem multiWedge_isLowerBoundTree {k : ℕ} (hk : 2 ≤ k) {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hlb : ∀ i : Fin k, IsLowerBoundTree (T i))
    (hw : ∀ i : Fin k, (T i).weightCenterSet = {w i}) :
    IsLowerBoundTree (multiWedge T w) := by
  have hk1 : 1 ≤ k := by omega
  have hT : ∀ i, (T i).IsTree := fun i ↦ ((isLowerBoundTree_def (T i)).mp (hlb i)).1
  have hrn : ∀ i, (T i).radioNumber (T i).diam = treeRadioLowerBound (T i) := fun i ↦
    ((isLowerBoundTree_def (T i)).mp (hlb i)).2
  have hu_ex : ∀ i, ∃ u : Fin (Fintype.card (V i)) ≃ V i, IsLowerBoundOrder (T i) u :=
    fun i ↦ by
      have := (hlb i).nontrivial
      exact (IsTree.radioNumber_eq_treeRadioLowerBound_iff (hT i)).mp (hrn i)
  choose u hu using hu_ex
  have hlb_mw := multiWedgeOrder_isLowerBoundOrder hk1 hT hw hu
  have hT_mw : (multiWedge T w).IsTree := multiWedge_isTree_iff.mpr hT
  exact (isLowerBoundTree_def (multiWedge T w)).mpr
    ⟨hT_mw, (IsTree.isRadioLabeling_of_lowerBoundOrder hT_mw hlb_mw).2.2⟩

/-- **Theorem 3.2 (`rn:Twk`, additive form)**: Under the hypotheses of
`multiWedge_isLowerBoundTree`,
`rn(T_{w_k}) + k = ∑ i, (rn(T i) + (|V i| - 1) * (diam(T_{w_k}) - diam(T i))) + 1`. -/
theorem radioNumber_multiWedge_add {k : ℕ} (hk : 2 ≤ k) {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hlb : ∀ i : Fin k, IsLowerBoundTree (T i))
    (hw : ∀ i : Fin k, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).radioNumber (multiWedge T w).diam + k =
      (∑ i : Fin k, ((T i).radioNumber (T i).diam +
        (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam))) + 1 := by
  have hT : ∀ i, (T i).IsTree := fun i ↦ ((isLowerBoundTree_def (T i)).mp (hlb i)).1
  have hrn : ∀ i, (T i).radioNumber (T i).diam = treeRadioLowerBound (T i) := fun i ↦
    ((isLowerBoundTree_def (T i)).mp (hlb i)).2
  have hc : ∀ i, (T i).Connected := fun i ↦ (hT i).connected
  have hmw := multiWedge_isLowerBoundTree hk hlb hw
  have hi_eq : ∀ i : Fin k,
      (T i).radioNumber (T i).diam + 2 * (T i).totalCentroidDist =
        (Fintype.card (V i) - 1) * ((T i).diam + 1) + 1 :=
    fun i ↦ by
      have hle := two_mul_totalCentroidDist_le_of_singleton_lowerBound (hT i) (hw i) (hrn i)
      have hlb_i := hrn i
      rw [treeRadioLowerBound_def,
        centerParity_eq_one_of_weightCenterSet_eq_singleton (hw i)] at hlb_i
      omega
  have htot_mw := totalCentroidDist_multiWedge hc hw (T := T)
  have hcard_mw := sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w
  have hle_mw : 2 * (multiWedge T w).totalCentroidDist ≤
      (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) := by
    calc
      2 * (multiWedge T w).totalCentroidDist = ∑ i : Fin k, 2 * (T i).totalCentroidDist := by
            rw [htot_mw, Finset.mul_sum]
      _ ≤ ∑ i : Fin k, (Fintype.card (V i) - 1) * ((T i).diam + 1) :=
            Finset.sum_le_sum fun i _ ↦
              two_mul_totalCentroidDist_le_of_singleton_lowerBound (hT i) (hw i) (hrn i)
      _ ≤ ∑ i : Fin k, (Fintype.card (V i) - 1) * ((multiWedge T w).diam + 1) :=
            Finset.sum_le_sum fun i _ ↦
              Nat.mul_le_mul_left _ (Nat.succ_le_succ (diam_le_multiWedge_diam hc i))
      _ = (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) := by
            rw [← Finset.sum_mul]; congr 1; omega
  have hmw_eq :
      (multiWedge T w).radioNumber (multiWedge T w).diam +
          2 * (multiWedge T w).totalCentroidDist =
        (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) + 1 := by
    have hlb_mw := ((isLowerBoundTree_def (multiWedge T w)).mp hmw).2
    rw [treeRadioLowerBound_def, centerParity_multiWedge hc hw] at hlb_mw
    omega
  have hsum_card : (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) =
      ∑ i : Fin k, ((Fintype.card (V i) - 1) * ((T i).diam + 1) +
        (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam)) := by
    have hsub :
        Fintype.card (PointedWedgeVertex w) - 1 = ∑ i : Fin k, (Fintype.card (V i) - 1) := by
      omega
    rw [hsub, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : (T i).diam ≤ (multiWedge T w).diam := diam_le_multiWedge_diam hc i
    have hsplit : (multiWedge T w).diam + 1 =
        ((T i).diam + 1) + ((multiWedge T w).diam - (T i).diam) := by omega
    rw [hsplit, mul_add]
  have hsum_main :
      (∑ i : Fin k, ((T i).radioNumber (T i).diam +
        (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam))) +
        2 * (multiWedge T w).totalCentroidDist =
      (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) + k := by
    calc
      (∑ i : Fin k, ((T i).radioNumber (T i).diam +
          (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam))) +
          2 * (multiWedge T w).totalCentroidDist
          = ∑ i : Fin k, ((T i).radioNumber (T i).diam + 2 * (T i).totalCentroidDist +
              (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam)) := by
            rw [htot_mw, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin k, ((Fintype.card (V i) - 1) * ((T i).diam + 1) +
            (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam) + 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hi_eq i]; ring
      _ = (Fintype.card (PointedWedgeVertex w) - 1) * ((multiWedge T w).diam + 1) + k := by
            rw [Finset.sum_add_distrib, ← hsum_card, Finset.sum_const, Finset.card_fin,
              smul_eq_mul, mul_one]
  omega

/-- **Theorem 3.2 (`rn:Twk`)**: If `k ≥ 2` and each `T i` (`i : Fin k`) is a lower-bound tree
with unique weight center `w i`, then
`rn(T_{w_k}) = ∑ i, (rn(T i) + (|V i| - 1) * (diam(T_{w_k}) - diam(T i))) - k + 1`. -/
theorem radioNumber_multiWedge {k : ℕ} (hk : 2 ≤ k) {V : Fin k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hlb : ∀ i : Fin k, IsLowerBoundTree (T i))
    (hw : ∀ i : Fin k, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).radioNumber (multiWedge T w).diam =
      (∑ i : Fin k, ((T i).radioNumber (T i).diam +
        (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam))) - k + 1 := by
  have hadd := radioNumber_multiWedge_add hk hlb hw
  have hpos_i : ∀ i : Fin k, 1 ≤ (T i).radioNumber (T i).diam := fun i ↦ by
    have hlb_i_pair := (isLowerBoundTree_def (T i)).mp (hlb i)
    have hle := two_mul_totalCentroidDist_le_of_singleton_lowerBound
      hlb_i_pair.1 (hw i) hlb_i_pair.2
    have hlb_i := hlb_i_pair.2
    rw [treeRadioLowerBound_def,
      centerParity_eq_one_of_weightCenterSet_eq_singleton (hw i)] at hlb_i
    omega
  have hk_le : k ≤ ∑ i : Fin k,
      ((T i).radioNumber (T i).diam +
        (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam)) := by
    calc
      k = ∑ _i : Fin k, 1 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin k, ((T i).radioNumber (T i).diam +
            (Fintype.card (V i) - 1) * ((multiWedge T w).diam - (T i).diam)) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_add_right_of_le (hpos_i i)
  omega

end MultiWedgeTheorem

end Papers.arxiv_2303_06432
