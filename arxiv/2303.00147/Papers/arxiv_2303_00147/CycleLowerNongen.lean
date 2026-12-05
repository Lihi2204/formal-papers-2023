module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PathRadial
public import Papers.arxiv_2303_00147.PathLower
public import Papers.arxiv_2303_00147.BridgeGeometry
public import Papers.arxiv_2303_00147.CycleLowerVisible
public import Papers.arxiv_2303_00147.CycleLowerNongenHelpers

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Hamiltonian Paths Under Bounded Collinearity (`lem:nongen`, Section 4.2)

Formalizes Lemma `lem:nongen` of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"* (Section 4.2, L454–483):

* `bridge_case3_left_split`: Case 3 radial split of a large collinear bridge (`4 ≤ |E_A|`),
  visibility apex extraction, and product-size gluing onto recursive paths of the remainder.
* `exists_exp_hamPaths_endpoints_of_few_collinear` (`lem:nongen`): any finite planar point set `S`
  with at most `|S| / 6` points on any line and any hull vertex `p ∈ hullVertices S` admits singly
  exponentially many non-crossing Hamiltonian paths starting at other hull vertices and ending at
  `p`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Case-3 Radial Split and Product Gluing -/

/-- Helper: reflecting the first two arguments of `orient2D` via `reflX` swaps them and reflects
the third argument. -/
private lemma orient2D_reflX_ab (u v w : EuclideanSpace ℝ (Fin 2)) :
    orient2D (reflX u) (reflX v) w = orient2D v u (reflX w) := by
  conv_lhs => rw [← reflX_involutive w]
  rw [orient2D_reflX, orient2D_swap_ab, neg_neg]

/-- Helper for `bridge_case3_left_split`: finds an apex hull vertex `q₁ ∈ hullVertices X` strictly
above the new bridge line `a'_far → b'_far` seeing the entire segment `[a'_far, b'_far]`. -/
private lemma bridge_case3_left_apex {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (s : ℝ)
    {A' B' X Y : Finset (EuclideanSpace ℝ (Fin 2))}
    {a_far b_far a'_far b'_far : EuclideanSpace ℝ (Fin 2)}
    (hAc : ∀ u ∈ A', cutFunc p b p s u < 0) (hBc : ∀ v ∈ B', 0 < cutFunc p b p s v)
    (hafA : a_far ∈ A') (hbfB : b_far ∈ B') (haf'_A : a'_far ∈ A') (hbf' : b'_far ∈ B')
    (haf'_bf' : a'_far ≠ b'_far) (ha_X : a_far ∈ X)
    (hX_sub : X ⊆ A') (haf'_Y : a'_far ∈ Y) (hbf'_Y : b'_far ∈ Y)
    (hsupp : ∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0)
    (hsupp' : ∀ w ∈ Y, orient2D a'_far b'_far w ≤ 0) (hbf_Y : b_far ∈ Y)
    (hmax : ∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_far b_far)
    (ha'_lt : orient2D a_far b_far a'_far < 0)
    (hdisj_XY : Disjoint (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ q₁ ∈ hullVertices X, 0 < orient2D a'_far b'_far q₁ ∧
      convexHull ℝ ({a'_far, b'_far, q₁} : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) = {q₁} := by
  have hleft_only : ∀ z ∈ convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))),
      orient2D a'_far b'_far z = 0 → lineProj a'_far b'_far z < 0 := by
    intro z hzX hz0
    have hz_cut : cutFunc p b p s z < 0 :=
      convexHull_min (t := {w | cutFunc p b p s w < 0})
        (fun w hw ↦ hAc w (hX_sub (Finset.mem_coe.mp hw)))
        (fun u hu v hv t₁ t₂ ht₁ ht₂ hsum ↦ by
          change cutFunc p b p s (t₁ • u + t₂ • v) < 0
          rw [cutFunc_combo p b p s u v hsum]
          have hu' : cutFunc p b p s u < 0 := hu
          have hv' : cutFunc p b p s v < 0 := hv
          rcases eq_or_lt_of_le ht₁ with rfl | ht1p
          · nlinarith only [ht₂, hsum, hv']
          · nlinarith only [ht1p, ht₂, hu', hv'])
        hzX
    have hlt_ca : cutFunc p b p s z < cutFunc p b p s a'_far := by
      by_contra hge; push Not at hge
      have hseg : z ∈ segment ℝ a'_far b'_far :=
        mem_segment_of_orient2D_zero_of_cutFunc_between
          (by linarith [hAc a'_far haf'_A, hBc b'_far hbf']) hz0 hge
          (by linarith [hBc b'_far hbf'])
      have hzY : z ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr haf'_Y))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbf'_Y)) hseg
      exact Set.disjoint_left.mp hdisj_XY hzX hzY
    have hproj_c : (cutFunc p b p s b'_far - cutFunc p b p s a'_far) *
        (lineProj a'_far b'_far z - lineProj a'_far b'_far a'_far) =
        ((b'_far 0 - a'_far 0) ^ 2 + (b'_far 1 - a'_far 1) ^ 2) *
          (cutFunc p b p s z - cutFunc p b p s a'_far) := by
      have hcz : cutFunc p b p s z - cutFunc p b p s a'_far =
          ((b 0 - p 0) + s * (b 1 - p 1)) * (z 0 - a'_far 0) +
          ((b 1 - p 1) - s * (b 0 - p 0)) * (z 1 - a'_far 1) := by
        simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
      have hcab : cutFunc p b p s b'_far - cutFunc p b p s a'_far =
          ((b 0 - p 0) + s * (b 1 - p 1)) * (b'_far 0 - a'_far 0) +
          ((b 1 - p 1) - s * (b 0 - p 0)) * (b'_far 1 - a'_far 1) := by
        simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
      rw [hcz, hcab, lineProj_eq, lineProj_eq]; rw [orient2D_eq] at hz0
      linear_combination
        (((b 0 - p 0) + s * (b 1 - p 1)) * (b'_far 1 - a'_far 1) -
          ((b 1 - p 1) - s * (b 0 - p 0)) * (b'_far 0 - a'_far 0)) * hz0
    have hp0 : lineProj a'_far b'_far a'_far = 0 := by rw [lineProj_eq]; ring
    rw [hp0, sub_zero] at hproj_c
    have hD' : 0 < (b'_far 0 - a'_far 0) ^ 2 + (b'_far 1 - a'_far 1) ^ 2 := by
      by_contra h0; push Not at h0
      exact haf'_bf' (eq_of_coord_eq
        (by nlinarith only [h0, sq_nonneg (b'_far 0 - a'_far 0), sq_nonneg (b'_far 1 - a'_far 1)])
        (by nlinarith only [h0, sq_nonneg (b'_far 0 - a'_far 0),
          sq_nonneg (b'_far 1 - a'_far 1)])).symm
    have hden' : 0 < cutFunc p b p s b'_far - cutFunc p b p s a'_far := by
      linarith [hAc a'_far haf'_A, hBc b'_far hbf']
    nlinarith only [hproj_c, hD', hden', hlt_ca]
  have hpos_ex : ∃ w ∈ X, 0 < orient2D a'_far b'_far w := by
    refine ⟨a_far, ha_X, ?_⟩
    have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
      by_contra h0; push Not at h0
      exact hpb (eq_of_coord_eq
        (by nlinarith only [h0, sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
        (by nlinarith only [h0, sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
    have hdrop : bridgeHeight p b s a'_far b'_far < bridgeHeight p b s a_far b_far := by
      have hle := hmax a'_far haf'_A b'_far hbf'
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hcr := bridgeCross_props (hAc a'_far haf'_A) (hBc b'_far hbf')
      have hid := orient2D_bridgeCross_eq (hAc a'_far haf'_A) (hBc b'_far hbf')
        (hAc a_far hafA) (hBc b_far hbfB)
      rw [heq, sub_self, mul_zero] at hid
      have hcr0 : orient2D a_far b_far (bridgeCross p b s a'_far b'_far) = 0 :=
        (mul_eq_zero.mp hid).resolve_left hD.ne'
      obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hcr.1
      rw [← hcomb, orient2D_combo a_far b_far a'_far b'_far hsum] at hcr0
      have hb'_le : orient2D a_far b_far b'_far ≤ 0 :=
        hsupp b'_far (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbf'))
      nlinarith only [ht₁, ht₂, ha'_lt, hb'_le, hcr0]
    have hid := orient2D_bridgeCross_eq (hAc a_far hafA) (hBc b_far hbfB)
      (hAc a'_far haf'_A) (hBc b'_far hbf')
    have hden' : 0 < cutFunc p b p s b'_far - cutFunc p b p s a'_far := by
      linarith [hAc a'_far haf'_A, hBc b'_far hbf']
    have hcr_pos : 0 < orient2D a'_far b'_far (bridgeCross p b s a_far b_far) := by
      have hmul := mul_pos hden' (sub_pos.mpr hdrop)
      nlinarith only [hD, hid, hmul]
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ :=
      (bridgeCross_props (hAc a_far hafA) (hBc b_far hbfB)).1
    rw [← hcomb, orient2D_combo a'_far b'_far a_far b_far hsum] at hcr_pos
    have hbf_le : orient2D a'_far b'_far b_far ≤ 0 := hsupp' b_far hbf_Y
    nlinarith only [ht₁, ht₂, hcr_pos, hbf_le]
  exact exists_apex_hullVertex_seeing_segment haf'_bf' hleft_only hpos_ex

/-- Helper for `bridge_case3_left_split`: glues a Hamiltonian path `l_X` of `X` ending at `q₁`
to a Hamiltonian path `l_Y` of `Y = insert p (A'' ∪ B')` starting on the bridge line
`a'_far → b'_far`. -/
private lemma bridge_case3_left_glue {p b : EuclideanSpace ℝ (Fin 2)} (s : ℝ)
    {A' B' A'' X Y : Finset (EuclideanSpace ℝ (Fin 2))}
    {a'_far b'_far q₁ v' : EuclideanSpace ℝ (Fin 2)}
    {l_X l_Y : List (EuclideanSpace ℝ (Fin 2))}
    (hAc : ∀ u ∈ A', cutFunc p b p s u < 0) (hBc : ∀ v ∈ B', 0 < cutFunc p b p s v)
    (hA''_sub : A'' ⊆ A') (haf' : a'_far ∈ A'') (hbf' : b'_far ∈ B')
    (hsupp' : ∀ w ∈ Y, orient2D a'_far b'_far w ≤ 0)
    (hEA'_lo : ∀ u ∈ A'', orient2D a'_far b'_far u = 0 →
      cutFunc p b p s a'_far ≤ cutFunc p b p s u)
    (hEB'_hi : ∀ v ∈ B', orient2D a'_far b'_far v = 0 →
      cutFunc p b p s v ≤ cutFunc p b p s b'_far)
    (hq₁_pos : 0 < orient2D a'_far b'_far q₁)
    (hq₁_vis : convexHull ℝ ({a'_far, b'_far, q₁} : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) = {q₁})
    (hdisj_XY : Disjoint (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2)))))
    (hunion : X ∪ Y = insert p (A' ∪ B'))
    (hham_X : IsHamiltonianPathSeq X l_X) (hl_Y : IsHamiltonianPathSeq Y l_Y)
    (hl_X_last : l_X.getLast? = some q₁) (hl_Y_head : l_Y.head? = some v')
    (hv'AB : v' ∈ A'' ∪ B') (hv'0 : orient2D a'_far b'_far v' = 0) :
    IsHamiltonianPathSeq (insert p (A' ∪ B')) (l_X ++ l_Y) := by
  have hv'_seg : v' ∈ segment ℝ a'_far b'_far := by
    refine mem_segment_of_orient2D_zero_of_cutFunc_between
      (by linarith [hAc a'_far (hA''_sub haf'), hBc b'_far hbf']) hv'0 ?_ ?_
    · rcases Finset.mem_union.mp hv'AB with h | h
      · exact hEA'_lo v' h hv'0
      · linarith [hAc a'_far (hA''_sub haf'), hBc v' h]
    · rcases Finset.mem_union.mp hv'AB with h | h
      · linarith [hAc v' (hA''_sub h), hBc b'_far hbf']
      · exact hEB'_hi v' h hv'0
  have hseg1 : segment ℝ q₁ v' ∩ convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {q₁} := by
    intro z ⟨hz_seg, hzX⟩
    have hv'_tri : v' ∈ convexHull ℝ ({a'_far, b'_far, q₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hv'_seg
    have hz_tri : z ∈ convexHull ℝ ({a'_far, b'_far, q₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hv'_tri hz_seg
    have hmem : z ∈ convexHull ℝ ({a'_far, b'_far, q₁} : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) := ⟨hz_tri, hzX⟩
    rw [hq₁_vis] at hmem; exact hmem
  have hseg2 : segment ℝ q₁ v' ∩ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {v'} := by
    intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hzY⟩
    rw [← hcomb] at hzY ⊢
    have hz_le : orient2D a'_far b'_far (t₁ • q₁ + t₂ • v') ≤ 0 :=
      convexHull_min (fun w hw ↦ hsupp' w (Finset.mem_coe.mp hw))
        (convex_orient2D_nonpos a'_far b'_far) hzY
    rw [orient2D_combo a'_far b'_far q₁ v' hsum, hv'0] at hz_le
    have ht1_0 : t₁ = 0 := by nlinarith only [ht₁, hq₁_pos, hz_le]
    have ht2_1 : t₂ = 1 := by linarith
    simp [ht1_0, ht2_1]
  have hnc := isNoncrossingPathSeq_append_bridge (isHamiltonianPathSeq_iff.mp hham_X).2.1
    (isHamiltonianPathSeq_iff.mp hl_Y).2.1 hl_X_last hl_Y_head hdisj_XY hseg1 hseg2
  have hdisj_set : Disjoint X Y := Finset.disjoint_left.mpr fun z h1 h2 ↦
    Set.disjoint_left.mp hdisj_XY (subset_convexHull ℝ _ (Finset.mem_coe.mpr h1))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr h2))
  rw [hunion] at hnc
  refine isHamiltonianPathSeq_iff.mpr
    ⟨by simp [(isHamiltonianPathSeq_iff.mp hham_X).1], hnc, ?_⟩
  rw [List.length_append, (isHamiltonianPathSeq_iff.mp hham_X).2.2,
    (isHamiltonianPathSeq_iff.mp hl_Y).2.2, ← Finset.card_union_of_disjoint hdisj_set, hunion]

/-- Helper: Case 3 split when `4 ≤ |E_A|` and `2 * |E_A| < |A'|`. Produces a disjoint remainder
`A'' ⊂ A'` with `A''.card = A'.card - 2 * E_A.card` (`A''.Nonempty`), a supporting bridge
`(a'_far, b'_far)` of `(A'', B')`, and a Finset `L_X` of at least
`Real.exp ((Real.log 2 / 6) * E_A.card)` Hamiltonian paths of `X = A' \ A''` (all of length
`2 * E_A.card`, starting on `E_A` and ending at an apex `q₁`) such that `l_X ++ l_Y` is a
Hamiltonian path of `insert p (A' ∪ B')` for EVERY `l_X ∈ L_X` and EVERY Hamiltonian path `l_Y`
of `insert p (A'' ∪ B')` starting on the bridge line `a'_far → b'_far`. -/
private lemma bridge_case3_left_split {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (s : ℝ)
    {A' B' : Finset (EuclideanSpace ℝ (Fin 2))} (hB_ne : B'.Nonempty)
    (hAy : ∀ u ∈ A', 0 < orient2D p b u) (hBy : ∀ v ∈ B', 0 < orient2D p b v)
    (hAc : ∀ u ∈ A', cutFunc p b p s u < 0) (hBc : ∀ v ∈ B', 0 < cutFunc p b p s v)
    {a_far b_far : EuclideanSpace ℝ (Fin 2)}
    (hafA : a_far ∈ A') (hbfB : b_far ∈ B')
    (hsupp : ∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0)
    (hmax : ∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_far b_far)
    (hEA4 : 4 ≤ (A'.filter (fun u ↦ orient2D a_far b_far u = 0)).card)
    (hA_big : 2 * (A'.filter (fun u ↦ orient2D a_far b_far u = 0)).card < A'.card) :
    let E_A := A'.filter (fun u ↦ orient2D a_far b_far u = 0)
    ∃ (A'' : Finset (EuclideanSpace ℝ (Fin 2)))
      (a'_far a'_near b'_near b'_far : EuclideanSpace ℝ (Fin 2))
      (L_X : Finset (List (EuclideanSpace ℝ (Fin 2)))),
      A'' ⊆ A' ∧ A''.card = A'.card - 2 * E_A.card ∧ A''.Nonempty ∧
      a'_far ∈ A'' ∧ a'_near ∈ A'' ∧ b'_near ∈ B' ∧ b'_far ∈ B' ∧
      orient2D a'_far b'_far a'_near = 0 ∧ orient2D a'_far b'_far b'_near = 0 ∧
      (∀ w ∈ insert p (A'' ∪ B'), orient2D a'_far b'_far w ≤ 0) ∧
      a'_far ∈ hullVertices (insert p (A'' ∪ B')) ∧
      b'_far ∈ hullVertices (insert p (A'' ∪ B')) ∧
      (∀ u ∈ A'', orient2D a'_far b'_far u = 0 →
        cutFunc p b p s a'_far ≤ cutFunc p b p s u ∧
        cutFunc p b p s u ≤ cutFunc p b p s a'_near) ∧
      (∀ v ∈ B', orient2D a'_far b'_far v = 0 →
        cutFunc p b p s b'_near ≤ cutFunc p b p s v ∧
        cutFunc p b p s v ≤ cutFunc p b p s b'_far) ∧
      (∀ u ∈ A'', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a'_far b'_far) ∧
      Real.exp ((Real.log 2 / 6) * (E_A.card : ℝ)) ≤ (L_X.card : ℝ) ∧
      (∀ l_X ∈ L_X, l_X.length = 2 * E_A.card ∧
        ∃ v ∈ E_A, l_X.head? = some v) ∧
      ∀ l_X ∈ L_X, ∀ l_Y : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (insert p (A'' ∪ B')) l_Y →
        (∃ v' ∈ A'' ∪ B', l_Y.head? = some v' ∧ orient2D a'_far b'_far v' = 0) →
        IsHamiltonianPathSeq (insert p (A' ∪ B')) (l_X ++ l_Y) := by
  classical
  intro E_A
  let x := E_A.card
  let U_rem := A' \ E_A
  have hEA_sub : E_A ⊆ A' := Finset.filter_subset _ _
  have hU_card : U_rem.card = A'.card - x := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEA_sub]
  have hU_pos : ∀ u ∈ U_rem, 0 < orient2D b_far a_far u := by
    intro u hu
    have huA : u ∈ A' := (Finset.mem_sdiff.mp hu).1
    have hu0 : orient2D a_far b_far u ≠ 0 := fun h0 ↦
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huA, h0⟩)
    rw [orient2D_swap_ab]
    have hle := hsupp u (Finset.mem_insert_of_mem (Finset.mem_union_left _ huA))
    linarith [lt_of_le_of_ne hle hu0]
  have haf_bf : a_far ≠ b_far := fun h ↦ by linarith [hAc a_far hafA, h ▸ hBc b_far hbfB]
  let r := bridgeCross p b s a_far b_far
  have hr_props := bridgeCross_props (hAc a_far hafA) (hBc b_far hbfB)
  have hr_or0 : orient2D a_far b_far r = 0 := by
    obtain ⟨t₁, t₂, _, _, hsum, hcomb⟩ := hr_props.1
    dsimp only [r]
    rw [← hcomb, orient2D_combo a_far b_far a_far b_far hsum, orient2D_self_outer,
      orient2D_self_right]; ring
  have hr_or0' : orient2D b_far a_far r = 0 := by rw [orient2D_swap_ab, hr_or0, neg_zero]
  let m := U_rem.card - x
  have hm1 : 1 ≤ m := by dsimp only [m, x, E_A] at *; omega
  have hmU : m ≤ U_rem.card := by omega
  obtain ⟨A'', X_off, s₂, y₀, hAX_un, hAX_disj, hA''_card, hy₀_pos, hA''_cut, hX_cut, _⟩ :=
    exists_radial_split (a := b_far) (b := a_far) (p := r) haf_bf.symm hU_pos hm1 hmU
  have hX_off_card : X_off.card = x := by
    have := Finset.card_union_of_disjoint hAX_disj; rw [hAX_un, hA''_card] at this; omega
  have hA''_sub : A'' ⊆ A' :=
    fun u hu ↦ (Finset.mem_sdiff.mp (hAX_un ▸ Finset.mem_union_left _ hu)).1
  have hX_off_sub : X_off ⊆ A' :=
    fun u hu ↦ (Finset.mem_sdiff.mp (hAX_un ▸ Finset.mem_union_right _ hu)).1
  have hA''_ne : A''.Nonempty := Finset.card_pos.mp (by omega)
  let X := E_A ∪ X_off
  let Y := insert p (A'' ∪ B')
  have hEA_X_disj : Disjoint E_A X_off := Finset.disjoint_left.mpr fun u h1 h2 ↦
    (Finset.mem_sdiff.mp (hAX_un ▸ Finset.mem_union_right _ h2)).2 h1
  have hX_card : X.card = 2 * x := by
    rw [Finset.card_union_of_disjoint hEA_X_disj, hX_off_card]; omega
  -- Helper identity: on `{orient2D a_far b_far = 0}`, `lineProj b_far a_far z - lineProj b_far
  -- a_far r`
  -- is negatively proportional to `cutFunc p b p s z`.
  have hcab_pos : 0 < cutFunc p b p s b_far - cutFunc p b p s a_far := by
    linarith [hAc a_far hafA, hBc b_far hbfB]
  have hDab : 0 < (b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2 := by
    by_contra h0; push Not at h0
    exact haf_bf (eq_of_coord_eq
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])).symm
  have hproj_r : ∀ z : EuclideanSpace ℝ (Fin 2), orient2D a_far b_far z = 0 →
      (cutFunc p b p s b_far - cutFunc p b p s a_far) *
        (lineProj b_far a_far z - lineProj b_far a_far r) =
      -((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) * cutFunc p b p s z := by
    intro z hz0
    have hcz : cutFunc p b p s z - cutFunc p b p s r =
        ((b 0 - p 0) + s * (b 1 - p 1)) * (z 0 - r 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (z 1 - r 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    have hcab : cutFunc p b p s b_far - cutFunc p b p s a_far =
        ((b 0 - p 0) + s * (b 1 - p 1)) * (b_far 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    have hcr0 := hr_props.2.1
    rw [hcr0, sub_zero] at hcz
    rw [hcz, hcab, lineProj_eq, lineProj_eq]
    have hzr : (b_far 0 - a_far 0) * (z 1 - r 1) - (b_far 1 - a_far 1) * (z 0 - r 0) = 0 := by
      rw [orient2D_eq] at hz0 hr_or0; linarith
    linear_combination
      -(((b 0 - p 0) + s * (b 1 - p 1)) * (b_far 1 - a_far 1) -
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 0 - a_far 0)) * hzr
  -- Show `0 < cutFunc b_far a_far r s₂` on `E_A` and `cutFunc b_far a_far r s₂ < 0` on `insert p
  -- B'`.
  have hEA_cut2 : ∀ u ∈ E_A, 0 < cutFunc b_far a_far r s₂ u := by
    intro u hu
    obtain ⟨huA, hu0⟩ := Finset.mem_filter.mp hu
    rw [cutFunc_eq, orient2D_swap_ab, hu0, neg_zero, mul_zero, sub_zero]
    have hpr := hproj_r u hu0
    have hcu := hAc u huA
    nlinarith
  have hpB_cut2 : ∀ w ∈ insert p B', cutFunc b_far a_far r s₂ w < 0 := by
    obtain ⟨u₁, hu₁⟩ := hA''_ne
    have hu₁_y : 0 < orient2D b_far a_far u₁ := hU_pos u₁ (hAX_un ▸ Finset.mem_union_left _ hu₁)
    have hu₁_c : cutFunc p b p s u₁ < 0 := hAc u₁ (hA''_sub hu₁)
    have hu₁_sl : raySlope b_far a_far r u₁ ≤ s₂ := by
      have hmul : cutFunc b_far a_far r s₂ u₁ =
          orient2D b_far a_far u₁ * (raySlope b_far a_far r u₁ - s₂) := by
        rw [cutFunc_eq, raySlope_eq]; field_simp [hu₁_y.ne']
      rcases hA''_cut u₁ hu₁ with h | ⟨h, _⟩ <;> nlinarith
    intro w hw
    have hw_c : 0 ≤ cutFunc p b p s w := by
      rcases Finset.mem_insert.mp hw with rfl | hwB
      · rw [cutFunc_eq, orient2D_self_outer]; ring_nf; exact le_rfl
      · exact (hBc w hwB).le
    have hw_le : orient2D a_far b_far w ≤ 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hwB
      · exact hsupp w (Finset.mem_insert_self w _)
      · exact hsupp w (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwB))
    rcases eq_or_lt_of_le hw_le with hw0 | hw_lt
    · -- `w ∈ E_B` (since `orient2D a_far b_far p < 0`)!
      have hw_c_pos : 0 < cutFunc p b p s w := by
        rcases Finset.mem_insert.mp hw with rfl | hwB
        · exfalso
          linarith [orient2D_bridge_p_neg hpb (hAy a_far hafA) (hBy b_far hbfB)
            (hAc a_far hafA) (hBc b_far hbfB)]
        · exact hBc w hwB
      rw [cutFunc_eq, orient2D_swap_ab, hw0, neg_zero, mul_zero, sub_zero]
      have hpr := hproj_r w hw0
      nlinarith
    · -- `0 < orient2D b_far a_far w`: use exact 2×2 determinant identity!
      have hw_y : 0 < orient2D b_far a_far w := by rw [orient2D_swap_ab]; linarith
      have hdet : (cutFunc p b p s b_far - cutFunc p b p s a_far) * orient2D r u₁ w =
          (cutFunc p b p s u₁ - cutFunc p b p s r) * (orient2D a_far b_far w -
            orient2D a_far b_far r) -
          (orient2D a_far b_far u₁ - orient2D a_far b_far r) * (cutFunc p b p s w -
            cutFunc p b p s r) := by
        simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
      rw [hr_props.2.1, hr_or0, sub_zero, sub_zero, sub_zero, sub_zero] at hdet
      have hu₁_lt : orient2D a_far b_far u₁ < 0 := by rw [orient2D_swap_ab] at hu₁_y; linarith
      have hor_pos : 0 < orient2D r u₁ w := by
        have h1 : 0 < cutFunc p b p s u₁ * orient2D a_far b_far w :=
          mul_pos_of_neg_of_neg hu₁_c hw_lt
        have h2 : 0 ≤ -(orient2D a_far b_far u₁ * cutFunc p b p s w) := by nlinarith
        nlinarith
      have hrel := orient2D_eq_raySlope_sub (a := b_far) (b := a_far) (p := r) hr_or0'
        hu₁_y.ne' hw_y.ne'
      have hsl_lt : raySlope b_far a_far r w < raySlope b_far a_far r u₁ := by
        have hpos_m : 0 < orient2D b_far a_far u₁ * orient2D b_far a_far w := mul_pos hu₁_y hw_y
        have hDba : 0 < (a_far 0 - b_far 0) ^ 2 + (a_far 1 - b_far 1) ^ 2 := by linarith
        nlinarith
      have hmul_w : cutFunc b_far a_far r s₂ w =
          orient2D b_far a_far w * (raySlope b_far a_far r w - s₂) := by
        rw [cutFunc_eq, raySlope_eq]; field_simp [hw_y.ne']
      rw [hmul_w]; nlinarith
  -- Convex hull separation `Disjoint (convexHull ℝ X) (convexHull ℝ Y)`!
  have hch_X_ge : ∀ z ∈ convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))),
      0 < cutFunc b_far a_far r s₂ z ∨
        (cutFunc b_far a_far r s₂ z = 0 ∧ y₀ < orient2D b_far a_far z) :=
    convexHull_min (fun z hz ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
      · exact Or.inl (hEA_cut2 z h)
      · exact hX_cut z h) (convex_cutFunc_ge b_far a_far r s₂ y₀)
  have hch_Y_le : ∀ z ∈ convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2))),
      cutFunc b_far a_far r s₂ z < 0 ∨
        (cutFunc b_far a_far r s₂ z = 0 ∧ orient2D b_far a_far z ≤ y₀) :=
    convexHull_min (fun z hz ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
      · exact Or.inl (hpB_cut2 z (Finset.mem_insert_self z _))
      · rcases Finset.mem_union.mp hz' with h | h
        · exact hA''_cut z h
        · exact Or.inl (hpB_cut2 z (Finset.mem_insert_of_mem h)))
      (convex_cutFunc_le b_far a_far r s₂ y₀)
  have hdisj_XY : Disjoint (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (Y : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases hch_X_ge z hz1 with h1 | ⟨h1, hy1⟩ <;>
      rcases hch_Y_le z hz2 with h2 | ⟨h2, hy2⟩ <;> linarith
  -- Supporting bridge of `(A'', B')`.
  obtain ⟨a'_far, a'_near, b'_near, b'_far, haf', han', hbn', hbf', haf'_bf', _, han'0, hbn'0,
      hsupp', haf'_hv, hbf'_hv, hEA'_rng, hEB'_rng, hmax'⟩ :=
    exists_bridge_edge hpb s hA''_ne hB_ne
      (fun u hu ↦ hAy u (hA''_sub hu)) hBy (fun u hu ↦ hAc u (hA''_sub hu)) hBc
  -- Verify `exists_apex_hullVertex_seeing_segment` hypotheses for `(X, a'_far, b'_far)`!
  obtain ⟨q₁, hq₁_hv, hq₁_pos, hq₁_vis⟩ := bridge_case3_left_apex hpb s hAc hBc hafA hbfB
    (hA''_sub haf') hbf' haf'_bf'
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hafA, orient2D_self_outer a_far b_far⟩))
    (Finset.union_subset hEA_sub hX_off_sub)
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ haf'))
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbf'))
    hsupp hsupp' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbfB)) hmax
    (by have := hU_pos a'_far (hAX_un ▸ Finset.mem_union_left _ haf')
        rw [orient2D_swap_ab] at this; linarith)
    hdisj_XY
  -- Apply `exists_exp_hamPaths_to_hullVertex_of_oneSide` on `(b_far, a_far, ord_A, X_off, q₁)`!
  obtain ⟨ord_A, hord_nd, hord_mem, hord_sort⟩ := exists_strictly_sorted_line_order (L_pts := E_A)
    haf_bf.symm (fun z hz ↦ by rw [orient2D_swap_ab, (Finset.mem_filter.mp hz).2, neg_zero])
  have hord_toFinset : ord_A.toFinset = E_A := by ext z; rw [List.mem_toFinset, hord_mem]
  have hord_len : ord_A.length = x := by
    rw [← List.toFinset_card_of_nodup hord_nd, hord_toFinset]
  have hord_ge4 : 4 ≤ ord_A.length := by rw [hord_len]; exact hEA4
  have hX_eq : ord_A.toFinset ∪ X_off = X := by rw [hord_toFinset]
  obtain ⟨L_X, hLX_card, hLX_spec⟩ := exists_exp_hamPaths_to_hullVertex_of_oneSide haf_bf.symm
    hord_ge4
    (fun z hz ↦ by rw [orient2D_swap_ab, (Finset.mem_filter.mp ((hord_mem z).mp hz)).2, neg_zero])
    hord_sort (fun u hu ↦ hU_pos u (hAX_un ▸ Finset.mem_union_right _ hu))
    (by rw [hord_len, hX_off_card]) (by rw [hX_eq]; exact hq₁_hv)
  rw [hord_len] at hLX_card
  have hunion : X ∪ Y = insert p (A' ∪ B') := by
    ext z; simp only [X, Y, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((hzE | hzXo) | rfl | hzA'' | hzB)
      · exact Or.inr (Or.inl (hEA_sub hzE))
      · exact Or.inr (Or.inl (hX_off_sub hzXo))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hA''_sub hzA''))
      · exact Or.inr (Or.inr hzB)
    · rintro (rfl | hzA | hzB)
      · exact Or.inr (Or.inl rfl)
      · by_cases hzE : z ∈ E_A
        · exact Or.inl (Or.inl hzE)
        · have hzU : z ∈ U_rem := Finset.mem_sdiff.mpr ⟨hzA, hzE⟩
          rcases Finset.mem_union.mp (hAX_un.symm ▸ hzU) with h1 | h2
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr (Or.inr hzB))
  refine ⟨A'', a'_far, a'_near, b'_near, b'_far, L_X, hA''_sub, by omega, hA''_ne,
    haf', han', hbn', hbf', han'0, hbn'0, hsupp', haf'_hv, hbf'_hv, hEA'_rng, hEB'_rng, hmax',
    hLX_card, ?_, ?_⟩
  · intro l_X hl_X
    obtain ⟨hham, _, hhd⟩ := hLX_spec l_X hl_X
    refine ⟨by rw [(isHamiltonianPathSeq_iff.mp hham).2.2, hX_eq, hX_card], ?_⟩
    rcases hhd with h1 | h2
    · exact ⟨ord_A[0]'(by omega), (hord_mem _).mp (List.getElem_mem _), h1⟩
    · exact ⟨ord_A[ord_A.length - 1]'(by omega), (hord_mem _).mp (List.getElem_mem _), h2⟩
  · intro l_X hl_X l_Y hl_Y ⟨v', hv'AB, hl_Y_head, hv'0⟩
    obtain ⟨hham_X, hl_X_last, _⟩ := hLX_spec l_X hl_X
    rw [hX_eq] at hham_X
    exact bridge_case3_left_glue s hAc hBc hA''_sub haf' hbf' hsupp'
      (fun u hu hor ↦ (hEA'_rng u hu hor).1) (fun v hv hor ↦ (hEB'_rng v hv hor).2)
      hq₁_pos hq₁_vis hdisj_XY hunion hham_X hl_Y hl_X_last hl_Y_head hv'AB hv'0

/-! ### 2. Inductive Suffix Theorem and Lemma `lem:nongen` -/

/-- Helper: `reflX` maps `p` and `reflDir p b` to distinct points when `p ≠ b`. -/
private lemma reflX_ne_reflDir {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) :
    reflX p ≠ reflDir p b := fun h ↦ by
  have h1 := lineProj_reflX_reflDir p b b
  rw [← h, lineProj_eq, lineProj_eq] at h1
  have hsq : (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 = 0 := by linarith
  exact hpb (eq_of_coord_eq
    (by nlinarith only [hsq, sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
    (by nlinarith only [hsq, sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm

/-- Inductive engine for `lem:nongen`: for any subsets `A' ⊆ A`, `B' ⊆ B` with supporting bridge
`(a_far, a_near, b_near, b_far)`, there are at least `Real.exp ((Real.log 2 / 12) *
(min A'.card B'.card - n / 3 : ℕ))` Hamiltonian paths of `insert p (A' ∪ B')` starting on the
bridge line `a_far → b_far` and ending at `p`. -/
private lemma exists_exp_hamPaths_bridge_ind
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : ∀ u v : EuclideanSpace ℝ (Fin 2), u ≠ v →
      (S.filter (fun x ↦ orient2D u v x = 0)).card ≤ S.card / 6)
    {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (hpS : p ∈ S) (hp_hv : p ∈ hullVertices S)
    (s : ℝ) :
    ∀ (sz : ℕ) (A' B' : Finset (EuclideanSpace ℝ (Fin 2)))
      (a_far a_near b_near b_far : EuclideanSpace ℝ (Fin 2)),
      A'.card + B'.card = sz →
      A' ⊆ S.erase p → B' ⊆ S.erase p → A'.Nonempty → B'.Nonempty →
      (∀ u ∈ A', 0 < orient2D p b u ∧ cutFunc p b p s u < 0) →
      (∀ v ∈ B', 0 < orient2D p b v ∧ 0 < cutFunc p b p s v) →
      a_far ∈ A' → a_near ∈ A' → b_near ∈ B' → b_far ∈ B' →
      orient2D a_far b_far a_near = 0 → orient2D a_far b_far b_near = 0 →
      (∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0) →
      a_far ∈ hullVertices (insert p (A' ∪ B')) →
      b_far ∈ hullVertices (insert p (A' ∪ B')) →
      (∀ u ∈ A', orient2D a_far b_far u = 0 →
        cutFunc p b p s a_far ≤ cutFunc p b p s u ∧ cutFunc p b p s u ≤ cutFunc p b p s a_near) →
      (∀ v ∈ B', orient2D a_far b_far v = 0 →
        cutFunc p b p s b_near ≤ cutFunc p b p s v ∧ cutFunc p b p s v ≤ cutFunc p b p s b_far) →
      (∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_far b_far) →
      ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
        Real.exp ((Real.log 2 / 12) * ((min A'.card B'.card - S.card / 3 : ℕ) : ℝ)) ≤
          (L.card : ℝ) ∧
        ∀ l ∈ L, IsHamiltonianPathSeq (insert p (A' ∪ B')) l ∧
          l.getLast? = some p ∧
          ∃ v ∈ A' ∪ B', l.head? = some v ∧ orient2D a_far b_far v = 0 := by
  classical
  let n := S.card
  let α : ℝ := Real.log 2 / 12
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
      intro A' B' a_far a_near b_near b_far hsz hAS hBS hA_ne hB_ne hA hB hafA hanA hbnB hbfB
        han0 hbn0 hsupp haf_hv hbf_hv hEA_rng hEB_rng hmax
      let R := insert p (A' ∪ B')
      have hR_sub : R ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpS
        · rcases Finset.mem_union.mp hx' with h | h
          · exact Finset.mem_of_mem_erase (hAS h)
          · exact Finset.mem_of_mem_erase (hBS h)
      have hp_hvR : p ∈ hullVertices R :=
        mem_hullVertices_of_subset hR_sub (Finset.mem_insert_self p _) hp_hv
      -- Base case: `min A'.card B'.card ≤ n / 3` → 1 path from `a_far` to `p` via `lem:2hull`!
      by_cases hbase : min A'.card B'.card ≤ n / 3
      · have h0 : min A'.card B'.card - n / 3 = 0 := by omega
        have hap_ne : a_far ≠ p := (Finset.mem_erase.mp (hAS hafA)).1
        obtain ⟨l, hl_max, hl_hd, hl_lt⟩ :=
          exists_hamiltonianPath_endpoints_of_mem_hullVertices haf_hv hp_hvR hap_ne
        refine ⟨{l}, ?_, ?_⟩
        · rw [Finset.card_singleton, h0]; simp
        · intro l' hl'; rw [Finset.mem_singleton.mp hl']
          exact ⟨hl_max.isHamiltonianPathSeq ⟨p, Finset.mem_insert_self p _⟩, hl_lt,
            a_far, Finset.mem_union_left _ hafA, hl_hd, orient2D_self_outer a_far b_far⟩
      · push Not at hbase
        have hA_gt : n / 3 < A'.card := by omega
        have hB_gt : n / 3 < B'.card := by omega
        let E_A := A'.filter (fun u ↦ orient2D a_far b_far u = 0)
        let E_B := B'.filter (fun v ↦ orient2D a_far b_far v = 0)
        have haf_bf : a_far ≠ b_far :=
          fun h ↦ by linarith [(hA a_far hafA).2, h ▸ (hB b_far hbfB).2]
        have hEA_le : E_A.card ≤ n / 6 := by
          have hsub : E_A ⊆ S.filter (fun x ↦ orient2D a_far b_far x = 0) := fun u hu ↦ by
            obtain ⟨huA, hu0⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hAS huA), hu0⟩
          exact (Finset.card_le_card hsub).trans (hcol a_far b_far haf_bf)
        have hEB_le : E_B.card ≤ n / 6 := by
          have hsub : E_B ⊆ S.filter (fun x ↦ orient2D a_far b_far x = 0) := fun v hv ↦ by
            obtain ⟨hvB, hv0⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hBS hvB), hv0⟩
          exact (Finset.card_le_card hsub).trans (hcol a_far b_far haf_bf)
        have hEA_pos : 1 ≤ E_A.card :=
          Finset.card_pos.mpr ⟨a_far, Finset.mem_filter.mpr ⟨hafA, orient2D_self_outer a_far b_far⟩⟩
        have hEB_pos : 1 ≤ E_B.card :=
          Finset.card_pos.mpr ⟨b_far, Finset.mem_filter.mpr ⟨hbfB, orient2D_self_right a_far b_far⟩⟩
        by_cases hsmall : E_A.card ≤ 3 ∧ E_B.card ≤ 3
        · -- **Case 2**: both `|E_A| ≤ 3` and `|E_B| ≤ 3`. Branch A vs Branch B!
          let A'' := A' \ E_A
          have hA''_card : A''.card = A'.card - E_A.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
          have hA''_ne : A''.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a1_f, a1_n, b1_n, b1_f, ha1f, ha1n, hb1n, hb1f, _, _, ha1n0, hb1n0, hsupp1,
              ha1f_hv, hb1f_hv, hEA1, hEB1, hmax1⟩ :=
            exists_bridge_edge hpb s hA''_ne hB_ne
              (fun u hu ↦ (hA u (Finset.mem_sdiff.mp hu).1).1) (fun v hv ↦ (hB v hv).1)
              (fun u hu ↦ (hA u (Finset.mem_sdiff.mp hu).1).2) (fun v hv ↦ (hB v hv).2)
          obtain ⟨L₁, hL₁_card, hL₁_spec⟩ := ih (A''.card + B'.card) (by omega) A'' B'
            a1_f a1_n b1_n b1_f rfl ((Finset.sdiff_subset).trans hAS) hBS hA''_ne hB_ne
            (fun u hu ↦ hA u (Finset.mem_sdiff.mp hu).1) hB ha1f ha1n hb1n hb1f ha1n0 hb1n0
            hsupp1 ha1f_hv hb1f_hv hEA1 hEB1 hmax1
          obtain ⟨_, ord_A, _, _, hordA_hd, _, hglueA⟩ := bridge_step_glue_left hpb s
            (fun u hu ↦ (hA u hu).1) (fun v hv ↦ (hB v hv).1)
            (fun u hu ↦ (hA u hu).2) (fun v hv ↦ (hB v hv).2)
            hafA hanA hbfB han0 hsupp hEA_rng hmax ha1f hb1f hsupp1
          let BranchA := L₁.image (ord_A ++ ·)
          have hBA_card : BranchA.card = L₁.card :=
            Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)
          -- Branch B: reflect via `reflX`, apply `bridge_step_glue_left`, reflect back!
          let B'' := B' \ E_B
          have hB''_card : B''.card = B'.card - E_B.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
          have hB''_ne : B''.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a2_f, a2_n, b2_n, b2_f, ha2f, ha2n, hb2n, hb2f, _, _, ha2n0, hb2n0, hsupp2,
              ha2f_hv, hb2f_hv, hEA2, hEB2, hmax2⟩ :=
            exists_bridge_edge hpb s hA_ne hB''_ne
              (fun u hu ↦ (hA u hu).1) (fun v hv ↦ (hB v (Finset.mem_sdiff.mp hv).1).1)
              (fun u hu ↦ (hA u hu).2) (fun v hv ↦ (hB v (Finset.mem_sdiff.mp hv).1).2)
          obtain ⟨L₂, hL₂_card, hL₂_spec⟩ := ih (A'.card + B''.card) (by omega) A' B''
            a2_f a2_n b2_n b2_f rfl hAS ((Finset.sdiff_subset).trans hBS) hA_ne hB''_ne
            hA (fun v hv ↦ hB v (Finset.mem_sdiff.mp hv).1) ha2f ha2n hb2n hb2f ha2n0 hb2n0
            hsupp2 ha2f_hv hb2f_hv hEA2 hEB2 hmax2
          -- Apply `bridge_step_glue_left` to reflected sets `(B'.image reflX, A'.image reflX)`.
          have hpbR := reflX_ne_reflDir hpb
          have hEB_img : (B'.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u =
            0) =
              E_B.image reflX := by
            ext z; simp only [Finset.mem_filter, Finset.mem_image, E_B]
            constructor
            · rintro ⟨⟨y, hy, rfl⟩, hor⟩
              rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hor
              exact ⟨y, ⟨hy, hor⟩, rfl⟩
            · rintro ⟨y, ⟨hy, hor⟩, rfl⟩
              exact ⟨⟨y, hy, rfl⟩, by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hor⟩
          have hB''_img : B'.image reflX \
              (B'.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0) =
              B''.image reflX := by
            rw [hEB_img]; ext z; simp only [Finset.mem_sdiff, Finset.mem_image, B'']
            constructor
            · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
              exact ⟨y, ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
            · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
              refine ⟨⟨y, hy, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ hnot ((reflX_injective hwz) ▸ hw)⟩
          have hsupp_R : ∀ w ∈ insert (reflX p) (B'.image reflX ∪ A'.image reflX),
              orient2D (reflX b_far) (reflX a_far) w ≤ 0 := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · rw [orient2D_reflX, orient2D_swap_ab,
              neg_neg]; exact hsupp p (Finset.mem_insert_self p _)
            · rcases Finset.mem_union.mp hw' with h | h <;>
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
                rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
                first
                | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
                | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
          have hsupp2_R : ∀ w ∈ insert (reflX p) ((B'.image reflX \
              (B'.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0)) ∪
              A'.image reflX), orient2D (reflX b2_f) (reflX a2_f) w ≤ 0 := by
            rw [hB''_img]; intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · rw [orient2D_reflX, orient2D_swap_ab,
              neg_neg]; exact hsupp2 p (Finset.mem_insert_self p _)
            · rcases Finset.mem_union.mp hw' with h | h <;>
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
                rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
                first
                | exact hsupp2 y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
                | exact hsupp2 y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
          obtain ⟨_, ord_BR, _, _, hordBR_hd, _, hglueBR⟩ := bridge_step_glue_left hpbR (-s)
            (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                           rw [orient2D_reflX_reflDir]; exact (hB y hy).1)
            (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                           rw [orient2D_reflX_reflDir]; exact (hA y hy).1)
            (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                           rw [cutFunc_reflX_reflDir]; linarith [(hB y hy).2])
            (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                           rw [cutFunc_reflX_reflDir]; linarith [(hA y hy).2])
            (Finset.mem_image_of_mem reflX hbfB) (Finset.mem_image_of_mem reflX hbnB)
            (Finset.mem_image_of_mem reflX hafA)
            (by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hbn0)
            hsupp_R
            (fun u hu hor ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
              rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hor
              rw [cutFunc_reflX_reflDir, cutFunc_reflX_reflDir, cutFunc_reflX_reflDir]
              have hrng := hEB_rng y hy hor; constructor <;> linarith)
            (fun u hu v hv ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
              rw [bridgeHeight_reflX_reflDir, bridgeHeight_reflX_reflDir]; exact hmax x hx y hy)
            (by rw [hB''_img]; exact Finset.mem_image_of_mem reflX hb2f)
            (Finset.mem_image_of_mem reflX ha2f) hsupp2_R
          let ord_B := ord_BR.map reflX
          have hordB_hd : ord_B.head? = some b_far := by
            rw [List.head?_map, hordBR_hd]; simp only [Option.map_some]; rw [reflX_involutive]
          let BranchB := L₂.image (ord_B ++ ·)
          have hBB_card : BranchB.card = L₂.card :=
            Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)
          have hordA_ne : ord_A ≠ [] := by intro h; simp [h] at hordA_hd
          have hordB_ne : ord_B ≠ [] := by intro h; simp [h] at hordB_hd
          have hBA_disj : Disjoint BranchA BranchB := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
            obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨l₂, _, heq⟩ := Finset.mem_image.mp h2
            have hh1 : (ord_A ++ l₁).head? = some a_far := by
              rw [List.head?_append_of_ne_nil _ hordA_ne, hordA_hd]
            have hh2 : (ord_B ++ l₂).head? = some b_far := by
              rw [List.head?_append_of_ne_nil _ hordB_ne, hordB_hd]
            rw [heq, hh1] at hh2; exact haf_bf (Option.some.inj hh2)
          refine ⟨BranchA ∪ BranchB, ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hBA_disj, hBA_card, hBB_card, Nat.cast_add]
            have hM1 : min A'.card B'.card - n / 3 ≤ (min A''.card B'.card - n / 3) + 3 := by omega
            have hM2 : min A'.card B'.card - n / 3 ≤ (min A'.card B''.card - n / 3) + 3 := by omega
            have h3α : 3 * α ≤ Real.log 2 := by dsimp only [α]; linarith
            have he1 : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                2 * (L₁.card : ℝ) := by
              have hle_e : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                  Real.exp (Real.log 2) *
                    Real.exp (α * ((min A''.card B'.card - n / 3 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                have hcast : ((min A'.card B'.card - n / 3 : ℕ) : ℝ) ≤
                    ((min A''.card B'.card - n / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hM1
                have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
                nlinarith
              rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hle_e
              exact hle_e.trans (by linarith)
            have he2 : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                2 * (L₂.card : ℝ) := by
              have hle_e : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                  Real.exp (Real.log 2) *
                    Real.exp (α * ((min A'.card B''.card - n / 3 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                have hcast : ((min A'.card B'.card - n / 3 : ℕ) : ℝ) ≤
                    ((min A'.card B''.card - n / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hM2
                have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
                nlinarith
              rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hle_e
              exact hle_e.trans (by linarith)
            linarith
          · intro l hl
            rcases Finset.mem_union.mp hl with h1 | h2
            · obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨hham₁, hlt₁, v', hv'1, hhd₁, hv'0⟩ := hL₁_spec l₁ hl₁
              refine ⟨hglueA l₁ hham₁ ⟨v', hv'1, hhd₁, hv'0⟩,
                by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hham₁).1]
                   exact hlt₁,
                a_far, Finset.mem_union_left _ hafA,
                by rw [List.head?_append_of_ne_nil _ hordA_ne, hordA_hd],
                orient2D_self_outer a_far b_far⟩
            · obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp h2
              obtain ⟨hham₂, hlt₂, v', hv'2, hhd₂, hv'0⟩ := hL₂_spec l₂ hl₂
              have hset_Y : insert (reflX p) ((B'.image reflX \
                  (B'.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0)) ∪
                  A'.image reflX) = (insert p (A' ∪ B'')).image reflX := by
                rw [hB''_img]; ext z; simp only [Finset.mem_insert, Finset.mem_union,
                  Finset.mem_image]
                constructor
                · rintro (rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
                  · exact ⟨p, Or.inl rfl, rfl⟩
                  · exact ⟨y, Or.inr (Or.inr hy), rfl⟩
                  · exact ⟨y, Or.inr (Or.inl hy), rfl⟩
                · rintro ⟨y, rfl | hyA | hyB, rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨y, hyA, rfl⟩)
                  · exact Or.inr (Or.inl ⟨y, hyB, rfl⟩)
              have hgl := hglueBR (l₂.map reflX) (hset_Y ▸ isHamiltonianPathSeq_map_reflX hham₂)
                ⟨reflX v', by
                  rw [hB''_img]
                  rcases Finset.mem_union.mp hv'2 with h | h
                  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem reflX h)
                  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem reflX h),
                  by rw [List.head?_map, hhd₂]; rfl,
                  by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hv'0⟩
              have hback := isHamiltonianPathSeq_map_reflX hgl
              have hmap_eq : (ord_BR ++ l₂.map reflX).map reflX = ord_B ++ l₂ := by
                rw [List.map_append, List.map_map]; simp [ord_B, reflX_involutive]
              have hset_R : (insert (reflX p) (B'.image reflX ∪ A'.image reflX)).image reflX =
                  insert p (A' ∪ B') := by
                ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
                constructor
                · rintro ⟨_, rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
                  · rw [reflX_involutive]; exact Or.inl rfl
                  · rw [reflX_involutive]; exact Or.inr (Or.inr hy)
                  · rw [reflX_involutive]; exact Or.inr (Or.inl hy)
                · rintro (rfl | hzA | hzB)
                  · exact ⟨reflX z, Or.inl rfl, reflX_involutive z⟩
                  · exact ⟨reflX z, Or.inr (Or.inr ⟨z, hzA, rfl⟩), reflX_involutive z⟩
                  · exact ⟨reflX z, Or.inr (Or.inl ⟨z, hzB, rfl⟩), reflX_involutive z⟩
              rw [hmap_eq, hset_R] at hback
              refine ⟨hback,
                by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hham₂).1]
                   exact hlt₂,
                b_far, Finset.mem_union_right _ hbfB,
                by rw [List.head?_append_of_ne_nil _ hordB_ne, hordB_hd],
                orient2D_self_right a_far b_far⟩
        · -- **Case 3**: `4 ≤ E_A.card` or `4 ≤ E_B.card`!
          by_cases hEA4 : 4 ≤ E_A.card
          · obtain ⟨A'', a'_far, a'_near, b'_near, b'_far, L_X, hA''_sub, hA''_card, hA''_ne,
                haf', han', hbn', hbf', han'0, hbn'0, hsupp', haf'_hv, hbf'_hv, hEA'_rng, hEB'_rng,
                hmax', hLX_card, hLX_meta, hLX_glue⟩ :=
              bridge_case3_left_split hpb s hB_ne
                (fun u hu ↦ (hA u hu).1) (fun v hv ↦ (hB v hv).1)
                (fun u hu ↦ (hA u hu).2) (fun v hv ↦ (hB v hv).2)
                hafA hbfB hsupp hmax hEA4
                (by dsimp only [E_A, n] at *; omega)
            obtain ⟨L_Y, hLY_card, hLY_spec⟩ := ih (A''.card + B'.card)
              (by dsimp only [E_A, n] at *; omega) A'' B'
              a'_far a'_near b'_near b'_far rfl (hA''_sub.trans hAS) hBS hA''_ne hB_ne
              (fun u hu ↦ hA u (hA''_sub hu)) hB haf' han' hbn' hbf' han'0 hbn'0 hsupp'
              haf'_hv hbf'_hv hEA'_rng hEB'_rng hmax'
            refine ⟨(L_X ×ˢ L_Y).image (fun pair ↦ pair.1 ++ pair.2), ?_, ?_⟩
            · rw [Finset.card_image_of_injOn, Finset.card_product, Nat.cast_mul]
              · have hM : min A'.card B'.card - n / 3 ≤
                    (min A''.card B'.card - n / 3) + 2 * E_A.card := by
                  dsimp only [E_A, n] at *; omega
                have hexp_le : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                    Real.exp ((Real.log 2 / 6) * (E_A.card : ℝ)) *
                      Real.exp (α * ((min A''.card B'.card - n / 3 : ℕ) : ℝ)) := by
                  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                  have hcast : ((min A'.card B'.card - n / 3 : ℕ) : ℝ) ≤
                      ((min A''.card B'.card - n / 3 : ℕ) : ℝ) + 2 * (E_A.card : ℝ) := by
                    exact_mod_cast hM
                  dsimp only [α]; nlinarith
                exact hexp_le.trans (mul_le_mul hLX_card hLY_card (Real.exp_pos _).le
                  (Nat.cast_nonneg _))
              · intro p1 hp1 p2 hp2 heq
                obtain ⟨hp1X, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1)
                obtain ⟨hp2X, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2)
                have hlen_eq : p1.1.length = p2.1.length := by
                  rw [(hLX_meta p1.1 hp1X).1, (hLX_meta p2.1 hp2X).1]
                obtain ⟨h1, h2⟩ := List.append_inj heq hlen_eq
                exact Prod.ext h1 h2
            · intro l hl
              obtain ⟨⟨l_X, l_Y⟩, hp, rfl⟩ := Finset.mem_image.mp hl
              obtain ⟨hlX, hlY⟩ := Finset.mem_product.mp hp
              obtain ⟨hhamY, hltY, v', hv'AB, hhdY, hv'0⟩ := hLY_spec l_Y hlY
              obtain ⟨hlenX, v, hvEA, hhdX⟩ := hLX_meta l_X hlX
              have hlX_ne : l_X ≠ [] := by intro h; simp [h] at hhdX
              refine ⟨hLX_glue l_X hlX l_Y hhamY ⟨v', hv'AB, hhdY, hv'0⟩,
                by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hhamY).1]
                   exact hltY,
                v, Finset.mem_union_left _ (Finset.mem_filter.mp hvEA).1,
                by rw [List.head?_append_of_ne_nil _ hlX_ne, hhdX], (Finset.mem_filter.mp hvEA).2⟩
          · -- Symmetric Case 3 (`4 ≤ E_B.card`): reflect via `reflX` and split `B'`.
            have hEB4 : 4 ≤ E_B.card := by omega
            have hpbR := reflX_ne_reflDir hpb
            have hEB_img : (B'.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u =
              0) =
                E_B.image reflX := by
              ext z; simp only [Finset.mem_filter, Finset.mem_image, E_B]
              constructor
              · rintro ⟨⟨y, hy, rfl⟩, hor⟩
                rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hor
                exact ⟨y, ⟨hy, hor⟩, rfl⟩
              · rintro ⟨y, ⟨hy, hor⟩, rfl⟩
                exact ⟨⟨y, hy, rfl⟩, by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hor⟩
            have hsupp_R : ∀ w ∈ insert (reflX p) (B'.image reflX ∪ A'.image reflX),
                orient2D (reflX b_far) (reflX a_far) w ≤ 0 := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · rw [orient2D_reflX, orient2D_swap_ab,
                neg_neg]; exact hsupp p (Finset.mem_insert_self p _)
              · rcases Finset.mem_union.mp hw' with h | h <;>
                · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
                  rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
                  first
                  | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
                  | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
            obtain ⟨B''R, b'_fR, b'_nR, a'_nR, a'_fR, L_XR, hB''R_sub, hB''R_card, hB''R_ne,
                hb'fR, hb'nR, ha'nR, ha'fR, hb'nR0, ha'nR0, hsupp'R, hb'fR_hv, ha'fR_hv,
                hEB'R_rng, hEA'R_rng, hmax'R, hLXR_card, hLXR_meta, hLXR_glue⟩ :=
              bridge_case3_left_split hpbR (-s) (hA_ne.image reflX)
                (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                               rw [orient2D_reflX_reflDir]; exact (hB y hy).1)
                (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                               rw [orient2D_reflX_reflDir]; exact (hA y hy).1)
                (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                               rw [cutFunc_reflX_reflDir]; linarith [(hB y hy).2])
                (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                               rw [cutFunc_reflX_reflDir]; linarith [(hA y hy).2])
                (Finset.mem_image_of_mem reflX hbfB) (Finset.mem_image_of_mem reflX hafA)
                hsupp_R
                (fun u hu v hv ↦ by
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
                  rw [bridgeHeight_reflX_reflDir, bridgeHeight_reflX_reflDir]; exact hmax x hx y hy)
                (by rw [hEB_img, Finset.card_image_of_injective _ reflX_injective]; exact hEB4)
                (by rw [hEB_img, Finset.card_image_of_injective _ reflX_injective,
                        Finset.card_image_of_injective _ reflX_injective]; omega)
            rw [hEB_img, Finset.card_image_of_injective _ reflX_injective] at hB''R_card hLXR_card
            rw [hEB_img, Finset.card_image_of_injective _ reflX_injective] at hLXR_meta
            rw [Finset.card_image_of_injective _ reflX_injective] at hB''R_card
            let B'' := B''R.image reflX
            have hB''_card : B''.card = B'.card - 2 * E_B.card := by
              rw [Finset.card_image_of_injective _ reflX_injective, hB''R_card]
            have hB''_sub : B'' ⊆ B' := fun y hy ↦ by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (hB''R_sub hz)
              rw [← hweq, reflX_involutive]; exact hw
            let a'_far := reflX a'_fR
            let a'_near := reflX a'_nR
            let b'_near := reflX b'_nR
            let b'_far := reflX b'_fR
            have hYR_eq : insert (reflX p) (B''R ∪ A'.image reflX) =
                (insert p (A' ∪ B'')).image reflX := by
              ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, B'']
              constructor
              · rintro (rfl | hzB | ⟨y, hyA, rfl⟩)
                · exact ⟨p, Or.inl rfl, rfl⟩
                · exact ⟨reflX z, Or.inr (Or.inr ⟨z, hzB, rfl⟩), reflX_involutive z⟩
                · exact ⟨y, Or.inr (Or.inl hyA), rfl⟩
              · rintro ⟨y, rfl | hyA | ⟨w, hw, rfl⟩, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨y, hyA, rfl⟩)
                · rw [reflX_involutive]; exact Or.inr (Or.inl hw)
            obtain ⟨L_Y, hLY_card, hLY_spec⟩ := ih (A'.card + B''.card) (by omega) A' B''
              a'_far a'_near b'_near b'_far rfl hAS (hB''_sub.trans hBS) hA_ne
              (hB''R_ne.image reflX)
              hA (fun v hv ↦ hB v (hB''_sub hv))
              (by obtain ⟨y, hy, heq⟩ :=
                Finset.mem_image.mp ha'fR; dsimp only [a'_far]; rwa [← heq, reflX_involutive])
              (by obtain ⟨y, hy, heq⟩ :=
                Finset.mem_image.mp ha'nR; dsimp only [a'_near]; rwa [← heq, reflX_involutive])
              (Finset.mem_image_of_mem reflX hb'nR) (Finset.mem_image_of_mem reflX hb'fR)
              (by dsimp only [a'_far, b'_far, a'_near]
                  rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact ha'nR0)
              (by dsimp only [a'_far, b'_far, b'_near]
                  rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hb'nR0)
              (fun w hw ↦ by
                have hwR : reflX w ∈ insert (reflX p) (B''R ∪ A'.image reflX) := by
                  rw [hYR_eq]; exact Finset.mem_image_of_mem reflX hw
                have h := hsupp'R (reflX w) hwR
                dsimp only [a'_far, b'_far]
                rwa [orient2D_reflX_ab])
              (by rw [← mem_hullVertices_image_reflX_iff, ← hYR_eq]
                  dsimp only [a'_far]; rwa [reflX_involutive])
              (by rw [← mem_hullVertices_image_reflX_iff, ← hYR_eq]
                  dsimp only [b'_far]; rwa [reflX_involutive])
              (fun u hu hor ↦ by
                have hor' : orient2D b'_fR a'_fR (reflX u) = 0 := by
                  dsimp only [a'_far, b'_far] at hor
                  rwa [orient2D_reflX_ab] at hor
                have hrng := hEA'R_rng (reflX u) (Finset.mem_image_of_mem reflX hu) hor'
                have h1 := cutFunc_reflX_reflDir p b u s
                have h2 := cutFunc_reflX_reflDir p b a'_far s
                have h3 := cutFunc_reflX_reflDir p b a'_near s
                dsimp only [a'_far, a'_near] at h2 h3
                rw [reflX_involutive] at h2 h3; constructor <;> linarith)
              (fun v hv hor ↦ by
                have hvR : reflX v ∈ B''R := by
                  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv; rwa [reflX_involutive]
                have hor' : orient2D b'_fR a'_fR (reflX v) = 0 := by
                  dsimp only [a'_far, b'_far] at hor
                  rwa [orient2D_reflX_ab] at hor
                have hrng := hEB'R_rng (reflX v) hvR hor'
                have h1 := cutFunc_reflX_reflDir p b v s
                have h2 := cutFunc_reflX_reflDir p b b'_near s
                have h3 := cutFunc_reflX_reflDir p b b'_far s
                dsimp only [b'_near, b'_far] at h2 h3
                rw [reflX_involutive] at h2 h3; constructor <;> linarith)
              (fun u hu v hv ↦ by
                have hvR : reflX v ∈ B''R := by
                  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv; rwa [reflX_involutive]
                have h := hmax'R (reflX v) hvR (reflX u) (Finset.mem_image_of_mem reflX hu)
                rw [bridgeHeight_reflX_reflDir] at h
                have h2 := bridgeHeight_reflX_reflDir p b a'_far b'_far s
                dsimp only [a'_far, b'_far] at h2
                rw [reflX_involutive, reflX_involutive] at h2; linarith)
            refine ⟨(L_XR ×ˢ L_Y).image (fun pair ↦ pair.1.map reflX ++ pair.2), ?_, ?_⟩
            · rw [Finset.card_image_of_injOn, Finset.card_product, Nat.cast_mul]
              · have hM : min A'.card B'.card - n / 3 ≤
                    (min A'.card B''.card - n / 3) + 2 * E_B.card := by omega
                have hexp_le : Real.exp (α * ((min A'.card B'.card - n / 3 : ℕ) : ℝ)) ≤
                    Real.exp ((Real.log 2 / 6) * (E_B.card : ℝ)) *
                      Real.exp (α * ((min A'.card B''.card - n / 3 : ℕ) : ℝ)) := by
                  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                  have hcast : ((min A'.card B'.card - n / 3 : ℕ) : ℝ) ≤
                      ((min A'.card B''.card - n / 3 : ℕ) : ℝ) + 2 * (E_B.card : ℝ) := by
                    exact_mod_cast hM
                  dsimp only [α]; nlinarith
                exact hexp_le.trans (mul_le_mul hLXR_card hLY_card (Real.exp_pos _).le
                  (Nat.cast_nonneg _))
              · intro p1 hp1 p2 hp2 heq
                obtain ⟨hp1X, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1)
                obtain ⟨hp2X, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2)
                have hlen_eq : (p1.1.map reflX).length = (p2.1.map reflX).length := by
                  rw [List.length_map, List.length_map, (hLXR_meta p1.1 hp1X).1,
                    (hLXR_meta p2.1 hp2X).1]
                obtain ⟨h1, h2⟩ := List.append_inj heq hlen_eq
                exact Prod.ext (List.map_injective_iff.mpr reflX_injective h1) h2
            · intro l hl
              obtain ⟨⟨l_XR, l_Y⟩, hp, rfl⟩ := Finset.mem_image.mp hl
              obtain ⟨hlXR, hlY⟩ := Finset.mem_product.mp hp
              obtain ⟨hhamY, hltY, v', hv'AB, hhdY, hv'0⟩ := hLY_spec l_Y hlY
              obtain ⟨_, vR, hvR_mem, hhdXR⟩ := hLXR_meta l_XR hlXR
              obtain ⟨v, hvEB, rfl⟩ := Finset.mem_image.mp hvR_mem
              have hgl := hLXR_glue l_XR hlXR (l_Y.map reflX)
                (hYR_eq.symm ▸ isHamiltonianPathSeq_map_reflX hhamY)
                ⟨reflX v', by
                  rcases Finset.mem_union.mp hv'AB with h | h
                  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem reflX h)
                  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
                    rw [reflX_involutive]; exact Finset.mem_union_left _ hw,
                  by rw [List.head?_map, hhdY]; rfl,
                  by dsimp only [a'_far, b'_far] at hv'0
                     rwa [orient2D_reflX_ab] at hv'0⟩
              have hback := isHamiltonianPathSeq_map_reflX hgl
              have hmap_eq : (l_XR ++ l_Y.map reflX).map reflX = l_XR.map reflX ++ l_Y := by
                rw [List.map_append, List.map_map]; simp [reflX_involutive]
              have hset_R : (insert (reflX p) (B'.image reflX ∪ A'.image reflX)).image reflX =
                  insert p (A' ∪ B') := by
                ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
                constructor
                · rintro ⟨_, rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
                  · rw [reflX_involutive]; exact Or.inl rfl
                  · rw [reflX_involutive]; exact Or.inr (Or.inr hy)
                  · rw [reflX_involutive]; exact Or.inr (Or.inl hy)
                · rintro (rfl | hzA | hzB)
                  · exact ⟨reflX z, Or.inl rfl, reflX_involutive z⟩
                  · exact ⟨reflX z, Or.inr (Or.inr ⟨z, hzA, rfl⟩), reflX_involutive z⟩
                  · exact ⟨reflX z, Or.inr (Or.inl ⟨z, hzB, rfl⟩), reflX_involutive z⟩
              rw [hmap_eq, hset_R] at hback
              have hlXR_ne : l_XR.map reflX ≠ [] := by intro h; simp at h; simp [h] at hhdXR
              refine ⟨hback,
                by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hhamY).1]
                   exact hltY,
                v, Finset.mem_union_right _ (Finset.mem_filter.mp hvEB).1,
                by rw [List.head?_append_of_ne_nil _ hlXR_ne, List.head?_map, hhdXR]
                   simp only [Option.map_some]; rw [reflX_involutive],
                (Finset.mem_filter.mp hvEB).2⟩

/-- **Lemma `lem:nongen`** (Section 4.2, L454–483): There exists a universal constant `c > 0`
such that for every finite planar point set `S` with at most `|S| / 6` points on any line and
every convex hull vertex `p ∈ hullVertices S`, there exist at least `Real.exp (c * |S|)` distinct
non-crossing Hamiltonian paths of `S` starting at another convex hull vertex
`q ∈ (hullVertices S).erase p` and ending at `p`. -/
theorem exists_exp_hamPaths_endpoints_of_few_collinear :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
        (S.filter (fun x ↦ orient2D a b x = 0)).card ≤ S.card / 6) →
      ∀ p ∈ hullVertices S,
        ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
          Real.exp (c * (S.card : ℝ)) ≤ (L.card : ℝ) ∧
          ∀ l ∈ L, IsHamiltonianPathSeq S l ∧ l.getLast? = some p ∧
            ∃ q ∈ (hullVertices S).erase p, l.head? = some q := by
  classical
  refine ⟨Real.log 2 / 288, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith,
    fun S hcol p hp ↦ ?_⟩
  have hpS : p ∈ S := (mem_hullVertices_iff.mp hp).1
  -- Bounded collinearity `≤ |S| / 6` with `p ∈ S` automatically implies `12 ≤ S.card`!
  have hS12 : 12 ≤ S.card := by
    have hS2 : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      have h1 : S.card = 1 := by have := Finset.card_pos.mpr ⟨p, hpS⟩; omega
      let q_off : EuclideanSpace ℝ (Fin 2) :=
        p + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      have hpq : p ≠ q_off := fun h ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        simp [q_off] at this
      have hge1 : 1 ≤ (S.filter (fun x ↦ orient2D p q_off x = 0)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, orient2D_self_outer p q_off⟩⟩
      have hle := hcol p q_off hpq; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hsub : ({u, v} : Finset _) ⊆ S.filter (fun x ↦ orient2D u v x = 0) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, orient2D_self_outer x v⟩
      · exact Finset.mem_filter.mpr ⟨hv, orient2D_self_right u x⟩
    have hge2 : 2 ≤ (S.filter (fun x ↦ orient2D u v x = 0)).card := by
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    have hle := hcol u v huv; omega
  obtain ⟨b, s, A, B, hpb, hpos, hAB_un, hAB_disj, hA_ge, hB_ge, hAc, hBc⟩ :=
    exists_balanced_line_split_few_collinear (by omega : 2 ≤ S.card) hcol hp
  have hS_eq : insert p (A ∪ B) = S := by rw [hAB_un, Finset.insert_erase hpS]
  have hAB_sum : A.card + B.card = S.card - 1 := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_un, Finset.card_erase_of_mem hpS]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a_far, a_near, b_near, b_far, hafA, hanA, hbnB, hbfB, haf_bf, _, han0, hbn0, hsupp,
      haf_hv, hbf_hv, hEA_rng, hEB_rng, hmax⟩ :=
    exists_bridge_edge hpb s hA_ne hB_ne
      (fun u hu ↦ hpos u (hAB_un ▸ Finset.mem_union_left _ hu))
      (fun v hv ↦ hpos v (hAB_un ▸ Finset.mem_union_right _ hv)) hAc hBc
  let E_A := A.filter (fun u ↦ orient2D a_far b_far u = 0)
  let E_B := B.filter (fun v ↦ orient2D a_far b_far v = 0)
  have hEAEB_le : E_A.card + E_B.card ≤ S.card / 6 := by
    have hd : Disjoint E_A E_B :=
      hAB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : E_A ∪ E_B ⊆ S.filter (fun x ↦ orient2D a_far b_far x = 0) := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨hxA, hx0⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (hAB_un ▸ Finset.mem_union_left _ hxA), hx0⟩
      · obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (hAB_un ▸ Finset.mem_union_right _ hxB), hx0⟩
    rw [← Finset.card_union_of_disjoint hd]
    exact (Finset.card_le_card hsub).trans (hcol a_far b_far haf_bf)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h24_le : ∀ M : ℕ, (S.card - S.card / 6) / 2 - S.card / 3 ≤ M →
      Real.exp ((Real.log 2 / 288) * (S.card : ℝ)) ≤
        Real.exp ((Real.log 2 / 12) * (M : ℝ)) := by
    intro M hM
    refine Real.exp_le_exp.mpr ?_
    have hnat : S.card ≤ 24 * M := by omega
    have hreal : (S.card : ℝ) ≤ 24 * (M : ℝ) := by exact_mod_cast hnat
    nlinarith
  -- **Step 0**: Walk the bridge side with larger remainder (`|A \ E_A|` vs `|B \ E_B|`) so every
  -- path starts at `a_far` or `b_far ∈ (hullVertices S).erase p`!
  by_cases hside : B.card - E_B.card ≤ A.card - E_A.card
  · let A' := A \ E_A
    have hA'_card : A'.card = A.card - E_A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hA'_ge : (S.card - S.card / 6) / 2 ≤ A'.card := by omega
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a1_f, a1_n, b1_n, b1_f, ha1f, ha1n, hb1n, hb1f, _, _, ha1n0, hb1n0, hsupp1,
        ha1f_hv, hb1f_hv, hEA1, hEB1, hmax1⟩ :=
      exists_bridge_edge hpb s hA'_ne hB_ne
        (fun u hu ↦ hpos u (hAB_un ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1))
        (fun v hv ↦ hpos v (hAB_un ▸ Finset.mem_union_right _ hv))
        (fun u hu ↦ hAc u (Finset.mem_sdiff.mp hu).1) hBc
    obtain ⟨L_Y, hLY_card, hLY_spec⟩ := exists_exp_hamPaths_bridge_ind hcol hpb hpS hp s
      (A'.card + B.card) A' B a1_f a1_n b1_n b1_f rfl
      ((Finset.sdiff_subset).trans (hAB_un ▸ Finset.subset_union_left))
      (hAB_un ▸ Finset.subset_union_right) hA'_ne hB_ne
      (fun u hu ↦ ⟨hpos u (hAB_un ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1),
        hAc u (Finset.mem_sdiff.mp hu).1⟩)
      (fun v hv ↦ ⟨hpos v (hAB_un ▸ Finset.mem_union_right _ hv), hBc v hv⟩)
      ha1f ha1n hb1n hb1f ha1n0 hb1n0 hsupp1 ha1f_hv hb1f_hv hEA1 hEB1 hmax1
    obtain ⟨_, ord_A, _, _, hordA_hd, _, hglueA⟩ := bridge_step_glue_left hpb s
      (fun u hu ↦ hpos u (hAB_un ▸ Finset.mem_union_left _ hu))
      (fun v hv ↦ hpos v (hAB_un ▸ Finset.mem_union_right _ hv)) hAc hBc
      hafA hanA hbfB han0 hsupp hEA_rng hmax ha1f hb1f hsupp1
    have hordA_ne : ord_A ≠ [] := by intro h; simp [h] at hordA_hd
    refine ⟨L_Y.image (ord_A ++ ·), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)]
      exact (h24_le _ (by omega)).trans hLY_card
    · intro l hl
      obtain ⟨l_Y, hl_Y, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hhamY, hltY, v', hv'1, hhdY, hv'0⟩ := hLY_spec l_Y hl_Y
      refine ⟨hS_eq ▸ hglueA l_Y hhamY ⟨v', hv'1, hhdY, hv'0⟩,
        by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hhamY).1]; exact hltY,
        a_far, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_left _ hafA)).1, hS_eq ▸ haf_hv⟩,
        by rw [List.head?_append_of_ne_nil _ hordA_ne, hordA_hd]⟩
  · -- Symmetric Step 0 on `B \ E_B` via `reflX`!
    let B' := B \ E_B
    have hB'_card : B'.card = B.card - E_B.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hB'_ge : (S.card - S.card / 6) / 2 ≤ B'.card := by omega
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a2_f, a2_n, b2_n, b2_f, ha2f, ha2n, hb2n, hb2f, _, _, ha2n0, hb2n0, hsupp2,
        ha2f_hv, hb2f_hv, hEA2, hEB2, hmax2⟩ :=
      exists_bridge_edge hpb s hA_ne hB'_ne
        (fun u hu ↦ hpos u (hAB_un ▸ Finset.mem_union_left _ hu))
        (fun v hv ↦ hpos v (hAB_un ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1))
        hAc (fun v hv ↦ hBc v (Finset.mem_sdiff.mp hv).1)
    obtain ⟨L_Y, hLY_card, hLY_spec⟩ := exists_exp_hamPaths_bridge_ind hcol hpb hpS hp s
      (A.card + B'.card) A B' a2_f a2_n b2_n b2_f rfl
      (hAB_un ▸ Finset.subset_union_left)
      ((Finset.sdiff_subset).trans (hAB_un ▸ Finset.subset_union_right)) hA_ne hB'_ne
      (fun u hu ↦ ⟨hpos u (hAB_un ▸ Finset.mem_union_left _ hu), hAc u hu⟩)
      (fun v hv ↦ ⟨hpos v (hAB_un ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1),
        hBc v (Finset.mem_sdiff.mp hv).1⟩)
      ha2f ha2n hb2n hb2f ha2n0 hb2n0 hsupp2 ha2f_hv hb2f_hv hEA2 hEB2 hmax2
    have hpbR := reflX_ne_reflDir hpb
    have hEB_img : (B.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0) =
        E_B.image reflX := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, E_B]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hor⟩
        rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hor; exact ⟨y, ⟨hy, hor⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hor⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hor⟩
    have hB'_img : B.image reflX \
        (B.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0) =
        B'.image reflX := by
      rw [hEB_img]; ext z; simp only [Finset.mem_sdiff, Finset.mem_image, B']
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
        exact ⟨y, ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ hnot ((reflX_injective hwz) ▸ hw)⟩
    have hsupp_R : ∀ w ∈ insert (reflX p) (B.image reflX ∪ A.image reflX),
        orient2D (reflX b_far) (reflX a_far) w ≤ 0 := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hsupp p (Finset.mem_insert_self p _)
      · rcases Finset.mem_union.mp hw' with h | h <;>
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
          first
          | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
          | exact hsupp y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
    have hsupp2_R : ∀ w ∈ insert (reflX p) ((B.image reflX \
        (B.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0)) ∪
        A.image reflX), orient2D (reflX b2_f) (reflX a2_f) w ≤ 0 := by
      rw [hB'_img]; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hsupp2 p (Finset.mem_insert_self p _)
      · rcases Finset.mem_union.mp hw' with h | h <;>
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          rw [orient2D_reflX, orient2D_swap_ab, neg_neg]
          first
          | exact hsupp2 y (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
          | exact hsupp2 y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
    obtain ⟨_, ord_BR, _, _, hordBR_hd, _, hglueBR⟩ := bridge_step_glue_left hpbR (-s)
      (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                     rw [orient2D_reflX_reflDir]
                     exact hpos y (hAB_un ▸ Finset.mem_union_right _ hy))
      (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                     rw [orient2D_reflX_reflDir]
                     exact hpos y (hAB_un ▸ Finset.mem_union_left _ hy))
      (fun u hu ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
                     rw [cutFunc_reflX_reflDir]; linarith [hBc y hy])
      (fun v hv ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
                     rw [cutFunc_reflX_reflDir]; linarith [hAc y hy])
      (Finset.mem_image_of_mem reflX hbfB) (Finset.mem_image_of_mem reflX hbnB)
      (Finset.mem_image_of_mem reflX hafA)
      (by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hbn0)
      hsupp_R
      (fun u hu hor ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        rw [orient2D_reflX, orient2D_swap_ab, neg_neg] at hor
        rw [cutFunc_reflX_reflDir, cutFunc_reflX_reflDir, cutFunc_reflX_reflDir]
        have hrng := hEB_rng y hy hor; constructor <;> linarith)
      (fun u hu v hv ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        rw [bridgeHeight_reflX_reflDir, bridgeHeight_reflX_reflDir]; exact hmax x hx y hy)
      (by rw [hB'_img]; exact Finset.mem_image_of_mem reflX hb2f)
      (Finset.mem_image_of_mem reflX ha2f) hsupp2_R
    let ord_B := ord_BR.map reflX
    have hordB_hd : ord_B.head? = some b_far := by
      rw [List.head?_map, hordBR_hd]; simp only [Option.map_some]; rw [reflX_involutive]
    have hordB_ne : ord_B ≠ [] := by intro h; simp [h] at hordB_hd
    refine ⟨L_Y.image (ord_B ++ ·), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)]
      exact (h24_le _ (by omega)).trans hLY_card
    · intro l hl
      obtain ⟨l_Y, hl_Y, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hhamY, hltY, v', hv'2, hhdY, hv'0⟩ := hLY_spec l_Y hl_Y
      have hset_Y : insert (reflX p) ((B.image reflX \
          (B.image reflX).filter (fun u ↦ orient2D (reflX b_far) (reflX a_far) u = 0)) ∪
          A.image reflX) = (insert p (A ∪ B')).image reflX := by
        rw [hB'_img]; ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨p, Or.inl rfl, rfl⟩
          · exact ⟨y, Or.inr (Or.inr hy), rfl⟩
          · exact ⟨y, Or.inr (Or.inl hy), rfl⟩
        · rintro ⟨y, rfl | hyA | hyB, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨y, hyA, rfl⟩)
          · exact Or.inr (Or.inl ⟨y, hyB, rfl⟩)
      have hgl := hglueBR (l_Y.map reflX) (hset_Y ▸ isHamiltonianPathSeq_map_reflX hhamY)
        ⟨reflX v', by
          rw [hB'_img]
          rcases Finset.mem_union.mp hv'2 with h | h
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem reflX h)
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem reflX h),
          by rw [List.head?_map, hhdY]; rfl,
          by rw [orient2D_reflX, orient2D_swap_ab, neg_neg]; exact hv'0⟩
      have hback := isHamiltonianPathSeq_map_reflX hgl
      have hmap_eq : (ord_BR ++ l_Y.map reflX).map reflX = ord_B ++ l_Y := by
        rw [List.map_append, List.map_map]; simp [ord_B, reflX_involutive]
      have hset_R : (insert (reflX p) (B.image reflX ∪ A.image reflX)).image reflX = S := by
        rw [← hS_eq]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨_, rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
          · rw [reflX_involutive]; exact Or.inl rfl
          · rw [reflX_involutive]; exact Or.inr (Or.inr hy)
          · rw [reflX_involutive]; exact Or.inr (Or.inl hy)
        · rintro (rfl | hzA | hzB)
          · exact ⟨reflX z, Or.inl rfl, reflX_involutive z⟩
          · exact ⟨reflX z, Or.inr (Or.inr ⟨z, hzA, rfl⟩), reflX_involutive z⟩
          · exact ⟨reflX z, Or.inr (Or.inl ⟨z, hzB, rfl⟩), reflX_involutive z⟩
      rw [hmap_eq, hset_R] at hback
      refine ⟨hback,
        by rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hhamY).1]; exact hltY,
        b_far, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_right _ hbfB)).1, hS_eq ▸ hbf_hv⟩,
        by rw [List.head?_append_of_ne_nil _ hordB_ne, hordB_hd]⟩

end Papers.arxiv_2303_00147
