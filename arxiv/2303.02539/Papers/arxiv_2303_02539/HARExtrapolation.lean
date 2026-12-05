module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2303_02539.TropicalTorus
public import Papers.arxiv_2303_02539.TrunksAndTentacles

import Mathlib.Tactic.FinCases

/-!
# Appendix A: Tropical Line Segments, Bend Points, and Vertex Hit-and-Run Extrapolation

This module formalizes Appendix A of
`main.tex` under standard Lean axioms:

* Extrapolated projection onto opposite simplex faces `\eqref{eq:tropproj2}`
  (`extrapolatedProj`, `extrapolatedProj_mem_tconv`, `extrapolatedProj_mem_tconv_self`).
* Tropical line segments (`tropSegment`) and explicit bend points `\eqref{eq:troline}`
  (`tropSegmentBendPoint`, `tropSegmentBendPoints`, `orderedTropSegmentBendPoint`), showing both
  coordinate-sorting agreement with `\eqref{eq:troline}` and exact piecewise Euclidean linearity
  (`tropSegment_eq_biUnion_segment`, `tropSegmentBendPoint_mem_tropSegment`,
  `card_tropSegmentBendPoints_le`).
* Min-tropical hyperplane distance invariance `\eqref{eq:hyp_dist_zero}`
  (`tropDistToMinHyperplane`, `tropDistToMinHyperplane_eq_zero_add`,
  `tropDistToMinHyperplane_eq_zero_iff`), proved directly from `minTropHyperplane`.
* Truncation of the extrapolated tropical segment at the first boundary hyperplane intersection
  (`harTruncateEndpoint`, `truncatedHARSegment`) and the Vertex Hit-and-Run with Extrapolation
  transition step (`harStep`, `IsHARStep`) of `\label{alg:HAR_extrapolation4}`, together with the
  worked boundary-truncation example (`exA2Vertices`, `exA2_boundary_truncation_witness`) from
  `\label{ex:app_ex}`.

## Main declarations

* `Papers.arxiv_2303_02539.extrapolatedProj`,
  `Papers.arxiv_2303_02539.extrapolatedProj_mem_tconv`
* `Papers.arxiv_2303_02539.tropSegment`,
  `Papers.arxiv_2303_02539.tropSegmentBendPoint`,
  `Papers.arxiv_2303_02539.tropSegmentBendPoints`,
  `Papers.arxiv_2303_02539.orderedTropSegmentBendPoint`,
  `Papers.arxiv_2303_02539.tropSegmentBendPoint_mem_tropSegment`,
  `Papers.arxiv_2303_02539.tropSegment_eq_biUnion_segment`
* `Papers.arxiv_2303_02539.tropDistToMinHyperplane`,
  `Papers.arxiv_2303_02539.tropDistToMinHyperplane_eq_zero_add`,
  `Papers.arxiv_2303_02539.tropDistToMinHyperplane_eq_zero_iff`
* `Papers.arxiv_2303_02539.harTruncateEndpoint`,
  `Papers.arxiv_2303_02539.truncatedHARSegment`,
  `Papers.arxiv_2303_02539.harStep`,
  `Papers.arxiv_2303_02539.IsHARStep`,
  `Papers.arxiv_2303_02539.exA2Vertices`,
  `Papers.arxiv_2303_02539.exA2_boundary_truncation_witness`

## Source correspondence

* Appendix A, `\eqref{eq:tropproj2}`: `extrapolatedProj`, `extrapolatedProj_mem_tconv`,
  `extrapolatedProj_mem_tconv_self`, `extrapolatedProj_eq_tropProj`,
  `tropDist_extrapolatedProj_le`.
* Appendix A, `\label{eq:troline}`: `tropSegment`, `mem_tropSegment_iff`,
  `tropSegmentBendPoint`, `tropSegmentBendPoints`, `orderedTropSegmentBendPoint`,
  `tropSMul_sup_apply_of_antitone`, `tropSegmentBendPoint_mem_tropSegment`,
  `tropSegment_eq_biUnion_segment`, `card_tropSegmentBendPoints_le`.
* Appendix A, `\eqref{eq:hyp_dist_zero}`: `tropDistToMinHyperplane`,
  `tropDistToMinHyperplane_eq_zero_add`, `tropDistToMinHyperplane_eq_zero_iff`.
* Appendix A, `\label{ex:app_ex}`: `harTruncateEndpoint`,
  `truncatedHARSegment`, `harStep`, `IsHARStep`, `exA2Vertices`,
  `exA2_boundary_truncation_witness`.

## Formalization Notes

None in this module. (The explicit coordinate tuples on the right-hand side of `\eqref{eq:troline}`
implicitly use the Maclagan--Sturmfels coordinate ordering `v_1 - u_1 ≥ ... ≥ v_e - u_e`,
stated explicitly in `tropSMul_sup_apply_of_antitone`.)
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

open Set

/-! ### 1. Extrapolated Projection onto Opposite Faces `\eqref{eq:tropproj2}` -/

/-- Extrapolated projection `\eqref{eq:tropproj2}` of `x` from `v₀` onto the tropical convex hull
of the complementary subset `V' \setminus \{v₀\}`:
`π_{V'^{-i}}(x) = ⨁_{v ∈ V' \ {v₀}} λ(v) ⊙ v`, where `λ(v) = min_k (normVec x k - normVec v k)`.
If `V' \setminus \{v₀\}` is empty, defaults to `x`. -/
noncomputable def extrapolatedProj {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) : TropProjTorus e := by
  classical
  exact if h : (V'.erase v₀).Nonempty then
    let lam : TropProjTorus e → ℝ := fun v ↦
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin e ↦ normVec x k - normVec v k)
    mkProj (tropLinComb (V'.erase v₀) h lam normVec)
  else x

theorem extrapolatedProj_def {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e)
    (h : (V'.erase v₀).Nonempty) :
    extrapolatedProj V' v₀ x =
      mkProj (tropLinComb (V'.erase v₀) h
        (fun v ↦ Finset.univ.inf' Finset.univ_nonempty (fun k : Fin e ↦ normVec x k - normVec v k))
        normVec) := by
  dsimp only [extrapolatedProj]
  split_ifs with h'
  · refine congrArg mkProj (funext fun k ↦ ?_)
    simp only [tropLinComb_apply]
    let f : TropProjTorus e → ℝ := fun v ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin e ↦ normVec x j - normVec v j) +
        normVec v k
    have hsup_le : ∀ (inst₁ inst₂ : DecidableEq (TropProjTorus e))
        {h₁ : (@Finset.erase _ inst₁ V' v₀).Nonempty}
        {h₂ : (@Finset.erase _ inst₂ V' v₀).Nonempty},
        (@Finset.erase _ inst₁ V' v₀).sup' h₁ f ≤
          (@Finset.erase _ inst₂ V' v₀).sup' h₂ f := fun inst₁ inst₂ {_ _} ↦ by
      cases Subsingleton.elim inst₁ inst₂
      exact le_rfl
    exact le_antisymm (hsup_le _ _) (hsup_le _ _)
  · exfalso; apply h'
    rcases h with ⟨v, hv⟩
    exact ⟨v, by simpa only [Finset.mem_erase] using hv⟩

/-- `extrapolatedProj V' v₀ x` always lies in `tconv (V'.erase v₀)` when `V'.erase v₀` is
nonempty (`\eqref{eq:tropproj2}`). -/
theorem extrapolatedProj_mem_tconv {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e)
    (h : (V'.erase v₀).Nonempty) :
    extrapolatedProj V' v₀ x ∈ tconv (V'.erase v₀) := by
  rw [extrapolatedProj_def V' v₀ x h, mem_tconv_iff_exists_tropLinComb h]
  exact ⟨_, rfl⟩

/-- `extrapolatedProj V' v₀ x` lies in `tconv V'` whenever `V'` has an element distinct from `v₀`.
-/
theorem extrapolatedProj_mem_tconv_self {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e)
    (h : ∃ v ∈ V', v ≠ v₀) :
    extrapolatedProj V' v₀ x ∈ tconv V' := by
  classical
  obtain ⟨v, hv, hne⟩ := h
  have hne_er : (V'.erase v₀).Nonempty := ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩⟩
  exact tconv_mono (Finset.erase_subset v₀ V') (extrapolatedProj_mem_tconv V' v₀ x hne_er)

/-- Coordinatewise agreement between `extrapolatedProj V' v₀ x` and `tropProj (V'.erase v₀) h x`
(`\eqref{eq:tropproj2}`). -/
theorem extrapolatedProj_eq_tropProj {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e)
    (h : (V'.erase v₀).Nonempty) :
    extrapolatedProj V' v₀ x = tropProj (V'.erase v₀) h x := by
  rw [extrapolatedProj_def V' v₀ x h]; rfl

/-- `extrapolatedProj V' v₀ x` minimizes `tropDist x` over the opposite face `tconv (V'.erase v₀)`.
-/
theorem tropDist_extrapolatedProj_le {e : ℕ} [NeZero e] [DecidableEq (TropProjTorus e)]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e)
    (h : (V'.erase v₀).Nonempty) {y : TropProjTorus e} (hy : y ∈ tconv (V'.erase v₀)) :
    tropDist x (extrapolatedProj V' v₀ x) ≤ tropDist x y := by
  rw [extrapolatedProj_eq_tropProj V' v₀ x h]
  exact tropDist_tropProj_le (V'.erase v₀) h x hy

/-! ### 2. Tropical Line Segments and Bend Points `\eqref{eq:troline}` -/

/-- The tropical line segment `Γ_{u,v} = tconv {u, v}` between two points `u, v ∈ TropProjTorus e`.
-/
noncomputable def tropSegment {e : ℕ} (u v : TropProjTorus e) : Set (TropProjTorus e) := by
  classical exact tconv {u, v}

theorem tropSegment_def {e : ℕ} (u v : TropProjTorus e) :
    tropSegment u v = by classical exact tconv {u, v} := rfl

theorem left_mem_tropSegment {e : ℕ} (u v : TropProjTorus e) : u ∈ tropSegment u v := by
  classical exact mem_tconv_of_mem (Finset.mem_insert_self u {v})

theorem right_mem_tropSegment {e : ℕ} (u v : TropProjTorus e) : v ∈ tropSegment u v := by
  classical
  exact mem_tconv_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

/-- Any tropical segment between two points of a tropically convex set `S` stays inside `S`. -/
theorem tropSegment_subset_of_isTropConvex {e : ℕ} {S : Set (TropProjTorus e)}
    (hS : IsTropConvex S) {u v : TropProjTorus e} (hu : u ∈ S) (hv : v ∈ S) :
    tropSegment u v ⊆ S := by
  classical
  rw [tropSegment_def]
  refine tconv_minimal hS fun w hw ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl <;> assumption

/-- Tropical segment endpoint truncation monotonicity: if `b ∈ tropSegment u v`, then
`tropSegment u b ⊆ tropSegment u v`. -/
theorem tropSegment_subset_of_mem {e : ℕ} {u v b : TropProjTorus e} (hb : b ∈ tropSegment u v) :
    tropSegment u b ⊆ tropSegment u v := by
  have hconv : IsTropConvex (tropSegment u v) := by
    classical rw [tropSegment_def]; exact isTropConvex_tconv _
  exact tropSegment_subset_of_isTropConvex hconv (left_mem_tropSegment u v) hb

/-- Membership characterization for `tropSegment u v`: `x ∈ tropSegment u v` iff there exists
`t : ℝ` such that `x = mkProj (fun k ↦ max (t + normVec u k) (normVec v k))`. -/
theorem mem_tropSegment_iff {e : ℕ} [NeZero e] {u v x : TropProjTorus e} :
    x ∈ tropSegment u v ↔
      ∃ t : ℝ, x = mkProj (fun k : Fin e ↦ max (t + normVec u k) (normVec v k)) := by
  classical
  let s : Finset (TropProjTorus e) := {u, v}
  have hs : s.Nonempty := Finset.insert_nonempty u {v}
  have hsup2 : ∀ f : TropProjTorus e → ℝ, s.sup' hs f = max (f u) (f v) := fun f ↦
    le_antisymm (Finset.sup'_le _ _ fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_max_left _ _
      · rw [Finset.mem_singleton.mp hq]; exact le_max_right _ _)
      (max_le (Finset.le_sup' f (Finset.mem_insert_self u {v}))
        (Finset.le_sup' f (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))
  change x ∈ tconv s ↔ _
  rw [mem_tconv_iff_exists_tropLinComb hs]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a u - a v, ?_⟩
    have hcomb : tropLinComb s hs a normVec =
        tropSMul (a v) (fun k : Fin e ↦ max ((a u - a v) + normVec u k) (normVec v k)) := by
      ext k
      rw [tropLinComb_apply, hsup2 (fun l ↦ a l + normVec l k), tropSMul_apply]
      rcases le_total (a u + normVec u k) (a v + normVec v k) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [hcomb, mkProj_tropSMul]
  · rintro ⟨t, rfl⟩
    refine ⟨fun q ↦ if q = u then t else 0, ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · have hl : (fun k : Fin e ↦ max (t + normVec u k) (normVec u k)) =
          tropSMul (max t 0) (normVec u) := by
        ext k; simp only [tropSMul_apply]
        rcases le_total t 0 with ht | ht <;> simp [ht]
      have hr : tropLinComb s hs (fun q ↦ if q = u then t else 0) normVec =
          tropSMul t (normVec u) := by
        ext k; rw [tropLinComb_apply, hsup2]; simp [tropSMul_apply]
      rw [hl, hr, mkProj_tropSMul, mkProj_tropSMul]
    · congr 1; ext k
      rw [tropLinComb_apply, hsup2]
      simp [huv.symm]

/-- Explicit bend point `(normVec v m - normVec u m) ⊙ u ⊕ v` of `Γ_{u,v}` associated with
coordinate `m : Fin e` (`\eqref{eq:troline}`). -/
noncomputable def tropSegmentBendPoint {e : ℕ} [NeZero e] (u v : TropProjTorus e) (m : Fin e) :
    TropProjTorus e :=
  mkProj (fun k : Fin e ↦ max ((normVec v m - normVec u m) + normVec u k) (normVec v k))

theorem tropSegmentBendPoint_def {e : ℕ} [NeZero e] (u v : TropProjTorus e) (m : Fin e) :
    tropSegmentBendPoint u v m =
      mkProj (fun k : Fin e ↦ max ((normVec v m - normVec u m) + normVec u k) (normVec v k)) :=
  rfl

/-- Representative independence of `tropSegmentBendPoint`: computing `(v_m - u_m) ⊙ u ⊕ v` with
any representatives `u_rep, v_rep` projecting to `u, v` gives `tropSegmentBendPoint u v m`. -/
theorem mkProj_max_sub_add_eq_bendPoint {e : ℕ} [NeZero e] {u_rep v_rep : Fin e → ℝ}
    (m : Fin e) :
    mkProj (fun k : Fin e ↦ max ((v_rep m - u_rep m) + u_rep k) (v_rep k)) =
      tropSegmentBendPoint (mkProj u_rep) (mkProj v_rep) m := by
  rw [tropSegmentBendPoint_def, mkProj_eq_mkProj_iff]
  refine ⟨v_rep 0, fun k ↦ ?_⟩
  simp only [normVec_mkProj_apply]
  rcases le_total ((v_rep m - u_rep m) + u_rep k) (v_rep k) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- Coordinatewise formula from `\eqref{eq:troline}` under descending difference order
`v_1 - u_1 ≥ v_2 - u_2 ≥ ... ≥ v_e - u_e`. -/
theorem tropSMul_sup_apply_of_antitone {e : ℕ} {u_rep v_rep : Fin e → ℝ}
    (hanti : Antitone (fun k : Fin e ↦ v_rep k - u_rep k)) (m k : Fin e) :
    max ((v_rep m - u_rep m) + u_rep k) (v_rep k) =
      if k ≤ m then v_rep k else (v_rep m - u_rep m) + u_rep k := by
  split_ifs with hkm
  · exact max_eq_right (by linarith [hanti hkm])
  · have hmk : m ≤ k := le_of_not_ge hkm
    exact max_eq_left (by linarith [hanti hmk])

/-- Boundary formulas from `\eqref{eq:troline}` under descending order: index `Fin.last d` yields
`v_rep` verbatim, while index `0` projects to `mkProj u_rep`. -/
theorem tropSMul_sup_endpoints_of_antitone {d : ℕ} {u_rep v_rep : Fin (d + 1) → ℝ}
    (hanti : Antitone (fun k : Fin (d + 1) ↦ v_rep k - u_rep k)) :
    (fun k ↦ max ((v_rep (Fin.last d) - u_rep (Fin.last d)) + u_rep k) (v_rep k)) = v_rep ∧
      mkProj (fun k ↦ max ((v_rep 0 - u_rep 0) + u_rep k) (v_rep k)) = mkProj u_rep := by
  refine ⟨funext fun k ↦ ?_, ?_⟩
  · rw [tropSMul_sup_apply_of_antitone hanti (Fin.last d) k]; simp [Fin.le_last k]
  · rw [mkProj_eq_mkProj_iff]
    refine ⟨v_rep 0 - u_rep 0, fun k ↦ ?_⟩
    rw [tropSMul_sup_apply_of_antitone hanti 0 k]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp
    · split_ifs with h
      · exact absurd (le_antisymm h (Fin.zero_le _)) (Fin.succ_ne_zero j)
      · ring

/-- Every bend point `tropSegmentBendPoint u v m` lies in `tropSegment u v`. -/
theorem tropSegmentBendPoint_mem_tropSegment {e : ℕ} [NeZero e] (u v : TropProjTorus e)
    (m : Fin e) : tropSegmentBendPoint u v m ∈ tropSegment u v :=
  mem_tropSegment_iff.mpr ⟨normVec v m - normVec u m, rfl⟩

/-- Finite collection `B` of all bend points of `Γ_{u,v}` (`\eqref{eq:troline}`). -/
noncomputable def tropSegmentBendPoints {e : ℕ} [NeZero e] (u v : TropProjTorus e) :
    Finset (TropProjTorus e) := by
  classical exact Finset.univ.image (tropSegmentBendPoint u v)

/-- `card (tropSegmentBendPoints u v) ≤ e` (`\eqref{eq:troline}`). -/
theorem card_tropSegmentBendPoints_le {e : ℕ} [NeZero e] (u v : TropProjTorus e) :
    (tropSegmentBendPoints u v).card ≤ e := by
  classical
  simpa [tropSegmentBendPoints] using Finset.card_image_le (f := tropSegmentBendPoint u v)
    (s := (Finset.univ : Finset (Fin e)))

/-- The left endpoint `u` always belongs to `tropSegmentBendPoints u v`. -/
theorem left_mem_tropSegmentBendPoints {e : ℕ} [NeZero e] (u v : TropProjTorus e) :
    u ∈ tropSegmentBendPoints u v := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin e ↦ normVec v k - normVec u k)
  rw [tropSegmentBendPoints, Finset.mem_image]
  refine ⟨m, Finset.mem_univ m, ?_⟩
  rw [tropSegmentBendPoint_def]
  have heq : (fun k : Fin e ↦ max ((normVec v m - normVec u m) + normVec u k) (normVec v k)) =
      tropSMul (normVec v m - normVec u m) (normVec u) := by
    ext k; simp only [tropSMul_apply]
    have hle := Finset.le_sup' (fun j : Fin e ↦ normVec v j - normVec u j) (Finset.mem_univ k)
    exact max_eq_left (by linarith)
  rw [heq, mkProj_tropSMul, mkProj_normVec]

/-- The right endpoint `v` always belongs to `tropSegmentBendPoints u v`. -/
theorem right_mem_tropSegmentBendPoints {e : ℕ} [NeZero e] (u v : TropProjTorus e) :
    v ∈ tropSegmentBendPoints u v := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin e ↦ normVec v k - normVec u k)
  rw [tropSegmentBendPoints, Finset.mem_image]
  refine ⟨m, Finset.mem_univ m, ?_⟩
  rw [tropSegmentBendPoint_def]
  have heq : (fun k : Fin e ↦ max ((normVec v m - normVec u m) + normVec u k) (normVec v k)) =
      normVec v := by
    ext k
    have hle := Finset.inf'_le (fun j : Fin e ↦ normVec v j - normVec u j) (Finset.mem_univ k)
    exact max_eq_right (by linarith)
  rw [heq, mkProj_normVec]

/-- Bend points of `Γ_{u,v}` ordered in descending order of `normVec v k - normVec u k`,
so index `0` equals `u` and index `⟨e - 1, _⟩` equals `v`. -/
noncomputable def orderedTropSegmentBendPoint {e : ℕ} [NeZero e] (u v : TropProjTorus e)
    (j : Fin e) : TropProjTorus e :=
  tropSegmentBendPoint u v (Tuple.sortDesc (fun k : Fin e ↦ normVec v k - normVec u k) j)

theorem orderedTropSegmentBendPoint_def {e : ℕ} [NeZero e] (u v : TropProjTorus e) (j : Fin e) :
    orderedTropSegmentBendPoint u v j =
      tropSegmentBendPoint u v (Tuple.sortDesc (fun k : Fin e ↦ normVec v k - normVec u k) j) :=
  rfl

theorem orderedTropSegmentBendPoint_mem_tropSegment {e : ℕ} [NeZero e] (u v : TropProjTorus e)
    (j : Fin e) : orderedTropSegmentBendPoint u v j ∈ tropSegment u v :=
  tropSegmentBendPoint_mem_tropSegment u v _

theorem orderedTropSegmentBendPoint_zero {e : ℕ} [NeZero e] (u v : TropProjTorus e) :
    orderedTropSegmentBendPoint u v 0 = u := by
  let c : Fin e → ℝ := fun k ↦ normVec v k - normVec u k
  have hanti : Antitone (c ∘ Tuple.sortDesc c) := Tuple.antitone_sortDesc c
  rw [orderedTropSegmentBendPoint_def, tropSegmentBendPoint_def]
  have heq : (fun k : Fin e ↦ max (c (Tuple.sortDesc c 0) + normVec u k) (normVec v k)) =
      tropSMul (c (Tuple.sortDesc c 0)) (normVec u) := by
    ext k; simp only [tropSMul_apply]
    let k' := (Tuple.sortDesc c).symm k
    have hk' : c k ≤ c (Tuple.sortDesc c 0) := by
      have h0 : (0 : Fin e) ≤ k' := Fin.zero_le k'
      simpa [k'] using hanti h0
    exact max_eq_left (by linarith)
  rw [heq, mkProj_tropSMul, mkProj_normVec]

theorem orderedTropSegmentBendPoint_last {d : ℕ} (u v : TropProjTorus (d + 1)) :
    orderedTropSegmentBendPoint u v (Fin.last d) = v := by
  let c : Fin (d + 1) → ℝ := fun k ↦ normVec v k - normVec u k
  have hanti : Antitone (c ∘ Tuple.sortDesc c) := Tuple.antitone_sortDesc c
  rw [orderedTropSegmentBendPoint_def, tropSegmentBendPoint_def]
  have heq : (fun k : Fin (d + 1) ↦
      max (c (Tuple.sortDesc c (Fin.last d)) + normVec u k) (normVec v k)) = normVec v := by
    ext k
    let k' := (Tuple.sortDesc c).symm k
    have hk' : c (Tuple.sortDesc c (Fin.last d)) ≤ c k := by
      have hlast : k' ≤ Fin.last d := Fin.le_last k'
      simpa [k'] using hanti hlast
    exact max_eq_right (by linarith)
  rw [heq, mkProj_normVec]

private theorem orderedTropSegmentBendPoint_last_idx {e : ℕ} [NeZero e]
    (u v : TropProjTorus e)
    (h : e - 1 < e := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne e)) Nat.one_pos) :
    orderedTropSegmentBendPoint u v ⟨e - 1, h⟩ = v := by
  let c : Fin e → ℝ := fun k ↦ normVec v k - normVec u k
  have hanti : Antitone (c ∘ Tuple.sortDesc c) := Tuple.antitone_sortDesc c
  rw [orderedTropSegmentBendPoint_def, tropSegmentBendPoint_def]
  have heq : (fun k : Fin e ↦
      max (c (Tuple.sortDesc c ⟨e - 1, h⟩) + normVec u k) (normVec v k)) = normVec v := by
    ext k
    let k' := (Tuple.sortDesc c).symm k
    have hk' : c (Tuple.sortDesc c ⟨e - 1, h⟩) ≤ c k := by
      have hlast : k' ≤ ⟨e - 1, h⟩ := Fin.le_def.mpr (by have := k'.isLt; simp; omega)
      simpa [k'] using hanti hlast
    exact max_eq_right (by linarith)
  rw [heq, mkProj_normVec]

/-- In ambient dimension `e = 1`, `TropProjTorus 1` is a singleton and `tropSegment u v = {u}`. -/
theorem tropSegment_fin1 (u v : TropProjTorus 1) : tropSegment u v = {u} := by
  ext x; simp only [Set.mem_singleton_iff]
  have hsub : Subsingleton (TropProjTorus 1) := ⟨fun a b ↦ by
    obtain ⟨va, rfl⟩ := mkProj_surjective a; obtain ⟨vb, rfl⟩ := mkProj_surjective b
    rw [mkProj_eq_mkProj_iff]
    exact ⟨va 0 - vb 0, fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; ring⟩⟩
  exact ⟨fun _ ↦ Subsingleton.elim x u, fun hx ↦ hx ▸ left_mem_tropSegment u v⟩

/-- Piecewise Euclidean linearity of tropical line segments (`\eqref{eq:troline}`): for `2 ≤ e`,
`tropSegment u v` equals the union of the `e - 1` Euclidean line segments connecting consecutive
ordered bend points `orderedTropSegmentBendPoint u v`. -/
theorem tropSegment_eq_biUnion_segment {e : ℕ} [NeZero e] (he : 2 ≤ e) (u v : TropProjTorus e) :
    tropSegment u v =
      ⋃ r : Fin (e - 1),
        segment ℝ (orderedTropSegmentBendPoint u v ⟨r.val, by omega⟩)
          (orderedTropSegmentBendPoint u v ⟨r.val + 1, by omega⟩) := by
  let c : Fin e → ℝ := fun k ↦ normVec v k - normVec u k
  let σ : Equiv.Perm (Fin e) := Tuple.sortDesc c
  have hanti : Antitone (c ∘ σ) := Tuple.antitone_sortDesc c
  let p : ℝ → TropProjTorus e :=
    fun t ↦ mkProj (fun k : Fin e ↦ max (t + normVec u k) (normVec v k))
  have hp_affine : ∀ (r : Fin (e - 1)) {t : ℝ},
      c (σ ⟨r.val + 1, by omega⟩) ≤ t → t ≤ c (σ ⟨r.val, by omega⟩) →
      p t ∈ segment ℝ (orderedTropSegmentBendPoint u v ⟨r.val, by omega⟩)
        (orderedTropSegmentBendPoint u v ⟨r.val + 1, by omega⟩) := by
    intro r t hlo hhi
    let i₀ : Fin e := ⟨r.val, by omega⟩
    let i₁ : Fin e := ⟨r.val + 1, by omega⟩
    have hle_end : c (σ i₁) ≤ c (σ i₀) := hanti (Fin.le_def.mpr (by simp [i₀, i₁]))
    by_cases heq_c : c (σ i₀) = c (σ i₁)
    · have ht_eq : t = c (σ i₀) := le_antisymm hhi (heq_c ▸ hlo)
      have hpt : p t = orderedTropSegmentBendPoint u v ⟨r.val, by omega⟩ := by
        rw [ht_eq]; rfl
      rw [hpt]
      exact left_mem_segment ℝ _ _
    · have hlt : c (σ i₁) < c (σ i₀) := lt_of_le_of_ne hle_end (Ne.symm heq_c)
      let Δ : ℝ := c (σ i₀) - c (σ i₁)
      have hΔ : 0 < Δ := sub_pos.mpr hlt
      let α : ℝ := (c (σ i₀) - t) / Δ
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hhi) hΔ.le
      have hα1 : α ≤ 1 := (div_le_one hΔ).mpr (by dsimp [Δ]; linarith)
      have hcomb : (1 - α) • orderedTropSegmentBendPoint u v i₀ +
          α • orderedTropSegmentBendPoint u v i₁ = p t := by
        simp only [orderedTropSegmentBendPoint_def, tropSegmentBendPoint_def, p,
          ← map_smul, ← map_add]
        congr 1; ext k
        have hcoord : (1 - α) * max (c (σ i₀) + normVec u k) (normVec v k) +
            α * max (c (σ i₁) + normVec u k) (normVec v k) =
              max (t + normVec u k) (normVec v k) := by
          let j := σ.symm k
          have hj : σ j = k := σ.apply_symm_apply k
          have hjt : t = (1 - α) * c (σ i₀) + α * c (σ i₁) := by
            dsimp [α, Δ]; field_simp [hΔ.ne']; ring
          rcases le_or_gt j i₀ with hji | hij
          · have hck0 : c (σ i₀) ≤ c k := by simpa [j, hj] using hanti hji
            have hck1 : c (σ i₁) ≤ c k := hle_end.trans hck0
            rw [max_eq_right (by dsimp [c] at hck0; linarith),
              max_eq_right (by dsimp [c] at hck1; linarith),
              max_eq_right (by dsimp [c] at hck1; linarith)]
            ring
          · have hi1j : i₁ ≤ j := Fin.le_def.mpr (by simp only [i₁, Fin.lt_def, i₀] at hij ⊢; omega)
            have hck1 : c k ≤ c (σ i₁) := by simpa [j, hj] using hanti hi1j
            have hck0 : c k ≤ c (σ i₀) := hck1.trans hle_end
            rw [max_eq_left (by dsimp [c] at hck0; linarith),
              max_eq_left (by dsimp [c] at hck1; linarith),
              max_eq_left (by dsimp [c] at hck1; linarith), hjt]
            ring
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcoord
      exact ⟨1 - α, α, sub_nonneg.mpr hα1, hα0, by ring, hcomb⟩
  ext x
  rw [mem_tropSegment_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨t, rfl⟩
    let r₀ : Fin (e - 1) := ⟨0, by omega⟩
    let rlast : Fin (e - 1) := ⟨e - 2, by omega⟩
    by_cases htop : c (σ 0) ≤ t
    · refine ⟨r₀, ?_⟩
      have hpu : mkProj (fun k : Fin e ↦ max (t + normVec u k) (normVec v k)) =
          orderedTropSegmentBendPoint u v ⟨r₀.val, by omega⟩ := by
        have h0 : (⟨r₀.val, by omega⟩ : Fin e) = 0 := Fin.ext rfl
        rw [h0, orderedTropSegmentBendPoint_zero]
        have heq : (fun k : Fin e ↦ max (t + normVec u k) (normVec v k)) =
            tropSMul t (normVec u) := by
          ext k; simp only [tropSMul_apply]
          have hck : c k ≤ c (σ 0) := by
            simpa using hanti (Fin.zero_le (σ.symm k))
          exact max_eq_left (by dsimp [c] at hck; linarith)
        rw [heq, mkProj_tropSMul, mkProj_normVec]
      rw [hpu]
      exact left_mem_segment ℝ _ _
    · push Not at htop
      by_cases hbot : t ≤ c (σ ⟨e - 1, by omega⟩)
      · refine ⟨rlast, ?_⟩
        have hpv : mkProj (fun k : Fin e ↦ max (t + normVec u k) (normVec v k)) =
            orderedTropSegmentBendPoint u v ⟨rlast.val + 1, by omega⟩ := by
          have hlast_idx : (⟨rlast.val + 1, by omega⟩ : Fin e) =
              ⟨e - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne e)) Nat.one_pos⟩ := by
            ext; dsimp [rlast]; omega
          rw [hlast_idx, orderedTropSegmentBendPoint_last_idx u v]
          have heq : (fun k : Fin e ↦ max (t + normVec u k) (normVec v k)) = normVec v := by
            ext k
            have hck : c (σ ⟨e - 1, by omega⟩) ≤ c k := by
              have hle : σ.symm k ≤ ⟨e - 1, by omega⟩ :=
                Fin.le_def.mpr (by have := (σ.symm k).isLt; simp; omega)
              simpa using hanti hle
            exact max_eq_right (by dsimp [c] at hck; linarith)
          rw [heq, mkProj_normVec]
        rw [hpv]
        exact right_mem_segment ℝ _ _
      · push Not at hbot
        let S : Finset (Fin (e - 1)) :=
          Finset.univ.filter fun r : Fin (e - 1) ↦ t ≤ c (σ ⟨r.val, by omega⟩)
        have hSne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop.le⟩⟩
        let rstar := S.max' hSne
        refine ⟨rstar, hp_affine rstar ?_ (Finset.mem_filter.mp (S.max'_mem hSne)).2⟩
        by_contra hlt_c
        push Not at hlt_c
        have hr_lt : rstar.val + 1 < e - 1 := by
          by_contra hge
          have heq_last : (⟨rstar.val + 1, by omega⟩ : Fin e) = ⟨e - 1, by omega⟩ := by
            ext; dsimp; have := rstar.isLt; omega
          rw [heq_last] at hlt_c; linarith
        let rnext : Fin (e - 1) := ⟨rstar.val + 1, hr_lt⟩
        have hrnext_mem : rnext ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_c.le⟩
        have hle_max := Finset.le_max' S rnext hrnext_mem
        have hv : rnext.val ≤ rstar.val := Fin.le_def.mp hle_max
        dsimp [rnext] at hv; omega
  · rintro ⟨r, hx⟩
    rw [segment_eq_image] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    let i₀ : Fin e := ⟨r.val, by omega⟩
    let i₁ : Fin e := ⟨r.val + 1, by omega⟩
    have hle_end : c (σ i₁) ≤ c (σ i₀) := hanti (Fin.le_def.mpr (by simp [i₀, i₁]))
    let t : ℝ := (1 - α) * c (σ i₀) + α * c (σ i₁)
    refine ⟨t, ?_⟩
    simp only [orderedTropSegmentBendPoint_def, tropSegmentBendPoint_def,
      ← map_smul, ← map_add]
    congr 1; ext k
    have hcoord : (1 - α) * max (c (σ i₀) + normVec u k) (normVec v k) +
        α * max (c (σ i₁) + normVec u k) (normVec v k) = max (t + normVec u k) (normVec v k) := by
      let j := σ.symm k
      have hj : σ j = k := σ.apply_symm_apply k
      have hα0 : 0 ≤ α := hα.1
      have hα1 : α ≤ 1 := hα.2
      have hlo : c (σ i₁) ≤ t := by
        dsimp [t]; nlinarith
      have hhi : t ≤ c (σ i₀) := by
        dsimp [t]; nlinarith
      rcases le_or_gt j i₀ with hji | hij
      · have hck0 : c (σ i₀) ≤ c k := by simpa [j, hj] using hanti hji
        have hck1 : c (σ i₁) ≤ c k := hle_end.trans hck0
        rw [max_eq_right (by dsimp [c] at hck0; linarith),
          max_eq_right (by dsimp [c] at hck1; linarith),
          max_eq_right (by dsimp [c] at hck1; linarith)]
        ring
      · have hi1j : i₁ ≤ j := Fin.le_def.mpr (by simp only [i₁, Fin.lt_def, i₀] at hij ⊢; omega)
        have hck1 : c k ≤ c (σ i₁) := by simpa [j, hj] using hanti hi1j
        have hck0 : c k ≤ c (σ i₀) := hck1.trans hle_end
        rw [max_eq_left (by dsimp [c] at hck0; linarith),
          max_eq_left (by dsimp [c] at hck1; linarith),
          max_eq_left (by dsimp [c] at hck1; linarith)]
        dsimp [t]; ring
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcoord

/-! ### 3. Min-Tropical Hyperplane Distance `\eqref{eq:hyp_dist_zero}` -/

/-- Every min-tropical hyperplane `minTropHyperplane ω` is closed in `TropProjTorus e`. -/
theorem isClosed_minTropHyperplane {e : ℕ} [NeZero e] (ω : TropProjTorus e) :
    IsClosed (minTropHyperplane ω) := by
  rw [← isOpen_compl_iff, compl_minTropHyperplane_eq_iUnion_openMinSector]
  exact isOpen_iUnion fun i ↦ isOpen_openMinSector ω i

/-- For `2 ≤ e`, `-ω ∈ minTropHyperplane ω` and in particular `(minTropHyperplane ω).Nonempty`.
-/
theorem neg_mem_minTropHyperplane {e : ℕ} (he : 2 ≤ e) (ω : TropProjTorus e) :
    -ω ∈ minTropHyperplane ω := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← map_neg, mem_minTropHyperplane_of_reps rfl rfl]
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by
    have hv := congr_arg Fin.val h; dsimp at hv; omega,
    fun k ↦ by simp, fun k ↦ by simp⟩

/-- Translation equivalence for min-tropical hyperplanes: `y ∈ minTropHyperplane ω` iff
`y + ω ∈ minTropHyperplane 0`. -/
theorem mem_minTropHyperplane_iff_add_mem_zero {e : ℕ} (y ω : TropProjTorus e) :
    y ∈ minTropHyperplane ω ↔ y + ω ∈ minTropHyperplane 0 := by
  obtain ⟨u, rfl⟩ := mkProj_surjective y
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← map_add, ← map_zero mkProj, mem_minTropHyperplane_of_reps rfl rfl,
    mem_minTropHyperplane_of_reps rfl rfl]
  simp only [Pi.zero_apply, zero_add, Pi.add_apply, add_comm (w _)]

/-- Tropical distance from `x` to the min-tropical hyperplane `minTropHyperplane ω`:
`d_tr(x, H_ω^{min}) = inf_{y ∈ H_ω^{min}} d_tr(x, y)`. -/
noncomputable def tropDistToMinHyperplane {e : ℕ} [NeZero e] (x ω : TropProjTorus e) : ℝ :=
  sInf (tropDist x '' minTropHyperplane ω)

theorem tropDistToMinHyperplane_def {e : ℕ} [NeZero e] (x ω : TropProjTorus e) :
    tropDistToMinHyperplane x ω = sInf (tropDist x '' minTropHyperplane ω) := rfl

/-- Nonnegativity of `tropDistToMinHyperplane x ω`. -/
theorem tropDistToMinHyperplane_nonneg {e : ℕ} [NeZero e] (x ω : TropProjTorus e) :
    0 ≤ tropDistToMinHyperplane x ω := by
  rw [tropDistToMinHyperplane_def]
  exact Real.sInf_nonneg fun d ⟨y, _, hy⟩ ↦ hy ▸ tropDist_nonneg x y

/-- Min-tropical hyperplane distance translation invariance `\eqref{eq:hyp_dist_zero}`:
`d_tr(x, H_ω^{min}) = d_tr(x + ω, H_0^{min})`. -/
theorem tropDistToMinHyperplane_eq_zero_add {e : ℕ} [NeZero e] (x ω : TropProjTorus e) :
    tropDistToMinHyperplane x ω = tropDistToMinHyperplane (x + ω) 0 := by
  rw [tropDistToMinHyperplane_def, tropDistToMinHyperplane_def]
  congr 1; ext d; simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y + ω, (mem_minTropHyperplane_iff_add_mem_zero y ω).mp hy, tropDist_add_right x y ω⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z - ω, (mem_minTropHyperplane_iff_add_mem_zero (z - ω) ω).mpr (by simpa), ?_⟩
    have h := tropDist_add_right x (z - ω) ω
    simpa [sub_add_cancel] using h.symm

/-- For `2 ≤ e`, `tropDistToMinHyperplane x ω = 0` holds if and only if `x ∈ minTropHyperplane ω`.
-/
theorem tropDistToMinHyperplane_eq_zero_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (x ω : TropProjTorus e) :
    tropDistToMinHyperplane x ω = 0 ↔ x ∈ minTropHyperplane ω := by
  constructor
  · intro h0
    by_contra hnot
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
    subst hd
    have hopen : IsOpen (minTropHyperplane ω)ᶜ := (isClosed_minTropHyperplane ω).isOpen_compl
    have hnhds : (chartContinuousLinearEquiv d).symm ⁻¹' (minTropHyperplane ω)ᶜ ∈
        nhds (chartContinuousLinearEquiv d x) :=
      (chartContinuousLinearEquiv d).symm.continuous.continuousAt (by
        rw [(chartContinuousLinearEquiv d).symm_apply_apply]
        exact hopen.mem_nhds hnot)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hsub⟩ := hnhds
    have hlb : ∀ y ∈ minTropHyperplane ω, ε ≤ tropDist x y := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      have hdist : dist (chartContinuousLinearEquiv d y) (chartContinuousLinearEquiv d x) < ε := by
        rw [dist_eq_norm, norm_sub_rev, chartContinuousLinearEquiv_apply,
          chartContinuousLinearEquiv_apply]
        exact (norm_chartLinearEquiv_sub_le_tropDist x y).trans_lt hlt
      have hy_not := hsub hdist
      rw [Set.mem_preimage, (chartContinuousLinearEquiv d).symm_apply_apply] at hy_not
      exact hy_not hy
    have hne : (tropDist x '' minTropHyperplane ω).Nonempty :=
      ⟨tropDist x (-ω), -ω, neg_mem_minTropHyperplane he ω, rfl⟩
    have hle_sInf : ε ≤ tropDistToMinHyperplane x ω := by
      rw [tropDistToMinHyperplane_def]
      exact le_csInf hne fun r ⟨y, hy, hr⟩ ↦ hr ▸ hlb y hy
    linarith
  · intro hx
    rw [tropDistToMinHyperplane_def]
    refine le_antisymm ?_ (Real.sInf_nonneg fun d ⟨y, _, hy⟩ ↦ hy ▸ tropDist_nonneg x y)
    exact csInf_le ⟨0, fun d ⟨y, _, hy⟩ ↦ hy ▸ tropDist_nonneg x y⟩ ⟨x, hx, tropDist_self x⟩

/-! ### 4. Vertex HAR Extrapolation & `\label{ex:app_ex}` -/

/-- Endpoint selected by Vertex HAR with Extrapolation when
truncating `Γ_{π_{V'^{-i}}(x), v₀}` at the first interior bend point (ordered from `π` toward
`v₀`, excluding `π` and `v₀`) having zero distance to some arrangement hyperplane `H_{-v}^{min}`
(`v ∈ V'`). If no interior bend point hits `minHyperplaneArrangement V'`, returns `v₀`. -/
noncomputable def harTruncateEndpoint {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) : TropProjTorus e := by
  classical
  let π := extrapolatedProj V' v₀ x
  let hits : Finset (Fin e) := Finset.univ.filter fun j : Fin e ↦
    let b := orderedTropSegmentBendPoint π v₀ j
    b ≠ π ∧ b ≠ v₀ ∧ ∃ v ∈ V', tropDistToMinHyperplane b (-v) = 0
  exact if h : hits.Nonempty then orderedTropSegmentBendPoint π v₀ (hits.min' h) else v₀

theorem harTruncateEndpoint_mem_tropSegment {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) :
    harTruncateEndpoint V' v₀ x ∈ tropSegment (extrapolatedProj V' v₀ x) v₀ := by
  classical
  dsimp [harTruncateEndpoint]
  split_ifs with h
  · exact orderedTropSegmentBendPoint_mem_tropSegment _ _ _
  · exact right_mem_tropSegment _ _

/-- Truncated tropical line segment `Γ^k = Γ_{π_{V'^{-i}}(x), b}` constructed by
`\label{alg:HAR_extrapolation4}`. -/
noncomputable def truncatedHARSegment {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) : Set (TropProjTorus e) :=
  tropSegment (extrapolatedProj V' v₀ x) (harTruncateEndpoint V' v₀ x)

theorem truncatedHARSegment_def {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) :
    truncatedHARSegment V' v₀ x =
      tropSegment (extrapolatedProj V' v₀ x) (harTruncateEndpoint V' v₀ x) := rfl

/-- The truncated segment `truncatedHARSegment V' v₀ x` is always a subset of the full extrapolated
tropical segment `tropSegment (extrapolatedProj V' v₀ x) v₀`. -/
theorem truncatedHARSegment_subset_tropSegment {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) :
    truncatedHARSegment V' v₀ x ⊆ tropSegment (extrapolatedProj V' v₀ x) v₀ :=
  tropSegment_subset_of_mem (harTruncateEndpoint_mem_tropSegment V' v₀ x)

/-- Whenever `v₀ ∈ V'` and `V'` has another vertex distinct from `v₀`,
`truncatedHARSegment V' v₀ x ⊆ tconv V'`. -/
theorem truncatedHARSegment_subset_tconv {e : ℕ} [NeZero e]
    {V' : Finset (TropProjTorus e)} {v₀ : TropProjTorus e}
    (hv₀ : v₀ ∈ V') (hne : ∃ v ∈ V', v ≠ v₀) (x : TropProjTorus e) :
    truncatedHARSegment V' v₀ x ⊆ tconv V' :=
  (truncatedHARSegment_subset_tropSegment V' v₀ x).trans
    (tropSegment_subset_of_isTropConvex (isTropConvex_tconv V')
      (extrapolatedProj_mem_tconv_self V' v₀ x hne) (mem_tconv_of_mem hv₀))

/-- Parametrized Vertex HAR extrapolation transition step generating a point on
`truncatedHARSegment V' v₀ x` for parameter `t : ℝ`. -/
noncomputable def harStep {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) (t : ℝ) : TropProjTorus e :=
  mkProj (fun k : Fin e ↦
    max (t + normVec (extrapolatedProj V' v₀ x) k) (normVec (harTruncateEndpoint V' v₀ x) k))

/-- Transition predicate `IsHARStep V' x y`:
`y` lies on `truncatedHARSegment V' v₀ x` for some `v₀ ∈ V'` with nonempty complement. -/
def IsHARStep {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (x y : TropProjTorus e) : Prop :=
  ∃ v₀ ∈ V', (∃ v ∈ V', v ≠ v₀) ∧ y ∈ truncatedHARSegment V' v₀ x

theorem harStep_mem_truncatedHARSegment {e : ℕ} [NeZero e]
    (V' : Finset (TropProjTorus e)) (v₀ x : TropProjTorus e) (t : ℝ) :
    harStep V' v₀ x t ∈ truncatedHARSegment V' v₀ x :=
  mem_tropSegment_iff.mpr ⟨t, rfl⟩

theorem mem_truncatedHARSegment_iff_exists_harStep {e : ℕ} [NeZero e]
    {V' : Finset (TropProjTorus e)} {v₀ x y : TropProjTorus e} :
    y ∈ truncatedHARSegment V' v₀ x ↔ ∃ t : ℝ, y = harStep V' v₀ x t :=
  mem_tropSegment_iff

theorem harStep_mem_tconv {e : ℕ} [NeZero e]
    {V' : Finset (TropProjTorus e)} {v₀ : TropProjTorus e}
    (hv₀ : v₀ ∈ V') (hne : ∃ v ∈ V', v ≠ v₀) (x : TropProjTorus e) (t : ℝ) :
    harStep V' v₀ x t ∈ tconv V' :=
  truncatedHARSegment_subset_tconv hv₀ hne x (harStep_mem_truncatedHARSegment V' v₀ x t)

theorem IsHARStep.mem_tconv {e : ℕ} [NeZero e]
    {V' : Finset (TropProjTorus e)} {x y : TropProjTorus e} (hstep : IsHARStep V' x y) :
    y ∈ tconv V' := by
  obtain ⟨v₀, hv₀, hne, hy⟩ := hstep
  exact truncatedHARSegment_subset_tconv hv₀ hne x hy

/-- Vertex set `{(0, -1, 1), (0, 0, 0), (0, 1, -1)}` of `\label{ex:app_ex}`. -/
noncomputable def exA2Vertices : Finset (TropProjTorus 3) := by
  classical
  exact {mkProj ![0, -1, 1], mkProj ![0, 0, 0], mkProj ![0, 1, -1]}

private theorem tconv_exA2Vertices_eq :
    tconv exA2Vertices =
      {x : TropProjTorus 3 |
        (normVec x 1 ∈ Set.Icc 0 1 ∧ normVec x 2 ∈ Set.Icc 0 1) ∨
        (normVec x 1 ∈ Set.Icc (-1) 0 ∧ normVec x 2 = 1) ∨
        (normVec x 1 = 1 ∧ normVec x 2 ∈ Set.Icc (-1) 0)} := by
  classical
  let p₁ : TropProjTorus 3 := mkProj ![0, -1, 1]
  let p₂ : TropProjTorus 3 := mkProj ![0, 0, 0]
  let p₃ : TropProjTorus 3 := mkProj ![0, 1, -1]
  have hne : exA2Vertices.Nonempty := Finset.insert_nonempty _ _
  have hp1 : normVec p₁ 0 = 0 ∧ normVec p₁ 1 = -1 ∧ normVec p₁ 2 = 1 :=
    ⟨by simp [p₁], by simp [p₁], by simp [p₁]⟩
  have hp2 : ∀ k : Fin 3, normVec p₂ k = 0 := fun k ↦ by fin_cases k <;> simp [p₂]
  have hp3 : normVec p₃ 0 = 0 ∧ normVec p₃ 1 = 1 ∧ normVec p₃ 2 = -1 :=
    ⟨by simp [p₃], by simp [p₃], by simp [p₃]⟩
  have hV_mem : p₁ ∈ exA2Vertices ∧ p₂ ∈ exA2Vertices ∧ p₃ ∈ exA2Vertices := by
    simp [exA2Vertices, p₁, p₂, p₃]
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_tconv_iff_exists_tropLinComb hne] at hx
    obtain ⟨c, rfl⟩ := hx
    let M : ℝ := tropLinComb exA2Vertices hne c normVec 0
    let c₁ := c p₁ - M
    let c₂ := c p₂ - M
    let c₃ := c p₃ - M
    have hle_M : ∀ v ∈ exA2Vertices, c v ≤ M := fun v hv ↦ by
      have hsup := Finset.le_sup' (fun w ↦ c w + normVec w 0) hv
      have hn0 : normVec v 0 = 0 := by simp
      change c v + normVec v 0 ≤ M at hsup; linarith
    have hc1_le : c₁ ≤ 0 := sub_nonpos.mpr (hle_M p₁ hV_mem.1)
    have hc2_le : c₂ ≤ 0 := sub_nonpos.mpr (hle_M p₂ hV_mem.2.1)
    have hc3_le : c₃ ≤ 0 := sub_nonpos.mpr (hle_M p₃ hV_mem.2.2)
    have hzero_one : c₁ = 0 ∨ c₂ = 0 ∨ c₃ = 0 := by
      obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup' hne (fun w ↦ c w + normVec w 0)
      have hn0 : normVec v 0 = 0 := by simp
      have hcv : c v = M := by change M = c v + normVec v 0 at hveq; linarith
      have hv_cases : v = p₁ ∨ v = p₂ ∨ v = p₃ := by simpa [exA2Vertices, p₁, p₂, p₃] using hv
      rcases hv_cases with rfl | rfl | rfl
      · left; simp [c₁, hcv]
      · right; left; simp [c₂, hcv]
      · right; right; simp [c₃, hcv]
    have hnorm1 : normVec (mkProj (tropLinComb exA2Vertices hne c normVec)) 1 =
        max (c₁ - 1) (max c₂ (c₃ + 1)) := by
      rw [normVec_mkProj_apply, tropLinComb_apply]
      change tropLinComb exA2Vertices hne c normVec 1 - M = _
      rw [tropLinComb_apply]
      apply le_antisymm
      · rw [sub_le_iff_le_add, Finset.sup'_le_iff]; intro v hv
        have hv_cases : v = p₁ ∨ v = p₂ ∨ v = p₃ := by simpa [exA2Vertices, p₁, p₂, p₃] using hv
        rcases hv_cases with rfl | rfl | rfl
        · rw [hp1.2.1]; linarith [le_max_left (c₁ - 1) (max c₂ (c₃ + 1))]
        · rw [hp2 1]; linarith [le_max_left c₂ (c₃ + 1), le_max_right (c₁ - 1) (max c₂ (c₃ + 1))]
        · rw [hp3.2.1]; linarith [le_max_right c₂ (c₃ + 1), le_max_right (c₁ - 1) (max c₂ (c₃ + 1))]
      · refine max_le ?_ (max_le ?_ ?_)
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 1) hV_mem.1
          rw [hp1.2.1] at h; dsimp [c₁, M]; linarith
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 1) hV_mem.2.1
          rw [hp2 1] at h; dsimp [c₂, M]; linarith
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 1) hV_mem.2.2
          rw [hp3.2.1] at h; dsimp [c₃, M]; linarith
    have hnorm2 : normVec (mkProj (tropLinComb exA2Vertices hne c normVec)) 2 =
        max (c₁ + 1) (max c₂ (c₃ - 1)) := by
      rw [normVec_mkProj_apply, tropLinComb_apply]
      change tropLinComb exA2Vertices hne c normVec 2 - M = _
      rw [tropLinComb_apply]
      apply le_antisymm
      · rw [sub_le_iff_le_add, Finset.sup'_le_iff]; intro v hv
        have hv_cases : v = p₁ ∨ v = p₂ ∨ v = p₃ := by simpa [exA2Vertices, p₁, p₂, p₃] using hv
        rcases hv_cases with rfl | rfl | rfl
        · rw [hp1.2.2]; linarith [le_max_left (c₁ + 1) (max c₂ (c₃ - 1))]
        · rw [hp2 2]; linarith [le_max_left c₂ (c₃ - 1), le_max_right (c₁ + 1) (max c₂ (c₃ - 1))]
        · rw [hp3.2.2]; linarith [le_max_right c₂ (c₃ - 1), le_max_right (c₁ + 1) (max c₂ (c₃ - 1))]
      · refine max_le ?_ (max_le ?_ ?_)
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 2) hV_mem.1
          rw [hp1.2.2] at h; dsimp [c₁, M]; linarith
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 2) hV_mem.2.1
          rw [hp2 2] at h; dsimp [c₂, M]; linarith
        · have h := Finset.le_sup' (fun w ↦ c w + normVec w 2) hV_mem.2.2
          rw [hp3.2.2] at h; dsimp [c₃, M]; linarith
    rw [Set.mem_ofPred_eq, hnorm1, hnorm2]
    rcases hzero_one with h10 | h20 | h30
    · rw [h10]; simp only [zero_add, zero_sub]
      rcases le_total (max c₂ (c₃ + 1)) 0 with hle0 | hge0
      · right; left
        have h_1 : max (-1) (max c₂ (c₃ + 1)) ∈ Set.Icc (-1 : ℝ) 0 :=
          ⟨le_max_left _ _, max_le (by norm_num) hle0⟩
        have h_2 : max 1 (max c₂ (c₃ - 1)) = 1 :=
          max_eq_left (max_le (by linarith) (by linarith))
        exact ⟨h_1, h_2⟩
      · left
        have h_1 : max (-1) (max c₂ (c₃ + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hge0.trans (le_max_right _ _),
            max_le (by norm_num) (max_le (hc2_le.trans (by norm_num)) (by linarith))⟩
        have h_2 : max 1 (max c₂ (c₃ - 1)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (by norm_num) (le_max_left _ _),
            max_le le_rfl (max_le (hc2_le.trans (by norm_num)) (by linarith))⟩
        exact ⟨h_1, h_2⟩
    · rw [h20]
      left
      refine ⟨⟨le_trans (by norm_num) (le_trans (le_max_left 0 (c₃ + 1)) (le_max_right _ _)),
        max_le (by linarith) (max_le (by norm_num) (by linarith))⟩,
        ⟨le_trans (by norm_num) (le_trans (le_max_left 0 (c₃ - 1)) (le_max_right _ _)),
          max_le (by linarith) (max_le (by norm_num) (by linarith))⟩⟩
    · rw [h30]; simp only [zero_add, zero_sub]
      rcases le_total (max c₂ (c₁ + 1)) 0 with hle0 | hge0
      · right; right
        have h_1 : max (c₁ - 1) (max c₂ 1) = 1 := by
          rw [max_eq_right (hc2_le.trans (by norm_num)), max_eq_right (by linarith [hc1_le])]
        have h_2 : max (c₁ + 1) (max c₂ (-1)) ∈ Set.Icc (-1 : ℝ) 0 :=
          ⟨le_max_of_le_right (le_max_right _ _),
            max_le ((le_max_right c₂ (c₁ + 1)).trans hle0) (max_le hc2_le (by norm_num))⟩
        exact ⟨h_1, h_2⟩
      · left
        have h_1 : max (c₁ - 1) (max c₂ 1) ∈ Set.Icc (0 : ℝ) 1 := by
          rw [max_eq_right (hc2_le.trans (by norm_num)), max_eq_right (by linarith [hc1_le])]
          norm_num
        have h_2 : max (c₁ + 1) (max c₂ (-1)) ∈ Set.Icc (0 : ℝ) 1 := by
          have hlo : 0 ≤ max (c₁ + 1) (max c₂ (-1)) := by
            rcases le_max_iff.mp hge0 with hc2_ge | hc1_ge
            · exact le_max_of_le_right (le_max_of_le_left hc2_ge)
            · exact le_max_of_le_left hc1_ge
          exact ⟨hlo,
            max_le (by linarith [hc1_le]) (max_le (hc2_le.trans (by norm_num)) (by norm_num))⟩
        exact ⟨h_1, h_2⟩
  · intro x hx
    let x₁ := normVec x 1; let x₂ := normVec x 2
    have hx_eq : mkProj ![0, x₁, x₂] = x := by
      rw [← mkProj_normVec x]; congr 1; ext k; fin_cases k <;> simp [x₁, x₂]
    have mk_comb : ∀ a₁ a₂ a₃ : ℝ,
        mkProj (tropVecAdd (tropSMul a₁ ![0, -1, 1])
          (tropVecAdd (tropSMul a₂ ![0, 0, 0]) (tropSMul a₃ ![0, 1, -1]))) ∈
            tconv exA2Vertices := by
      intro a₁ a₂ a₃
      have h12 : mkProj (tropVecAdd (tropSMul a₂ ![0, 0, 0]) (tropSMul a₃ ![0, 1, -1])) ∈
          tconv exA2Vertices :=
        isTropConvex_tconv exA2Vertices a₂ a₃ _ _
          (mem_tconv_of_mem hV_mem.2.1) (mem_tconv_of_mem hV_mem.2.2)
      convert isTropConvex_tconv exA2Vertices a₁ 0 _ _
        (mem_tconv_of_mem hV_mem.1) h12 using 2
      simp
    have hmax3 : ∀ {a b c r : ℝ}, a ≤ r → b ≤ r → c ≤ r → (a = r ∨ b = r ∨ c = r) →
        r = max a (max b c) := fun ha hb hc h ↦ by
      refine le_antisymm ?_ (max_le ha (max_le hb hc))
      rcases h with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    have hmk : ∀ a₁ a₂ a₃ y₀ y₁ y₂ : ℝ,
        y₀ = max a₁ (max a₂ a₃) →
        y₁ = max (a₁ + -1) (max a₂ (a₃ + 1)) →
        y₂ = max (a₁ + 1) (max a₂ (a₃ + -1)) →
        mkProj ![y₀, y₁, y₂] ∈ tconv exA2Vertices := by
      intro a₁ a₂ a₃ y₀ y₁ y₂ h0 h1 h2
      convert mk_comb a₁ a₂ a₃ using 2
      ext k; fin_cases k
      · change y₀ = max (a₁ + 0) (max (a₂ + 0) (a₃ + 0)); simp only [add_zero]; exact h0
      · change y₁ = max (a₁ + -1) (max (a₂ + 0) (a₃ + 1)); simp only [add_zero]; exact h1
      · change y₂ = max (a₁ + 1) (max (a₂ + 0) (a₃ + -1)); simp only [add_zero]; exact h2
    rcases hx with ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩⟩ | ⟨⟨hx1a, hx1b⟩, hx2⟩ | ⟨hx1, ⟨hx2a, hx2b⟩⟩
    · rw [← hx_eq]
      exact hmk (x₂ - 1) 0 (x₁ - 1) 0 x₁ x₂
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl rfl)))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by ring))))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inl (by ring)))
    · rw [← hx_eq]
      exact hmk 0 x₁ (-2) 0 x₁ x₂
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inl rfl))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl rfl)))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inl (by linarith)))
    · rw [← hx_eq]
      exact hmk (-2) x₂ 0 0 x₁ x₂
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr rfl)))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith))))
        (hmax3 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl rfl)))

/-- Top-dimensional trunk of `exA2Vertices` is the unit square
`[0, 1] × [0, 1]` in chart coordinates. -/
theorem topTrunk_tconv_exA2Vertices :
    topTrunk (tconv exA2Vertices) =
      {x : TropProjTorus 3 | normVec x 1 ∈ Set.Icc 0 1 ∧ normVec x 2 ∈ Set.Icc 0 1} := by
  let S : Set (TropProjTorus 3) :=
    {x : TropProjTorus 3 | normVec x 1 ∈ Set.Icc 0 1 ∧ normVec x 2 ∈ Set.Icc 0 1}
  have hS_pre : (chartContinuousLinearEquiv 2) ⁻¹' {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 0 1 ∧
      y 1 ∈ Set.Icc 0 1} = S := by
    ext x; simp [S]
  have hint_ball : ∀ x ∈ tconv exA2Vertices, x ∈ interior (tconv exA2Vertices) ↔
      normVec x 1 ∈ Set.Ioo 0 1 ∧ normVec x 2 ∈ Set.Ioo 0 1 := by
    intro x _
    have hsymm_val : ∀ y : Fin 2 → ℝ,
        normVec ((chartContinuousLinearEquiv 2).symm y) 1 = y 0 ∧
          normVec ((chartContinuousLinearEquiv 2).symm y) 2 = y 1 := fun y ↦
      ⟨by simp, by simp; rfl⟩
    have himg : chartContinuousLinearEquiv 2 '' tconv exA2Vertices =
        {y : Fin 2 → ℝ |
          (y 0 ∈ Set.Icc 0 1 ∧ y 1 ∈ Set.Icc 0 1) ∨
          (y 0 ∈ Set.Icc (-1) 0 ∧ y 1 = 1) ∨
          (y 0 = 1 ∧ y 1 ∈ Set.Icc (-1) 0)} := by
      ext y; rw [Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; rw [tconv_exA2Vertices_eq] at hz; exact hz
      · intro hy; refine ⟨(chartContinuousLinearEquiv 2).symm y, ?_,
          (chartContinuousLinearEquiv 2).apply_symm_apply y⟩
        rw [tconv_exA2Vertices_eq, Set.mem_ofPred_eq, (hsymm_val y).1, (hsymm_val y).2]
        exact hy
    have hmem_int : chartContinuousLinearEquiv 2 x ∈
        interior (chartContinuousLinearEquiv 2 '' tconv exA2Vertices) ↔
        normVec x 1 ∈ Set.Ioo 0 1 ∧ normVec x 2 ∈ Set.Ioo 0 1 := by
      rw [himg]; constructor
      · intro hy
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
        obtain ⟨ε, hε, hsub⟩ := hy
        have hx0_def : (chartContinuousLinearEquiv 2 x) 0 = normVec x 1 := rfl
        have hx1_def : (chartContinuousLinearEquiv 2 x) 1 = normVec x 2 := rfl
        have check_strict : ∀ i : Fin 2, ∀ s : ℝ, s ∈ ({-1, 1} : Set ℝ) →
            (chartContinuousLinearEquiv 2 x + fun j ↦ if j = i then s * (ε / 2) else 0) ∈
              Metric.ball (chartContinuousLinearEquiv 2 x) ε := by
          intro i s hs
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
          intro j; rw [add_sub_cancel_left]
          split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
            rcases hs with rfl | rfl <;> norm_num <;> linarith
          · simpa using hε
        have hbox : normVec x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ normVec x 2 ∈ Set.Icc (0 : ℝ) 1 := by
          have hy0 := hsub (Metric.mem_ball_self hε)
          rw [Set.mem_ofPred_eq, hx0_def, hx1_def] at hy0
          rcases hy0 with h | ⟨_, h1⟩ | ⟨h0, _⟩
          · exact h
          · exfalso
            have hz := hsub (check_strict 1 1 (Or.inr rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨_, ⟨_, hb⟩⟩ | ⟨_, hb⟩ | ⟨_, ⟨_, hb⟩⟩ <;>
              (simp [h1] at hb; linarith)
          · exfalso
            have hz := hsub (check_strict 0 1 (Or.inr rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨⟨_, hb⟩, _⟩ | ⟨⟨_, hb⟩, _⟩ | ⟨hb, _⟩ <;>
              (simp [h0] at hb; linarith)
        have strict_coord0 : 0 < normVec x 1 ∧ normVec x 1 < 1 := by
          constructor
          · have hz := hsub (check_strict 0 (-1) (Or.inl rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨⟨h0, _⟩, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
            · simp at h0; linarith
            · have hz' := hsub (check_strict 1 1 (Or.inr rfl))
              simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz'
              simp at h1
              rcases hz' with ⟨_, ⟨_, h⟩⟩ | ⟨_, h⟩ | ⟨_, ⟨_, h⟩⟩ <;>
                (simp at h; linarith)
            · simp at h0; linarith [hbox.1.2]
          · have hz := hsub (check_strict 0 1 (Or.inr rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩ | ⟨h0, _⟩
            · simp at h1; linarith
            · simp at h1; linarith
            · simp at h0; linarith
        have strict_coord1 : 0 < normVec x 2 ∧ normVec x 2 < 1 := by
          constructor
          · have hz := hsub (check_strict 1 (-1) (Or.inl rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨_, ⟨h0, _⟩⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
            · simp at h0; linarith
            · simp at h1; linarith [hbox.2.2]
            · have hz' := hsub (check_strict 0 1 (Or.inr rfl))
              simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz'
              simp at h0
              rcases hz' with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨h, _⟩ <;>
                (simp at h; linarith)
          · have hz := hsub (check_strict 1 1 (Or.inr rfl))
            simp only [Set.mem_ofPred_eq, Pi.add_apply, hx0_def, hx1_def] at hz
            rcases hz with ⟨_, ⟨_, h1⟩⟩ | ⟨_, h1⟩ | ⟨_, ⟨_, h1⟩⟩
            · simp at h1; linarith
            · simp at h1; linarith
            · simp at h1; linarith
        exact ⟨strict_coord0, strict_coord1⟩
      · rintro ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩⟩
        let δ := min (min (normVec x 1) (1 - normVec x 1)) (min (normVec x 2) (1 - normVec x 2))
        have hδ : 0 < δ := lt_min (lt_min hx1a (sub_pos.mpr hx1b)) (lt_min hx2a (sub_pos.mpr hx2b))
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨δ, hδ, fun y hy ↦ Or.inl ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hy
        have h0 := abs_lt.mp (by simpa [Real.norm_eq_abs] using hy 0)
        have h1 := abs_lt.mp (by simpa [Real.norm_eq_abs] using hy 1)
        have hδ0 : δ ≤ normVec x 1 := (min_le_left _ _).trans (min_le_left _ _)
        have hδ1 : δ ≤ 1 - normVec x 1 := (min_le_left _ _).trans (min_le_right _ _)
        have hδ2 : δ ≤ normVec x 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ3 : δ ≤ 1 - normVec x 2 := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
          ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    have himg_int :=
      (chartContinuousLinearEquiv 2).toHomeomorph.image_interior (tconv exA2Vertices)
    have himg_mem : x ∈ interior (tconv exA2Vertices) ↔
        chartContinuousLinearEquiv 2 x ∈
          interior (chartContinuousLinearEquiv 2 '' tconv exA2Vertices) := by
      change x ∈ interior (tconv exA2Vertices) ↔
        (chartContinuousLinearEquiv 2).toHomeomorph x ∈
          interior ((chartContinuousLinearEquiv 2).toHomeomorph '' tconv exA2Vertices)
      rw [← himg_int]
      exact ⟨fun hx ↦ Set.mem_image_of_mem _ hx,
        fun ⟨y, hy, hyx⟩ ↦ (chartContinuousLinearEquiv 2).injective hyx ▸ hy⟩
    exact himg_mem.trans hmem_int
  have hint_eq : interior (tconv exA2Vertices) =
      {x : TropProjTorus 3 | normVec x 1 ∈ Set.Ioo 0 1 ∧ normVec x 2 ∈ Set.Ioo 0 1} := by
    ext x; constructor
    · intro hx; exact (hint_ball x (interior_subset hx)).mp hx
    · intro hx; apply (hint_ball x _).mpr hx
      rw [tconv_exA2Vertices_eq]; exact Or.inl ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  rw [topTrunk_def, hint_eq]
  let φ := chartContinuousLinearEquiv 2
  let h₂ : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
    { toFun := fun y ↦ (y 0, y 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop }
  let ψ : TropProjTorus 3 ≃ₜ ℝ × ℝ := φ.toHomeomorph.trans h₂
  have himg_int : ψ '' {x : TropProjTorus 3 | normVec x 1 ∈ Set.Ioo 0 1 ∧
      normVec x 2 ∈ Set.Ioo 0 1} = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_prod, ψ, Homeomorph.trans_apply,
      ContinuousLinearEquiv.coe_toHomeomorph]
    dsimp [h₂]
    constructor
    · rintro ⟨z, hz, heq⟩
      have h0 : φ z 0 = normVec z 1 := rfl
      have h1 : φ z 1 = normVec z 2 := rfl
      have ha : φ z 0 = a := congr_arg Prod.fst heq
      have hb : φ z 1 = b := congr_arg Prod.snd heq
      rw [← ha, ← hb, h0, h1]; exact hz
    · rintro ⟨ha, hb⟩
      refine ⟨φ.symm ![a, b], ⟨by simp [φ, ha], by simp [φ, hb]⟩, ?_⟩
      simp [φ.apply_symm_apply]; rfl
  have hcl_eq : closure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  ext x
  have hmem : x ∈ closure {x : TropProjTorus 3 | normVec x 1 ∈ Set.Ioo 0 1 ∧
      normVec x 2 ∈ Set.Ioo 0 1} ↔ ψ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [← hcl_eq, ← himg_int, ← ψ.image_closure]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ by rwa [← ψ.injective hzx]⟩
  rw [hmem, Set.mem_prod, Set.mem_ofPred_eq]
  rfl

/-- Worked boundary-truncation witness for `\label{ex:app_ex}` and `\label{alg:HAR_extrapolation4}`:
starting from interior point `x₀ = (0, 1/2, 1/2)` and vertex `v₀ = (0, -1, 1)` of `exA2Vertices`,
the extrapolated projection is `π = (0, 1/2, 0)`, the first interior bend point hitting
`H_{-v₀}^{min}` is `b = (0, 1/2, 1)`, and the truncated segment `truncatedHARSegment exA2Vertices
v₀ x₀` equals `segment ℝ π b`, contains `x₀`, stays inside `topTrunk (tconv exA2Vertices)`, and
excludes the tentacle vertex `v₀`. -/
theorem exA2_boundary_truncation_witness :
    let v₀ : TropProjTorus 3 := mkProj ![0, -1, 1]
    let x₀ : TropProjTorus 3 := mkProj ![0, 1 / 2, 1 / 2]
    let π : TropProjTorus 3 := mkProj ![0, 1 / 2, 0]
    let b : TropProjTorus 3 := mkProj ![0, 1 / 2, 1]
    v₀ ∈ tconv exA2Vertices \ topTrunk (tconv exA2Vertices) ∧
      x₀ ∈ topTrunk (tconv exA2Vertices) ∧
      extrapolatedProj exA2Vertices v₀ x₀ = π ∧
      tropDistToMinHyperplane b (-v₀) = 0 ∧
      harTruncateEndpoint exA2Vertices v₀ x₀ = b ∧
      truncatedHARSegment exA2Vertices v₀ x₀ = segment ℝ π b ∧
      x₀ ∈ truncatedHARSegment exA2Vertices v₀ x₀ ∧
      truncatedHARSegment exA2Vertices v₀ x₀ ⊆ topTrunk (tconv exA2Vertices) ∧
      ¬ (tropSegment π v₀ ⊆ topTrunk (tconv exA2Vertices)) := by
  classical
  let v₀ : TropProjTorus 3 := mkProj ![0, -1, 1]
  let p₂ : TropProjTorus 3 := mkProj ![0, 0, 0]
  let p₃ : TropProjTorus 3 := mkProj ![0, 1, -1]
  let x₀ : TropProjTorus 3 := mkProj ![0, 1 / 2, 1 / 2]
  let π : TropProjTorus 3 := mkProj ![0, 1 / 2, 0]
  let b : TropProjTorus 3 := mkProj ![0, 1 / 2, 1]
  have hv₀_mem : v₀ ∈ exA2Vertices := by simp [exA2Vertices, v₀]
  have hp₂_mem : p₂ ∈ exA2Vertices := by simp [exA2Vertices, p₂]
  have hp₃_mem : p₃ ∈ exA2Vertices := by simp [exA2Vertices, p₃]
  have hv₀_ne_p₂ : v₀ ≠ p₂ := fun h ↦ by
    have := congr_arg (fun z ↦ normVec z 1) h; simp [v₀, p₂] at this
  have hv₀_ne_p₃ : v₀ ≠ p₃ := fun h ↦ by
    have := congr_arg (fun z ↦ normVec z 1) h; simp [v₀, p₃] at this; norm_num at this
  have herase_eq : exA2Vertices.erase v₀ = {p₂, p₃} := by
    ext q; simp only [Finset.mem_erase, exA2Vertices, Finset.mem_insert, Finset.mem_singleton,
      v₀, p₂, p₃]
    constructor
    · rintro ⟨hq, rfl | rfl | rfl⟩
      · exact absurd rfl hq
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hv₀_ne_p₂.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hv₀_ne_p₃.symm, Or.inr (Or.inr rfl)⟩
  have herase_ne : (exA2Vertices.erase v₀).Nonempty := ⟨p₂, by simp [herase_eq]⟩
  have hv₀_diff : v₀ ∈ tconv exA2Vertices \ topTrunk (tconv exA2Vertices) := by
    refine ⟨mem_tconv_of_mem hv₀_mem, ?_⟩
    rw [topTrunk_tconv_exA2Vertices]
    simp [v₀]
  have hx₀_tr : x₀ ∈ topTrunk (tconv exA2Vertices) := by
    rw [topTrunk_tconv_exA2Vertices]
    norm_num [x₀]
  have hproj : extrapolatedProj exA2Vertices v₀ x₀ = π := by
    rw [extrapolatedProj_def exA2Vertices v₀ x₀ herase_ne]
    congr 1; ext k
    rw [tropLinComb_apply]
    have hsup_eq : (exA2Vertices.erase v₀).sup' herase_ne
        (fun v ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec v j) +
          normVec v k) =
        max (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec p₂ j) +
            normVec p₂ k)
          (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec p₃ j) +
            normVec p₃ k) := by
      simp only [herase_eq]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.mp hv]; exact le_max_right _ _
      · let f : TropProjTorus 3 → ℝ := fun v ↦
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec v j) +
            normVec v k
        exact max_le (Finset.le_sup' f (Finset.mem_insert_self p₂ {p₃}))
          (Finset.le_sup' f (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃)))
    rw [hsup_eq]
    have hlam2 :
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec p₂ j) = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun j ↦ normVec x₀ j - normVec p₂ j) (Finset.mem_univ 0)).trans_eq
          (by simp [x₀, p₂])
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        fin_cases j <;> simp [x₀, p₂]
    have hlam3 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ normVec x₀ j - normVec p₃ j) =
        -(1 / 2) := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun j ↦ normVec x₀ j - normVec p₃ j) (Finset.mem_univ 1)).trans_eq
          (by simp [x₀, p₃]; norm_num)
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        fin_cases j <;> simp [x₀, p₃] <;> norm_num
    rw [hlam2, hlam3]
    fin_cases k <;> simp [p₂, p₃] <;> norm_num
  have hb_hyp : tropDistToMinHyperplane b (-v₀) = 0 := by
    rw [tropDistToMinHyperplane_eq_zero_iff (by decide : 2 ≤ 3)]
    have hneg : (-v₀ : TropProjTorus 3) = mkProj ![0, 1, -1] := by
      dsimp [v₀]; rw [← map_neg]; congr 1; ext k; fin_cases k <;> norm_num
    rw [hneg, mem_minTropHyperplane_of_reps rfl rfl]
    exact ⟨0, 2, by decide, fun k ↦ by fin_cases k <;> norm_num,
      fun k ↦ by fin_cases k <;> norm_num⟩
  have htrunc : harTruncateEndpoint exA2Vertices v₀ x₀ = b := by
    dsimp [harTruncateEndpoint]
    rw [hproj]
    let c : Fin 3 → ℝ := fun k ↦ normVec v₀ k - normVec π k
    let σ := Tuple.sortDesc c
    have hc_vals : c 0 = 0 ∧ c 1 = -(3 / 2) ∧ c 2 = 1 := by
      refine ⟨by simp [c, v₀, π], by simp [c, v₀, π]; norm_num, by simp [c, v₀, π]⟩
    have hanti : Antitone (c ∘ σ) := Tuple.antitone_sortDesc c
    have fin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by fin_cases z <;> simp
    have hσ0 : σ 0 = 2 := by
      have hle : c 2 ≤ c (σ 0) := by
        simpa using hanti (Fin.zero_le (σ.symm 2))
      rcases fin3 (σ 0) with h | h | h
      · rw [h, hc_vals.1, hc_vals.2.2] at hle; linarith
      · rw [h, hc_vals.2.1, hc_vals.2.2] at hle; linarith
      · exact h
    have hσ2 : σ 2 = 1 := by
      have hle : c (σ 2) ≤ c 1 := by
        have : σ.symm 1 ≤ 2 := Fin.le_last _
        simpa using hanti this
      rcases fin3 (σ 2) with h | h | h
      · rw [h, hc_vals.1, hc_vals.2.1] at hle; linarith
      · exact h
      · rw [h, hc_vals.2.2, hc_vals.2.1] at hle; linarith
    have hσ1 : σ 1 = 0 := by
      have hne0 : σ 1 ≠ 2 := fun h ↦ by
        have := σ.injective (h.trans hσ0.symm); exact absurd this (by decide)
      have hne2 : σ 1 ≠ 1 := fun h ↦ by
        have := σ.injective (h.trans hσ2.symm); exact absurd this (by decide)
      rcases fin3 (σ 1) with h | h | h
      · exact h
      · exact absurd h hne2
      · exact absurd h hne0
    have hord0 : orderedTropSegmentBendPoint π v₀ 0 = π := orderedTropSegmentBendPoint_zero π v₀
    have hord1 : orderedTropSegmentBendPoint π v₀ 1 = b := by
      rw [orderedTropSegmentBendPoint_def]
      change tropSegmentBendPoint π v₀ (σ 1) = b
      rw [hσ1, tropSegmentBendPoint_def]
      congr 1; ext k; fin_cases k <;> simp [v₀, π]; norm_num
    have h1_mem : (1 : Fin 3) ∈ Finset.univ.filter fun j : Fin 3 ↦
        let q := orderedTropSegmentBendPoint π v₀ j
        q ≠ π ∧ q ≠ v₀ ∧ ∃ v ∈ exA2Vertices, tropDistToMinHyperplane q (-v) = 0 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ 1, ?_, ?_, v₀, hv₀_mem, ?_⟩
      · rw [hord1]; intro h
        have := congr_arg (fun z ↦ normVec z 2) h; simp [b, π] at this
      · rw [hord1]; intro h
        have := congr_arg (fun z ↦ normVec z 1) h; simp [b, v₀] at this; norm_num at this
      · rw [hord1]; exact hb_hyp
    have hne_hits : (Finset.univ.filter fun j : Fin 3 ↦
        let q := orderedTropSegmentBendPoint π v₀ j
        q ≠ π ∧ q ≠ v₀ ∧ ∃ v ∈ exA2Vertices, tropDistToMinHyperplane q (-v) = 0).Nonempty :=
      ⟨1, h1_mem⟩
    have h0_not : (0 : Fin 3) ∉ Finset.univ.filter fun j : Fin 3 ↦
        let q := orderedTropSegmentBendPoint π v₀ j
        q ≠ π ∧ q ≠ v₀ ∧ ∃ v ∈ exA2Vertices, tropDistToMinHyperplane q (-v) = 0 := by
      rw [Finset.mem_filter]; rintro ⟨_, hne, _⟩; exact hne hord0
    split_ifs with hhit
    · have hmin_eq : (Finset.univ.filter fun j : Fin 3 ↦
          let q := orderedTropSegmentBendPoint π v₀ j
          q ≠ π ∧ q ≠ v₀ ∧ ∃ v ∈ exA2Vertices, tropDistToMinHyperplane q (-v) = 0).min' hhit =
          1 := by
        apply le_antisymm (Finset.min'_le _ 1 h1_mem)
        have hmin_mem := Finset.min'_mem _ hhit
        by_contra hlt
        push Not at hlt
        have hm0 : (Finset.univ.filter fun j : Fin 3 ↦
            let q := orderedTropSegmentBendPoint π v₀ j
            q ≠ π ∧ q ≠ v₀ ∧ ∃ v ∈ exA2Vertices, tropDistToMinHyperplane q (-v) = 0).min' hhit =
            0 := by
          apply Fin.ext; exact Nat.lt_one_iff.mp hlt
        rw [hm0] at hmin_mem
        exact h0_not hmin_mem
      rw [hmin_eq, hord1]
    · exact absurd hne_hits hhit
  have hseg_eq : truncatedHARSegment exA2Vertices v₀ x₀ = segment ℝ π b := by
    rw [truncatedHARSegment_def, hproj, htrunc]
    ext y
    rw [mem_tropSegment_iff, segment_eq_image]
    constructor
    · rintro ⟨t, rfl⟩
      rcases le_total t 0 with ht0 | ht0
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
        dsimp only
        rw [sub_self, zero_smul, zero_add, one_smul]
        dsimp [b]; rw [mkProj_eq_mkProj_iff]; refine ⟨0, fun k ↦ ?_⟩
        fin_cases k <;> simp [π] <;> linarith
      · rcases le_total t 1 with ht1 | ht1
        · refine ⟨1 - t, ⟨sub_nonneg.mpr ht1, by linarith⟩, ?_⟩
          dsimp only
          rw [show (1 : ℝ) - (1 - t) = t by ring]
          dsimp [π, b]; rw [← map_smul, ← map_smul, ← map_add, mkProj_eq_mkProj_iff]
          refine ⟨-t, fun k ↦ ?_⟩
          fin_cases k <;> simp [max_def] <;> split_ifs <;> linarith
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          dsimp only
          rw [sub_zero, one_smul, zero_smul, add_zero]
          dsimp [π]; rw [mkProj_eq_mkProj_iff]; refine ⟨-t, fun k ↦ ?_⟩
          fin_cases k <;> simp [b, max_def] <;> split_ifs <;> linarith
    · rintro ⟨α, hα, rfl⟩
      refine ⟨1 - α, ?_⟩
      dsimp [π, b]; rw [← map_smul, ← map_smul, ← map_add, mkProj_eq_mkProj_iff]
      refine ⟨-(1 - α), fun k ↦ ?_⟩
      fin_cases k <;> simp [max_def] <;> split_ifs <;> linarith [hα.1, hα.2]
  have hx₀_seg : x₀ ∈ truncatedHARSegment exA2Vertices v₀ x₀ := by
    rw [hseg_eq, segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [π, b, x₀]; rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext k; fin_cases k <;> simp; norm_num
  have hsub_tr : truncatedHARSegment exA2Vertices v₀ x₀ ⊆ topTrunk (tconv exA2Vertices) := by
    rw [hseg_eq]
    intro y hy
    rw [segment_eq_image] at hy
    obtain ⟨α, hα, rfl⟩ := hy
    rw [topTrunk_tconv_exA2Vertices, Set.mem_ofPred_eq]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, normVec_mkProj_apply,
      π, b]
    norm_num
    exact ⟨⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩,
      ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩⟩
  have hnot_sub : ¬ (tropSegment π v₀ ⊆ topTrunk (tconv exA2Vertices)) := fun h ↦
    hv₀_diff.2 (h (right_mem_tropSegment π v₀))
  exact ⟨hv₀_diff, hx₀_tr, hproj, hb_hyp, htrunc, hseg_eq, hx₀_seg, hsub_tr, hnot_sub⟩

end Papers.arxiv_2303_02539
