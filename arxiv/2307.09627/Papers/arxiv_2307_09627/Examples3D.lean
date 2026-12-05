module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09627.Examples

/-!
# Figure 3 Example (`twoTetraOrange`) and Joint Non-Vacuity Witnesses

Formalizes the Figure 3 `(3, 1)`-orange example (`\label{twotetra}`, `oranges.tex:664-737`) and
the joint non-vacuity witnesses across all standing hypotheses and main theorems of Maritza Sirvent,
Tatyana Sorokina, Nelly Villamizar, and Beihui Yuan, *Multivariate polynomial splines on generalized
oranges* (`arXiv:2307.09627v1`), proved under standard Lean axioms:

1. **Figure 3 (`\label{twotetra}`, `oranges.tex:664-737`)**: `twoTetraOrange`, a `(3, 1)`-orange
   of two tetrahedra sharing the medial triangle `τ = {(0,0,0), (0,1,0), (0,0,1)}`, projecting to
   `C = [-1, 0] ∪ [0, 1]`, equaling its standard lifted orange, and satisfying
   `dim S^r_3(O') = ∑_{j=0}^3 (4 - j) dim S^r_j(C)`, `dim S^0_3(O') = 30`, `dim S^1_3(O') = 24`,
   with `30` degree-`3` domain points (`4 + 9 + 10 + 7`).
2. **Joint non-vacuity witnesses**: verifies non-degenerate `(3, 2)` and `(3, 1)` oranges satisfy
   all standing hypotheses of Theorems 1.1, 3.1, 3.2, 4.1, 5.1, and 5.2 simultaneously.

## Main declarations

- `Papers.arxiv_2307_09627.twoTetraOrange`, `Papers.arxiv_2307_09627.isOrange_twoTetraOrange`,
  `Papers.arxiv_2307_09627.projectedOrange_twoTetraOrange_eq`,
  `Papers.arxiv_2307_09627.twoTetraOrange_liftedOrange_eq`: Figure 3 two-tetrahedron
  `(3, 1)`-orange and lifted representation.
- `Papers.arxiv_2307_09627.twoTetraOrange_finrank`,
  `Papers.arxiv_2307_09627.twoTetraOrange_finrank_three`,
  `Papers.arxiv_2307_09627.twoTetraOrange_finrank_zero_three`,
  `Papers.arxiv_2307_09627.twoTetraOrange_finrank_one_three`,
  `Papers.arxiv_2307_09627.twoTetraOrange_card_domainPoints_three`: exact dimension formulas and
  domain-point count (`30`).
- `Papers.arxiv_2307_09627.fig1Orange_joint_witness`,
  `Papers.arxiv_2307_09627.twoTetraOrange_joint_witness`: joint non-vacuity witnesses across all
  main theorems.

## Source correspondence

- `\label{twotetra}` (`arXiv:2307.09627v1`, Fig. 3, `oranges.tex:664-737`) — `twoTetraOrange`,
  `isOrange_twoTetraOrange`, `medialSimplex_twoTetraOrange`,
  `zero_mem_medialSimplex_twoTetraOrange`, `isMedialAligned_twoTetraOrange`,
  `isHereditary_twoTetraOrange`, `projectedOrange_twoTetraOrange_eq`,
  `twoTetraOrange_liftedOrange_eq`, `twoTetraOrange_finrank`, `twoTetraOrange_finrank_three`,
  `twoTetraOrange_finrank_zero_three`, `twoTetraOrange_finrank_one_three`,
  `twoTetraOrange_card_domainPoints_three`
- Joint theorem witnesses — `fig1Orange_joint_witness`, `twoTetraOrange_joint_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex SimplexSpline
open scoped TensorProduct

section Figure3Examples

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_facets_eq_of_isPure_3d {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δ₁ Δ₂ : SimplicialComplex ℝ E} {k₁ k₂ : ℕ}
    (hp₁ : Δ₁.toPreAbstractSimplicialComplex.IsPure k₁)
    (hp₂ : Δ₂.toPreAbstractSimplicialComplex.IsPure k₂)
    (hfac : Δ₁.facets = Δ₂.facets) : Δ₁ = Δ₂ := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨σ, hσ, hsσ⟩ := Δ₁.exists_facet_superset hp₁ hs
    rw [hfac] at hσ
    exact Δ₂.down_closed (Δ₂.facets_subset hσ) hsσ (Δ₁.nonempty_of_mem_faces hs)
  · obtain ⟨σ, hσ, hsσ⟩ := Δ₂.exists_facet_superset hp₂ hs
    rw [← hfac] at hσ
    exact Δ₁.down_closed (Δ₁.facets_subset hσ) hsσ (Δ₂.nonempty_of_mem_faces hs)

private def t000 : E₃ := WithLp.toLp 2 ![0, 0, 0]
private def t010 : E₃ := WithLp.toLp 2 ![0, 1, 0]
private def t001 : E₃ := WithLp.toLp 2 ![0, 0, 1]
private def tPos : E₃ := WithLp.toLp 2 ![1, 0, 0]
private def tNeg : E₃ := WithLp.toLp 2 ![-1, 0, 0]

private def tetPts (c : ℝ) : Fin 4 → E₃
  | 0 => t000
  | 1 => t010
  | 2 => t001
  | 3 => WithLp.toLp 2 ![c, 0, 0]

private lemma tetPts_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (tetPts c) :=
  fun i j h ↦ by
    have h0 := congrArg (fun x : E₃ ↦ x 0) h
    have h1 := congrArg (fun x : E₃ ↦ x 1) h
    have h2 := congrArg (fun x : E₃ ↦ x 2) h
    fin_cases i <;> fin_cases j <;> dsimp only [tetPts, t000, t010, t001] at h0 h1 h2
    · rfl
    · exfalso; change (0 : ℝ) = 1 at h1; norm_num at h1
    · exfalso; change (0 : ℝ) = 1 at h2; norm_num at h2
    · exfalso; change (0 : ℝ) = c at h0; exact hc h0.symm
    · exfalso; change (1 : ℝ) = 0 at h1; norm_num at h1
    · rfl
    · exfalso; change (1 : ℝ) = 0 at h1; norm_num at h1
    · exfalso; change (1 : ℝ) = 0 at h1; norm_num at h1
    · exfalso; change (1 : ℝ) = 0 at h2; norm_num at h2
    · exfalso; change (1 : ℝ) = 0 at h2; norm_num at h2
    · rfl
    · exfalso; change (1 : ℝ) = 0 at h2; norm_num at h2
    · exfalso; change c = 0 at h0; exact hc h0
    · exfalso; change c = 0 at h0; exact hc h0
    · exfalso; change c = 0 at h0; exact hc h0
    · rfl

private lemma affineIndependent_tetPts {c : ℝ} (hc : c ≠ 0) : AffineIndependent ℝ (tetPts c) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (tetPts c) 0]
  let e : Fin 3 ≃ {i : Fin 4 // i ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  rw [← linearIndependent_equiv e]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun x : E₃ ↦ x 0) hg
  have h1 := congrArg (fun x : E₃ ↦ x 1) hg
  have h2 := congrArg (fun x : E₃ ↦ x 2) hg
  rw [Fin.sum_univ_three] at h0 h1 h2
  have hg0 : g 0 = 0 := by
    simpa [e, tetPts, t000, t010, t001, vsub_eq_sub, PiLp.smul_apply] using h1
  have hg1 : g 1 = 0 := by
    simpa [e, tetPts, t000, t010, t001, vsub_eq_sub, PiLp.smul_apply] using h2
  have h0' : g 2 * c = 0 := by
    simpa [e, tetPts, t000, t010, t001, vsub_eq_sub, PiLp.smul_apply] using h0
  have hg2 : g 2 = 0 := (mul_eq_zero.mp h0').resolve_right hc
  fin_cases j <;> assumption

private def tetFacetPos : Finset E₃ := Finset.univ.map ⟨tetPts 1, tetPts_injective one_ne_zero⟩
private def tetFacetNeg : Finset E₃ := Finset.univ.map ⟨tetPts (-1), tetPts_injective (by norm_num)⟩

private lemma mem_tetFacetPos_iff {v : E₃} :
    v ∈ tetFacetPos ↔ v = t000 ∨ v = t010 ∨ v = t001 ∨ v = tPos := by
  simp only [tetFacetPos, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [tetPts, tPos], ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, by simp [tetPts, tPos]⟩]

private lemma mem_tetFacetNeg_iff {v : E₃} :
    v ∈ tetFacetNeg ↔ v = t000 ∨ v = t010 ∨ v = t001 ∨ v = tNeg := by
  simp only [tetFacetNeg, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [tetPts, tNeg], ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, by simp [tetPts, tNeg]⟩]

private lemma tet_eq_max_of_sub {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ∨ b = 0)
    (ht : a - b = t) : a = max t 0 ∧ b = max (-t) 0 := by
  rcases hz with rfl | rfl
  · rw [zero_sub] at ht; subst ht
    exact ⟨(max_eq_right (neg_nonpos.mpr hb)).symm, by simp [hb]⟩
  · rw [sub_zero] at ht; subst ht
    exact ⟨(max_eq_left ha).symm, (max_eq_right (neg_nonpos.mpr ha)).symm⟩

private lemma tet_sum_smul_coord (f : Finset E₃) (w : E₃ → ℝ) (j : Fin 3) :
    (∑ v ∈ f, w v • v) j = ∑ v ∈ f, w v * v j := by
  classical
  induction f using Finset.induction_on with
  | empty => simp
  | insert a f ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, ih]

private lemma tet_inter_subset {s t : Finset E₃}
    (hs : s ⊆ tetFacetPos ∨ s ⊆ tetFacetNeg) (ht : t ⊆ tetFacetPos ∨ t ⊆ tetFacetNeg) :
    convexHull ℝ (s : Set E₃) ∩ convexHull ℝ (t : Set E₃) ⊆
      convexHull ℝ ((s : Set E₃) ∩ (t : Set E₃)) := by
  classical
  intro x ⟨hxs, hxt⟩
  let wp := max (x 0) 0; let wn := max (-x 0) 0; let w00 := 1 - x 1 - x 2 - wp - wn
  have h0p : t000 ≠ tPos := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t000, tPos] at this
  have h0n : t000 ≠ tNeg := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t000, tNeg] at this
  have h1p : t010 ≠ tPos := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t010, tPos] at this
  have h1n : t010 ≠ tNeg := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t010, tNeg] at this
  have h2p : t001 ≠ tPos := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t001, tPos] at this
  have h2n : t001 ≠ tNeg := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [t001, tNeg] at this
  have hpn : tPos ≠ tNeg := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 0) h; simp [tPos, tNeg] at this; norm_num at this
  have extract : ∀ {u : Finset E₃}, (u ⊆ tetFacetPos ∨ u ⊆ tetFacetNeg) →
      x ∈ convexHull ℝ (u : Set E₃) → ∃ w : E₃ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∉ u, w v = 0) ∧
        (∑ v ∈ u, w v = 1) ∧ (∑ v ∈ u, w v • v = x) ∧
        w t000 = w00 ∧ w t010 = x 1 ∧ w t001 = x 2 ∧ w tPos = wp ∧ w tNeg = wn := by
    intro u hu hxu
    obtain ⟨w0, hw0_nn, hw0_sum, hw0_eq⟩ := Finset.mem_convexHull'.mp hxu
    let w : E₃ → ℝ := fun v ↦ if v ∈ u then w0 v else 0
    have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by
      dsimp only [w]; split_ifs with hv
      · exact hw0_nn v hv
      · exact le_rfl
    have hw_out : ∀ v ∉ u, w v = 0 := fun v hv ↦ by simp [w, hv]
    have hw_sum : ∑ v ∈ u, w v = 1 := by simpa [w] using hw0_sum
    have hw_eq : ∑ v ∈ u, w v • v = x := by simpa [w] using hw0_eq
    have hcoord : ∀ (F : Finset E₃), u ⊆ F → ∀ j : Fin 3, ∑ v ∈ F, w v * v j = x j :=
      fun F huF j ↦ by
        have h1 : ∑ v ∈ F, w v • v = ∑ v ∈ u, w v • v :=
          (Finset.sum_subset huF fun v _ hvu ↦ by rw [hw_out v hvu, zero_smul]).symm
        rw [← tet_sum_smul_coord, h1, hw_eq]
    have hsys : (w tPos = 0 ∨ w tNeg = 0) ∧ w tPos - w tNeg = x 0 ∧ w t010 = x 1 ∧
        w t001 = x 2 ∧ w t000 + w t010 + w t001 + w tPos + w tNeg = 1 := by
      have hP_val : WithLp.toLp 2 ![(1 : ℝ), 0, 0] = tPos := rfl
      have hN_val : WithLp.toLp 2 ![(-1 : ℝ), 0, 0] = tNeg := rfl
      rcases hu with huP | huN
      · have hnz : w tNeg = 0 := hw_out tNeg fun h ↦ by
          rcases mem_tetFacetPos_iff.mp (huP h) with h' | h' | h' | h'
          exacts [h0n h'.symm, h1n h'.symm, h2n h'.symm, hpn h'.symm]
        have hx0 := hcoord tetFacetPos huP 0; have hx1 := hcoord tetFacetPos huP 1
        have hx2 := hcoord tetFacetPos huP 2
        have hsP : ∑ v ∈ tetFacetPos, w v = 1 :=
          (Finset.sum_subset huP fun v _ hvu ↦ hw_out v hvu).symm.trans hw_sum
        rw [tetFacetPos, Finset.sum_map, Fin.sum_univ_four] at hx0 hx1 hx2 hsP
        simp only [Function.Embedding.coeFn_mk, Fin.isValue, tetPts, hP_val] at hx0 hx1 hx2 hsP
        have hx0' : w tPos = x 0 := by simpa [t000, t010, t001, tPos] using hx0
        have hx1' : w t010 = x 1 := by simpa [t000, t010, t001, tPos] using hx1
        have hx2' : w t001 = x 2 := by simpa [t000, t010, t001, tPos] using hx2
        exact ⟨Or.inr hnz, by linarith, hx1', hx2', by linarith⟩
      · have hpz : w tPos = 0 := hw_out tPos fun h ↦ by
          rcases mem_tetFacetNeg_iff.mp (huN h) with h' | h' | h' | h'
          exacts [h0p h'.symm, h1p h'.symm, h2p h'.symm, hpn h']
        have hx0 := hcoord tetFacetNeg huN 0; have hx1 := hcoord tetFacetNeg huN 1
        have hx2 := hcoord tetFacetNeg huN 2
        have hsN : ∑ v ∈ tetFacetNeg, w v = 1 :=
          (Finset.sum_subset huN fun v _ hvu ↦ hw_out v hvu).symm.trans hw_sum
        rw [tetFacetNeg, Finset.sum_map, Fin.sum_univ_four] at hx0 hx1 hx2 hsN
        simp only [Function.Embedding.coeFn_mk, Fin.isValue, tetPts, hN_val] at hx0 hx1 hx2 hsN
        have hx0' : -(w tNeg) = x 0 := by simpa [t000, t010, t001, tNeg] using hx0
        have hx1' : w t010 = x 1 := by simpa [t000, t010, t001, tNeg] using hx1
        have hx2' : w t001 = x 2 := by simpa [t000, t010, t001, tNeg] using hx2
        exact ⟨Or.inl hpz, by linarith, hx1', hx2', by linarith⟩
    obtain ⟨hwp, hwn⟩ := tet_eq_max_of_sub (hw_nn tPos) (hw_nn tNeg) hsys.1 hsys.2.1
    exact ⟨w, hw_nn, hw_out, hw_sum, hw_eq,
      by dsimp [w00]; linarith [hsys.2.2.1, hsys.2.2.2.1, hsys.2.2.2.2],
      hsys.2.2.1, hsys.2.2.2.1, hwp, hwn⟩
  obtain ⟨w₁, hw₁_nn, _, hw₁_sum, hw₁_eq, h1_0, h1_1, h1_2, h1_p, h1_n⟩ := extract hs hxs
  obtain ⟨w₂, _, hw₂_out, _, _, h2_0, h2_1, h2_2, h2_p, h2_n⟩ := extract ht hxt
  have hkill : ∀ v ∈ s, v ∉ s ∩ t → w₁ v = 0 := fun v hvs hnst ↦ by
    have hvt : v ∉ t := fun hvt ↦ hnst (Finset.mem_inter.mpr ⟨hvs, hvt⟩)
    have h12 : w₁ v = w₂ v := by
      rcases hs with hsp | hsn
      · rcases mem_tetFacetPos_iff.mp (hsp hvs) with rfl | rfl | rfl | rfl
        exacts [h1_0.trans h2_0.symm, h1_1.trans h2_1.symm, h1_2.trans h2_2.symm,
          h1_p.trans h2_p.symm]
      · rcases mem_tetFacetNeg_iff.mp (hsn hvs) with rfl | rfl | rfl | rfl
        exacts [h1_0.trans h2_0.symm, h1_1.trans h2_1.symm, h1_2.trans h2_2.symm,
          h1_n.trans h2_n.symm]
    exact h12.trans (hw₂_out v hvt)
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  refine ⟨w₁, fun v _ ↦ hw₁_nn v, ?_, ?_⟩
  · rw [← hw₁_sum]; exact Finset.sum_subset Finset.inter_subset_left hkill
  · rw [← hw₁_eq]; exact Finset.sum_subset Finset.inter_subset_left
      fun v hvs hnst ↦ by rw [hkill v hvs hnst, zero_smul]

/-- **Figure 3 (`\label{twotetra}`, `oranges.tex:664-737`)**: concrete `(3, 1)`-orange in `ℝ³`
formed by two tetrahedra sharing the medial triangle `{(0, 0, 0), (0, 1, 0), (0, 0, 1)}`. -/
def twoTetraOrange : Geometry.SimplicialComplex ℝ E₃ where
  faces := {s : Finset E₃ | s.Nonempty ∧ (s ⊆ tetFacetPos ∨ s ⊆ tetFacetNeg)}
  isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦
    ⟨hne, fun _ hts ht ↦ ⟨ht, hsub.imp hts.trans hts.trans⟩⟩
  indep := fun ⟨_, hsub⟩ ↦ hsub.elim
    (((affineIndependent_tetPts (c := 1) one_ne_zero).range.mono (by simp [tetFacetPos])).mono ·)
    (((affineIndependent_tetPts (c := -1) (by norm_num)).range.mono (by simp [tetFacetNeg])).mono ·)
  inter_subset_convexHull := fun ⟨_, hs⟩ ⟨_, ht⟩ ↦ tet_inter_subset hs ht

private lemma tPos_notMem_tetFacetNeg : tPos ∉ tetFacetNeg := fun h ↦ by
  rcases mem_tetFacetNeg_iff.mp h with h | h | h | h <;>
    (have := congrArg (fun v : E₃ ↦ v 0) h; simp [tPos, t000, t010, t001, tNeg] at this)
  norm_num at this

private lemma tNeg_notMem_tetFacetPos : tNeg ∉ tetFacetPos := fun h ↦ by
  rcases mem_tetFacetPos_iff.mp h with h | h | h | h <;>
    (have := congrArg (fun v : E₃ ↦ v 0) h; simp [tNeg, t000, t010, t001, tPos] at this)
  norm_num at this

private lemma facets_twoTetraOrange : twoTetraOrange.facets = {tetFacetPos, tetFacetNeg} := by
  have hP : tetFacetPos ∈ twoTetraOrange.faces :=
    ⟨⟨t000, mem_tetFacetPos_iff.mpr (Or.inl rfl)⟩, Or.inl Finset.Subset.rfl⟩
  have hN : tetFacetNeg ∈ twoTetraOrange.faces :=
    ⟨⟨t000, mem_tetFacetNeg_iff.mpr (Or.inl rfl)⟩, Or.inr Finset.Subset.rfl⟩
  ext s; rw [mem_facets]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hs, hmax⟩ ↦ hs.2.imp (hmax _ hP) (hmax _ hN), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨hP, fun t ht hsub ↦ ht.2.elim (Finset.Subset.antisymm hsub) fun htN ↦
      absurd (htN (hsub (mem_tetFacetPos_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))))
        tPos_notMem_tetFacetNeg⟩
  · exact ⟨hN, fun t ht hsub ↦ ht.2.elim (fun htP ↦
      absurd (htP (hsub (mem_tetFacetNeg_iff.mpr (Or.inr (Or.inr (Or.inr rfl))))))
        tNeg_notMem_tetFacetPos)
      (Finset.Subset.antisymm hsub)⟩

private lemma tetFacetPos_inter_tetFacetNeg : tetFacetPos ∩ tetFacetNeg = {t000, t010, t001} := by
  ext v; simp only [Finset.mem_inter, mem_tetFacetPos_iff, mem_tetFacetNeg_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, Or.inl e⟩)
    (fun h ↦ h.elim (fun e ↦ ⟨Or.inr (Or.inl e), Or.inr (Or.inl e)⟩)
      (fun e ↦ ⟨Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inl e))⟩))⟩
  rcases hL with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd (mem_tetFacetNeg_iff.mpr hR) tPos_notMem_tetFacetNeg

private lemma card_tetMedial : ({t000, t010, t001} : Finset E₃).card = 3 := by
  have h01 : t000 ≠ t010 := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 1) h; simp [t000, t010] at this
  have h02 : t000 ≠ t001 := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 2) h; simp [t000, t001] at this
  have h12 : t010 ≠ t001 := fun h ↦ by
    have := congrArg (fun v : E₃ ↦ v 1) h; simp [t010, t001] at this
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

/-- `twoTetraOrange` is a `(3, 1)`-orange. -/
theorem isOrange_twoTetraOrange : IsOrange twoTetraOrange 3 1 := by
  classical
  have hfin : twoTetraOrange.faces.Finite :=
    (tetFacetPos.powerset.finite_toSet.union tetFacetNeg.powerset.finite_toSet).subset
      fun s hs ↦ hs.2.imp Finset.mem_powerset.mpr Finset.mem_powerset.mpr
  have hpure : twoTetraOrange.toPreAbstractSimplicialComplex.IsPure 3 := by
    rw [PreAbstractSimplicialComplex.isPure_iff]; intro s hs
    exact hs.2.elim
      (fun h ↦ ⟨tetFacetPos, ⟨⟨t000, mem_tetFacetPos_iff.mpr (Or.inl rfl)⟩,
        Or.inl Finset.Subset.rfl⟩, h, by simp [tetFacetPos]⟩)
      (fun h ↦ ⟨tetFacetNeg, ⟨⟨t000, mem_tetFacetNeg_iff.mpr (Or.inl rfl)⟩,
        Or.inr Finset.Subset.rfl⟩, h, by simp [tetFacetNeg]⟩)
  have hτ_sub : ({t000, t010, t001} : Finset E₃) ⊆ tetFacetPos ∧
      ({t000, t010, t001} : Finset E₃) ⊆ tetFacetNeg :=
    tetFacetPos_inter_tetFacetNeg ▸ ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
  refine isOrange_iff.mpr ⟨by omega, hfin, hpure,
    ⟨{t000, t010, t001}, ⟨⟨⟨t000, by simp⟩, Or.inl hτ_sub.1⟩, card_tetMedial, fun σ hσ ↦ by
      rw [facets_twoTetraOrange] at hσ; rcases hσ with rfl | rfl
      exacts [hτ_sub.1, hτ_sub.2]⟩,
    fun τ' ⟨_, hcard', hsub'⟩ ↦ ?_⟩⟩
  have hsub : τ' ⊆ tetFacetPos ∩ tetFacetNeg := Finset.subset_inter
    (hsub' tetFacetPos (by simp [facets_twoTetraOrange]))
    (hsub' tetFacetNeg (by simp [facets_twoTetraOrange]))
  rw [tetFacetPos_inter_tetFacetNeg] at hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_tetMedial, hcard'])

/-- The medial simplex of `twoTetraOrange` is the triangle `{(0, 0, 0), (0, 1, 0), (0, 0, 1)}`. -/
theorem medialSimplex_twoTetraOrange :
    isOrange_twoTetraOrange.medialSimplex =
      {WithLp.toLp 2 ![(0 : ℝ), 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]} :=
  (isOrange_twoTetraOrange.eq_medialSimplex_of_subset_facets
    ⟨⟨t000, by simp⟩, Or.inl (tetFacetPos_inter_tetFacetNeg ▸ Finset.inter_subset_left)⟩
    card_tetMedial fun σ hσ ↦ by
      rw [facets_twoTetraOrange] at hσ; rcases hσ with rfl | rfl
      exacts [tetFacetPos_inter_tetFacetNeg ▸ Finset.inter_subset_left,
        tetFacetPos_inter_tetFacetNeg ▸ Finset.inter_subset_right]).symm

/-- The origin `(0, 0, 0)` belongs to `isOrange_twoTetraOrange.medialSimplex`. -/
theorem zero_mem_medialSimplex_twoTetraOrange :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ isOrange_twoTetraOrange.medialSimplex := by
  rw [medialSimplex_twoTetraOrange]
  exact Finset.mem_insert.mpr (Or.inl (PiLp.ext fun j ↦ by fin_cases j <;> simp))

/-- `twoTetraOrange` is medial-aligned. -/
theorem isMedialAligned_twoTetraOrange : IsMedialAligned isOrange_twoTetraOrange :=
  isMedialAligned_iff.mpr fun w hw ↦ by
    rw [medialSimplex_twoTetraOrange] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · ext j; fin_cases j; simp
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · ext j; fin_cases j; simp
      · rw [Finset.mem_singleton.mp hw]; ext j; fin_cases j; simp

/-- `twoTetraOrange` is hereditary of dimension `3`. -/
theorem isHereditary_twoTetraOrange : twoTetraOrange.IsHereditary 3 := by
  classical
  rw [isHereditary_iff]; intro η _ σ₁ hσ₁ σ₂ hσ₂ hη₁ hη₂
  rw [facets_twoTetraOrange] at hσ₁ hσ₂
  have hadj : ((tetFacetPos : Set E₃) ∩ (tetFacetNeg : Set E₃)).ncard = 3 := by
    rw [ncard_inter_eq_iff_card_inter_eq, tetFacetPos_inter_tetFacetNeg, card_tetMedial]
  have hP_fac : tetFacetPos ∈ twoTetraOrange.facets := by simp [facets_twoTetraOrange]
  have hN_fac : tetFacetNeg ∈ twoTetraOrange.facets := by simp [facets_twoTetraOrange]
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
  · exact ⟨[tetFacetPos], rfl, rfl, fun τ h ↦ (List.mem_singleton.mp h) ▸ ⟨hP_fac, hη₁⟩,
      List.isChain_singleton _⟩
  · exact ⟨[tetFacetPos, tetFacetNeg], rfl, rfl, fun τ h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      exacts [⟨hP_fac, hη₁⟩, (List.mem_singleton.mp h) ▸ ⟨hN_fac, hη₂⟩],
      List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩
  · exact ⟨[tetFacetNeg, tetFacetPos], rfl, rfl, fun τ h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      exacts [⟨hN_fac, hη₁⟩, (List.mem_singleton.mp h) ▸ ⟨hP_fac, hη₂⟩],
      List.isChain_cons_cons.mpr ⟨by rwa [Set.inter_comm], List.isChain_singleton _⟩⟩
  · exact ⟨[tetFacetNeg], rfl, rfl, fun τ h ↦ (List.mem_singleton.mp h) ▸ ⟨hN_fac, hη₁⟩,
      List.isChain_singleton _⟩

/-- Both Figure 3 (`twoTetraOrange`) and Figure 2 (`twoTriangleOrange`) have the exact same
projected `(1, 1)`-orange `C = [-1, 0] ∪ [0, 1]`. -/
theorem projectedOrange_twoTetraOrange_eq :
    isMedialAligned_twoTetraOrange.projectedOrange =
      isMedialAligned_twoTriangleOrange.projectedOrange := by
  let e0 : E₁ := 0; let ePos : E₁ := WithLp.toLp 2 ![1]; let eNeg : E₁ := WithLp.toLp 2 ![-1]
  have hω_eq : ∀ (c : ℝ) {F : Finset E₃} {ec : E₁},
      (∀ v, v ∈ F ↔ v = t000 ∨ v = t010 ∨ v = t001 ∨ v = WithLp.toLp 2 ![c, 0, 0]) →
      orangeProj isOrange_twoTetraOrange.le (WithLp.toLp 2 ![c, 0, 0]) = ec →
      projFace isOrange_twoTetraOrange.le F = {e0, ec} := fun c _ ec hF hec ↦ by
    ext u; simp only [mem_projFace_iff, hF, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      · left; ext j; fin_cases j; simp [t000, e0]
      · left; ext j; fin_cases j; simp [t010, e0]
      · left; ext j; fin_cases j; simp [t001, e0]
      · right; exact hec
    · rintro (rfl | rfl)
      · exact ⟨t000, Or.inl rfl, by ext j; fin_cases j; simp [t000, e0]⟩
      · exact ⟨WithLp.toLp 2 ![c, 0, 0], Or.inr (Or.inr (Or.inr rfl)), hec⟩
  have hω_pos : projFace isOrange_twoTetraOrange.le tetFacetPos = {e0, ePos} :=
    hω_eq 1 (fun _ ↦ mem_tetFacetPos_iff) (by ext j; fin_cases j; simp [ePos])
  have hω_neg : projFace isOrange_twoTetraOrange.le tetFacetNeg = {e0, eNeg} :=
    hω_eq (-1) (fun _ ↦ mem_tetFacetNeg_iff) (by ext j; fin_cases j; simp [eNeg])
  have hC3_facets : isMedialAligned_twoTetraOrange.projectedOrange.facets =
      {{e0, ePos}, {e0, eNeg}} := by
    ext ω; constructor
    · intro hω
      obtain ⟨σ, hσeq⟩ := isMedialAligned_twoTetraOrange.facetsEquiv.surjective ⟨ω, hω⟩
      have hω' : ω = projFace isOrange_twoTetraOrange.le σ.1 :=
        (congrArg Subtype.val hσeq).symm.trans
          (isMedialAligned_twoTetraOrange.coe_facetsEquiv_apply σ)
      have hσ : σ.1 ∈ ({tetFacetPos, tetFacetNeg} : Set (Finset E₃)) :=
        facets_twoTetraOrange ▸ σ.2
      rw [hω']; rcases hσ with hσ | hσ
      exacts [Or.inl (hσ ▸ hω_pos), Or.inr (hσ ▸ hω_neg)]
    · rintro (rfl | rfl)
      · rw [← hω_pos]; exact isMedialAligned_twoTetraOrange.projFace_mem_projectedOrange_facets
          (by simp [facets_twoTetraOrange])
      · rw [← hω_neg]; exact isMedialAligned_twoTetraOrange.projFace_mem_projectedOrange_facets
          (by simp [facets_twoTetraOrange])
  let C3 := isMedialAligned_twoTetraOrange.projectedOrange
  let C2 := isMedialAligned_twoTriangleOrange.projectedOrange
  have hfac : C3.facets = C2.facets :=
    hC3_facets.trans facets_projectedOrange_twoTriangleOrange.symm
  exact eq_of_facets_eq_of_isPure_3d
    isMedialAligned_twoTetraOrange.isPure_projectedOrange
    isMedialAligned_twoTriangleOrange.isPure_projectedOrange hfac

private lemma embedProj_e13 (c : ℝ) :
    embedProj (by decide : 1 ≤ 3) (WithLp.toLp 2 ![c]) = WithLp.toLp 2 ![c, 0, 0] := by
  rw [embedProj_apply, orangeSplitEquiv_symm_def]; ext j; fin_cases j <;> simp

/-- Figure 3's `twoTetraOrange` equals its own standard lifted orange `O' = C * τ`. -/
theorem twoTetraOrange_liftedOrange_eq :
    isMedialAligned_twoTetraOrange.liftedOrange zero_mem_medialSimplex_twoTetraOrange =
      twoTetraOrange := by
  classical
  have hc0 : embedProj isOrange_twoTetraOrange.le (0 : E₁) = 0 := map_zero _
  have hc1 := embedProj_e13 1
  have hcm1 := embedProj_e13 (-1)
  have hz3 : WithLp.toLp 2 ![(0 : ℝ), 0, 0] = 0 := PiLp.ext fun j ↦ by fin_cases j <;> simp
  have hP_eq : tetFacetPos = {t000, t010, t001, tPos} := by
    ext v; rw [mem_tetFacetPos_iff]; simp
  have hN_eq : tetFacetNeg = {t000, t010, t001, tNeg} := by
    ext v; rw [mem_tetFacetNeg_iff]; simp
  have hfacets :
      (isMedialAligned_twoTetraOrange.liftedOrange
        zero_mem_medialSimplex_twoTetraOrange).facets = twoTetraOrange.facets := by
    ext σ
    rw [isMedialAligned_twoTetraOrange.mem_liftedOrange_facets_iff
      zero_mem_medialSimplex_twoTetraOrange,
      projectedOrange_twoTetraOrange_eq, facets_projectedOrange_twoTriangleOrange,
      facets_twoTetraOrange, medialSimplex_twoTetraOrange, hP_eq, hN_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ω, rfl | rfl, rfl⟩
      · left; ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hc1, t000, t010, t001, tPos, hz3]
        tauto
      · right; ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hcm1, t000, t010, t001, tNeg, hz3]
        tauto
    · rintro (rfl | rfl)
      · refine ⟨{0, WithLp.toLp 2 ![1]}, Or.inl rfl, ?_⟩
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hc1, t000, t010, t001, tPos, hz3]
        tauto
      · refine ⟨{0, WithLp.toLp 2 ![-1]}, Or.inr rfl, ?_⟩
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hcm1, t000, t010, t001, tNeg, hz3]
        tauto
  exact eq_of_facets_eq_of_isPure_3d
    (isMedialAligned_twoTetraOrange.isPure_liftedOrange zero_mem_medialSimplex_twoTetraOrange)
    isOrange_twoTetraOrange.isPure hfacets

/-- Exact spline dimension formula on Figure 3's `(3, 1)`-orange `twoTetraOrange`. -/
theorem twoTetraOrange_finrank (r d : ℕ) :
    Module.finrank ℝ (twoTetraOrange.splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1), (d + 1 - j) * (if j ≤ r then j + 1 else 2 * j + 1 - r) := by
  rw [isMedialAligned_twoTetraOrange.finrank_splineSpace_eq_sum_choose (by omega) r d]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbin : (d + 3 - 1 - j - 1).choose (3 - 1 - 1) = d + 1 - j := by
    rw [show d + 3 - 1 - j - 1 = d + 1 - j by omega, show (3 : ℕ) - 1 - 1 = 1 by decide,
      Nat.choose_one_right]
  rw [hbin, projectedOrange_twoTetraOrange_eq, finrank_projected_twoTriangleOrange_splineSpace]

/-- **Figure 3 (`\label{twotetra}`, `oranges.tex:734-737`)**: degree-`3` spline dimension on
`twoTetraOrange`: `dim S^r_3(O') = ∑_{j=0}^3 (4 - j) dim S^r_j(C)`. -/
theorem twoTetraOrange_finrank_three (r : ℕ) :
    Module.finrank ℝ (twoTetraOrange.splineSpace r 3) =
      ∑ j ∈ Finset.range 4, (4 - j) *
        Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace r j) := by
  rw [twoTetraOrange_finrank r 3]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj3 : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 3 + 1 - j = 4 - j by omega, finrank_projected_twoTriangleOrange_splineSpace]

/-- On Figure 3's `twoTetraOrange`, `dim S^0_3(O) = 30` (`4·1 + 3·3 + 2·5 + 1·7`, matching the
point counts `4 + 9 + 10 + 7` annotated in Fig. 3, `oranges.tex:721-726`). -/
theorem twoTetraOrange_finrank_zero_three :
    Module.finrank ℝ (twoTetraOrange.splineSpace 0 3) = 30 := by
  rw [twoTetraOrange_finrank]; decide

/-- On Figure 3's `twoTetraOrange`, `dim S^1_3(O) = 24` (`4·1 + 3·2 + 2·4 + 1·6`). -/
theorem twoTetraOrange_finrank_one_three :
    Module.finrank ℝ (twoTetraOrange.splineSpace 1 3) = 24 := by
  rw [twoTetraOrange_finrank]; decide

/-- Figure 3's `twoTetraOrange` has exactly `30` degree-`3` domain points (`4 + 9 + 10 + 7`). -/
theorem twoTetraOrange_card_domainPoints_three :
    (twoTetraOrange.domainPoints isOrange_twoTetraOrange.faces_finite 3).card = 30 := by
  rw [← twoTetraOrange.finrank_splineSpace_zero_eq_card_domainPoints
    isOrange_twoTetraOrange.faces_finite isOrange_twoTetraOrange.isPure
    finrank_euclideanSpace_fin (by decide : 0 < 3),
    twoTetraOrange_finrank_zero_three]

end Figure3Examples

section JointWitnesses

/-- **Joint Non-Vacuity Witness on `(3, 2)`-Orange `fig1Orange`**: `fig1Orange` simultaneously
satisfies `IsOrange fig1Orange 3 2` (`i < k`, `0 < i`), `IsMedialAligned`, `0 ∈ medialSimplex`,
`IsHereditary 3`, interior medial edge `(0, 0, 1/2) ∈ interior fig1Orange.space`, at least `4`
facets, Theorem 1.1 (`theor:sumdim`), Proposition 3.1 (`Prop:tensor_product_structure_on_oranges`),
Corollary 3.2 (`standard_orange`, via skew non-lifted `skewFig1Orange`), Corollary 4.1
(`Prop:Prop_Hilbert_series`), Lemma 5.1 (`detset`), and Theorem 5.2 (`mds`, `card`). -/
theorem fig1Orange_joint_witness (r d : ℕ) (hd : 0 < d) :
    IsOrange fig1Orange 3 2 ∧ IsMedialAligned isOrange_fig1Orange ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ isOrange_fig1Orange.medialSimplex ∧
      fig1Orange.IsHereditary 3 ∧
      WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] ∈ interior fig1Orange.space ∧
      Module.finrank ℝ (fig1Orange.splineSpace r d) =
        ∑ j ∈ Finset.range (d + 1), (d + 3 - 2 - j - 1).choose (3 - 2 - 1) *
          Module.finrank ℝ (isMedialAligned_fig1Orange.projectedOrange.splineSpace r j) ∧
      Module.finrank ℝ (fig1Orange.splineSpace r d) =
        Module.finrank ℝ (skewFig1Orange.splineSpace r d) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (3 - 2) *
          Submodule.filtrationHilbertSeries ℝ (fig1Orange.splineSpace r) =
        Submodule.filtrationHilbertSeries ℝ
          (isMedialAligned_fig1Orange.projectedOrange.splineSpace r) ∧
      ∃ (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1)
        (M : ℕ → Finset (EuclideanSpace ℝ (Fin 2))),
        (∀ j ≤ d, (isMedialAligned_fig1Orange.scaledProjectedOrange hd j).IsMinimalDeterminingSet
          (isMedialAligned_fig1Orange.faces_finite_scaledProjectedOrange hd j) r j (M j)) ∧
        (isMedialAligned_fig1Orange.liftedOrange
          zero_mem_medialSimplex_fig1Orange).IsMinimalDeterminingSet
          (isMedialAligned_fig1Orange.isOrange_liftedOrange
            zero_mem_medialSimplex_fig1Orange).faces_finite r d
          (isMedialAligned_fig1Orange.liftedMDS Sτ hd M) := by
  obtain ⟨Sτ, M, hM, hMDS⟩ := isMedialAligned_fig1Orange.exists_lifted_isMinimalDeterminingSet
    zero_mem_medialSimplex_fig1Orange r hd
  exact ⟨isOrange_fig1Orange, isMedialAligned_fig1Orange, zero_mem_medialSimplex_fig1Orange,
    isHereditary_fig1Orange, mem_interior_space_fig1Orange,
    isMedialAligned_fig1Orange.finrank_splineSpace_eq_sum_choose (by omega) r d,
    (skewFig1Orange_splineSpace_equiv r d).finrank_eq.symm,
    isMedialAligned_fig1Orange.one_sub_X_pow_mul_hilbertSeries_splineSpace ℝ r,
    ⟨Sτ, M, hM, hMDS⟩⟩

/-- **Joint Non-Vacuity Witness on `(3, 1)`-Orange `twoTetraOrange`**: `twoTetraOrange` (`i < k`,
`0 < i`) jointly satisfies `IsOrange`, `IsMedialAligned`, `0 ∈ medialSimplex`, `IsHereditary 3`,
equal standard lifted orange `O' = O`, Theorem 1.1, Corollary 4.1 Hilbert identity, Lemma 5.1
layer decomposition, and Theorem 5.2 MDS lifting on `twoTetraOrange` itself. -/
theorem twoTetraOrange_joint_witness (r d : ℕ) (hd : 0 < d) :
    IsOrange twoTetraOrange 3 1 ∧ IsMedialAligned isOrange_twoTetraOrange ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ isOrange_twoTetraOrange.medialSimplex ∧
      twoTetraOrange.IsHereditary 3 ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (3 - 1) *
          Submodule.filtrationHilbertSeries ℝ (twoTetraOrange.splineSpace r) =
        Submodule.filtrationHilbertSeries ℝ
          (isMedialAligned_twoTetraOrange.projectedOrange.splineSpace r) ∧
      ∃ (Sτ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
        (M : ℕ → Finset (EuclideanSpace ℝ (Fin 1))),
        (∀ j ≤ d,
          (isMedialAligned_twoTetraOrange.scaledProjectedOrange hd j).IsMinimalDeterminingSet
            (isMedialAligned_twoTetraOrange.faces_finite_scaledProjectedOrange hd j) r j (M j)) ∧
        (isMedialAligned_twoTetraOrange.liftedOrange
          zero_mem_medialSimplex_twoTetraOrange).IsMinimalDeterminingSet
          (isMedialAligned_twoTetraOrange.isOrange_liftedOrange
            zero_mem_medialSimplex_twoTetraOrange).faces_finite r d
          (isMedialAligned_twoTetraOrange.liftedMDS Sτ hd M) ∧
        Module.finrank ℝ (twoTetraOrange.splineSpace r d) =
          ∑ j ∈ Finset.range (d + 1), (d + 3 - j - 1 - 1).choose (3 - 1 - 1) * (M j).card := by
  obtain ⟨Sτ, hSτ0, hSτ_range⟩ :=
    isMedialAligned_twoTetraOrange.exists_medialSimplex_simplex
      zero_mem_medialSimplex_twoTetraOrange
  let hex := fun j : ℕ ↦ (isMedialAligned_twoTetraOrange.scaledProjectedOrange
    hd j).exists_isMinimalDeterminingSet
    (isMedialAligned_twoTetraOrange.faces_finite_scaledProjectedOrange hd j) r j
  let M : ℕ → Finset (EuclideanSpace ℝ (Fin 1)) := fun j ↦ (hex j).choose
  have hM : ∀ j ≤ d,
      (isMedialAligned_twoTetraOrange.scaledProjectedOrange hd j).IsMinimalDeterminingSet
        (isMedialAligned_twoTetraOrange.faces_finite_scaledProjectedOrange hd j) r j (M j) :=
    fun j _ ↦ (hex j).choose_spec
  have hMDS := isMedialAligned_twoTetraOrange.isMinimalDeterminingSet_liftedMDS
    zero_mem_medialSimplex_twoTetraOrange Sτ hSτ0 hSτ_range hd hM
  obtain ⟨_, hdim⟩ := isMedialAligned_twoTetraOrange.finrank_splineSpace_eq_card_liftedMDS_choose
    (by omega : 1 < 3) zero_mem_medialSimplex_twoTetraOrange Sτ hSτ0 hSτ_range hd hM
  exact ⟨isOrange_twoTetraOrange, isMedialAligned_twoTetraOrange,
    zero_mem_medialSimplex_twoTetraOrange, isHereditary_twoTetraOrange,
    isMedialAligned_twoTetraOrange.one_sub_X_pow_mul_hilbertSeries_splineSpace ℝ r,
    ⟨Sτ, M, hM, hMDS, hdim⟩⟩

end JointWitnesses

end Papers.arxiv_2307_09627
