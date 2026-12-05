module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.CoveringTreesHelpers

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncrossing Covering Trees (`arXiv:2303.04350`, Section 3)

This module proves **Theorem 2 (`\label{tree-thr}`, `main.tex:345-414`)**:

* `covering_tree_bound`: every finite planar point set `P` of size `n = P.card` admits a
  noncrossing geometric covering tree with at most `⌈4n/5⌉` edges.
* `coveringTreeNumber_le`: `coveringTreeNumber n ≤ ⌈4n/5⌉` for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

section CoveringTreesMain

private lemma seg_x_le {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : a 0 ≤ c) (hb : b 0 ≤ c) (hz : z ∈ segment ℝ a b) : z 0 ≤ c := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : s * a 0 + t * b 0 ≤ s * c + t * c :=
    add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
  linarith [show s * c + t * c = c by linear_combination c * hst]

private lemma seg_x_lt {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : a 0 < c) (hb : b 0 < c) (hz : z ∈ segment ℝ a b) : z 0 < c := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have h1 : s * a 0 + t * b 0 < s * c + t * c :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hs') (mul_le_mul_of_nonneg_left hb.le ht)
    linarith [show s * c + t * c = c by linear_combination c * hst]

private lemma seg_x_gt {a b z : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (ha : c < a 0) (hb : c < b 0) (hz : z ∈ segment ℝ a b) : c < z 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; linarith
  · have h1 : s * c + t * c < s * a 0 + t * b 0 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hs') (mul_le_mul_of_nonneg_left hb.le ht)
    linarith [show s * c + t * c = c by linear_combination c * hst]

/-- Attach a strictly `x`-increasing chain of points `pts` starting at the rightmost vertex `vl`
of `T` (`∀ u, (T.pos u) 0 ≤ (T.pos vl) 0`, `∀ u ≠ vl, (T.pos u) 0 < (T.pos vl) 0`). -/
private lemma add_x_chain {e : ℕ} (T : GeometricTree (Fin (e + 1))) (hnc : T.IsNoncrossing)
    (vl : Fin (e + 1)) (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0) :
    ∀ (pts : List (EuclideanSpace ℝ (Fin 2))) (hne : pts ≠ []),
      (∀ p ∈ pts, (T.pos vl) 0 < p 0) →
      pts.Pairwise (fun a b ↦ a 0 < b 0) →
      ∃ (T' : GeometricTree (Fin (e + pts.length + 1))) (vr vr' : Fin (e + pts.length + 1)),
        T'.IsNoncrossing ∧ T.pointSet ⊆ T'.pointSet ∧
        segment ℝ (T.pos vl) (pts.head hne) ⊆ T'.pointSet ∧
        (∀ p ∈ pts, p ∈ T'.pointSet) ∧
        (∀ a b, a ∈ pts → b ∈ pts → a 0 < b 0 →
          (∀ c ∈ pts, ¬(a 0 < c 0 ∧ c 0 < b 0)) → segment ℝ a b ⊆ T'.pointSet) ∧
        T'.pos vr = pts.getLast hne ∧
        T'.graph.Adj vr' vr ∧ (∀ u, T'.graph.Adj u vr → u = vr') ∧
        (∀ u, u ≠ vr → (T'.pos u) 0 < (pts.getLast hne) 0) := by
  intro pts
  induction pts generalizing e T vl with
  | nil => intro hne; exact (hne rfl).elim
  | cons p tail ih =>
    intro _ hgt hpw
    simp only [List.pairwise_cons] at hpw
    have hp_gt : (T.pos vl) 0 < p 0 := hgt p List.mem_cons_self
    have hT_le : ∀ u : Fin (e + 1), (T.pos u) 0 ≤ (T.pos vl) 0 := fun u ↦ by
      by_cases hu : u = vl
      · rw [hu]
      · exact (hleft u hu).le
    let T1 := T.addLeaf vl p
    have hnc1 : T1.IsNoncrossing := by
      refine hnc.addLeaf (fun i hEq ↦ by linarith [hT_le i, congrArg (· 0) hEq]) ?_
      intro a b hab
      rw [segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      have h1 : z 0 ≤ (T.pos vl) 0 := seg_x_le (hT_le a) (hT_le b) hz1
      have h2 : (T.pos vl) 0 ≤ z 0 := (x_bounds_of_mem_segment hp_gt.le hz2).1
      have hz_eq : z = T.pos vl := by
        by_contra hne_z
        by_cases hzp : z = p
        · linarith [congrArg (· 0) hzp]
        · have hop : z ∈ openSegment ℝ (T.pos vl) p := by
            rw [openSegment_eq_segment_sdiff (fun h ↦ hp_gt.ne (congrArg (· 0) h))]
            exact ⟨hz2, by simp [hne_z, hzp]⟩
          linarith [(x_lt_of_mem_openSegment hp_gt hop).1]
      subst hz_eq
      have hmem_ab : T.pos vl = T.pos a ∨ T.pos vl = T.pos b := by
        by_contra hneither; push Not at hneither
        have ha_lt := hleft a (fun h ↦ hneither.1 (congrArg T.pos h.symm))
        have hb_lt := hleft b (fun h ↦ hneither.2 (congrArg T.pos h.symm))
        linarith [seg_x_lt ha_lt hb_lt hz1]
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨hmem_ab, Or.inl trivial⟩
    have hleft1 : ∀ u : Fin (e + 2), u ≠ Fin.last (e + 1) →
      (T1.pos u) 0 < (T1.pos (Fin.last (e + 1))) 0 := by
      intro u hu
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ?_) u hu
      simp only [T1, GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last]
      exact (hT_le i).trans_lt hp_gt
    cases tail with
    | nil =>
      refine ⟨T1, Fin.last (e + 1), vl.castSucc, hnc1,
        by rw [GeometricTree.pointSet_addLeaf]; exact Set.subset_union_left,
        by rw [GeometricTree.pointSet_addLeaf]; exact Set.subset_union_right,
        fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq
          rw [GeometricTree.pointSet_addLeaf]; exact Or.inr (right_mem_segment ℝ _ _),
        fun a b ha hb hab _ ↦ by
          simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact (lt_irrefl _ hab).elim,
        by simp [T1], (GeometricTree.addLeaf_adj_last_iff ..).mpr rfl,
        fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hu,
        fun u hu ↦ by simpa [T1] using hleft1 u hu⟩
    | cons q rest =>
      have htail_ne : q :: rest ≠ [] := List.cons_ne_nil q rest
      have htail_gt : ∀ w ∈ q :: rest, (T1.pos (Fin.last (e + 1))) 0 < w 0 := by
        intro w hw; simp only [T1, GeometricTree.addLeaf_pos_last]; exact hpw.1 w hw
      obtain ⟨T2, vr, vr', hnc2, hsub2, hhead2, hcov2, hseg2, hvr_pos, hadj2, hdeg2, hleft2⟩ :=
        ih T1 hnc1 (Fin.last (e + 1)) hleft1 htail_ne htail_gt hpw.2
      have hlen_eq : e + 1 + (q :: rest).length = e + (p :: q :: rest).length := by simp; omega
      let ecast : Fin (e + (p :: q :: rest).length + 1) ≃ Fin (e + 1 + (q :: rest).length + 1) :=
        finCongr (by omega)
      let T2' : GeometricTree (Fin (e + (p :: q :: rest).length + 1)) :=
        ⟨T2.graph.comap ecast, T2.pos ∘ ecast⟩
      have hnc2' : T2'.IsNoncrossing := by
        rw [GeometricTree.isNoncrossing_iff] at hnc2 ⊢
        refine ⟨?_, hnc2.2.1.comp ecast.injective, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦
          hnc2.2.2 _ _ _ _ h₁ h₂ (fun hEq ↦ hne (by
            have h1 := congrArg (Sym2.map ecast.symm) hEq
            simpa using h1))⟩
        exact (SimpleGraph.Iso.comap ecast T2.graph).isTree_iff.mpr hnc2.1
      have hpts2' : T2'.pointSet = T2.pointSet := by
        ext z; simp only [T2', GeometricTree.mem_pointSet_iff, Function.comp_apply,
          SimpleGraph.comap_adj]
        constructor
        · rintro (⟨u, rfl⟩ | ⟨u, v, huv, hz⟩)
          · exact Or.inl ⟨ecast u, rfl⟩
          · exact Or.inr ⟨ecast u, ecast v, huv, hz⟩
        · rintro (⟨u, rfl⟩ | ⟨u, v, huv, hz⟩)
          · exact Or.inl ⟨ecast.symm u, by simp⟩
          · exact Or.inr ⟨ecast.symm u, ecast.symm v, by simpa using huv, by simpa using hz⟩
      have hsub1 : T.pointSet ⊆ T1.pointSet := by
        rw [GeometricTree.pointSet_addLeaf]; exact Set.subset_union_left
      have hseg1 : segment ℝ (T.pos vl) p ⊆ T1.pointSet := by
        rw [GeometricTree.pointSet_addLeaf]; exact Set.subset_union_right
      refine ⟨T2', ecast.symm vr, ecast.symm vr', hnc2', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpts2']; exact hsub1.trans hsub2
      · rw [hpts2']; exact hseg1.trans hsub2
      · intro w hw
        rw [hpts2']
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hsub2 (by
            rw [GeometricTree.pointSet_addLeaf]; exact Or.inr (right_mem_segment ℝ _ _))
        · exact hcov2 w hw'
      · intro a b ha hb hab hgap
        rw [hpts2']
        rcases List.mem_cons.mp ha with haEq | ha' <;> rcases List.mem_cons.mp hb with hbEq | hb'
        · rw [haEq, hbEq] at hab; exact (lt_irrefl _ hab).elim
        · rw [haEq]
          have hbq : b = q := by
            rcases List.mem_cons.mp hb' with rfl | hb''
            · rfl
            · exfalso
              have hpq : p 0 < q 0 := hpw.1 q List.mem_cons_self
              have hqb : q 0 < b 0 := (List.pairwise_cons.mp hpw.2).1 b hb''
              exact hgap q (List.mem_cons_of_mem p List.mem_cons_self) ⟨haEq ▸ hpq, hqb⟩
          subst hbq
          simpa [T1] using hhead2
        · rw [hbEq] at hab; exfalso; linarith [hpw.1 a ha']
        · exact hseg2 a b ha' hb' hab (fun c hc ↦ hgap c (List.mem_cons_of_mem p hc))
      · simp [T2', hvr_pos]
      · simpa [T2'] using hadj2
      · intro u hu
        have h1 := hdeg2 (ecast u) (by simpa [T2'] using hu)
        exact ecast.injective (by simpa using h1)
      · intro u hu
        have h1 := hleft2 (ecast u) (fun hEq ↦ hu (ecast.injective (by simpa using hEq)))
        simpa [T2'] using h1

/-- **One intermediate step of Theorem 2 (`main.tex:365-411`)**:
Given a tree `T` covering `{v i | i.1 < m}` with `5 * e ≤ 4 * m`, rightmost leaf `vl` at
`v (m - 1)` of degree `1` (adjacent only to `vl'`), and all other vertices strictly left of
`(v (m - 1)) 0`, advances to `m' ∈ {m + 4, m + 5}` (when `m + 5 ≤ n`) preserving all invariants! -/
private lemma covering_tree_step {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (hv : StrictMono (fun i ↦ (v i) 0)) {m e : ℕ} (hm1 : 1 ≤ m) (hm5 : m + 5 ≤ n)
    (hinv : 5 * e ≤ 4 * m) (T : GeometricTree (Fin (e + 1))) (hnc : T.IsNoncrossing)
    (hcov : ∀ i : Fin n, i.1 < m → v i ∈ T.pointSet)
    (vl vl' : Fin (e + 1)) (hvl_pos : T.pos vl = v ⟨m - 1, by omega⟩)
    (hadj : T.graph.Adj vl' vl) (hdeg : ∀ u, T.graph.Adj u vl → u = vl')
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (v ⟨m - 1, by omega⟩) 0) :
    ∃ (m' e' : ℕ) (hm'_le : m' ≤ n) (T' : GeometricTree (Fin (e' + 1))) (vr vr' : Fin (e' + 1)),
      m < m' ∧ 5 * e' ≤ 4 * m' ∧ T'.IsNoncrossing ∧
      (∀ i : Fin n, i.1 < m' → v i ∈ T'.pointSet) ∧
      T'.pos vr = v ⟨m' - 1, by omega⟩ ∧
      T'.graph.Adj vr' vr ∧ (∀ u, T'.graph.Adj u vr → u = vr') ∧
      (∀ u, u ≠ vr → (T'.pos u) 0 < (v ⟨m' - 1, by omega⟩) 0) := by
  classical
  let l := v ⟨m - 1, by omega⟩
  let p₁ := v ⟨m, by omega⟩
  let p₂ := v ⟨m + 1, by omega⟩
  let p₃ := v ⟨m + 2, by omega⟩
  let r := v ⟨m + 3, by omega⟩
  let r' := v ⟨m + 4, by omega⟩
  have hl1 : l 0 < p₁ 0 := hv (Fin.mk_lt_mk.mpr (by omega))
  have h12 : p₁ 0 < p₂ 0 := hv (Fin.mk_lt_mk.mpr (by omega))
  have h23 : p₂ 0 < p₃ 0 := hv (Fin.mk_lt_mk.mpr (by omega))
  have h3r : p₃ 0 < r 0 := hv (Fin.mk_lt_mk.mpr (by omega))
  have hrr' : r 0 < r' 0 := hv (Fin.mk_lt_mk.mpr (by omega))
  have hlr : l 0 < r 0 := hl1.trans (h12.trans (h23.trans h3r))
  have hT_le : ∀ u : Fin (e + 1), (T.pos u) 0 ≤ l 0 := fun u ↦ by
    by_cases hu : u = vl
    · rw [hu, hvl_pos]
    · exact (hleft u hu).le
  -- Universal helper: any edge `segment ℝ l q` (`l 0 < q 0`) is noncrossing with every edge of `T`!
  have hnc_from_l : ∀ (q : EuclideanSpace ℝ (Fin 2)), l 0 < q 0 →
      ∀ a b : Fin (e + 1), T.graph.Adj a b → SegmentsNoncrossing (T.pos a) (T.pos b) l q := by
    intro q hq a b hab
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    have h1 : z 0 ≤ l 0 := seg_x_le (hT_le a) (hT_le b) hz1
    have h2 : l 0 ≤ z 0 := (x_bounds_of_mem_segment hq.le hz2).1
    have hz_eq : z = l := by
      by_contra hne
      by_cases hzq : z = q
      · linarith [congrArg (· 0) hzq]
      · have hop : z ∈ openSegment ℝ l q := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ hq.ne (congrArg (· 0) h))]
          exact ⟨hz2, by simp [hne, hzq]⟩
        linarith [(x_lt_of_mem_openSegment hq hop).1]
    subst hz_eq
    have hmem_ab : l = T.pos a ∨ l = T.pos b := by
      by_contra hneither; push Not at hneither
      have ha_ne : a ≠ vl := fun h ↦ hneither.1 (by rw [h, hvl_pos])
      have hb_ne : b ≠ vl := fun h ↦ hneither.2 (by rw [h, hvl_pos])
      linarith [seg_x_lt (hleft a ha_ne) (hleft b hb_ne) hz1]
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hmem_ab, Or.inl trivial⟩
  -- Helper: attach a 3-edge (or 2-edge) star at `x` (`l 0 < x 0 < r 0`) connected to `vl` and
  -- ending at `r`!
  have hstar_to_step : ∀ (x : EuclideanSpace ℝ (Fin 2)) (U : List (EuclideanSpace ℝ (Fin 2))),
      U.length ≤ 1 →
      l 0 < x 0 → x 0 < r 0 →
      (∀ u ∈ U, l 0 < u 0 ∧ u 0 < r 0 ∧ u ≠ x) →
      (∀ u ∈ U, orient2 x l u ≠ 0) →
      orient2 x l r ≠ 0 →
      (∀ u ∈ U, orient2 x r u ≠ 0) →
      p₁ ∈ segment ℝ x l ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u →
      p₂ ∈ segment ℝ x l ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u →
      p₃ ∈ segment ℝ x l ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u →
      ∃ (m' e' : ℕ) (hm'_le : m' ≤ n) (T' : GeometricTree (Fin (e' + 1))) (vr vr' : Fin (e' + 1)),
        m < m' ∧ 5 * e' ≤ 4 * m' ∧ T'.IsNoncrossing ∧
        (∀ i : Fin n, i.1 < m' → v i ∈ T'.pointSet) ∧
        T'.pos vr = v ⟨m' - 1, by omega⟩ ∧
        T'.graph.Adj vr' vr ∧ (∀ u, T'.graph.Adj u vr → u = vr') ∧
        (∀ u, u ≠ vr → (T'.pos u) 0 < (v ⟨m' - 1, by omega⟩) 0) := by
    intro x U hUlen hlx hxr hUbds hU_or_l hxlr hU_or_r hp1c hp2c hp3c
    -- Step 1: attach `x` to `vl`!
    let T1 := T.addLeaf vl x
    have hnc1 : T1.IsNoncrossing :=
      hnc.addLeaf (fun i hEq ↦ by linarith [hT_le i, congrArg (· 0) hEq])
        (fun a b hab ↦ hvl_pos ▸ hnc_from_l x hlx a b hab)
    -- Step 2: attach leaves `U` to `Fin.last (e + 1)` (which is `x`)!
    have hU_nd : U.Nodup := by
      cases U with
      | nil => exact List.nodup_nil
      | cons a tail =>
        cases tail with
        | nil => exact List.nodup_singleton a
        | cons _ _ => simp at hUlen
    have hU_pw : U.Pairwise (fun u w ↦ SegmentsNoncrossing x u x w) := by
      cases U with
      | nil => exact List.Pairwise.nil
      | cons a tail =>
        cases tail with
        | nil => simp
        | cons _ _ => simp at hUlen
    have hU_T1 : ∀ u ∈ U, ∀ a b : Fin (e + 2), T1.graph.Adj a b →
        SegmentsNoncrossing (T1.pos a) (T1.pos b) (T1.pos (Fin.last (e + 1))) u := by
      intro u hu a b hab
      simp only [T1, GeometricTree.addLeaf_pos_last]
      rw [GeometricTree.addLeaf_adj_iff] at hab
      rcases hab with ⟨a₀, b₀, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [GeometricTree.addLeaf_pos_castSucc]
        rw [segmentsNoncrossing_iff]
        intro z ⟨hz1, hz2⟩
        linarith [seg_x_le (hT_le a₀) (hT_le b₀) hz1, seg_x_gt hlx (hUbds u hu).1 hz2]
      · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, hvl_pos]
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (hU_or_l u hu)).2.swap_left
      · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, hvl_pos]
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (hU_or_l u hu)).2
    have hU_new1 : ∀ u ∈ U, ∀ i : Fin (e + 2), T1.pos i ≠ u := by
      intro u hu i hEq
      refine Fin.lastCases ?_ (fun j ↦ ?_) i hEq
      · simp only [T1, GeometricTree.addLeaf_pos_last]; exact (hUbds u hu).2.2.symm
      · simp only [T1, GeometricTree.addLeaf_pos_castSucc]
        intro h; linarith [hT_le j, (hUbds u hu).1, congrArg (· 0) h]
    obtain ⟨T2, vx2, hnc2, hvx2_pos, hverts2, hpts2, hadj2⟩ :=
      add_star_leaves T1 hnc1 (Fin.last (e + 1)) (r 0)
        (fun i ↦ Fin.lastCases (by simp [T1, hxr.le])
          (fun j ↦ by
            simp only [T1, GeometricTree.addLeaf_pos_castSucc]
            exact (hT_le j).trans hlr.le) i)
        (by simp [T1, hxr.le]) U hU_new1 hU_nd hU_T1 (by simpa [T1] using hU_pw)
    have hvx2_eq : T2.pos vx2 = x := by simpa [T1] using hvx2_pos
    have hT2_lt_r : ∀ i : Fin (e + 1 + U.length + 1), (T2.pos i) 0 < r 0 := by
      intro i
      rcases hverts2 i with ⟨j, hj⟩ | hmem
      · rw [hj]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simpa [T1] using hxr
        · simp only [T1, GeometricTree.addLeaf_pos_castSucc]; exact (hT_le k).trans_lt hlr
      · exact (hUbds _ hmem).2.1
    let T3 := T2.addLeaf vx2 r
    have hnc3 : T3.IsNoncrossing := by
      refine hnc2.addLeaf (fun i hEq ↦ (hT2_lt_r i).ne (congrArg (· 0) hEq)) ?_
      intro a b hab
      rw [hvx2_eq]
      rcases hadj2 a b hab with ⟨a₀, b₀, ha, hb, hab₀⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb]
        rw [GeometricTree.addLeaf_adj_iff] at hab₀
        rcases hab₀ with ⟨a₁, b₁, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [T1, GeometricTree.addLeaf_pos_castSucc]
          rw [segmentsNoncrossing_iff]
          intro z ⟨hz1, hz2⟩
          linarith [seg_x_le (hT_le a₁) (hT_le b₁) hz1, seg_x_gt hlx hlr hz2]
        · simp only [T1, GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
          hvl_pos]
          exact (segmentsNoncrossing_of_orient2_ne_zero_shared hxlr).2.swap_left
        · simp only [T1, GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
          hvl_pos]
          exact (segmentsNoncrossing_of_orient2_ne_zero_shared hxlr).2
      · rw [ha, show T1.pos (Fin.last (e + 1)) = x by simp [T1]]
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (hU_or_r _ hb)).2.symm
      · rw [hb, show T1.pos (Fin.last (e + 1)) = x by simp [T1]]
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared (hU_or_r _ ha)).2.symm.swap_left
    refine ⟨m + 4, e + 1 + U.length + 1, by omega, T3, Fin.last _, vx2.castSucc,
      by omega, by omega, hnc3, ?_, by simp [T3, r],
      (GeometricTree.addLeaf_adj_last_iff ..).mpr rfl,
      fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hu, ?_⟩
    · intro i hi
      rw [GeometricTree.pointSet_addLeaf, hpts2, GeometricTree.pointSet_addLeaf, hvx2_eq, hvl_pos]
      simp only [T1, GeometricTree.addLeaf_pos_last]
      by_cases hi_old : i.1 < m
      · exact Or.inl (Or.inl (Or.inl (hcov i hi_old)))
      · have hcases : i.1 = m ∨ i.1 = m + 1 ∨ i.1 = m + 2 ∨ i.1 = m + 3 := by omega
        rcases hcases with h | h | h | h
        · have hvEq : v i = p₁ := by congr 1; exact Fin.ext h
          rw [hvEq]
          rcases hp1c with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr (segment_symm ℝ x l ▸ h1)))
          · exact Or.inr h2
          · exact Or.inl (Or.inr h3)
        · have hvEq : v i = p₂ := by congr 1; exact Fin.ext h
          rw [hvEq]
          rcases hp2c with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr (segment_symm ℝ x l ▸ h1)))
          · exact Or.inr h2
          · exact Or.inl (Or.inr h3)
        · have hvEq : v i = p₃ := by congr 1; exact Fin.ext h
          rw [hvEq]
          rcases hp3c with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr (segment_symm ℝ x l ▸ h1)))
          · exact Or.inr h2
          · exact Or.inl (Or.inr h3)
        · have hvEq : v i = r := by congr 1; exact Fin.ext h
          rw [hvEq]; exact Or.inr (right_mem_segment ℝ x r)
    · intro u hu
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ?_) u hu
      simpa [T3, r] using hT2_lt_r i
  -- Dispatch: general position vs collinearity on `{l, p₁, p₂, p₃, r}`!
  by_cases hgen : InGeneralPosition {l, p₁, p₂, p₃, r}
  · rcases five_point_hull_cases hgen hl1 h12 h23 h3r with
      ⟨a, b, c, x, hset, _, _, _, hlx, hxr, hxlr, hxla, hxra, hb_cov, hc_cov⟩ |
      ⟨a, b, c, hset, hab, hac, hbc, _, _, hlbr, hbrc, hrcl, hclb, hlba, hbra, hrca, hcla⟩
    · -- **Cases 1, 2, 3 (same-side)**: 3-edge star at `x` with `U = [a]`!
      have hmid_mem : ∀ z ∈ ({a, b, c} : Finset _), l 0 < z 0 ∧ z 0 < r 0 := by
        intro z hz; rw [hset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨hl1, h12.trans (h23.trans h3r)⟩
        · exact ⟨hl1.trans h12, h23.trans h3r⟩
        · exact ⟨hl1.trans (h12.trans h23), h3r⟩
      have ha_bds := hmid_mem a (by simp)
      have ha_ne_x : a ≠ x := fun hEq ↦ hxla (by rw [hEq, orient2_self_outer])
      have hcov_one : ∀ z ∈ ({p₁, p₂, p₃} : Finset _),
          z ∈ segment ℝ x l ∪ segment ℝ x r ∪ ⋃ u ∈ ([a] : List _), segment ℝ x u := by
        intro z hz; rw [← hset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact Or.inr (by simp [right_mem_segment ℝ x a])
        · rw [hz]; rcases hb_cov with (h | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (by simp [h])
        · rw [hz]; rcases hc_cov with (h | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (by simp [h])
      exact hstar_to_step x [a] (by simp) hlx hxr
        (by
          intro u hu
          simp only [List.mem_singleton] at hu
          subst hu
          exact ⟨ha_bds.1, ha_bds.2, ha_ne_x⟩)
        (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hxla)
        hxlr
        (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hxra)
        (hcov_one p₁ (by simp)) (hcov_one p₂ (by simp)) (hcov_one p₃ (by simp))
    · -- **Case 3 (opposite sides)**: split convex quad `(l, b, r, c)` with `a` strictly inside!
      have hmid_mem : ∀ z ∈ ({a, b, c} : Finset _), l 0 < z 0 ∧ z 0 < r 0 := by
        intro z hz; rw [hset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨hl1, h12.trans (h23.trans h3r)⟩
        · exact ⟨hl1.trans h12, h23.trans h3r⟩
        · exact ⟨hl1.trans (h12.trans h23), h3r⟩
      have ha_bds := hmid_mem a (by simp)
      have hb_bds := hmid_mem b (by simp)
      have hc_bds := hmid_mem c (by simp)
      have hgen_q : InGeneralPosition {l, a, b, c, r} := by
        have hEq : ({l, a, b, c, r} : Finset _) = {l, p₁, p₂, p₃, r} := by
          have h1 : ({l, a, b, c, r} : Finset _) = insert l (insert r {a, b, c}) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
                   by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
          have h2 : insert l (insert r ({p₁, p₂, p₃} : Finset _)) = {l, p₁, p₂, p₃, r} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp,
                   by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
          rw [h1, hset, h2]
        rw [hEq]; exact hgen
      have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen_q
      have hne_bca : orient2 b c a ≠ 0 :=
        hgen_or b (by simp) c (by simp) a (by simp) hbc hab.symm hac.symm
      rcases lt_or_gt_of_ne hne_bca with hbca_neg | hbca_pos
      · -- **Subcase 3b**: `a` strictly inside `△ r c b`! Scan `r' = v (m + 4)` via `reflectX`.
        have hgen_ref : InGeneralPosition
            {reflectX r, reflectX a, reflectX b, reflectX c, reflectX l} := by
          have himg : ({reflectX r, reflectX a, reflectX b, reflectX c, reflectX l} : Finset _) =
              ({l, a, b, c, r} : Finset _).image reflectX := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
            constructor
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact ⟨r, by simp, rfl⟩
              · exact ⟨a, by simp, rfl⟩
              · exact ⟨b, by simp, rfl⟩
              · exact ⟨c, by simp, rfl⟩
              · exact ⟨l, by simp, rfl⟩
            · rintro ⟨w, hw, rfl⟩
              rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
          rw [himg]; exact inGeneralPosition_image_equiv reflectX hgen_q
        have hor_ref := orient2_reflectX
        obtain ⟨x_ref, U_ref, hU_len, hr_seg_ref, hrx_ref, hxl_ref, hUbds_ref, hU_r'x_ref,
            h_r'xl_ref, hU_xl_ref, hU_pw_ref, ha_ref, hb_ref, hc_ref⟩ :=
          split_quad_ray_star (l' := reflectX r') (l := reflectX r) (a := reflectX a)
            (b := reflectX b) (c := reflectX c) (r := reflectX l)
            hgen_ref
            (by simp only [reflectX_apply_zero]; linarith [hrr'])
            (by simp only [reflectX_apply_zero]; linarith [ha_bds.2])
            (by simp only [reflectX_apply_zero]; linarith [ha_bds.1])
            (by simp only [reflectX_apply_zero]; linarith [hb_bds.2])
            (by simp only [reflectX_apply_zero]; linarith [hb_bds.1])
            (by simp only [reflectX_apply_zero]; linarith [hc_bds.2])
            (by simp only [reflectX_apply_zero]; linarith [hc_bds.1])
            (by
              rw [hor_ref]
              have : orient2 r b l = -orient2 l b r := by simp only [orient2_eq]; ring
              linarith)
            (by
              rw [hor_ref]
              have : orient2 b l c = -orient2 c l b := by simp only [orient2_eq]; ring
              linarith)
            (by
              rw [hor_ref]
              have : orient2 l c r = -orient2 r c l := by simp only [orient2_eq]; ring
              linarith)
            (by
              rw [hor_ref]
              have : orient2 c r b = -orient2 b r c := by simp only [orient2_eq]; ring
              linarith)
            (by
              rw [hor_ref]
              have : orient2 r b a = -orient2 b r a := by simp only [orient2_eq]; ring
              linarith)
            (by rw [hor_ref]; linarith)
            (by
              rw [hor_ref]
              have : orient2 c r a = -orient2 r c a := by simp only [orient2_eq]; ring
              linarith)
        -- Reflect back via `reflectX`: star centered at `x` with edges `(l, x)`, `U`, and `(x,
        -- r')`!
        let x := reflectX x_ref
        let U := U_ref.map reflectX
        have hmap_seg : ∀ u w z, z ∈ segment ℝ u w →
            reflectX z ∈ segment ℝ (reflectX u) (reflectX w) := by
          rintro u w z ⟨s, t, hs, ht, hst, rfl⟩
          exact ⟨s, t, hs, ht, hst, by simp [map_add, map_smul]⟩
        have hmap_nc : ∀ u₁ v₁ u₂ v₂, SegmentsNoncrossing u₁ v₁ u₂ v₂ →
            SegmentsNoncrossing (reflectX u₁) (reflectX v₁) (reflectX u₂) (reflectX v₂) :=
          fun u₁ v₁ u₂ v₂ h ↦ h.map_affine reflectX.toAffineEquiv.toAffineMap reflectX.injective
        have hlx : l 0 < x 0 := by simp only [x, reflectX_apply_zero] at hxl_ref ⊢; linarith
        have hxr : x 0 < r 0 := by simp only [x, reflectX_apply_zero] at hrx_ref ⊢; linarith
        have hr_seg : r ∈ segment ℝ x r' := by
          have := hmap_seg _ _ _ hr_seg_ref
          simpa [x, segment_symm ℝ r' x] using this
        have hUbds : ∀ u ∈ U, l 0 < u 0 ∧ u 0 < r 0 ∧ u ≠ x := by
          intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
          obtain ⟨h1, h2, h3⟩ := hUbds_ref u' hu'
          simp only [reflectX_apply_zero] at h1 h2
          exact ⟨by simp only [reflectX_apply_zero]; linarith,
            by simp only [reflectX_apply_zero]; linarith,
            fun hEq ↦ h3 (reflectX.injective hEq)⟩
        let U_nd := U.dedup
        have hUnd_len : U_nd.length ≤ 2 :=
          (List.Sublist.length_le (List.dedup_sublist U)).trans (by simpa [U] using hU_len)
        have hUnd_sub : ∀ u ∈ U_nd, u ∈ U := fun u hu ↦ List.mem_dedup.mp hu
        have hU_lx : ∀ u ∈ U, SegmentsNoncrossing x l x u := by
          intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
          simpa [x] using hmap_nc _ _ _ _ (hU_xl_ref u' hu')
        have hU_r'x : ∀ u ∈ U, SegmentsNoncrossing r' x x u := by
          intro u hu; rcases List.mem_map.mp hu with ⟨u', hu', rfl⟩
          simpa [x] using hmap_nc _ _ _ _ (hU_r'x_ref u' hu')
        have h_r'xl : SegmentsNoncrossing r' x x l := by
          simpa [x] using hmap_nc _ _ _ _ h_r'xl_ref
        have hUnd_pw : U_nd.Pairwise (fun u w ↦ SegmentsNoncrossing x u x w) := by
          have hpw : U.Pairwise (fun u w ↦ SegmentsNoncrossing x u x w) := by
            rw [List.pairwise_map]
            exact hU_pw_ref.imp fun h ↦ by simpa [x] using hmap_nc _ _ _ _ h
          exact hpw.sublist (List.dedup_sublist U)
        -- Step 1: attach `x` to `vl` (`+1` edge: `(l, x)`).
        let T1 := T.addLeaf vl x
        have hnc1 : T1.IsNoncrossing :=
          hnc.addLeaf (fun i hEq ↦ by linarith [hT_le i, congrArg (· 0) hEq])
            (fun a₀ b₀ hab₀ ↦ hvl_pos ▸ hnc_from_l x hlx a₀ b₀ hab₀)
        -- Step 2: attach `U_nd` (`≤ 2` edges) to `Fin.last (e + 1)` (which is `x`).
        have hU_new1 : ∀ u ∈ U_nd, ∀ i : Fin (e + 2), T1.pos i ≠ u := by
          intro u hu i hEq
          refine Fin.lastCases ?_ (fun j ↦ ?_) i hEq
          · simp only [T1, GeometricTree.addLeaf_pos_last]; exact (hUbds u (hUnd_sub u hu)).2.2.symm
          · simp only [T1, GeometricTree.addLeaf_pos_castSucc]
            intro h; linarith [hT_le j, (hUbds u (hUnd_sub u hu)).1, congrArg (· 0) h]
        have hU_T1 : ∀ u ∈ U_nd, ∀ a₀ b₀ : Fin (e + 2), T1.graph.Adj a₀ b₀ →
            SegmentsNoncrossing (T1.pos a₀) (T1.pos b₀) (T1.pos (Fin.last (e + 1))) u := by
          intro u hu a₀ b₀ hab₀
          simp only [T1, GeometricTree.addLeaf_pos_last]
          rw [GeometricTree.addLeaf_adj_iff] at hab₀
          rcases hab₀ with ⟨a₁, b₁, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [GeometricTree.addLeaf_pos_castSucc]
            rw [segmentsNoncrossing_iff]
            intro z ⟨hz1, hz2⟩
            linarith [seg_x_le (hT_le a₁) (hT_le b₁) hz1,
              seg_x_gt hlx (hUbds u (hUnd_sub u hu)).1 hz2]
          · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, hvl_pos]
            exact (hU_lx u (hUnd_sub u hu)).swap_left
          · simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, hvl_pos]
            exact hU_lx u (hUnd_sub u hu)
        obtain ⟨T2, vx2, hnc2, hvx2_pos, hverts2, hpts2, hadj2⟩ :=
          add_star_leaves T1 hnc1 (Fin.last (e + 1)) (r' 0)
            (fun i ↦ Fin.lastCases (by simp [T1, (hxr.trans hrr').le])
              (fun j ↦ by
                simp only [T1, GeometricTree.addLeaf_pos_castSucc]
                exact (hT_le j).trans (hlr.trans hrr').le) i)
            (by simp [T1, (hxr.trans hrr').le])
            U_nd hU_new1 (List.nodup_dedup U) hU_T1 (by simpa [T1] using hUnd_pw)
        have hvx2_eq : T2.pos vx2 = x := by simpa [T1] using hvx2_pos
        have hT2_lt_r' : ∀ i : Fin (e + 1 + U_nd.length + 1), (T2.pos i) 0 < r' 0 := by
          intro i
          rcases hverts2 i with ⟨j, hj⟩ | hmem
          · rw [hj]
            refine Fin.lastCases ?_ (fun k ↦ ?_) j
            · simpa [T1] using hxr.trans hrr'
            · simp only [T1, GeometricTree.addLeaf_pos_castSucc]
              exact (hT_le k).trans_lt (hlr.trans hrr')
          · exact (hUbds _ (hUnd_sub _ hmem)).2.1.trans hrr'
        -- Step 3: attach `r'` to `vx2` (`+1` edge: `(x, r')`, covering `r`).
        let T3 := T2.addLeaf vx2 r'
        have hnc3 : T3.IsNoncrossing := by
          refine hnc2.addLeaf (fun i hEq ↦ (hT2_lt_r' i).ne (congrArg (· 0) hEq)) ?_
          intro a₀ b₀ hab₀
          rw [hvx2_eq]
          rcases hadj2 a₀ b₀ hab₀ with ⟨a₁, b₁, ha, hb, hab₁⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [ha, hb]
            rw [GeometricTree.addLeaf_adj_iff] at hab₁
            rcases hab₁ with ⟨a₂, b₂, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [T1, GeometricTree.addLeaf_pos_castSucc]
              rw [segmentsNoncrossing_iff]
              intro z ⟨hz1, hz2⟩
              linarith [seg_x_le (hT_le a₂) (hT_le b₂) hz1, seg_x_gt hlx (hlr.trans hrr') hz2]
            · simp only [T1, GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
                hvl_pos]
              exact h_r'xl.symm.swap_left.swap_right
            · simp only [T1, GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
                hvl_pos]
              exact h_r'xl.symm.swap_right
          · rw [ha, show T1.pos (Fin.last (e + 1)) = x by simp [T1]]
            exact (hU_r'x _ (hUnd_sub _ hb)).symm.swap_right
          · rw [hb, show T1.pos (Fin.last (e + 1)) = x by simp [T1]]
            exact (hU_r'x _ (hUnd_sub _ ha)).symm.swap_left.swap_right
        refine ⟨m + 5, e + 1 + U_nd.length + 1, by omega, T3, Fin.last _, vx2.castSucc,
          by omega, by omega, hnc3, ?_, by simp [T3, r'],
          (GeometricTree.addLeaf_adj_last_iff ..).mpr rfl,
          fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hu, ?_⟩
        · intro i hi
          rw [GeometricTree.pointSet_addLeaf, hpts2, GeometricTree.pointSet_addLeaf, hvx2_eq,
            hvl_pos]
          simp only [T1, GeometricTree.addLeaf_pos_last]
          by_cases hi_old : i.1 < m
          · exact Or.inl (Or.inl (Or.inl (hcov i hi_old)))
          · have hcov_back : ∀ z, reflectX z ∈ segment ℝ (reflectX r') x_ref ∪
                segment ℝ x_ref (reflectX l) ∪ ⋃ u' ∈ U_ref, segment ℝ x_ref u' →
                z ∈ (T.pointSet ∪ segment ℝ l x) ∪ (⋃ u ∈ U_nd, segment ℝ x u) ∪
                  segment ℝ x r' := by
              rintro z ((h1 | h2) | h3)
              · exact Or.inr (by simpa [x, segment_symm ℝ r' x] using hmap_seg _ _ _ h1)
              · exact Or.inl (Or.inl (Or.inr
                  (by simpa [x, segment_symm ℝ x l] using hmap_seg _ _ _ h2)))
              · rw [Set.mem_iUnion₂] at h3
                rcases h3 with ⟨u', hu', hzu⟩
                refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨reflectX u',
                  List.mem_dedup.mpr (List.mem_map_of_mem hu'), ?_⟩))
                simpa [x] using hmap_seg _ _ _ hzu
            have hcov_mid : ∀ z ∈ ({p₁, p₂, p₃} : Finset _),
                z ∈ (T.pointSet ∪ segment ℝ l x) ∪ (⋃ u ∈ U_nd, segment ℝ x u) ∪
                  segment ℝ x r' := by
              intro z hz; rw [← hset] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact hcov_back a ha_ref
              · rw [hz]; exact hcov_back b hb_ref
              · rw [hz]; exact hcov_back c hc_ref
            have hcases : i.1 = m ∨ i.1 = m + 1 ∨ i.1 = m + 2 ∨ i.1 = m + 3 ∨ i.1 = m + 4 := by
              omega
            rcases hcases with h | h | h | h | h
            · have hvEq : v i = p₁ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₁ (by simp)
            · have hvEq : v i = p₂ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₂ (by simp)
            · have hvEq : v i = p₃ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₃ (by simp)
            · have hvEq : v i = r := by congr 1; exact Fin.ext h
              rw [hvEq]; exact Or.inr hr_seg
            · have hvEq : v i = r' := by congr 1; exact Fin.ext h
              rw [hvEq]; exact Or.inr (right_mem_segment ℝ x r')
        · intro u hu
          refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ?_) u hu
          simpa [T3, r'] using hT2_lt_r' i
      · -- **Subcase 3a**: `a` strictly inside `△ l b c`! Use `moveLeaf` + `add_star_leaves`.
        let l' := T.pos vl'
        have hl'l : l' 0 < l 0 := hleft vl' hadj.ne
        obtain ⟨x, U, hUlen, hl_seg, hlx, hxr, hUbds, hU_l'x, h_lxr, hU_xr, hU_pw, ha_cov, hb_cov,
          hc_cov⟩ :=
          split_quad_ray_star hgen_q hl'l ha_bds.1 ha_bds.2 hb_bds.1 hb_bds.2 hc_bds.1 hc_bds.2
            hlbr hbrc hrcl hclb hlba hbca_pos hcla
        -- Deduplicate `U` (so `U_nd.Nodup` is automatic without checking `u₁ ≠ u₂`!)
        let U_nd := U.dedup
        have hUnd_len : U_nd.length ≤ 2 :=
          (List.Sublist.length_le (List.dedup_sublist U)).trans hUlen
        have hUnd_sub : ∀ u ∈ U_nd, u ∈ U := fun u hu ↦ List.mem_dedup.mp hu
        have hUnd_pw : U_nd.Pairwise (fun u w ↦ SegmentsNoncrossing x u x w) :=
          hU_pw.sublist (List.dedup_sublist U)
        -- Step 1: `T1 := T.moveLeaf vl x`!
        let T1 := T.moveLeaf vl x
        have hhl_seg' : T.pos vl ∈ segment ℝ (T.pos vl') x := by rwa [hvl_pos]
        have hhx_gt' : (T.pos vl) 0 < x 0 := by rwa [hvl_pos]
        obtain ⟨hnc1, hpts1_sub, hT1_lt_l⟩ :=
          GeometricTree.moveLeaf_spec hnc hadj hdeg (fun u hu ↦ hvl_pos.symm ▸ hleft u hu)
            hhl_seg' hhx_gt'
        -- Step 2: attach `U_nd` to `vl` (now at `x`)!
        have hU_new1 : ∀ u ∈ U_nd, ∀ i : Fin (e + 1), T1.pos i ≠ u := by
          intro u hu i hEq
          by_cases hi : i = vl
          · rw [hi, GeometricTree.moveLeaf_pos_self] at hEq
            exact (hUbds u (hUnd_sub u hu)).2.2 hEq.symm
          · have hlt_l : (T1.pos i) 0 < l 0 := by have h := hT1_lt_l i hi; rwa [hvl_pos] at h
            linarith [hlt_l, (hUbds u (hUnd_sub u hu)).1, congrArg (· 0) hEq]
        have hU_T1 : ∀ u ∈ U_nd, ∀ a₀ b₀ : Fin (e + 1), T1.graph.Adj a₀ b₀ →
            SegmentsNoncrossing (T1.pos a₀) (T1.pos b₀) (T1.pos vl) u := by
          intro u hu a₀ b₀ hab₀
          rw [GeometricTree.moveLeaf_pos_self]
          rw [GeometricTree.moveLeaf_graph] at hab₀
          by_cases h1 : a₀ = vl ∨ b₀ = vl
          · rcases h1 with rfl | rfl
            · have hb0 : b₀ = vl' := hdeg b₀ hab₀.symm
              subst hb0
              rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
              exact (hU_l'x u (hUnd_sub u hu)).swap_left
            · have ha0 : a₀ = vl' := hdeg a₀ hab₀
              subst ha0
              rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
              exact hU_l'x u (hUnd_sub u hu)
          · push Not at h1
            rw [segmentsNoncrossing_iff]
            intro z ⟨hz1, hz2⟩
            linarith [seg_x_lt (hvl_pos ▸ hT1_lt_l a₀ h1.1) (hvl_pos ▸ hT1_lt_l b₀ h1.2) hz1,
              seg_x_gt hlx (hUbds u (hUnd_sub u hu)).1 hz2]
        obtain ⟨T2, vx2, hnc2, hvx2_pos, hverts2, hpts2, hadj2⟩ :=
          add_star_leaves T1 hnc1 vl (r 0)
            (fun i ↦ by
              by_cases hi : i = vl
              · rw [hi, GeometricTree.moveLeaf_pos_self]; exact hxr.le
              · exact ((hvl_pos ▸ hT1_lt_l i hi).trans hlr).le)
            (by rw [GeometricTree.moveLeaf_pos_self]; exact hxr.le)
            U_nd hU_new1 (List.nodup_dedup U) hU_T1 (by simpa [T1] using hUnd_pw)
        have hvx2_eq : T2.pos vx2 = x := by simpa [T1] using hvx2_pos
        have hT2_lt_r : ∀ i : Fin (e + U_nd.length + 1), (T2.pos i) 0 < r 0 := by
          intro i
          rcases hverts2 i with ⟨j, hj⟩ | hmem
          · rw [hj]
            by_cases hj' : j = vl
            · rw [hj', GeometricTree.moveLeaf_pos_self]; exact hxr
            · exact (hvl_pos ▸ hT1_lt_l j hj').trans hlr
          · exact (hUbds _ (hUnd_sub _ hmem)).2.1
        -- Step 3: attach `r` to `vx2`!
        let T3 := T2.addLeaf vx2 r
        have hnc3 : T3.IsNoncrossing := by
          refine hnc2.addLeaf (fun i hEq ↦ (hT2_lt_r i).ne (congrArg (· 0) hEq)) ?_
          intro a₀ b₀ hab₀
          rw [hvx2_eq]
          rcases hadj2 a₀ b₀ hab₀ with ⟨a₁, b₁, ha, hb, hab₁⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [ha, hb]
            rw [GeometricTree.moveLeaf_graph] at hab₁
            by_cases h1 : a₁ = vl ∨ b₁ = vl
            · rcases h1 with rfl | rfl
              · have hb1 : b₁ = vl' := hdeg b₁ hab₁.symm
                subst hb1
                rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
                exact h_lxr.swap_left
              · have ha1 : a₁ = vl' := hdeg a₁ hab₁
                subst ha1
                rw [GeometricTree.moveLeaf_pos_self, GeometricTree.moveLeaf_pos_ne _ _ hadj.ne]
                exact h_lxr
            · push Not at h1
              rw [segmentsNoncrossing_iff]
              intro z ⟨hz1, hz2⟩
              linarith [seg_x_lt (hvl_pos ▸ hT1_lt_l a₁ h1.1) (hvl_pos ▸ hT1_lt_l b₁ h1.2) hz1,
                seg_x_gt hlx hlr hz2]
          · rw [ha, GeometricTree.moveLeaf_pos_self]
            exact (hU_xr _ (hUnd_sub _ hb)).symm
          · rw [hb, GeometricTree.moveLeaf_pos_self]
            exact (hU_xr _ (hUnd_sub _ ha)).symm.swap_left
        refine ⟨m + 4, e + U_nd.length + 1, by omega, T3, Fin.last _, vx2.castSucc,
          by omega, by omega, hnc3, ?_, by simp [T3, r],
          (GeometricTree.addLeaf_adj_last_iff ..).mpr rfl,
          fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hu, ?_⟩
        · intro i hi
          rw [GeometricTree.pointSet_addLeaf, hpts2, hvx2_eq]
          simp only [T1, GeometricTree.moveLeaf_pos_self]
          by_cases hi_old : i.1 < m
          · exact Or.inl (Or.inl (hpts1_sub (hcov i hi_old)))
          · have hseg_l'x : segment ℝ l' x ⊆ T1.pointSet := by
              have h1 := T1.segment_subset_pointSet (by rwa [GeometricTree.moveLeaf_graph])
              rwa [GeometricTree.moveLeaf_pos_ne _ _ hadj.ne,
                GeometricTree.moveLeaf_pos_self] at h1
            have hcov_in : ∀ z, z ∈ segment ℝ l' x ∪ segment ℝ x r ∪ ⋃ u ∈ U, segment ℝ x u →
                z ∈ T1.pointSet ∪ (⋃ u ∈ U_nd, segment ℝ x u) ∪ segment ℝ x r := by
              rintro z ((h1 | h2) | h3)
              · exact Or.inl (Or.inl (hseg_l'x h1))
              · exact Or.inr h2
              · rw [Set.mem_iUnion₂] at h3
                rcases h3 with ⟨u, hu, hzu⟩
                exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨u, List.mem_dedup.mpr hu, hzu⟩))
            have hcov_mid : ∀ z ∈ ({p₁, p₂, p₃} : Finset _),
                z ∈ T1.pointSet ∪ (⋃ u ∈ U_nd, segment ℝ x u) ∪ segment ℝ x r := by
              intro z hz; rw [← hset] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact hcov_in a ha_cov
              · rw [hz]; exact hcov_in b hb_cov
              · rw [hz]; exact hcov_in c hc_cov
            have hcases : i.1 = m ∨ i.1 = m + 1 ∨ i.1 = m + 2 ∨ i.1 = m + 3 := by omega
            rcases hcases with h | h | h | h
            · have hvEq : v i = p₁ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₁ (by simp)
            · have hvEq : v i = p₂ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₂ (by simp)
            · have hvEq : v i = p₃ := by congr 1; exact Fin.ext h
              rw [hvEq]; exact hcov_mid p₃ (by simp)
            · have hvEq : v i = r := by congr 1; exact Fin.ext h
              rw [hvEq]; exact Or.inr (right_mem_segment ℝ x r)
        · intro u hu
          refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ?_) u hu
          simpa [T3, r] using hT2_lt_r i
  · -- **Collinear case** (`¬InGeneralPosition {l, p₁, p₂, p₃, r}`): `≤ 3` edges for 4 points.
    let S4 : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃, r}
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; intro h; linarith [congrArg (· 0) h]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h23.ne (congrArg (· 0) h), fun h ↦ (h23.trans h3r).ne (congrArg (· 0) h)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h12.ne (congrArg (· 0) h),
          fun h ↦ (h12.trans h23).ne (congrArg (· 0) h),
          fun h ↦ (h12.trans (h23.trans h3r)).ne (congrArg (· 0) h)⟩
    have hS4_gt : ∀ q ∈ S4, l 0 < q 0 ∧ q 0 ≤ r 0 := by
      intro q hq; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨hl1, (h12.trans (h23.trans h3r)).le⟩
      · exact ⟨hl1.trans h12, (h23.trans h3r).le⟩
      · exact ⟨hl1.trans (h12.trans h23), h3r.le⟩
      · exact ⟨hlr, le_rfl⟩
    have hS4_dx : DistinctX S4 := by
      rw [distinctX_iff]; intro a ha b hb hab
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | linarith
    -- Helper: given a strictly `x`-increasing list `pts` (`pts.length ≤ 3`, ending at `r`) whose
    -- consecutive segments cover `{p₁, p₂, p₃, r}`, apply `add_x_chain`!
    have hchain_step : ∀ (pts : List (EuclideanSpace ℝ (Fin 2))) (hne : pts ≠ []),
        pts.length ≤ 3 → (∀ p ∈ pts, l 0 < p 0) →
        pts.Pairwise (fun a b ↦ a 0 < b 0) → pts.getLast hne = r →
        (∀ q ∈ S4, q ∈ pts ∨ ∃ a ∈ pts, ∃ b ∈ pts, a 0 < b 0 ∧
          (∀ c ∈ pts, ¬(a 0 < c 0 ∧ c 0 < b 0)) ∧ q ∈ segment ℝ a b) →
        ∃ (m' e' : ℕ) (hm'_le : m' ≤ n) (T' : GeometricTree (Fin (e' + 1))) (vr vr' : Fin (e' + 1)),
          m < m' ∧ 5 * e' ≤ 4 * m' ∧ T'.IsNoncrossing ∧
          (∀ i : Fin n, i.1 < m' → v i ∈ T'.pointSet) ∧
          T'.pos vr = v ⟨m' - 1, by omega⟩ ∧
          T'.graph.Adj vr' vr ∧ (∀ u, T'.graph.Adj u vr → u = vr') ∧
          (∀ u, u ≠ vr → (T'.pos u) 0 < (v ⟨m' - 1, by omega⟩) 0) := by
      intro pts hne hplen hpgt hppw hplast hpcov
      obtain ⟨T', vr, vr', hnc', hsub', _, hmem', hseg', hvr_pos, hadj', hdeg', hleft'⟩ :=
        add_x_chain T hnc vl (fun u hu ↦ hvl_pos.symm ▸ hleft u hu) pts hne
          (by simpa [hvl_pos] using hpgt) hppw
      refine ⟨m + 4, e + pts.length, by omega, T', vr, vr', by omega, by omega, hnc', ?_,
        hvr_pos.trans hplast, hadj', hdeg', fun u hu ↦ hplast ▸ hleft' u hu⟩
      intro i hi
      by_cases hi_old : i.1 < m
      · exact hsub' (hcov i hi_old)
      · have hviS : v i ∈ S4 := by
          have hcases : i.1 = m ∨ i.1 = m + 1 ∨ i.1 = m + 2 ∨ i.1 = m + 3 := by omega
          rcases hcases with h | h | h | h
          · rw [show v i = p₁ by congr 1; exact Fin.ext h]; simp [S4]
          · rw [show v i = p₂ by congr 1; exact Fin.ext h]; simp [S4]
          · rw [show v i = p₃ by congr 1; exact Fin.ext h]; simp [S4]
          · rw [show v i = r by congr 1; exact Fin.ext h]; simp [S4]
        rcases hpcov (v i) hviS with h1 | ⟨a, ha, b, hb, hab, hgap, hseg⟩
        · exact hmem' _ h1
        · exact hseg' a b ha hb hab hgap hseg
    -- Case C1: `l` is collinear with some pair in `S4` → slope-grouped fan from `l` (`≤ 3` edges)!
    by_cases hl_col : ∃ a ∈ S4, ∃ b ∈ S4, a ≠ b ∧ orient2 l a b = 0
    · -- Group `S4` by `slope l`: for each slope `s`, keep the max-`x` point!
      let slopes := S4.image (slope l)
      have hsl_le3 : slopes.card ≤ 3 := by
        rcases hl_col with ⟨a, ha, b, hb, hab, hor⟩
        have hsl_eq : slope l a = slope l b := by
          have h1 : 0 < a 0 - l 0 := sub_pos.mpr (hS4_gt a ha).1
          have h2 : 0 < b 0 - l 0 := sub_pos.mpr (hS4_gt b hb).1
          rw [orient2_eq] at hor
          simp only [slope_eq]; rw [div_eq_div_iff h1.ne' h2.ne']; linarith
        have hsub : slopes ⊆ (S4.erase b).image (slope l) := by
          intro s hs; rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
          by_cases hqb : q = b
          · subst hqb
            exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hsl_eq⟩
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hqb, hq⟩)
        calc slopes.card ≤ ((S4.erase b).image (slope l)).card := Finset.card_le_card hsub
          _ ≤ (S4.erase b).card := Finset.card_image_le
          _ = 3 := by rw [Finset.card_erase_of_mem hb, hS4_card]
      -- For each slope `s ∈ slopes.erase (slope l r)`, pick max-`x` point of `{q ∈ S4 | slope l q =
      -- s}`.
      let pickMax : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
        if h : (S4.filter (fun q ↦ slope l q = s)).Nonempty then
          (Finset.exists_max_image _ (fun q ↦ q 0) h).choose
        else r
      have hpick_spec : ∀ s ∈ slopes,
          pickMax s ∈ S4 ∧ slope l (pickMax s) = s ∧
          ∀ q ∈ S4, slope l q = s → q 0 ≤ (pickMax s) 0 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨q₀, hq₀, rfl⟩
        have hne : (S4.filter (fun q ↦ slope l q = slope l q₀)).Nonempty :=
          ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, rfl⟩⟩
        have hsp := (Finset.exists_max_image (S4.filter (fun q ↦ slope l q = slope l q₀))
          (fun q ↦ q 0) hne).choose_spec
        have hpm : pickMax (slope l q₀) = (Finset.exists_max_image
            (S4.filter (fun q ↦ slope l q = slope l q₀)) (fun q ↦ q 0) hne).choose := by
          simp [pickMax, hne]
        rw [hpm]
        exact ⟨(Finset.mem_filter.mp hsp.1).1, (Finset.mem_filter.mp hsp.1).2,
          fun q hq hsq ↦ hsp.2 q (Finset.mem_filter.mpr ⟨hq, hsq⟩)⟩
      let S_other := (slopes.erase (slope l r)).image pickMax
      let U := S_other.toList
      have hU_len : U.length ≤ 2 := by
        have hr_sl : slope l r ∈ slopes := Finset.mem_image_of_mem _ (by simp [S4])
        have hcard_er : (slopes.erase (slope l r)).card ≤ 2 := by
          rw [Finset.card_erase_of_mem hr_sl]; omega
        calc U.length = S_other.card := Finset.length_toList _
          _ ≤ (slopes.erase (slope l r)).card := Finset.card_image_le
          _ ≤ 2 := hcard_er
      have hU_mem : ∀ u ∈ U, u ∈ S4 ∧ slope l u ≠ slope l r ∧ u 0 < r 0 := by
        intro u hu
        have huS : u ∈ S_other := Finset.mem_toList.mp hu
        rcases Finset.mem_image.mp huS with ⟨s, hs, rfl⟩
        have hs' := Finset.mem_erase.mp hs
        have hsp := hpick_spec s hs'.2
        have hne_r : pickMax s ≠ r := fun hEq ↦ hs'.1 (hsp.2.1.symm.trans (congrArg (slope l) hEq))
        exact ⟨hsp.1, hsp.2.1.symm ▸ hs'.1,
          lt_of_le_of_ne (hS4_gt _ hsp.1).2 (hS4_dx.ne_x hsp.1 (by simp [S4]) hne_r)⟩
      have hU_sl_inj : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → slope l u ≠ slope l w := by
        intro u hu w hw huw hsl
        rcases Finset.mem_image.mp (Finset.mem_toList.mp hu) with ⟨su, hsu, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_toList.mp hw) with ⟨sw, hsw, rfl⟩
        have h1 := (hpick_spec su (Finset.mem_erase.mp hsu).2).2.1
        have h2 := (hpick_spec sw (Finset.mem_erase.mp hsw).2).2.1
        exact huw (congrArg pickMax (h1.symm.trans (hsl.trans h2)))
      have hor_ne_of_sl_ne : ∀ u w : EuclideanSpace ℝ (Fin 2),
          l 0 < u 0 → l 0 < w 0 → slope l u ≠ slope l w → orient2 l u w ≠ 0 := by
        intro u w hu hw hsl hor
        have h1 : 0 < u 0 - l 0 := sub_pos.mpr hu
        have h2 : 0 < w 0 - l 0 := sub_pos.mpr hw
        rw [orient2_eq] at hor
        apply hsl
        simp only [slope_eq]; rw [div_eq_div_iff h1.ne' h2.ne']; linarith
      have hU_new : ∀ u ∈ U, ∀ i : Fin (e + 1), T.pos i ≠ u := fun u hu i hEq ↦ by
        linarith [hT_le i, (hS4_gt u (hU_mem u hu).1).1, congrArg (· 0) hEq]
      have hU_pw : U.Pairwise (fun u w ↦ SegmentsNoncrossing (T.pos vl) u (T.pos vl) w) := by
        rw [hvl_pos]
        refine (Finset.nodup_toList S_other).imp_of_mem fun {u w} hu hw huw ↦ ?_
        exact (segmentsNoncrossing_of_orient2_ne_zero_shared
          (hor_ne_of_sl_ne u w (hS4_gt u (hU_mem u hu).1).1 (hS4_gt w (hU_mem w hw).1).1
            (hU_sl_inj u hu w hw huw))).2
      obtain ⟨T1, vl1, hnc1, hvl1_pos, hverts1, hpts1, hadj1⟩ :=
        add_star_leaves T hnc vl (l 0) hT_le (by rw [hvl_pos]) U hU_new
          (Finset.nodup_toList S_other)
          (fun u hu a₀ b₀ hab₀ ↦ hvl_pos ▸ hnc_from_l u (hS4_gt u (hU_mem u hu).1).1 a₀ b₀ hab₀)
          hU_pw
      have hvl1_eq : T1.pos vl1 = l := hvl1_pos.trans hvl_pos
      have hT1_lt_r : ∀ i : Fin (e + U.length + 1), (T1.pos i) 0 < r 0 := by
        intro i
        rcases hverts1 i with ⟨j, hj⟩ | hmem
        · rw [hj]; exact (hT_le j).trans_lt hlr
        · exact (hU_mem _ hmem).2.2
      let T2 := T1.addLeaf vl1 r
      have hnc2 : T2.IsNoncrossing := by
        refine hnc1.addLeaf (fun i hEq ↦ (hT1_lt_r i).ne (congrArg (· 0) hEq)) ?_
        intro a₀ b₀ hab₀
        rw [hvl1_eq]
        rcases hadj1 a₀ b₀ hab₀ with ⟨a₁, b₁, ha, hb, hab₁⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [ha, hb]; exact hnc_from_l r hlr a₁ b₁ hab₁
        · rw [ha, hvl_pos]
          exact (segmentsNoncrossing_of_orient2_ne_zero_shared
            (hor_ne_of_sl_ne (T1.pos b₀) r (hS4_gt _ (hU_mem _ hb).1).1 hlr (hU_mem _ hb).2.1)).2
        · rw [hb, hvl_pos]
          exact (segmentsNoncrossing_of_orient2_ne_zero_shared
            (hor_ne_of_sl_ne (T1.pos a₀) r (hS4_gt _ (hU_mem _ ha).1).1 hlr
              (hU_mem _ ha).2.1)).2.swap_left
      refine ⟨m + 4, e + U.length + 1, by omega, T2, Fin.last _, vl1.castSucc,
        by omega, by omega, hnc2, ?_, by simp [T2, r],
        (GeometricTree.addLeaf_adj_last_iff ..).mpr rfl,
        fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff ..).mp hu, ?_⟩
      · intro i hi
        rw [GeometricTree.pointSet_addLeaf, hpts1, hvl1_eq, hvl_pos]
        by_cases hi_old : i.1 < m
        · exact Or.inl (Or.inl (hcov i hi_old))
        · have hviS : v i ∈ S4 := by
            have hcases : i.1 = m ∨ i.1 = m + 1 ∨ i.1 = m + 2 ∨ i.1 = m + 3 := by omega
            rcases hcases with h | h | h | h
            · rw [show v i = p₁ by congr 1; exact Fin.ext h]; simp [S4]
            · rw [show v i = p₂ by congr 1; exact Fin.ext h]; simp [S4]
            · rw [show v i = p₃ by congr 1; exact Fin.ext h]; simp [S4]
            · rw [show v i = r by congr 1; exact Fin.ext h]; simp [S4]
          have hmem_seg_of_sl : ∀ (q w : EuclideanSpace ℝ (Fin 2)),
              l 0 < q 0 → q 0 ≤ w 0 → slope l q = slope l w → q ∈ segment ℝ l w := by
            intro q w hq hqw hsl
            have h1 : 0 < q 0 - l 0 := sub_pos.mpr hq
            have h2 : 0 < w 0 - l 0 := sub_pos.mpr (hq.trans_le hqw)
            simp only [slope_eq] at hsl; rw [div_eq_div_iff h1.ne' h2.ne'] at hsl
            exact mem_segment_of_orient2_zero hq.le hqw (hq.trans_le hqw)
              (by rw [orient2_eq]; linarith)
          by_cases hsl_r : slope l (v i) = slope l r
          · exact Or.inr (hmem_seg_of_sl (v i) r (hS4_gt _ hviS).1 (hS4_gt _ hviS).2 hsl_r)
          · have hs_er : slope l (v i) ∈ slopes.erase (slope l r) :=
              Finset.mem_erase.mpr ⟨hsl_r, Finset.mem_image_of_mem _ hviS⟩
            have hpm_U : pickMax (slope l (v i)) ∈ U :=
              Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hs_er)
            have hsp := hpick_spec (slope l (v i)) (Finset.mem_image_of_mem _ hviS)
            exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨pickMax (slope l (v i)), hpm_U,
              hmem_seg_of_sl (v i) _ (hS4_gt _ hviS).1 (hsp.2.2 (v i) hviS rfl) hsp.2.1.symm⟩))
      · intro u hu
        refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ?_) u hu
        simpa [T2, r] using hT1_lt_r i
    · -- Case C2: `l` is NOT collinear with any pair in `S4`, so 3 points of `S4` are collinear!
      push Not at hl_col
      rw [inGeneralPosition_iff_orient2_ne_zero] at hgen
      push Not at hgen
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12_ne, h13_ne, h23_ne, hcol_123⟩ := hgen
      have hnot_l : ∀ z, z ∈ ({a₁, a₂, a₃} : Finset _) → z ∈ S4 := by
        intro z hz
        have hmem5 : z ∈ ({l, p₁, p₂, p₃, r} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hzl : z ≠ l := by
          intro hEq; subst hEq
          have hl_mem_3 : l ∈ ({a₁, a₂, a₃} : Finset _) := hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl_mem_3
          have hmemS : ∀ w ∈ ({l, p₁, p₂, p₃, r} : Finset _), w ≠ l → w ∈ S4 := by
            intro w hw hwl
            simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with rfl | h
            · exact (hwl rfl).elim
            · exact h
          rcases hl_mem_3 with rfl | rfl | rfl
          · exact hl_col a₂ (hmemS a₂ ha₂ h12_ne.symm) a₃ (hmemS a₃ ha₃ h13_ne.symm) h23_ne hcol_123
          · exact hl_col a₁ (hmemS a₁ ha₁ h12_ne) a₃ (hmemS a₃ ha₃ h23_ne.symm) h13_ne
              (by rw [orient2_swap_ab, hcol_123, neg_zero])
          · exact hl_col a₁ (hmemS a₁ ha₁ h13_ne) a₂ (hmemS a₂ ha₂ h23_ne) h12_ne
              (by rw [← orient2_cycle]; exact hcol_123)
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hmem5 ⊢
        rcases hmem5 with rfl | h
        · exact (hzl rfl).elim
        · exact h
      -- Sort the collinear triple `{a₁, a₂, a₃} ⊆ S4` into `u 0 < w 0 < t 0`!
      have hex_triple : ∃ u ∈ S4, ∃ w ∈ S4, ∃ t ∈ S4,
          u 0 < w 0 ∧ w 0 < t 0 ∧ orient2 u t w = 0 := by
        have hx12 : a₁ 0 ≠ a₂ 0 := hS4_dx.ne_x (hnot_l a₁ (by simp)) (hnot_l a₂ (by simp)) h12_ne
        have hx13 : a₁ 0 ≠ a₃ 0 := hS4_dx.ne_x (hnot_l a₁ (by simp)) (hnot_l a₃ (by simp)) h13_ne
        have hx23 : a₂ 0 ≠ a₃ 0 := hS4_dx.ne_x (hnot_l a₂ (by simp)) (hnot_l a₃ (by simp)) h23_ne
        have ha1S := hnot_l a₁ (by simp)
        have ha2S := hnot_l a₂ (by simp)
        have ha3S := hnot_l a₃ (by simp)
        rcases lt_or_gt_of_ne hx12 with h12' | h12' <;>
        rcases lt_or_gt_of_ne hx13 with h13' | h13' <;>
        rcases lt_or_gt_of_ne hx23 with h23' | h23'
        · exact ⟨a₁, ha1S, a₂, ha2S, a₃, ha3S, h12', h23',
            by rw [orient2_swap_bc, hcol_123, neg_zero]⟩
        · exact ⟨a₁, ha1S, a₃, ha3S, a₂, ha2S, h13', h23', hcol_123⟩
        · linarith
        · exact ⟨a₃, ha3S, a₁, ha1S, a₂, ha2S, h13', h12',
            by rw [orient2_swap_bc, ← orient2_cycle, hcol_123, neg_zero]⟩
        · exact ⟨a₂, ha2S, a₁, ha1S, a₃, ha3S, h12', h13',
            by rw [orient2_swap_bc, orient2_swap_ab, hcol_123, neg_zero, neg_zero]⟩
        · linarith
        · exact ⟨a₂, ha2S, a₃, ha3S, a₁, ha1S, h23', h13',
            by rw [← orient2_cycle, orient2_swap_bc, hcol_123, neg_zero]⟩
        · exact ⟨a₃, ha3S, a₂, ha2S, a₁, ha1S, h23', h12',
            by simp only [orient2_eq] at hcol_123 ⊢; linarith⟩
      obtain ⟨u, huS, w, hwS, t, htS, huw, hwt, hcol_uwt⟩ := hex_triple
      have hw_seg : w ∈ segment ℝ u t :=
        mem_segment_of_orient2_zero huw.le hwt.le (huw.trans hwt) hcol_uwt
      -- Extract the 4th point `z ∈ S4 \ {u, w, t}`!
      have hrem : (S4 \ {u, w, t}).card = 1 := by
        have hsub : ({u, w, t} : Finset _) ⊆ S4 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have hc3 : ({u, w, t} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; intro h; linarith [congrArg (· 0) h]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ huw.ne (congrArg (· 0) h), fun h ↦ (huw.trans hwt).ne (congrArg (· 0) h)⟩
        have := Finset.card_sdiff_add_card_eq_card hsub
        rw [hS4_card, hc3] at this; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem
      have hz_mem : z ∈ S4 \ {u, w, t} := hz_eq ▸ Finset.mem_singleton_self z
      have hzS : z ∈ S4 := (Finset.mem_sdiff.mp hz_mem).1
      have hzu : z ≠ u := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
      have hzw : z ≠ w := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
      have hzt : z ≠ t := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
      have hS4_eq : S4 = {u, w, t, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> assumption
        · rw [hS4_card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact hzt.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hwt.ne (congrArg (· 0) h), hzw.symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ huw.ne (congrArg (· 0) h),
              fun h ↦ (huw.trans hwt).ne (congrArg (· 0) h), hzu.symm⟩
      -- Either `z = r` or `t = r` (since `u 0 < w 0 < t 0` and `r` is the max-`x` point of `S4`)!
      have hr_cases : z = r ∨ t = r := by
        have hr_in : r ∈ ({u, w, t, z} : Finset _) := hS4_eq ▸ (by simp [S4])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
        rcases hr_in with h | h | h | h
        · exfalso; linarith [(hS4_gt t htS).2, congrArg (· 0) h]
        · exfalso; linarith [(hS4_gt t htS).2, congrArg (· 0) h]
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      rcases hr_cases with rfl | rfl
      · -- `z = r`: chain `[u, t, r]` (`3` edges, covers `w ∈ segment ℝ u t`)!
        have htr : t 0 < r 0 :=
          lt_of_le_of_ne (hS4_gt t htS).2 (hS4_dx.ne_x htS (by simp [S4]) hzt.symm)
        refine hchain_step [u, t, r] (by simp) (by simp) ?_ ?_ (by simp) ?_
        · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq
          · rw [hq]; exact (hS4_gt u huS).1
          · rw [hq]; exact (hS4_gt t htS).1
          · rw [hq]; exact hlr
        · simp [huw.trans hwt, htr, (huw.trans hwt).trans htr]
        · intro q hq; rw [hS4_eq] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with hq | hq | hq | hq
          · rw [hq]; exact Or.inl (by simp)
          · rw [hq]; refine Or.inr ⟨u, by simp, t, by simp, huw.trans hwt, ?_, hw_seg⟩
            intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with hc | hc | hc <;> (rw [hc]; intro ⟨h1, h2⟩; linarith)
          · rw [hq]; exact Or.inl (by simp)
          · rw [hq]; exact Or.inl (by simp)
      · -- `t = r`: compare `z 0` with `u 0`!
        rcases lt_or_gt_of_ne (hS4_dx.ne_x hzS huS hzu) with hzu_lt | huz_lt
        · -- `z 0 < u 0`: chain `[z, u, r]` (`3` edges, covers `w ∈ segment ℝ u r`)!
          refine hchain_step [z, u, r] (by simp) (by simp) ?_ ?_ (by simp) ?_
          · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with hq | hq | hq
            · rw [hq]; exact (hS4_gt z hzS).1
            · rw [hq]; exact (hS4_gt u huS).1
            · rw [hq]; exact hlr
          · simp [hzu_lt, huw.trans hwt, hzu_lt.trans (huw.trans hwt)]
          · intro q hq; rw [hS4_eq] at hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with hq | hq | hq | hq
            · rw [hq]; exact Or.inl (by simp)
            · rw [hq]; refine Or.inr ⟨u, by simp, r, by simp, huw.trans hwt, ?_, hw_seg⟩
              intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with hc | hc | hc <;> (rw [hc]; intro ⟨h1, h2⟩; linarith)
            · rw [hq]; exact Or.inl (by simp)
            · rw [hq]; exact Or.inl (by simp)
        · -- `u 0 < z 0 < r 0`: either 4 collinear (`[u, r]`, 2 edges) or star at `u` (`[z]`).
          have hzr : z 0 < r 0 :=
            lt_of_le_of_ne (hS4_gt z hzS).2 (hS4_dx.ne_x hzS (by simp [S4]) hzt)
          by_cases hcol4 : orient2 u r z = 0
          · have hz_seg : z ∈ segment ℝ u r :=
              mem_segment_of_orient2_zero huz_lt.le hzr.le (huw.trans hwt) hcol4
            refine hchain_step [u, r] (by simp) (by simp) ?_ ?_ (by simp) ?_
            · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with hq | hq
              · rw [hq]; exact (hS4_gt u huS).1
              · rw [hq]; exact hlr
            · simp [huw.trans hwt]
            · intro q hq; rw [hS4_eq] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with hq | hq | hq | hq
              · rw [hq]; exact Or.inl (by simp)
              · rw [hq]; refine Or.inr ⟨u, by simp, r, by simp, huw.trans hwt, ?_, hw_seg⟩
                intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with hc | hc <;> (rw [hc]; intro ⟨h1, h2⟩; linarith)
              · rw [hq]; exact Or.inl (by simp)
              · rw [hq]; refine Or.inr ⟨u, by simp, r, by simp, huw.trans hwt, ?_, hz_seg⟩
                intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with hc | hc <;> (rw [hc]; intro ⟨h1, h2⟩; linarith)
          · -- Star at `u` with `U = [z]`!
            have hcov_u : ∀ q ∈ S4, q ≠ r →
                q ∈ segment ℝ u l ∪ segment ℝ u r ∪ ⋃ x' ∈ ([z] : List _), segment ℝ u x' := by
              intro q hq hqr; rw [hS4_eq] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with hq | hq | hq | hq
              · rw [hq]; exact Or.inl (Or.inl (left_mem_segment ℝ u l))
              · rw [hq]; exact Or.inl (Or.inr hw_seg)
              · exact (hqr hq).elim
              · rw [hq]; exact Or.inr (by simp [right_mem_segment ℝ u z])
            exact hstar_to_step u [z] (by simp) (hS4_gt u huS).1 (huw.trans hwt)
              (by
                intro q hq
                simp only [List.mem_singleton] at hq
                rw [hq]
                exact ⟨(hS4_gt z hzS).1, hzr, hzu⟩)
              (by
                intro q hq
                simp only [List.mem_singleton] at hq
                rw [hq]
                intro h0
                exact hl_col u huS z hzS hzu.symm (by rw [orient2_swap_ab, h0, neg_zero]))
              (by
                intro h0
                exact hl_col u huS r (by simp [S4])
                  (fun h ↦ (huw.trans hwt).ne (congrArg (· 0) h))
                  (by rw [orient2_swap_ab, h0, neg_zero]))
              (by intro q hq; simp only [List.mem_singleton] at hq; rw [hq]; exact hcol4)
              (hcov_u p₁ (by simp [S4]) (fun h ↦ (h12.trans (h23.trans h3r)).ne (congrArg (· 0) h)))
              (hcov_u p₂ (by simp [S4]) (fun h ↦ (h23.trans h3r).ne (congrArg (· 0) h)))
              (hcov_u p₃ (by simp [S4]) (fun h ↦ h3r.ne (congrArg (· 0) h)))

/-- **Theorem 2 (`\label{tree-thr}`, `main.tex:345-414`)**:
Every finite planar point set `P` of size `n = P.card` admits a noncrossing geometric covering
tree with at most `⌈4n/5⌉` edges. -/
theorem covering_tree_bound (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ m ≤ ⌈(4 * (P.card : ℝ)) / 5⌉₊,
      ∃ T : GeometricTree (Fin (m + 1)), T.IsNoncrossing ∧ T.Covers P := by
  classical
  have hceil_ge : ∀ n k : ℕ, 5 * k ≤ 4 * n + 4 → k ≤ ⌈(4 * (n : ℝ)) / 5⌉₊ := by
    intro n k hk
    by_contra hlt; push Not at hlt
    have hle : ⌈(4 * (n : ℝ)) / 5⌉₊ + 1 ≤ k := by omega
    have h1 : (4 * (n : ℝ)) / 5 ≤ (⌈(4 * (n : ℝ)) / 5⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(4 * (n : ℝ)) / 5⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
    have hk' : (5 : ℝ) * (k : ℝ) ≤ 4 * (n : ℝ) + 4 := by exact_mod_cast hk
    linarith
  by_cases h0 : P.card = 0
  · refine ⟨0, Nat.zero_le _, GeometricTree.singleton (mkPt 0 0),
      GeometricTree.isNoncrossing_singleton _, ?_⟩
    rw [Finset.card_eq_zero.mp h0, GeometricTree.covers_iff]; simp
  obtain ⟨θ, hdx_rot⟩ := exists_rot2_distinctX P
  let Pr := P.image (rot2 θ)
  have hcard_eq : Pr.card = P.card := Finset.card_image_of_injective _ (rot2 θ).injective
  suffices hrot : ∃ m ≤ ⌈(4 * (Pr.card : ℝ)) / 5⌉₊,
      ∃ T : GeometricTree (Fin (m + 1)), T.IsNoncrossing ∧ T.Covers Pr by
    obtain ⟨m, hm, T, hnc, hcov⟩ := hrot
    let inv := (rot2 θ).symm
    have hps : (T.map inv).pointSet = inv '' T.pointSet :=
      GeometricTree.pointSet_map_affine inv.toAffineEquiv.toAffineMap T
    refine ⟨m, hcard_eq ▸ hm, T.map inv,
      hnc.map_affine inv.toAffineEquiv.toAffineMap inv.injective, ?_⟩
    rw [GeometricTree.covers_iff, hps]
    intro p hp
    exact ⟨rot2 θ p, (GeometricTree.covers_iff _ _).mp hcov (Finset.mem_image_of_mem _ hp),
      (rot2 θ).symm_apply_apply p⟩
  -- Sort `Pr` strictly by `x`-coordinate.
  set n := Pr.card
  let leX : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool :=
    fun a b ↦ decide (a 0 ≤ b 0)
  let L := Pr.toList.mergeSort leX
  have hperm : L.Perm Pr.toList := List.mergeSort_perm Pr.toList leX
  have hL_len : L.length = n := hperm.length_eq.trans Pr.length_toList
  let v : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ L.get (Fin.cast hL_len.symm i)
  have hv_mem : ∀ i : Fin n, v i ∈ Pr := fun i ↦
    Finset.mem_toList.mp (hperm.mem_iff.mp (List.get_mem L _))
  have hv_mono : StrictMono (fun i ↦ (v i) 0) := by
    intro i j hij
    have hsorted : L.Pairwise (fun a b ↦ leX a b = true) :=
      List.pairwise_mergeSort (le := leX)
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b ↦ by
          rcases le_total (a 0) (b 0) with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
        Pr.toList
    have hle : (v i) 0 ≤ (v j) 0 :=
      of_decide_eq_true (List.pairwise_iff_get.mp hsorted _ _ hij)
    have hnodup : L.Nodup := hperm.nodup_iff.mpr Pr.nodup_toList
    have hne : v i ≠ v j := fun hEq ↦ hij.ne (Fin.cast_injective hL_len.symm
      ((List.nodup_iff_injective_get.mp hnodup) hEq))
    exact lt_of_le_of_ne hle (hdx_rot.2.ne_x (hv_mem i) (hv_mem j) hne)
  have hv_surj : ∀ p ∈ Pr, ∃ i : Fin n, v i = p := by
    intro p hp
    have hmemL : p ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hp)
    rcases List.mem_iff_get.mp hmemL with ⟨k, hk⟩
    exact ⟨Fin.cast hL_len k, by simpa [v] using hk⟩
  have hn_pos : 1 ≤ n := by omega
  -- Helper: build an `x`-monotone chain covering `v 0, ..., v (k - 1)` with `k - 1` edges (`2 ≤ k ≤
  -- n`).
  have build_prefix_chain : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n),
      ∃ (T : GeometricTree (Fin ((k - 1) + 1))) (vr vr' : Fin ((k - 1) + 1)),
        T.IsNoncrossing ∧ (∀ i : Fin n, i.1 < k → v i ∈ T.pointSet) ∧
        T.pos vr = v ⟨k - 1, by omega⟩ ∧
        T.graph.Adj vr' vr ∧ (∀ u, T.graph.Adj u vr → u = vr') ∧
        (∀ u, u ≠ vr → (T.pos u) 0 < (v ⟨k - 1, by omega⟩) 0) := by
    intro k hk2 hkn
    let pts : List (EuclideanSpace ℝ (Fin 2)) :=
      (List.finRange (k - 1)).map (fun j ↦ v ⟨j.1 + 1, by omega⟩)
    have hpts_len : pts.length = k - 1 := by simp [pts]
    have hpts_ne : pts ≠ [] := by
      intro h; have := congrArg List.length h; simp [hpts_len] at this; omega
    have hpts_gt : ∀ p ∈ pts, ((GeometricTree.singleton (v ⟨0, by omega⟩)).pos 0) 0 < p 0 := by
      intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      have h0 : (GeometricTree.singleton (v ⟨0, by omega⟩)).pos 0 = v ⟨0, by omega⟩ := by
        have hm := (GeometricTree.singleton (v ⟨0, by omega⟩)).pos_mem_pointSet 0
        rwa [GeometricTree.pointSet_singleton, Set.mem_singleton_iff] at hm
      rw [h0]; exact hv_mono (Fin.mk_lt_mk.mpr (by omega))
    have hpts_pw : pts.Pairwise (fun a b ↦ a 0 < b 0) := by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange (k - 1)).imp fun h ↦ hv_mono (Fin.mk_lt_mk.mpr (by omega))
    have hpts_last : pts.getLast hpts_ne = v ⟨k - 1, by omega⟩ := by
      have hidx : pts.getLast hpts_ne = pts[pts.length - 1]'(by omega) :=
        List.getLast_eq_getElem hpts_ne
      rw [hidx]; simp only [pts, List.getElem_map, List.getElem_finRange]
      congr 1
      exact Fin.ext (by simp only [Fin.val_cast, List.length_map, List.length_finRange]; omega)
    obtain ⟨T', vr, vr', hnc', hsub', _, hmem', _, hvr_pos, hadj', hdeg', hleft'⟩ :=
      add_x_chain (GeometricTree.singleton (v ⟨0, by omega⟩))
        (GeometricTree.isNoncrossing_singleton _) 0
        (fun u hu ↦ (hu (Fin.eq_zero u)).elim) pts hpts_ne hpts_gt hpts_pw
    have hnc'_raw := (GeometricTree.isNoncrossing_iff T').mp hnc'
    have hcast_eq : 0 + pts.length + 1 = (k - 1) + 1 := by omega
    let ec : Fin ((k - 1) + 1) ≃ Fin (0 + pts.length + 1) := finCongr hcast_eq.symm
    let Tfin : GeometricTree (Fin ((k - 1) + 1)) := ⟨T'.graph.comap ec, T'.pos ∘ ec⟩
    have hpts_fin : Tfin.pointSet = T'.pointSet := by
      ext z; simp only [Tfin, GeometricTree.mem_pointSet_iff, Function.comp_apply,
        SimpleGraph.comap_adj]
      constructor
      · rintro (⟨u, rfl⟩ | ⟨u, w, huw, hz⟩)
        · exact Or.inl ⟨ec u, rfl⟩
        · exact Or.inr ⟨ec u, ec w, huw, hz⟩
      · rintro (⟨u, rfl⟩ | ⟨u, w, huw, hz⟩)
        · exact Or.inl ⟨ec.symm u, by simp⟩
        · exact Or.inr ⟨ec.symm u, ec.symm w, by simpa using huw, by simpa using hz⟩
    refine ⟨Tfin, ec.symm vr, ec.symm vr',
      (GeometricTree.isNoncrossing_iff Tfin).mpr
        ⟨(SimpleGraph.Iso.comap ec T'.graph).isTree_iff.mpr hnc'_raw.1,
         hnc'_raw.2.1.comp ec.injective, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦
           hnc'_raw.2.2 _ _ _ _ h₁ h₂ (fun hEq ↦ hne (by
             have h1 := congrArg (Sym2.map ec.symm) hEq; simpa using h1))⟩,
      ?_, by simp [Tfin, hvr_pos, hpts_last], by simpa [Tfin] using hadj',
      fun u hu ↦ ec.injective (by simpa using hdeg' (ec u) (by simpa [Tfin] using hu)),
      fun u hu ↦ by
        have := hleft' (ec u) (fun hEq ↦ hu (ec.injective (by simpa using hEq)))
        simpa [Tfin, hpts_last] using this⟩
    intro i hi
    rw [hpts_fin]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]; exact hsub' (by simp)
    · refine hmem' (v i) (List.mem_map.mpr ⟨⟨i.1 - 1, by omega⟩, List.mem_finRange _, ?_⟩)
      congr 1; exact Fin.ext (by simp; omega)
  by_cases hn5 : n ≤ 5
  · by_cases hn1 : n = 1
    · refine ⟨0, Nat.zero_le _, GeometricTree.singleton (v ⟨0, by omega⟩),
        GeometricTree.isNoncrossing_singleton _, ?_⟩
      rw [GeometricTree.covers_iff]; intro p hp
      obtain ⟨i, rfl⟩ := hv_surj p hp
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [hi0]; simp
    · obtain ⟨T, _, _, hnc, hcov, _, _, _, _⟩ := build_prefix_chain n (by omega) le_rfl
      refine ⟨n - 1, hceil_ge n (n - 1) (by omega), T, hnc, ?_⟩
      rw [GeometricTree.covers_iff]; intro p hp
      obtain ⟨i, rfl⟩ := hv_surj p hp
      exact hcov i i.2
  · -- `6 ≤ n`: start at `m = 5, e = 4`, iterate `covering_tree_step` until `n < m + 5`.
    have hloop : ∀ (d : ℕ) (m e : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n), n - m ≤ d → 5 * e ≤ 4 * m →
        ∀ (T : GeometricTree (Fin (e + 1))) (vl vl' : Fin (e + 1)),
        T.IsNoncrossing → (∀ i : Fin n, i.1 < m → v i ∈ T.pointSet) →
        T.pos vl = v ⟨m - 1, by omega⟩ → T.graph.Adj vl' vl →
        (∀ u, T.graph.Adj u vl → u = vl') →
        (∀ u, u ≠ vl → (T.pos u) 0 < (v ⟨m - 1, by omega⟩) 0) →
        ∃ mfin ≤ ⌈(4 * (n : ℝ)) / 5⌉₊,
          ∃ Tfin : GeometricTree (Fin (mfin + 1)), Tfin.IsNoncrossing ∧ Tfin.Covers Pr := by
      intro d
      induction d with
      | zero =>
        intro m e _ hmn hd hinv T _ _ hnc hcov _ _ _ _
        have hEq : m = n := by omega
        refine ⟨e, hceil_ge n e (by omega), T, hnc, ?_⟩
        rw [GeometricTree.covers_iff]; intro p hp
        obtain ⟨i, rfl⟩ := hv_surj p hp
        exact hcov i (by omega)
      | succ d ih =>
        intro m e hm1 hmn hd hinv T vl vl' hnc hcov hvl hadj hdeg hleft
        by_cases h5 : m + 5 ≤ n
        · obtain ⟨m', e', hm'_le, T', vr, vr', hgt, hinv', hnc', hcov', hvr, hadj', hdeg',
          hleft'⟩ :=
            covering_tree_step v hv_mono hm1 h5 hinv T hnc hcov vl vl' hvl hadj hdeg hleft
          exact ih m' e' (by omega) hm'_le (by omega) hinv' T' vr vr' hnc' hcov' hvr hadj' hdeg'
            hleft'
        · -- `w = n - m ≤ 4`: attach remaining `w` points by an `x`-monotone chain!
          by_cases hw0 : m = n
          · refine ⟨e, hceil_ge n e (by omega), T, hnc, ?_⟩
            rw [GeometricTree.covers_iff]; intro p hp
            obtain ⟨i, rfl⟩ := hv_surj p hp
            exact hcov i (by omega)
          · let w := n - m
            let pts : List (EuclideanSpace ℝ (Fin 2)) :=
              (List.finRange w).map (fun j ↦ v ⟨m + j.1, by omega⟩)
            have hpts_len : pts.length = w := by simp [pts]
            have hpts_ne : pts ≠ [] := by
              intro h; have := congrArg List.length h; simp [hpts_len, w] at this; omega
            have hpts_gt : ∀ p ∈ pts, (T.pos vl) 0 < p 0 := by
              intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
              rw [hvl]; exact hv_mono (Fin.mk_lt_mk.mpr (by omega))
            have hpts_pw : pts.Pairwise (fun a b ↦ a 0 < b 0) := by
              rw [List.pairwise_map]
              exact (List.pairwise_lt_finRange w).imp fun h ↦ hv_mono (Fin.mk_lt_mk.mpr (by omega))
            obtain ⟨Tfin, _, _, hnc_f, hsub_f, _, hmem_f, _, _, _, _, _⟩ :=
              add_x_chain T hnc vl (fun u hu ↦ hvl.symm ▸ hleft u hu) pts hpts_ne hpts_gt hpts_pw
            refine ⟨e + pts.length, hceil_ge n (e + pts.length) (by omega), Tfin, hnc_f, ?_⟩
            rw [GeometricTree.covers_iff]; intro p hp
            obtain ⟨i, rfl⟩ := hv_surj p hp
            by_cases hi : i.1 < m
            · exact hsub_f (hcov i hi)
            · refine hmem_f (v i) (List.mem_map.mpr ⟨⟨i.1 - m, by omega⟩, List.mem_finRange _, ?_⟩)
              congr 1; exact Fin.ext (by simp; omega)
    obtain ⟨T0, vr0, vr0', hnc0, hcov0, hvr0, hadj0, hdeg0, hleft0⟩ :=
      build_prefix_chain 5 (by omega) (by omega)
    exact hloop n 5 4 (by omega) (by omega) (by omega) (by omega) T0 vr0 vr0'
      hnc0 hcov0 hvr0 hadj0 hdeg0 hleft0

/-- **Theorem 2 (asymptotic form, `main.tex:348`)**:
`τ(n) ≤ ⌈4n/5⌉` for all `n : ℕ`. -/
theorem coveringTreeNumber_le (n : ℕ) :
    coveringTreeNumber n ≤ ⌈(4 * (n : ℝ)) / 5⌉₊ :=
  coveringTreeNumber_le_of_forall fun P hP ↦ by
    rw [← hP]; exact covering_tree_bound P

end CoveringTreesMain

end Papers.arxiv_2303_04350
