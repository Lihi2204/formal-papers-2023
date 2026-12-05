module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.VertexCoverGeometry

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Nested-Triangle Layer Analysis and Repaired Lemma 6 (`lemma:max_of_type_2`)

Formalizes the nested-triangle half-plane layer bound and repaired Lemma 6
(`lemma:max_of_type_2`, `main.tex:660`) of arXiv:2308.10600:

* In any `b`-bend `β`-restricted RAC drawing of `G` with vertex cover `C`, for any degree-`2`
  type `T = vcTypeClass G C {u, v}` (`u, v ∈ C`, `u ≠ v`), at most `4 * |C| + 9 + 5 * b` members
  of `T` are bent or involved in any crossing (`card_type2_crossing_or_bent_le`,
  `card_type2_crossing_le`).
* See `VertexCoverCounterexample` for a compiling counterexample to the literal
  `3 * |C| + 6 + b` bound stated in `main.tex:660`.

## Main results

* `card_type2_crossing_or_bent_le`: repaired Lemma 6 (`lemma:max_of_type_2`) bounding bent or
  crossed members of a degree-`2` type by `4 * C.card + 9 + 5 * b`.
* `card_type2_crossing_le`: crossing-only corollary of repaired Lemma 6.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

/-- Half-plane layer bound for bend-free non-self-crossing members `A` in the upper half-plane
of an orthogonal similarity/reflection `Q` sending `u ↦ -1, v ↦ 1`: if every `w ∈ A` is crossed
by a bend-free edge of `D`, then `A.card ≤ 6 + 4 * |{c ∈ C \ {u, v} | 0 < (Q c).im}|`. -/
private theorem card_halfPlane_straight_crossed_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {u v : V} (huv : u ≠ v)
    {D : PolylineDrawing G} (hD : D.IsRAC)
    (Q : ℂ → ℂ) (hQ_inj : Function.Injective Q)
    (hQ_u : Q (D.vertex u) = -1) (hQ_v : Q (D.vertex v) = 1)
    (hQ_seg : ∀ a b t, Q (segPt a b t) = segPt (Q a) (Q b) t)
    (hQ_same_side : ∀ p q : ℂ,
      0 < (Q p).im * (Q q).im →
      0 < cross2 (D.vertex v - D.vertex u) (p - D.vertex u) *
          cross2 (D.vertex v - D.vertex u) (q - D.vertex u))
    (A : Finset V)
    (hA_sub : ∀ w ∈ A, w ∈ vcTypeClass G C {u, v} ∧ MemberBendFree D w ∧ 0 < (Q (D.vertex w)).im)
    (hA_no_self : ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₁ ≠ w₂ → ¬ MemberCrossesMember D w₁ w₂)
    (hA_str : ∀ w ∈ A, ∃ (x y : V) (hxy : G.Adj x y), (D.route hxy).bends = 0 ∧
      MemberCrossesEdge D w hxy) :
    A.card ≤ 6 + 4 * ((C.erase u).erase v |>.filter fun c => 0 < (Q (D.vertex c)).im).card := by
  classical
  have hQ_open : ∀ a b z, OnOpenSeg a b z ↔ OnOpenSeg (Q a) (Q b) (Q z) := fun a b z => by
    simp only [onOpenSeg_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hQ_seg a b t).symm⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, hQ_inj ((hQ_seg a b t).trans h)⟩
  have hQ_cross : ∀ a b c d, SegProperCrosses a b c d ↔ SegProperCrosses (Q a) (Q b) (Q c) (Q d) :=
    fun a b c d => by
      simp only [segProperCrosses_iff]
      constructor
      · rintro ⟨s, hs, t, ht, h⟩; exact ⟨s, hs, t, ht, by rw [← hQ_seg, ← hQ_seg, h]⟩
      · rintro ⟨s, hs, t, ht, h⟩; exact ⟨s, hs, t, ht, hQ_inj (by rw [hQ_seg, hQ_seg]; exact h)⟩
  have hA_adj : ∀ w ∈ A, G.Adj u w ∧ G.Adj v w := fun w hw =>
    ⟨((adj_iff_mem_of_mem_vcTypeClass hC (hA_sub w hw).1 u).mpr (by simp)).symm,
     ((adj_iff_mem_of_mem_vcTypeClass hC (hA_sub w hw).1 v).mpr (by simp)).symm⟩
  have hA_bf : ∀ w ∈ A, ∀ {c : V} (h : G.Adj c w), (D.route h).bends = 0 := fun w hw c h => by
    have h0 := ((memberBendFree_iff D w).mp (hA_sub w hw).2.1) h.symm
    rw [D.route_symm h] at h0; simpa [Route.reverse] using h0
  -- 1. Distinct `w₁, w₂ ∈ A` have strictly ordered `(triAlpha, triBeta)`.
  have halpha_inj : ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      triAlpha (Q (D.vertex w₁)) = triAlpha (Q (D.vertex w₂)) → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 heq
    by_contra hne
    have hy1 := (hA_sub w₁ h1).2.2
    have hy2 := (hA_sub w₂ h2).2.2
    have hray : ∀ a b : V, a ∈ A → b ∈ A → a ≠ b →
        triAlpha (Q (D.vertex a)) = triAlpha (Q (D.vertex b)) →
        (Q (D.vertex a)).im < (Q (D.vertex b)).im → False := by
      intro a b ha hb hab hα hlt
      have hya := (hA_sub a ha).2.2
      have hyb := (hA_sub b hb).2.2
      have hon : OnOpenSeg (-1 : ℂ) (Q (D.vertex b)) (Q (D.vertex a)) := by
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨(Q (D.vertex a)).im / (Q (D.vertex b)).im,
           ⟨div_pos hya hyb, (div_lt_one hyb).mpr hlt⟩, ?_⟩
        apply Complex.ext
        · rw [segPt_re]; simp only [Complex.neg_re, Complex.one_re]
          rw [triAlpha_eq, triAlpha_eq] at hα
          have hmul := (div_eq_div_iff hya.ne' hyb.ne').mp hα
          apply mul_right_cancel₀ hyb.ne'
          have hd : (Q (D.vertex a)).im / (Q (D.vertex b)).im * ((Q (D.vertex b)).re - -1) *
              (Q (D.vertex b)).im = (Q (D.vertex a)).im * ((Q (D.vertex b)).re + 1) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hyb.ne']; ring
          rw [add_mul, hd]; linarith
        · rw [segPt_im]; simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add, sub_zero,
            div_mul_cancel₀ _ hyb.ne']
      rw [← hQ_u, ← hQ_open] at hon
      exact D.vertex_notMem_interior (hA_adj b hb).1 a
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf b hb _) _).mpr hon)
    rcases lt_trichotomy (Q (D.vertex w₁)).im (Q (D.vertex w₂)).im with hlt | hy_eq | hgt
    · exact hray w₁ w₂ h1 h2 hne heq hlt
    · apply hne; apply D.vertex_injective; apply hQ_inj
      apply Complex.ext _ hy_eq
      rw [triAlpha_eq, triAlpha_eq, hy_eq] at heq
      have hmul := (div_eq_div_iff hy2.ne' hy2.ne').mp heq
      nlinarith
    · exact hray w₂ w₁ h2 h1 (Ne.symm hne) heq.symm hgt
  have hbeta_inj : ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      triBeta (Q (D.vertex w₁)) = triBeta (Q (D.vertex w₂)) → w₁ = w₂ := by
    intro w₁ h1 w₂ h2 heq
    by_contra hne
    have hy1 := (hA_sub w₁ h1).2.2
    have hy2 := (hA_sub w₂ h2).2.2
    have hray : ∀ a b : V, a ∈ A → b ∈ A → a ≠ b →
        triBeta (Q (D.vertex a)) = triBeta (Q (D.vertex b)) →
        (Q (D.vertex a)).im < (Q (D.vertex b)).im → False := by
      intro a b ha hb hab hβ hlt
      have hya := (hA_sub a ha).2.2
      have hyb := (hA_sub b hb).2.2
      have hon : OnOpenSeg (1 : ℂ) (Q (D.vertex b)) (Q (D.vertex a)) := by
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨(Q (D.vertex a)).im / (Q (D.vertex b)).im,
           ⟨div_pos hya hyb, (div_lt_one hyb).mpr hlt⟩, ?_⟩
        apply Complex.ext
        · rw [segPt_re]; simp only [Complex.one_re]
          rw [triBeta_eq, triBeta_eq] at hβ
          have hmul := (div_eq_div_iff hya.ne' hyb.ne').mp hβ
          apply mul_right_cancel₀ hyb.ne'
          have hd : (Q (D.vertex a)).im / (Q (D.vertex b)).im * ((Q (D.vertex b)).re - 1) *
              (Q (D.vertex b)).im = (Q (D.vertex a)).im * ((Q (D.vertex b)).re - 1) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hyb.ne']
          rw [add_mul, hd]; linarith
        · rw [segPt_im]; simp only [Complex.one_im, zero_add, sub_zero,
            div_mul_cancel₀ _ hyb.ne']
      rw [← hQ_v, ← hQ_open] at hon
      exact D.vertex_notMem_interior (hA_adj b hb).2 a
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf b hb _) _).mpr hon)
    rcases lt_trichotomy (Q (D.vertex w₁)).im (Q (D.vertex w₂)).im with hlt | hy_eq | hgt
    · exact hray w₁ w₂ h1 h2 hne heq hlt
    · apply hne; apply D.vertex_injective; apply hQ_inj
      apply Complex.ext _ hy_eq
      rw [triBeta_eq, triBeta_eq, hy_eq] at heq
      have hmul := (div_eq_div_iff hy2.ne' hy2.ne').mp heq
      nlinarith
    · exact hray w₂ w₁ h2 h1 (Ne.symm hne) heq.symm hgt
  have hnest : ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      triAlpha (Q (D.vertex w₂)) < triAlpha (Q (D.vertex w₁)) →
      triBeta (Q (D.vertex w₂)) < triBeta (Q (D.vertex w₁)) := by
    intro w₁ h1 w₂ h2 hα
    by_contra hnot; push Not at hnot
    have hne : w₁ ≠ w₂ := fun heq => by subst heq; linarith
    have hβ_lt : triBeta (Q (D.vertex w₁)) < triBeta (Q (D.vertex w₂)) :=
      lt_of_le_of_ne hnot (fun he => hne (hbeta_inj w₁ h1 w₂ h2 he))
    have hcrQ := segProperCrosses_of_alpha_gt_beta_lt (hA_sub w₁ h1).2.2 (hA_sub w₂ h2).2.2
      hα hβ_lt
    rw [← hQ_u, ← hQ_v, ← hQ_cross] at hcrQ
    obtain ⟨s, hs, t, ht, hst⟩ := (segProperCrosses_iff _ _ _ _).mp hcrQ
    apply hA_no_self w₁ h1 w₂ h2 hne
    refine (memberCrossesMember_iff D w₁ w₂).mpr ⟨v, (hA_adj w₂ h2).2.symm,
      (memberCrossesEdge_iff D w₁ _).mpr ⟨u, (hA_adj w₁ h1).1.symm, ?_,
        segPt (D.vertex u) (D.vertex w₁) s, ?_, ?_⟩⟩
    · intro hm
      have hw₁C := ((mem_vcTypeClass_iff G C {u, v} w₁).mp (hA_sub w₁ h1).1).1
      rcases Sym2.eq_iff.mp hm with ⟨rfl, _⟩ | ⟨h1', _⟩
      · exact hne rfl
      · exact hw₁C (h1' ▸ ((mem_vcType_iff G C w₂ v).mp (by
          rw [((mem_vcTypeClass_iff G C {u, v} w₂).mp (hA_sub w₂ h2).1).2]; simp)).1)
    · rw [D.route_symm (hA_adj w₁ h1).1, routeInterior_reverse]
      exact (mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf w₁ h1 _) _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, rfl⟩)
    · rw [D.route_symm (hA_adj w₂ h2).2, routeInterior_reverse]
      exact (mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf w₂ h2 _) _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, hst.symm⟩)
  -- 2. Enumerate `A` in strictly decreasing order of `triAlpha` (hence increasing triangle size).
  set m := A.card
  let e0 : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i => -triAlpha (Q (D.vertex (e0 i).1)))
  let w : Fin m → V := fun i => (e0 (σ i)).1
  have hw_mem : ∀ i, w i ∈ A := fun i => (e0 (σ i)).2
  have hw_inj : Function.Injective w := fun i j h => σ.injective (e0.injective (Subtype.ext h))
  have hw_ord : ∀ {i j : Fin m}, i < j →
      triAlpha (Q (D.vertex (w j))) < triAlpha (Q (D.vertex (w i))) ∧
      triBeta (Q (D.vertex (w j))) < triBeta (Q (D.vertex (w i))) := by
    intro i j hij
    have hle : -triAlpha (Q (D.vertex (w i))) ≤ -triAlpha (Q (D.vertex (w j))) :=
      Tuple.monotone_sort (fun k => -triAlpha (Q (D.vertex (e0 k).1))) hij.le
    have hne : w i ≠ w j := hw_inj.ne hij.ne
    have hα : triAlpha (Q (D.vertex (w j))) < triAlpha (Q (D.vertex (w i))) :=
      lt_of_le_of_ne (by linarith) (fun he => hne (halpha_inj _ (hw_mem i) _ (hw_mem j) he.symm))
    exact ⟨hα, hnest _ (hw_mem i) _ (hw_mem j) hα⟩
  have htri_mono : ∀ {i j : Fin m}, i ≤ j → ∀ z,
      InUpperTri (Q (D.vertex (w i))) z → InUpperTri (Q (D.vertex (w j))) z := by
    intro i j hij z hz
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hz
    · rw [inUpperTri_iff_alpha_beta (hA_sub _ (hw_mem i)).2.2] at hz
      rw [inUpperTri_iff_alpha_beta (hA_sub _ (hw_mem j)).2.2]
      obtain ⟨hα, hβ⟩ := hw_ord hlt
      exact ⟨hz.1, hα.trans hz.2.1, hβ.trans hz.2.2⟩
  -- Point on open leg `(-1, Q(w i))` or `(1, Q(w i))` lies strictly inside `InUpperTri (Q (w j))`
  -- for `i < j`, and outside `InUpperTri (Q (w k))` for `k < i`.
  have hleg_in_gt : ∀ {i j : Fin m}, i < j → ∀ {z : ℂ},
      (OnOpenSeg (-1 : ℂ) (Q (D.vertex (w i))) z ∨ OnOpenSeg (1 : ℂ) (Q (D.vertex (w i))) z) →
      InUpperTri (Q (D.vertex (w j))) z := by
    intro i j hij z hz
    have hyi := (hA_sub _ (hw_mem i)).2.2
    obtain ⟨hα, hβ⟩ := hw_ord hij
    rw [inUpperTri_iff_alpha_beta (hA_sub _ (hw_mem j)).2.2]
    rcases hz with hz | hz
    · obtain ⟨r, hr, rfl⟩ := (onOpenSeg_iff _ _ _).mp hz
      have hzim : (segPt (-1 : ℂ) (Q (D.vertex (w i))) r).im = r * (Q (D.vertex (w i))).im := by
        rw [segPt_im]; simp
      have hzpos : 0 < (segPt (-1 : ℂ) (Q (D.vertex (w i))) r).im := by
        rw [hzim]; exact mul_pos hr.1 hyi
      have hαeq : triAlpha (segPt (-1 : ℂ) (Q (D.vertex (w i))) r) =
          triAlpha (Q (D.vertex (w i))) := by
        rw [triAlpha_eq, triAlpha_eq, segPt_re, hzim]
        simp only [Complex.neg_re, Complex.one_re]; field_simp [hr.1.ne', hyi.ne']; ring
      have hβgt : triBeta (Q (D.vertex (w i))) <
          triBeta (segPt (-1 : ℂ) (Q (D.vertex (w i))) r) := by
        have hsum1 := triAlpha_add_triBeta hyi.ne'
        have hsum2 := triAlpha_add_triBeta hzpos.ne'
        have hdiv : 2 / (Q (D.vertex (w i))).im <
            2 / (segPt (-1 : ℂ) (Q (D.vertex (w i))) r).im := by
          rw [hzim, div_lt_div_iff₀ hyi (mul_pos hr.1 hyi)]; nlinarith [hr.2]
        linarith
      exact ⟨hzpos, hαeq ▸ hα, hβ.trans hβgt⟩
    · obtain ⟨r, hr, rfl⟩ := (onOpenSeg_iff _ _ _).mp hz
      have hzim : (segPt (1 : ℂ) (Q (D.vertex (w i))) r).im = r * (Q (D.vertex (w i))).im := by
        rw [segPt_im]; simp
      have hzpos : 0 < (segPt (1 : ℂ) (Q (D.vertex (w i))) r).im := by
        rw [hzim]; exact mul_pos hr.1 hyi
      have hβeq : triBeta (segPt (1 : ℂ) (Q (D.vertex (w i))) r) =
          triBeta (Q (D.vertex (w i))) := by
        rw [triBeta_eq, triBeta_eq, segPt_re, hzim]
        simp only [Complex.one_re]; field_simp [hr.1.ne', hyi.ne']; ring
      have hαgt : triAlpha (Q (D.vertex (w i))) <
          triAlpha (segPt (1 : ℂ) (Q (D.vertex (w i))) r) := by
        have hsum1 := triAlpha_add_triBeta hyi.ne'
        have hsum2 := triAlpha_add_triBeta hzpos.ne'
        have hdiv : 2 / (Q (D.vertex (w i))).im <
            2 / (segPt (1 : ℂ) (Q (D.vertex (w i))) r).im := by
          rw [hzim, div_lt_div_iff₀ hyi (mul_pos hr.1 hyi)]; nlinarith [hr.2]
        linarith
      exact ⟨hzpos, hα.trans hαgt, hβeq ▸ hβ⟩
  have hleg_out_lt : ∀ {k i : Fin m}, k < i → ∀ {z : ℂ},
      (OnOpenSeg (-1 : ℂ) (Q (D.vertex (w i))) z ∨ OnOpenSeg (1 : ℂ) (Q (D.vertex (w i))) z) →
      ¬ InUpperTri (Q (D.vertex (w k))) z := by
    intro k i hki z hz hin
    have hyi := (hA_sub _ (hw_mem i)).2.2
    obtain ⟨hα, hβ⟩ := hw_ord hki
    rw [inUpperTri_iff_alpha_beta (hA_sub _ (hw_mem k)).2.2] at hin
    rcases hz with hz | hz
    · obtain ⟨r, hr, rfl⟩ := (onOpenSeg_iff _ _ _).mp hz
      have hzim : (segPt (-1 : ℂ) (Q (D.vertex (w i))) r).im = r * (Q (D.vertex (w i))).im := by
        rw [segPt_im]; simp
      have hαeq : triAlpha (segPt (-1 : ℂ) (Q (D.vertex (w i))) r) =
          triAlpha (Q (D.vertex (w i))) := by
        rw [triAlpha_eq, triAlpha_eq, segPt_re, hzim]
        simp only [Complex.neg_re, Complex.one_re]; field_simp [hr.1.ne', hyi.ne']; ring
      linarith [hin.2.1]
    · obtain ⟨r, hr, rfl⟩ := (onOpenSeg_iff _ _ _).mp hz
      have hzim : (segPt (1 : ℂ) (Q (D.vertex (w i))) r).im = r * (Q (D.vertex (w i))).im := by
        rw [segPt_im]; simp
      have hβeq : triBeta (segPt (1 : ℂ) (Q (D.vertex (w i))) r) =
          triBeta (Q (D.vertex (w i))) := by
        rw [triBeta_eq, triBeta_eq, segPt_re, hzim]
        simp only [Complex.one_re]; field_simp [hr.1.ne', hyi.ne']; ring
      linarith [hin.2.2]
  -- 3. Layer index `L(c) = |{j : Fin m | ¬ InUpperTri (Q (w j)) (Q c)}|` for `c ∈ C \ {u, v}`.
  let L : V → ℕ := fun c => (Finset.univ.filter fun j : Fin m =>
    ¬ InUpperTri (Q (D.vertex (w j))) (Q (D.vertex c))).card
  have hL_in_iff : ∀ (c : V) (j : Fin m),
      InUpperTri (Q (D.vertex (w j))) (Q (D.vertex c)) ↔ L c ≤ j.val := by
    intro c j
    by_cases hin : InUpperTri (Q (D.vertex (w j))) (Q (D.vertex c))
    · simp only [hin, true_iff]
      have hsub : (Finset.univ.filter fun k : Fin m =>
          ¬ InUpperTri (Q (D.vertex (w k))) (Q (D.vertex c))) ⊆
          Finset.univ.filter fun k : Fin m => k.val < j.val := fun k hk => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        exact (Finset.mem_filter.mp hk).2 (htri_mono (show j ≤ k from hge) _ hin)
      have hcard_lt : (Finset.univ.filter fun k : Fin m => k.val < j.val).card = j.val := by
        rw [show (Finset.univ.filter fun k : Fin m => k.val < j.val) =
          (Finset.range j.val).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2)
            j.isLt⟩) by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨k.val, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => by rw [← h]; exact ha⟩]
        rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      exact (Finset.card_le_card hsub).trans hcard_lt.le
    · simp only [hin, false_iff, not_le]
      have hsub : (Finset.univ.filter fun k : Fin m => k.val ≤ j.val) ⊆
          Finset.univ.filter fun k : Fin m =>
            ¬ InUpperTri (Q (D.vertex (w k))) (Q (D.vertex c)) := fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hk_in =>
          hin (htri_mono (Finset.mem_filter.mp hk).2 _ hk_in)⟩
      have hcard_le : (Finset.univ.filter fun k : Fin m => k.val ≤ j.val).card = j.val + 1 := by
        rw [show (Finset.univ.filter fun k : Fin m => k.val ≤ j.val) =
          (Finset.range (j.val + 1)).attach.image (fun x => ⟨x.1, by
            have := Finset.mem_range.mp x.2; have := j.isLt; omega⟩) by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨k.val, by omega, Fin.ext rfl⟩,
            fun ⟨a, ha, h⟩ => by rw [← h]; dsimp only; omega⟩]
        rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hcard_sub := Finset.card_le_card hsub
      rw [hcard_le] at hcard_sub
      exact hcard_sub
  -- Helper: if a bend-free edge `(c, y)` (`c ∈ C \ {u, v}`) has `a, b` on `[Q c, Q y]` with
  -- `a ∈ InUpperTri (Q (w k))`, `b ∉ InUpperTri (Q (w k))`, and no point of `(a, b]` on `(-1, 1)`,
  -- then `(c, y)` crosses `w k` at a right angle.
  have hexit_crosses : ∀ {c y : V} (hcy : G.Adj c y), (D.route hcy).bends = 0 →
      c ∈ C → c ≠ u → c ≠ v →
      ∀ {k : Fin m} {sa sb : ℝ} (hsa : sa ∈ Set.Icc (0 : ℝ) 1) (hsb : sb ∈ Set.Icc (0 : ℝ) 1),
      InUpperTri (Q (D.vertex (w k))) (segPt (Q (D.vertex c)) (Q (D.vertex y)) sa) →
      ¬ InUpperTri (Q (D.vertex (w k))) (segPt (Q (D.vertex c)) (Q (D.vertex y)) sb) →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        let q := segPt (segPt (Q (D.vertex c)) (Q (D.vertex y)) sa)
          (segPt (Q (D.vertex c)) (Q (D.vertex y)) sb) t
        ¬ (q.im = 0 ∧ -1 ≤ q.re ∧ q.re ≤ 1)) →
      SegRightAngleCrosses (D.vertex c) (D.vertex y) (D.vertex u) (D.vertex (w k)) ∨
      SegRightAngleCrosses (D.vertex c) (D.vertex y) (D.vertex v) (D.vertex (w k)) := by
    intro c y hcy hbcy hcC hcu hcv k sa sb hsa hsb hin hout hnobase
    have hnot_w : c ≠ w k := fun h => ((mem_vcTypeClass_iff G C {u, v} (w k)).mp
      (hA_sub _ (hw_mem k)).1).1 (h ▸ hcC)
    obtain ⟨t, ht, hcase⟩ := tri_exit_boundary (hA_sub _ (hw_mem k)).2.2 hin hout
    have hsub_eq : segPt (segPt (Q (D.vertex c)) (Q (D.vertex y)) sa)
        (segPt (Q (D.vertex c)) (Q (D.vertex y)) sb) t =
        segPt (Q (D.vertex c)) (Q (D.vertex y)) ((1 - t) * sa + t * sb) := by
      simp only [segPt_eq, Complex.real_smul]; push_cast; ring
    set τ := (1 - t) * sa + t * sb
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht.1, ht.2, hsa.1, hsb.1],
      by nlinarith [ht.1, ht.2, hsa.2, hsb.2]⟩
    have hq_not_w : segPt (Q (D.vertex c)) (Q (D.vertex y)) τ ≠ Q (D.vertex (w k)) := by
      intro hqw
      by_cases hτ0 : τ = 0
      · rw [hτ0, segPt_zero] at hqw; exact hnot_w (D.vertex_injective (hQ_inj hqw))
      · by_cases hτ1 : τ = 1
        · rw [hτ1, segPt_one] at hqw
          have hyw : y = w k := D.vertex_injective (hQ_inj hqw)
          subst hyw
          have hc_uv := (adj_iff_mem_of_mem_vcTypeClass hC (hA_sub _ (hw_mem k)).1 c).mp hcy.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_uv
          exact hc_uv.elim hcu hcv
        · have hτ_oo : τ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hτ_Icc.1 (Ne.symm hτ0), lt_of_le_of_ne hτ_Icc.2 hτ1⟩
          have hon : OnOpenSeg (D.vertex c) (D.vertex y) (D.vertex (w k)) :=
            (hQ_open _ _ _).mpr ((onOpenSeg_iff _ _ _).mpr ⟨τ, hτ_oo, hqw⟩)
          exact D.vertex_notMem_interior hcy (w k)
            ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hcy hbcy _).mpr hon)
    have hτ_oo_of_leg : (OnOpenSeg (-1 : ℂ) (Q (D.vertex (w k)))
          (segPt (Q (D.vertex c)) (Q (D.vertex y)) τ) ∨
        OnOpenSeg (1 : ℂ) (Q (D.vertex (w k)))
          (segPt (Q (D.vertex c)) (Q (D.vertex y)) τ)) → τ ∈ Set.Ioo (0 : ℝ) 1 := by
      intro hleg
      have hnot_vert : ∀ z : V,
          ¬ (OnOpenSeg (-1 : ℂ) (Q (D.vertex (w k))) (Q (D.vertex z)) ∨
             OnOpenSeg (1 : ℂ) (Q (D.vertex (w k))) (Q (D.vertex z))) := by
        rintro z (h1 | h1)
        · rw [← hQ_u, ← hQ_open] at h1
          exact D.vertex_notMem_interior (hA_adj _ (hw_mem k)).1 z
            ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem k) _) _).mpr h1)
        · rw [← hQ_v, ← hQ_open] at h1
          exact D.vertex_notMem_interior (hA_adj _ (hw_mem k)).2 z
            ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem k) _) _).mpr h1)
      have h0 : τ ≠ 0 := fun h => hnot_vert c (by rwa [h, segPt_zero] at hleg)
      have h1 : τ ≠ 1 := fun h => hnot_vert y (by rwa [h, segPt_one] at hleg)
      exact ⟨lt_of_le_of_ne hτ_Icc.1 (Ne.symm h0), lt_of_le_of_ne hτ_Icc.2 h1⟩
    rcases hcase with hbase | hwk | hleft | hright
    · exact (hnobase t ht hbase).elim
    · exact (hq_not_w (hsub_eq.symm.trans hwk)).elim
    · rw [hsub_eq] at hleft
      have hτ_oo := hτ_oo_of_leg (Or.inl hleft)
      obtain ⟨r, hr, hrq⟩ := (onOpenSeg_iff _ _ _).mp hleft
      have hne_e : s(c, y) ≠ s(u, w k) := by
        intro hm; rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hcu h1
        · exact hnot_w h1
      left
      exact segRightAngleCrosses_of_bends_zero hD hcy (hA_adj _ (hw_mem k)).1 hne_e hbcy
        (hA_bf _ (hw_mem k) _)
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hcy hbcy _).mpr
          ((onOpenSeg_iff _ _ _).mpr ⟨τ, hτ_oo, rfl⟩))
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem k) _) _).mpr
          ((onOpenSeg_iff _ _ _).mpr ⟨r, hr, hQ_inj (by rw [hQ_seg, hQ_u, hrq, ← hQ_seg])⟩))
    · rw [hsub_eq] at hright
      have hτ_oo := hτ_oo_of_leg (Or.inr hright)
      obtain ⟨r, hr, hrq⟩ := (onOpenSeg_iff _ _ _).mp hright
      have hne_e : s(c, y) ≠ s(v, w k) := by
        intro hm; rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hcv h1
        · exact hnot_w h1
      right
      exact segRightAngleCrosses_of_bends_zero hD hcy (hA_adj _ (hw_mem k)).2 hne_e hbcy
        (hA_bf _ (hw_mem k) _)
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hcy hbcy _).mpr
          ((onOpenSeg_iff _ _ _).mpr ⟨τ, hτ_oo, rfl⟩))
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem k) _) _).mpr
          ((onOpenSeg_iff _ _ _).mpr ⟨r, hr, hQ_inj (by rw [hQ_seg, hQ_v, hrq, ← hQ_seg])⟩))
  -- 4. Every index `i : Fin m` is either extreme (`i < 2` or `m ≤ i + 2`), crossed by `u`/`v`
  -- (at most 2 total via Thales), or lies in `[L c - 2, L c + 1]` for some `c ∈ C \ {u, v}` with
  -- `0 < (Q c).im`.
  let UCross : Finset (Fin m) := Finset.univ.filter fun i =>
    ∃ (y : V) (huy : G.Adj u y), (D.route huy).bends = 0 ∧
      s(u, y) ≠ s(v, w i) ∧
      ∃ z, z ∈ routeInterior (D.route huy) ∧ z ∈ routeInterior (D.route (hA_adj _ (hw_mem i)).2)
  let VCross : Finset (Fin m) := Finset.univ.filter fun i =>
    ∃ (y : V) (hvy : G.Adj v y), (D.route hvy).bends = 0 ∧
      s(v, y) ≠ s(u, w i) ∧
      ∃ z, z ∈ routeInterior (D.route hvy) ∧ z ∈ routeInterior (D.route (hA_adj _ (hw_mem i)).1)
  have hUCross_le : UCross.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    by_contra hij
    obtain ⟨y₁, huy₁, hb₁, hne₁, z₁, hz1a, hz1b⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y₂, huy₂, hb₂, hne₂, z₂, hz2a, hz2b⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨s₁, hs₁, hzs₁⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D huy₁ hb₁ _).mp hz1a)
    obtain ⟨t₁, ht₁, hzt₁⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem i) _) _).mp hz1b)
    obtain ⟨s₂, hs₂, hzs₂⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D huy₂ hb₂ _).mp hz2a)
    obtain ⟨t₂, ht₂, hzt₂⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem j) _) _).mp hz2b)
    have him1 : 0 < (Q (segPt (D.vertex u) (D.vertex y₁) s₁)).im := by
      rw [hzs₁, ← hzt₁, hQ_seg, segPt_im, hQ_v]; simp only [Complex.one_im, zero_add, sub_zero]
      exact mul_pos ht₁.1 (hA_sub _ (hw_mem i)).2.2
    have him2 : 0 < (Q (segPt (D.vertex u) (D.vertex y₂) s₂)).im := by
      rw [hzs₂, ← hzt₂, hQ_seg, segPt_im, hQ_v]; simp only [Complex.one_im, zero_add, sub_zero]
      exact mul_pos ht₂.1 (hA_sub _ (hw_mem j)).2.2
    exact polyline_thales_no_two_same_side hD huv huy₁ (hA_adj _ (hw_mem i)).2
      huy₂ (hA_adj _ (hw_mem j)).2 hb₁ (hA_bf _ (hw_mem i) _) hb₂ (hA_bf _ (hw_mem j) _)
      hne₁ hne₂ (Or.inr (hw_inj.ne hij)) hs₁ ht₁ hs₂ ht₂ (hzs₁.trans hzt₁.symm)
      (hzs₂.trans hzt₂.symm) (hQ_same_side _ _ (mul_pos him1 him2))
  have hVCross_le : VCross.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    by_contra hij
    obtain ⟨y₁, hvy₁, hb₁, hne₁, z₁, hz1a, hz1b⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y₂, hvy₂, hb₂, hne₂, z₂, hz2a, hz2b⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨t₁, ht₁, hzt₁⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvy₁ hb₁ _).mp hz1a)
    obtain ⟨s₁, hs₁, hzs₁⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem i) _) _).mp hz1b)
    obtain ⟨t₂, ht₂, hzt₂⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvy₂ hb₂ _).mp hz2a)
    obtain ⟨s₂, hs₂, hzs₂⟩ := (onOpenSeg_iff _ _ _).mp
      ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem j) _) _).mp hz2b)
    have him1 : 0 < (Q (segPt (D.vertex u) (D.vertex (w i)) s₁)).im := by
      rw [hQ_seg, segPt_im, hQ_u]; simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add,
        sub_zero]; exact mul_pos hs₁.1 (hA_sub _ (hw_mem i)).2.2
    have him2 : 0 < (Q (segPt (D.vertex u) (D.vertex (w j)) s₂)).im := by
      rw [hQ_seg, segPt_im, hQ_u]; simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add,
        sub_zero]; exact mul_pos hs₂.1 (hA_sub _ (hw_mem j)).2.2
    exact polyline_thales_no_two_same_side hD huv (hA_adj _ (hw_mem i)).1 hvy₁
      (hA_adj _ (hw_mem j)).1 hvy₂ (hA_bf _ (hw_mem i) _) hb₁ (hA_bf _ (hw_mem j) _) hb₂
      hne₁.symm hne₂.symm (Or.inl (hw_inj.ne hij)) hs₁ ht₁ hs₂ ht₂ (hzs₁.trans hzt₁.symm)
      (hzs₂.trans hzt₂.symm) (hQ_same_side _ _ (mul_pos him1 him2))
  let ExtIdx : Finset (Fin m) := Finset.univ.filter fun i => i.val < 2 ∨ m ≤ i.val + 2
  have hExt_le : ExtIdx.card ≤ 4 := by
    let E1 : Finset (Fin m) := Finset.univ.filter fun i => i.val < 2
    let E2 : Finset (Fin m) := Finset.univ.filter fun i => m ≤ i.val + 2
    have hE1 : E1.card ≤ 2 := by
      have : E1.image Fin.val ⊆ Finset.range 2 := fun n hn => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      rw [← Finset.card_image_of_injective E1 Fin.val_injective]
      exact (Finset.card_le_card this).trans (by simp)
    have hE2 : E2.card ≤ 2 := by
      have : (E2.image fun i => m - 1 - i.val) ⊆ Finset.range 2 := fun n hn => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun i : Fin m => m - 1 - i.val) E2 := fun i _ j _ h => by
        dsimp only at h
        have := i.isLt; have := j.isLt
        exact Fin.ext (by omega)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card this).trans (by simp)
    have hsub : ExtIdx ⊆ E1 ∪ E2 := fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)).trans (by omega)
  let Cpos : Finset V := ((C.erase u).erase v).filter fun c => 0 < (Q (D.vertex c)).im
  let near : V → Finset (Fin m) := fun c => Finset.univ.filter fun i =>
    L c ≤ i.val + 2 ∧ i.val ≤ L c + 1
  have hnear_le : ∀ c, (near c).card ≤ 4 := fun c => by
    let img : Finset ℕ := (near c).image fun i => i.val + 2 - L c
    have hinj : Set.InjOn (fun i : Fin m => i.val + 2 - L c) (near c) := fun i hi j hj h => by
      dsimp only at h
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact Fin.ext (by omega)
    have hsub : img ⊆ Finset.range 4 := fun n hn => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcover : (Finset.univ : Finset (Fin m)) ⊆
      ExtIdx ∪ UCross ∪ VCross ∪ Cpos.biUnion near := by
    intro i _
    by_cases hExt : i ∈ ExtIdx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hExt))
    have hi_mid : 2 ≤ i.val ∧ i.val + 2 < m := by
      simp only [ExtIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
        not_le] at hExt; omega
    obtain ⟨x, y, hxy, hbxy, hmce⟩ := hA_str (w i) (hw_mem i)
    obtain ⟨c_nbr, hwc, hne_e, z, hzw, hze⟩ := (memberCrossesEdge_iff D (w i) hxy).mp hmce
    have hc_uv : c_nbr = u ∨ c_nbr = v := by
      simpa using (adj_iff_mem_of_mem_vcTypeClass hC (hA_sub _ (hw_mem i)).1 c_nbr).mp hwc
    have hbf_rev : (D.route hxy.symm).bends = 0 := by
      rw [D.route_symm hxy]; simpa [Route.reverse] using hbxy
    have hz_rev : z ∈ routeInterior (D.route hxy.symm) := by
      rw [D.route_symm hxy, routeInterior_reverse]; exact hze
    -- Handle edges incident to `u` or `v` via `UCross` / `VCross`.
    have huv_case : ∀ (a b : V) (hab : G.Adj a b), (D.route hab).bends = 0 →
        s(w i, c_nbr) ≠ s(a, b) → z ∈ routeInterior (D.route hab) →
        (a = u ∨ a = v) → i ∈ UCross ∨ i ∈ VCross := by
      intro a b hab hbab hne' hza ha
      rcases ha with rfl | rfl
      · rcases hc_uv with rfl | rfl
        · exfalso
          have hbw := hA_bf _ (hw_mem i) (hA_adj _ (hw_mem i)).1
          have hne_wb : w i ≠ b := fun h => hne' (by rw [h, Sym2.eq_swap])
          rw [D.route_symm (hA_adj _ (hw_mem i)).1, routeInterior_reverse] at hzw
          exact not_cross_shared_of_bends_zero hD (hA_adj _ (hw_mem i)).1 hab hne_wb hbw hbab
            hzw hza
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab, hbab,
            fun hm => hne' (by rw [Sym2.eq_swap]; exact hm.symm), z, hza, ?_⟩
          rw [D.route_symm (hA_adj _ (hw_mem i)).2, routeInterior_reverse] at hzw; exact hzw
      · rcases hc_uv with rfl | rfl
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab, hbab,
            fun hm => hne' (by rw [Sym2.eq_swap]; exact hm.symm), z, hza, ?_⟩
          rw [D.route_symm (hA_adj _ (hw_mem i)).1, routeInterior_reverse] at hzw; exact hzw
        · exfalso
          have hbw := hA_bf _ (hw_mem i) (hA_adj _ (hw_mem i)).2
          have hne_wb : w i ≠ b := fun h => hne' (by rw [h, Sym2.eq_swap])
          rw [D.route_symm (hA_adj _ (hw_mem i)).2, routeInterior_reverse] at hzw
          exact not_cross_shared_of_bends_zero hD (hA_adj _ (hw_mem i)).2 hab hne_wb hbw hbab
            hzw hza
    by_cases hxu : x = u ∨ x = v
    · rcases huv_case x y hxy hbxy hne_e hze hxu with hU | hV
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hU))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hV)
    by_cases hyu : y = u ∨ y = v
    · rcases huv_case y x hxy.symm hbf_rev (fun hm => hne_e (hm.trans Sym2.eq_swap)) hz_rev hyu with
        hU | hV
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hU))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hV)
    -- Neither endpoint of `s(x, y)` is `u` or `v`; pick the endpoint `c ∈ C \ {u, v}`!
    have hpick : ∃ (c d : V) (hcd : G.Adj c d), (D.route hcd).bends = 0 ∧
        c ∈ C ∧ c ≠ u ∧ c ≠ v ∧ s(w i, c_nbr) ≠ s(c, d) ∧ z ∈ routeInterior (D.route hcd) := by
      rcases hC hxy with hxC | hyC
      · exact ⟨x, y, hxy, hbxy, hxC, fun h => hxu (Or.inl h), fun h => hxu (Or.inr h), hne_e, hze⟩
      · exact ⟨y, x, hxy.symm, hbf_rev, hyC, fun h => hyu (Or.inl h), fun h => hyu (Or.inr h),
          fun hm => hne_e (hm.trans Sym2.eq_swap), hz_rev⟩
    obtain ⟨c, d, hcd, hbcd, hcC, hcu, hcv, hne_cd, hzc⟩ := hpick
    have hz_leg : OnOpenSeg (-1 : ℂ) (Q (D.vertex (w i))) (Q z) ∨
        OnOpenSeg (1 : ℂ) (Q (D.vertex (w i))) (Q z) := by
      rcases hc_uv with rfl | rfl
      · left; rw [← hQ_u, ← hQ_open]
        rw [D.route_symm (hA_adj _ (hw_mem i)).1, routeInterior_reverse] at hzw
        exact (mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem i) _) _).mp hzw
      · right; rw [← hQ_v, ← hQ_open]
        rw [D.route_symm (hA_adj _ (hw_mem i)).2, routeInterior_reverse] at hzw
        exact (mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ (hA_bf _ (hw_mem i) _) _).mp hzw
    have hcross_i : SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex u) (D.vertex (w i)) ∨
        SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex v) (D.vertex (w i)) := by
      rcases hc_uv with rfl | rfl
      · left
        rw [D.route_symm (hA_adj _ (hw_mem i)).1, routeInterior_reverse] at hzw
        exact segRightAngleCrosses_of_bends_zero hD hcd (hA_adj _ (hw_mem i)).1
          (fun hm => hne_cd (Sym2.eq_swap.trans hm.symm)) hbcd (hA_bf _ (hw_mem i) _) hzc hzw
      · right
        rw [D.route_symm (hA_adj _ (hw_mem i)).2, routeInterior_reverse] at hzw
        exact segRightAngleCrosses_of_bends_zero hD hcd (hA_adj _ (hw_mem i)).2
          (fun hm => hne_cd (Sym2.eq_swap.trans hm.symm)) hbcd (hA_bf _ (hw_mem i) _) hzc hzw
    obtain ⟨sz, hsz, hQz⟩ := (onOpenSeg_iff _ _ _).mp
      ((hQ_open _ _ _).mp ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hcd hbcd _).mp hzc))
    -- Because `(c, d)` can cross at most `2` members of `A`, prove `i ∈ near c` and `c ∈ Cpos`!
    have hno3 : ∀ (k₁ k₂ : Fin m), k₁ ≠ i → k₂ ≠ i → k₁ ≠ k₂ →
        (SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex u) (D.vertex (w k₁)) ∨
         SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex v) (D.vertex (w k₁))) →
        (SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex u) (D.vertex (w k₂)) ∨
         SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex v) (D.vertex (w k₂))) →
        False := by
      intro k₁ k₂ h1i h2i h12 hcr1 hcr2
      have hcard2 : (A.filter fun a =>
          SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex u) (D.vertex a) ∨
          SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex v) (D.vertex a)).card ≤ 2 := by
        convert card_seg_crossed_type2_le_two hD A
          (fun a ha => ⟨(hA_adj a ha).1, (hA_adj a ha).2, (hA_sub a ha).2.1⟩)
          (D.vertex_injective.ne hcd.ne)
      have hsub3 : ({w i, w k₁, w k₂} : Finset V) ⊆ A.filter fun a =>
          SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex u) (D.vertex a) ∨
          SegRightAngleCrosses (D.vertex c) (D.vertex d) (D.vertex v) (D.vertex a) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw_mem i, hcross_i⟩
        · exact Finset.mem_filter.mpr ⟨hw_mem k₁, hcr1⟩
        · exact Finset.mem_filter.mpr ⟨hw_mem k₂, hcr2⟩
      have h3 : ({w i, w k₁, w k₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw_inj.ne h12]
        · simp [hw_inj.ne h1i.symm, hw_inj.ne h2i.symm]
      have hle := Finset.card_le_card hsub3
      omega
    have hQz_im : 0 < (Q z).im := by
      rcases hz_leg with h | h <;>
      · obtain ⟨r, hr, hrq⟩ := (onOpenSeg_iff _ _ _).mp h
        rw [← hrq, segPt_im]; simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add,
          sub_zero]; exact mul_pos hr.1 (hA_sub _ (hw_mem i)).2.2
    have hi_near : L c ≤ i.val + 2 ∧ i.val ≤ L c + 1 := by
      constructor
      · by_contra hgt; push Not at hgt
        -- `i + 2 < L c`: both `i + 1` and `i + 2` exclude `c`, while `Q z` is inside both!
        let j₁ : Fin m := ⟨i.val + 1, by omega⟩
        let j₂ : Fin m := ⟨i.val + 2, by omega⟩
        have hc_out1 : ¬ InUpperTri (Q (D.vertex (w j₁))) (Q (D.vertex c)) := by
          rw [hL_in_iff]; simp [j₁]; omega
        have hc_out2 : ¬ InUpperTri (Q (D.vertex (w j₂))) (Q (D.vertex c)) := by
          rw [hL_in_iff]; simp [j₂]; omega
        -- Check whether segment `(Q z, Q c]` hits `[-1, 1]` on `im = 0`.
        by_cases hbase : ∃ t ∈ Set.Ioc (0 : ℝ) 1,
            let q := segPt (Q z) (Q (D.vertex c)) t
            q.im = 0 ∧ -1 ≤ q.re ∧ q.re ≤ 1
        · obtain ⟨tb, htb, hqim, hql, hqr⟩ := hbase
          have hqne1 : (segPt (Q z) (Q (D.vertex c)) tb).re ≠ -1 ∧
              (segPt (Q z) (Q (D.vertex c)) tb).re ≠ 1 := by
            have hq_ne_uv : ∀ {a : V}, a = u ∨ a = v →
                segPt (Q z) (Q (D.vertex c)) tb ≠ Q (D.vertex a) := by
              intro a ha heq
              have hsub_pt : segPt (Q z) (Q (D.vertex c)) tb =
                  segPt (Q (D.vertex c)) (Q (D.vertex d)) ((1 - tb) * sz) := by
                rw [← hQz]; simp only [segPt_eq, Complex.real_smul]; push_cast; ring
              rw [hsub_pt] at heq
              by_cases htb1 : tb = 1
              · rw [htb1] at heq; simp only [sub_self, zero_mul, segPt_zero] at heq
                have := D.vertex_injective (hQ_inj heq); rcases ha with rfl | rfl <;> contradiction
              · have hτ : (1 - tb) * sz ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨mul_pos (by linarith [lt_of_le_of_ne htb.2 htb1]) hsz.1,
                   by nlinarith [htb.1, htb.2, hsz.1, hsz.2]⟩
                have hon : OnOpenSeg (D.vertex c) (D.vertex d) (D.vertex a) :=
                  (hQ_open _ _ _).mpr ((onOpenSeg_iff _ _ _).mpr ⟨_, hτ, heq⟩)
                exact D.vertex_notMem_interior hcd a
                  ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hcd hbcd _).mpr hon)
            constructor <;> intro hr
            · exact hq_ne_uv (Or.inl rfl) (Complex.ext (by rw [hr, hQ_u]; simp)
                (by rw [hqim, hQ_u]; simp))
            · exact hq_ne_uv (Or.inr rfl) (Complex.ext (by rw [hr, hQ_v]; simp)
                (by rw [hqim, hQ_v]; simp))
          have hql_lt : -1 < (segPt (Q z) (Q (D.vertex c)) tb).re :=
            lt_of_le_of_ne hql hqne1.1.symm
          have hqr_lt : (segPt (Q z) (Q (D.vertex c)) tb).re < 1 :=
            lt_of_le_of_ne hqr hqne1.2
          -- Just before `tb`, `p' = segPt (Q z) (Q c) (tb - ε)` lies strictly inside
          -- `InUpperTri (w 0)`!
          let k₁ : Fin m := ⟨i.val - 2, by omega⟩
          let k₂ : Fin m := ⟨i.val - 1, by omega⟩
          have hk0_lt1 : (⟨0, by omega⟩ : Fin m) ≤ k₁ := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
          have hk0_lt2 : (⟨0, by omega⟩ : Fin m) ≤ k₂ := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
          have hq_in_near : ∃ ε : ℝ, 0 < ε ∧ ε < tb ∧
              InUpperTri (Q (D.vertex (w ⟨0, by omega⟩)))
                (segPt (Q z) (Q (D.vertex c)) (tb - ε)) := by
            set w0 := Q (D.vertex (w ⟨0, by omega⟩))
            have hy0 : 0 < w0.im := (hA_sub _ (hw_mem ⟨0, by omega⟩)).2.2
            set qb := segPt (Q z) (Q (D.vertex c)) tb
            set A1 := -cross2 (w0 + 1) (qb + 1)
            set A2 := cross2 (1 - w0) (1 - qb)
            have hA1 : 0 < A1 := by
              simp only [A1, cross2_eq, Complex.add_re, Complex.add_im, Complex.one_re,
                Complex.one_im, add_zero, hqim]; nlinarith
            have hA2 : 0 < A2 := by
              simp only [A2, cross2_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
                Complex.one_im, zero_sub, hqim]; nlinarith
            set B1 := |cross2 (w0 + 1) (Q z - Q (D.vertex c))| + 1
            set B2 := |cross2 (1 - w0) (Q z - Q (D.vertex c))| + 1
            let ε := min (tb / 2) (min (A1 / (2 * B1)) (A2 / (2 * B2)))
            have hε_pos : 0 < ε := by
              refine lt_min (by linarith [htb.1]) (lt_min ?_ ?_)
              · exact div_pos hA1 (by positivity)
              · exact div_pos hA2 (by positivity)
            have hε_lt : ε < tb := (min_le_left _ _).trans_lt (by linarith [htb.1])
            refine ⟨ε, hε_pos, hε_lt, (inUpperTri_iff _ _).mpr ⟨?_, ?_, ?_⟩⟩
            · have hdiff_im : (segPt (Q z) (Q (D.vertex c)) (tb - ε)).im =
                  (ε / tb) * (Q z).im := by
                have hcb : (Q (D.vertex c)).im = -(1 - tb) / tb * (Q z).im := by
                  rw [segPt_im] at hqim; field_simp [htb.1.ne']; linarith
                rw [segPt_im, hcb]; field_simp [htb.1.ne']; ring
              rw [hdiff_im]; exact mul_pos (div_pos hε_pos htb.1) hQz_im
            · have hdiff1 : cross2 (w0 + 1) (segPt (Q z) (Q (D.vertex c)) (tb - ε) + 1) =
                  -A1 + ε * cross2 (w0 + 1) (Q z - Q (D.vertex c)) := by
                simp only [A1, qb, cross2_eq, segPt_re, segPt_im, Complex.add_re, Complex.add_im,
                  Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero]; ring
              rw [hdiff1]
              have hle_b1 : ε ≤ A1 / (2 * B1) := (min_le_right _ _).trans (min_le_left _ _)
              have hB1_pos : 0 < B1 := by positivity
              have habs : ε * cross2 (w0 + 1) (Q z - Q (D.vertex c)) ≤ ε * B1 := by
                have := le_abs_self (cross2 (w0 + 1) (Q z - Q (D.vertex c)))
                nlinarith
              have hmul : ε * B1 ≤ A1 / 2 := by
                have := (le_div_iff₀ (show 0 < 2 * B1 by linarith)).mp hle_b1; linarith
              linarith
            · have hdiff2 : cross2 (1 - w0) (1 - segPt (Q z) (Q (D.vertex c)) (tb - ε)) =
                  A2 - ε * cross2 (1 - w0) (Q z - Q (D.vertex c)) := by
                simp only [A2, qb, cross2_eq, segPt_re, segPt_im, Complex.sub_re, Complex.sub_im,
                  Complex.one_re, Complex.one_im, zero_sub]; ring
              rw [hdiff2]
              have hle_b2 : ε ≤ A2 / (2 * B2) := (min_le_right _ _).trans (min_le_right _ _)
              have hB2_pos : 0 < B2 := by positivity
              have habs : ε * cross2 (1 - w0) (Q z - Q (D.vertex c)) ≤ ε * B2 := by
                have := le_abs_self (cross2 (1 - w0) (Q z - Q (D.vertex c)))
                nlinarith
              have hmul : ε * B2 ≤ A2 / 2 := by
                have := (le_div_iff₀ (show 0 < 2 * B2 by linarith)).mp hle_b2; linarith
              linarith
          obtain ⟨ε, hε0, hεtb, hp'_in⟩ := hq_in_near
          set sp' := (1 - (tb - ε)) * sz
          have hsp'_eq : segPt (Q (D.vertex c)) (Q (D.vertex d)) sp' =
              segPt (Q z) (Q (D.vertex c)) (tb - ε) := by
            rw [← hQz]; simp only [sp', segPt_eq, Complex.real_smul]; push_cast; ring
          have hsp'_Icc : sp' ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by nlinarith [htb.2, hε0, hεtb, hsz.1],
              by nlinarith [htb.1, htb.2, hε0, hεtb, hsz.1, hsz.2]⟩
          have hnobase_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
              let q := segPt (segPt (Q (D.vertex c)) (Q (D.vertex d)) sp')
                (segPt (Q (D.vertex c)) (Q (D.vertex d)) sz) t
              ¬ (q.im = 0 ∧ -1 ≤ q.re ∧ q.re ≤ 1) := by
            intro t ht; dsimp only; rintro ⟨him0, _, _⟩
            rw [segPt_im, hsp'_eq, hQz] at him0
            have hp'_im : 0 < (segPt (Q z) (Q (D.vertex c)) (tb - ε)).im :=
              ((inUpperTri_iff _ _).mp hp'_in).1
            nlinarith [ht.1, ht.2]
          have hcr1 := hexit_crosses hcd hbcd hcC hcu hcv (k := k₁) hsp'_Icc
            ⟨hsz.1.le, hsz.2.le⟩ (hsp'_eq.symm ▸ htri_mono hk0_lt1 _ hp'_in)
            (hQz.symm ▸ hleg_out_lt (show k₁ < i by simp [k₁, Fin.lt_def]; omega) hz_leg)
            (fun t ht h => hnobase_pos t ht h)
          have hcr2 := hexit_crosses hcd hbcd hcC hcu hcv (k := k₂) hsp'_Icc
            ⟨hsz.1.le, hsz.2.le⟩ (hsp'_eq.symm ▸ htri_mono hk0_lt2 _ hp'_in)
            (hQz.symm ▸ hleg_out_lt (show k₂ < i by simp [k₂, Fin.lt_def]; omega) hz_leg)
            (fun t ht h => hnobase_pos t ht h)
          exact hno3 k₁ k₂ (Fin.ne_of_val_ne (by simp [k₁]; omega))
            (Fin.ne_of_val_ne (by simp [k₂]; omega)) (Fin.ne_of_val_ne (by simp [k₁, k₂]; omega))
            hcr1 hcr2
        · -- Segment `(Q z, Q c]` does NOT touch `[-1, 1]`, so it exits BOTH `w (i+1)` and
          -- `w (i+2)`!
          have hcr1 := hexit_crosses hcd hbcd hcC hcu hcv (k := j₁) ⟨hsz.1.le, hsz.2.le⟩
            (Set.left_mem_Icc.mpr zero_le_one)
            (hQz.symm ▸ hleg_in_gt (show i < j₁ by simp [j₁, Fin.lt_def]) hz_leg)
            (by rw [segPt_zero]; exact hc_out1)
            (fun t ht h => hbase ⟨t, ht, by rw [← hQz]; rwa [segPt_zero] at h⟩)
          have hcr2 := hexit_crosses hcd hbcd hcC hcu hcv (k := j₂) ⟨hsz.1.le, hsz.2.le⟩
            (Set.left_mem_Icc.mpr zero_le_one)
            (hQz.symm ▸ hleg_in_gt (show i < j₂ by simp [j₂, Fin.lt_def]) hz_leg)
            (by rw [segPt_zero]; exact hc_out2)
            (fun t ht h => hbase ⟨t, ht, by rw [← hQz]; rwa [segPt_zero] at h⟩)
          exact hno3 j₁ j₂ (Fin.ne_of_val_ne (by simp [j₁])) (Fin.ne_of_val_ne (by simp [j₂]))
            (Fin.ne_of_val_ne (by simp [j₁, j₂])) hcr1 hcr2
      · by_contra hgt; push Not at hgt
        -- `L c + 2 ≤ i`: `Q c` lies inside BOTH `w (i-2)` and `w (i-1)` (so `(Q c).im > 0`!),
        -- while `Q z` lies outside both, and every point on `[Q c, Q z]` has `im > 0`.
        let k₁ : Fin m := ⟨i.val - 2, by omega⟩
        let k₂ : Fin m := ⟨i.val - 1, by omega⟩
        have hc_in1 : InUpperTri (Q (D.vertex (w k₁))) (Q (D.vertex c)) := by
          rw [hL_in_iff]; simp [k₁]; omega
        have hc_in2 : InUpperTri (Q (D.vertex (w k₂))) (Q (D.vertex c)) := by
          rw [hL_in_iff]; simp [k₂]; omega
        have hnobase_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            let q := segPt (segPt (Q (D.vertex c)) (Q (D.vertex d)) 0)
              (segPt (Q (D.vertex c)) (Q (D.vertex d)) sz) t
            ¬ (q.im = 0 ∧ -1 ≤ q.re ∧ q.re ≤ 1) := by
          intro t ht; dsimp only; rintro ⟨him0, _, _⟩
          rw [segPt_im, segPt_zero, hQz] at him0
          nlinarith [ht.1, ht.2, ((inUpperTri_iff _ _).mp hc_in1).1]
        have hcr1 := hexit_crosses hcd hbcd hcC hcu hcv (k := k₁)
          (Set.left_mem_Icc.mpr zero_le_one) ⟨hsz.1.le, hsz.2.le⟩
          (by rw [segPt_zero]; exact hc_in1)
          (hQz.symm ▸ hleg_out_lt (show k₁ < i by simp [k₁, Fin.lt_def]; omega) hz_leg)
          (fun t ht h => hnobase_pos t ht h)
        have hcr2 := hexit_crosses hcd hbcd hcC hcu hcv (k := k₂)
          (Set.left_mem_Icc.mpr zero_le_one) ⟨hsz.1.le, hsz.2.le⟩
          (by rw [segPt_zero]; exact hc_in2)
          (hQz.symm ▸ hleg_out_lt (show k₂ < i by simp [k₂, Fin.lt_def]; omega) hz_leg)
          (fun t ht h => hnobase_pos t ht h)
        exact hno3 k₁ k₂ (Fin.ne_of_val_ne (by simp [k₁]; omega))
          (Fin.ne_of_val_ne (by simp [k₂]; omega)) (Fin.ne_of_val_ne (by simp [k₁, k₂]; omega))
          hcr1 hcr2
    -- Since `i + 2 < m` and `L c ≤ i + 2`, `L c < m`, so `Q c` lies in `InUpperTri (w (m-1))`
    -- and therefore `0 < (Q c).im`!
    have hc_pos : 0 < (Q (D.vertex c)).im := by
      have hLm : L c ≤ m - 1 := by omega
      have hin := (hL_in_iff c ⟨m - 1, by omega⟩).mpr hLm
      exact ((inUpperTri_iff _ _).mp hin).1
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_near⟩⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hcv, Finset.mem_erase.mpr ⟨hcu, hcC⟩⟩, hc_pos⟩
  have hm_le : m ≤ ExtIdx.card + UCross.card + VCross.card + ∑ c ∈ Cpos, (near c).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (ExtIdx ∪ UCross ∪ VCross ∪ Cpos.biUnion near).card := Finset.card_le_card hcover
      _ ≤ (ExtIdx ∪ UCross ∪ VCross).card + (Cpos.biUnion near).card := Finset.card_union_le _ _
      _ ≤ (ExtIdx ∪ UCross).card + VCross.card + (Cpos.biUnion near).card := by
          have := Finset.card_union_le (ExtIdx ∪ UCross) VCross; omega
      _ ≤ ExtIdx.card + UCross.card + VCross.card + (Cpos.biUnion near).card := by
          have := Finset.card_union_le ExtIdx UCross; omega
      _ ≤ ExtIdx.card + UCross.card + VCross.card + ∑ c ∈ Cpos, (near c).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_le : ∑ c ∈ Cpos, (near c).card ≤ 4 * Cpos.card := by
    calc ∑ c ∈ Cpos, (near c).card ≤ ∑ _c ∈ Cpos, 4 := Finset.sum_le_sum fun c _ => hnear_le c
      _ = 4 * Cpos.card := by simp [mul_comm]
  change m ≤ 6 + 4 * Cpos.card
  omega

/-- **Repaired Lemma 6 (`lemma:max_of_type_2`, `main.tex:660`)**: In any `b`-bend `β`-restricted
RAC drawing `D` of `G` with vertex cover `C`, for any degree-`2` type `T = vcTypeClass G C {u, v}`
(`u, v ∈ C`, `u ≠ v`), at most `4 * C.card + 9 + 5 * b` members of `T` are bent or involved in a
crossing. -/
theorem card_type2_crossing_or_bent_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {b : ℕ} {β : Sym2 V → Fin 4} {D : PolylineDrawing G} (hD : D.IsBRAC b β) :
    let _ : DecidablePred (fun w => MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w) :=
      Classical.decPred _
    ((vcTypeClass G C {u, v}).filter fun w =>
      MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w).card ≤ 4 * C.card + 9 + 5 * b := by
  classical
  let T := vcTypeClass G C {u, v}
  suffices hgoal : (T.filter fun w =>
      MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w).card ≤ 4 * C.card + 9 + 5 * b by
    convert hgoal
  let T_bent := T.filter fun w => ¬ MemberBendFree D w
  let T_bf := T.filter (MemberBendFree D)
  let T_self := T_bf.filter fun w => ∃ w' ∈ T_bf, w' ≠ w ∧ MemberCrossesMember D w w'
  let T₀ := T_bf \ T_self
  let BEdges : Finset G.edgeSet := Finset.univ.filter fun e => 0 < D.edgeBends e
  have hBEdges_le : BEdges.card ≤ D.totalBends := by
    calc BEdges.card = ∑ _e ∈ BEdges, (1 : ℕ) := by simp
      _ ≤ ∑ e ∈ BEdges, D.edgeBends e :=
          Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
      _ ≤ ∑ e : G.edgeSet, D.edgeBends e :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = D.totalBends := D.totalBends_eq_sum.symm
  -- 1. `T_bent.card ≤ b` (distinct members of `T` have disjoint incident edge sets).
  have hT_bent_le : T_bent.card ≤ b := by
    have hpick : ∀ w ∈ T_bent, ∃ e ∈ BEdges, w ∈ e.1 := by
      intro w hw
      obtain ⟨hwT, hnot⟩ := Finset.mem_filter.mp hw
      rw [memberBendFree_iff] at hnot; push Not at hnot
      obtain ⟨x, hwx, hpos⟩ := hnot
      refine ⟨⟨s(w, x), hwx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.mem_mk_left w x⟩
      rw [D.edgeBends_mk hwx]; exact Nat.pos_of_ne_zero hpos
    have hcard_le : T_bent.card ≤ BEdges.card := by
      have hcard_att : T_bent.attach.card ≤ BEdges.card := by
        refine Finset.card_le_card_of_injOn (fun w => Classical.choose (hpick w.1 w.2))
          (fun w _ => (Classical.choose_spec (hpick w.1 w.2)).1) ?_
        intro w₁ _ w₂ _ heq
        dsimp only at heq
        have hm1 := (Classical.choose_spec (hpick w₁.1 w₁.2)).2
        have hm2 := (Classical.choose_spec (hpick w₂.1 w₂.2)).2
        rw [heq] at hm1
        have h1C := ((mem_vcTypeClass_iff G C {u, v} w₁.1).mp (Finset.mem_filter.mp w₁.2).1).1
        have h2C := ((mem_vcTypeClass_iff G C {u, v} w₂.1).mp (Finset.mem_filter.mp w₂.2).1).1
        generalize Classical.choose (hpick w₂.1 w₂.2) = ce at hm1 hm2
        rcases ce with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a c =>
          rcases Sym2.mem_iff.mp hm1 with h1a | h1c <;> rcases Sym2.mem_iff.mp hm2 with h2a | h2c
          · exact Subtype.ext (h1a.trans h2a.symm)
          · exfalso; exact (hC he).elim (h1a ▸ h1C) (h2c ▸ h2C)
          · exfalso; exact (hC he).elim (h2a ▸ h2C) (h1c ▸ h1C)
          · exact Subtype.ext (h1c.trans h2c.symm)
      simpa using hcard_att
    exact (hcard_le.trans hBEdges_le).trans hD.total_le
  -- 2. `T_self.card ≤ 4` by Lemma 5.
  have hT_self_le : T_self.card ≤ 4 := by
    convert card_type2_self_crossing_le_four hC hu hv huv hD.rac
  -- 3. `T_bc`: members of `T₀` crossed by some bent edge of `D` have size `≤ 4 * b`.
  let T_bc := T₀.filter fun w =>
    ∃ (x y : V) (hxy : G.Adj x y), 0 < (D.route hxy).bends ∧ MemberCrossesEdge D w hxy
  have hT₀_props : ∀ w ∈ T₀, G.Adj u w ∧ G.Adj v w ∧ MemberBendFree D w := fun w hw => by
    have hw_bf := (Finset.mem_sdiff.mp hw).1
    have hwT := (Finset.mem_filter.mp hw_bf).1
    exact ⟨((adj_iff_mem_of_mem_vcTypeClass hC hwT u).mpr (by simp)).symm,
      ((adj_iff_mem_of_mem_vcTypeClass hC hwT v).mpr (by simp)).symm,
      (Finset.mem_filter.mp hw_bf).2⟩
  have hT_bc_le : T_bc.card ≤ 4 * b := by
    let segOf : G.edgeSet → Finset (ℂ × ℂ) := fun e =>
      let p := Quot.out e.1
      have hadj : G.Adj p.1 p.2 := by
        change s(p.1, p.2) ∈ G.edgeSet
        have hq : s(p.1, p.2) = e.1 := Quot.out_eq e.1; rw [hq]; exact e.2
      (Finset.univ : Finset (Fin (D.route hadj).segments)).image fun k =>
        ((D.route hadj).point k.castSucc, (D.route hadj).point k.succ)
    let BSegs : Finset (ℂ × ℂ) := BEdges.biUnion segOf
    have hBSegs_card : BSegs.card ≤ 2 * b := by
      calc BSegs.card ≤ ∑ e ∈ BEdges, (segOf e).card := Finset.card_biUnion_le
        _ ≤ ∑ e ∈ BEdges, (2 * D.edgeBends e) := Finset.sum_le_sum fun e he => by
            have hpos : 0 < D.edgeBends e := (Finset.mem_filter.mp he).2
            dsimp only [segOf]
            have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
            have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
              change s((Quot.out e.1).1, (Quot.out e.1).2) ∈ G.edgeSet
              rw [hq]; exact e.2
            have heb : D.edgeBends e = (D.route hadj).bends := by
              have he_eq : e = ⟨s((Quot.out e.1).1, (Quot.out e.1).2), hadj⟩ :=
                Subtype.ext hq.symm
              conv_lhs => rw [he_eq]
              exact D.edgeBends_mk hadj
            refine Finset.card_image_le.trans ?_
            simp only [Finset.card_univ, Fintype.card_fin, Route.segments]
            omega
        _ = 2 * ∑ e ∈ BEdges, D.edgeBends e := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ e : G.edgeSet, D.edgeBends e :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        _ = 2 * D.totalBends := by rw [D.totalBends_eq_sum]
        _ ≤ 2 * b := Nat.mul_le_mul_left 2 hD.total_le
    have hT_bc_sub : T_bc ⊆ BSegs.biUnion fun s => T₀.filter fun w =>
        SegRightAngleCrosses s.1 s.2 (D.vertex u) (D.vertex w) ∨
        SegRightAngleCrosses s.1 s.2 (D.vertex v) (D.vertex w) := by
      intro w hw
      obtain ⟨hw₀, x, y, hxy, hbpos, hmce⟩ := Finset.mem_filter.mp hw
      obtain ⟨c, hwc, hne, z, hzw, hzxy⟩ := (memberCrossesEdge_iff D w hxy).mp hmce
      have hc_uv : c = u ∨ c = v := by
        simpa using (adj_iff_mem_of_mem_vcTypeClass hC (Finset.mem_filter.mp
          (Finset.mem_sdiff.mp hw₀).1).1 c).mp hwc
      have he_mem : (⟨s(x, y), hxy⟩ : G.edgeSet) ∈ BEdges := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [D.edgeBends_mk hxy]
      let e0 : G.edgeSet := ⟨s(x, y), hxy⟩
      have hq : s((Quot.out e0.1).1, (Quot.out e0.1).2) = s(x, y) := Quot.out_eq e0.1
      have hadj0 : G.Adj (Quot.out e0.1).1 (Quot.out e0.1).2 := by
        change s((Quot.out e0.1).1, (Quot.out e0.1).2) ∈ G.edgeSet
        rw [hq]; exact hxy
      have hz0 : z ∈ routeInterior (D.route hadj0) := by
        generalize hpr : Quot.out e0.1 = pr at hq hadj0 ⊢
        rcases pr with ⟨p1, p2⟩
        rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzxy
        · rw [D.route_symm hxy, routeInterior_reverse]; exact hzxy
      obtain ⟨k, s, hs, _, _, hzk⟩ := (mem_routeInterior_iff _ _).mp hz0
      have hseg_mem : ((D.route hadj0).point k.castSucc, (D.route hadj0).point k.succ) ∈ BSegs :=
        Finset.mem_biUnion.mpr ⟨e0, he_mem, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      refine Finset.mem_biUnion.mpr ⟨_, hseg_mem, Finset.mem_filter.mpr ⟨hw₀, ?_⟩⟩
      have hcr_dir : ∀ {a : V} (haw : G.Adj a w), z ∈ routeInterior (D.route haw) →
          s(a, w) ≠ s(x, y) →
          SegRightAngleCrosses ((D.route hadj0).point k.castSucc) ((D.route hadj0).point k.succ)
            (D.vertex a) (D.vertex w) := by
        intro a haw hza hne'
        have hba : (D.route haw).bends = 0 := by
          have h0 := ((memberBendFree_iff D w).mp (hT₀_props w hw₀).2.2) haw.symm
          rw [D.route_symm haw] at h0; simpa [Route.reverse] using h0
        obtain ⟨j, t, ht, _, _, hzj⟩ := (mem_routeInterior_iff _ _).mp hza
        have hne0 : s((Quot.out e0.1).1, (Quot.out e0.1).2) ≠ s(a, w) := by
          rw [hq]; exact hne'.symm
        obtain ⟨hs_oo, _, horth⟩ := (D.isRAC_iff.mp hD.rac) hadj0 haw hne0 k j s t hs ht
          (hzk.trans hzj.symm) (hzk.symm ▸ hz0) (hzj.symm ▸ hza)
        rw [segVec_eq, segVec_eq_sub_of_bends_zero D haw hba j] at horth
        obtain ⟨t', ht', hzt'⟩ := (onOpenSeg_iff _ _ _).mp
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D haw hba _).mp hza)
        refine (segRightAngleCrosses_iff _ _ _ _).mpr
          ⟨(segProperCrosses_iff _ _ _ _).mpr ⟨s, hs_oo, t', ht', ?_⟩, horth⟩
        rw [segPt_eq_lineMap]
        exact (show AffineMap.lineMap _ _ s = (D.route hadj0).eval k s from rfl).trans
          (hzk.trans hzt'.symm)
      rcases hc_uv with rfl | rfl
      · left; apply hcr_dir (hT₀_props w hw₀).1
        · rw [D.route_symm (hT₀_props w hw₀).1, routeInterior_reverse] at hzw; exact hzw
        · rw [Sym2.eq_swap]; exact hne
      · right; apply hcr_dir (hT₀_props w hw₀).2.1
        · rw [D.route_symm (hT₀_props w hw₀).2.1, routeInterior_reverse] at hzw; exact hzw
        · rw [Sym2.eq_swap]; exact hne
    have hBSegs_ne : ∀ seg ∈ BSegs, seg.1 ≠ seg.2 := by
      intro seg hseg
      obtain ⟨e, _, hmem⟩ := Finset.mem_biUnion.mp hseg
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
      have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
        change s((Quot.out e.1).1, (Quot.out e.1).2) ∈ G.edgeSet
        rw [hq]; exact e.2
      intro heq
      have hev : (D.route hadj).eval k 0 = (D.route hadj).eval k 1 := by
        simpa [Route.eval] using heq
      rcases D.route_simple hadj k k 0 1 (Set.left_mem_Icc.mpr zero_le_one)
          (Set.right_mem_Icc.mpr zero_le_one) hev with hpos | ⟨h0, h1⟩ | ⟨h0, _⟩
      · simp only [Route.position] at hpos; linarith
      · have hsf : (D.route hadj).start = (D.route hadj).finish :=
          ((D.route hadj).at_eq_start k (Set.left_mem_Icc.mpr zero_le_one) h0).symm.trans
            (hev.trans ((D.route hadj).at_eq_finish k (Set.right_mem_Icc.mpr zero_le_one) h1))
        rw [D.route_start hadj, D.route_finish hadj] at hsf
        exact hadj.ne (D.vertex_injective hsf)
      · have hk_lt : (k.val : ℝ) < ((D.route hadj).bends : ℝ) + 1 := by
          exact_mod_cast (show k.val < (D.route hadj).bends + 1 from k.isLt)
        simp [Route.AtEnd, Route.position, Route.segments] at h0; linarith
    calc T_bc.card
        ≤ ∑ seg ∈ BSegs, (T₀.filter fun w =>
            SegRightAngleCrosses seg.1 seg.2 (D.vertex u) (D.vertex w) ∨
            SegRightAngleCrosses seg.1 seg.2 (D.vertex v) (D.vertex w)).card :=
          (Finset.card_le_card hT_bc_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _seg ∈ BSegs, 2 := Finset.sum_le_sum fun seg hseg => by
          convert card_seg_crossed_type2_le_two hD.rac T₀ hT₀_props (hBSegs_ne seg hseg)
      _ = 2 * BSegs.card := by simp [mul_comm]
      _ ≤ 4 * b := by omega
  -- 4. Remaining members `T_str = (T₀ \ T_bc).filter MemberInvolvedInCrossing`:
  -- normalize `u ↦ -1, v ↦ 1`.
  let T_str := (T₀ \ T_bc).filter (MemberInvolvedInCrossing D)
  let φ := PlanarSim.normalizeNegOneOne (D.vertex_injective.ne huv)
  let Q₁ : ℂ → ℂ := φ.apply
  let Q₂ : ℂ → ℂ := fun z => starRingEnd ℂ (Q₁ z)
  have hQ₁_inj : Function.Injective Q₁ := φ.injective
  have hQ₂_inj : Function.Injective Q₂ := (starRingEnd ℂ).injective.comp hQ₁_inj
  have hQ₁_u : Q₁ (D.vertex u) = -1 := PlanarSim.normalizeNegOneOne_left _
  have hQ₁_v : Q₁ (D.vertex v) = 1 := PlanarSim.normalizeNegOneOne_right _
  have hQ₂_u : Q₂ (D.vertex u) = -1 := by simp [Q₂, hQ₁_u]
  have hQ₂_v : Q₂ (D.vertex v) = 1 := by simp [Q₂, hQ₁_v]
  have hQ₁_seg : ∀ a b t, Q₁ (segPt a b t) = segPt (Q₁ a) (Q₁ b) t := fun a b t =>
    φ.apply_segPt a b t
  have hQ₂_seg : ∀ a b t, Q₂ (segPt a b t) = segPt (Q₂ a) (Q₂ b) t := fun a b t => by
    dsimp only [Q₂]
    rw [hQ₁_seg]
    simp only [segPt_eq, map_add, map_sub, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hQ₁_same : ∀ p q : ℂ, 0 < (Q₁ p).im * (Q₁ q).im →
      0 < cross2 (D.vertex v - D.vertex u) (p - D.vertex u) *
          cross2 (D.vertex v - D.vertex u) (q - D.vertex u) := by
    intro p q hpos
    have hns : 0 < dot2 φ.scale φ.scale := dot2_self_pos φ.scale_ne_zero
    have hc1 : cross2 (Q₁ (D.vertex v) - Q₁ (D.vertex u)) (Q₁ p - Q₁ (D.vertex u)) =
        2 * (Q₁ p).im := by rw [hQ₁_u, hQ₁_v, cross2_eq]; simp; norm_num
    have hc2 : cross2 (Q₁ (D.vertex v) - Q₁ (D.vertex u)) (Q₁ q - Q₁ (D.vertex u)) =
        2 * (Q₁ q).im := by rw [hQ₁_u, hQ₁_v, cross2_eq]; simp; norm_num
    have hmul : cross2 (Q₁ (D.vertex v) - Q₁ (D.vertex u)) (Q₁ p - Q₁ (D.vertex u)) *
        cross2 (Q₁ (D.vertex v) - Q₁ (D.vertex u)) (Q₁ q - Q₁ (D.vertex u)) =
        (dot2 φ.scale φ.scale) ^ 2 *
          (cross2 (D.vertex v - D.vertex u) (p - D.vertex u) *
           cross2 (D.vertex v - D.vertex u) (q - D.vertex u)) := by
      have hvu : Q₁ (D.vertex v) - Q₁ (D.vertex u) = φ.scale * (D.vertex v - D.vertex u) :=
        φ.apply_sub _ _
      have hpu : Q₁ p - Q₁ (D.vertex u) = φ.scale * (p - D.vertex u) := φ.apply_sub _ _
      have hqu : Q₁ q - Q₁ (D.vertex u) = φ.scale * (q - D.vertex u) := φ.apply_sub _ _
      rw [hvu, hpu, hqu, PlanarSim.cross2_mul, PlanarSim.cross2_mul]; ring
    rw [hc1, hc2] at hmul; nlinarith [sq_pos_of_pos hns]
  have hQ₂_same : ∀ p q : ℂ, 0 < (Q₂ p).im * (Q₂ q).im →
      0 < cross2 (D.vertex v - D.vertex u) (p - D.vertex u) *
          cross2 (D.vertex v - D.vertex u) (q - D.vertex u) := fun p q hpos => by
    apply hQ₁_same p q
    simp only [Q₂, Complex.conj_im] at hpos; linarith
  let T_line := T_str.filter fun w => (Q₁ (D.vertex w)).im = 0
  let T_up := T_str.filter fun w => 0 < (Q₁ (D.vertex w)).im
  let T_lo := T_str.filter fun w => (Q₁ (D.vertex w)).im < 0
  -- `T_line.card ≤ 1` (collinear vertices on `(-1, 1)` cannot have two distinct points).
  have hT_line_le : T_line.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    by_contra hxy
    have hx₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
    have hy₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
    have hxim := (Finset.mem_filter.mp hx).2
    have hyim := (Finset.mem_filter.mp hy).2
    have hin_Ioo : ∀ w ∈ T₀, (Q₁ (D.vertex w)).im = 0 →
        -1 < (Q₁ (D.vertex w)).re ∧ (Q₁ (D.vertex w)).re < 1 := by
      intro w hw him
      have hne_u : Q₁ (D.vertex w) ≠ -1 := fun h =>
        (hT₀_props w hw).1.ne (D.vertex_injective (hQ₁_inj (hQ₁_u.trans h.symm)))
      have hne_v : Q₁ (D.vertex w) ≠ 1 := fun h =>
        (hT₀_props w hw).2.1.ne (D.vertex_injective (hQ₁_inj (hQ₁_v.trans h.symm)))
      have hbf_u : (D.route (hT₀_props w hw).1).bends = 0 := by
        have h0 := ((memberBendFree_iff D w).mp (hT₀_props w hw).2.2) (hT₀_props w hw).1.symm
        rw [D.route_symm (hT₀_props w hw).1] at h0; simpa [Route.reverse] using h0
      have hbf_v : (D.route (hT₀_props w hw).2.1).bends = 0 := by
        have h0 := ((memberBendFree_iff D w).mp (hT₀_props w hw).2.2) (hT₀_props w hw).2.1.symm
        rw [D.route_symm (hT₀_props w hw).2.1] at h0; simpa [Route.reverse] using h0
      have hre_ne_neg1 : (Q₁ (D.vertex w)).re ≠ -1 := fun hr =>
        hne_u (Complex.ext (by simpa using hr) (by simpa using him))
      have hre_ne_1 : (Q₁ (D.vertex w)).re ≠ 1 := fun hr =>
        hne_v (Complex.ext (by simpa using hr) (by simpa using him))
      constructor
      · by_contra hle; push Not at hle
        have hlt : (Q₁ (D.vertex w)).re < -1 := lt_of_le_of_ne hle hre_ne_neg1
        have hon : OnOpenSeg (Q₁ (D.vertex v)) (Q₁ (D.vertex w)) (Q₁ (D.vertex u)) := by
          refine (onOpenSeg_iff _ _ _).mpr
            ⟨2 / (1 - (Q₁ (D.vertex w)).re),
             ⟨div_pos (by norm_num) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          apply Complex.ext
          · rw [segPt_re, hQ₁_v, hQ₁_u]; simp only [Complex.one_re, Complex.neg_re]
            field_simp [show 1 - (Q₁ (D.vertex w)).re ≠ 0 by linarith]; ring
          · rw [segPt_im, hQ₁_v, hQ₁_u, him]; simp
        have hon' : OnOpenSeg (D.vertex v) (D.vertex w) (D.vertex u) := by
          obtain ⟨t, ht, h⟩ := (onOpenSeg_iff _ _ _).mp hon
          exact (onOpenSeg_iff _ _ _).mpr ⟨t, ht, hQ₁_inj ((hQ₁_seg _ _ t).trans h)⟩
        exact D.vertex_notMem_interior (hT₀_props w hw).2.1 u
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ hbf_v _).mpr hon')
      · by_contra hge; push Not at hge
        have hgt : 1 < (Q₁ (D.vertex w)).re := lt_of_le_of_ne hge hre_ne_1.symm
        have hon : OnOpenSeg (Q₁ (D.vertex u)) (Q₁ (D.vertex w)) (Q₁ (D.vertex v)) := by
          refine (onOpenSeg_iff _ _ _).mpr
            ⟨2 / ((Q₁ (D.vertex w)).re + 1),
             ⟨div_pos (by norm_num) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          apply Complex.ext
          · rw [segPt_re, hQ₁_v, hQ₁_u]; simp only [Complex.one_re, Complex.neg_re]
            field_simp [show (Q₁ (D.vertex w)).re + 1 ≠ 0 by linarith]; ring
          · rw [segPt_im, hQ₁_v, hQ₁_u, him]; simp
        have hon' : OnOpenSeg (D.vertex u) (D.vertex w) (D.vertex v) := by
          obtain ⟨t, ht, h⟩ := (onOpenSeg_iff _ _ _).mp hon
          exact (onOpenSeg_iff _ _ _).mpr ⟨t, ht, hQ₁_inj ((hQ₁_seg _ _ t).trans h)⟩
        exact D.vertex_notMem_interior (hT₀_props w hw).1 v
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ hbf_u _).mpr hon')
    have hxb := hin_Ioo x hx₀ hxim
    have hyb := hin_Ioo y hy₀ hyim
    have horder : ∀ a b : V, a ∈ T₀ → b ∈ T₀ → (Q₁ (D.vertex a)).im = 0 →
        (Q₁ (D.vertex b)).im = 0 → -1 < (Q₁ (D.vertex a)).re →
        (Q₁ (D.vertex a)).re < (Q₁ (D.vertex b)).re → False := by
      intro a b _ hb hia hib hgt1 hlt
      have hbf_u : (D.route (hT₀_props b hb).1).bends = 0 := by
        have h0 := ((memberBendFree_iff D b).mp (hT₀_props b hb).2.2) (hT₀_props b hb).1.symm
        rw [D.route_symm (hT₀_props b hb).1] at h0; simpa [Route.reverse] using h0
      have hon : OnOpenSeg (D.vertex u) (D.vertex b) (D.vertex a) := by
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨((Q₁ (D.vertex a)).re + 1) / ((Q₁ (D.vertex b)).re + 1),
           ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        apply hQ₁_inj; rw [hQ₁_seg]
        apply Complex.ext
        · rw [segPt_re, hQ₁_u]; simp only [Complex.neg_re, Complex.one_re]
          field_simp [show (Q₁ (D.vertex b)).re + 1 ≠ 0 by linarith]; ring
        · rw [segPt_im, hQ₁_u, hia, hib]; simp
      exact D.vertex_notMem_interior (hT₀_props b hb).1 a
        ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D _ hbf_u _).mpr hon)
    rcases lt_trichotomy (Q₁ (D.vertex x)).re (Q₁ (D.vertex y)).re with hlt | hre | hgt
    · exact horder x y hx₀ hy₀ hxim hyim hxb.1 hlt
    · exact hxy (D.vertex_injective (hQ₁_inj (Complex.ext hre (hxim.trans hyim.symm))))
    · exact horder y x hy₀ hx₀ hyim hxim hyb.1 hgt
  have hT_str_common : ∀ w ∈ T_str,
      w ∈ vcTypeClass G C {u, v} ∧ MemberBendFree D w ∧
      (∀ w' ∈ T_str, w' ≠ w → ¬ MemberCrossesMember D w w') ∧
      (∃ (x y : V) (hxy : G.Adj x y), (D.route hxy).bends = 0 ∧ MemberCrossesEdge D w hxy) := by
    intro w hw
    obtain ⟨hw_diff, hcr⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw₀, hw_nbc⟩ := Finset.mem_sdiff.mp hw_diff
    obtain ⟨hw_bf, hw_ns⟩ := Finset.mem_sdiff.mp hw₀
    obtain ⟨hwT, hbf⟩ := Finset.mem_filter.mp hw_bf
    refine ⟨hwT, hbf, fun w' hw' hne hcm => ?_, ?_⟩
    · apply hw_ns
      exact Finset.mem_filter.mpr ⟨hw_bf, w',
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw').1).1).1, hne, hcm⟩
    · obtain ⟨x, y, hxy, hmce⟩ := (memberInvolvedInCrossing_iff D w).mp hcr
      by_cases hb0 : (D.route hxy).bends = 0
      · exact ⟨x, y, hxy, hb0, hmce⟩
      · exfalso
        exact hw_nbc (Finset.mem_filter.mpr ⟨hw₀, x, y, hxy, Nat.pos_of_ne_zero hb0, hmce⟩)
  have hUp_le := card_halfPlane_straight_crossed_le hC huv hD.rac Q₁ hQ₁_inj hQ₁_u hQ₁_v
    hQ₁_seg hQ₁_same T_up
    (fun w hw => ⟨(hT_str_common w (Finset.mem_filter.mp hw).1).1,
      (hT_str_common w (Finset.mem_filter.mp hw).1).2.1, (Finset.mem_filter.mp hw).2⟩)
    (fun w₁ h1 w₂ h2 hne =>
      (hT_str_common w₁ (Finset.mem_filter.mp h1).1).2.2.1 w₂ (Finset.mem_filter.mp h2).1 hne.symm)
    (fun w hw => (hT_str_common w (Finset.mem_filter.mp hw).1).2.2.2)
  have hLo_le := card_halfPlane_straight_crossed_le hC huv hD.rac Q₂ hQ₂_inj hQ₂_u hQ₂_v
    hQ₂_seg hQ₂_same T_lo
    (fun w hw => ⟨(hT_str_common w (Finset.mem_filter.mp hw).1).1,
      (hT_str_common w (Finset.mem_filter.mp hw).1).2.1,
      by simp only [Q₂, Complex.conj_im]; linarith [(Finset.mem_filter.mp hw).2]⟩)
    (fun w₁ h1 w₂ h2 hne =>
      (hT_str_common w₁ (Finset.mem_filter.mp h1).1).2.2.1 w₂ (Finset.mem_filter.mp h2).1 hne.symm)
    (fun w hw => (hT_str_common w (Finset.mem_filter.mp hw).1).2.2.2)
  have hC_split :
      (((C.erase u).erase v).filter fun c => 0 < (Q₁ (D.vertex c)).im).card +
      (((C.erase u).erase v).filter fun c => 0 < (Q₂ (D.vertex c)).im).card ≤ C.card - 2 := by
    let P1 := ((C.erase u).erase v).filter fun c => 0 < (Q₁ (D.vertex c)).im
    let P2 := ((C.erase u).erase v).filter fun c => 0 < (Q₂ (D.vertex c)).im
    have hdisj : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun c _ h1 h2 => by
      simp only [Q₂, Complex.conj_im] at h2; linarith
    have hsub : P1 ∪ P2 ⊆ (C.erase u).erase v :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_er : ((C.erase u).erase v).card = C.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu]; omega
    rw [← Finset.card_union_of_disjoint hdisj, ← hcard_er]
    exact Finset.card_le_card hsub
  have hC_ge2 : 2 ≤ C.card := by
    have hsub : ({u, v} : Finset V) ⊆ C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact h2 ▸ Finset.card_le_card hsub
  have hT_str_le : T_str.card ≤ T_line.card + T_up.card + T_lo.card := by
    have hsub : T_str ⊆ T_line ∪ T_up ∪ T_lo := fun w hw => by
      rcases lt_trichotomy (Q₁ (D.vertex w)).im 0 with hlt | heq | hgt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hlt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, heq⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hgt⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T_line ∪ T_up) T_lo
    have h3 := Finset.card_union_le T_line T_up
    omega
  have hAll_sub : (T.filter fun w => MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w) ⊆
      T_bent ∪ T_self ∪ T_bc ∪ T_str := by
    intro w hw
    obtain ⟨hwT, hcr | hnb⟩ := Finset.mem_filter.mp hw
    · by_cases hbf : MemberBendFree D w
      · have hw_bf : w ∈ T_bf := Finset.mem_filter.mpr ⟨hwT, hbf⟩
        by_cases hs : w ∈ T_self
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
        · have hw₀ : w ∈ T₀ := Finset.mem_sdiff.mpr ⟨hw_bf, hs⟩
          by_cases hbc : w ∈ T_bc
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbc)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw₀, hbc⟩, hcr⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwT, hbf⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwT, hnb⟩)))
  have hAll_le : (T.filter fun w => MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w).card ≤
      T_bent.card + T_self.card + T_bc.card + T_str.card := by
    have h1 := Finset.card_le_card hAll_sub
    have h2 := Finset.card_union_le (T_bent ∪ T_self ∪ T_bc) T_str
    have h3 := Finset.card_union_le (T_bent ∪ T_self) T_bc
    have h4 := Finset.card_union_le T_bent T_self
    omega
  omega

/-- Direct crossing-only corollary of repaired Lemma 6 (`lemma:max_of_type_2`, `main.tex:660`):
at most `4 * C.card + 9 + 5 * b` members of a degree-`2` type `T` are involved in crossings. -/
theorem card_type2_crossing_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {b : ℕ} {β : Sym2 V → Fin 4} {D : PolylineDrawing G} (hD : D.IsBRAC b β) :
    let _ : DecidablePred (MemberInvolvedInCrossing D) := Classical.decPred _
    ((vcTypeClass G C {u, v}).filter (MemberInvolvedInCrossing D)).card ≤
      4 * C.card + 9 + 5 * b := by
  classical
  suffices h : ((vcTypeClass G C {u, v}).filter (MemberInvolvedInCrossing D)).card ≤
      4 * C.card + 9 + 5 * b by
    convert h
  have hsub : ((vcTypeClass G C {u, v}).filter (MemberInvolvedInCrossing D)) ⊆
      ((vcTypeClass G C {u, v}).filter fun w =>
        MemberInvolvedInCrossing D w ∨ ¬ MemberBendFree D w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩
  refine (Finset.card_le_card hsub).trans ?_
  convert card_type2_crossing_or_bent_le hC hu hv huv hD

end Papers.arxiv_2308_10600
