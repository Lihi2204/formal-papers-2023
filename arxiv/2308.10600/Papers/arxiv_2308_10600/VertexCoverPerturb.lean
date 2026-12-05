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

public import Papers.arxiv_2308_10600.VertexCoverLayers

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.Geometry

/-!
# Type-2 Perturbation Lemma (Lemma 7)

Formalizes the type-expansion lemma of Section 5 (`main.tex:696-717`) of arXiv:2308.10600:

* **Lemma 7 (`lemma:type2_no_crossing`, `main.tex:698`, `hasBRACDrawing_addType2Vertex`)**:
  If `G` admits a `b`-bend `β`-restricted RAC drawing `D` containing an uncrossed bend-free member
  `w` in a degree-`2` vertex-cover type `T = vcTypeClass G C {u, v}`, then adding a new vertex
  `w'` to `T` preserves `b`-bend `β`-restricted RAC drawability with zero additional bends.

## Main definitions

* `addType2Vertex`: graph obtained from `G` by adjoining a new degree-`2` vertex `none` with
  neighborhood `{some u, some v}`.

## Main results

* `hasBRACDrawing_addType2Vertex`: Lemma 7 (`lemma:type2_no_crossing`).
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

private theorem segPt_re (p q : ℂ) (t : ℝ) :
    (segPt p q t).re = (1 - t) * p.re + t * q.re := by
  rw [segPt_eq_lineMap, AffineMap.lineMap_apply_module]; simp [Complex.real_smul]

private theorem segPt_im (p q : ℂ) (t : ℝ) :
    (segPt p q t).im = (1 - t) * p.im + t * q.im := by
  rw [segPt_eq_lineMap, AffineMap.lineMap_apply_module]; simp [Complex.real_smul]

/-! ### 1. Compactness Separation Helpers and Lemma 7 (`lemma:type2_no_crossing`) -/

/-- Graph obtained from `G` by adjoining a new vertex `none` whose neighborhood is
`{some u, some v}` (`main.tex:698-701`). -/
def addType2Vertex {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x y
    | none, some y => y = u ∨ y = v
    | some x, none => x = u ∨ x = v
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some x => exact G.loopless.irrefl x h⟩

/-- Adjacency characterization for `addType2Vertex` on original vertices. -/
theorem addType2Vertex_adj_some_some {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addType2Vertex G u v).Adj (some x) (some y) ↔ G.Adj x y := by rfl

/-- Adjacency characterization for `addType2Vertex` from `none` to `some y`. -/
theorem addType2Vertex_adj_none_some {V : Type*} (G : SimpleGraph V) (u v y : V) :
    (addType2Vertex G u v).Adj none (some y) ↔ y = u ∨ y = v := by rfl

/-- Adjacency characterization for `addType2Vertex` from `some x` to `none`. -/
theorem addType2Vertex_adj_some_none {V : Type*} (G : SimpleGraph V) (u v x : V) :
    (addType2Vertex G u v).Adj (some x) none ↔ x = u ∨ x = v := by rfl

/-- Two disjoint closed line segments in `ℂ` are separated by a strictly positive Euclidean
distance. -/
private theorem exists_seg_seg_dist_pos {a b c d : ℂ}
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, segPt a b s ≠ segPt c d t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖segPt a b s - segPt c d t‖ := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), Set.left_mem_Icc.mpr zero_le_one,
    Set.left_mem_Icc.mpr zero_le_one⟩
  let f : ℝ × ℝ → ℝ := fun p => ‖segPt a b p.1 - segPt c d p.2‖
  have hf_cont : Continuous f := by
    have h1 : Continuous fun p : ℝ × ℝ => segPt a b p.1 := by
      have : (fun p : ℝ × ℝ => segPt a b p.1) = fun p => a + p.1 • (b - a) := by
        funext p; exact segPt_eq a b p.1
      rw [this]; exact continuous_const.add (continuous_fst.smul continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ => segPt c d p.2 := by
      have : (fun p : ℝ × ℝ => segPt c d p.2) = fun p => c + p.2 • (d - c) := by
        funext p; exact segPt_eq c d p.2
      rw [this]; exact continuous_const.add (continuous_snd.smul continuous_const)
    exact (h1.sub h2).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
  refine ⟨f p₀, norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj p₀.1 hp₀.1 p₀.2 hp₀.2)),
    fun s hs t ht => hmin (show (s, t) ∈ K from ⟨hs, ht⟩)⟩

/-- A point disjoint from a closed line segment in `ℂ` is separated from it by a strictly positive
distance. -/
private theorem exists_pt_seg_dist_pos {x a b : ℂ}
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPt a b s ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖segPt a b s - x‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_seg_seg_dist_pos (a := a) (b := b) (c := x) (d := x)
    fun s hs t _ => by rw [segPt_eq x x t, sub_self, smul_zero, add_zero]; exact hdisj s hs
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have := h s hs 0 (Set.left_mem_Icc.mpr zero_le_one)
  rwa [segPt_zero] at this

/-- Reversing `Route.line p q` gives `Route.line q p`. -/
private theorem route_line_reverse (p q : ℂ) : (Route.line p q).reverse = Route.line q p := by
  dsimp only [Route.line, Route.reverse]
  congr 1; funext k; fin_cases k <;> rfl

/-- 2D Cramer identity: if `cross2 u v ≠ 0`, `cross2 u w = 0`, and `cross2 v w = 0`,
then `w = 0`. -/
private theorem eq_zero_of_cross2_eq_zero_of_cross2_ne_zero {u v w : ℂ}
    (huv : cross2 u v ≠ 0) (huw : cross2 u w = 0) (hvw : cross2 v w = 0) : w = 0 := by
  rw [cross2_eq] at huv huw hvw
  have hre : w.re * (u.re * v.im - u.im * v.re) = 0 := by
    linear_combination v.re * huw - u.re * hvw
  have him : w.im * (u.re * v.im - u.im * v.re) = 0 := by
    linear_combination v.im * huw - u.im * hvw
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_right huv)
    ((mul_eq_zero.mp him).resolve_right huv)

/-- Finite minimum of strictly positive reals indexed by a `Finset`. -/
private theorem exists_pos_le_all {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hpos : ∀ x ∈ S, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    refine ⟨min (f a) δ, lt_min (hpos a (Finset.mem_insert_self a s)) hδ, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle x hxs)

/-- **Lemma 7 (`lemma:type2_no_crossing`, `main.tex:698`)**:
If `G` admits a `b`-bend `β`-restricted RAC drawing `D` containing an uncrossed bend-free member
`w` of a degree-`2` vertex-cover type `T = vcTypeClass G C {u, v}` (`u, v ∈ C`, `u ≠ v`), then
`addType2Vertex G u v` admits a `b`-bend `β'`-restricted RAC drawing for any edge-bend bound
`β'` agreeing with `β` on `G`. -/
theorem hasBRACDrawing_addType2Vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {b : ℕ} {β : Sym2 V → Fin 4} {D : PolylineDrawing G} (hD : D.IsBRAC b β)
    {w : V} (hw : w ∈ vcTypeClass G C {u, v})
    (hbf : MemberBendFree D w) (huncross : ¬ MemberInvolvedInCrossing D w)
    {β' : Sym2 (Option V) → Fin 4}
    (hβ' : ∀ x y : V, β' s(some x, some y) = β s(x, y)) :
    HasBRACDrawing (addType2Vertex G u v) b β' := by
  classical
  have huw : G.Adj u w := ((adj_iff_mem_of_mem_vcTypeClass hC hw u).mpr (by simp)).symm
  have hvw : G.Adj v w := ((adj_iff_mem_of_mem_vcTypeClass hC hw v).mpr (by simp)).symm
  have hbf_uw : (D.route huw).bends = 0 := by
    have h0 := ((memberBendFree_iff D w).mp hbf) huw.symm
    rw [D.route_symm huw] at h0; simpa [Route.reverse] using h0
  have hbf_vw : (D.route hvw).bends = 0 := by
    have h0 := ((memberBendFree_iff D w).mp hbf) hvw.symm
    rw [D.route_symm hvw] at h0; simpa [Route.reverse] using h0
  set pu := D.vertex u
  set pv := D.vertex v
  set pw := D.vertex w
  have hpuv : pu ≠ pv := D.vertex_injective.ne huv
  have hpuw : pu ≠ pw := D.vertex_injective.ne huw.ne
  have hpvw : pv ≠ pw := D.vertex_injective.ne hvw.ne
  -- Choose perturbation direction `dir` (perpendicular if collinear, toward midpoint `(pu+pv)/2`
  -- otherwise).
  let dir : ℂ :=
    if cross2 (pw - pu) (pv - pu) = 0 then Complex.I * (pv - pu) else (pu + pv) / 2 - pw
  have hcross_dir_u : cross2 (pw - pu) dir ≠ 0 := by
    dsimp only [dir]; split_ifs with hcol
    · have hci : cross2 (pw - pu) (Complex.I * (pv - pu)) = dot2 (pw - pu) (pv - pu) := by
        rw [cross2_eq, dot2_eq]; simp; ring
      rw [hci]
      intro hd
      have hsq : dot2 (pw - pu) (pv - pu) ^ 2 + cross2 (pw - pu) (pv - pu) ^ 2 =
          dot2 (pw - pu) (pw - pu) * dot2 (pv - pu) (pv - pu) := by
        rw [dot2_eq, cross2_eq, dot2_eq, dot2_eq]; ring
      rw [hd, hcol] at hsq
      have hpos : 0 < dot2 (pw - pu) (pw - pu) * dot2 (pv - pu) (pv - pu) :=
        mul_pos (dot2_self_pos (sub_ne_zero.mpr hpuw.symm))
          (dot2_self_pos (sub_ne_zero.mpr hpuv.symm))
      linarith
    · have hc : cross2 (pw - pu) ((pu + pv) / 2 - pw) = cross2 (pw - pu) (pv - pu) / 2 := by
        rw [cross2_eq, cross2_eq]; simp; ring
      rw [hc]; exact div_ne_zero hcol two_ne_zero
  have hcross_dir_v : cross2 (pw - pv) dir ≠ 0 := by
    dsimp only [dir]; split_ifs with hcol
    · have hcol_v : cross2 (pw - pv) (pv - pu) = 0 := by
        rw [cross2_eq] at hcol ⊢; simp only [Complex.sub_re, Complex.sub_im] at hcol ⊢; linarith
      have hci : cross2 (pw - pv) (Complex.I * (pv - pu)) = dot2 (pw - pv) (pv - pu) := by
        rw [cross2_eq, dot2_eq]; simp; ring
      rw [hci]
      intro hd
      have hsq : dot2 (pw - pv) (pv - pu) ^ 2 + cross2 (pw - pv) (pv - pu) ^ 2 =
          dot2 (pw - pv) (pw - pv) * dot2 (pv - pu) (pv - pu) := by
        rw [dot2_eq, cross2_eq, dot2_eq, dot2_eq]; ring
      rw [hd, hcol_v] at hsq
      have hpos : 0 < dot2 (pw - pv) (pw - pv) * dot2 (pv - pu) (pv - pu) :=
        mul_pos (dot2_self_pos (sub_ne_zero.mpr hpvw.symm))
          (dot2_self_pos (sub_ne_zero.mpr hpuv.symm))
      linarith
    · have hc : cross2 (pw - pv) ((pu + pv) / 2 - pw) = -cross2 (pw - pu) (pv - pu) / 2 := by
        rw [cross2_eq, cross2_eq]; simp; ring
      rw [hc]; exact div_ne_zero (neg_ne_zero.mpr hcol) two_ne_zero
  -- For any `ε ∈ (0, 1/2)`, `w_ε = pw + ε • dir` gives segments `(pu, w_ε]` and `(pv, w_ε]`
  -- completely disjoint from `[pu, pw]`, `[pv, pw]`, and each other.
  have hnew_disj_own : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let wε := pw + ε • dir
      wε ≠ pu ∧ wε ≠ pv ∧ wε ≠ pw ∧
      cross2 (wε - pu) (pv - pu) ≠ 0 ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        segPt pu wε s ≠ segPt pu pw t ∧ segPt pu wε s ≠ segPt pv pw t ∧
        segPt pv wε s ≠ segPt pu pw t ∧ segPt pv wε s ≠ segPt pv pw t) := by
    intro ε hε wε
    have hw_ne_pu : wε ≠ pu := fun h => by
      have h1 : cross2 (pw - pu) (wε - pu) = ε * cross2 (pw - pu) dir := by
        simp only [wε, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]; ring
      rw [h, sub_self] at h1
      have h0 : cross2 (pw - pu) 0 = 0 := by rw [cross2_eq]; simp
      rw [h0] at h1
      exact (mul_ne_zero hε.1.ne' hcross_dir_u) h1.symm
    have hw_ne_pv : wε ≠ pv := fun h => by
      have h1 : cross2 (pw - pv) (wε - pv) = ε * cross2 (pw - pv) dir := by
        simp only [wε, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]; ring
      rw [h, sub_self] at h1
      have h0 : cross2 (pw - pv) 0 = 0 := by rw [cross2_eq]; simp
      rw [h0] at h1
      exact (mul_ne_zero hε.1.ne' hcross_dir_v) h1.symm
    have hw_ne_pw : wε ≠ pw := fun h => by
      have hdir0 : dir ≠ 0 := fun hd => hcross_dir_u (by
        rw [hd, cross2_eq]; simp)
      have : ε • dir = 0 := by linear_combination h
      exact (smul_ne_zero hε.1.ne' hdir0) this
    refine ⟨hw_ne_pu, hw_ne_pv, hw_ne_pw, ?_, ?_⟩
    · dsimp only [wε, dir]; split_ifs with hcol
      · have hc : cross2 (pw + ε • (Complex.I * (pv - pu)) - pu) (pv - pu) =
            -ε * dot2 (pv - pu) (pv - pu) := by
          rw [cross2_eq] at hcol ⊢; rw [dot2_eq]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
            zero_sub, add_zero] at hcol ⊢
          linear_combination hcol
        rw [hc]
        exact mul_ne_zero (neg_ne_zero.mpr hε.1.ne')
          (dot2_self_pos (sub_ne_zero.mpr hpuv.symm)).ne'
      · have hc : cross2 (pw + ε • ((pu + pv) / 2 - pw) - pu) (pv - pu) =
            (1 - ε) * cross2 (pw - pu) (pv - pu) := by
          rw [cross2_eq, cross2_eq]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, sub_zero,
            add_zero]; ring
        rw [hc]; exact mul_ne_zero (by linarith [hε.2]) hcol
    · intro s hs t ht
      dsimp only [wε, dir]; split_ifs with hcol
      · have hpos : 0 < dot2 (pv - pu) (pv - pu) := dot2_self_pos (sub_ne_zero.mpr hpuv.symm)
        have h_zero_u : cross2 (pv - pu) (segPt pu pw t - pu) = 0 := by
          rw [cross2_eq] at hcol ⊢
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im] at hcol ⊢
          linear_combination -t * hcol
        have h_zero_v : cross2 (pv - pu) (segPt pv pw t - pu) = 0 := by
          rw [cross2_eq] at hcol ⊢
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im] at hcol ⊢
          linear_combination -t * hcol
        have h_pos_u : cross2 (pv - pu) (segPt pu (pw + ε • (Complex.I * (pv - pu))) s - pu) =
            s * ε * dot2 (pv - pu) (pv - pu) := by
          rw [cross2_eq] at hcol ⊢; rw [dot2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
            zero_sub, add_zero] at hcol ⊢
          linear_combination -s * hcol
        have h_pos_v : cross2 (pv - pu) (segPt pv (pw + ε • (Complex.I * (pv - pu))) s - pu) =
            s * ε * dot2 (pv - pu) (pv - pu) := by
          rw [cross2_eq] at hcol ⊢; rw [dot2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
            zero_sub, add_zero] at hcol ⊢
          linear_combination -s * hcol
        have hne_val : s * ε * dot2 (pv - pu) (pv - pu) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hs.1.ne' hε.1.ne') hpos.ne'
        refine ⟨fun h => hne_val (by rw [← h_pos_u, h, h_zero_u]),
          fun h => hne_val (by rw [← h_pos_u, h, h_zero_v]),
          fun h => hne_val (by rw [← h_pos_v, h, h_zero_u]),
          fun h => hne_val (by rw [← h_pos_v, h, h_zero_v])⟩
      · have h1_l : cross2 (pw - pu) (segPt pu (pw + ε • ((pu + pv) / 2 - pw)) s - pu) =
            s * ε / 2 * cross2 (pw - pu) (pv - pu) := by
          rw [cross2_eq, cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, sub_zero,
            add_zero]; ring
        have h1_r : cross2 (pw - pu) (segPt pu pw t - pu) = 0 := by
          rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im]; ring
        have h2_l : cross2 (pw - pv) (segPt pu (pw + ε • ((pu + pv) / 2 - pw)) s - pv) =
            -(1 - s + s * ε / 2) * cross2 (pw - pu) (pv - pu) := by
          rw [cross2_eq, cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, sub_zero,
            add_zero]; ring
        have h2_r : cross2 (pw - pv) (segPt pv pw t - pv) = 0 := by
          rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im]; ring
        have h3_l : cross2 (pw - pu) (segPt pv (pw + ε • ((pu + pv) / 2 - pw)) s - pu) =
            (1 - s + s * ε / 2) * cross2 (pw - pu) (pv - pu) := by
          rw [cross2_eq, cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, sub_zero,
            add_zero]; ring
        have h4_l : cross2 (pw - pv) (segPt pv (pw + ε • ((pu + pv) / 2 - pw)) s - pv) =
            -(s * ε / 2) * cross2 (pw - pu) (pv - pu) := by
          rw [cross2_eq, cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, segPt_re, segPt_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_mul, sub_zero,
            add_zero]; ring
        have hc1 : s * ε / 2 ≠ 0 := by linarith [mul_pos hs.1 hε.1]
        have hc2 : 1 - s + s * ε / 2 ≠ 0 := by nlinarith [hs.1, hs.2, hε.1]
        refine ⟨fun h => mul_ne_zero hc1 hcol (by rw [← h1_l, h, h1_r]),
          fun h => mul_ne_zero (neg_ne_zero.mpr hc2) hcol (by rw [← h2_l, h, h2_r]),
          fun h => mul_ne_zero hc2 hcol (by rw [← h3_l, h, h1_r]),
          fun h => mul_ne_zero (neg_ne_zero.mpr hc1) hcol (by rw [← h4_l, h, h2_r])⟩
  -- Collect all segments of all edges `e ∉ {s(u, w), s(v, w)}` of `G`.
  let otherEdges : Finset G.edgeSet :=
    Finset.univ.filter fun e => e.1 ≠ s(u, w) ∧ e.1 ≠ s(v, w)
  let edgeSegsOf : G.edgeSet → Finset (ℂ × ℂ) := fun e =>
    let p := Quot.out e.1
    have hadj : G.Adj p.1 p.2 := by
      change s(p.1, p.2) ∈ G.edgeSet
      have hq : s(p.1, p.2) = e.1 := Quot.out_eq e.1; rw [hq]; exact e.2
    (Finset.univ : Finset (Fin (D.route hadj).segments)).image fun k =>
      ((D.route hadj).point k.castSucc, (D.route hadj).point k.succ)
  let OtherSegs : Finset (ℂ × ℂ) := otherEdges.biUnion edgeSegsOf
  -- Every segment `(a, b) ∈ OtherSegs` has `a ≠ b`, contains no vertex in `(a, b)`, does not meet
  -- `pw` at all, and does not meet `(pu, pw)` or `(pv, pw)`.
  have hOther_spec : ∀ seg ∈ OtherSegs,
      seg.1 ≠ seg.2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, segPt seg.1 seg.2 t ≠ pw) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, segPt seg.1 seg.2 t ≠ pu ∧ segPt seg.1 seg.2 t ≠ pv) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        segPt pu pw s ≠ segPt seg.1 seg.2 t ∧ segPt pv pw s ≠ segPt seg.1 seg.2 t) := by
    intro seg hseg
    obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hseg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨_, hne_uw, hne_vw⟩ := Finset.mem_filter.mp he
    set p := Quot.out e.1
    have hq : s(p.1, p.2) = e.1 := Quot.out_eq e.1
    have hadj : G.Adj p.1 p.2 := by change s(p.1, p.2) ∈ G.edgeSet; rw [hq]; exact e.2
    have hnot_w : p.1 ≠ w ∧ p.2 ≠ w := by
      constructor <;> intro h
      · have hnbr := (adj_iff_mem_of_mem_vcTypeClass hC hw p.2).mp (h ▸ hadj)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnbr
        rcases hnbr with rfl | rfl
        · exact hne_uw (by rw [← hq, h, Sym2.eq_swap])
        · exact hne_vw (by rw [← hq, h, Sym2.eq_swap])
      · have hnbr := (adj_iff_mem_of_mem_vcTypeClass hC hw p.1).mp (h ▸ hadj.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnbr
        rcases hnbr with rfl | rfl
        · exact hne_uw (by rw [← hq, h])
        · exact hne_vw (by rw [← hq, h])
    have hev_eq : ∀ t : ℝ, segPt ((D.route hadj).point k.castSucc) ((D.route hadj).point k.succ) t =
        (D.route hadj).eval k t := fun t => by rw [Route.eval, segPt_eq_lineMap]
    have hint_of_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (D.route hadj).eval k t ∈ routeInterior (D.route hadj) := fun t ht => by
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      have hk_le : (k.val : ℝ) + 1 ≤ ((D.route hadj).bends : ℝ) + 1 := by
        exact_mod_cast (show k.val + 1 ≤ (D.route hadj).bends + 1 from k.isLt)
      exact (mem_routeInterior_iff _ _).mpr ⟨k, t, ⟨ht.1.le, ht.2.le⟩,
        fun h0 => by
          simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] at h0
          linarith [ht.1],
        fun h1 => by
          simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, Nat.cast_add,
            Nat.cast_one] at h1
          linarith [ht.2], rfl⟩
    have hpt_or_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (D.route hadj).eval k t = D.vertex p.1 ∨
        (D.route hadj).eval k t = D.vertex p.2 ∨
        (D.route hadj).eval k t ∈ routeInterior (D.route hadj) := fun t ht => by
      by_cases h0 : (D.route hadj).AtEnd k t false
      · left; exact ((D.route hadj).at_eq_start k ht h0).trans (D.route_start hadj)
      · by_cases h1 : (D.route hadj).AtEnd k t true
        · right; left; exact ((D.route hadj).at_eq_finish k ht h1).trans (D.route_finish hadj)
        · right; right; exact (mem_routeInterior_iff _ _).mpr ⟨k, t, ht, h0, h1, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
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
        simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, Nat.cast_add,
          Nat.cast_one] at h0; linarith
    · intro t ht htw
      rw [hev_eq] at htw
      rcases hpt_or_int t ht with h1 | h2 | h3
      · exact hnot_w.1 (D.vertex_injective (h1.symm.trans htw))
      · exact hnot_w.2 (D.vertex_injective (h2.symm.trans htw))
      · exact D.vertex_notMem_interior hadj w (by change pw ∈ _; rw [← htw]; exact h3)
    · intro t ht
      rw [hev_eq]
      exact ⟨fun h => D.vertex_notMem_interior hadj u (by
          change pu ∈ _; rw [← h]; exact hint_of_Ioo t ht),
        fun h => D.vertex_notMem_interior hadj v (by
          change pv ∈ _; rw [← h]; exact hint_of_Ioo t ht)⟩
    · intro s hs t ht
      rw [hev_eq]
      constructor <;> intro heq
      · have hz_uw : segPt pu pw s ∈ routeInterior (D.route huw) :=
          (mem_routeInterior_iff_onOpenSeg_of_bends_zero D huw hbf_uw _).mpr
            ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, rfl⟩)
        rcases hpt_or_int t ht with h1 | h2 | h3
        · exact D.vertex_notMem_interior huw p.1 ((heq.trans h1) ▸ hz_uw)
        · exact D.vertex_notMem_interior huw p.2 ((heq.trans h2) ▸ hz_uw)
        · apply huncross
          refine (memberInvolvedInCrossing_iff D w).mpr ⟨p.1, p.2, hadj,
            (memberCrossesEdge_iff D w hadj).mpr ⟨u, huw.symm, ?_, segPt pu pw s, ?_,
              heq.symm ▸ h3⟩⟩
          · rw [hq, Sym2.eq_swap]; exact hne_uw.symm
          · rw [D.route_symm huw, routeInterior_reverse]; exact hz_uw
      · have hz_vw : segPt pv pw s ∈ routeInterior (D.route hvw) :=
          (mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvw hbf_vw _).mpr
            ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, rfl⟩)
        rcases hpt_or_int t ht with h1 | h2 | h3
        · exact D.vertex_notMem_interior hvw p.1 ((heq.trans h1) ▸ hz_vw)
        · exact D.vertex_notMem_interior hvw p.2 ((heq.trans h2) ▸ hz_vw)
        · apply huncross
          refine (memberInvolvedInCrossing_iff D w).mpr ⟨p.1, p.2, hadj,
            (memberCrossesEdge_iff D w hadj).mpr ⟨v, hvw.symm, ?_, segPt pv pw s, ?_,
              heq.symm ▸ h3⟩⟩
          · rw [hq, Sym2.eq_swap]; exact hne_vw.symm
          · rw [D.route_symm hvw, routeInterior_reverse]; exact hz_vw
  -- Separate `OtherSegs` into disjoint-from-`pu` / disjoint-from-`pv` vs endpoint-at-`pu`/`pv`.
  let DisjU : Finset (ℂ × ℂ) := OtherSegs.filter fun seg => seg.1 ≠ pu ∧ seg.2 ≠ pu
  let DisjV : Finset (ℂ × ℂ) := OtherSegs.filter fun seg => seg.1 ≠ pv ∧ seg.2 ≠ pv
  have hDisjU_pos : ∀ seg ∈ DisjU, ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖segPt pu pw s - segPt seg.1 seg.2 t‖ := by
    intro seg hseg
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hseg
    obtain ⟨_, hnot_w, hnot_oo, hnot_int⟩ := hOther_spec seg hmem
    refine exists_seg_seg_dist_pos fun s hs t ht heq => ?_
    by_cases hs0 : s = 0
    · rw [hs0, segPt_zero] at heq
      by_cases ht0 : t = 0
      · rw [ht0, segPt_zero] at heq; exact h1 heq.symm
      · by_cases ht1 : t = 1
        · rw [ht1, segPt_one] at heq; exact h2 heq.symm
        · exact (hnot_oo t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).1 heq.symm
    · by_cases hs1 : s = 1
      · rw [hs1, segPt_one] at heq; exact hnot_w t ht heq.symm
      · exact (hnot_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ t ht).1 heq
  have hDisjV_pos : ∀ seg ∈ DisjV, ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖segPt pv pw s - segPt seg.1 seg.2 t‖ := by
    intro seg hseg
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hseg
    obtain ⟨_, hnot_w, hnot_oo, hnot_int⟩ := hOther_spec seg hmem
    refine exists_seg_seg_dist_pos fun s hs t ht heq => ?_
    by_cases hs0 : s = 0
    · rw [hs0, segPt_zero] at heq
      by_cases ht0 : t = 0
      · rw [ht0, segPt_zero] at heq; exact h1 heq.symm
      · by_cases ht1 : t = 1
        · rw [ht1, segPt_one] at heq; exact h2 heq.symm
        · exact (hnot_oo t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).2 heq.symm
    · by_cases hs1 : s = 1
      · rw [hs1, segPt_one] at heq; exact hnot_w t ht heq.symm
      · exact (hnot_int s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ t ht).2 heq
  let OtherVerts : Finset V := Finset.univ.filter fun x => x ≠ u ∧ x ≠ v ∧ x ≠ w
  have hVertU_pos : ∀ x ∈ OtherVerts, ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖segPt pu pw s - D.vertex x‖ := by
    intro x hx
    obtain ⟨_, hxu, _, hxw⟩ := Finset.mem_filter.mp hx
    refine exists_pt_seg_dist_pos fun s hs heq => ?_
    by_cases hs0 : s = 0
    · rw [hs0, segPt_zero] at heq; exact hxu (D.vertex_injective heq.symm)
    · by_cases hs1 : s = 1
      · rw [hs1, segPt_one] at heq; exact hxw (D.vertex_injective heq.symm)
      · exact D.vertex_notMem_interior huw x
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D huw hbf_uw _).mpr
            ((onOpenSeg_iff _ _ _).mpr ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),
              lt_of_le_of_ne hs.2 hs1⟩, heq⟩))
  have hVertV_pos : ∀ x ∈ OtherVerts, ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖segPt pv pw s - D.vertex x‖ := by
    intro x hx
    obtain ⟨_, _, hxv, hxw⟩ := Finset.mem_filter.mp hx
    refine exists_pt_seg_dist_pos fun s hs heq => ?_
    by_cases hs0 : s = 0
    · rw [hs0, segPt_zero] at heq; exact hxv (D.vertex_injective heq.symm)
    · by_cases hs1 : s = 1
      · rw [hs1, segPt_one] at heq; exact hxw (D.vertex_injective heq.symm)
      · exact D.vertex_notMem_interior hvw x
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvw hbf_vw _).mpr
            ((onOpenSeg_iff _ _ _).mpr ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),
              lt_of_le_of_ne hs.2 hs1⟩, heq⟩))
  obtain ⟨δ1, hδ1, hδ1_le⟩ := exists_pos_le_all DisjU
    (fun seg => if h : seg ∈ DisjU then Classical.choose (hDisjU_pos seg h) else 1)
    (fun seg h => by simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (hDisjU_pos seg h)).1)
  obtain ⟨δ2, hδ2, hδ2_le⟩ := exists_pos_le_all DisjV
    (fun seg => if h : seg ∈ DisjV then Classical.choose (hDisjV_pos seg h) else 1)
    (fun seg h => by simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (hDisjV_pos seg h)).1)
  obtain ⟨δ3, hδ3, hδ3_le⟩ := exists_pos_le_all OtherVerts
    (fun x => if h : x ∈ OtherVerts then Classical.choose (hVertU_pos x h) else 1)
    (fun x h => by simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (hVertU_pos x h)).1)
  obtain ⟨δ4, hδ4, hδ4_le⟩ := exists_pos_le_all OtherVerts
    (fun x => if h : x ∈ OtherVerts then Classical.choose (hVertV_pos x h) else 1)
    (fun x h => by simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (hVertV_pos x h)).1)
  let δmin := min (min δ1 δ2) (min δ3 δ4)
  have hδmin_pos : 0 < δmin := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
  -- Finite set of bad `ε` where ray `pu → w_ε` or `pv → w_ε` aligns with an incident segment.
  let badRoot : ℂ → ℂ → ℝ := fun base q =>
    -cross2 (pw - base) (q - base) / cross2 dir (q - base)
  let BadPts : Finset ℂ := OtherSegs.image Prod.fst ∪ OtherSegs.image Prod.snd
  let BadEps : Finset ℝ := BadPts.image (badRoot pu) ∪ BadPts.image (badRoot pv)
  let epsBound : ℝ := min (1 / 2) (δmin / (‖dir‖ + 1))
  have hepsBound_pos : 0 < epsBound := lt_min (by norm_num) (div_pos hδmin_pos (by positivity))
  obtain ⟨ε, hε_Ioo, hε_notBad⟩ := (Set.Ioo_infinite hepsBound_pos).exists_notMem_finset BadEps
  have hε_half : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨hε_Ioo.1, hε_Ioo.2.trans_le (min_le_left _ _)⟩
  have hε_norm : ε * ‖dir‖ < δmin := by
    have hlt : ε < δmin / (‖dir‖ + 1) := hε_Ioo.2.trans_le (min_le_right _ _)
    have hden : 0 < ‖dir‖ + 1 := by positivity
    have hmul : ε * (‖dir‖ + 1) < δmin := (lt_div_iff₀ hden).mp hlt
    nlinarith [hε_Ioo.1]
  set wε : ℂ := pw + ε • dir
  obtain ⟨hwε_ne_pu, hwε_ne_pv, hwε_ne_pw, hwε_noncol, hown_disj⟩ := hnew_disj_own ε hε_half
  -- Key perturbation avoidance: `segPt c wε s` (`s ∈ (0, 1]`, `c ∈ {pu, pv}`) misses
  -- `OtherSegs` and `OtherVerts`.
  have hseg_shift : ∀ (c : ℂ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ‖segPt c wε s - segPt c pw s‖ < δmin := fun c s hs => by
    have hdiff : segPt c wε s - segPt c pw s = (s * ε) • dir := by
      simp only [wε, segPt_eq, Complex.real_smul]; push_cast; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hε_Ioo.1.le)]
    calc s * ε * ‖dir‖ = s * (ε * ‖dir‖) := by ring
      _ ≤ 1 * (ε * ‖dir‖) :=
        mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hε_Ioo.1.le (norm_nonneg _))
      _ < δmin := by linarith
  have hnot_bad_ray : ∀ (base q : ℂ), base = pu ∨ base = pv → q ∈ BadPts → q ≠ base →
      cross2 (wε - base) (q - base) ≠ 0 := by
    intro base q hbase hq hqne hcr
    have hlin : cross2 (wε - base) (q - base) =
        cross2 (pw - base) (q - base) + ε * cross2 dir (q - base) := by
      simp only [wε, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; ring
    rw [hlin] at hcr
    have hdir_ne : cross2 dir (q - base) ≠ 0 := by
      intro hd
      have hpw0 : cross2 (pw - base) (q - base) = 0 := by
        rw [hd, mul_zero, add_zero] at hcr; exact hcr
      have hcd : cross2 (pw - base) dir ≠ 0 := by rcases hbase with rfl | rfl <;> assumption
      exact sub_ne_zero.mpr hqne (eq_zero_of_cross2_eq_zero_of_cross2_ne_zero hcd hpw0 hd)
    have hε_eq : ε = badRoot base q := by
      dsimp only [badRoot]
      rw [eq_div_iff hdir_ne]; linarith
    apply hε_notBad
    rw [hε_eq]
    rcases hbase with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hnew_miss_otherSeg : ∀ seg ∈ OtherSegs, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      segPt pu wε s ≠ segPt seg.1 seg.2 t ∧ segPt pv wε s ≠ segPt seg.1 seg.2 t := by
    intro seg hseg s hs t ht
    obtain ⟨hne_seg, _, _, _⟩ := hOther_spec seg hseg
    have hmiss : ∀ (base : ℂ) (hbase : base = pu ∨ base = pv),
        (seg.1 ≠ base ∧ seg.2 ≠ base →
          δmin ≤ ‖segPt base pw s - segPt seg.1 seg.2 t‖) →
        segPt base wε s ≠ segPt seg.1 seg.2 t := by
      intro base hbase hdisj heq
      by_cases hend : seg.1 ≠ base ∧ seg.2 ≠ base
      · have hdist := hdisj hend
        have hlt := hseg_shift base s ⟨hs.1.le, hs.2⟩
        have htri : ‖segPt base pw s - segPt seg.1 seg.2 t‖ =
            ‖segPt base wε s - segPt base pw s‖ := by rw [← heq, norm_sub_rev]
        linarith
      · push Not at hend
        have hmem1 : seg.1 ∈ BadPts :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨seg, hseg, rfl⟩)
        have hmem2 : seg.2 ∈ BadPts :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨seg, hseg, rfl⟩)
        by_cases h1 : seg.1 = base
        · have hne2 : seg.2 ≠ base := h1 ▸ hne_seg.symm
          have hveq : s • (wε - base) = t • (seg.2 - base) := by
            rw [h1, segPt_eq, segPt_eq] at heq; exact add_left_cancel heq
          have hcr : s * cross2 (wε - base) (seg.2 - base) = 0 := by
            have : cross2 (s • (wε - base)) (seg.2 - base) = 0 := by
              rw [hveq, cross2_smul_left, cross2_self, mul_zero]
            rwa [cross2_smul_left] at this
          exact (mul_ne_zero hs.1.ne' (hnot_bad_ray base seg.2 hbase hmem2 hne2)) hcr
        · have h2 : seg.2 = base := hend h1
          have hveq : s • (wε - base) = (1 - t) • (seg.1 - base) := by
            rw [h2, segPt_eq, segPt_eq] at heq
            have : seg.1 + t • (base - seg.1) = base + (1 - t) • (seg.1 - base) := by
              simp only [sub_smul, one_smul, smul_sub]; ring
            rw [this] at heq; exact add_left_cancel heq
          have hcr : s * cross2 (wε - base) (seg.1 - base) = 0 := by
            have : cross2 (s • (wε - base)) (seg.1 - base) = 0 := by
              rw [hveq, cross2_smul_left, cross2_self, mul_zero]
            rwa [cross2_smul_left] at this
          exact (mul_ne_zero hs.1.ne' (hnot_bad_ray base seg.1 hbase hmem1 h1)) hcr
    refine ⟨hmiss pu (Or.inl rfl) fun hend => ?_, hmiss pv (Or.inr rfl) fun hend => ?_⟩
    · have hm : seg ∈ DisjU := Finset.mem_filter.mpr ⟨hseg, hend⟩
      have h1 := hδ1_le seg hm; simp only [hm, ↓reduceDIte] at h1
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (h1.trans ((Classical.choose_spec (hDisjU_pos seg hm)).2 s ⟨hs.1.le, hs.2⟩ t ht))
    · have hm : seg ∈ DisjV := Finset.mem_filter.mpr ⟨hseg, hend⟩
      have h1 := hδ2_le seg hm; simp only [hm, ↓reduceDIte] at h1
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (h1.trans ((Classical.choose_spec (hDisjV_pos seg hm)).2 s ⟨hs.1.le, hs.2⟩ t ht))
  have hnew_miss_vert : ∀ x : V, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      segPt pu wε s ≠ D.vertex x ∧ segPt pv wε s ≠ D.vertex x := by
    intro x s hs
    by_cases hxu : x = u
    · subst hxu
      refine ⟨fun h => hwε_ne_pu ?_, fun h => ?_⟩
      · rw [segPt_eq] at h
        have : s • (wε - pu) = 0 := by linear_combination h
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left hs.1.ne')
      · have hcr : cross2 (wε - pu) (pv - pu) = 0 := by
          have h1 : segPt pv wε s = pu := h
          rw [segPt_eq] at h1
          have h2 : s • (wε - pu) = (s - 1) • (pv - pu) := by
            simp only [Complex.real_smul] at h1 ⊢; push_cast; linear_combination h1
          have h3 : cross2 (s • (wε - pu)) (pv - pu) = 0 := by
            rw [h2, cross2_smul_left, cross2_self, mul_zero]
          rw [cross2_smul_left] at h3
          exact (mul_eq_zero.mp h3).resolve_left hs.1.ne'
        exact hwε_noncol hcr
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨fun h => ?_, fun h => hwε_ne_pv ?_⟩
        · have hcr : cross2 (wε - pu) (pv - pu) = 0 := by
            rw [segPt_eq] at h
            have h2 : s • (wε - pu) = pv - pu := by linear_combination h
            have h3 : cross2 (s • (wε - pu)) (pv - pu) = 0 := by
              rw [h2, cross2_self]
            rw [cross2_smul_left] at h3
            exact (mul_eq_zero.mp h3).resolve_left hs.1.ne'
          exact hwε_noncol hcr
        · rw [segPt_eq] at h
          have : s • (wε - pv) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left hs.1.ne')
      · by_cases hxw : x = w
        · subst hxw
          have h1 := hown_disj s hs 1 (Set.right_mem_Icc.mpr zero_le_one)
          rw [segPt_one, segPt_one] at h1
          exact ⟨h1.1, h1.2.2.1⟩
        · have hxmem : x ∈ OtherVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hxv, hxw⟩
          constructor <;> intro heq
          · have h1 := hδ3_le x hxmem; simp only [hxmem, ↓reduceDIte] at h1
            have hdist : δmin ≤ ‖segPt pu pw s - D.vertex x‖ :=
              ((min_le_right _ _).trans (min_le_left _ _)).trans
                (h1.trans ((Classical.choose_spec (hVertU_pos x hxmem)).2 s ⟨hs.1.le, hs.2⟩))
            have hlt := hseg_shift pu s ⟨hs.1.le, hs.2⟩
            rw [← heq, norm_sub_rev] at hdist; linarith
          · have h1 := hδ4_le x hxmem; simp only [hxmem, ↓reduceDIte] at h1
            have hdist : δmin ≤ ‖segPt pv pw s - D.vertex x‖ :=
              ((min_le_right _ _).trans (min_le_right _ _)).trans
                (h1.trans ((Classical.choose_spec (hVertV_pos x hxmem)).2 s ⟨hs.1.le, hs.2⟩))
            have hlt := hseg_shift pv s ⟨hs.1.le, hs.2⟩
            rw [← heq, norm_sub_rev] at hdist; linarith
  -- No point of `(pu, wε]` or `(pv, wε]` lies in `routeInterior (D.route hxy)` for ANY edge `hxy`.
  have hnew_miss_route : ∀ {x y : V} (hxy : G.Adj x y) (s : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 →
      segPt pu wε s ∉ routeInterior (D.route hxy) ∧
      segPt pv wε s ∉ routeInterior (D.route hxy) := by
    intro x y hxy s hs
    by_cases he_uw : s(x, y) = s(u, w)
    · have hint_eq : routeInterior (D.route hxy) = routeInterior (D.route huw) := by
        rcases Sym2.eq_iff.mp he_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [D.route_symm huw, routeInterior_reverse]
      rw [hint_eq, mem_routeInterior_iff_onOpenSeg_of_bends_zero D huw hbf_uw,
        mem_routeInterior_iff_onOpenSeg_of_bends_zero D huw hbf_uw]
      constructor <;> intro h <;>
      · obtain ⟨t, ht, hteq⟩ := (onOpenSeg_iff _ _ _).mp h
        have hdis := hown_disj s hs t ⟨ht.1.le, ht.2.le⟩
        first | exact hdis.1 hteq.symm | exact hdis.2.2.1 hteq.symm
    · by_cases he_vw : s(x, y) = s(v, w)
      · have hint_eq : routeInterior (D.route hxy) = routeInterior (D.route hvw) := by
          rcases Sym2.eq_iff.mp he_vw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · rw [D.route_symm hvw, routeInterior_reverse]
        rw [hint_eq, mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvw hbf_vw,
          mem_routeInterior_iff_onOpenSeg_of_bends_zero D hvw hbf_vw]
        constructor <;> intro h <;>
        · obtain ⟨t, ht, hteq⟩ := (onOpenSeg_iff _ _ _).mp h
          have hdis := hown_disj s hs t ⟨ht.1.le, ht.2.le⟩
          first | exact hdis.2.1 hteq.symm | exact hdis.2.2.2 hteq.symm
      · let e0 : G.edgeSet := ⟨s(x, y), hxy⟩
        have he_mem : e0 ∈ otherEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_uw, he_vw⟩
        have hq : s((Quot.out e0.1).1, (Quot.out e0.1).2) = s(x, y) := Quot.out_eq e0.1
        have hadj0 : G.Adj (Quot.out e0.1).1 (Quot.out e0.1).2 := by
          change s((Quot.out e0.1).1, (Quot.out e0.1).2) ∈ G.edgeSet; rw [hq]; exact hxy
        have hint_eq : routeInterior (D.route hxy) = routeInterior (D.route hadj0) := by
          generalize Quot.out e0.1 = pr at hq hadj0 ⊢
          rcases pr with ⟨p1, p2⟩
          rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · rw [D.route_symm hxy, routeInterior_reverse]
        rw [hint_eq]
        constructor <;> intro hz <;>
        · obtain ⟨k, t, ht, _, _, hev⟩ := (mem_routeInterior_iff _ _).mp hz
          have hseg_mem : ((D.route hadj0).point k.castSucc, (D.route hadj0).point k.succ) ∈
              OtherSegs :=
            Finset.mem_biUnion.mpr ⟨e0, he_mem, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
          rw [Route.eval, ← segPt_eq_lineMap] at hev
          have hdis := hnew_miss_otherSeg _ hseg_mem s hs t ht
          first | exact hdis.1 hev.symm | exact hdis.2 hev.symm
  -- Assemble the extended drawing `D' : PolylineDrawing (addType2Vertex G u v)`.
  let route' : ∀ ⦃a b : Option V⦄, (addType2Vertex G u v).Adj a b → Route := fun a b h =>
    match a, b, h with
    | some x, some y, h => D.route h
    | none, some y, _ => Route.line wε (D.vertex y)
    | some x, none, _ => Route.line (D.vertex x) wε
    | none, none, h => False.elim h
  let vert' : Option V → ℂ := Option.elim' wε D.vertex
  have hne_c : ∀ {y : V}, y = u ∨ y = v → wε ≠ D.vertex y := fun {y} hy => by
    rcases hy with rfl | rfl <;> assumption
  let D' : PolylineDrawing (addType2Vertex G u v) :=
    { vertex := vert'
      route := route'
      vertex_injective := fun a b h => by
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some y =>
            exfalso
            have h1 := (hnew_miss_vert y 1 (Set.right_mem_Ioc.mpr zero_lt_one)).1
            rw [segPt_one] at h1; exact h1 h
        | some x =>
          cases b with
          | none =>
            exfalso
            have h1 := (hnew_miss_vert x 1 (Set.right_mem_Ioc.mpr zero_lt_one)).1
            rw [segPt_one] at h1; exact h1 h.symm
          | some y => exact congrArg some (D.vertex_injective h)
      route_start := fun {a b} h => by
        cases a <;> cases b
        · exact False.elim h
        · rfl
        · rfl
        · exact D.route_start h
      route_finish := fun {a b} h => by
        cases a <;> cases b
        · exact False.elim h
        · rfl
        · rfl
        · exact D.route_finish h
      route_symm := fun {a b} h => by
        cases a <;> cases b
        · exact False.elim h
        · exact (route_line_reverse _ _).symm
        · exact (route_line_reverse _ _).symm
        · exact D.route_symm h
      route_simple := fun {a b} h => by
        cases a <;> cases b
        · exact False.elim h
        · exact Route.isSimple_line (hne_c h)
        · exact Route.isSimple_line (hne_c h).symm
        · exact D.route_simple h
      route_noCollinear := fun {a b} h => by
        cases a <;> cases b
        · exact False.elim h
        · exact noCollinearBend_line _ _
        · exact noCollinearBend_line _ _
        · exact D.route_noCollinear h
      vertex_notMem_interior := fun {a b} h z => by
        cases a with
        | none =>
          cases b with
          | none => exact False.elim h
          | some y =>
            intro hz
            rw [show route' h = Route.line wε (D.vertex y) from rfl,
              mem_routeInterior_line_iff] at hz
            obtain ⟨t, ht, htz⟩ := (onOpenSeg_iff _ _ _).mp hz
            have htz' : segPt (D.vertex y) wε (1 - t) = vert' z := by
              rw [segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub, ← segPt_eq_lineMap]; exact htz
            cases z with
            | none =>
              have hne := hne_c h
              rw [segPt_eq] at htz
              change _ = wε at htz
              have : t • (D.vertex y - wε) = 0 := by
                simp only [Complex.real_smul] at htz ⊢; linear_combination htz
              exact sub_ne_zero.mpr hne.symm ((smul_eq_zero.mp this).resolve_left ht.1.ne')
            | some x =>
              rcases h with rfl | rfl
              · exact (hnew_miss_vert x (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 htz'
              · exact (hnew_miss_vert x (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 htz'
        | some x =>
          cases b with
          | none =>
            intro hz
            rw [show route' h = Route.line (D.vertex x) wε from rfl,
              mem_routeInterior_line_iff] at hz
            obtain ⟨t, ht, htz⟩ := (onOpenSeg_iff _ _ _).mp hz
            cases z with
            | none =>
              have hne := hne_c h
              rw [segPt_eq] at htz
              change _ = wε at htz
              have : (1 - t) • (D.vertex x - wε) = 0 := by
                simp only [Complex.real_smul] at htz ⊢; push_cast at htz ⊢; linear_combination htz
              exact sub_ne_zero.mpr hne.symm
                ((smul_eq_zero.mp this).resolve_left (by linarith [ht.2]))
            | some q =>
              rcases h with rfl | rfl
              · exact (hnew_miss_vert q t ⟨ht.1, ht.2.le⟩).1 htz
              · exact (hnew_miss_vert q t ⟨ht.1, ht.2.le⟩).2 htz
          | some y =>
            cases z with
            | none =>
              have h1 := (hnew_miss_route h 1 (Set.right_mem_Ioc.mpr zero_lt_one)).1
              rwa [segPt_one] at h1
            | some q => exact D.vertex_notMem_interior h q }
  -- Helper: any new edge `(none, some c)` / `(some c, none)` is disjoint from every other edge's
  -- interior in `D'`.
  have hnew_no_cross : ∀ {c : V} (hc : c = u ∨ c = v) {a b : Option V}
      (hab : (addType2Vertex G u v).Adj a b), s(none, some c) ≠ s(a, b) →
      ∀ z, z ∈ routeInterior (Route.line (D.vertex c) wε) → z ∈ routeInterior (D'.route hab) →
        False := by
    intro c hc a b hab hne z hz1 hz2
    obtain ⟨s, hs, rfl⟩ := (onOpenSeg_iff _ _ _).mp (mem_routeInterior_line_iff.mp hz1)
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hab
      | some y =>
        rw [show D'.route hab = Route.line wε (D.vertex y) from rfl,
          mem_routeInterior_line_iff] at hz2
        obtain ⟨t, ht, hteq⟩ := (onOpenSeg_iff _ _ _).mp hz2
        have hcy : c ≠ y := fun h => hne (by rw [h])
        have hteq' : segPt (D.vertex y) wε (1 - t) = segPt (D.vertex c) wε s := by
          rw [segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub, ← segPt_eq_lineMap]; exact hteq
        have hcol : cross2 (wε - pu) (pv - pu) = 0 := by
          rcases hc with rfl | rfl <;> rcases hab with rfl | rfl
          · exact (hcy rfl).elim
          · rw [segPt_eq, segPt_eq] at hteq'
            have h2 : (1 - s - t) • (wε - pu) = -t • (pv - pu) := by
              dsimp only [pu, pv] at hteq' ⊢
              simp only [Complex.real_smul] at hteq' ⊢; push_cast at hteq' ⊢
              linear_combination hteq'
            have h3 : (1 - s - t) * cross2 (wε - pu) (pv - pu) = 0 := by
              have : cross2 ((1 - s - t) • (wε - pu)) (pv - pu) = 0 := by
                rw [h2, cross2_smul_left, cross2_self, mul_zero]
              rwa [cross2_smul_left] at this
            by_cases hst : 1 - s - t = 0
            · have : -t • (pv - pu) = 0 := by rw [← h2, hst, zero_smul]
              exact (sub_ne_zero.mpr hpuv.symm ((smul_eq_zero.mp this).resolve_left
                (neg_ne_zero.mpr ht.1.ne'))).elim
            · exact (mul_eq_zero.mp h3).resolve_left hst
          · rw [segPt_eq, segPt_eq] at hteq'
            have h2 : (t - (1 - s)) • (wε - pu) = -(1 - s) • (pv - pu) := by
              dsimp only [pu, pv] at hteq' ⊢
              simp only [Complex.real_smul] at hteq' ⊢; push_cast at hteq' ⊢
              linear_combination -hteq'
            have h3 : (t - (1 - s)) * cross2 (wε - pu) (pv - pu) = 0 := by
              have : cross2 ((t - (1 - s)) • (wε - pu)) (pv - pu) = 0 := by
                rw [h2, cross2_smul_left, cross2_self, mul_zero]
              rwa [cross2_smul_left] at this
            by_cases hst : t - (1 - s) = 0
            · have : -(1 - s) • (pv - pu) = 0 := by rw [← h2, hst, zero_smul]
              exact (sub_ne_zero.mpr hpuv.symm ((smul_eq_zero.mp this).resolve_left
                (neg_ne_zero.mpr (by linarith [hs.2])))).elim
            · exact (mul_eq_zero.mp h3).resolve_left hst
          · exact (hcy rfl).elim
        exact hwε_noncol hcol
    | some x =>
      cases b with
      | none =>
        have hne' : s(none, some c) ≠ s(none, some x) := by
          rwa [Sym2.eq_swap (a := some x) (b := none)] at hne
        rw [D'.route_symm hab.symm, routeInterior_reverse] at hz2
        -- Wait: `hab.symm : Adj none (some x)`, `D'.route_symm hab.symm` says
        -- `D'.route hab = (D'.route hab.symm).reverse`.
        rw [show D'.route hab.symm = Route.line wε (D.vertex x) from rfl,
          mem_routeInterior_line_iff] at hz2
        obtain ⟨t, ht, hteq⟩ := (onOpenSeg_iff _ _ _).mp hz2
        have hcx : c ≠ x := fun h => hne' (by rw [h])
        have hteq' : segPt (D.vertex x) wε (1 - t) = segPt (D.vertex c) wε s := by
          rw [segPt_eq_lineMap, AffineMap.lineMap_apply_one_sub, ← segPt_eq_lineMap]; exact hteq
        have hcol : cross2 (wε - pu) (pv - pu) = 0 := by
          rcases hc with rfl | rfl <;> rcases hab with rfl | rfl
          · exact (hcx rfl).elim
          · rw [segPt_eq, segPt_eq] at hteq'
            have h2 : (1 - s - t) • (wε - pu) = -t • (pv - pu) := by
              dsimp only [pu, pv] at hteq' ⊢
              simp only [Complex.real_smul] at hteq' ⊢; push_cast at hteq' ⊢
              linear_combination hteq'
            have h3 : (1 - s - t) * cross2 (wε - pu) (pv - pu) = 0 := by
              have : cross2 ((1 - s - t) • (wε - pu)) (pv - pu) = 0 := by
                rw [h2, cross2_smul_left, cross2_self, mul_zero]
              rwa [cross2_smul_left] at this
            by_cases hst : 1 - s - t = 0
            · have : -t • (pv - pu) = 0 := by rw [← h2, hst, zero_smul]
              exact (sub_ne_zero.mpr hpuv.symm ((smul_eq_zero.mp this).resolve_left
                (neg_ne_zero.mpr ht.1.ne'))).elim
            · exact (mul_eq_zero.mp h3).resolve_left hst
          · rw [segPt_eq, segPt_eq] at hteq'
            have h2 : (t - (1 - s)) • (wε - pu) = -(1 - s) • (pv - pu) := by
              dsimp only [pu, pv] at hteq' ⊢
              simp only [Complex.real_smul] at hteq' ⊢; push_cast at hteq' ⊢
              linear_combination -hteq'
            have h3 : (t - (1 - s)) * cross2 (wε - pu) (pv - pu) = 0 := by
              have : cross2 ((t - (1 - s)) • (wε - pu)) (pv - pu) = 0 := by
                rw [h2, cross2_smul_left, cross2_self, mul_zero]
              rwa [cross2_smul_left] at this
            by_cases hst : t - (1 - s) = 0
            · have : -(1 - s) • (pv - pu) = 0 := by rw [← h2, hst, zero_smul]
              exact (sub_ne_zero.mpr hpuv.symm ((smul_eq_zero.mp this).resolve_left
                (neg_ne_zero.mpr (by linarith [hs.2])))).elim
            · exact (mul_eq_zero.mp h3).resolve_left hst
          · exact (hcx rfl).elim
        exact hwε_noncol hcol
      | some y =>
        rcases hc with rfl | rfl
        · exact (hnew_miss_route hab s ⟨hs.1, hs.2.le⟩).1 hz2
        · exact (hnew_miss_route hab s ⟨hs.1, hs.2.le⟩).2 hz2
  refine (hasBRACDrawing_iff _ _ _).mpr ⟨D', ?_, ?_, ?_⟩
  · rw [D'.isRAC_iff]
    intro a b a' b' h h' hne i j s t hs ht heq hi hj
    cases a with
    | none =>
      cases b with
      | none => exact False.elim h
      | some c =>
        exfalso
        have hi' : (D'.route h).eval i s ∈ routeInterior (Route.line (D.vertex c) wε) := by
          rw [← routeInterior_reverse, route_line_reverse]
          exact hi
        exact hnew_no_cross h h' hne _ hi' (heq ▸ hj)
    | some x =>
      cases b with
      | none =>
        exfalso
        rw [Sym2.eq_swap (a := some x) (b := none)] at hne
        exact hnew_no_cross h h' hne _ hi (heq ▸ hj)
      | some y =>
        cases a' with
        | none =>
          cases b' with
          | none => exact False.elim h'
          | some c =>
            exfalso
            have hj' : (D'.route h').eval j t ∈ routeInterior (Route.line (D.vertex c) wε) := by
              rw [← routeInterior_reverse, route_line_reverse]
              exact hj
            exact hnew_no_cross h' h hne.symm _ hj' (heq.symm ▸ hi)
        | some x' =>
          cases b' with
          | none =>
            exfalso
            exact hnew_no_cross h' h
              (by rw [Sym2.eq_swap (a := none) (b := some x')]; exact hne.symm) _ hj (heq.symm ▸ hi)
          | some y' =>
            have hne_xy : s(x, y) ≠ s(x', y') := fun hm =>
              hne (by change Sym2.map Option.some s(x, y) = Sym2.map Option.some s(x', y'); rw [hm])
            exact (D.isRAC_iff.mp hD.rac) h h' hne_xy i j s t hs ht heq hi hj
  · intro a b h
    cases a <;> cases b
    · exact False.elim h
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rw [hβ']; exact hD.edge_le h
  · have htot : D'.totalBends = D.totalBends := by
      rw [D'.totalBends_eq_sum, D.totalBends_eq_sum]
      let emb : G.edgeSet ↪ (addType2Vertex G u v).edgeSet :=
        ⟨fun e => ⟨Sym2.map Option.some e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ x y => exact he⟩,
         fun e₁ e₂ h => Subtype.ext (Sym2.map.injective (Option.some_injective V)
           (congrArg Subtype.val h))⟩
      have hzero : ∀ e : (addType2Vertex G u v).edgeSet,
          e ∉ Finset.univ.map emb → D'.edgeBends e = 0 := by
        rintro ⟨e, he⟩ hnot
        induction e using Sym2.ind with
        | _ a b =>
          have hab : (addType2Vertex G u v).Adj a b := he
          change D'.edgeBends ⟨s(a, b), hab⟩ = 0
          rw [D'.edgeBends_mk hab]
          cases a <;> cases b
          · exact False.elim hab
          · rfl
          · rfl
          · exfalso; apply hnot
            exact Finset.mem_map.mpr ⟨⟨s(_, _), hab⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
            (fun e _ hn => hzero e hn), Finset.sum_map]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := he
        have hxy' : (addType2Vertex G u v).Adj (some x) (some y) :=
          (addType2Vertex_adj_some_some G u v x y).mpr hxy
        change D'.edgeBends ⟨s(some x, some y), hxy'⟩ = D.edgeBends ⟨s(x, y), hxy⟩
        rw [D'.edgeBends_mk hxy', D.edgeBends_mk hxy]
    rw [htot]; exact hD.total_le


end Papers.arxiv_2308_10600
