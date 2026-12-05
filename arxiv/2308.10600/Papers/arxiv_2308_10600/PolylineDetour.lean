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

public import Papers.arxiv_2308_10600.Subdivision

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Polyline Detour Construction and Leaf Removal for RAC Drawings

Formalizes the geometric primitives of Section 4 of arXiv:2308.10600:

* **Generic perturbation** (`exists_pt_avoiding_lines`, `exists_pt_in_ball_avoiding`): picking
  a point inside an arbitrary open disk avoiding finitely many points, closed segments, and
  affine lines.
* **Observation 1 (`obs:fenleaves`, `main.tex:330`)**: degree-one (and degree-zero) vertices can
  be safely removed without affecting `HasBRACDrawing G b β`.
* **Lemma 2 (`lemma:polyline_construction`, `main.tex:402`)**:
  - `not_literal_polyline_construction`: counterexample showing that the literal "intersects
    precisely the line segments intersected by `L`, where each such segment is crossed precisely
    once and at a right angle" phrasing fails when `L` passes through a vertex separating two
    collinear boundary edges of a cycle enclosing `s`.
  - `reflection_jog_spec`: exact algebraic specification of the 3-bend right-triangle
    reflection jog `v₁ → v₂ → v₃` inside `closedBall x r`.

## Main definitions

* `ClosedSeg`: the closed straight-line segment `{z : ℂ | OnClosedSeg a b z}`.
* `reflJogPt`: the middle right-triangle vertex `x + (2 * r * dot2 u d) • d - r • u` of a
  3-bend orthogonal jog around an isolated transverse crossing.

## Main results

* `HasBRACDrawing.mono`, `HasBRACDrawing.induce`: monotonicity of `HasBRACDrawing`.
* `hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_zero`: isolated vertex removal.
* `hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_one`: Observation 1 (`obs:fenleaves`).
* `not_literal_polyline_construction`: counterexample to the literal phrasing of Lemma 2.
* `reflection_jog_spec`: exact algebraic properties of the 3-bend orthogonal jog.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

/-! ### 1. Generic Point Avoidance and Segment Compactness -/

/-- The closed straight-line segment between `a` and `b` in `ℂ`. -/
def ClosedSeg (a b : ℂ) : Set ℂ :=
  {z : ℂ | OnClosedSeg a b z}

/-- Membership characterization for `ClosedSeg`. -/
theorem mem_closedSeg_iff {a b z : ℂ} : z ∈ ClosedSeg a b ↔ OnClosedSeg a b z := by rfl

/-- `ClosedSeg a b` is the continuous image of `Set.Icc 0 1` under `segPt a b`. -/
theorem closedSeg_eq_image (a b : ℂ) : ClosedSeg a b = segPt a b '' Set.Icc (0 : ℝ) 1 := by
  ext z
  simp only [mem_closedSeg_iff, onClosedSeg_iff, Set.mem_image]

/-- `segPt a b` is continuous in its real parameter. -/
theorem continuous_segPt (a b : ℂ) : Continuous (segPt a b) := by
  have heq : segPt a b = fun t : ℝ => a + (t : ℂ) * (b - a) := by
    funext t; rw [segPt_eq, Complex.real_smul]
  rw [heq]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Every closed segment in `ℂ` is compact. -/
theorem isCompact_closedSeg (a b : ℂ) : IsCompact (ClosedSeg a b) := by
  rw [closedSeg_eq_image]
  exact isCompact_Icc.image (continuous_segPt a b)

/-- Every closed segment in `ℂ` is closed. -/
theorem isClosed_closedSeg (a b : ℂ) : IsClosed (ClosedSeg a b) :=
  (isCompact_closedSeg a b).isClosed

/-- A point outside a closed segment has strictly positive distance to every point of the
segment. -/
theorem exists_pos_dist_closedSeg {a b p : ℂ} (hp : ¬ OnClosedSeg a b p) :
    ∃ δ > 0, ∀ z : ℂ, ‖z - p‖ < δ → ¬ OnClosedSeg a b z := by
  have hopen : IsOpen (ClosedSeg a b)ᶜ := (isClosed_closedSeg a b).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  refine ⟨δ, hδ, fun z hz hmem => ?_⟩
  have hz' : z ∈ Metric.ball p δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  exact hball hz' hmem

/-- Two disjoint closed segments have strictly positive Euclidean separation. -/
theorem exists_pos_sep_closedSeg {a b c d : ℂ}
    (hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, segPt a b s ≠ segPt c d t) :
    ∃ ε > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ε ≤ ‖segPt a b s - segPt c d t‖ := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let f : ℝ × ℝ → ℝ := fun q => ‖segPt a b q.1 - segPt c d q.2‖
  have hf : Continuous f :=
    ((continuous_segPt a b).comp continuous_fst).sub
      ((continuous_segPt c d).comp continuous_snd) |>.norm
  obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hKne hf.continuousOn
  have hpos : 0 < f q₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj q₀.1 hq₀.1 q₀.2 hq₀.2))
  exact ⟨f q₀, hpos, fun s hs t ht => hmin (show (s, t) ∈ K from ⟨hs, ht⟩)⟩

/-- Inside any open disk `‖m - c‖ < δ` (`δ > 0`), there is a point `m` avoiding any finite family
of affine lines `{z | cross2 d (z - a) = 0}` (with `d ≠ 0`). -/
theorem exists_pt_avoiding_lines (c : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (L : Finset (ℂ × ℂ)) (hL : ∀ p ∈ L, p.2 ≠ 0) :
    ∃ m : ℂ, ‖m - c‖ < δ ∧ ∀ p ∈ L, cross2 p.2 (m - p.1) ≠ 0 := by
  classical
  set r : ℝ := min (δ / 4) 1
  have hr_pos : 0 < r := lt_min (by linarith) one_pos
  let γ : ℝ → ℂ := fun t => c + ((t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * Complex.I)
  have hbad_fin : ∀ p ∈ L, {t : ℝ | cross2 p.2 (γ t - p.1) = 0}.Finite := by
    intro p hp
    have hd : p.2 ≠ 0 := hL p hp
    have hquad : ∀ t : ℝ, cross2 p.2 (γ t - p.1) =
        p.2.re * t ^ 2 + (-p.2.im) * t + cross2 p.2 (c - p.1) := by
      intro t
      simp only [γ, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      ring
    have hcoeff : p.2.re ≠ 0 ∨ p.2.im ≠ 0 := by
      by_contra h; push Not at h
      exact hd (Complex.ext h.1 h.2)
    have hatmost2 : ∀ t₁ t₂ t₃ : ℝ,
        cross2 p.2 (γ t₁ - p.1) = 0 → cross2 p.2 (γ t₂ - p.1) = 0 →
        cross2 p.2 (γ t₃ - p.1) = 0 → t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
      intro t₁ t₂ t₃ h1 h2 h3
      rw [hquad] at h1 h2 h3
      by_contra hne; push Not at hne
      rcases hne with ⟨h12, h13, h23⟩
      have hd12 : p.2.re * (t₁ + t₂) - p.2.im = 0 := by
        have : (t₁ - t₂) * (p.2.re * (t₁ + t₂) - p.2.im) = 0 := by linear_combination h1 - h2
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
      have hd13 : p.2.re * (t₁ + t₃) - p.2.im = 0 := by
        have : (t₁ - t₃) * (p.2.re * (t₁ + t₃) - p.2.im) = 0 := by linear_combination h1 - h3
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
      have hre0 : p.2.re = 0 := by
        have : p.2.re * (t₂ - t₃) = 0 := by linear_combination hd12 - hd13
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h23)
      have him0 : p.2.im = 0 := by rw [hre0, zero_mul, zero_sub, neg_eq_zero] at hd12; exact hd12
      exact hcoeff.elim (fun h => h hre0) (fun h => h him0)
    by_cases h0 : ∃ t₁, cross2 p.2 (γ t₁ - p.1) = 0
    · obtain ⟨t₁, ht₁⟩ := h0
      by_cases h1 : ∃ t₂, t₂ ≠ t₁ ∧ cross2 p.2 (γ t₂ - p.1) = 0
      · obtain ⟨t₂, ht₂ne, ht₂⟩ := h1
        refine ((Set.finite_singleton t₁).union (Set.finite_singleton t₂)).subset ?_
        intro t ht
        rcases hatmost2 t₁ t₂ t ht₁ ht₂ ht with heq | heq | heq
        · exact absurd heq.symm ht₂ne
        · exact Or.inl heq.symm
        · exact Or.inr heq.symm
      · push Not at h1
        refine (Set.finite_singleton t₁).subset ?_
        intro t ht
        by_contra hne; exact h1 t hne ht
    · push Not at h0
      have : {t : ℝ | cross2 p.2 (γ t - p.1) = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h0
      rw [this]; exact Set.finite_empty
  have hunion_fin : (⋃ p ∈ (L : Set (ℂ × ℂ)), {t : ℝ | cross2 p.2 (γ t - p.1) = 0}).Finite :=
    L.finite_toSet.biUnion hbad_fin
  have hinf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr_pos
  obtain ⟨t, ht_oo, ht_good⟩ := (hinf.sdiff hunion_fin).nonempty
  refine ⟨γ t, ?_, ?_⟩
  · have hsub : γ t - c = (t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * Complex.I := by simp [γ]
    rw [hsub]
    have ht_le_1 : t ≤ 1 := ht_oo.2.le.trans (min_le_right _ _)
    have ht_le_d : t ≤ δ / 4 := ht_oo.2.le.trans (min_le_left _ _)
    have hnorm : ‖(t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * Complex.I‖ ≤
        ‖(t : ℂ)‖ + ‖((t ^ 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    have hn1 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht_oo.1.le]
    have hn2 : ‖((t ^ 2 : ℝ) : ℂ) * Complex.I‖ = t ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
    rw [hn1, hn2] at hnorm
    have hsq : t ^ 2 ≤ t := by nlinarith [ht_oo.1]
    linarith
  · intro p hp h0
    exact ht_good (Set.mem_biUnion hp h0)

/-- Variant of `exists_pt_avoiding_lines` that additionally avoids a finite set of points `S` and
a finite set of closed segments `E` not containing `c`. -/
theorem exists_pt_in_ball_avoiding (c : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ℂ) (hSc : ∀ s ∈ S, s ≠ c)
    (E : Finset (ℂ × ℂ)) (hEc : ∀ e ∈ E, ¬ OnClosedSeg e.1 e.2 c)
    (L : Finset (ℂ × ℂ)) (hL : ∀ p ∈ L, p.2 ≠ 0) :
    ∃ m : ℂ, ‖m - c‖ < δ ∧ m ≠ c ∧
      (∀ s ∈ S, m ≠ s) ∧
      (∀ e ∈ E, ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ OnClosedSeg e.1 e.2 (segPt c m t)) ∧
      (∀ p ∈ L, cross2 p.2 (m - p.1) ≠ 0) := by
  classical
  have hball_E : ∃ δE > 0, ∀ e ∈ E, ∀ z : ℂ, ‖z - c‖ < δE → ¬ OnClosedSeg e.1 e.2 z := by
    induction E using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert e E' he ih =>
      obtain ⟨δ₁, hδ₁, h1⟩ := exists_pos_dist_closedSeg (hEc e (Finset.mem_insert_self e E'))
      obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun e' he' => hEc e' (Finset.mem_insert_of_mem he'))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun e' he' z hz => ?_⟩
      rcases Finset.mem_insert.mp he' with rfl | he''
      · exact h1 z (hz.trans_le (min_le_left _ _))
      · exact h2 e' he'' z (hz.trans_le (min_le_right _ _))
  have hball_S : ∃ δS > 0, ∀ s ∈ S, δS ≤ ‖s - c‖ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert s S' hs ih =>
      have hspos : 0 < ‖s - c‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hSc s (Finset.mem_insert_self s S')))
      obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun s' hs' => hSc s' (Finset.mem_insert_of_mem hs'))
      refine ⟨min ‖s - c‖ δ₂, lt_min hspos hδ₂, fun s' hs' => ?_⟩
      rcases Finset.mem_insert.mp hs' with rfl | hs''
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h2 s' hs'')
  obtain ⟨δE, hδE, hE'⟩ := hball_E
  obtain ⟨δS, hδS, hS'⟩ := hball_S
  let L' : Finset (ℂ × ℂ) := insert (c, (1 : ℂ)) L
  have hL' : ∀ p ∈ L', p.2 ≠ 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact one_ne_zero
    · exact hL p hp'
  set δ' := min δ (min δE δS)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hδE hδS)
  obtain ⟨m, hm_dist, hm_lines⟩ := exists_pt_avoiding_lines c hδ' L' hL'
  have hm_ne_c : m ≠ c := by
    intro h
    have := hm_lines (c, 1) (Finset.mem_insert_self _ _)
    rw [h, sub_self] at this
    simp [cross2_eq] at this
  refine ⟨m, hm_dist.trans_le (min_le_left _ _), hm_ne_c, ?_, ?_, ?_⟩
  · intro s hs hms
    have h1 : ‖m - c‖ < δS :=
      hm_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : δS ≤ ‖s - c‖ := hS' s hs
    rw [hms] at h1; linarith
  · intro e he t ht
    have hdist : ‖segPt c m t - c‖ < δE := by
      have h1 : segPt c m t - c = t • (m - c) := by rw [segPt_eq]; ring
      rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
      have h2 : ‖m - c‖ < δE := hm_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [ht.1, ht.2, norm_nonneg (m - c)]
    exact hE' e he _ hdist
  · intro p hp
    exact hm_lines p (Finset.mem_insert_of_mem hp)

/-! ### 2. Monotonicity and Observation 1 (`obs:fenleaves`) -/

/-- `HasBRACDrawing` is monotone under spanning subgraph inclusion `H ≤ G`. -/
theorem HasBRACDrawing.mono {V : Type*} [Finite V] {H G : SimpleGraph V} {b : ℕ}
    {β : Sym2 V → Fin 4} (hle : H ≤ G) (hD : HasBRACDrawing G b β) :
    HasBRACDrawing H b β := by
  obtain ⟨D, hDrac⟩ := (hasBRACDrawing_iff _ _ _).mp hD
  exact (hasBRACDrawing_iff _ _ _).mpr ⟨D.mono hle, hDrac.mono hle⟩

/-- Every segment of a simple route with distinct endpoints is non-degenerate. -/
private theorem route_point_ne_of_isSimple {r : Route} (hr : r.IsSimple)
    (hstart_ne : r.start ≠ r.finish) (j : Fin r.segments) :
    r.point j.castSucc ≠ r.point j.succ := by
  intro heq
  have hev : r.eval j 0 = r.eval j 1 := by
    simp only [Route.eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, heq]
  rcases hr j j 0 1 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) hev with
    hpos | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [Route.position] at hpos
  · exact hstart_ne ((r.at_eq_start j (Set.left_mem_Icc.mpr zero_le_one) h0).symm.trans
      (hev.trans (r.at_eq_finish j (Set.right_mem_Icc.mpr zero_le_one) h1)))
  · exact hstart_ne ((r.at_eq_start j (Set.right_mem_Icc.mpr zero_le_one) h1).symm.trans
      (hev.symm.trans (r.at_eq_finish j (Set.left_mem_Icc.mpr zero_le_one) h0)))

/-- Helper: every point of a `Route` segment `r.eval i t` lies on `OnClosedSeg`. -/
private theorem route_eval_mem_onClosedSeg (r : Route) (i : Fin r.segments) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    OnClosedSeg (r.point i.castSucc) (r.point i.succ) (r.eval i t) := by
  rw [onClosedSeg_iff]
  exact ⟨t, ht, segPt_eq_lineMap _ _ t⟩

/-- Helper: extending a `PolylineDrawing` of `G.induce {v}ᶜ` by a single vertex `v` with at most
one neighbor (`deg v ≤ 1`) preserves `HasBRACDrawing G b β` without adding any bends. -/
private theorem hasBRACDrawing_extend_deg_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {b : ℕ} {β : Sym2 V → Fin 4}
    (v : V) (hdeg : ∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂)
    (hD₀ : HasBRACDrawing (G.induce ({v}ᶜ : Set V)) b (fun e => β (e.map Subtype.val))) :
    HasBRACDrawing G b β := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨D₀, hD₀brac⟩ := (hasBRACDrawing_iff _ _ _).mp hD₀
  -- Collect all segment endpoints of all edges in `D₀`
  let Vc := ({v}ᶜ : Set V)
  let adjPairs : Finset (Vc × Vc) := Finset.univ.filter fun p => G.Adj p.1.1 p.2.1
  -- Center `c`: the unique neighbor of `v` if one exists, else `0`.
  have hchoose : ∃ pos : ℂ,
      (∀ w : Vc, pos ≠ D₀.vertex w) ∧
      (∀ (x y : Vc) (hxy : G.Adj x.1 y.1), pos ∉ routeInterior (D₀.route hxy)) ∧
      (∀ (u : Vc), G.Adj v u.1 →
        (∀ w : Vc, ¬ OnOpenSeg (D₀.vertex u) pos (D₀.vertex w)) ∧
        (∀ (x y : Vc) (hxy : G.Adj x.1 y.1) (j : Fin (D₀.route hxy).segments) (s t : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          segPt (D₀.vertex u) pos s = (D₀.route hxy).eval j t →
          segPt (D₀.vertex u) pos s ∈ routeInterior (Route.line (D₀.vertex u) pos) →
          (D₀.route hxy).eval j t ∈ routeInterior (D₀.route hxy) → False)) := by
    by_cases hnbr : ∃ u : Vc, G.Adj v u.1
    · obtain ⟨u, huv⟩ := hnbr
      let c := D₀.vertex u
      let S : Finset ℂ := (Finset.univ.image D₀.vertex).erase c
      have hSc : ∀ s ∈ S, s ≠ c := fun s hs => (Finset.mem_erase.mp hs).1
      -- All closed segments of routes of `D₀` that do NOT contain `c`
      let allSegs : Finset (ℂ × ℂ) :=
        adjPairs.biUnion fun p =>
          if h : G.Adj p.1.1 p.2.1 then
            (Finset.univ : Finset (Fin (D₀.route h).segments)).image fun j =>
              ((D₀.route h).point j.castSucc, (D₀.route h).point j.succ)
          else ∅
      let E : Finset (ℂ × ℂ) := allSegs.filter fun e => ¬ OnClosedSeg e.1 e.2 c
      have hEc : ∀ e ∈ E, ¬ OnClosedSeg e.1 e.2 c := fun e he => (Finset.mem_filter.mp he).2
      -- Lines through `c` and every other vertex or segment endpoint
      let segPts : Finset ℂ :=
        S ∪ (allSegs.image Prod.fst ∪ allSegs.image Prod.snd) |>.erase c
      let L : Finset (ℂ × ℂ) := segPts.image fun q => (c, q - c)
      have hL : ∀ p ∈ L, p.2 ≠ 0 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact sub_ne_zero.mpr (Finset.mem_erase.mp hq).1
      obtain ⟨pos, _, hpos_ne_c, hpos_S, hpos_E, hpos_L⟩ :=
        exists_pt_in_ball_avoiding c one_pos S hSc E hEc L hL
      have hpos_ne : ∀ w : Vc, pos ≠ D₀.vertex w := by
        intro w hpw
        by_cases hwu : w = u
        · exact hpos_ne_c (by dsimp only [c]; rw [← hwu]; exact hpw)
        · have hmem : D₀.vertex w ∈ S :=
            Finset.mem_erase.mpr ⟨fun h => hwu (D₀.vertex_injective h),
              Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
          exact hpos_S _ hmem hpw
      have hseg_avoid : ∀ (x y : Vc) (hxy : G.Adj x.1 y.1) (j : Fin (D₀.route hxy).segments)
          (s t : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          segPt c pos s = (D₀.route hxy).eval j t →
          (D₀.route hxy).eval j t ∈ routeInterior (D₀.route hxy) → False := by
        intro x y hxy j s t hs ht heq _
        have hmem_all : ((D₀.route hxy).point j.castSucc, (D₀.route hxy).point j.succ) ∈
            allSegs := by
          refine Finset.mem_biUnion.mpr ⟨(x, y),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, ?_⟩
          simp only [hxy, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        by_cases hc_on : OnClosedSeg ((D₀.route hxy).point j.castSucc)
            ((D₀.route hxy).point j.succ) c
        · have hsf : (D₀.route hxy).start ≠ (D₀.route hxy).finish := by
            rw [D₀.route_start hxy, D₀.route_finish hxy]
            exact fun h => hxy.ne (congrArg Subtype.val (D₀.vertex_injective h))
          have hne_end : (D₀.route hxy).point j.castSucc ≠ (D₀.route hxy).point j.succ :=
            route_point_ne_of_isSimple (D₀.route_simple hxy) hsf j
          obtain ⟨q, hq_end, hq_ne_c, hcol_seg⟩ : ∃ q,
              (q = (D₀.route hxy).point j.castSucc ∨ q = (D₀.route hxy).point j.succ) ∧
              q ≠ c ∧ cross2 (q - c) ((D₀.route hxy).eval j t - c) = 0 := by
            obtain ⟨τ, _, hτ⟩ := (onClosedSeg_iff _ _ _).mp hc_on
            by_cases h1 : (D₀.route hxy).point j.castSucc ≠ c
            · refine ⟨(D₀.route hxy).point j.castSucc, Or.inl rfl, h1, ?_⟩
              have hdiff1 : (D₀.route hxy).point j.castSucc - c =
                  (-τ) • ((D₀.route hxy).point j.succ - (D₀.route hxy).point j.castSucc) := by
                rw [← hτ, segPt_eq, neg_smul]; ring
              have hdiff2 : (D₀.route hxy).eval j t - c =
                  (t - τ) • ((D₀.route hxy).point j.succ - (D₀.route hxy).point j.castSucc) := by
                simp only [Route.eval]
                rw [← hτ, ← segPt_eq_lineMap, segPt_eq, segPt_eq, sub_smul]; ring
              rw [hdiff1, hdiff2, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero,
                mul_zero]
            · push Not at h1
              have h2 : (D₀.route hxy).point j.succ ≠ c := by rw [← h1]; exact hne_end.symm
              refine ⟨(D₀.route hxy).point j.succ, Or.inr rfl, h2, ?_⟩
              have hdiff2 : (D₀.route hxy).eval j t - c =
                  t • ((D₀.route hxy).point j.succ - c) := by
                simp only [Route.eval]
                rw [← segPt_eq_lineMap, segPt_eq, h1]; ring
              rw [hdiff2, cross2_smul_right, cross2_self, mul_zero]
          have hq_memL : (c, q - c) ∈ L := by
            refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hq_ne_c,
              Finset.mem_union_right _ ?_⟩, rfl⟩
            rcases hq_end with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem_all, rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem_all, rfl⟩)
          have h0 : cross2 (q - c) (pos - c) = 0 := by
            rw [← heq, segPt_eq, add_sub_cancel_left, cross2_smul_right] at hcol_seg
            exact (mul_eq_zero.mp hcol_seg).resolve_left hs.1.ne'
          exact hpos_L (c, q - c) hq_memL h0
        · have hmemE : ((D₀.route hxy).point j.castSucc, (D₀.route hxy).point j.succ) ∈ E :=
            Finset.mem_filter.mpr ⟨hmem_all, hc_on⟩
          have hon : OnClosedSeg ((D₀.route hxy).point j.castSucc)
              ((D₀.route hxy).point j.succ) (segPt c pos s) := by
            rw [heq]; exact route_eval_mem_onClosedSeg (D₀.route hxy) j ht
          exact hpos_E _ hmemE s ⟨hs.1.le, hs.2⟩ hon
      refine ⟨pos, hpos_ne, ?_, ?_⟩
      · intro x y hxy hmem
        obtain ⟨j, t, ht, hns, hnf, heq⟩ := (mem_routeInterior_iff _ _).mp hmem
        exact hseg_avoid x y hxy j 1 t ⟨zero_lt_one, le_rfl⟩ ht
          (by rw [segPt_one]; exact heq.symm)
          ((mem_routeInterior_iff _ _).mpr ⟨j, t, ht, hns, hnf, rfl⟩)
      · intro u' hu'v
        have hu'eq : u' = u := Subtype.ext (hdeg u'.1 u.1 hu'v huv)
        rw [hu'eq]
        refine ⟨?_, ?_⟩
        · intro w hw
          obtain ⟨t, ht, htw⟩ := (onOpenSeg_iff _ _ _).mp hw
          by_cases hwu : w = u
          · rw [hwu] at htw
            rw [segPt_eq] at htw
            have h0 : t • (pos - D₀.vertex u) = 0 := by linear_combination htw
            exact hpos_ne_c (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ht.1.ne'))
          · have hmemS : D₀.vertex w ∈ S :=
              Finset.mem_erase.mpr ⟨fun h => hwu (D₀.vertex_injective h),
                Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
            have hmemL : (c, D₀.vertex w - c) ∈ L :=
              Finset.mem_image.mpr ⟨D₀.vertex w, Finset.mem_erase.mpr
                ⟨fun h => hwu (D₀.vertex_injective h), Finset.mem_union_left _ hmemS⟩, rfl⟩
            have h0 : cross2 (D₀.vertex w - c) (pos - c) = 0 := by
              have hsub : D₀.vertex w - c = t • (pos - c) := by
                rw [← htw, segPt_eq]; ring
              rw [hsub, cross2_smul_left, cross2_self, mul_zero]
            exact hpos_L _ hmemL h0
        · intro x y hxy j s t hs ht heq _ hjint
          have hs_pos : 0 < s := by
            rcases eq_or_lt_of_le hs.1 with rfl | hpos
            · exfalso
              rw [segPt_zero] at heq
              exact D₀.vertex_notMem_interior hxy u (heq ▸ hjint)
            · exact hpos
          exact hseg_avoid x y hxy j s t ⟨hs_pos, hs.2⟩ ht heq hjint
    · push Not at hnbr
      -- `v` is isolated: place `pos` avoiding all vertices and closed segments of `D₀`
      let S : Finset ℂ := Finset.univ.image D₀.vertex
      let allSegs : Finset (ℂ × ℂ) :=
        adjPairs.biUnion fun p =>
          if h : G.Adj p.1.1 p.2.1 then
            (Finset.univ : Finset (Fin (D₀.route h).segments)).image fun j =>
              ((D₀.route h).point j.castSucc, (D₀.route h).point j.succ)
          else ∅
      let L : Finset (ℂ × ℂ) :=
        (S.image fun s => (s, (1 : ℂ))) ∪
        ((allSegs.filter fun e => e.2 - e.1 ≠ 0).image fun e => (e.1, e.2 - e.1))
      have hL : ∀ p ∈ L, p.2 ≠ 0 := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact one_ne_zero
        · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2
      obtain ⟨pos, _, hlines⟩ := exists_pt_avoiding_lines (0 : ℂ) one_pos L hL
      refine ⟨pos, ?_, ?_, ?_⟩
      · intro w hpw
        have hmem : (D₀.vertex w, (1 : ℂ)) ∈ L :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₀.vertex w,
            Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, rfl⟩)
        have := hlines _ hmem; rw [hpw, sub_self] at this; simp [cross2_eq] at this
      · intro x y hxy hmem
        obtain ⟨j, t, ht, _, _, heq⟩ := (mem_routeInterior_iff _ _).mp hmem
        have hsf : (D₀.route hxy).start ≠ (D₀.route hxy).finish := by
          rw [D₀.route_start hxy, D₀.route_finish hxy]
          exact fun h => hxy.ne (congrArg Subtype.val (D₀.vertex_injective h))
        have hne : (D₀.route hxy).point j.succ - (D₀.route hxy).point j.castSucc ≠ 0 :=
          sub_ne_zero.mpr (route_point_ne_of_isSimple (D₀.route_simple hxy) hsf j).symm
        have hmem_all : ((D₀.route hxy).point j.castSucc, (D₀.route hxy).point j.succ) ∈
            allSegs := by
          refine Finset.mem_biUnion.mpr ⟨(x, y),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, ?_⟩
          simp only [hxy, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hmemL : ((D₀.route hxy).point j.castSucc,
            (D₀.route hxy).point j.succ - (D₀.route hxy).point j.castSucc) ∈ L :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,
            Finset.mem_filter.mpr ⟨hmem_all, hne⟩, rfl⟩)
        have h0 : cross2 ((D₀.route hxy).point j.succ - (D₀.route hxy).point j.castSucc)
            (pos - (D₀.route hxy).point j.castSucc) = 0 := by
          rw [← heq]; simp only [Route.eval]
          rw [← segPt_eq_lineMap, segPt_eq, add_sub_cancel_left, cross2_smul_right,
            cross2_self, mul_zero]
        exact hlines _ hmemL h0
      · intro u huv; exact absurd huv (hnbr u)
  obtain ⟨pos, hpos_ne, hpos_noint, hleaf_ok⟩ := hchoose
  let vert : V → ℂ := fun x => if hx : x = v then pos else D₀.vertex ⟨x, hx⟩
  have hvert_inj : Function.Injective vert := by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · simp only [vert, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy (hpos_ne ⟨y, hy⟩)
    · simp only [vert, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy.symm (hpos_ne ⟨x, hx⟩)
    · simp only [vert, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (D₀.vertex_injective hxy)
  let mkRoute : ∀ ⦃x y : V⦄, G.Adj x y → Route := fun x y hxy =>
    if hx : x = v then Route.line pos (vert y)
    else if hy : y = v then Route.line (vert x) pos
    else D₀.route (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  have hrev_line : ∀ a b : ℂ, (Route.line a b).reverse = Route.line b a := by
    intro a b
    dsimp only [Route.line, Route.reverse]
    congr 1; funext i; fin_cases i <;> rfl
  let D : PolylineDrawing G :=
    { vertex := vert
      route := mkRoute
      vertex_injective := hvert_inj
      route_start := fun x y hxy => by
        by_cases hx : x = v
        · simp only [mkRoute, vert, hx, ↓reduceDIte]; rfl
        · by_cases hy : y = v
          · simp only [mkRoute, vert, hx, hy, ↓reduceDIte]; rfl
          · simp only [mkRoute, vert, hx, hy, ↓reduceDIte]
            exact D₀.route_start (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
      route_finish := fun x y hxy => by
        by_cases hx : x = v
        · simp only [mkRoute, vert, hx, ↓reduceDIte]; rfl
        · by_cases hy : y = v
          · simp only [mkRoute, vert, hx, hy, ↓reduceDIte]; rfl
          · simp only [mkRoute, vert, hx, hy, ↓reduceDIte]
            exact D₀.route_finish (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
      route_symm := fun x y hxy => by
        by_cases hx : x = v
        · have hy : y ≠ v := fun h => hxy.ne (hx.trans h.symm)
          simp [mkRoute, vert, hx, hy, hrev_line]
        · by_cases hy : y = v
          · simp [mkRoute, vert, hx, hy, hrev_line]
          · simp only [mkRoute, hx, hy, ↓reduceDIte]
            exact D₀.route_symm (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
      route_simple := fun x y hxy => by
        by_cases hx : x = v
        · have hy : y ≠ v := fun h => hxy.ne (hx.trans h.symm)
          simp only [mkRoute, hx, ↓reduceDIte]
          exact Route.isSimple_line (fun h => hpos_ne ⟨y, hy⟩ (by simpa [vert, hy] using h))
        · by_cases hy : y = v
          · simp only [mkRoute, hx, hy, ↓reduceDIte]
            exact Route.isSimple_line (fun h => hpos_ne ⟨x, hx⟩ (by simpa [vert, hx] using h.symm))
          · simp only [mkRoute, hx, hy, ↓reduceDIte]
            exact D₀.route_simple (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
      route_noCollinear := fun x y hxy => by
        by_cases hx : x = v
        · simp only [mkRoute, hx, ↓reduceDIte]; exact noCollinearBend_line _ _
        · by_cases hy : y = v
          · simp only [mkRoute, hx, hy, ↓reduceDIte]; exact noCollinearBend_line _ _
          · simp only [mkRoute, hx, hy, ↓reduceDIte]
            exact D₀.route_noCollinear (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
      vertex_notMem_interior := fun x y hxy w => by
        by_cases hx : x = v
        · have hy : y ≠ v := fun h => hxy.ne (hx.trans h.symm)
          simp only [mkRoute, hx, ↓reduceDIte, vert, hy, mem_routeInterior_line_iff]
          by_cases hw : w = v
          · simp only [hw, ↓reduceDIte]
            intro ho
            obtain ⟨t, ht, heq⟩ := (onOpenSeg_iff _ _ _).mp ho
            rw [segPt_eq] at heq
            have h0 : t • (D₀.vertex ⟨y, hy⟩ - pos) = 0 := by linear_combination heq
            exact hpos_ne ⟨y, hy⟩ (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ht.1.ne')).symm
          · simp only [hw, ↓reduceDIte]
            intro ho
            obtain ⟨t, ht, heq⟩ := (onOpenSeg_iff _ _ _).mp ho
            exact (hleaf_ok ⟨y, hy⟩ (hx ▸ hxy)).1 ⟨w, hw⟩
              ((onOpenSeg_iff _ _ _).mpr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
                by rw [segPt_one_sub]; exact heq⟩)
        · by_cases hy : y = v
          · simp only [mkRoute, hx, hy, ↓reduceDIte, vert, mem_routeInterior_line_iff]
            by_cases hw : w = v
            · simp only [hw, ↓reduceDIte]
              intro ho
              obtain ⟨t, ht, heq⟩ := (onOpenSeg_iff _ _ _).mp ho
              rw [segPt_eq] at heq
              have h0 : (1 - t) • (pos - D₀.vertex ⟨x, hx⟩) = 0 := by
                have : (1 - t) • (pos - D₀.vertex ⟨x, hx⟩) =
                    pos - (D₀.vertex ⟨x, hx⟩ + t • (pos - D₀.vertex ⟨x, hx⟩)) := by
                  simp only [Complex.real_smul]; push_cast; ring
                rw [this, heq, sub_self]
              exact hpos_ne ⟨x, hx⟩
                (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by linarith [ht.2])))
            · simp only [hw, ↓reduceDIte]
              exact (hleaf_ok ⟨x, hx⟩ (hy ▸ hxy.symm)).1 ⟨w, hw⟩
          · simp only [mkRoute, hx, hy, ↓reduceDIte]
            by_cases hw : w = v
            · simp only [vert, hw, ↓reduceDIte]
              exact hpos_noint ⟨x, hx⟩ ⟨y, hy⟩ hxy
            · simp only [vert, hw, ↓reduceDIte]
              exact D₀.vertex_notMem_interior (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy ⟨w, hw⟩ }
  have heval_cast : ∀ {r₁ r₂ : Route} (h : r₁ = r₂) (k : Fin r₁.segments) (τ : ℝ),
      r₁.eval k τ = r₂.eval ⟨k.val, h ▸ k.isLt⟩ τ := by
    rintro r _ rfl _ _; rfl
  have hsegVec_cast : ∀ {r₁ r₂ : Route} (h : r₁ = r₂) (k : Fin r₁.segments),
      segVec r₁ k = segVec r₂ ⟨k.val, h ▸ k.isLt⟩ := by
    rintro r _ rfl _; rfl
  have hno_cross_leaf : ∀ (x y x' y' : V) (hxy : G.Adj x y) (hx'y' : G.Adj x' y'),
      s(x, y) ≠ s(x', y') → (x = v ∨ y = v) →
      ∀ (i : Fin (D.route hxy).segments) (j : Fin (D.route hx'y').segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        (D.route hxy).eval i s = (D.route hx'y').eval j t →
        (D.route hxy).eval i s ∈ routeInterior (D.route hxy) →
        (D.route hx'y').eval j t ∈ routeInterior (D.route hx'y') → False := by
    intro x y x' y' hxy hx'y' hne hv_in i j s t hs ht heq hi hj
    have hx'_ne : x' ≠ v := by
      intro hx'v
      rcases hv_in with hx | hy
      · have := hdeg y y' (hx ▸ hxy) (hx'v ▸ hx'y')
        exact hne (by rw [hx, hx'v, this])
      · have := hdeg x y' (hy ▸ hxy.symm) (hx'v ▸ hx'y')
        exact hne (by rw [hy, hx'v, this, Sym2.eq_swap])
    have hy'_ne : y' ≠ v := by
      intro hy'v
      rcases hv_in with hx | hy
      · have := hdeg y x' (hx ▸ hxy) (hy'v ▸ hx'y'.symm)
        exact hne (by rw [hx, hy'v, this, Sym2.eq_swap])
      · have := hdeg x x' (hy ▸ hxy.symm) (hy'v ▸ hx'y'.symm)
        exact hne (by rw [hy, hy'v, this])
    have hrt' : D.route hx'y' = D₀.route (u := ⟨x', hx'_ne⟩) (v := ⟨y', hy'_ne⟩) hx'y' := by
      simp [D, mkRoute, hx'_ne, hy'_ne]
    let j' : Fin (D₀.route (u := ⟨x', hx'_ne⟩) (v := ⟨y', hy'_ne⟩) hx'y').segments :=
      ⟨j.val, hrt' ▸ j.isLt⟩
    have hev' : (D.route hx'y').eval j t =
        (D₀.route (u := ⟨x', hx'_ne⟩) (v := ⟨y', hy'_ne⟩) hx'y').eval j' t :=
      heval_cast hrt' j t
    have hj' : (D₀.route (u := ⟨x', hx'_ne⟩) (v := ⟨y', hy'_ne⟩) hx'y').eval j' t ∈
        routeInterior (D₀.route (u := ⟨x', hx'_ne⟩) (v := ⟨y', hy'_ne⟩) hx'y') := by
      rw [← hev', ← hrt']; exact hj
    rcases hv_in with hx | hy
    · have hy_ne : y ≠ v := fun h => hxy.ne (hx.trans h.symm)
      have hrt : D.route hxy = Route.line pos (D₀.vertex ⟨y, hy_ne⟩) := by
        simp [D, mkRoute, vert, hx, hy_ne]
      have hev : (D.route hxy).eval i s = segPt (D₀.vertex ⟨y, hy_ne⟩) pos (1 - s) := by
        rw [heval_cast hrt i s, segPt_one_sub, segPt_eq_lineMap]
        have hi0 : (⟨i.val, hrt ▸ i.isLt⟩ : Fin (Route.line pos (D₀.vertex ⟨y, hy_ne⟩)).segments) =
            0 := Fin.eq_zero _
        rw [hi0]; rfl
      have hev_int : segPt (D₀.vertex ⟨y, hy_ne⟩) pos (1 - s) ∈
          routeInterior (Route.line (D₀.vertex ⟨y, hy_ne⟩) pos) := by
        rw [mem_routeInterior_line_iff]
        have hi' : (D.route hxy).eval i s ∈
            routeInterior (Route.line pos (D₀.vertex ⟨y, hy_ne⟩)) := hrt ▸ hi
        rw [mem_routeInterior_line_iff] at hi'
        obtain ⟨τ, hτ, hτeq⟩ := (onOpenSeg_iff _ _ _).mp hi'
        exact (onOpenSeg_iff _ _ _).mpr ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
          by rw [segPt_one_sub, ← hev]; exact hτeq⟩
      exact (hleaf_ok ⟨y, hy_ne⟩ (hx ▸ hxy)).2 ⟨x', hx'_ne⟩ ⟨y', hy'_ne⟩ hx'y' j' (1 - s) t
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ ht (hev.symm.trans (heq.trans hev')) hev_int hj'
    · have hx_ne : x ≠ v := fun h => hxy.ne (h.trans hy.symm)
      have hrt : D.route hxy = Route.line (D₀.vertex ⟨x, hx_ne⟩) pos := by
        simp [D, mkRoute, vert, hx_ne, hy]
      have hev : (D.route hxy).eval i s = segPt (D₀.vertex ⟨x, hx_ne⟩) pos s := by
        rw [heval_cast hrt i s, segPt_eq_lineMap]
        have hi0 : (⟨i.val, hrt ▸ i.isLt⟩ : Fin (Route.line (D₀.vertex ⟨x, hx_ne⟩) pos).segments) =
            0 := Fin.eq_zero _
        rw [hi0]; rfl
      have hev_int : segPt (D₀.vertex ⟨x, hx_ne⟩) pos s ∈
          routeInterior (Route.line (D₀.vertex ⟨x, hx_ne⟩) pos) := by
        rw [← hev, ← hrt]; exact hi
      exact (hleaf_ok ⟨x, hx_ne⟩ (hy ▸ hxy.symm)).2 ⟨x', hx'_ne⟩ ⟨y', hy'_ne⟩ hx'y' j' s t
        hs ht (hev.symm.trans (heq.trans hev')) hev_int hj'
  refine (hasBRACDrawing_iff _ _ _).mpr ⟨D, (D.isRAC_iff).mpr ?_, ?_, ?_⟩
  · intro x y x' y' hxy hx'y' hne i j s t hs ht heq hi hj
    by_cases hv1 : x = v ∨ y = v
    · exact absurd (hno_cross_leaf x y x' y' hxy hx'y' hne hv1 i j s t hs ht heq hi hj) id
    · by_cases hv2 : x' = v ∨ y' = v
      · exact absurd (hno_cross_leaf x' y' x y hx'y' hxy hne.symm hv2 j i t s ht hs heq.symm hj hi)
          id
      · push Not at hv1 hv2
        have hrt1 : D.route hxy = D₀.route (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩) hxy := by
          simp [D, mkRoute, hv1.1, hv1.2]
        have hrt2 : D.route hx'y' = D₀.route (u := ⟨x', hv2.1⟩) (v := ⟨y', hv2.2⟩) hx'y' := by
          simp [D, mkRoute, hv2.1, hv2.2]
        have hne' : s((⟨x, hv1.1⟩ : Vc), ⟨y, hv1.2⟩) ≠ s(⟨x', hv2.1⟩, ⟨y', hv2.2⟩) := by
          intro h; apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : x = x' := congrArg Subtype.val h1
            have h2' : y = y' := congrArg Subtype.val h2
            rw [h1', h2']
          · have h1' : x = y' := congrArg Subtype.val h1
            have h2' : y = x' := congrArg Subtype.val h2
            rw [h1', h2', Sym2.eq_swap]
        let i' : Fin (D₀.route (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩) hxy).segments :=
          ⟨i.val, hrt1 ▸ i.isLt⟩
        let j' : Fin (D₀.route (u := ⟨x', hv2.1⟩) (v := ⟨y', hv2.2⟩) hx'y').segments :=
          ⟨j.val, hrt2 ▸ j.isLt⟩
        have heq' : (D₀.route (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩) hxy).eval i' s =
            (D₀.route (u := ⟨x', hv2.1⟩) (v := ⟨y', hv2.2⟩) hx'y').eval j' t :=
          (heval_cast hrt1 i s).symm.trans (heq.trans (heval_cast hrt2 j t))
        have hi' : (D₀.route (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩) hxy).eval i' s ∈
            routeInterior (D₀.route (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩) hxy) := by
          rw [← heval_cast hrt1 i s, ← hrt1]; exact hi
        have hj' : (D₀.route (u := ⟨x', hv2.1⟩) (v := ⟨y', hv2.2⟩) hx'y').eval j' t ∈
            routeInterior (D₀.route (u := ⟨x', hv2.1⟩) (v := ⟨y', hv2.2⟩) hx'y') := by
          rw [← heval_cast hrt2 j t, ← hrt2]; exact hj
        have hrac := (D₀.isRAC_iff.mp hD₀brac.rac) (u := ⟨x, hv1.1⟩) (v := ⟨y, hv1.2⟩)
          (u' := ⟨x', hv2.1⟩) (v' := ⟨y', hv2.2⟩) hxy hx'y' hne' i' j' s t hs ht heq' hi' hj'
        rw [hsegVec_cast hrt1 i, hsegVec_cast hrt2 j]
        exact hrac
  · intro x y hxy
    by_cases hx : x = v
    · simp [D, mkRoute, hx, Route.line]
    · by_cases hy : y = v
      · simp [D, mkRoute, hx, hy, Route.line]
      · simp only [D, mkRoute, hx, hy, ↓reduceDIte]
        exact hD₀brac.edge_le (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · have htot_eq : D.totalBends = D₀.totalBends := by
      rw [D.totalBends_eq_sum, D₀.totalBends_eq_sum]
      have hzero : ∀ e : G.edgeSet, v ∈ e.1 → D.edgeBends e = 0 := by
        rintro ⟨e, he⟩ hve
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := he
          change D.edgeBends ⟨s(x, y), hxy⟩ = 0
          rw [PolylineDrawing.edgeBends_mk]
          rcases Sym2.mem_iff.mp hve with hx | hy
          · simp [D, mkRoute, hx.symm, Route.line]
          · have hx : x ≠ v := fun h => hxy.ne (h.trans hy)
            simp [D, mkRoute, hx, hy.symm, Route.line]
      let emb : (G.induce Vc).edgeSet ↪ G.edgeSet :=
        ⟨fun e => ⟨e.1.map Subtype.val, by
            rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact he⟩,
          fun e₁ e₂ h => Subtype.ext (Sym2.map.injective Subtype.val_injective
            (congrArg Subtype.val h))⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ => ?_
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x.1 y.1 := he
          have hxy0 : (G.induce Vc).Adj x y := he
          have hx : x.1 ≠ v := x.2
          have hy : y.1 ≠ v := y.2
          change D.edgeBends ⟨s(x.1, y.1), hxy⟩ = D₀.edgeBends ⟨s(x, y), hxy0⟩
          rw [D.edgeBends_mk hxy, D₀.edgeBends_mk hxy0]
          simp only [D, mkRoute, hx, hy, ↓reduceDIte]
      · intro e _ hnot
        apply hzero e
        by_contra hnv
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x ≠ v := fun h => hnv (by simp [h])
          have hy : y ≠ v := fun h => hnv (by simp [h])
          apply hnot
          refine Finset.mem_map.mpr ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), he⟩, Finset.mem_univ _, ?_⟩
          exact Subtype.ext rfl
    exact htot_eq.le.trans hD₀brac.total_le

/-- Removing an isolated vertex preserves `HasBRACDrawing G b β`. -/
theorem hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} {b : ℕ} {β : Sym2 V → Fin 4}
    (v : V) (hdeg0 : ∀ w, ¬ G.Adj v w) :
    HasBRACDrawing (G.induce ({v}ᶜ : Set V)) b (fun e => β (e.map Subtype.val)) ↔
      HasBRACDrawing G b β :=
  ⟨hasBRACDrawing_extend_deg_le_one v (fun _ _ h => absurd h (hdeg0 _)),
   fun h => h.induce _⟩

/-- **Observation 1 (`obs:fenleaves`, `main.tex:330`)**: a vertex `v` of degree one can be removed
without changing whether `G` admits a `b`-bend `β`-restricted RAC drawing. -/
theorem hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {b : ℕ} {β : Sym2 V → Fin 4}
    (v u : V) (hdeg1 : ∀ w, G.Adj v w ↔ w = u) :
    HasBRACDrawing (G.induce ({v}ᶜ : Set V)) b (fun e => β (e.map Subtype.val)) ↔
      HasBRACDrawing G b β :=
  ⟨hasBRACDrawing_extend_deg_le_one v (fun u₁ u₂ h1 h2 => ((hdeg1 u₁).mp h1).trans
    ((hdeg1 u₂).mp h2).symm), fun h => h.induce _⟩

/-! ### 3. Literal Counterexample to Lemma 2 (`lemma:polyline_construction`) -/

/-- Boolean membership in the open box `(-2, 2) × (-2, 0)`. -/
private noncomputable def inNegBox (z : ℂ) : Bool := by
  classical
  exact decide (-2 < z.re ∧ z.re < 2 ∧ -2 < z.im ∧ z.im < 0)

/-- Exact parity characterization for `Bool` sequences: the number of adjacent transitions is odd
if and only if `f 0 ≠ f (Fin.last n)`. -/
private theorem card_transitions_mod_two {n : ℕ} (f : Fin (n + 1) → Bool) :
    ((Finset.univ : Finset (Fin n)).filter fun i => f i.castSucc ≠ f i.succ).card % 2 =
      if f 0 ≠ f (Fin.last n) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let f' : Fin (m + 1) → Bool := fun j => f j.castSucc
    have hsplit : ((Finset.univ : Finset (Fin (m + 1))).filter
        fun i => f i.castSucc ≠ f i.succ).card =
        ((Finset.univ : Finset (Fin m)).filter fun i => f' i.castSucc ≠ f' i.succ).card +
        (if f (Fin.last m).castSucc ≠ f (Fin.last (m + 1)) then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rfl
    have hih := ih f'
    have h0 : f' 0 = f 0 := rfl
    have hm : f' (Fin.last m) = f (Fin.last m).castSucc := rfl
    rw [h0, hm] at hih
    rw [hsplit, Nat.add_mod, hih]
    cases f 0 <;> cases f (Fin.last m).castSucc <;> cases f (Fin.last (m + 1)) <;> decide

/-- A simple `n`-segment polyline from `p 0 = (0, -1)` to `p n = (0, 1)` with non-degenerate
segments, avoiding `(0, 0)` and the left, right, and bottom edges of the rectangle
`[-2, 2] × [-2, 0]`, cannot cross each of `e₁ = [(-2, 0), (0, 0)]` and `e₂ = [(0, 0), (2, 0)]`
precisely once at a right angle. This refutes the literal "intersects precisely the line segments
intersected by `L`, where each such segment is crossed precisely once and at a right angle"
phrasing of Lemma 2 (`main.tex:402-406`). -/
theorem not_literal_polyline_construction :
    let s : ℂ := -Complex.I
    let t : ℂ := Complex.I
    let e₁ : ℂ × ℂ := (-2, 0)
    let e₂ : ℂ × ℂ := (0, 2)
    let bL : ℂ × ℂ := (-2 - 2 * Complex.I, -2)
    let bR : ℂ × ℂ := (2 - 2 * Complex.I, 2)
    let bB : ℂ × ℂ := (-2 - 2 * Complex.I, 2 - 2 * Complex.I)
    ¬ ∃ (n : ℕ) (p : Fin (n + 1) → ℂ),
        p 0 = s ∧ p (Fin.last n) = t ∧
        (∀ i : Fin n, p i.castSucc ≠ p i.succ) ∧
        (∀ i : Fin n, ¬ OnClosedSeg (p i.castSucc) (p i.succ) 0) ∧
        (∀ i : Fin n, ∀ q ∈ ({bL, bR, bB} : Set (ℂ × ℂ)),
          ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
            segPt (p i.castSucc) (p i.succ) u ≠ segPt q.1 q.2 w) ∧
        (∀ i : Fin n,
          (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
            segPt (p i.castSucc) (p i.succ) u = segPt e₁.1 e₁.2 w) →
          SegRightAngleCrosses (p i.castSucc) (p i.succ) e₁.1 e₁.2) ∧
        (∀ i : Fin n,
          (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
            segPt (p i.castSucc) (p i.succ) u = segPt e₂.1 e₂.2 w) →
          SegRightAngleCrosses (p i.castSucc) (p i.succ) e₂.1 e₂.2) ∧
        (∃! i : Fin n, SegRightAngleCrosses (p i.castSucc) (p i.succ) e₁.1 e₁.2) ∧
        (∃! i : Fin n, SegRightAngleCrosses (p i.castSucc) (p i.succ) e₂.1 e₂.2) := by
  classical
  intro s t e₁ e₂ bL bR bB
  rintro ⟨n, p, hp0, hpn, hpne, hno0, hnob, he1_imp, he2_imp, ⟨i₁, hi₁, hi₁_u⟩, ⟨i₂, hi₂, hi₂_u⟩⟩
  have hseg_eq_e1 : ∀ {a b : ℂ}, SegRightAngleCrosses a b e₁.1 e₁.2 → a ≠ b →
      a.re = b.re ∧ -2 < a.re ∧ a.re < 0 ∧ a.im * b.im < 0 := by
    intro a b hrac hab
    obtain ⟨hcr, horth⟩ := (segRightAngleCrosses_iff _ _ _ _).mp hrac
    obtain ⟨u, hu, w, hw, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [orthogonal_iff, dot2_eq] at horth
    simp only [e₁, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at horth
    have hre : a.re = b.re := by linarith
    have hcre := congrArg Complex.re heq
    have hcim := congrArg Complex.im heq
    rw [segPt_re, segPt_re] at hcre
    rw [segPt_im, segPt_im] at hcim
    simp only [e₁, Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat, hre, sub_self, mul_zero, add_zero, zero_sub]
      at hcre hcim
    have hre_bnd : -2 < a.re ∧ a.re < 0 := ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩
    have him_eq : (1 - u) * a.im + u * b.im = 0 := by linarith
    have hb_ne : b.im ≠ 0 := by
      intro h0
      have ha0 : a.im = 0 := by nlinarith only [him_eq, h0, hu.2]
      exact hab (Complex.ext hre (ha0.trans h0.symm))
    have him_opp : a.im * b.im < 0 := by
      have hid : (1 - u) * (a.im * b.im) = -u * b.im ^ 2 := by linear_combination b.im * him_eq
      nlinarith only [hid, hu.1, hu.2, mul_self_pos.mpr hb_ne]
    exact ⟨hre, hre_bnd.1, hre_bnd.2, him_opp⟩
  have hseg_eq_e2 : ∀ {a b : ℂ}, SegRightAngleCrosses a b e₂.1 e₂.2 → a ≠ b →
      a.re = b.re ∧ 0 < a.re ∧ a.re < 2 ∧ a.im * b.im < 0 := by
    intro a b hrac hab
    obtain ⟨hcr, horth⟩ := (segRightAngleCrosses_iff _ _ _ _).mp hrac
    obtain ⟨u, hu, w, hw, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [orthogonal_iff, dot2_eq] at horth
    simp only [e₂, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      Complex.re_ofNat, Complex.im_ofNat] at horth
    have hre : a.re = b.re := by linarith
    have hcre := congrArg Complex.re heq
    have hcim := congrArg Complex.im heq
    rw [segPt_re, segPt_re] at hcre
    rw [segPt_im, segPt_im] at hcim
    simp only [e₂, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
      hre, sub_self, mul_zero, add_zero, zero_add] at hcre hcim
    have hre_bnd : 0 < a.re ∧ a.re < 2 := ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩
    have him_eq : (1 - u) * a.im + u * b.im = 0 := by linarith
    have hb_ne : b.im ≠ 0 := by
      intro h0
      have ha0 : a.im = 0 := by nlinarith only [him_eq, h0, hu.2]
      exact hab (Complex.ext hre (ha0.trans h0.symm))
    have him_opp : a.im * b.im < 0 := by
      have hid : (1 - u) * (a.im * b.im) = -u * b.im ^ 2 := by linear_combination b.im * him_eq
      nlinarith only [hid, hu.1, hu.2, mul_self_pos.mpr hb_ne]
    exact ⟨hre, hre_bnd.1, hre_bnd.2, him_opp⟩
  have hexit : ∀ {a b : ℂ}, inNegBox a = true → inNegBox b = false →
      ¬ OnClosedSeg a b 0 →
      (∀ q ∈ ({bL, bR, bB} : Set (ℂ × ℂ)),
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, segPt a b u ≠ segPt q.1 q.2 w) →
      (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1, segPt a b u = segPt e₁.1 e₁.2 w) ∨
      (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1, segPt a b u = segPt e₂.1 e₂.2 w) := by
    intro a b ha hb h0 hbd
    simp only [inNegBox, decide_eq_true_eq, decide_eq_false_iff_not] at ha hb
    rcases ha with ⟨haL, haR, haB, haT⟩
    let t₁ : ℝ := if b.re ≤ -2 then (-2 - a.re) / (b.re - a.re) else 2
    let t₂ : ℝ := if 2 ≤ b.re then (2 - a.re) / (b.re - a.re) else 2
    let t₃ : ℝ := if b.im ≤ -2 then (-2 - a.im) / (b.im - a.im) else 2
    let t₄ : ℝ := if 0 ≤ b.im then (-a.im) / (b.im - a.im) else 2
    let u : ℝ := min (min t₁ t₂) (min t₃ t₄)
    have ht1_pos : 0 < t₁ := by
      dsimp only [t₁]; split_ifs with h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · norm_num
    have ht2_pos : 0 < t₂ := by
      dsimp only [t₂]; split_ifs with h
      · exact div_pos (by linarith) (by linarith)
      · norm_num
    have ht3_pos : 0 < t₃ := by
      dsimp only [t₃]; split_ifs with h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · norm_num
    have ht4_pos : 0 < t₄ := by
      dsimp only [t₄]; split_ifs with h
      · exact div_pos (by linarith) (by linarith)
      · norm_num
    have hu_pos : 0 < u := lt_min (lt_min ht1_pos ht2_pos) (lt_min ht3_pos ht4_pos)
    have hu_le1 : u ≤ 1 := by
      by_cases h1 : b.re ≤ -2
      · have hle : t₁ ≤ 1 := by
          simp only [t₁, h1, ↓reduceIte]
          exact (div_le_one_of_neg (by linarith)).mpr (by linarith)
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans hle
      · by_cases h2 : 2 ≤ b.re
        · have hle : t₂ ≤ 1 := by
            simp only [t₂, h2, ↓reduceIte]
            exact (div_le_one (by linarith)).mpr (by linarith)
          exact ((min_le_left _ _).trans (min_le_right _ _)).trans hle
        · by_cases h3 : b.im ≤ -2
          · have hle : t₃ ≤ 1 := by
              simp only [t₃, h3, ↓reduceIte]
              exact (div_le_one_of_neg (by linarith)).mpr (by linarith)
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans hle
          · have h4 : 0 ≤ b.im := by
              push Not at h1 h2 h3
              by_contra hlt; push Not at hlt; exact hb ⟨h1, h2, h3, hlt⟩
            have hle : t₄ ≤ 1 := by
              simp only [t₄, h4, ↓reduceIte]
              exact (div_le_one (by linarith)).mpr (by linarith)
            exact ((min_le_right _ _).trans (min_le_right _ _)).trans hle
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu_le1⟩
    set z := segPt a b u
    have hzL : -2 ≤ z.re := by
      rw [segPt_re]
      by_cases h1 : b.re ≤ -2
      · have hle : u ≤ (-2 - a.re) / (b.re - a.re) := by
          have ht : t₁ = (-2 - a.re) / (b.re - a.re) := by simp only [t₁, h1, ↓reduceIte]
          rw [← ht]; exact (min_le_left _ _).trans (min_le_left _ _)
        have hmul := mul_le_mul_of_nonpos_right hle (by linarith : b.re - a.re ≤ 0)
        rw [div_mul_cancel₀ _ (by linarith : b.re - a.re ≠ 0)] at hmul
        linarith
      · push Not at h1; nlinarith only [hu_pos, hu_le1, haL, h1]
    have hzR : z.re ≤ 2 := by
      rw [segPt_re]
      by_cases h2 : 2 ≤ b.re
      · have hle : u ≤ (2 - a.re) / (b.re - a.re) := by
          have ht : t₂ = (2 - a.re) / (b.re - a.re) := by simp only [t₂, h2, ↓reduceIte]
          rw [← ht]; exact (min_le_left _ _).trans (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ b.re - a.re)
        rw [div_mul_cancel₀ _ (by linarith : b.re - a.re ≠ 0)] at hmul
        linarith
      · push Not at h2; nlinarith only [hu_pos, hu_le1, haR, h2]
    have hzB : -2 ≤ z.im := by
      rw [segPt_im]
      by_cases h3 : b.im ≤ -2
      · have hle : u ≤ (-2 - a.im) / (b.im - a.im) := by
          have ht : t₃ = (-2 - a.im) / (b.im - a.im) := by simp only [t₃, h3, ↓reduceIte]
          rw [← ht]; exact (min_le_right _ _).trans (min_le_left _ _)
        have hmul := mul_le_mul_of_nonpos_right hle (by linarith : b.im - a.im ≤ 0)
        rw [div_mul_cancel₀ _ (by linarith : b.im - a.im ≠ 0)] at hmul
        linarith
      · push Not at h3; nlinarith only [hu_pos, hu_le1, haB, h3]
    have hzT : z.im ≤ 0 := by
      rw [segPt_im]
      by_cases h4 : 0 ≤ b.im
      · have hle : u ≤ (-a.im) / (b.im - a.im) := by
          have ht : t₄ = (-a.im) / (b.im - a.im) := by simp only [t₄, h4, ↓reduceIte]
          rw [← ht]; exact (min_le_right _ _).trans (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ b.im - a.im)
        rw [div_mul_cancel₀ _ (by linarith : b.im - a.im ≠ 0)] at hmul
        linarith
      · push Not at h4; nlinarith only [hu_pos, hu_le1, haT, h4]
    rcases min_choice (min t₁ t₂) (min t₃ t₄) with h12 | h34
    · rcases min_choice t₁ t₂ with ht1 | ht2
      · have hu1 : u = t₁ := h12.trans ht1
        have h1 : b.re ≤ -2 := by
          by_contra h; simp only [t₁, h, ↓reduceIte] at hu1; linarith
        have hz_re : z.re = -2 := by
          rw [segPt_re, hu1]; simp only [t₁, h1, ↓reduceIte]
          rw [div_mul_cancel₀ _ (by linarith : b.re - a.re ≠ 0)]; ring
        exfalso
        refine hbd bL (by simp) u hu_mem ((z.im + 2) / 2) ⟨by linarith, by linarith⟩ ?_
        apply Complex.ext
        · change z.re = (segPt bL.1 bL.2 _).re
          rw [hz_re, segPt_re]
          simp only [bL, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im, Complex.neg_re]; ring
        · change z.im = (segPt bL.1 bL.2 _).im
          rw [segPt_im bL.1 bL.2]
          simp only [bL, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im, Complex.neg_im]; ring
      · have hu2 : u = t₂ := h12.trans ht2
        have h2 : 2 ≤ b.re := by
          by_contra h; simp only [t₂, h, ↓reduceIte] at hu2; linarith
        have hz_re : z.re = 2 := by
          rw [segPt_re, hu2]; simp only [t₂, h2, ↓reduceIte]
          rw [div_mul_cancel₀ _ (by linarith : b.re - a.re ≠ 0)]; ring
        exfalso
        refine hbd bR (by simp) u hu_mem ((z.im + 2) / 2) ⟨by linarith, by linarith⟩ ?_
        apply Complex.ext
        · change z.re = (segPt bR.1 bR.2 _).re
          rw [hz_re, segPt_re]
          simp only [bR, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im]; ring
        · change z.im = (segPt bR.1 bR.2 _).im
          rw [segPt_im bR.1 bR.2]
          simp only [bR, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im]; ring
    · rcases min_choice t₃ t₄ with ht3 | ht4
      · have hu3 : u = t₃ := h34.trans ht3
        have h3 : b.im ≤ -2 := by
          by_contra h; simp only [t₃, h, ↓reduceIte] at hu3; linarith
        have hz_im : z.im = -2 := by
          rw [segPt_im, hu3]; simp only [t₃, h3, ↓reduceIte]
          rw [div_mul_cancel₀ _ (by linarith : b.im - a.im ≠ 0)]; ring
        exfalso
        refine hbd bB (by simp) u hu_mem ((z.re + 2) / 4) ⟨by linarith, by linarith⟩ ?_
        apply Complex.ext
        · change z.re = (segPt bB.1 bB.2 _).re
          rw [segPt_re bB.1 bB.2]
          simp only [bB, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im, Complex.neg_re]; ring
        · change z.im = (segPt bB.1 bB.2 _).im
          rw [hz_im, segPt_im]
          simp only [bB, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.I_re, Complex.I_im, Complex.neg_im]; ring
      · have hu4 : u = t₄ := h34.trans ht4
        have h4 : 0 ≤ b.im := by
          by_contra h; simp only [t₄, h, ↓reduceIte] at hu4; linarith
        have hz_im : z.im = 0 := by
          rw [segPt_im, hu4]; simp only [t₄, h4, ↓reduceIte]
          rw [div_mul_cancel₀ _ (by linarith : b.im - a.im ≠ 0)]; ring
        rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
        · left
          refine ⟨u, hu_mem, (z.re + 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          apply Complex.ext
          · change z.re = (segPt e₁.1 e₁.2 _).re
            rw [segPt_re e₁.1 e₁.2]
            simp only [e₁, Complex.zero_re, Complex.neg_re, Complex.re_ofNat]; ring
          · change z.im = (segPt e₁.1 e₁.2 _).im
            rw [hz_im, segPt_im]
            simp only [e₁, Complex.zero_im, Complex.neg_im, Complex.im_ofNat]; ring
        · exfalso
          exact h0 ((onClosedSeg_iff _ _ _).mpr ⟨u, hu_mem, Complex.ext hzero hz_im⟩)
        · right
          refine ⟨u, hu_mem, z.re / 2, ⟨by linarith, by linarith⟩, ?_⟩
          apply Complex.ext
          · change z.re = (segPt e₂.1 e₂.2 _).re
            rw [segPt_re e₂.1 e₂.2]
            simp only [e₂, Complex.zero_re, Complex.re_ofNat]; ring
          · change z.im = (segPt e₂.1 e₂.2 _).im
            rw [hz_im, segPt_im]; simp only [e₂, Complex.zero_im, Complex.im_ofNat]; ring
  let f : Fin (n + 1) → Bool := fun j => inNegBox (p j)
  have hf0 : f 0 = true := by
    simp only [f, hp0, s, inNegBox, decide_eq_true_eq, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.neg_im, Complex.I_im]; norm_num
  have hfn : f (Fin.last n) = false := by
    simp only [f, hpn, t, inNegBox, decide_eq_false_iff_not, Complex.I_re, Complex.I_im]
    norm_num
  have hodd := card_transitions_mod_two f
  rw [hf0, hfn] at hodd
  simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte] at hodd
  have hi12 : i₁ ≠ i₂ := by
    intro h
    have h1 := hseg_eq_e1 hi₁ (hpne i₁)
    have h2 := hseg_eq_e2 (h ▸ hi₂) (hpne i₁)
    linarith
  have hmem_of_vert : ∀ {i : Fin n},
      (p i.castSucc).re = (p i.succ).re → -2 < (p i.castSucc).re → (p i.castSucc).re < 2 →
      (p i.castSucc).im * (p i.succ).im < 0 → f i.castSucc ≠ f i.succ := by
    intro i hre hL hR him
    have hno_below : ∀ {x y : ℂ}, x.re = y.re → -2 < x.re → x.re < 2 →
        x.im ≤ -2 → 0 < y.im →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, segPt x y u ≠ segPt bB.1 bB.2 w) →
        False := by
      intro x y hxy hL' hR' hx hy hnb
      refine hnb ((-2 - x.im) / (y.im - x.im))
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        ((x.re + 2) / 4) ⟨by linarith, by linarith⟩ ?_
      apply Complex.ext
      · rw [segPt_re, segPt_re]
        simp only [bB, hxy, sub_self, mul_zero, add_zero, Complex.sub_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.neg_re]; ring
      · rw [segPt_im, segPt_im, div_mul_cancel₀ _ (by linarith : y.im - x.im ≠ 0)]
        simp only [bB, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.I_re, Complex.I_im, Complex.neg_im]; ring
    rcases mul_neg_iff.mp him with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2gt : -2 < (p i.succ).im := by
        by_contra hle; push Not at hle
        refine hno_below hre.symm (by linarith) (by linarith) hle h1 (fun u hu w hw heq => ?_)
        refine hnob i bB (by simp) (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ w hw ?_
        rw [segPt_one_sub]; exact heq
      have hf1 : f i.castSucc = false := by
        simp only [f, inNegBox, decide_eq_false_iff_not]; intro h; linarith [h.2.2.2]
      have hf2 : f i.succ = true := by
        simp only [f, inNegBox, decide_eq_true_eq]
        exact ⟨by linarith, by linarith, h2gt, h2⟩
      rw [hf1, hf2]; decide
    · have h1gt : -2 < (p i.castSucc).im := by
        by_contra hle; push Not at hle
        exact hno_below hre hL hR hle h2 (hnob i bB (by simp))
      have hf1 : f i.castSucc = true := by
        simp only [f, inNegBox, decide_eq_true_eq]; exact ⟨hL, hR, h1gt, h1⟩
      have hf2 : f i.succ = false := by
        simp only [f, inNegBox, decide_eq_false_iff_not]; intro h; linarith [h.2.2.2]
      rw [hf1, hf2]; decide
  have hS_eq : ((Finset.univ : Finset (Fin n)).filter fun i => f i.castSucc ≠ f i.succ) =
      {i₁, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hne
      have hcross : (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
            segPt (p i.castSucc) (p i.succ) u = segPt e₁.1 e₁.2 w) ∨
          (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
            segPt (p i.castSucc) (p i.succ) u = segPt e₂.1 e₂.2 w) := by
        cases hfc : f i.castSucc <;> cases hfs : f i.succ
        · exact absurd (hfc.trans hfs.symm) hne
        · rcases hexit hfs hfc (fun h => hno0 i (by
              obtain ⟨u, hu, heq⟩ := (onClosedSeg_iff _ _ _).mp h
              exact (onClosedSeg_iff _ _ _).mpr
                ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
                  by rw [segPt_one_sub]; exact heq⟩))
            (fun q hq u hu w hw heq => hnob i q hq (1 - u)
              ⟨by linarith [hu.2], by linarith [hu.1]⟩ w hw (by rw [segPt_one_sub]; exact heq))
            with ⟨u, hu, w, hw, heq⟩ | ⟨u, hu, w, hw, heq⟩
          · exact Or.inl ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, w, hw,
              by rw [segPt_one_sub]; exact heq⟩
          · exact Or.inr ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, w, hw,
              by rw [segPt_one_sub]; exact heq⟩
        · exact hexit hfc hfs (hno0 i) (hnob i)
        · exact absurd (hfc.trans hfs.symm) hne
      rcases hcross with h1 | h2
      · exact Or.inl (hi₁_u i (he1_imp i h1))
      · exact Or.inr (hi₂_u i (he2_imp i h2))
    · rintro (rfl | rfl)
      · obtain ⟨hre, hL, hR, him⟩ := hseg_eq_e1 hi₁ (hpne i)
        exact hmem_of_vert hre hL (by linarith) him
      · obtain ⟨hre, hL, hR, him⟩ := hseg_eq_e2 hi₂ (hpne i)
        exact hmem_of_vert hre (by linarith) hR him
  rw [hS_eq, Finset.card_pair hi12] at hodd
  norm_num at hodd

/-! ### 4. Right-Triangle Reflection Jog Specification -/

/-- The middle bend vertex of the 3-bend orthogonal jog around an isolated crossing `x` between
a ray with unit direction `u` and a crossed segment with unit direction `d` inside `closedBall x r`.
-/
noncomputable def reflJogPt (x u d : ℂ) (r : ℝ) : ℂ :=
  x + (2 * r * dot2 u d) • d - r • u

/-- Exact algebraic specification of the 3-bend right-triangle reflection jog:
`v₁ = x - r • u`, `v₂ = reflJogPt x u d r`, `v₃ = x + r • u`. -/
theorem reflection_jog_spec {x u d : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : dot2 u u = 1) (hd : dot2 d d = 1)
    (hdot : dot2 u d ≠ 0) (hcross : cross2 u d ≠ 0) :
    let v₁ := x - r • u
    let v₂ := reflJogPt x u d r
    let v₃ := x + r • u
    ‖v₁ - x‖ = r ∧ ‖v₂ - x‖ = r ∧ ‖v₃ - x‖ = r ∧
    Orthogonal (v₃ - v₂) d ∧
    segPt v₂ v₃ (1 / 2) = x + (r * dot2 u d) • d ∧
    |r * dot2 u d| < r ∧
    (∀ t : ℝ, cross2 d (segPt v₁ v₂ t - x) = r * cross2 u d) ∧
    (∀ t : ℝ, t ≠ 0 → cross2 u (segPt v₁ v₂ t - x) ≠ 0) ∧
    (∀ t : ℝ, t ≠ 1 → cross2 u (segPt v₂ v₃ t - x) ≠ 0) ∧
    cross2 (v₂ - v₁) (v₃ - v₂) ≠ 0 := by
  intro v₁ v₂ v₃
  have hnorm_eq : ∀ z : ℂ, ‖z‖ = Real.sqrt (dot2 z z) := by
    intro z
    rw [Complex.norm_def, Complex.normSq_apply, dot2_eq]
  have hlagrange : dot2 u d ^ 2 + cross2 u d ^ 2 = 1 := by
    rw [dot2_eq, cross2_eq]
    rw [dot2_eq] at hu hd
    nlinarith only [hu, hd]
  have hn1 : ‖v₁ - x‖ = r := by
    rw [hnorm_eq]
    have hsub : v₁ - x = (-r) • u := by simp only [v₁, neg_smul]; ring
    rw [hsub, dot2_smul_left, dot2_smul_right, hu, mul_one]
    rw [show -r * -r = r ^ 2 by ring, Real.sqrt_sq hr.le]
  have hn3 : ‖v₃ - x‖ = r := by
    rw [hnorm_eq]
    have hsub : v₃ - x = r • u := by simp only [v₃]; ring
    rw [hsub, dot2_smul_left, dot2_smul_right, hu, mul_one]
    rw [show r * r = r ^ 2 by ring, Real.sqrt_sq hr.le]
  have hn2 : ‖v₂ - x‖ = r := by
    rw [hnorm_eq]
    have hsub : v₂ - x = (2 * r * dot2 u d) • d + (-r) • u := by
      simp only [v₂, reflJogPt, neg_smul]; ring
    rw [hsub, dot2_add_left, dot2_add_right, dot2_add_right,
      dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
      dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
      hd, hu, dot2_comm d u]
    rw [show 2 * r * dot2 u d * (2 * r * dot2 u d * 1) + 2 * r * dot2 u d * (-r * dot2 u d) +
      (-r * (2 * r * dot2 u d * dot2 u d) + -r * (-r * 1)) = r ^ 2 by ring]
    exact Real.sqrt_sq hr.le
  have horth : Orthogonal (v₃ - v₂) d := by
    rw [orthogonal_iff]
    have hsub : v₃ - v₂ = (2 * r) • u + (-(2 * r * dot2 u d)) • d := by
      simp only [v₂, v₃, reflJogPt, Complex.real_smul]; push_cast; ring
    rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, hd]; ring
  have hmid : segPt v₂ v₃ (1 / 2) = x + (r * dot2 u d) • d := by
    rw [segPt_eq]; simp only [v₂, v₃, reflJogPt, Complex.real_smul]; push_cast; ring
  have hrad : |r * dot2 u d| < r := by
    rw [abs_mul, abs_of_pos hr]
    have hlt1 : |dot2 u d| < 1 := by
      have : dot2 u d ^ 2 < 1 := by nlinarith only [hlagrange, mul_self_pos.mpr hcross]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith only [hr, hlt1]
  have hpar : ∀ t : ℝ, cross2 d (segPt v₁ v₂ t - x) = r * cross2 u d := by
    intro t
    have hsub : segPt v₁ v₂ t - x = (t * (2 * r * dot2 u d)) • d + (-r) • u := by
      rw [segPt_eq]; simp only [v₁, v₂, reflJogPt, Complex.real_smul]; push_cast; ring
    rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, zero_add,
      cross2_smul_right, cross2_antisymm d u]; ring
  have hv12_off : ∀ t : ℝ, t ≠ 0 → cross2 u (segPt v₁ v₂ t - x) ≠ 0 := by
    intro t ht
    have hsub : segPt v₁ v₂ t - x = (t * (2 * r * dot2 u d)) • d + (-r) • u := by
      rw [segPt_eq]; simp only [v₁, v₂, reflJogPt, Complex.real_smul]; push_cast; ring
    rw [hsub, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self, mul_zero,
      add_zero]
    exact mul_ne_zero (mul_ne_zero ht (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hdot)) hcross
  have hv23_off : ∀ t : ℝ, t ≠ 1 → cross2 u (segPt v₂ v₃ t - x) ≠ 0 := by
    intro t ht
    have hsub : segPt v₂ v₃ t - x = ((1 - t) * (2 * r * dot2 u d)) • d + ((2 * t - 1) * r) • u := by
      rw [segPt_eq]; simp only [v₂, v₃, reflJogPt, Complex.real_smul]; push_cast; ring
    rw [hsub, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self, mul_zero,
      add_zero]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.symm)
      (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hdot)) hcross
  have hnoncol : cross2 (v₂ - v₁) (v₃ - v₂) ≠ 0 := by
    have h1 : v₂ - v₁ = (2 * r * dot2 u d) • d := by
      simp only [v₁, v₂, reflJogPt, Complex.real_smul]; push_cast; ring
    have h2 : v₃ - v₂ = (2 * r) • u + (-(2 * r * dot2 u d)) • d := by
      simp only [v₂, v₃, reflJogPt, Complex.real_smul]; push_cast; ring
    rw [h1, h2, cross2_smul_left, cross2_add_right, cross2_smul_right, cross2_smul_right,
      cross2_self, mul_zero, add_zero, cross2_antisymm d u]
    have : 2 * r * dot2 u d * (2 * r * -cross2 u d) = -(4 * r ^ 2 * dot2 u d * cross2 u d) := by
      ring
    rw [this, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.ne')) hdot) hcross
  exact ⟨hn1, hn2, hn3, horth, hmid, hrad, hpar, hv12_off, hv23_off, hnoncol⟩

end Papers.arxiv_2308_10600
