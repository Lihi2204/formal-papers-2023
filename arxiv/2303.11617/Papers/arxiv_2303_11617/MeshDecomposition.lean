module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Triangulation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import Papers.arxiv_2303_11617.CPWLApproxSpace
public import Papers.arxiv_2303_11617.Preliminaries
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Topology.PL.Map

import PaperLib.Topology.PL.Lipschitz
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Mesh Decomposition, Cutting, and Quadrature (`arXiv:2303.11617`, §5.1–§5.6, App. B)

Formalization of Sections 5.1–5.6, Section 9.4, and Appendix B of Magueresse and Badia (2023)
under standard Lean axioms: (1) Section 5.1 repaired Lemma 3 (`lem_convexity_frontier`) and
open non-convex counterexample (`openNonConvexUnion2D`); (2) Sections 5.2–5.5 & Algorithm 1
(`CPWLActivation`, `AffineRegion`, `adaptiveMesh`, soundness, and `refineByHyperplanes` bridge);
(3) Appendix B.1 (`cut1D_range_iff`, `segmentIntersection_iff`, sign erratum);
(4) Section 5.6 & Appendix B.2 polygon decomposition (`convexOctagon`, heptagon) and quadrature.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open EuclideanGeometry Filter MeasureTheory Module Set
open scoped ENNReal InnerProductSpace NNReal Polynomial Topology

/-! ### Section 5.1: Convexity of Adapted Mesh Cells and Open Non-Convex Counterexample -/

section MeshConvexity

/-- Intersection of a convex cell `K'` with a convex domain `Ω` is convex. -/
theorem lem_convexity_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {K' Ω : Set E}
    (hK' : Convex ℝ K') (hΩ : Convex ℝ Ω) : Convex ℝ (K' ∩ Ω) := hK'.inter hΩ

/-- Repaired boundary-intersection property: if `K'` is convex and `K = K' ∩ Ω` is not convex,
then `K' ∩ frontier Ω` and `closure (K' ∩ Ω) ∩ frontier Ω` are nonempty. -/
theorem lem_convexity_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K' Ω : Set E} (hK' : Convex ℝ K') (hnot : ¬ Convex ℝ (K' ∩ Ω)) :
    (K' ∩ frontier Ω).Nonempty ∧ (closure (K' ∩ Ω) ∩ frontier Ω).Nonempty := by
  rw [convex_iff_forall_pos] at hnot; push Not at hnot
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, hz⟩ := hnot
  set z : E := a • x + b • y
  have hzK' : z ∈ K' := hK' hx.1 hy.1 ha.le hb.le hab; have hzΩ : z ∉ Ω := fun h ↦ hz ⟨hzK', h⟩
  let γ : ℝ → E := AffineMap.lineMap x z
  have hγ_K' : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K' := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using
      hK' hx.1 hzK' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ Ω}
  have h0A : (0 : ℝ) ∈ A := ⟨Set.left_mem_Icc.mpr zero_le_one, by simpa [γ] using hx.2⟩
  have hAbdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  set s : ℝ := sSup A
  have hs0 : 0 ≤ s := le_csSup hAbdd h0A; have hs1 : s ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hγs_cl : γ s ∈ closure (K' ∩ Ω) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp
      (show Continuous γ from AffineMap.lineMap_continuous).continuousAt ε hε
    obtain ⟨t, htA, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ (sub_lt_self s hδ)
    refine ⟨γ t, ⟨hγ_K' t htA.1, htA.2⟩, dist_comm (γ t) (γ s) ▸ hdist ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [le_csSup hAbdd htA], by linarith⟩
  have hγs_nint : γ s ∉ interior Ω := by
    intro hint
    have hs_lt1 : s < 1 := hs1.lt_of_ne fun he ↦
      hzΩ (interior_subset (by simpa [γ, he] using hint))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage AffineMap.lineMap_continuous).mem_nhds hint)
    let t : ℝ := min 1 (s + δ / 2); have hst : s < t := lt_min hs_lt1 (by linarith)
    refine hst.not_ge (le_csSup hAbdd ⟨⟨le_trans hs0 hst.le, min_le_left _ _⟩,
      interior_subset (hball ?_)⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
    linarith [min_le_right 1 (s + δ / 2)]
  exact ⟨⟨γ s, hγ_K' s ⟨hs0, hs1⟩, closure_mono Set.inter_subset_right hγs_cl, hγs_nint⟩,
    ⟨γ s, hγs_cl, closure_mono Set.inter_subset_right hγs_cl, hγs_nint⟩⟩

/-- If `Ω` is closed and `K'` is convex, then every non-convex `K = K' ∩ Ω` intersects `∂Ω`. -/
theorem lem_convexity_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K' Ω : Set E} (hK' : Convex ℝ K') (hΩ : IsClosed Ω) (hnot : ¬ Convex ℝ (K' ∩ Ω)) :
    ((K' ∩ Ω) ∩ frontier Ω).Nonempty := by
  obtain ⟨x, hxK', hxfr⟩ := (lem_convexity_frontier hK' hnot).1
  exact ⟨x, ⟨hxK', hΩ.closure_eq ▸ hxfr.1⟩, hxfr⟩

/-- Explicit open non-convex union of two disjoint open unit squares in `ℝ²`. -/
def openNonConvexUnion2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ∨ (2 < x 0 ∧ x 0 < 3 ∧ 0 < x 1 ∧ x 1 < 1)}

/-- `openNonConvexUnion2D` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openNonConvexUnion2D : IsOpen openNonConvexUnion2D := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact ((isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))).union
    ((isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))))

/-- `openNonConvexUnion2D` is not convex. -/
theorem not_convex_openNonConvexUnion2D : ¬ Convex ℝ openNonConvexUnion2D := by
  intro hconv
  have hp : !₂[(1 / 2 : ℝ), 1 / 2] ∈ openNonConvexUnion2D := Or.inl (by simp; norm_num)
  have hq : !₂[(5 / 2 : ℝ), 1 / 2] ∈ openNonConvexUnion2D := Or.inr (by simp; norm_num)
  have hmid := hconv hp hq (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hx0 : ((1 / 2 : ℝ) • !₂[(1 / 2 : ℝ), 1 / 2] + (1 / 2 : ℝ) • !₂[(5 / 2 : ℝ), 1 / 2]) 0 =
      3 / 2 := by simp; norm_num
  rcases hmid with ⟨_, h1, _, _⟩ | ⟨h2, _, _, _⟩ <;> linarith

/-- Counterexample to the unguarded open-domain boundary claim: for `K' = Set.univ` and
`Ω = openNonConvexUnion2D`, `K = K' ∩ Ω` is non-convex yet `K ∩ frontier Ω = ∅`. -/
theorem lem_convexity_counterexample :
    ∃ (K' Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.IsConvexPolyhedron K' ∧ ¬ Convex ℝ (K' ∩ Ω) ∧
        (K' ∩ Ω) ∩ frontier Ω = ∅ ∧
        (K' ∩ frontier Ω).Nonempty ∧ (closure (K' ∩ Ω) ∩ frontier Ω).Nonempty := by
  refine ⟨Set.univ, openNonConvexUnion2D, TauCeti.isConvexPolyhedron_univ,
    by simpa using not_convex_openNonConvexUnion2D, by
      rw [Set.univ_inter]
      exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hfr⟩ ↦
        hfr.2 (isOpen_openNonConvexUnion2D.interior_eq.symm ▸ hx),
    lem_convexity_frontier TauCeti.isConvexPolyhedron_univ.convex
      (by simpa using not_convex_openNonConvexUnion2D)⟩

end MeshConvexity

/-! ### Sections 5.2–5.5 & Algorithm 1: CPWL Activations, Affine Regions, and `adaptiveMesh` -/

section AdaptiveMeshAlgorithm

/-- Continuous piecewise linear (CPWL) scalar activation `ℝ → ℝ` with `numPieces ≥ 1`. -/
structure CPWLActivation where
  /-- Number of affine pieces (`≥ 1`). -/ numPieces : ℕ
  /-- At least one affine piece. -/ one_le : 1 ≤ numPieces
  /-- Strictly increasing breakpoints. -/ breakpoints : Fin (numPieces - 1) → ℝ
  /-- Strict monotonicity of `breakpoints`. -/ strictMono : StrictMono breakpoints
  /-- Affine slope on each piece. -/ slopes : Fin numPieces → ℝ
  /-- Affine intercept on each piece. -/ intercepts : Fin numPieces → ℝ
  /-- Continuity across every internal breakpoint. -/
  glue : ∀ k : Fin (numPieces - 1),
    slopes ⟨k.1, by have := k.isLt; have := one_le; omega⟩ * breakpoints k +
      intercepts ⟨k.1, by have := k.isLt; have := one_le; omega⟩ =
    slopes ⟨k.1 + 1, by have := k.isLt; have := one_le; omega⟩ * breakpoints k +
      intercepts ⟨k.1 + 1, by have := k.isLt; have := one_le; omega⟩

namespace CPWLActivation

/-- Piece index `0 ≤ idx < a.numPieces` determined by strict threshold `breakpoints k < t`. -/
def pieceIdx (a : CPWLActivation) (t : ℝ) : Fin a.numPieces :=
  ⟨(Finset.univ.filter fun k : Fin (a.numPieces - 1) ↦ a.breakpoints k < t).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (a.numPieces - 1)))
      (fun k ↦ a.breakpoints k < t)
    rw [Finset.card_fin] at hle; have := a.one_le; omega⟩

/-- Scalar evaluation of a `CPWLActivation`. -/
def eval (a : CPWLActivation) (t : ℝ) : ℝ :=
  a.slopes (a.pieceIdx t) * t + a.intercepts (a.pieceIdx t)

lemma eval_def (a : CPWLActivation) (t : ℝ) :
    a.eval t = a.slopes (a.pieceIdx t) * t + a.intercepts (a.pieceIdx t) := rfl

/-- Closed polyhedral interval on which piece `i : Fin a.numPieces` of `a` is active. -/
def pieceInterval (a : CPWLActivation) (i : Fin a.numPieces) : Set ℝ :=
  {t : ℝ | (∀ k : Fin (a.numPieces - 1), k.1 < i.1 → a.breakpoints k ≤ t) ∧
           (∀ k : Fin (a.numPieces - 1), i.1 ≤ k.1 → t ≤ a.breakpoints k)}

@[simp, grind =] lemma mem_pieceInterval_iff (a : CPWLActivation) (i : Fin a.numPieces)
    (t : ℝ) :
    t ∈ a.pieceInterval i ↔
      (∀ k : Fin (a.numPieces - 1), k.1 < i.1 → a.breakpoints k ≤ t) ∧
      (∀ k : Fin (a.numPieces - 1), i.1 ≤ k.1 → t ≤ a.breakpoints k) := Iff.rfl

private lemma card_fin_lt_eq' {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.1 < m).card = m := by
  have hmap : (Finset.univ.filter fun j : Fin N ↦ j.1 < m) =
      (Finset.range m).attach.map ⟨fun j ↦ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩,
        fun _ _ hab ↦ Subtype.ext (Fin.mk.injEq _ _ _ _ |>.mp hab)⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨k.1, hk, Fin.ext rfl⟩, by rintro ⟨j, hj, rfl⟩; exact hj⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma pieceIdx_le_of_not_lt (a : CPWLActivation) {t : ℝ} {k : Fin (a.numPieces - 1)}
    (hk : ¬ a.breakpoints k < t) : (a.pieceIdx t).1 ≤ k.1 := by
  have hsub : (Finset.univ.filter fun j : Fin (a.numPieces - 1) ↦ a.breakpoints j < t) ⊆
      Finset.univ.filter fun j : Fin (a.numPieces - 1) ↦ j.1 < k.1 := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by_contra fun hkj ↦
      hk ((a.strictMono.monotone (Fin.mk_le_mk.mpr (not_lt.mp hkj))).trans_lt hj.2)⟩
  exact (Finset.card_le_card hsub).trans_eq (card_fin_lt_eq' k.isLt.le)

/-- Every `a.pieceInterval i` is a convex polyhedron in `ℝ`. -/
theorem isConvexPolyhedron_pieceInterval (a : CPWLActivation) (i : Fin a.numPieces) :
    TauCeti.IsConvexPolyhedron (a.pieceInterval i) := by
  let lo : {k : Fin (a.numPieces - 1) // k.1 < i.1} → (ℝ →ᴬ[ℝ] ℝ) := fun k ↦
    ContinuousAffineMap.const ℝ ℝ (a.breakpoints k.1) - ContinuousAffineMap.id ℝ ℝ
  let hi : {k : Fin (a.numPieces - 1) // i.1 ≤ k.1} → (ℝ →ᴬ[ℝ] ℝ) := fun k ↦
    ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (a.breakpoints k.1)
  rw [show a.pieceInterval i = {t : ℝ | ∀ x, Sum.elim lo hi x t ≤ 0} by
    ext t; simp [mem_pieceInterval_iff, lo, hi]]
  exact TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim lo hi)

/-- Every real number lies in `a.pieceInterval (a.pieceIdx t)`. -/
theorem mem_pieceInterval_pieceIdx (a : CPWLActivation) (t : ℝ) :
    t ∈ a.pieceInterval (a.pieceIdx t) := by
  refine ⟨fun k hk ↦ by_contra fun hlt ↦
      (a.pieceIdx_le_of_not_lt (not_lt.mpr (not_le.mp hlt).le)).not_gt hk,
    fun k hk ↦ by_contra fun hlt ↦ ?_⟩
  have hsub : Finset.Iic k ⊆
      Finset.univ.filter fun j : Fin (a.numPieces - 1) ↦ a.breakpoints j < t := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (a.strictMono.monotone (Finset.mem_Iic.mp hj)).trans_lt (not_le.mp hlt)⟩
  have hle : k.1 + 1 ≤ (a.pieceIdx t).1 := by
    simpa [pieceIdx, Fin.card_Iic] using Finset.card_le_card hsub
  omega

/-- The piece intervals cover `ℝ`. -/
theorem pieceInterval_cover (a : CPWLActivation) (t : ℝ) :
    ∃ i : Fin a.numPieces, t ∈ a.pieceInterval i := ⟨a.pieceIdx t, a.mem_pieceInterval_pieceIdx t⟩

/-- On each `a.pieceInterval i`, `a.eval` equals `t ↦ slopes i * t + intercepts i`. -/
theorem eval_eq_on_pieceInterval (a : CPWLActivation) {i : Fin a.numPieces} {t : ℝ}
    (ht : t ∈ a.pieceInterval i) : a.eval t = a.slopes i * t + a.intercepts i := by
  let idx := a.pieceIdx t; have hmem_idx := a.mem_pieceInterval_pieceIdx t
  have hidx_le : idx.1 ≤ i.1 := by
    by_contra! hgt
    have hle : idx.1 ≤ a.numPieces - 1 := by have := idx.isLt; have := a.one_le; omega
    exact (lt_of_lt_of_le (by_contra fun hnot ↦ hgt.not_ge (a.pieceIdx_le_of_not_lt hnot))
      (ht.2 ⟨i.1, by omega⟩ le_rfl)).false
  rcases eq_or_lt_of_le hidx_le with h_eq | h_lt
  · rw [eval_def, show a.pieceIdx t = i from Fin.ext h_eq]
  · have h_step : ∀ k : Fin (a.numPieces - 1), idx.1 ≤ k.1 → k.1 < i.1 → a.breakpoints k = t :=
      fun k hlk hki ↦ le_antisymm (ht.1 k hki) (hmem_idx.2 k hlk)
    have hi_eq : i.1 = idx.1 + 1 := by
      by_contra hne; have hk1_lt : idx.1 + 1 < i.1 := by omega
      have h1_bd : idx.1 + 1 < a.numPieces - 1 := by have := i.isLt; have := a.one_le; omega
      have heq0 := h_step ⟨idx.1, by omega⟩ le_rfl (by omega)
      have heq1 := h_step ⟨idx.1 + 1, h1_bd⟩ (Nat.le_succ _) hk1_lt
      have hlt_bp : a.breakpoints ⟨idx.1, by omega⟩ < a.breakpoints ⟨idx.1 + 1, h1_bd⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      linarith
    let k : Fin (a.numPieces - 1) := ⟨idx.1, by have := i.isLt; omega⟩
    have hglue := a.glue k; rw [h_step k le_rfl (by omega)] at hglue
    have hidx : (⟨k.1, by have := k.isLt; have := a.one_le; omega⟩ : Fin a.numPieces) = idx := rfl
    have hi' : (⟨k.1 + 1, by have := k.isLt; have := a.one_le; omega⟩ : Fin a.numPieces) = i :=
      Fin.ext hi_eq.symm
    rw [eval_def]; rw [hidx, hi'] at hglue; exact hglue

private def pieceAffineMap (a : CPWLActivation) (i : Fin a.numPieces) : ℝ →ᴬ[ℝ] ℝ :=
  (a.slopes i • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ℝ (a.intercepts i)

private lemma pieceAffineMap_apply (a : CPWLActivation) (i : Fin a.numPieces) (t : ℝ) :
    a.pieceAffineMap i t = a.slopes i * t + a.intercepts i := rfl

/-- Every `CPWLActivation.eval` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_eval (a : CPWLActivation) :
    TauCeti.IsPiecewiseAffineOn a.eval Set.univ :=
  TauCeti.isPiecewiseAffineOn_of_finite (C := a.pieceInterval) (A := a.pieceAffineMap)
    a.isConvexPolyhedron_pieceInterval (fun t _ ↦ Set.mem_iUnion.mpr (a.pieceInterval_cover t))
    fun i t ⟨_, ht⟩ ↦ by rw [a.eval_eq_on_pieceInterval ht, a.pieceAffineMap_apply]

/-- Every `CPWLActivation.eval` is globally piecewise linear on `ℝ`. -/
theorem isPLOn_eval (a : CPWLActivation) : TauCeti.IsPLOn a.eval Set.univ :=
  a.isPiecewiseAffineOn_eval.isPLOn

/-- Every `CPWLActivation.eval` is continuous on `ℝ`. -/
theorem continuous_eval (a : CPWLActivation) : Continuous a.eval :=
  continuousOn_univ.mp a.isPiecewiseAffineOn_eval.continuousOn

/-- Every `CPWLActivation.eval` is globally Lipschitz with constant `max_i |slope_i|`. -/
theorem lipschitzWith_eval (a : CPWLActivation) :
    LipschitzWith (Finset.univ.sup fun i : Fin a.numPieces ↦ ‖a.slopes i‖₊) a.eval := by
  have hsup : (Finset.univ.sup fun i : Fin a.numPieces ↦ ‖(a.pieceAffineMap i).contLinear‖₊) =
      Finset.univ.sup fun i : Fin a.numPieces ↦ ‖a.slopes i‖₊ := congr_arg _ <| funext fun i ↦ by
    have hcl : (a.pieceAffineMap i).contLinear = a.slopes i • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [pieceAffineMap]
    rw [hcl, nnNorm_smul, ContinuousLinearMap.nnNorm_id, mul_one]
  rw [← lipschitzOnWith_univ, ← hsup]
  exact TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover
    (C := a.pieceInterval) (A := a.pieceAffineMap) (f := a.eval) convex_univ
    a.isConvexPolyhedron_pieceInterval (fun t _ ↦ Set.mem_iUnion.mpr (a.pieceInterval_cover t))
    fun i t ⟨_, ht⟩ ↦ by rw [a.eval_eq_on_pieceInterval ht, a.pieceAffineMap_apply]

/-- Construct a `CPWLActivation` directly from tangent nodes `S : TangentNodes ρ n`. -/
def ofTangentNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {n : ℕ} (S : TangentNodes ρ n) : CPWLActivation where
  numPieces := n; one_le := by have := S.two_le; omega
  breakpoints := S.knot; strictMono := S.strictMono_knot hα hρ
  slopes i := extSlope ρ (S.nodes i); intercepts i := extIntercept ρ (S.nodes i)
  glue k := by
    have h2 := S.two_le; have hk := k.isLt; have hm := S.strictMono_knot hα hρ
    have hL : S.knot k ∈ S.pieceInterval ⟨k.1, by omega⟩ := by
      by_cases hk0 : k.1 = 0
      · rw [S.pieceInterval_of_zero hk0]; exact le_of_eq (congrArg S.knot (Fin.ext hk0))
      · rw [S.pieceInterval_of_mid hk0 (by dsimp; omega), Set.mem_Icc]
        exact ⟨hm.monotone (Fin.mk_le_mk.mpr (Nat.sub_le k.1 1)),
          le_of_eq (congrArg S.knot (Fin.ext rfl))⟩
    have hR : S.knot k ∈ S.pieceInterval ⟨k.1 + 1, by omega⟩ := by
      by_cases hlast : k.1 + 1 = n - 1
      · rw [S.pieceInterval_of_last hlast, Set.mem_Ici]
        exact le_of_eq (congrArg S.knot (Fin.ext (by dsimp; omega)))
      · rw [S.pieceInterval_of_mid (Nat.succ_ne_zero _) hlast, Set.mem_Icc]
        exact ⟨le_of_eq (congrArg S.knot (Fin.ext (Nat.add_sub_cancel k.1 1).symm)),
          hm.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k.1))⟩
    simpa [extTangent_def] using (cpwlFromNodes_eq_on_pieceInterval hα hρ S hL).symm.trans
      (cpwlFromNodes_eq_on_pieceInterval hα hρ S hR)

/-- `CPWLActivation.ofTangentNodes` reproduces `cpwlFromNodes S` pointwise. -/
theorem eval_ofTangentNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {n : ℕ} (S : TangentNodes ρ n) : (ofTangentNodes hα hρ S).eval = cpwlFromNodes S := by
  funext t; let i : Fin n := (ofTangentNodes hα hρ S).pieceIdx t
  have hmem := (ofTangentNodes hα hρ S).mem_pieceInterval_pieceIdx t
  have hmemS : t ∈ S.pieceInterval i := by
    have := S.two_le; have hi_lt := i.isLt
    by_cases hi0 : i.1 = 0
    · rw [S.pieceInterval_of_zero hi0]
      exact hmem.2 ⟨0, by change 0 < n - 1; omega⟩ (by dsimp; omega)
    · by_cases hilast : i.1 = n - 1
      · rw [S.pieceInterval_of_last hilast]
        exact hmem.1 ⟨n - 2, by change n - 2 < n - 1; omega⟩ (by dsimp; omega)
      · rw [S.pieceInterval_of_mid hi0 hilast]
        exact ⟨hmem.1 ⟨i.1 - 1, by change i.1 - 1 < n - 1; omega⟩ (by dsimp; omega),
          hmem.2 ⟨i.1, by change i.1 < n - 1; omega⟩ le_rfl⟩
  rw [cpwlFromNodes_eq_on_pieceInterval hα hρ S hmemS, extTangent_def]
  exact (ofTangentNodes hα hρ S).eval_eq_on_pieceInterval hmem

end CPWLActivation

/-- Adapted affine cell `(region, weight, bias)` storing `R ⊆ ℝ^d` and `x ↦ W_R x + b_R`. -/
structure AffineRegion (d m : ℕ) where
  /-- Spatial cell `R ⊆ EuclideanSpace ℝ (Fin d)`. -/ region : Set (EuclideanSpace ℝ (Fin d))
  /-- Local weight matrix `W_R ∈ ℝ^{m × d}`. -/ weight : Matrix (Fin m) (Fin d) ℝ
  /-- Local bias vector `b_R ∈ ℝ^m`. -/ bias : Fin m → ℝ

namespace AffineRegion

/-- Local affine evaluation `x ↦ R.weight *ᵥ x + R.bias`. -/
def eval {d m : ℕ} (R : AffineRegion d m) (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  R.weight.mulVec x.ofLp + R.bias

lemma eval_def {d m : ℕ} (R : AffineRegion d m) (x : EuclideanSpace ℝ (Fin d)) :
    R.eval x = R.weight.mulVec x.ofLp + R.bias := rfl

@[simp, grind =] lemma eval_apply {d m : ℕ} (R : AffineRegion d m) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin m) : R.eval x i = (R.weight.mulVec x.ofLp) i + R.bias i := rfl

/-- Coordinate inner-product form `⟪w_i, x⟫ + b_i` of `R.eval x i`. -/
theorem eval_coord_eq_inner {d m : ℕ} (R : AffineRegion d m) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin m) : R.eval x i = ⟪WithLp.toLp 2 (R.weight i), x⟫_ℝ + R.bias i := by
  rw [eval_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [RCLike.inner_apply, mul_comm]

/-- Continuous affine functional `EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ` for coordinate `i` of `R`. -/
def coordContinuousAffineMap {d m : ℕ} (R : AffineRegion d m) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 (R.weight i))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (R.bias i)

@[simp] theorem coordContinuousAffineMap_apply {d m : ℕ} (R : AffineRegion d m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : R.coordContinuousAffineMap i x = R.eval x i := by
  rw [eval_coord_eq_inner]; rfl

/-- Continuous affine map `EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] (Fin m → ℝ)` represented by `R`. -/
def toContinuousAffineMap {d m : ℕ} (R : AffineRegion d m) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] (Fin m → ℝ) where
  toFun := R.eval
  linear := ContinuousLinearMap.pi fun i ↦ innerSL ℝ (WithLp.toLp 2 (R.weight i))
  map_vadd' p v := by
    ext i; simp only [vadd_eq_add, ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_coe,
      Pi.add_apply, eval_coord_eq_inner, inner_add_right]; exact add_assoc _ _ _
  cont := continuous_pi fun i ↦ by
    simp_rw [← R.coordContinuousAffineMap_apply i]
    exact (R.coordContinuousAffineMap i).continuous

@[simp] theorem toContinuousAffineMap_apply {d m : ℕ} (R : AffineRegion d m)
    (x : EuclideanSpace ℝ (Fin d)) : R.toContinuousAffineMap x = R.eval x := rfl

/-- Scalar continuous affine map `EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ` for `1`-output region `R`. -/
def toScalarContinuousAffineMap {d : ℕ} (R : AffineRegion d 1) :
    EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ := R.coordContinuousAffineMap 0

@[simp] theorem toScalarContinuousAffineMap_apply {d : ℕ} (R : AffineRegion d 1)
    (x : EuclideanSpace ℝ (Fin d)) : R.toScalarContinuousAffineMap x = R.eval x 0 :=
  R.coordContinuousAffineMap_apply 0 x

end AffineRegion

/-- Initial region `(Ω, I_d, 0_d)` for Algorithm 1 (Section 5.3). -/
def initRegion (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : AffineRegion d d where
  region := Ω; weight := 1; bias := 0

@[simp] theorem initRegion_region (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (initRegion d Ω).region = Ω := rfl

@[simp] theorem initRegion_eval (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : (initRegion d Ω).eval x = x.ofLp := by
  simp [initRegion, AffineRegion.eval_def]

/-- Composition of `R` by an affine layer `L`: `(R, L.weight * W_R, L.weight *ᵥ b_R + L.bias)`. -/
def composeAffineRegion {d m k : ℕ} (L : NeuralNetwork.AffineLayer m k) (R : AffineRegion d m) :
    AffineRegion d k where
  region := R.region; weight := L.weight * R.weight; bias := L.weight.mulVec R.bias + L.bias

@[simp] theorem composeAffineRegion_region {d m k : ℕ} (L : NeuralNetwork.AffineLayer m k)
    (R : AffineRegion d m) : (composeAffineRegion L R).region = R.region := rfl

@[simp] theorem composeAffineRegion_eval {d m k : ℕ} (L : NeuralNetwork.AffineLayer m k)
    (R : AffineRegion d m) (x : EuclideanSpace ℝ (Fin d)) :
    (composeAffineRegion L R).eval x = L.eval (R.eval x) := by
  simp [composeAffineRegion, AffineRegion.eval_def, NeuralNetwork.AffineLayer.eval_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Constructive enumeration of all piece assignments `Fin m → Fin n`. -/
def allPieceMaps : (m n : ℕ) → List (Fin m → Fin n)
  | 0, _ => [Fin.elim0]
  | m + 1, n => (List.finRange n).flatMap fun p ↦ (allPieceMaps m n).map fun σ ↦ Fin.cons p σ

theorem mem_allPieceMaps {m n : ℕ} (σ : Fin m → Fin n) : σ ∈ allPieceMaps m n := by
  induction m with
  | zero => rw [Subsingleton.elim σ Fin.elim0]; simp [allPieceMaps]
  | succ m ih =>
    have hσ : σ = Fin.cons (σ 0) (fun i ↦ σ i.succ) := by ext i; cases i using Fin.cases <;> rfl
    rw [hσ, allPieceMaps, List.mem_flatMap]
    exact ⟨σ 0, List.mem_finRange _, List.mem_map.mpr ⟨fun i ↦ σ i.succ, ih _, rfl⟩⟩

/-- Subregion of `R` determined by piece assignment `σ : Fin m → Fin a.numPieces`. -/
def cutCell {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m)
    (σ : Fin m → Fin a.numPieces) : AffineRegion d m where
  region := R.region ∩ ⋂ i : Fin m, {x | R.eval x i ∈ a.pieceInterval (σ i)}
  weight := R.weight; bias := R.bias

/-- Cut `R` along the piece-interval halfspaces of `a` across all neuron rows (`cut_region`). -/
def cutRegion {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m) : List (AffineRegion d m) :=
  (allPieceMaps m a.numPieces).map (cutCell a R)

/-- Subregion `(cutCell a R σ).region` with coefficients updated by `a` on piece `σ`. -/
def activateCell {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m)
    (σ : Fin m → Fin a.numPieces) : AffineRegion d m where
  region := (cutCell a R σ).region
  weight := Matrix.diagonal (fun i ↦ a.slopes (σ i)) * R.weight
  bias := (Matrix.diagonal (fun i ↦ a.slopes (σ i))).mulVec R.bias + fun i ↦ a.intercepts (σ i)

private lemma activateCell_eval_of_mem {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m)
    (σ : Fin m → Fin a.numPieces) {x : EuclideanSpace ℝ (Fin d)}
    (hxi : ∀ i, R.eval x i ∈ a.pieceInterval (σ i)) :
    (activateCell a R σ).eval x = NeuralNetwork.multidimAct a.eval (R.eval x) := by
  ext i; rw [NeuralNetwork.multidimAct_apply, a.eval_eq_on_pieceInterval (hxi i)]
  rw [AffineRegion.eval_apply]; dsimp only [activateCell]
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  simp only [AffineRegion.eval_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
    mul_add, Finset.mul_sum, mul_assoc]; ring

theorem activateCell_eval_eq_multidimAct {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m)
    (σ : Fin m → Fin a.numPieces) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (activateCell a R σ).region) :
    (activateCell a R σ).eval x = NeuralNetwork.multidimAct a.eval (R.eval x) :=
  activateCell_eval_of_mem a R σ fun i ↦ Set.mem_iInter.mp hx.2 i

theorem cutRegion_weight_bias {d m : ℕ} {a : CPWLActivation} {R S : AffineRegion d m}
    (hS : S ∈ cutRegion a R) : S.weight = R.weight ∧ S.bias = R.bias := by
  obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hS; exact ⟨rfl, rfl⟩

theorem biUnion_cutRegion {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m) :
    (⋃ S ∈ cutRegion a R, S.region) = R.region := by
  ext x; simp only [Set.mem_iUnion, exists_prop, cutRegion, List.mem_map]
  exact ⟨by rintro ⟨_, ⟨σ, -, rfl⟩, hx⟩; exact hx.1, fun hx ↦
    let σ : Fin m → Fin a.numPieces := fun i ↦ a.pieceIdx (R.eval x i)
    ⟨cutCell a R σ, ⟨σ, mem_allPieceMaps σ, rfl⟩, hx,
      Set.mem_iInter.mpr fun i ↦ a.mem_pieceInterval_pieceIdx (R.eval x i)⟩⟩

private lemma isConvexPolyhedron_iInter_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {S : Fin m → Set E}
    (hS : ∀ i : Fin m, TauCeti.IsConvexPolyhedron (S i)) :
    TauCeti.IsConvexPolyhedron (⋂ i : Fin m, S i) := by
  induction m with
  | zero => rw [Set.iInter_of_empty]; exact TauCeti.isConvexPolyhedron_univ
  | succ m ih =>
    rw [show (⋂ i : Fin (m + 1), S i) = S 0 ∩ ⋂ i : Fin m, S i.succ by
      ext x; simp [Fin.forall_fin_succ]]
    exact (hS 0).inter (ih (fun i ↦ hS i.succ))

theorem isConvexPolyhedron_cutCell {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m)
    (σ : Fin m → Fin a.numPieces) (hR : TauCeti.IsConvexPolyhedron R.region) :
    TauCeti.IsConvexPolyhedron (cutCell a R σ).region := by
  refine hR.inter ?_
  rw [show (⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin d) | R.eval x i ∈ a.pieceInterval (σ i)}) =
      ⋂ i : Fin m, (R.coordContinuousAffineMap i) ⁻¹' a.pieceInterval (σ i) by ext x; simp]
  exact isConvexPolyhedron_iInter_fin fun i ↦
    (a.isConvexPolyhedron_pieceInterval (σ i)).preimage (R.coordContinuousAffineMap i)

theorem isConvexPolyhedron_of_mem_cutRegion {d m : ℕ} {a : CPWLActivation}
    {R S : AffineRegion d m} (hR : TauCeti.IsConvexPolyhedron R.region)
    (hS : S ∈ cutRegion a R) : TauCeti.IsConvexPolyhedron S.region := by
  obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hS; exact isConvexPolyhedron_cutCell a R σ hR

/-- Layer-by-layer mesh refinement along `ANNChain`; omits activation on `single` (§2.1). -/
def adaptiveMeshChain (a : CPWLActivation) {d : ℕ} :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → List (AffineRegion d m) → List (AffineRegion d n)
  | _, _, NeuralNetwork.ANNChain.single L, regions => regions.map (composeAffineRegion L)
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, regions =>
      let split := (regions.map (composeAffineRegion head)).flatMap fun R ↦
        (allPieceMaps k a.numPieces).map (activateCell a R)
      adaptiveMeshChain a tail split

/-- Adapted polyhedral mesh `τ_Ω(ϑ)` for network `Φ` with activation `a` on `Ω` (Alg. 1). -/
def adaptiveMesh {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (a : CPWLActivation) (Ω : Set (EuclideanSpace ℝ (Fin d))) : List (AffineRegion d 1) :=
  adaptiveMeshChain a (Φ.chain.cast hin hout) [initRegion d Ω]

private theorem biUnion_adaptiveMeshChain (a : CPWLActivation) {d : ℕ} :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (regions : List (AffineRegion d m)),
      (⋃ R ∈ adaptiveMeshChain a c regions, R.region) = ⋃ R ∈ regions, R.region
  | _, _, NeuralNetwork.ANNChain.single L, regions => by ext x; simp [adaptiveMeshChain]
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, regions => by
    rw [adaptiveMeshChain, biUnion_adaptiveMeshChain a tail]
    ext x; simp only [Set.mem_iUnion, exists_prop, List.mem_flatMap, List.mem_map]
    exact ⟨by rintro ⟨S, ⟨R', ⟨R, hR, rfl⟩, ⟨σ, -, rfl⟩⟩, hxS⟩; exact ⟨R, hR, hxS.1⟩,
      fun ⟨R, hR, hxR⟩ ↦
        let R' := composeAffineRegion head R
        let σ : Fin k → Fin a.numPieces := fun i ↦ a.pieceIdx (R'.eval x i)
        ⟨activateCell a R' σ, ⟨R', ⟨R, hR, rfl⟩, σ, mem_allPieceMaps σ, rfl⟩, hxR,
          Set.mem_iInter.mpr fun i ↦ a.mem_pieceInterval_pieceIdx (R'.eval x i)⟩⟩

/-- Soundness (coverage): the cells of `adaptiveMesh Φ hin hout a Ω` cover `Ω` exactly. -/
theorem biUnion_adaptiveMesh {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (⋃ R ∈ adaptiveMesh Φ hin hout a Ω, R.region) = Ω := by
  rw [adaptiveMesh, biUnion_adaptiveMeshChain]; simp

private def restrictRegion {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (R : AffineRegion d m) : AffineRegion d m where
  region := R.region ∩ Ω; weight := R.weight; bias := R.bias

private lemma adaptiveMeshChain_map_restrict (a : CPWLActivation) {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (regions : List (AffineRegion d m)),
      adaptiveMeshChain a c (regions.map (restrictRegion Ω)) =
        (adaptiveMeshChain a c regions).map (restrictRegion Ω)
  | _, _, NeuralNetwork.ANNChain.single _, _ => by
      simp only [adaptiveMeshChain, List.map_map]; exact List.map_congr_left fun _ _ ↦ rfl
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, regions => by
    have hcell : ∀ (R : AffineRegion d _) (σ : Fin k → Fin a.numPieces),
        activateCell a (composeAffineRegion head (restrictRegion Ω R)) σ =
          restrictRegion Ω (activateCell a (composeAffineRegion head R) σ) := fun R σ ↦ by
      simp only [restrictRegion, activateCell, cutCell, composeAffineRegion]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, AffineRegion.eval_def]
      tauto
    have hsplit :
        ((regions.map (restrictRegion Ω)).map (composeAffineRegion head)).flatMap
            (fun R ↦ (allPieceMaps k a.numPieces).map (activateCell a R)) =
          ((regions.map (composeAffineRegion head)).flatMap fun R ↦
            (allPieceMaps k a.numPieces).map (activateCell a R)).map (restrictRegion Ω) := by
      induction regions with
      | nil => simp
      | cons R rs ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append]; rw [ih, List.map_map]
        congr 1; exact List.map_congr_left fun σ _ ↦ hcell R σ
    rw [adaptiveMeshChain, adaptiveMeshChain, hsplit, adaptiveMeshChain_map_restrict a Ω tail]

/-- Every cell of `adaptiveMesh Φ hin hout a Ω` has the form `K'.region ∩ Ω` over `Set.univ`. -/
theorem adaptiveMesh_eq_map_inter {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    adaptiveMesh Φ hin hout a Ω =
      (adaptiveMesh Φ hin hout a Set.univ).map (fun R ↦ ⟨R.region ∩ Ω, R.weight, R.bias⟩) := by
  rw [adaptiveMesh, adaptiveMesh, show [initRegion d Ω] =
    ([initRegion d Set.univ]).map (restrictRegion Ω) by simp [initRegion, restrictRegion]]
  exact adaptiveMeshChain_map_restrict a Ω (Φ.chain.cast hin hout) [initRegion d Set.univ]

private theorem isConvexPolyhedron_adaptiveMeshChain (a : CPWLActivation) {d : ℕ} :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (regions : List (AffineRegion d m)),
      (∀ R ∈ regions, TauCeti.IsConvexPolyhedron R.region) →
      ∀ R ∈ adaptiveMeshChain a c regions, TauCeti.IsConvexPolyhedron R.region
  | _, _, NeuralNetwork.ANNChain.single L, _, hreg, _, hR => by
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.mp hR; exact hreg R₀ hR₀
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, _, hreg, R, hR => by
    refine isConvexPolyhedron_adaptiveMeshChain a tail _ (fun S hS ↦ ?_) R hR
    obtain ⟨R', hR', hS'⟩ := List.mem_flatMap.mp hS
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.mp hR'; obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hS'
    exact isConvexPolyhedron_cutCell a (composeAffineRegion head R₀) σ (hreg R₀ hR₀)

/-- If `Ω` is a convex polyhedron, every cell `R ∈ adaptiveMesh Φ hin hout a Ω` is polyhedral. -/
theorem isConvexPolyhedron_of_mem_adaptiveMesh {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (a : CPWLActivation)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.IsConvexPolyhedron Ω)
    {R : AffineRegion d 1} (hR : R ∈ adaptiveMesh Φ hin hout a Ω) :
    TauCeti.IsConvexPolyhedron R.region :=
  isConvexPolyhedron_adaptiveMeshChain a (Φ.chain.cast hin hout) [initRegion d Ω]
    (fun R₀ hR₀ ↦ by rw [List.mem_singleton.mp hR₀]; exact hΩ) R hR

/-- If `Ω` is convex, every cell `R ∈ adaptiveMesh Φ hin hout a Ω` is convex. -/
theorem convex_of_mem_adaptiveMesh {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Convex ℝ Ω) {R : AffineRegion d 1} (hR : R ∈ adaptiveMesh Φ hin hout a Ω) :
    Convex ℝ R.region := by
  rw [adaptiveMesh_eq_map_inter] at hR; obtain ⟨K', hK', rfl⟩ := List.mem_map.mp hR
  exact lem_convexity_of_convex (isConvexPolyhedron_of_mem_adaptiveMesh Φ hin hout a
    TauCeti.isConvexPolyhedron_univ hK').convex hΩ

/-- Repaired Lemma 3 for `adaptiveMesh`: each cell `R` is `K'.region ∩ Ω` with `K'` convex
polyhedral; if `R.region` is non-convex, `K'.region ∩ ∂Ω` and `closure R.region ∩ ∂Ω` meet. -/
theorem adaptiveMesh_cell_convexity_or_frontier {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (a : CPWLActivation)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {R : AffineRegion d 1}
    (hR : R ∈ adaptiveMesh Φ hin hout a Ω) :
    ∃ K' ∈ adaptiveMesh Φ hin hout a Set.univ,
      R.region = K'.region ∩ Ω ∧ Convex ℝ K'.region ∧
      (¬ Convex ℝ R.region →
        (K'.region ∩ frontier Ω).Nonempty ∧ (closure R.region ∩ frontier Ω).Nonempty ∧
          (IsClosed Ω → (R.region ∩ frontier Ω).Nonempty)) := by
  rw [adaptiveMesh_eq_map_inter] at hR; obtain ⟨K', hK', rfl⟩ := List.mem_map.mp hR
  have hK'conv : Convex ℝ K'.region := (isConvexPolyhedron_of_mem_adaptiveMesh Φ hin hout a
    TauCeti.isConvexPolyhedron_univ hK').convex
  exact ⟨K', hK', rfl, hK'conv, fun hnot ↦ ⟨(lem_convexity_frontier hK'conv hnot).1,
    (lem_convexity_frontier hK'conv hnot).2, fun hcl ↦ lem_convexity_closed hK'conv hcl hnot⟩⟩

private lemma nnRealize_eq_chain_realize {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nnRealize Φ hin hout ρ x = (Φ.chain.cast hin hout).realize ρ x.ofLp 0 := by
  rw [nnRealize_apply, NeuralNetwork.ANN.realizeEuclidScalar_apply,
    NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANNChain.realize_cast]; rfl

private theorem adaptiveMeshChain_eval_eq (a : CPWLActivation) {d : ℕ} :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (regions : List (AffineRegion d m))
      (f : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)),
      (∀ R ∈ regions, ∀ x ∈ R.region, f x = R.eval x) →
      ∀ R ∈ adaptiveMeshChain a c regions, ∀ x ∈ R.region, c.realize a.eval (f x) = R.eval x
  | _, _, NeuralNetwork.ANNChain.single L, _, f, hf, _, hR, x, hx => by
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.mp hR
    rw [NeuralNetwork.ANNChain.realize_single, composeAffineRegion_eval, hf R₀ hR₀ x hx]
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, _, f, hf, R, hR, x, hx => by
    refine adaptiveMeshChain_eval_eq a tail _
      (fun y ↦ NeuralNetwork.multidimAct a.eval (head.eval (f y))) (fun S hS y hy ↦ ?_)
      R hR x hx
    obtain ⟨R', hR', hS'⟩ := List.mem_flatMap.mp hS
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.mp hR'; obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hS'
    rw [activateCell_eval_eq_multidimAct a _ σ hy, composeAffineRegion_eval, hf R₀ hR₀ y hy.1]

/-- Local exactness: `nnRealize Φ hin hout a.eval x = R.eval x 0` on `R ∈ adaptiveMesh`. -/
theorem nnRealize_eq_of_mem_adaptiveMesh {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {R : AffineRegion d 1} (hR : R ∈ adaptiveMesh Φ hin hout a Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R.region) :
    nnRealize Φ hin hout a.eval x = R.eval x 0 := by
  rw [nnRealize_eq_chain_realize]
  exact congrFun (adaptiveMeshChain_eval_eq a (Φ.chain.cast hin hout) [initRegion d Ω]
    (fun y ↦ y.ofLp) (fun R₀ hR₀ y _ ↦ by rw [List.mem_singleton.mp hR₀, initRegion_eval])
    R hR x hx) 0

private lemma adaptiveMesh_univ_cover_get {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ ⋃ i : Fin (adaptiveMesh Φ hin hout a Set.univ).length,
      (adaptiveMesh Φ hin hout a Set.univ)[i].region := by
  obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.mp
    (biUnion_adaptiveMesh Φ hin hout a Set.univ ▸ Set.mem_univ x)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR; exact Set.mem_iUnion.mpr ⟨i, hxR⟩

private lemma adaptiveMesh_univ_eqOn {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation)
    (i : Fin (adaptiveMesh Φ hin hout a Set.univ).length) :
    Set.EqOn (nnRealize Φ hin hout a.eval)
      ((adaptiveMesh Φ hin hout a Set.univ)[i].toScalarContinuousAffineMap)
      (Set.univ ∩ (adaptiveMesh Φ hin hout a Set.univ)[i].region) := fun x ⟨_, hx⟩ ↦ by
  rw [AffineRegion.toScalarContinuousAffineMap_apply]
  exact nnRealize_eq_of_mem_adaptiveMesh Φ hin hout a Set.univ (List.get_mem _ i) hx

/-- Every feedforward network with a `CPWLActivation` is globally piecewise affine on `ℝ^d`. -/
theorem isPiecewiseAffineOn_nnRealize_cpwl {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) :
    TauCeti.IsPiecewiseAffineOn (nnRealize Φ hin hout a.eval) Set.univ :=
  let regions := adaptiveMesh Φ hin hout a Set.univ
  TauCeti.isPiecewiseAffineOn_of_finite
    (C := fun i : Fin regions.length ↦ regions[i].region)
    (A := fun i : Fin regions.length ↦ regions[i].toScalarContinuousAffineMap)
    (fun i ↦ isConvexPolyhedron_of_mem_adaptiveMesh Φ hin hout a
      TauCeti.isConvexPolyhedron_univ (List.get_mem regions i))
    (fun x _ ↦ adaptiveMesh_univ_cover_get Φ hin hout a x) (adaptiveMesh_univ_eqOn Φ hin hout a)

/-- Every feedforward network with a `CPWLActivation` is globally piecewise linear on `ℝ^d`. -/
theorem isPLOn_nnRealize_cpwl {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) :
    TauCeti.IsPLOn (nnRealize Φ hin hout a.eval) Set.univ :=
  (isPiecewiseAffineOn_nnRealize_cpwl Φ hin hout a).isPLOn

/-- Every feedforward network with a `CPWLActivation` is continuous on `ℝ^d`. -/
theorem continuous_nnRealize_cpwl {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) :
    Continuous (nnRealize Φ hin hout a.eval) :=
  continuousOn_univ.mp (isPiecewiseAffineOn_nnRealize_cpwl Φ hin hout a).continuousOn

/-- Every feedforward network with a `CPWLActivation` is globally Lipschitz on `ℝ^d`. -/
theorem exists_lipschitzWith_nnRealize_cpwl {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) :
    ∃ K : ℝ≥0, LipschitzWith K (nnRealize Φ hin hout a.eval) :=
  let regions := adaptiveMesh Φ hin hout a Set.univ
  ⟨Finset.univ.sup fun i : Fin regions.length ↦
      ‖regions[i].toScalarContinuousAffineMap.contLinear‖₊,
    lipschitzOnWith_univ.mp <| TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover
      (C := fun i : Fin regions.length ↦ regions[i].region)
      (A := fun i : Fin regions.length ↦ regions[i].toScalarContinuousAffineMap)
      (f := nnRealize Φ hin hout a.eval) convex_univ
      (fun i ↦ isConvexPolyhedron_of_mem_adaptiveMesh Φ hin hout a
        TauCeti.isConvexPolyhedron_univ (List.get_mem regions i))
      (fun x _ ↦ adaptiveMesh_univ_cover_get Φ hin hout a x)
      (adaptiveMesh_univ_eqOn Φ hin hout a)⟩

/-- Hyperplane list `(w_i, ξ_k - b_i)` from every neuron row `i` and breakpoint `ξ_k`. -/
def regionHyperplanes {d m : ℕ} (a : CPWLActivation) (R : AffineRegion d m) :
    List (StrongDual ℝ (EuclideanSpace ℝ (Fin d)) × ℝ) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange (a.numPieces - 1)).map fun k ↦
    (innerSL ℝ (WithLp.toLp 2 (R.weight i)), a.breakpoints k - R.bias i)

/-- Finite list of all activation hyperplanes across the layerwise mesh expansion of `c`. -/
def chainHyperplanes (a : CPWLActivation) {d : ℕ} :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → List (AffineRegion d m) →
      List (StrongDual ℝ (EuclideanSpace ℝ (Fin d)) × ℝ)
  | _, _, NeuralNetwork.ANNChain.single _, _ => []
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, regions =>
      let composed := regions.map (composeAffineRegion head)
      let split := composed.flatMap fun R ↦ (allPieceMaps k a.numPieces).map (activateCell a R)
      composed.flatMap (regionHyperplanes a) ++ chainHyperplanes a tail split

/-- Finite list of all activation hyperplanes attached to network `Φ` and CPWL activation `a`. -/
def networkHyperplanes {d : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (a : CPWLActivation) :
    List (StrongDual ℝ (EuclideanSpace ℝ (Fin d)) × ℝ) :=
  chainHyperplanes a (Φ.chain.cast hin hout) [initRegion d Set.univ]

private lemma exists_pieceInterval_of_dichotomy {E : Type*} (a : CPWLActivation) (h : E → ℝ)
    {D : Set E} (hdich : ∀ k : Fin (a.numPieces - 1), (∀ x ∈ D, h x ≤ a.breakpoints k) ∨
      (∀ x ∈ D, a.breakpoints k ≤ h x)) :
    ∃ p : Fin a.numPieces, ∀ x ∈ D, h x ∈ a.pieceInterval p := by
  classical
  let A : Finset (Fin (a.numPieces - 1)) :=
    Finset.univ.filter fun k ↦ ¬ ∀ x ∈ D, h x ≤ a.breakpoints k
  have hA_down : ∀ {j k : Fin (a.numPieces - 1)}, k ∈ A → j ≤ k → j ∈ A := fun hk hjk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, fun hle ↦ hk.2 fun x hx ↦
      (hle x hx).trans (a.strictMono.monotone hjk)⟩
  have hle_of_notMem : ∀ {k}, k ∉ A → ∀ x ∈ D, h x ≤ a.breakpoints k := fun hk ↦ by
    simpa [A] using hk
  by_cases hAne : A.Nonempty
  · set k₀ := A.max' hAne
    refine ⟨⟨k₀.1 + 1, by have := k₀.isLt; have := a.one_le; omega⟩, fun x hx ↦ ⟨fun k hk ↦ ?_,
      fun k hk ↦ hle_of_notMem (fun hm ↦ (A.le_max' k hm).not_gt (Fin.mk_lt_mk.mpr hk)) x hx⟩⟩
    exact ((hdich k).resolve_left (Finset.mem_filter.mp
      (hA_down (A.max'_mem hAne) (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hk)))).2) x hx
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    exact ⟨⟨0, a.one_le⟩, fun x hx ↦ ⟨fun _ hk ↦ by simp at hk,
      fun k _ ↦ hle_of_notMem (hAne ▸ Finset.notMem_empty k) x hx⟩⟩

private theorem refineByHyperplanes_chain (a : CPWLActivation) {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (regions : List (AffineRegion d m))
      (f : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)) (R₀ : AffineRegion d m), R₀ ∈ regions →
      (∀ x ∈ D, f x = R₀.eval x) →
      (∀ p ∈ chainHyperplanes a c regions, (∀ x ∈ D, p.1 x ≤ p.2) ∨ (∀ x ∈ D, p.2 ≤ p.1 x)) →
      ∃ R ∈ adaptiveMeshChain a c regions, ∀ x ∈ D, c.realize a.eval (f x) = R.eval x
  | _, _, NeuralNetwork.ANNChain.single L, _, f, R₀, hR₀, hf, _ =>
    ⟨composeAffineRegion L R₀, List.mem_map.mpr ⟨R₀, hR₀, rfl⟩, fun x hx ↦ by
      rw [NeuralNetwork.ANNChain.realize_single, composeAffineRegion_eval, hf x hx]⟩
  | _, _, @NeuralNetwork.ANNChain.cons _ k _ head tail, regions, f, R₀, hR₀, hf, hdich => by
    let R' := composeAffineRegion head R₀
    have hR'_mem : R' ∈ regions.map (composeAffineRegion head) := List.mem_map.mpr ⟨R₀, hR₀, rfl⟩
    have hrow : ∀ i : Fin k, ∃ p : Fin a.numPieces, ∀ x ∈ D, R'.eval x i ∈ a.pieceInterval p :=
      fun i ↦ exists_pieceInterval_of_dichotomy a (fun x ↦ R'.eval x i) fun j ↦ by
        have hp_mem : (innerSL ℝ (WithLp.toLp 2 (R'.weight i)), a.breakpoints j - R'.bias i) ∈
            chainHyperplanes a (NeuralNetwork.ANNChain.cons head tail) regions :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨R', hR'_mem,
            List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
              List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩⟩)
        rcases hdich _ hp_mem with hle | hge
        · left; intro x hx; rw [AffineRegion.eval_coord_eq_inner]
          have h1 : ⟪WithLp.toLp 2 (R'.weight i), x⟫_ℝ ≤ _ := hle x hx; linarith
        · right; intro x hx; rw [AffineRegion.eval_coord_eq_inner]
          have h1 : _ ≤ ⟪WithLp.toLp 2 (R'.weight i), x⟫_ℝ := hge x hx; linarith
    choose σ hσ using hrow; let S := activateCell a R' σ
    exact refineByHyperplanes_chain a D tail _
      (fun y ↦ NeuralNetwork.multidimAct a.eval (head.eval (f y))) S
      (List.mem_flatMap.mpr ⟨R', hR'_mem, List.mem_map.mpr ⟨σ, mem_allPieceMaps σ, rfl⟩⟩)
      (fun x hx ↦ by
        rw [hf x hx, ← composeAffineRegion_eval]
        exact (activateCell_eval_of_mem a R' σ fun i ↦ hσ i x hx).symm)
      fun p hp ↦ hdich p (List.mem_append_right _ hp)

/-- Refining a polyhedral subdivision along `networkHyperplanes Φ hin hout a` yields a
subdivision `cells'` on each cell of which `nnRealize Φ hin hout a.eval` is affine. -/
theorem refineByHyperplanes_networkHyperplanes {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (a : CPWLActivation)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : Convex.IsPolyhedralSubdivision Ω cells) :
    ∃ cells' : Finset (Set (EuclideanSpace ℝ (Fin d))),
      Convex.IsPolyhedralSubdivision Ω cells' ∧
      (∀ D ∈ cells', D.Nonempty) ∧ (∀ D ∈ cells', ∃ C ∈ cells, D ⊆ C) ∧
      ∀ D ∈ cells', ∃ A : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ,
        Set.EqOn (nnRealize Φ hin hout a.eval) A D := by
  obtain ⟨cells', hsub', hne', hcont', hside'⟩ :=
    hsub.refineByHyperplanes (networkHyperplanes Φ hin hout a)
  refine ⟨cells', hsub', hne', hcont', fun D hD ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := refineByHyperplanes_chain a D (Φ.chain.cast hin hout)
    [initRegion d Set.univ] (fun y ↦ y.ofLp) (initRegion d Set.univ)
    (List.mem_singleton.mpr rfl) (fun _ _ ↦ (initRegion_eval _ _ _).symm) (hside' D hD)
  refine ⟨R.toScalarContinuousAffineMap, fun x hx ↦ ?_⟩
  rw [nnRealize_eq_chain_realize, congrFun (hR x hx) 0, R.toScalarContinuousAffineMap_apply]

/-- Single-layer ANN witness on `openNonConvexUnion2D` with non-convex cell disjoint from `∂Ω`. -/
theorem lem_convexity_counterexample_adaptiveMesh :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1)
      (a : CPWLActivation) (R : AffineRegion 2 1),
      R ∈ adaptiveMesh Φ hin hout a openNonConvexUnion2D ∧
      ¬ Convex ℝ R.region ∧ R.region ∩ frontier openNonConvexUnion2D = ∅ := by
  refine ⟨⟨2, 1, NeuralNetwork.ANNChain.single ⟨0, 0⟩⟩, rfl, rfl,
    ⟨1, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun _ ↦ 1, fun _ ↦ 0, fun k ↦ k.elim0⟩,
    composeAffineRegion ⟨0, 0⟩ (initRegion 2 openNonConvexUnion2D),
    by simp [adaptiveMesh, adaptiveMeshChain],
    by simpa [composeAffineRegion, initRegion] using not_convex_openNonConvexUnion2D, ?_⟩
  simp only [composeAffineRegion, initRegion]
  exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hfr⟩ ↦
    hfr.2 (isOpen_openNonConvexUnion2D.interior_eq.symm ▸ hx)

end AdaptiveMeshAlgorithm

/-! ### Appendix B.1: 1D Normalized Cutting and 2D Segment Intersection + Sign Erratum -/

section CuttingAlgorithms

/-- Normalized coordinate `t_{i,j} = (2 ξ - (h_+ + h_-)) / (h_+ - h_-)` (Appendix B.1). -/
def normalizedCutCoord (h_neg h_pos ξ : ℝ) : ℝ := (2 * ξ - (h_pos + h_neg)) / (h_pos - h_neg)

/-- 1D cut abscissa `p_{i,j} = (p_- + p_+)/2 + (t / 2)(p_+ - p_-)` (Appendix B.1). -/
def cutPoint1D (p_neg p_pos t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p_neg + p_pos) + (t / 2) * (p_pos - p_neg)

theorem normalizedCutCoord_def (h_neg h_pos ξ : ℝ) :
    normalizedCutCoord h_neg h_pos ξ = (2 * ξ - (h_pos + h_neg)) / (h_pos - h_neg) := rfl

theorem cutPoint1D_def (p_neg p_pos t : ℝ) :
    cutPoint1D p_neg p_pos t = (1 / 2 : ℝ) * (p_neg + p_pos) + (t / 2) * (p_pos - p_neg) := rfl

/-- Exact antecedent identity for 1D normalized cutting (Appendix B.1). -/
theorem cutPoint1D_eval_eq {w b p_neg p_pos ξ : ℝ} (hne : w * p_neg + b ≠ w * p_pos + b) :
    let h := fun x : ℝ ↦ w * x + b
    h (cutPoint1D p_neg p_pos (normalizedCutCoord (h p_neg) (h p_pos) ξ)) = ξ := by
  have hden : (w * p_pos + b) - (w * p_neg + b) ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [cutPoint1D, normalizedCutCoord]; field_simp [hden]; ring

/-- `normalizedCutCoord h_neg h_pos ξ ∈ [-1, 1]` iff `ξ` lies between `h_neg` and `h_pos`. -/
theorem normalizedCutCoord_mem_Icc_iff {h_neg h_pos ξ : ℝ} (hne : h_neg ≠ h_pos) :
    normalizedCutCoord h_neg h_pos ξ ∈ Set.Icc (-1 : ℝ) 1 ↔
      ξ ∈ Set.Icc (min h_neg h_pos) (max h_neg h_pos) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le, Set.mem_Icc, Set.mem_Icc,
      normalizedCutCoord_def, le_div_iff₀ (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le, Set.mem_Icc, Set.mem_Icc,
      normalizedCutCoord_def, le_div_iff_of_neg (sub_neg.mpr hgt),
      div_le_iff_of_neg (sub_neg.mpr hgt)]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For `p_neg < p_pos`, `cutPoint1D p_neg p_pos t ∈ [p_neg, p_pos]` iff `t ∈ [-1, 1]`. -/
theorem cutPoint1D_mem_Icc_iff {p_neg p_pos : ℝ} (hlt : p_neg < p_pos) (t : ℝ) :
    cutPoint1D p_neg p_pos t ∈ Set.Icc p_neg p_pos ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < p_pos - p_neg := sub_pos.mpr hlt; simp only [Set.mem_Icc, cutPoint1D_def]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Combined 1D normalized cutting characterization (Appendix B.1). -/
theorem cut1D_range_iff {w b p_neg p_pos ξ : ℝ} (hp : p_neg < p_pos)
    (hne : w * p_neg + b ≠ w * p_pos + b) :
    let h := fun x : ℝ ↦ w * x + b; let t := normalizedCutCoord (h p_neg) (h p_pos) ξ
    let p := cutPoint1D p_neg p_pos t
    h p = ξ ∧ (ξ ∈ Set.Icc (min (h p_neg) (h p_pos)) (max (h p_neg) (h p_pos)) ↔
        t ∈ Set.Icc (-1 : ℝ) 1) ∧ (t ∈ Set.Icc (-1 : ℝ) 1 ↔ p ∈ Set.Icc p_neg p_pos) :=
  ⟨cutPoint1D_eval_eq hne, (normalizedCutCoord_mem_Icc_iff hne).symm,
    (cutPoint1D_mem_Icc_iff hp _).symm⟩

/-- `2 × 2` matrix `[DeltaP₁, -DeltaP₂]` for the 2D segment-intersection system. -/
def segmentMatrix (DeltaP₁ DeltaP₂ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then DeltaP₁ i else -DeltaP₂ i

/-- Exact linear-system equivalence for 2D segment intersection with corrected RHS `Pbar₂ - Pbar₁`
(Appendix B.1). -/
theorem segmentIntersection_iff (Pbar₁ Pbar₂ DeltaP₁ DeltaP₂ : EuclideanSpace ℝ (Fin 2))
    (s t : ℝ) :
    Pbar₁ + s • DeltaP₁ = Pbar₂ + t • DeltaP₂ ↔
      (segmentMatrix DeltaP₁ DeltaP₂).mulVec ![s, t] = (Pbar₂ - Pbar₁).ofLp := by
  rw [PiLp.ext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, segmentMatrix, Matrix.of_apply, ↓reduceIte, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Counterexample for Appendix B.1 sign erratum (`Pbar₁ - Pbar₂` puts point off segment). -/
theorem segmentIntersection_sign_erratum :
    let Pbar₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let DeltaP₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let Pbar₂ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1 / 2]
    let DeltaP₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let M := segmentMatrix DeltaP₁ DeltaP₂
    let s : ℝ := 1 / 2; let t : ℝ := -(1 / 2); let Q := Pbar₁ + s • DeltaP₁
    M.det ≠ 0 ∧ s ∈ Set.Icc (-1 : ℝ) 1 ∧ t ∈ Set.Icc (-1 : ℝ) 1 ∧
      Q = Pbar₂ + t • DeltaP₂ ∧ M.mulVec ![s, t] = (Pbar₂ - Pbar₁).ofLp ∧
      M.mulVec ![-s, -t] = (Pbar₁ - Pbar₂).ofLp ∧
      (∀ s' t' : ℝ, M.mulVec ![s', t'] = (Pbar₁ - Pbar₂).ofLp → s' = -s ∧ t' = -t) ∧
      (Pbar₁ + (-s) • DeltaP₁) ∉ segment ℝ (Pbar₂ - DeltaP₂) (Pbar₂ + DeltaP₂) := by
  intro Pbar₁ DeltaP₁ Pbar₂ DeltaP₂ M s t Q
  have hdet : M.det = -1 := by rw [Matrix.det_fin_two]; simp [M, segmentMatrix, DeltaP₁, DeltaP₂]
  have hQ : Q = Pbar₂ + t • DeltaP₂ := by
    ext i; fin_cases i
    · simp [Q, Pbar₁, DeltaP₁, Pbar₂, DeltaP₂, s, t]; norm_num
    · simp [Q, Pbar₁, DeltaP₁, Pbar₂, DeltaP₂, s, t]
  have hrhs_bad : M.mulVec ![-s, -t] = (Pbar₁ - Pbar₂).ofLp := by
    ext i; fin_cases i
    · simp [M, segmentMatrix, Matrix.mulVec, dotProduct, Pbar₁, Pbar₂, DeltaP₁, DeltaP₂, s, t]
      norm_num
    · simp [M, segmentMatrix, Matrix.mulVec, dotProduct, Pbar₁, Pbar₂, DeltaP₁, DeltaP₂, s, t]
  have huniq : ∀ s' t' : ℝ, M.mulVec ![s', t'] = (Pbar₁ - Pbar₂).ofLp → s' = -s ∧ t' = -t := by
    intro s' t' heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [M, segmentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pbar₁, Pbar₂,
      DeltaP₁, DeltaP₂] at h0 h1; exact ⟨by dsimp [s]; linarith, by dsimp [t]; linarith⟩
  have hnot_seg : (Pbar₁ + (-s) • DeltaP₁) ∉ segment ℝ (Pbar₂ - DeltaP₂) (Pbar₂ + DeltaP₂) := by
    rintro ⟨a, b, _, _, hab, hcomb⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hcomb
    simp [Pbar₁, DeltaP₁, Pbar₂, DeltaP₂, s] at h0
    linarith [show a * (3 / 2 : ℝ) + b * (3 / 2 : ℝ) = 3 / 2 by linear_combination (3 / 2) * hab]
  refine ⟨by rw [hdet]; norm_num, by norm_num [s], by norm_num [t], hQ,
    (segmentIntersection_iff Pbar₁ Pbar₂ DeltaP₁ DeltaP₂ s t).mp hQ, hrhs_bad, huniq, hnot_seg⟩

end CuttingAlgorithms

/-! ### Section 5.6 & Appendix B.2: Convex Polygon Decomposition and Quadrature Bridge -/

section PolygonDecompositionAndQuadrature

private theorem finRotate_iterate_val' {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ y : Fin n, (finRotate n y).val = (y.val + 1) % n := fun y ↦ by
      by_cases hy : y.val + 1 < n
      · rw [Fin.coe_finRotate_of_add_one_lt hy, Nat.mod_eq_of_lt hy]
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        rw [show y = Fin.last r from Fin.ext (by have := y.isLt; simp; omega),
          finRotate_last, Fin.val_zero]; simp
    rw [hstep, ih, Nat.mod_add_mod, add_assoc]

private theorem iterate_rotate_apply' {P : Type*} {n : ℕ} (poly : Polygon P n) (t : ℕ)
    (i : Fin n) : (Polygon.rotate^[t] poly) i = poly ((finRotate n)^[t] i) := by
  induction t generalizing poly with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, ih, Polygon.rotate_apply, Function.iterate_succ_apply']

private theorem isStrictlyPosConvex_iterate_rotate {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o)
    (t : ℕ) : (Polygon.rotate^[t] poly).IsStrictlyPosConvex o := by
  induction t generalizing poly with
  | zero => exact h
  | succ _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((Polygon.isStrictlyPosConvex_rotate_iff o poly).mpr h)

private theorem areaForm_triple_pos {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    0 < o.areaForm (poly b -ᵥ poly a) (poly c -ᵥ poly a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  have hrot := isStrictlyPosConvex_iterate_rotate h a.val
  have h0 : (finRotate (m + 3))^[a.val] 0 = a :=
    Fin.ext (by simp [finRotate_iterate_val', Nat.mod_eq_of_lt a.isLt])
  have hb' : (finRotate (m + 3))^[a.val] ⟨b.val - a.val, by omega⟩ = b := Fin.ext (by
    rw [finRotate_iterate_val', show b.val - a.val + a.val = b.val by omega,
      Nat.mod_eq_of_lt b.isLt])
  have hc' : (finRotate (m + 3))^[a.val] ⟨c.val - a.val, by omega⟩ = c := Fin.ext (by
    rw [finRotate_iterate_val', show c.val - a.val + a.val = c.val by omega,
      Nat.mod_eq_of_lt c.isLt])
  have hpos := hrot.areaForm_vsub_zero_pos (a := ⟨b.val - a.val, by omega⟩)
    (b := ⟨c.val - a.val, by omega⟩) (by change 0 < b.val - a.val; omega)
    (by change b.val - a.val < c.val - a.val; omega)
  rwa [iterate_rotate_apply', iterate_rotate_apply', iterate_rotate_apply', h0, hb', hc'] at hpos

private theorem areaForm_triple_cyclic_pos {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    0 < o.areaForm (poly b -ᵥ poly a) (poly c -ᵥ poly a) ∧
      0 < o.areaForm (poly c -ᵥ poly b) (poly a -ᵥ poly b) ∧
      0 < o.areaForm (poly a -ᵥ poly c) (poly b -ᵥ poly c) := by
  have h0 := areaForm_triple_pos h hab hbc
  let htri : Affine.Triangle ℝ P :=
    ⟨![poly a, poly b, poly c], (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp h0.ne'⟩
  have hconv : htri.toPolygon.IsStrictlyPosConvex o := by
    rw [htri.toPolygon_isStrictlyPosConvex_iff, Polygon.signedArea_three]
    simpa [htri] using mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) h0
  exact ⟨h0,
    by simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, htri, finRotate_apply] using
      hconv.vertex_mem_openEdgeHalfPlane 1 0 (by decide) (by decide),
    by simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, htri, finRotate_apply] using
      hconv.vertex_mem_openEdgeHalfPlane 2 1 (by decide) (by decide)⟩

/-- Every strictly order-preserving sub-polygon of a strictly positively convex polygon (`r ≥ 3`)
is again strictly positively convex. -/
theorem IsStrictlyPosConvex.subpolygon {E P : Type*} {n r : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon P n} (h : poly.IsStrictlyPosConvex o)
    (hr : 3 ≤ r) {ι : Fin r → Fin n} (hι : StrictMono ι) :
    (⟨poly ∘ ι⟩ : Polygon P r).IsStrictlyPosConvex o := by
  refine ⟨hr, fun i k hki hkr ↦ ?_⟩; have : NeZero r := ⟨by omega⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  change 0 < o.areaForm (poly (ι (finRotate r i)) -ᵥ poly (ι i)) (poly (ι k) -ᵥ poly (ι i))
  by_cases hi_last : i.val + 1 < r
  · have hrot : finRotate r i = ⟨i.val + 1, hi_last⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hi_last)
    rw [hrot]
    have hlt_step : ι i < ι ⟨i.val + 1, hi_last⟩ := hι (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    rcases lt_or_gt_of_ne hki with hk_lt | hk_gt
    · exact (areaForm_triple_cyclic_pos h (hι hk_lt) hlt_step).2.1
    · have hne_succ : k ≠ ⟨i.val + 1, hi_last⟩ := by rwa [← hrot]
      have hsucc_lt : (⟨i.val + 1, hi_last⟩ : Fin r) < k := by
        change i.val + 1 < k.val; have : k.val ≠ i.val + 1 := fun he ↦ hne_succ (Fin.ext he)
        change i.val < k.val at hk_gt; omega
      exact (areaForm_triple_cyclic_pos h hlt_step (hι hsucc_lt)).1
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    have hil : i = Fin.last r' := Fin.ext (by have := i.isLt; simp at hi_last ⊢; omega)
    have hrot : finRotate r'.succ i = 0 := by rw [hil, finRotate_last]
    rw [hrot]
    have h0k : 0 < k := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm (by simpa [hrot] using hkr))
    exact (areaForm_triple_cyclic_pos h (hι h0k)
      (hι (lt_of_le_of_ne (by rw [hil]; exact Fin.le_last k) hki))).2.2

private lemma fanTriangle_closedInterior_eq {E : Type*} {m : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon E (m + 3)} (h : poly.IsStrictlyPosConvex o)
    (j : ℕ) (hj : j < m + 1) :
    (h.fanTriangle ⟨j, hj⟩).closedInterior = convexHull ℝ
      ({poly ⟨0, Nat.zero_lt_succ _⟩, poly ⟨j + 1, by omega⟩,
        poly ⟨j + 2, by omega⟩} : Set E) := by
  have h0 := h.fanTriangle_points_zero ⟨j, hj⟩
  have h1 := (h.fanTriangle_points_one ⟨j, hj⟩).trans (congrArg poly (Fin.ext rfl))
  have h2 := (h.fanTriangle_points_two ⟨j, hj⟩).trans (congrArg poly (Fin.ext rfl))
  rw [← (h.fanTriangle ⟨j, hj⟩).convexHull_eq_closedInterior]
  congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k; exacts [Or.inl h0, Or.inr (Or.inl h1), Or.inr (Or.inr h2)]
  · rintro (rfl | rfl | rfl); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]

private lemma hull_eq_iUnion_convexHull_three {E : Type*} {q : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} (hq : 3 ≤ q) {Q : Polygon E q} (hQ : Q.IsStrictlyPosConvex o) :
    Q.hull ℝ = ⋃ j : Fin (q - 2), convexHull ℝ
      ({Q ⟨0, by omega⟩, Q ⟨j.val + 1, by omega⟩, Q ⟨j.val + 2, by omega⟩} : Set E) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, (Nat.sub_add_cancel hq).symm⟩
  rw [hQ.hull_eq_iUnion_fanTriangle]; ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩,
      by rwa [← fanTriangle_closedInterior_eq hQ j.val j.isLt]⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩,
      by rwa [fanTriangle_closedInterior_eq hQ j.val (by omega)]⟩⟩

/-- Left-subpolygon index injection along chord `(0, k)`. -/
def chordLeftIdx (m k : ℕ) (hk : k < m + 3) : Fin (k + 1) → Fin (m + 3) :=
  fun i ↦ ⟨i.val, by omega⟩

/-- Right-subpolygon index injection along chord `(0, k)`. -/
def chordRightIdx (m k : ℕ) (hk : k < m + 3) (i : Fin (m + 3 - k + 1)) : Fin (m + 3) :=
  if i.val = 0 then ⟨0, by omega⟩ else ⟨k + i.val - 1, by have := i.isLt; omega⟩

private lemma strictMono_chordRightIdx (m k : ℕ) (hk2 : 2 ≤ k) (hk : k < m + 3) :
    StrictMono (chordRightIdx m k hk) := fun i j hij ↦ by
  dsimp [chordRightIdx]; split_ifs with hi hj
  · exact absurd (Fin.ext (hi.trans hj.symm)) hij.ne
  · change 0 < k + j.val - 1; omega
  · exfalso; change i.val < j.val at hij; omega
  · change k + i.val - 1 < k + j.val - 1; change i.val < j.val at hij; omega

private lemma chordRightIdx_succ (m k : ℕ) (hk2 : 2 ≤ k) (hk : k < m + 3)
    (t : ℕ) (ht : t + 1 < m + 3 - k + 1) :
    chordRightIdx m k hk ⟨t + 1, ht⟩ = ⟨(k - 1) + t + 1, by omega⟩ :=
  Fin.ext (by dsimp [chordRightIdx]; omega)

/-- Splitting a strictly positively convex `(m + 3)`-gon along chord `(0, k)` yields two convex
sub-polygons covering `poly.hull ℝ` with `μHE[2]`-null intersection. -/
theorem IsStrictlyPosConvex.hull_split_chord {E : Type*} {m : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    [MeasurableSpace E] [BorelSpace E]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon E (m + 3)} (h : poly.IsStrictlyPosConvex o)
    {k : ℕ} (hk2 : 2 ≤ k) (hk_lt : k + 1 < m + 3) :
    let L : Polygon E (k + 1) := ⟨poly ∘ chordLeftIdx m k (by omega)⟩
    let R : Polygon E (m + 3 - k + 1) := ⟨poly ∘ chordRightIdx m k (by omega)⟩
    L.IsStrictlyPosConvex o ∧ R.IsStrictlyPosConvex o ∧
      poly.hull ℝ = L.hull ℝ ∪ R.hull ℝ ∧ μHE[2] (L.hull ℝ ∩ R.hull ℝ) = 0 := by
  intro L R
  have hL := IsStrictlyPosConvex.subpolygon h (by omega) (ι := chordLeftIdx m k (by omega))
    fun _ _ s ↦ s
  have hR :=
    IsStrictlyPosConvex.subpolygon h (by omega) (strictMono_chordRightIdx m k hk2 (by omega))
  have hfanL : L.hull ℝ =
      ⋃ j : Fin (k - 1), (h.fanTriangle ⟨j.val, by omega⟩).closedInterior := by
    rw [hull_eq_iUnion_convexHull_three (by omega) hL]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩,
        by rw [fanTriangle_closedInterior_eq h j.val (by omega)]; exact hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩,
        by rw [fanTriangle_closedInterior_eq h j.val (by omega)] at hj; exact hj⟩⟩
  have hfanR : R.hull ℝ = ⋃ j : Fin (m + 1 - (k - 1)),
      (h.fanTriangle ⟨(k - 1) + j.val, by omega⟩).closedInterior := by
    rw [hull_eq_iUnion_convexHull_three (by omega) hR]; ext x; simp only [Set.mem_iUnion]
    have hz : ∀ h0, chordRightIdx m k (by omega) ⟨0, h0⟩ = ⟨0, Nat.zero_lt_succ _⟩ := fun _ ↦ rfl
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, ?_⟩⟩
    · rw [fanTriangle_closedInterior_eq h ((k - 1) + j.val) (by omega)]
      dsimp only [R, Function.comp_apply] at hj
      rwa [hz, chordRightIdx_succ m k hk2 _ j.val, chordRightIdx_succ m k hk2 _ (j.val + 1)] at hj
    · rw [fanTriangle_closedInterior_eq h ((k - 1) + j.val) (by omega)] at hj
      dsimp only [R, Function.comp_apply]
      rwa [hz, chordRightIdx_succ m k hk2 _ j.val, chordRightIdx_succ m k hk2 _ (j.val + 1)]
  have hcov : poly.hull ℝ = L.hull ℝ ∪ R.hull ℝ := by
    rw [h.hull_eq_iUnion_fanTriangle, hfanL, hfanR]; ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, by rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> [exact ⟨⟨j.val, by omega⟩, hj⟩;
      exact ⟨⟨(k - 1) + j.val, by omega⟩, hj⟩]⟩
    by_cases hjlt : j.val < k - 1
    · exact Or.inl ⟨⟨j.val, hjlt⟩, hj⟩
    · exact Or.inr ⟨⟨j.val - (k - 1), by omega⟩,
        (show (⟨(k - 1) + (j.val - (k - 1)), by omega⟩ : Fin (m + 1)) = j from
          Fin.ext (by dsimp; omega)) ▸ hj⟩
  have hnull : μHE[2] (L.hull ℝ ∩ R.hull ℝ) = 0 := by
    rw [hfanL, hfanR, Set.iUnion_inter]
    refine measure_iUnion_null fun _ ↦ ?_; rw [Set.inter_iUnion]
    exact measure_iUnion_null fun _ ↦ h.euclideanHausdorffMeasure_inter_fanTriangle fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp at hv; omega
  exact ⟨hL, hR, hcov, hnull⟩

/-- Recursive decomposition of any strictly positively convex `(m + 3)`-gon into `(m + 1) / 2`
quadrangles and `(m + 1) % 2 ≤ 1` triangles with `μHE[2]`-null overlaps (§5.6, App. B.2). -/
theorem IsStrictlyPosConvex.exists_quadrangle_triangle_decomposition {E : Type*} {m : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    [MeasurableSpace E] [BorelSpace E]
    {o : Orientation ℝ E (Fin 2)} {poly : Polygon E (m + 3)} (h : poly.IsStrictlyPosConvex o) :
    ∃ (quads : List (Polygon E 4)) (tris : List (Affine.Triangle ℝ E)),
      quads.length = (m + 1) / 2 ∧ tris.length = (m + 1) % 2 ∧ tris.length ≤ 1 ∧
      (∀ Q ∈ quads, Q.IsStrictlyPosConvex o) ∧
      (∀ T ∈ tris, T.toPolygon.IsStrictlyPosConvex o) ∧
      poly.hull ℝ = (⋃ Q ∈ quads, Q.hull ℝ) ∪ (⋃ T ∈ tris, T.closedInterior) ∧
      (∀ i j : Fin quads.length, i ≠ j → μHE[2] (quads[i].hull ℝ ∩ quads[j].hull ℝ) = 0) ∧
      (∀ Q ∈ quads, ∀ T ∈ tris, μHE[2] (Q.hull ℝ ∩ T.closedInterior) = 0) := by
  revert poly h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro poly h
    rcases m with _ | _ | m
    · refine ⟨[], [h.fanTriangle 0], by simp, by simp, by simp, fun _ hQ ↦ (nomatch hQ),
        fun T hT ↦ ?_, by rw [h.hull_eq_iUnion_fanTriangle]; ext x; simp,
        fun i ↦ Fin.elim0 i, fun _ hQ ↦ (nomatch hQ)⟩
      rw [List.mem_singleton.mp hT]
      have hpoly : (h.fanTriangle 0).toPolygon = poly := Polygon.ext fun i ↦ by
        fin_cases i; exacts [h.fanTriangle_points_zero 0, h.fanTriangle_points_one 0,
          h.fanTriangle_points_two 0]
      rwa [hpoly]
    · refine ⟨[poly], [], by simp, by simp, by simp, fun Q hQ ↦ (List.mem_singleton.mp hQ) ▸ h,
        fun _ hT ↦ (nomatch hT), by ext x; simp, fun i j hij ↦ by
          have hi := i.isLt; have hj := j.isLt; simp only [List.length_singleton] at hi hj
          exact absurd (Fin.ext (by omega)) hij,
        fun _ _ _ hT ↦ (nomatch hT)⟩
    · obtain ⟨hL, hR, hcovLR, hnullLR⟩ :=
        IsStrictlyPosConvex.hull_split_chord h (m := m + 2) (k := 3) (by decide) (by omega)
      let L : Polygon E 4 := ⟨poly ∘ chordLeftIdx (m + 2) 3 (by omega)⟩
      let R : Polygon E (m + 3) := ⟨poly ∘ chordRightIdx (m + 2) 3 (by omega)⟩
      obtain ⟨quads, tris, hql, htl, htl1, hqc, htc, hcovR, hqq, hqt⟩ := ih m (by omega) hR
      have hR_sub : ∀ Q ∈ quads, Q.hull ℝ ⊆ R.hull ℝ := fun Q hQ x hx ↦
        hcovR.symm ▸ Or.inl (Set.mem_iUnion₂.mpr ⟨Q, hQ, hx⟩)
      have hT_sub : ∀ T ∈ tris, T.closedInterior ⊆ R.hull ℝ := fun T hT x hx ↦
        hcovR.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩)
      refine ⟨L :: quads, tris, by simp [hql]; omega, by rw [htl]; omega, htl1,
        fun Q hQ ↦ by rcases List.mem_cons.mp hQ with rfl | hQ; exacts [hL, hqc Q hQ], htc,
        ?_, fun i j hij ↦ ?_, fun Q hQ T hT ↦ ?_⟩
      · rw [hcovLR, hcovR]; ext x; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons,
          exists_prop, exists_eq_or_imp]
        refine ⟨by rintro (h1 | h2 | h3); exacts [Or.inl (.inl h1), Or.inl (.inr h2), Or.inr h3],
          by rintro ((h1 | h2) | h3); exacts [Or.inl h1, Or.inr (.inl h2), Or.inr (.inr h3)]⟩
      · cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact measure_mono_null (Set.inter_subset_inter_right _
              (hR_sub _ (List.getElem_mem _))) hnullLR
        | succ i => cases j using Fin.cases with
          | zero => rw [Set.inter_comm]; exact measure_mono_null (Set.inter_subset_inter_right _
              (hR_sub _ (List.getElem_mem _))) hnullLR
          | succ j => exact hqq i j fun he ↦ hij (congrArg Fin.succ he)
      · rcases List.mem_cons.mp hQ with rfl | hQ
        · exact measure_mono_null (Set.inter_subset_inter_right _ (hT_sub T hT)) hnullLR
        · exact hqt Q hQ T hT

/-- Concrete strictly positively convex octagon in `ℝ²` (Appendix B.2). -/
def convexOctagon : Polygon (EuclideanSpace ℝ (Fin 2)) 8 :=
  ⟨![!₂[1, 0], !₂[2, 1], !₂[2, 2], !₂[1, 3], !₂[0, 3], !₂[-1, 2], !₂[-1, 1], !₂[0, 0]]⟩

/-- First quadrangle `(0, 1, 2, 3)` of `convexOctagon` (`(1, 2, 3, 4)` in 1-based text). -/
def octQuad₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![convexOctagon 0, convexOctagon 1, convexOctagon 2, convexOctagon 3]⟩

/-- Second quadrangle `(3, 4, 5, 6)` of `convexOctagon` (`(4, 5, 6, 7)` in 1-based text). -/
def octQuad₁ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![convexOctagon 3, convexOctagon 4, convexOctagon 5, convexOctagon 6]⟩

/-- Third quadrangle `(6, 7, 0, 3)` of `convexOctagon` (`(7, 8, 1, 4)` in 1-based text). -/
def octQuad₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![convexOctagon 6, convexOctagon 7, convexOctagon 0, convexOctagon 3]⟩

/-- `convexOctagon` is strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_convexOctagon :
    convexOctagon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hki hkr ⊢
  all_goals
    first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | (simp [convexOctagon, finRotate_apply]; done)
    | (simp [convexOctagon, finRotate_apply]; norm_num)

private lemma oct_sub4 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (ι : Fin 4 → Fin 8)
    (hι : ∀ a b : Fin 4, a < b → ι a < ι b)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hQ : ∀ i, poly (ι i) = Q i) :
    Q.IsStrictlyPosConvex stdPlaneOrientation := by
  rw [show Q = ⟨poly ∘ ι⟩ from Polygon.ext fun i ↦ (hQ i).symm]
  exact IsStrictlyPosConvex.subpolygon h (hr := by decide) fun a b hab ↦ hι a b hab

theorem isStrictlyPosConvex_octQuad₀ : octQuad₀.IsStrictlyPosConvex stdPlaneOrientation :=
  oct_sub4 isStrictlyPosConvex_convexOctagon ![0, 1, 2, 3] (by decide) fun i ↦ by
    fin_cases i <;> rfl

theorem isStrictlyPosConvex_octQuad₁ : octQuad₁.IsStrictlyPosConvex stdPlaneOrientation :=
  oct_sub4 isStrictlyPosConvex_convexOctagon ![3, 4, 5, 6] (by decide) fun i ↦ by
    fin_cases i <;> rfl

theorem isStrictlyPosConvex_octQuad₂ : octQuad₂.IsStrictlyPosConvex stdPlaneOrientation :=
  oct_sub4 (isStrictlyPosConvex_iterate_rotate isStrictlyPosConvex_convexOctagon 6) ![0, 1, 2, 5]
    (by decide) fun i ↦ by fin_cases i <;> simp [octQuad₂]

/-- `octQuad₀`, `octQuad₁`, `octQuad₂` cover `convexOctagon.hull ℝ` with `volume`-null overlap
and signed areas `2`, `3 / 2`, `7 / 2` summing to `7`. -/
theorem hull_convexOctagon_eq_union_quads :
    convexOctagon.hull ℝ = octQuad₀.hull ℝ ∪ octQuad₁.hull ℝ ∪ octQuad₂.hull ℝ ∧
      volume (octQuad₀.hull ℝ ∩ octQuad₁.hull ℝ) = 0 ∧
      volume (octQuad₀.hull ℝ ∩ octQuad₂.hull ℝ) = 0 ∧
      volume (octQuad₁.hull ℝ ∩ octQuad₂.hull ℝ) = 0 ∧
      convexOctagon.signedArea stdPlaneOrientation = 7 ∧
      octQuad₀.signedArea stdPlaneOrientation = 2 ∧
      octQuad₁.signedArea stdPlaneOrientation = 3 / 2 ∧
      octQuad₂.signedArea stdPlaneOrientation = 7 / 2 := by
  obtain ⟨-, hH6, hcov1, hnull1⟩ := IsStrictlyPosConvex.hull_split_chord
    isStrictlyPosConvex_convexOctagon (m := 5) (k := 3) (by decide) (by decide)
  let H6 : Polygon (EuclideanSpace ℝ (Fin 2)) 6 := ⟨convexOctagon ∘ chordRightIdx 5 3 (by decide)⟩
  obtain ⟨-, -, hcov2, hnull2⟩ := IsStrictlyPosConvex.hull_split_chord
    ((Polygon.isStrictlyPosConvex_rotate_iff _ _).mpr hH6)
    (m := 3) (k := 3) (by decide) (by decide)
  have hQ0_eq : (⟨convexOctagon ∘ chordLeftIdx 5 3 (by decide)⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 4) = octQuad₀ := by ext i; fin_cases i <;> rfl
  have hQ1_eq : (⟨H6.rotate ∘ chordLeftIdx 3 3 (by decide)⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 4) = octQuad₁ := by
    ext i; fin_cases i <;> simp [H6, chordLeftIdx, chordRightIdx, octQuad₁, finRotate_apply]
  have hQ2_eq : (⟨H6.rotate ∘ chordRightIdx 3 3 (by decide)⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 4) = Polygon.rotate^[3] octQuad₂ := by
    ext i; fin_cases i <;> simp [H6, chordRightIdx, octQuad₂, finRotate_apply]
  have hrot3 : (Polygon.rotate^[3] octQuad₂).hull ℝ = octQuad₂.hull ℝ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Polygon.hull_rotate]
  rw [hQ0_eq] at hcov1 hnull1; rw [hQ1_eq, hQ2_eq] at hcov2 hnull2
  rw [Polygon.hull_rotate] at hcov2; rw [hrot3] at hcov2 hnull2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2] at hnull1 hnull2
  have harea : convexOctagon.signedArea stdPlaneOrientation = 7 := by
    rw [Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_eight]
    simp [convexOctagon, finRotate_apply]; norm_num
  refine ⟨by rw [hcov1, hcov2, Set.union_assoc],
    measure_mono_null (Set.inter_subset_inter_right _ (hcov2 ▸ Set.subset_union_left)) hnull1,
    measure_mono_null (Set.inter_subset_inter_right _ (hcov2 ▸ Set.subset_union_right)) hnull1,
    hnull2, harea,
    by rw [Polygon.signedArea_four_eq_diag]; simp [octQuad₀, convexOctagon]; norm_num,
    by rw [Polygon.signedArea_four_eq_diag]; simp [octQuad₁, convexOctagon]; norm_num,
    by rw [Polygon.signedArea_four_eq_diag]; simp [octQuad₂, convexOctagon]; norm_num⟩

/-- Every strictly positively convex `7`-gon decomposes into `2` quadrangles and `1` triangle. -/
theorem heptagon_quadrangle_triangle_decomposition {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 7}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ (quads : List (Polygon (EuclideanSpace ℝ (Fin 2)) 4))
      (tris : List (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))),
      quads.length = 2 ∧ tris.length = 1 ∧
      (∀ Q ∈ quads, Q.IsStrictlyPosConvex stdPlaneOrientation) ∧
      (∀ T ∈ tris, T.toPolygon.IsStrictlyPosConvex stdPlaneOrientation) ∧
      poly.hull ℝ = (⋃ Q ∈ quads, Q.hull ℝ) ∪ (⋃ T ∈ tris, T.closedInterior) := by
  obtain ⟨quads, tris, hql, htl, _, hqc, htc, hcov, -⟩ :=
    IsStrictlyPosConvex.exists_quadrangle_triangle_decomposition h (m := 4)
  exact ⟨quads, tris, by simpa using hql, by simpa using htl, hqc, htc, hcov⟩

/-- Exact 1D Gauss–Legendre integration of `P(u(x))` on `[a, b] ⊆ R.region` (`deg P ≤ 2M+1`). -/
theorem gaussLegendreUnitRule_exact_on_adaptiveMesh_cell (M : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (a_act : CPWLActivation)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) {R : AffineRegion 1 1}
    (hR : R ∈ adaptiveMesh Φ hin hout a_act Ω) {a b : ℝ}
    (hsub : ∀ t ∈ Set.uIcc a b, WithLp.toLp 2 (fun _ : Fin 1 ↦ t) ∈ R.region)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2 * M + 1) :
    (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a)
        (fun t ↦ P.eval (nnRealize Φ hin hout a_act.eval (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)))) =
      ∫ t in a..b,
        P.eval (nnRealize Φ hin hout a_act.eval (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) := by
  let L : ℝ[X] := Polynomial.C (R.bias 0) + Polynomial.C (R.weight 0 0) * Polynomial.X
  let Q : ℝ[X] := P.comp L
  have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <| by
    simpa using (Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le
  have hQ_deg : Q.natDegree ≤ 2 * M + 1 := (Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul_left P.natDegree hL_deg)).trans (by simpa using hP)
  have haff : ∀ t : ℝ, R.eval (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) 0 = L.eval t := fun t ↦ by
    simp [AffineRegion.eval_apply, Matrix.mulVec, dotProduct, L]; ring
  have hpt : ∀ {t}, t ∈ Set.uIcc a b →
      P.eval (nnRealize Φ hin hout a_act.eval (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) =
        Q.eval t := fun ht ↦ by
    rw [nnRealize_eq_of_mem_adaptiveMesh Φ hin hout a_act Ω hR (hsub _ ht), haff _,
      Polynomial.eval_comp]
  have hnodes : ∀ j : Fin (M + 1),
      a + (b - a) * (Quadrature.gaussLegendreUnitRule M).nodes j ∈ Set.uIcc a b := fun j ↦ by
    have hj := Quadrature.isInUnitInterval_gaussLegendreUnitRule M j
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab, Set.mem_Icc]; exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
    · rw [Set.uIcc_of_ge hba, Set.mem_Icc]; exact ⟨by nlinarith [hj.2], by nlinarith [hj.1]⟩
  have hcongr_quad : (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a)
        (fun t ↦ P.eval (nnRealize Φ hin hout a_act.eval (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)))) =
      (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a) (fun t ↦ Q.eval t) :=
    Quadrature.UnitRule.evalInterval_congr _ _ _ fun j ↦ hpt (hnodes j)
  rw [hcongr_quad, intervalIntegral.integral_congr fun _ ht ↦ hpt ht]
  simpa [add_sub_cancel] using
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly a (b - a) hQ_deg

/-- Canonical affine parameterization of a triangle `T` from reference `(Fin 2 → ℝ)`. -/
def refToTriangleMap {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Affine.Triangle ℝ E) :
    (Fin 2 → ℝ) →ᵃ[ℝ] E where
  toFun z := (1 - z 0 - z 1) • T.points 0 + z 0 • T.points 1 + z 1 • T.points 2
  linear :=
    { toFun z := z 0 • (T.points 1 - T.points 0) + z 1 • (T.points 2 - T.points 0)
      map_add' _ _ := by simp [add_smul]; abel
      map_smul' _ _ := by simp [smul_add, smul_smul] }
  map_vadd' _ _ := by
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_smul, sub_smul,
      smul_sub]; abel

@[simp] theorem refToTriangleMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Triangle ℝ E) (z : Fin 2 → ℝ) :
    refToTriangleMap T z = (1 - z 0 - z 1) • T.points 0 + z 0 • T.points 1 + z 1 • T.points 2 :=
  rfl

theorem refToTriangleMap_mem_closedInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Triangle ℝ E) {z : Fin 2 → ℝ} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1)
    (hzsum : z 0 + z 1 ≤ 1) : refToTriangleMap T z ∈ T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  let wt : Fin 3 → ℝ := ![1 - z 0 - z 1, z 0, z 1]
  have hwt : ∑ i : Fin 3, wt i = 1 := by simp [Fin.sum_univ_three, wt]; ring
  rw [← show Finset.univ.affineCombination ℝ T.points wt = refToTriangleMap T z from by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt, Fin.sum_univ_three]; rfl]
  exact affineCombination_mem_convexHull (fun i _ ↦ by fin_cases i <;> simp [wt] <;> linarith) hwt

/-- 2D triangle quadrature bridge (Section 5.6): `Quadrature.triangleStroudQuad m` integrates
`Q(x, u(x))` pulled back via `refToTriangleMap T` exactly whenever `Q.totalDegree + 1 < 2 * m`. -/
theorem triangleStroudQuad_exact_on_affine_triangle (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (a_act : CPWLActivation)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) {R : AffineRegion 2 1}
    (hR : R ∈ adaptiveMesh Φ hin hout a_act Ω)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (hTR : T.closedInterior ⊆ R.region)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree < 2 * m) :
    let u := nnRealize Φ hin hout a_act.eval; let φ := refToTriangleMap T
    Quadrature.triangleIntegral (fun z ↦ MvPolynomial.eval z P) =
      Quadrature.triangleStroudQuad m (fun z ↦ MvPolynomial.eval z P) ∧
    ∃ L_u : MvPolynomial (Fin 2) ℝ, L_u.totalDegree ≤ 1 ∧
      (∀ z : Fin 2 → ℝ, 0 ≤ z 0 → 0 ≤ z 1 → z 0 + z 1 ≤ 1 → u (φ z) = MvPolynomial.eval z L_u) ∧
      ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree + 1 < 2 * m →
        Quadrature.triangleIntegral (fun z ↦ MvPolynomial.eval z Q * u (φ z)) =
          Quadrature.triangleStroudQuad m (fun z ↦ MvPolynomial.eval z Q * u (φ z)) := by
  intro u φ; let A := R.toScalarContinuousAffineMap
  let L_u : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (A (T.points 0)) +
    MvPolynomial.C (A (T.points 1) - A (T.points 0)) * MvPolynomial.X 0 +
    MvPolynomial.C (A (T.points 2) - A (T.points 0)) * MvPolynomial.X 1
  have hL_deg : L_u.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by
        simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_rfl]))))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_rfl])))
  have hA_φ : ∀ z : Fin 2 → ℝ, A (φ z) = MvPolynomial.eval z L_u := fun z ↦ by
    let wt : Fin 3 → ℝ := ![1 - z 0 - z 1, z 0, z 1]
    have hwt : ∑ i : Fin 3, wt i = 1 := by simp [Fin.sum_univ_three, wt]; ring
    change A.toAffineMap (φ z) = _
    rw [show φ z = Finset.univ.affineCombination ℝ T.points wt from by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt, Fin.sum_univ_three]; rfl,
      Finset.map_affineCombination _ _ _ hwt,
      Finset.affineCombination_eq_linear_combination _ _ _ hwt, Fin.sum_univ_three]
    simp [wt, smul_eq_mul]
    simp only [L_u, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
  have hu_eq : ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → 0 ≤ z 1 → z 0 + z 1 ≤ 1 →
      u (φ z) = MvPolynomial.eval z L_u := fun z hz0 hz1 hzsum ↦ by
    rw [← hA_φ z, AffineRegion.toScalarContinuousAffineMap_apply]
    exact nnRealize_eq_of_mem_adaptiveMesh Φ hin hout a_act Ω hR
      (hTR (refToTriangleMap_mem_closedInterior T hz0 hz1 hzsum))
  refine ⟨Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad hP, L_u, hL_deg, hu_eq,
    fun Q hQ ↦ ?_⟩
  rw [show Quadrature.triangleIntegral (fun z ↦ MvPolynomial.eval z Q * u (φ z)) =
      Quadrature.triangleIntegral (fun z ↦ MvPolynomial.eval z (Q * L_u)) from by
      rw [Quadrature.triangleIntegral_def, Quadrature.triangleIntegral_def]
      refine intervalIntegral.integral_congr fun x hx ↦
        intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [Set.uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
      rw [MvPolynomial.eval_mul, hu_eq ![x, y] hx.1 hy.1 (by simp; linarith [hy.2])],
    show Quadrature.triangleStroudQuad m (fun z ↦ MvPolynomial.eval z Q * u (φ z)) =
      Quadrature.triangleStroudQuad m (fun z ↦ MvPolynomial.eval z (Q * L_u)) from by
      simp only [Quadrature.triangleStroudQuad_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨h0, h1, hsum⟩ := Quadrature.triangleStroudNode_mem_interior m p
      rw [MvPolynomial.eval_mul, hu_eq _ h0.le h1.le hsum.le]]
  exact Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad (m := m)
    ((MvPolynomial.totalDegree_mul Q L_u).trans_lt (by omega))

end PolygonDecompositionAndQuadrature

end Papers.arxiv_2303_11617
