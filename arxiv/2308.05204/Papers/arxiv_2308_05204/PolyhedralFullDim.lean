module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.RegularPolytope
public import Papers.arxiv_2308_05204.OneDCNDP

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polyhedral Theory Helpers, Boundedness, and Full-Dimensionality of $\mathcal{P}_1$

Formalization of general finite-dimensional polyhedral dimension/facet tools, nonemptiness and
boundedness characterization of the 1-DCNDP LP-relaxation polytope $\mathcal{P}_1$,
full-dimensionality of $\mathcal{P}_1$ for $b \ge 1$ (Proposition 1), and boundary sharpness for
$b \le 0$.

## Main declarations

- General polyhedral helpers: `affineIndependent_of_linearIndependent_sub`,
  `isFullDimensional_of_affineIndependent`, `isFace_inter_hyperplane_of_le`,
  `isFacet_inter_hyperplane_of_affineIndependent`, `finrank_oneDCNDP_ambient`.
- Nonemptiness and boundedness/compactness of $\mathcal{P}_1$: `nonempty_oneDCNDPPolytope`,
  `not_isBounded_oneDCNDPPolytope`, `isBounded_oneDCNDPPolytope_of_isEmpty`,
  `isCompact_oneDCNDPPolytope_of_isEmpty`, `isCompactPolyhedron_oneDCNDPPolytope_of_isEmpty`,
  `isCompact_oneDCNDPPolytope_iff`, `isBounded_oneDCNDPPolytope_inter_box`,
  `isCompact_oneDCNDPPolytope_inter_box`, `isCompactPolyhedron_oneDCNDPPolytope_inter_box`.
- Proposition 1 and sharpness: `isFullDimensional_oneDCNDPPolytope`,
  `oneDCNDPPolytope_eq_empty_of_lt_zero`, `not_isFullDimensional_oneDCNDPPolytope_of_le_zero`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`, Section 2.1):
- Polytope `\eqref{polytope1}` ($\mathcal{P}_1$): `nonempty_oneDCNDPPolytope`,
  `not_isBounded_oneDCNDPPolytope`, `isCompact_oneDCNDPPolytope_iff`,
  `isCompactPolyhedron_oneDCNDPPolytope_inter_box`.
- Proposition 1 (Tables `table-aff1` and `table-lin1`, full-dimensionality of $\mathcal{P}_1$ for
  $b \ge 1$): `isFullDimensional_oneDCNDPPolytope`, `oneDCNDPPolytope_eq_empty_of_lt_zero`,
  `not_isFullDimensional_oneDCNDPPolytope_of_le_zero`.
-/

public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-! ### General Finite-Dimensional Polyhedral Helpers -/

/-- A family `s : Fin (k + 1) → E` is affinely independent whenever the `k` differences
`s i.succ - s 0` are linearly independent. -/
theorem affineIndependent_of_linearIndependent_sub
    {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} {s : Fin (k + 1) → E}
    (hli : LinearIndependent ℝ (fun i : Fin k ↦ s i.succ - s 0)) :
    AffineIndependent ℝ s := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ s 0]
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  have hfun : (fun x : {x : Fin (k + 1) // x ≠ 0} ↦ s x.1 -ᵥ s 0) =
      (fun i : Fin k ↦ s i.succ - s 0) ∘ e.symm := by
    ext x
    simp [e, vsub_eq_sub]
  rw [hfun]
  exact hli.comp e.symm e.symm.injective

/-- A subset `P` of a finite-dimensional real vector space containing `finrank ℝ E + 1` affinely
independent points is full-dimensional (`affineSpan ℝ P = ⊤`). -/
theorem isFullDimensional_of_affineIndependent
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {s : Fin (Module.finrank ℝ E + 1) → E}
    (haff : AffineIndependent ℝ s) (hsP : ∀ i, s i ∈ P) :
    Convex.IsFullDimensional P := by
  rw [Convex.isFullDimensional_iff, eq_top_iff]
  have htop : affineSpan ℝ (Set.range s) = ⊤ :=
    haff.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (Fintype.card_fin _)
  rw [← htop]
  exact affineSpan_mono ℝ (Set.range_subset_iff.mpr hsP)

/-- If a continuous linear functional `l` satisfies `l x ≤ c` on `P`, then `P ∩ {x | l x = c}` is
a face of `P`. -/
theorem isFace_inter_hyperplane_of_le
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} (l : StrongDual ℝ E) (c : ℝ) (hle : ∀ x ∈ P, l x ≤ c) :
    Convex.IsFace P (P ∩ {x | l x = c}) := by
  rintro ⟨x₀, hx₀P, hx₀eq⟩
  refine ⟨l, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hxP ↦ ⟨fun hxc y hyP ↦ (hle y hyP).trans_eq hxc.symm, fun hmax ↦ ?_⟩
  exact le_antisymm (hle x hxP) (hx₀eq ▸ hmax x₀ hx₀P)

/-- A valid inequality `l x ≤ c` (`l ≠ 0`) on a full-dimensional set `P` defines a facet
`P ∩ {x | l x = c}` whenever `P ∩ {x | l x = c}` contains `finrank ℝ E` affinely independent
points. -/
theorem isFacet_inter_hyperplane_of_affineIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hPfull : Convex.IsFullDimensional P)
    (l : StrongDual ℝ E) (hl : l ≠ 0) (c : ℝ) (hle : ∀ x ∈ P, l x ≤ c)
    {s : Fin (Module.finrank ℝ E) → E}
    (haff : AffineIndependent ℝ s) (hs : ∀ i, s i ∈ P ∩ {x | l x = c}) :
    Convex.IsFacet P (P ∩ {x | l x = c}) := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
    exact hl (ContinuousLinearMap.ext fun x ↦ by
      rw [@Subsingleton.elim E hsub x 0, map_zero, zero_apply])
  let F : Set E := P ∩ {x | l x = c}
  have hvecP : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, hPfull]
    simp
  have hadimP : Convex.affineDim P = Module.finrank ℝ E := by
    rw [Convex.affineDim_def, hvecP, finrank_top]
  have hker_le : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, haF, b, hbF, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe, map_sub,
      haF.2, hbF.2, sub_self]
  have hl_ne_lin : (l.toLinearMap : Module.Dual ℝ E) ≠ 0 := fun h0 ↦
    hl (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
  have hker_dim : Module.finrank ℝ (LinearMap.ker l.toLinearMap) + 1 = Module.finrank ℝ E :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hl_ne_lin
  have hadimF_upper : Convex.affineDim F ≤ Module.finrank ℝ (LinearMap.ker l.toLinearMap) :=
    Submodule.finrank_mono hker_le
  have hadimF_lower : Module.finrank ℝ E - 1 ≤ Convex.affineDim F := by
    let eCast : Fin ((Module.finrank ℝ E - 1) + 1) ≃ Fin (Module.finrank ℝ E) :=
      finCongr (Nat.sub_add_cancel hdim_pos)
    have haff' : AffineIndependent ℝ (s ∘ eCast) := haff.comp_embedding eCast.toEmbedding
    have hli : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ E - 1) ↦
        (s ∘ eCast) i.succ - (s ∘ eCast) 0) := by
      have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ (s ∘ eCast) 0).mp haff'
      let eSub : Fin (Module.finrank ℝ E - 1) ≃
          {x : Fin ((Module.finrank ℝ E - 1) + 1) // x ≠ 0} :=
        { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
          invFun := fun x ↦ x.1.pred x.2
          left_inv := fun i ↦ Fin.pred_succ i
          right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
      have hfun : (fun i : Fin (Module.finrank ℝ E - 1) ↦
          (s ∘ eCast) i.succ - (s ∘ eCast) 0) =
          (fun x : {x : Fin ((Module.finrank ℝ E - 1) + 1) // x ≠ 0} ↦
            (s ∘ eCast) x.1 -ᵥ (s ∘ eCast) 0) ∘ eSub := by
        ext i
        simp [eSub, vsub_eq_sub]
      rw [hfun]
      exact hli0.comp eSub eSub.injective
    have hspan_le : Submodule.span ℝ (Set.range (fun i : Fin (Module.finrank ℝ E - 1) ↦
        (s ∘ eCast) i.succ - (s ∘ eCast) 0)) ≤ vectorSpan ℝ F := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact vsub_mem_vectorSpan ℝ (hs (eCast i.succ)) (hs (eCast 0))
    calc
      Module.finrank ℝ E - 1
        = Fintype.card (Fin (Module.finrank ℝ E - 1)) := (Fintype.card_fin _).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Fin (Module.finrank ℝ E - 1) ↦
            (s ∘ eCast) i.succ - (s ∘ eCast) 0))) := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ (vectorSpan ℝ F) := Submodule.finrank_mono hspan_le
      _ = Convex.affineDim F := rfl
  have hFneP : F ≠ P := by
    intro hFP
    have htop_le : (⊤ : Submodule ℝ E) ≤ LinearMap.ker l.toLinearMap := by
      rw [← hvecP, ← hFP]
      exact hker_le
    apply hl
    ext v
    have hv : v ∈ LinearMap.ker l.toLinearMap := htop_le Submodule.mem_top
    simpa using hv
  refine ⟨isFace_inter_hyperplane_of_le l c hle, ⟨s ⟨0, hdim_pos⟩, hs ⟨0, hdim_pos⟩⟩, hFneP, ?_⟩
  change Convex.affineDim F + 1 = Convex.affineDim P
  omega

/-- Dimension of the ambient space `(G.edgeSet → ℝ) × (V → ℝ)` of the 1-DCNDP formulation. -/
theorem finrank_oneDCNDP_ambient {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Module.finrank ℝ ((G.edgeSet → ℝ) × (V → ℝ)) =
      Fintype.card G.edgeSet + Fintype.card V := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]

/-! ### Nonemptiness and Boundedness / Compactness of $\mathcal{P}_1$ -/

private def prop1BasePoint {V : Type*} (G : SimpleGraph V) : (G.edgeSet → ℝ) × (V → ℝ) :=
  (fun _ ↦ 1, fun _ ↦ 0)

private lemma prop1BasePoint_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b) :
    prop1BasePoint G ∈ oneDCNDPPolytope G b := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    fun _ _ _ ↦ by simp [prop1BasePoint], ?_⟩
  simpa [prop1BasePoint] using hb

/-- For `0 ≤ b`, the 1-DCNDP polytope `𝒫₁` is nonempty, witnessed by `(1, 0)`. -/
theorem nonempty_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b) :
    (oneDCNDPPolytope G b).Nonempty :=
  ⟨prop1BasePoint G, prop1BasePoint_mem G hb⟩

/-- When `G` has at least one edge and `0 ≤ b`, `𝒫₁` is unbounded because `x_e` has no upper
bound in `𝒫₁`. -/
theorem not_isBounded_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Nonempty G.edgeSet] {b : ℝ} (hb : 0 ≤ b) :
    ¬ Bornology.IsBounded (oneDCNDPPolytope G b) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  intro hbd
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall
    (c := (0 : (G.edgeSet → ℝ) × (V → ℝ))).mp hbd
  let t : ℝ := max R 0 + 1
  let pt : (G.edgeSet → ℝ) × (V → ℝ) := (fun _ ↦ t, fun _ ↦ 0)
  have hpt : pt ∈ oneDCNDPPolytope G b := by
    have ht1 : 1 ≤ t := by linarith [le_max_right R 0]
    refine ⟨fun _ ↦ by linarith, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ by linarith, ?_⟩
    simpa [pt] using hb
  have hnorm_le : ‖pt‖ ≤ R := by simpa [dist_zero_right] using hR hpt
  obtain ⟨e₀⟩ := ‹Nonempty G.edgeSet›
  have he_le : t ≤ ‖pt‖ := by
    calc
      t = |t| := (abs_of_nonneg (by linarith [le_max_right R 0])).symm
      _ = ‖pt.1 e₀‖ := rfl
      _ ≤ ‖pt.1‖ := norm_le_pi_norm pt.1 e₀
      _ ≤ ‖pt‖ := le_max_left _ _
  linarith [le_max_left R 0]

/-- When `G` has no edges, `𝒫₁` is bounded. -/
theorem isBounded_oneDCNDPPolytope_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [IsEmpty G.edgeSet] (b : ℝ) :
    Bornology.IsBounded (oneDCNDPPolytope G b) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : (G.edgeSet → ℝ) × (V → ℝ)))]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro e
    exact isEmptyElim e
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    rw [Real.norm_of_nonneg (hp.2.1 v).1]
    exact (hp.2.1 v).2

/-- When `G` has no edges, `𝒫₁` is compact. -/
theorem isCompact_oneDCNDPPolytope_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [IsEmpty G.edgeSet] (b : ℝ) :
    IsCompact (oneDCNDPPolytope G b) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_oneDCNDPPolytope G b) (isBounded_oneDCNDPPolytope_of_isEmpty G b)

/-- When `G` has no edges and `0 ≤ b`, `𝒫₁` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_oneDCNDPPolytope_of_isEmpty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [IsEmpty G.edgeSet] {b : ℝ} (hb : 0 ≤ b) :
    Convex.IsCompactPolyhedron (oneDCNDPPolytope G b) :=
  ⟨nonempty_oneDCNDPPolytope G hb, isCompact_oneDCNDPPolytope_of_isEmpty G b,
    isConvexPolyhedron_oneDCNDPPolytope G b⟩

/-- For `0 ≤ b`, `𝒫₁` is compact if and only if `G` has no edges. -/
theorem isCompact_oneDCNDPPolytope_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 0 ≤ b) :
    IsCompact (oneDCNDPPolytope G b) ↔ IsEmpty G.edgeSet := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine ⟨fun hcomp ↦ ?_, fun _ ↦ isCompact_oneDCNDPPolytope_of_isEmpty G b⟩
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact not_isBounded_oneDCNDPPolytope G hb hcomp.isBounded

/-- Intersecting `𝒫₁` with the upper-bound box `x_e ≤ 1` produces a bounded set. -/
theorem isBounded_oneDCNDPPolytope_inter_box {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    Bornology.IsBounded (oneDCNDPPolytope G b ∩ {p | ∀ e : G.edgeSet, p.1 e ≤ 1}) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : (G.edgeSet → ℝ) × (V → ℝ)))]
  refine ⟨1, fun p ⟨hp, hbox⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro e
    rw [Real.norm_of_nonneg (hp.1 e)]
    exact hbox e
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    rw [Real.norm_of_nonneg (hp.2.1 v).1]
    exact (hp.2.1 v).2

/-- Intersecting `𝒫₁` with the upper-bound box `x_e ≤ 1` produces a compact set. -/
theorem isCompact_oneDCNDPPolytope_inter_box {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    IsCompact (oneDCNDPPolytope G b ∩ {p | ∀ e : G.edgeSet, p.1 e ≤ 1}) := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_oneDCNDPPolytope_inter_box G b)
  refine (isClosed_oneDCNDPPolytope G b).inter ?_
  have heq : {p : (G.edgeSet → ℝ) × (V → ℝ) | ∀ e : G.edgeSet, p.1 e ≤ 1} =
      ⋂ e : G.edgeSet, {p | p.1 e ≤ 1} := by
    ext p; simp
  rw [heq]
  exact isClosed_iInter fun e ↦
    isClosed_le ((continuous_apply e).comp continuous_fst) continuous_const

private def boxEdgeAff {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    ((G.edgeSet → ℝ) × (V → ℝ)) →ᴬ[ℝ] ℝ where
  toFun p := p.1 e - 1
  linear := (LinearMap.proj e).comp (LinearMap.fst ℝ (G.edgeSet → ℝ) (V → ℝ))
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.fst_add, Pi.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.proj_apply]
    ring
  cont := ((continuous_apply e).comp continuous_fst).sub continuous_const

/-- For `0 ≤ b`, intersecting `𝒫₁` with `x_e ≤ 1` yields a compact convex polyhedron. -/
theorem isCompactPolyhedron_oneDCNDPPolytope_inter_box {V : Type*} [Fintype V]
    (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b) :
    Convex.IsCompactPolyhedron (oneDCNDPPolytope G b ∩ {p | ∀ e : G.edgeSet, p.1 e ≤ 1}) := by
  refine ⟨⟨prop1BasePoint G, prop1BasePoint_mem G hb, fun _ ↦ le_rfl⟩,
    isCompact_oneDCNDPPolytope_inter_box G b, ?_⟩
  have hbox_poly : TauCeti.IsConvexPolyhedron
      {p : (G.edgeSet → ℝ) × (V → ℝ) | ∀ e : G.edgeSet, boxEdgeAff G e p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall _
  have heq : {p : (G.edgeSet → ℝ) × (V → ℝ) | ∀ e : G.edgeSet, p.1 e ≤ 1} =
      {p : (G.edgeSet → ℝ) × (V → ℝ) | ∀ e : G.edgeSet, boxEdgeAff G e p ≤ 0} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun e ↦ sub_nonpos.symm
  rw [heq]
  exact (isConvexPolyhedron_oneDCNDPPolytope G b).inter hbox_poly

/-! ### Proposition 1: Full-Dimensionality of $\mathcal{P}_1$ for $b \ge 1$ -/

private noncomputable def prop1EdgePoint {V : Type*} (G : SimpleGraph V) (f : G.edgeSet) :
    (G.edgeSet → ℝ) × (V → ℝ) := by
  classical
  exact (fun e ↦ if e = f then 0 else 1, fun w ↦ if w = f.1.out.1 then 1 else 0)

private noncomputable def prop1VertPoint {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.edgeSet → ℝ) × (V → ℝ) := by
  classical
  exact (fun _ ↦ 1, fun w ↦ if w = v then 1 else 0)

private lemma prop1EdgePoint_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ} (hb : 1 ≤ b)
    (f : G.edgeSet) :
    prop1EdgePoint G f ∈ oneDCNDPPolytope G b := by
  classical
  refine ⟨fun e ↦ ?_, fun w ↦ ⟨?_, ?_⟩, fun u v huv ↦ ?_, ?_⟩
  · dsimp only [prop1EdgePoint]
    split_ifs <;> norm_num
  · dsimp only [prop1EdgePoint]
    split_ifs <;> norm_num
  · dsimp only [prop1EdgePoint]
    split_ifs <;> norm_num
  · dsimp only [prop1EdgePoint]
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    change 1 - (if u = f.1.out.1 then (1 : ℝ) else 0) -
      (if v = f.1.out.1 then (1 : ℝ) else 0) ≤ (if e = f then 0 else 1)
    by_cases hef : e = f
    · have heq : s(u, v) = s(f.1.out.1, f.1.out.2) := by
        rw [Sym2.mk_fst_out_snd_out]
        exact congrArg Subtype.val hef
      rw [Sym2.eq_iff] at heq
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hef h]
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · simp only [↓reduceIte]
        split_ifs <;> norm_num
      · simp only [↓reduceIte]
        split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hef]
      split_ifs <;> norm_num
  · dsimp only [prop1EdgePoint]
    simpa [Finset.sum_ite_eq'] using hb

private lemma prop1VertPoint_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ} (hb : 1 ≤ b)
    (v : V) :
    prop1VertPoint G v ∈ oneDCNDPPolytope G b := by
  classical
  refine ⟨fun _ ↦ zero_le_one, fun w ↦ ⟨?_, ?_⟩, fun u v' _ ↦ ?_, ?_⟩
  · dsimp only [prop1VertPoint]
    split_ifs <;> norm_num
  · dsimp only [prop1VertPoint]
    split_ifs <;> norm_num
  · dsimp only [prop1VertPoint]
    split_ifs <;> norm_num
  · dsimp only [prop1VertPoint]
    simpa [Finset.sum_ite_eq'] using hb

private noncomputable def prop1Diff {V : Type*} (G : SimpleGraph V) (z : G.edgeSet ⊕ V) :
    (G.edgeSet → ℝ) × (V → ℝ) :=
  match z with
  | Sum.inl f => prop1EdgePoint G f - prop1BasePoint G
  | Sum.inr v => prop1VertPoint G v - prop1BasePoint G

private lemma prop1Diff_inl_fst {V : Type*} (G : SimpleGraph V) (f e : G.edgeSet) :
    (prop1Diff G (Sum.inl f)).1 e = by classical exact if e = f then -1 else 0 := by
  classical
  dsimp only [prop1Diff, prop1EdgePoint, prop1BasePoint, Prod.fst_sub, Pi.sub_apply]
  by_cases hef : e = f <;> simp [hef]

private lemma prop1Diff_inr_fst {V : Type*} (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (prop1Diff G (Sum.inr v)).1 e = 0 := by
  dsimp only [prop1Diff, prop1VertPoint, prop1BasePoint, Prod.fst_sub, Pi.sub_apply]
  ring

private lemma prop1Diff_inr_snd {V : Type*} (G : SimpleGraph V) (v w : V) :
    (prop1Diff G (Sum.inr v)).2 w = by classical exact if w = v then 1 else 0 := by
  classical
  dsimp only [prop1Diff, prop1VertPoint, prop1BasePoint, Prod.snd_sub, Pi.sub_apply]
  by_cases hwv : w = v <;> simp [hwv]

private lemma linearIndependent_prop1Diff {V : Type*} [Finite V] (G : SimpleGraph V) :
    LinearIndependent ℝ (prop1Diff G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hfst_zero : ∀ f₀ : G.edgeSet, g (Sum.inl f₀) = 0 := by
    intro f₀
    have hcoord := congrFun (congrArg Prod.fst hsum) f₀
    rw [Prod.fst_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      at hcoord
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply,
      prop1Diff_inl_fst, prop1Diff_inr_fst, mul_zero, Finset.sum_const_zero, add_zero] at hcoord
    have hsingle : (∑ f : G.edgeSet, g (Sum.inl f) * if f₀ = f then (-1 : ℝ) else 0) =
        -g (Sum.inl f₀) := by
      have : ∀ f : G.edgeSet, g (Sum.inl f) * (if f₀ = f then (-1 : ℝ) else 0) =
          if f = f₀ then -g (Sum.inl f) else 0 := by
        intro f
        by_cases hff : f = f₀
        · subst hff; simp
        · have hff' : f₀ ≠ f := Ne.symm hff
          simp [hff, hff']
      simp_rw [this]
      simp
    rw [hsingle, neg_eq_zero] at hcoord
    exact hcoord
  have hsnd_zero : ∀ v₀ : V, g (Sum.inr v₀) = 0 := by
    intro v₀
    have hcoord := congrFun (congrArg Prod.snd hsum) v₀
    rw [Prod.snd_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      at hcoord
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply,
      hfst_zero, zero_mul, Finset.sum_const_zero, zero_add, prop1Diff_inr_snd] at hcoord
    have hsingle : (∑ v : V, g (Sum.inr v) * if v₀ = v then (1 : ℝ) else 0) = g (Sum.inr v₀) := by
      have : ∀ v : V, g (Sum.inr v) * (if v₀ = v then (1 : ℝ) else 0) =
          if v = v₀ then g (Sum.inr v) else 0 := by
        intro v
        by_cases hvv : v = v₀
        · subst hvv; simp
        · have hvv' : v₀ ≠ v := Ne.symm hvv
          simp [hvv, hvv']
      simp_rw [this]
      simp
    rw [hsingle] at hcoord
    exact hcoord
  rintro (f | v)
  · exact hfst_zero f
  · exact hsnd_zero v

/-- **Proposition 1 (`arXiv:2308.05204`)**: For `1 ≤ b`, the 1-DCNDP LP-relaxation polytope `𝒫₁`
is full-dimensional in `(G.edgeSet → ℝ) × (V → ℝ)`, witnessed by the `m + n + 1` affinely
independent points of Tables `table-aff1` and `table-lin1`. -/
theorem isFullDimensional_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 1 ≤ b) :
    Convex.IsFullDimensional (oneDCNDPPolytope G b) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let d : ℕ := Module.finrank ℝ ((G.edgeSet → ℝ) × (V → ℝ))
  have hd : d = Fintype.card G.edgeSet + Fintype.card V := finrank_oneDCNDP_ambient G
  have hcard : Fintype.card (G.edgeSet ⊕ V) = d := by
    rw [Fintype.card_sum, hd]
  let eIdx : Fin d ≃ G.edgeSet ⊕ V := (Fintype.equivFinOfCardEq hcard).symm
  let pts : Fin (d + 1) → (G.edgeSet → ℝ) × (V → ℝ) :=
    Fin.cases (prop1BasePoint G) fun i ↦
      match eIdx i with
      | Sum.inl f => prop1EdgePoint G f
      | Sum.inr v => prop1VertPoint G v
  have hpts_mem : ∀ j : Fin (d + 1), pts j ∈ oneDCNDPPolytope G b := by
    refine Fin.cases (prop1BasePoint_mem G (by linarith)) fun i ↦ ?_
    dsimp only [pts, Fin.cases_succ]
    rcases eIdx i with f | v
    · exact prop1EdgePoint_mem G hb f
    · exact prop1VertPoint_mem G hb v
  have hsub_eq : (fun i : Fin d ↦ pts i.succ - pts 0) = prop1Diff G ∘ eIdx := by
    ext i
    · dsimp only [pts, Fin.cases_zero, Fin.cases_succ, Function.comp_apply, prop1Diff]
      rcases eIdx i with f | v <;> rfl
    · dsimp only [pts, Fin.cases_zero, Fin.cases_succ, Function.comp_apply, prop1Diff]
      rcases eIdx i with f | v <;> rfl
  have hli : LinearIndependent ℝ (fun i : Fin d ↦ pts i.succ - pts 0) := by
    rw [hsub_eq]
    exact (linearIndependent_prop1Diff G).comp eIdx eIdx.injective
  exact isFullDimensional_of_affineIndependent (affineIndependent_of_linearIndependent_sub hli)
    hpts_mem

/-! ### Sharpness for $b < 0$ and $b \le 0$ -/

/-- For `b < 0`, the 1-DCNDP polytope `𝒫₁` is empty. -/
theorem oneDCNDPPolytope_eq_empty_of_lt_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : b < 0) :
    oneDCNDPPolytope G b = ∅ := by
  ext p
  simp only [mem_oneDCNDPPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hy _ hbud
  have hsum_nonneg : 0 ≤ ∑ v : V, p.2 v := Finset.sum_nonneg fun v _ ↦ (hy v).1
  linarith

/-- On any nonempty vertex set `V`, `𝒫₁` is not full-dimensional when `b ≤ 0` because `y = 0` is
forced across the entire polytope. -/
theorem not_isFullDimensional_oneDCNDPPolytope_of_le_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {b : ℝ} (hb : b ≤ 0) :
    ¬ Convex.IsFullDimensional (oneDCNDPPolytope G b) := by
  intro hfull
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hvec : vectorSpan ℝ (oneDCNDPPolytope G b) = ⊤ := by
    rw [← direction_affineSpan, hfull]
    simp
  have hsub : ∀ p ∈ oneDCNDPPolytope G b, p.2 v₀ = 0 := by
    intro p hp
    refine le_antisymm ?_ (hp.2.1 v₀).1
    have hle := Finset.single_le_sum (fun w _ ↦ (hp.2.1 w).1) (Finset.mem_univ v₀)
    linarith [hp.2.2.2]
  have hspan_le : vectorSpan ℝ (oneDCNDPPolytope G b) ≤
      LinearMap.ker ((LinearMap.proj v₀).comp (LinearMap.snd ℝ (G.edgeSet → ℝ) (V → ℝ))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simp [vsub_eq_sub, hsub p hp, hsub q hq]
  have hw : ((0 : G.edgeSet → ℝ), (fun _ : V ↦ (1 : ℝ))) ∈
      LinearMap.ker ((LinearMap.proj v₀).comp (LinearMap.snd ℝ (G.edgeSet → ℝ) (V → ℝ))) :=
    hspan_le (hvec ▸ Submodule.mem_top)
  simp at hw

end Papers.arxiv_2308_05204
