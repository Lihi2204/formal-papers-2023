/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.GradedMonoidSeries
public import Papers.arxiv_2310_19569.StratifiedDistance

/-!
# Stratified Cone Decomposition and Free Graded Monoid Sets

Formalizes Definition 4.17 (`\label{defi:M}`, lines 1881–1935) and Theorem 4.18
(`\label{thm:fingen}`, lines 1945–2032) in Section 4.3 of Inoue–Nakamura (`arXiv:2310.19569`):
- **Definition 4.17(2)–(4)**: `epigraphCone_eq_vadd_graphSurfaceCone`,
  `coneOver_eq_biUnion_coneStratum`, `pairwiseDisjoint_coneStratum`, `stratifiedSubmonoidGen`,
  `injective_gradedSubmonoidHom_stratifiedSubmonoidGen`, `stratifiedSubmonoidAddEquiv`.
- **Theorem 4.18(1)–(2)**: `isFreeAddMonoidSet_epigraphCone_coneStratum`,
  `degree_le_of_mem_graphSurfaceCone_coneFundDomain`, `finite_graphSurfaceCone_coneFundDomain`,
  `mul_sliceSeries_epigraphCone_coneStratum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal Polynomial

namespace WeightedDirectedGraph

/-! ### 1. Definition 4.17(2)–(3) Structural Decompositions (`\label{defi:M}`, lines 1881–1924) -/

section EpigraphDecomposition

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*) [AddCommGroup L]

theorem mem_epigraphCone_iff_dist_le (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ y : V} {F : Set (LatticeReal L)} {d : ℕ} :
    (d, y) ∈ G.epigraphCone L Φ x₀ F ↔ G.dist x₀ y ≤ d ∧ Φ y ∈ F := by
  rw [G.mem_epigraphCone_iff, ← hG.coe_dist x₀ y, Nat.cast_le]

/-- On a strongly connected graph, the restricted epigraph cone `G.epigraphCone L Φ x₀ F` equals
the vertical $\mathbb{N}$-translate $\{ (k + d, y) \mid k \in \mathbb{N},\; (d, y) \in S(F) \}$ of
the distance-graph surface cone `G.graphSurfaceCone L Φ x₀ F`. -/
theorem epigraphCone_eq_vadd_graphSurfaceCone (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (x₀ : V) (F : Set (LatticeReal L)) :
    G.epigraphCone L Φ x₀ F =
      {p : ℕ × V | ∃ k : ℕ, ∃ q ∈ G.graphSurfaceCone L Φ x₀ F, p = (k + q.1, q.2)} := by
  ext ⟨d, y⟩; rw [G.mem_epigraphCone_iff_dist_le L hG, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hle, hyF⟩ ↦ ⟨d - G.dist x₀ y, (G.dist x₀ y, y),
    (G.mem_graphSurfaceCone_iff L).mpr ⟨rfl, hyF⟩, Prod.ext (Nat.sub_add_cancel hle).symm rfl⟩, ?_⟩
  rintro ⟨k, ⟨d', y'⟩, hq, hEq⟩
  obtain ⟨rfl, hy'F⟩ := (G.mem_graphSurfaceCone_iff L).mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact ⟨Nat.le_add_left _ _, hy'F⟩

end EpigraphDecomposition

section ConePartitionAndModule

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
  [Nonempty V]

theorem mem_extremePoints_of_isFace {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {P Q : Set X} (hQ : IsFace P Q) {x : X} (hx : x ∈ Q.extremePoints ℝ) :
    x ∈ P.extremePoints ℝ := by
  rw [hQ.extremePoints_eq] at hx; exact hx.1

private theorem extremePoints_convexHull_subset_simplex (hG : G.IsStronglyConnected)
    {σ Δ I : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (hI : I ⊆ Δ.extremePoints ℝ) :
    (convexHull ℝ I).extremePoints ℝ = I := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hface : IsFace Δ (convexHull ℝ I) :=
    hΔ.isFace_iff_exists_subset_extremePoints.mpr ⟨I, hI, rfl⟩
  rw [hface.extremePoints_eq]
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨hI hx, subset_convexHull ℝ I hx⟩
  rintro x ⟨hxΔ, hx_conv⟩; by_contra hxI
  let v : Δ.extremePoints ℝ := ⟨x, hxΔ⟩
  let φ_v := simplexCoord (G.growthPolytope L) hP h0 hσ hΔsub hΔ v
  have hsub_ker : I ⊆ (LinearMap.ker φ_v : Set (LatticeReal L)) := fun y hy ↦
    simplexCoord_eq_zero_of_ne _ hP h0 hσ hΔsub hΔ fun (h : v = ⟨y, hI hy⟩) ↦
      hxI (by rw [show x = y from congrArg Subtype.val h]; exact hy)
  have h0_x : φ_v x = 0 := convexHull_min hsub_ker (LinearMap.ker φ_v).convex hx_conv
  exact one_ne_zero ((simplexCoord_self _ hP h0 hσ hΔsub hΔ v).symm.trans h0_x)

/-- **Definition 4.17(3) (`\label{defi:M}`, line 1922) — Union**: `coneOver Δ'` is the union of
`coneStratum` over all faces $\Delta''$ of $\Delta'$. -/
theorem coneOver_eq_biUnion_coneStratum (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
    {σ Δ Δ' : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ') :
    coneOver Δ' = ⋃ (Δ'' : Set (LatticeReal L)) (_ : IsFace Δ' Δ''),
      G.coneStratum L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
        (inv.betaVertex σ hσ hΔ) Δ' Δ'' := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun Δ'' _ z hz ↦
    ((G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mp hz).1)
  intro z hz
  let I : Set (LatticeReal L) := {x ∈ Δ'.extremePoints ℝ | ∃ hxΔ : x ∈ Δ.extremePoints ℝ,
    inv.betaVertex σ hσ hΔ ⟨x, hxΔ⟩ < inv.vertexCoord hG σ hσ hΔ ⟨x, hxΔ⟩ z}
  have hI_Δ' : I ⊆ Δ'.extremePoints ℝ := fun _ h ↦ h.1
  have hI_Δ : I ⊆ Δ.extremePoints ℝ := hI_Δ'.trans (hΔ'.extremePoints_eq ▸ Set.inter_subset_left)
  let Δ'' : Set (LatticeReal L) := convexHull ℝ I
  have hΔ''_faceΔ : IsFace Δ Δ'' :=
    hΔ_simp.isFace_iff_exists_subset_extremePoints.mpr ⟨I, hI_Δ, rfl⟩
  have hΔ''_face : IsFace Δ' Δ'' := hΔ''_faceΔ.mono hΔ'.subset
    (convexHull_min (hI_Δ'.trans extremePoints_subset) (hΔ'.convex hΔ_simp.convex))
  have hΔ''_ext : Δ''.extremePoints ℝ = I :=
    extremePoints_convexHull_subset_simplex G L hG hσ hΔsub hΔ_simp hI_Δ
  refine Set.mem_iUnion₂.mpr ⟨Δ'', hΔ''_face,
    (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mpr ⟨hz, ?_, ?_⟩⟩
  · rintro v ⟨hvΔ', hv_not⟩; rw [hΔ''_ext] at hv_not
    by_contra hlt; push Not at hlt; exact hv_not ⟨hvΔ', v.2, hlt⟩
  · intro v hvΔ''; rw [hΔ''_ext] at hvΔ''; exact hvΔ''.2.2

/-- **Definition 4.17(3) (`\label{defi:M}`, line 1922) — Disjointness**: the strata
`coneStratum ... Δ' Δ''` are pairwise disjoint across distinct faces $\Delta''$ of $\Delta'$. -/
theorem pairwiseDisjoint_coneStratum (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
    {σ Δ Δ' : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ') :
    {Δ'' : Set (LatticeReal L) | IsFace Δ' Δ''}.PairwiseDisjoint fun Δ'' ↦
      G.coneStratum L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
        (inv.betaVertex σ hσ hΔ) Δ' Δ'' := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  intro Δ''₁ h₁ Δ''₂ h₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂; apply hne
  have h₁Δ : IsFace Δ Δ''₁ := hΔ_simp.isFace_trans hΔ' h₁
  have h₂Δ : IsFace Δ Δ''₂ := hΔ_simp.isFace_trans hΔ' h₂
  rw [hΔ_simp.eq_convexHull_extremePoints_of_isFace h₁Δ,
    hΔ_simp.eq_convexHull_extremePoints_of_isFace h₂Δ]
  congr 1; ext x
  obtain ⟨_, hle₁, hgt₁⟩ := (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ''₁).mp hz₁
  obtain ⟨_, hle₂, hgt₂⟩ := (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ''₂).mp hz₂
  refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
  · have hxΔ := mem_extremePoints_of_isFace h₁Δ hx₁
    by_contra hx₂
    exact not_lt_of_ge (hle₂ ⟨x, hxΔ⟩ ⟨mem_extremePoints_of_isFace h₁ hx₁, hx₂⟩) (hgt₁ ⟨x, hxΔ⟩ hx₁)
  · have hxΔ := mem_extremePoints_of_isFace h₂Δ hx₂
    by_contra hx₁
    exact not_lt_of_ge (hle₁ ⟨x, hxΔ⟩ ⟨mem_extremePoints_of_isFace h₂ hx₂, hx₁⟩) (hgt₂ ⟨x, hxΔ⟩ hx₂)

/-! ### 2. Definition 4.17(4) and Theorem 4.18 (`\label{thm:fingen}`, lines 1929–2032) -/

section SubmonoidGen

variable {Φ : V → LatticeReal L} {x₀ : V}

/-- Generator family `v ↦ (cpx_σ(v), cpx_σ(v) v)` of `G.stratifiedSubmonoid`
(`bound_v12.tex` Definition 4.17(4), `\label{defi:M}`, lines 1929–1932). -/
noncomputable def stratifiedSubmonoidGen (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') (v : Δ''.extremePoints ℝ) : ℕ × L :=
  have hvΔ : v.1 ∈ Δ.extremePoints ℝ := ((Set.ext_iff.mp hΔ''.extremePoints_eq v.1).mp v.2).1
  have hvσ : v.1 ∈ σ :=
    (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset hvΔ)
  (inv.cpx σ v.1, G.scaledCpxVec L (inv.condR σ hσ Δ hΔ v.1 hvΔ) hG hσ hvσ)

theorem stratifiedSubmonoidGen_def (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') (v : Δ''.extremePoints ℝ) :
    G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'' v =
      (inv.cpx σ v.1, inv.cpxVec hG σ hσ hΔ ⟨v.1, mem_extremePoints_of_isFace hΔ'' v.2⟩) := by rfl

theorem stratifiedSubmonoid_eq_gradedSubmonoid (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') :
    G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ'' =
      gradedSubmonoid (G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'') := by
  rw [G.stratifiedSubmonoid_def]; rfl

theorem stratifiedSubmonoidGen_fst_pos (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') (v : Δ''.extremePoints ℝ) :
    0 < (G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'' v).1 := by
  rw [G.stratifiedSubmonoidGen_def]
  exact inv.cpx_pos σ hσ hΔ ⟨v.1, mem_extremePoints_of_isFace hΔ'' v.2⟩

/-- Linear independence of `(stratifiedSubmonoidGen ... v).2` over `ℕ` (lines 1933–1934). -/
theorem injective_snd_stratifiedSubmonoidGen (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') [Fintype (Δ''.extremePoints ℝ)] :
    Function.Injective fun b : Δ''.extremePoints ℝ → ℕ ↦
      ∑ v : Δ''.extremePoints ℝ,
        b v • (G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'' v).2 := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  intro b₁ b₂ hsum; funext u
  have huΔ := mem_extremePoints_of_isFace hΔ'' u.2
  have happ := congrArg (fun x : L ↦ inv.vertexCoord hG σ hσ hΔ ⟨u.1, huΔ⟩
    (LatticeReal.coeLattice L x)) hsum
  have heval (b : Δ''.extremePoints ℝ → ℕ) :
      inv.vertexCoord hG σ hσ hΔ ⟨u.1, huΔ⟩ (LatticeReal.coeLattice L
        (∑ v : Δ''.extremePoints ℝ,
          b v • (G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'' v).2)) =
      ((b u * inv.cpx σ u.1 : ℕ) : ℝ) := by
    rw [map_sum, map_sum, Finset.sum_eq_single u]
    · rw [G.stratifiedSubmonoidGen_def, map_nsmul, G.coeLattice_scaledCpxVec,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, map_smul, smul_eq_mul,
        inv.vertexCoord_self hG σ hσ hΔ ⟨u.1, huΔ⟩, mul_one]
    · intro v _ hvu
      have hvΔ := mem_extremePoints_of_isFace hΔ'' v.2
      have hne : (⟨u.1, huΔ⟩ : Δ.extremePoints ℝ) ≠ ⟨v.1, hvΔ⟩ :=
        fun h ↦ hvu (Subtype.ext (congrArg Subtype.val h).symm)
      rw [G.stratifiedSubmonoidGen_def, map_nsmul, G.coeLattice_scaledCpxVec,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul, smul_eq_mul,
        inv.vertexCoord_eq_zero_of_ne hG σ hσ hΔ ⟨u.1, huΔ⟩ hne, mul_zero]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [heval b₁, heval b₂] at happ
  exact Nat.eq_of_mul_eq_mul_right (inv.cpx_pos σ hσ hΔ ⟨u.1, huΔ⟩) (Nat.cast_injective happ)

/-- Injectivity of `gradedSubmonoidHom (G.stratifiedSubmonoidGen ...)`. -/
theorem injective_gradedSubmonoidHom_stratifiedSubmonoidGen (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') [Fintype (Δ''.extremePoints ℝ)] :
    Function.Injective
      (gradedSubmonoidHom (G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ'')) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hb : b₁ = b₂ := G.injective_snd_stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''
    (congrArg Prod.snd h)
  subst hb; have hfst := congrArg Prod.fst h; simp only [gradedSubmonoidHom_apply] at hfst
  exact Prod.ext (by omega) rfl

/-- Canonical additive monoid equivalence `(ℕ × (Δ''.extremePoints ℝ → ℕ)) ≃+ M_{σ, Δ''}`. -/
noncomputable def stratifiedSubmonoidAddEquiv (inv : G.StratifiedInvariants L Φ x₀)
    (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ'' : Set (LatticeReal L)) (hΔ'' : IsFace Δ Δ'') [Fintype (Δ''.extremePoints ℝ)] :
    (ℕ × (Δ''.extremePoints ℝ → ℕ)) ≃+ G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ'' :=
  let gen := G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''
  have hEq := G.stratifiedSubmonoid_eq_gradedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''
  AddEquiv.ofBijective
    ({ toFun := fun ab ↦ ⟨gradedSubmonoidHom gen ab,
         hEq ▸ (mem_gradedSubmonoid_iff gen _).mpr ⟨ab.1, ab.2, rfl⟩⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y ↦ Subtype.ext (map_add _ x y) } :
      (ℕ × (Δ''.extremePoints ℝ → ℕ)) →+ G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ'')
    ⟨fun x y h ↦ G.injective_gradedSubmonoidHom_stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''
        (congrArg Subtype.val h),
     fun ⟨m, hm⟩ ↦ by
       rw [hEq, mem_gradedSubmonoid_iff] at hm
       obtain ⟨a, b, hab⟩ := hm; exact ⟨(a, b), Subtype.ext hab⟩⟩

end SubmonoidGen

private theorem sum_extremePoints_isFace {M : Type*} [AddCommMonoid M]
    {Δ Δ'' : Set (LatticeReal L)} (hΔ'' : IsFace Δ Δ'')
    [Fintype (Δ.extremePoints ℝ)] [Fintype (Δ''.extremePoints ℝ)]
    [DecidablePred (fun x : LatticeReal L ↦ x ∈ Δ''.extremePoints ℝ)]
    (b : Δ''.extremePoints ℝ → ℕ) (f : Δ.extremePoints ℝ → ℕ → M) (hf0 : ∀ v, f v 0 = 0) :
    (∑ u : Δ''.extremePoints ℝ, f ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩ (b u)) =
      ∑ v : Δ.extremePoints ℝ,
        f v (if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0) := by
  have h1 : (∑ u : Δ''.extremePoints ℝ, f ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩ (b u)) =
      ∑ v ∈ Finset.univ.filter (fun v : Δ.extremePoints ℝ ↦ v.1 ∈ Δ''.extremePoints ℝ),
        f v (if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0) :=
    Finset.sum_bij' (fun u _ ↦ ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩)
      (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl)
      fun u _ ↦ by
        split_ifs with hv
        · exact congrArg (f _) (congrArg b (Subtype.ext rfl))
        · exact False.elim (hv u.2)
  rw [h1]; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ ?_
  have hv'' : v.1 ∉ Δ''.extremePoints ℝ := fun h ↦
    hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  split_ifs; exact hf0 v

section StratumTheorems

variable {Φ : V → LatticeReal L} {x₀ : V} {σ Δ Δ' Δ'' : Set (LatticeReal L)}

/-- **Theorem 4.18(1) (`\label{thm:fingen}`(1), lines 1950–2024)** —
$B(L_{\Delta, \Delta', \Delta''})$ is a free $M_{\sigma, \Delta''}$-set generated by
$S(\overline{L}_{\Delta, \Delta', \Delta''})$. -/
theorem isFreeAddMonoidSet_epigraphCone_coneStratum (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ')
    (hΔ'' : IsFace Δ' Δ'') :
    have := hG_per.free_lattice; have := hG_per.finite_lattice
    let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
    let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
    let hΔ''_Δ : IsFace Δ Δ'' := hΔ_simp.isFace_trans hΔ' hΔ''
    IsFreeAddMonoidSet (G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ)
      (G.epigraphCone L Φ x₀ (G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ''))
      (G.graphSurfaceCone L Φ x₀
        (G.coneFundDomain L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ)
          (inv.betaPrimeVertex σ hσ hΔ) Δ' Δ'')) := by
  classical
  intro _ _ hΔsub hΔ_simp hΔ''_Δ
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let _ : Fintype (Δ''.extremePoints ℝ) :=
    (hΔ_simp.isPolytope.of_isFace hΔ''_Δ).extremePoints_finite.fintype
  let L_str := G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ''
  let L_bar := G.coneFundDomain L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ)
    (inv.betaPrimeVertex σ hσ hΔ) Δ' Δ''
  let gen := G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''_Δ
  have hM_eq := G.stratifiedSubmonoid_eq_gradedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ
  have hext_sub' : Δ''.extremePoints ℝ ⊆ Δ'.extremePoints ℝ :=
    hΔ''.extremePoints_eq ▸ Set.inter_subset_left
  let emb (u : Δ''.extremePoints ℝ) : Δ.extremePoints ℝ :=
    ⟨u.1, mem_extremePoints_of_isFace hΔ''_Δ u.2⟩
  let liftB (b : Δ''.extremePoints ℝ → ℕ) (v : Δ.extremePoints ℝ) : ℕ :=
    if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0
  have hlift_vec (b : Δ''.extremePoints ℝ → ℕ) :
      ∑ u : Δ''.extremePoints ℝ, b u • (gen u).2 =
        ∑ v : Δ.extremePoints ℝ, liftB b v • inv.cpxVec hG σ hσ hΔ v :=
    sum_extremePoints_isFace L hΔ''_Δ b (fun v k ↦ k • inv.cpxVec hG σ hσ hΔ v)
      fun _ ↦ zero_smul _ _
  have hlift_wt (b : Δ''.extremePoints ℝ → ℕ) :
      ∑ u : Δ''.extremePoints ℝ, b u * (gen u).1 =
        ∑ v : Δ.extremePoints ℝ, liftB b v * inv.cpx σ v.1 :=
    sum_extremePoints_isFace L hΔ''_Δ b (fun v k ↦ k * inv.cpx σ v.1) fun _ ↦ zero_mul _
  have hcoord_shift (b : Δ''.extremePoints ℝ → ℕ) (z : V) (v : Δ.extremePoints ℝ) :
      simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ ((∑ u, b u • (gen u).2) +ᵥ z)) =
        ((liftB b v * inv.cpx σ v.1 : ℕ) : ℝ) + simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ z) := by
    rw [hlift_vec b, hΦ, LatticeReal.vadd_def, map_add, map_sum, map_sum, Finset.sum_eq_single v]
    · rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        Nat.cast_mul, map_smul, smul_eq_mul, simplexCoord_self, mul_one]
    · intro w _ hwv
      rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        map_smul, smul_eq_mul, simplexCoord_eq_zero_of_ne _ hP h0 hσ hΔsub hΔ_simp hwv.symm,
        mul_zero]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, y⟩ hs
    obtain ⟨rfl, hy_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hs
    obtain ⟨hc, hle, hgt_le⟩ :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy_bar
    exact (G.mem_epigraphCone_iff_dist_le L hG).mpr ⟨le_rfl,
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mpr
        ⟨hc, hle, fun v hv ↦ (hgt_le v hv).1⟩⟩
  · rintro m hm ⟨d, y⟩ hdy
    rw [hM_eq, mem_gradedSubmonoid_iff] at hm; obtain ⟨a, b, rfl⟩ := hm
    obtain ⟨hd_le, hy_str⟩ := (G.mem_epigraphCone_iff_dist_le L hG).mp hdy
    obtain ⟨hy_cone', hy_le, hy_gt⟩ :=
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mp hy_str
    obtain ⟨hy_nn, hy_zero⟩ :=
      (mem_coneOver_isFace_iff _ hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
    let y₁ := (∑ u, b u • (gen u).2) +ᵥ y
    have hy₁_cone' : Φ y₁ ∈ coneOver Δ' := by
      rw [mem_coneOver_isFace_iff _ hP h0 hσ hΔsub hΔ_simp hΔ']
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [hcoord_shift b y v]; exact add_nonneg (Nat.cast_nonneg _) (hy_nn v hv)
      · have hv_not'' : v.1 ∉ Δ''.extremePoints ℝ := fun h ↦ hv (hext_sub' h)
        rw [hcoord_shift b y v, show liftB b v = 0 by simp [liftB, hv_not''], zero_mul,
          Nat.cast_zero, zero_add]
        exact hy_zero v hv
    have hy₁_str : Φ y₁ ∈ L_str :=
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mpr
        ⟨hy₁_cone', fun v hv ↦ by
          rw [hcoord_shift b y v, show liftB b v = 0 by simp [liftB, hv.2], zero_mul,
            Nat.cast_zero, zero_add]
          exact hy_le v hv, fun v hv ↦ by
          rw [hcoord_shift b y v]; linarith [hy_gt v hv,
            show (0 : ℝ) ≤ ((liftB b v * inv.cpx σ v.1 : ℕ) : ℝ) from Nat.cast_nonneg _]⟩
    have hdist_y₁ : G.dist x₀ y₁ = G.dist x₀ y + ∑ u, b u * (gen u).1 := by
      dsimp only [y₁]; rw [hlift_vec b, hlift_wt b]
      refine G.dist_sum_nsmul_scaledCpxVec_vadd_eq L hG hΦ hΦ0 inv hσ hΔ
        (coneOver_mono hΔ'.subset hy_cone') (liftB b) fun v hpos ↦ ?_
      exact hy_gt v (by by_contra hnot; simp [liftB, hnot] at hpos)
    rw [gradedSubmonoidHom_apply, gradedVAdd_def, G.mem_epigraphCone_iff_dist_le L hG]
    refine ⟨?_, hy₁_str⟩
    change G.dist x₀ y₁ ≤ (a + ∑ u, b u * (gen u).1) + d; omega
  · rintro ⟨d, y⟩ hdy
    obtain ⟨hd_le, hy_str⟩ := (G.mem_epigraphCone_iff_dist_le L hG).mp hdy
    obtain ⟨hy_cone', hy_le, hy_gt⟩ :=
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mp hy_str
    obtain ⟨hy_nn, hy_zero⟩ :=
      (mem_coneOver_isFace_iff _ hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
    let b (u : Δ''.extremePoints ℝ) : ℕ :=
      ⌈(simplexCoord _ hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
          inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ)⌉₊
    let y' : V := (-∑ u, b u • (gen u).2) +ᵥ y
    have hy_back : (∑ u, b u • (gen u).2) +ᵥ y' = y := vadd_neg_vadd _ y
    have hcoord_y' (v : Δ.extremePoints ℝ) :
        simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') =
          simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) -
            ((liftB b v * inv.cpx σ v.1 : ℕ) : ℝ) := by
      have hc := hcoord_shift b y' v; rw [hy_back] at hc; linarith
    have hy'_gt_le (v : Δ.extremePoints ℝ) (hv : v.1 ∈ Δ''.extremePoints ℝ) :
        inv.betaVertex σ hσ hΔ v < simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') ∧
          simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') ≤ inv.betaPrimeVertex σ hσ hΔ v := by
      let u : Δ''.extremePoints ℝ := ⟨v.1, hv⟩
      have hemb_u : emb u = v := Subtype.ext rfl
      have hlift_u : liftB b v = b u := by simp [liftB, hv, u]
      have hcpx_pos : 0 < (inv.cpx σ v.1 : ℝ) := Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ v)
      have hle_ceil : (simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) -
          inv.betaPrimeVertex σ hσ hΔ v) / (inv.cpx σ v.1 : ℝ) ≤ (b u : ℝ) := by
        simpa [b, hemb_u] using Nat.le_ceil
          ((simplexCoord _ hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
              inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ))
      have hupper :
          simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') ≤ inv.betaPrimeVertex σ hσ hΔ v := by
        rw [hcoord_y' v, hlift_u, Nat.cast_mul]; linarith [(div_le_iff₀ hcpx_pos).mp hle_ceil]
      refine ⟨?_, hupper⟩
      rcases Nat.eq_zero_or_pos (b u) with hb0 | hb_pos
      · rw [hcoord_y' v, hlift_u, hb0, zero_mul, Nat.cast_zero, sub_zero]; exact hy_gt v hv
      · have hlt_ceil := Nat.ceil_lt_add_one (Nat.ceil_pos.mp hb_pos).le
        change (b u : ℝ) < (simplexCoord _ hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
          inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ) + 1 at hlt_ceil
        rw [hemb_u] at hlt_ceil
        have hmul_lt := mul_lt_mul_of_pos_right hlt_ceil hcpx_pos
        rw [add_mul, div_mul_cancel₀ _ hcpx_pos.ne', one_mul, inv.betaPrimeVertex_def] at hmul_lt
        rw [hcoord_y' v, hlift_u, Nat.cast_mul]; linarith
    have hy'_cone' : Φ y' ∈ coneOver Δ' := by
      rw [mem_coneOver_isFace_iff _ hP h0 hσ hΔsub hΔ_simp hΔ']
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hv'' : v.1 ∈ Δ''.extremePoints ℝ
        · exact (inv.betaVertex_nonneg hG hΦ σ hσ hΔ v).trans (hy'_gt_le v hv'').1.le
        · rw [hcoord_y' v, show liftB b v = 0 by simp [liftB, hv''], zero_mul, Nat.cast_zero,
            sub_zero]
          exact hy_nn v hv
      · have hv_not'' : v.1 ∉ Δ''.extremePoints ℝ := fun h ↦ hv (hext_sub' h)
        rw [hcoord_y' v, show liftB b v = 0 by simp [liftB, hv_not''], zero_mul, Nat.cast_zero,
          sub_zero]
        exact hy_zero v hv
    have hy'_bar : Φ y' ∈ L_bar :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mpr
        ⟨hy'_cone', fun v hv ↦ by
          rw [hcoord_y' v, show liftB b v = 0 by simp [liftB, hv.2], zero_mul, Nat.cast_zero,
            sub_zero]
          exact hy_le v hv, fun v hv ↦ hy'_gt_le v hv⟩
    have hdist_eq : G.dist x₀ y = G.dist x₀ y' + ∑ u, b u * (gen u).1 := by
      rw [← hy_back, hlift_vec b, hlift_wt b]
      refine G.dist_sum_nsmul_scaledCpxVec_vadd_eq L hG hΦ hΦ0 inv hσ hΔ
        (coneOver_mono hΔ'.subset hy'_cone') (liftB b) fun v hpos ↦ ?_
      exact (hy'_gt_le v (by by_contra hnot; simp [liftB, hnot] at hpos)).1
    let a : ℕ := d - G.dist x₀ y
    let m₀ : G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ :=
      ⟨gradedSubmonoidHom gen (a, b), hM_eq ▸ (mem_gradedSubmonoid_iff gen _).mpr ⟨a, b, rfl⟩⟩
    let s₀ : G.graphSurfaceCone L Φ x₀ L_bar :=
      ⟨(G.dist x₀ y', y'), (G.mem_graphSurfaceCone_iff L).mpr ⟨rfl, hy'_bar⟩⟩
    have hms₀ : gradedVAdd m₀.1 s₀.1 = (d, y) :=
      Prod.ext (by change (a + ∑ u, b u * (gen u).1) + G.dist x₀ y' = d; omega) hy_back
    refine ⟨(m₀, s₀), hms₀, ?_⟩
    rintro ⟨⟨m₁, hm₁⟩, ⟨⟨d₁, y₁⟩, hs₁⟩⟩ hms₁
    obtain ⟨rfl, hy₁_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hs₁
    rw [hM_eq, mem_gradedSubmonoid_iff] at hm₁; obtain ⟨a₁, b₁, rfl⟩ := hm₁
    have hy₁_eq : (∑ u, b₁ u • (gen u).2) +ᵥ y₁ = y := congrArg Prod.snd hms₁
    have hd₁_eq : (a₁ + ∑ u, b₁ u * (gen u).1) + G.dist x₀ y₁ = d := congrArg Prod.fst hms₁
    obtain ⟨_, _, hy₁_gt_le⟩ :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy₁_bar
    have hb_eq : b₁ = b := by
      funext u
      have hc₁ := hcoord_shift b₁ y₁ (emb u); have hc₀ := hcoord_shift b y' (emb u)
      rw [hy₁_eq, show liftB b₁ (emb u) = b₁ u by simp [liftB, emb, u.2], Nat.cast_mul] at hc₁
      rw [hy_back, show liftB b (emb u) = b u by simp [liftB, emb, u.2], Nat.cast_mul] at hc₀
      have hbd₁ := hy₁_gt_le (emb u) u.2; have hbd₀ := hy'_gt_le (emb u) u.2
      have hcpx_pos : 0 < (inv.cpx σ (emb u).1 : ℝ) :=
        Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ (emb u))
      rw [inv.betaPrimeVertex_def] at hbd₁ hbd₀
      have hlt_up : ((b₁ u : ℝ) - (b u : ℝ)) * (inv.cpx σ (emb u).1 : ℝ) <
          1 * (inv.cpx σ (emb u).1 : ℝ) := by linarith [hc₁.symm.trans hc₀, hbd₁.1, hbd₀.2]
      have hlt_dn : ((-1 : ℝ)) * (inv.cpx σ (emb u).1 : ℝ) <
          ((b₁ u : ℝ) - (b u : ℝ)) * (inv.cpx σ (emb u).1 : ℝ) := by
        linarith [hc₁.symm.trans hc₀, hbd₁.2, hbd₀.1]
      have h1z : (b₁ u : ℤ) - (b u : ℤ) < 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right hlt_up hcpx_pos.le
      have h2z : (-1 : ℤ) < (b₁ u : ℤ) - (b u : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right hlt_dn hcpx_pos.le
      omega
    subst hb_eq
    have hy₁_y' : y₁ = y' := by
      simpa only [neg_vadd_vadd] using
        congrArg ((-∑ u, b u • (gen u).2) +ᵥ ·) (hy₁_eq.trans hy_back.symm)
    subst hy₁_y'; have ha₁_eq : a₁ = a := by omega
    subst ha₁_eq; rfl

/-- **Theorem 4.18(2) (`\label{thm:fingen}`(2), lines 1954–2031)** — Every generator
$(d, y) \in S(\overline{L}_{\Delta, \Delta', \Delta''})$ satisfies
$d \le C'_2 + \beta_{\Delta, \Delta'} + \sum_{v \in V(\Delta'')} \mathrm{cpx}_\sigma(v)$. -/
theorem degree_le_of_mem_graphSurfaceCone_coneFundDomain (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) [Fintype (Δ.extremePoints ℝ)]
    [DecidablePred (fun v : Δ.extremePoints ℝ ↦ v.1 ∈ Δ''.extremePoints ℝ)]
    (hΔ' : IsFace Δ Δ') (hΔ'' : IsFace Δ' Δ'') {d : ℕ} {y : V}
    (hmem : (d, y) ∈ G.graphSurfaceCone L Φ x₀
      (G.coneFundDomain L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
        (inv.betaVertex σ hσ hΔ) (inv.betaPrimeVertex σ hσ hΔ) Δ' Δ'')) :
    (d : ℝ) ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
      ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
          (fun v ↦ v.1 ∈ Δ''.extremePoints ℝ), (inv.cpx σ v.1 : ℝ) := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  obtain ⟨rfl, hy_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hmem
  obtain ⟨hy_cone', hy_le, hy_gt_le⟩ :=
    (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy_bar
  obtain ⟨_, hy_zero⟩ := (mem_coneOver_isFace_iff _ hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
  have hext_sub' : Δ''.extremePoints ℝ ⊆ Δ'.extremePoints ℝ :=
    hΔ''.extremePoints_eq ▸ Set.inter_subset_left
  have h1 := (G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y).trans
    inv.distDiffUpper_le
  have hPdist : G.growthPolytopeDist L Φ x₀ y ≤ inv.betaFace σ hσ hΔ Δ' +
      ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
          (fun v ↦ v.1 ∈ Δ''.extremePoints ℝ), (inv.cpx σ v.1 : ℝ) := by
    rw [G.growthPolytopeDist_def, hΦ0, sub_zero,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔsub hΔ_simp (coneOver_mono hΔ'.subset hy_cone'),
      inv.betaFace_eq_sum σ hσ hΔ Δ']
    let F' := (Finset.univ : Finset (Δ.extremePoints ℝ)).filter fun v ↦ v.1 ∈ Δ'.extremePoints ℝ
    let F'' := (Finset.univ : Finset (Δ.extremePoints ℝ)).filter fun v ↦ v.1 ∈ Δ''.extremePoints ℝ
    have hsum_F' : ∑ v : Δ.extremePoints ℝ, simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) =
        ∑ v ∈ F', simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      exact hy_zero v fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have hcpx_sum : ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ) =
        ∑ v ∈ F', if v.1 ∈ Δ''.extremePoints ℝ then (inv.cpx σ v.1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext v; simp only [F', F'', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨hext_sub' h, h⟩, And.right⟩
    change _ ≤ ∑ v ∈ F', inv.betaVertex σ hσ hΔ v + ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ)
    rw [hsum_F', hcpx_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv' : v.1 ∈ Δ'.extremePoints ℝ := (Finset.mem_filter.mp hv).2
    split_ifs with hv''
    · rw [← inv.betaPrimeVertex_def]; exact (hy_gt_le v hv'').2
    · rw [add_zero]; exact hy_le v ⟨hv', hv''⟩
  linarith

/-- **Finiteness of $S(\overline{L}_{\Delta, \Delta', \Delta''})$** (`\label{thm:fingen}`,
line 1951). -/
theorem finite_graphSurfaceCone_coneFundDomain (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ')
    (hΔ'' : IsFace Δ' Δ'') :
    (G.graphSurfaceCone L Φ x₀
      (G.coneFundDomain L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
        (inv.betaVertex σ hσ hΔ) (inv.betaPrimeVertex σ hσ hΔ) Δ' Δ'')).Finite := by
  classical
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let R_max : ℝ := inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
    ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
        (fun v ↦ v.1 ∈ Δ''.extremePoints ℝ), (inv.cpx σ v.1 : ℝ)
  refine ((G.finite_ball L x₀ ⌊R_max⌋₊).image fun y ↦ (G.dist x₀ y, y)).subset ?_
  rintro ⟨d, y⟩ hmem
  have hd_eq : d = G.dist x₀ y := ((G.mem_graphSurfaceCone_iff L).mp hmem).1
  have hle_r := G.degree_le_of_mem_graphSurfaceCone_coneFundDomain L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
    hmem
  subst hd_eq; refine ⟨y, ?_, rfl⟩
  rw [G.mem_ball_iff, ← hG.coe_dist x₀ y]; exact Nat.cast_le.mpr (Nat.le_floor hle_r)

/-- Rational generating function corollary of Theorem 4.18 (`\label{thm:fingen}` +
`mul_sliceSeries_of_isFreeAddMonoidSet`). -/
theorem mul_sliceSeries_epigraphCone_coneStratum (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ')
    (hΔ'' : IsFace Δ' Δ'') [Fintype (Δ.extremePoints ℝ)] [Fintype (Δ''.extremePoints ℝ)]
    [DecidablePred (fun v : Δ.extremePoints ℝ ↦ v.1 ∈ Δ''.extremePoints ℝ)] :
    let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
    let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
    let B := G.epigraphCone L Φ x₀
      (G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ'')
    let Q : ℤ[X] := (1 - Polynomial.X) *
      ∏ v : Δ''.extremePoints ℝ, (1 - Polynomial.X ^ inv.cpx σ v.1)
    let D : ℕ := ⌊inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
      ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
          (fun v ↦ v.1 ∈ Δ''.extremePoints ℝ), (inv.cpx σ v.1 : ℝ)⌋₊
    ∃ P : ℤ[X], P.natDegree ≤ D ∧
      (Q : PowerSeries ℤ) * sliceSeries ℤ B = (P : PowerSeries ℤ) ∧
      (∀ d, (degreeSlice B d).Finite) := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  intro hΔsub hΔ_simp B Q D
  let hΔ''_Δ : IsFace Δ Δ'' := hΔ_simp.isFace_trans hΔ' hΔ''
  let gen := G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''_Δ
  have hfin_S := G.finite_graphSurfaceCone_coneFundDomain L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
  have hfree := G.isFreeAddMonoidSet_epigraphCone_coneStratum L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
  dsimp only at hfree
  rw [G.stratifiedSubmonoid_eq_gradedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ,
    ← hfin_S.coe_toFinset] at hfree
  exact mul_sliceSeries_of_isFreeAddMonoidSet gen
    (G.injective_gradedSubmonoidHom_stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''_Δ) B
    hfin_S.toFinset hfree
    (G.stratifiedSubmonoidGen_fst_pos L inv hG σ hσ hΔ Δ'' hΔ''_Δ)
    fun s hs ↦ Nat.le_floor
      (G.degree_le_of_mem_graphSurfaceCone_coneFundDomain L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
        (hfin_S.mem_toFinset.mp hs))

end StratumTheorems

end ConePartitionAndModule

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
