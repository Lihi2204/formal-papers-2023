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

public import Papers.arxiv_2310_19569.GrowthPolytope
public import Papers.arxiv_2310_19569.StratifiedDefs

/-!
# Stratified Distance Periodicity Theorems and $C_2$ Formula

Formalizes Lemma 4.13 (`\label{lem:rs}`), Theorems 4.14–4.16 (`\label{thm:mod}`, `\label{thm:gen}`,
`\label{thm:free}`), and Theorem 4.24 (`\label{thm:C2}`) in Section 4.3 of Inoue–Nakamura
(`arXiv:2310.19569`), together with `(H)`-scale and threshold positivity bounds.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal

namespace WeightedDirectedGraph
section StratifiedDistance

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
  [Nonempty V]

/-! ### 1. Scale `(H)` Bounds, Coordinate Functional, and Threshold Nonnegativity -/

private noncomputable def scaledSimplexFunctional (hG : G.IsStronglyConnected)
    {σ Δ : Set (LatticeReal L)} [Fintype (Δ.extremePoints ℝ)] (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔsub : Δ ⊆ σ) (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (a : Δ.extremePoints ℝ → ℝ) :
    LatticeReal L →ₗ[ℝ] ℝ :=
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  ∑ v' : Δ.extremePoints ℝ, (a v')⁻¹ • simplexCoord (G.growthPolytope L)
    (G.isPolytope_growthPolytope (L := L)) (G.zero_mem_interior_growthPolytope (L := L) hG)
    hσ hΔsub hΔ v'
private theorem scaledSimplexFunctional_apply (hG : G.IsStronglyConnected)
    {σ Δ : Set (LatticeReal L)} [Fintype (Δ.extremePoints ℝ)] (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔsub : Δ ⊆ σ) (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (a : Δ.extremePoints ℝ → ℝ)
    (z : LatticeReal L) :
    have := hG_per.free_lattice; have := hG_per.finite_lattice
    G.scaledSimplexFunctional L hG hσ hΔsub hΔ a z = ∑ v' : Δ.extremePoints ℝ,
      simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v' z / a v' := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  dsimp only [scaledSimplexFunctional]; rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun v' _ ↦ by simp [div_eq_inv_mul]

private theorem mem_basisHalfspace_scaled_iff (hG : G.IsStronglyConnected)
    {σ Δ : Set (LatticeReal L)} [Fintype (Δ.extremePoints ℝ)] (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔsub : Δ ⊆ σ) (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {a : Δ.extremePoints ℝ → ℝ}
    (ha : ∀ v', 0 < a v') {z : LatticeReal L} :
    z ∈ basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) ↔
      G.scaledSimplexFunctional L hG hσ hΔsub hΔ a z ≤ 1 := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let b := (simplexBasis (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
    (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ).unitsSMul
    fun v' ↦ Units.mk0 (a v') (ha v').ne'
  have hrange : (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) = Set.range b :=
    congrArg Set.range (funext fun v' ↦ by simp [b, Module.Basis.unitsSMul_apply, Units.smul_def])
  rw [hrange, mem_basisHalfspace_range_basis_iff b, G.scaledSimplexFunctional_apply L hG hσ hΔsub]
  suffices h : (∑ i, b.coord i z) = ∑ v', simplexCoord (G.growthPolytope L)
      (G.isPolytope_growthPolytope (L := L)) (G.zero_mem_interior_growthPolytope (L := L) hG)
      hσ hΔsub hΔ v' z / a v' by rw [h]
  exact Finset.sum_congr rfl fun v' _ ↦ by
    simp [b, Module.Basis.coord_apply, simplexCoord_def, div_eq_inv_mul, Units.smul_def]

private theorem halfspaceScaleH_spec (hG : G.IsStronglyConnected) {σ Δ : Set (LatticeReal L)}
    [Fintype (Δ.extremePoints ℝ)] (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v : Δ.extremePoints ℝ}
    {F : Set (LatticeReal L)} {a : Δ.extremePoints ℝ → ℝ} (ha : G.SatisfiesCondA L v F a) :
    0 < G.halfspaceScaleH L a ∧ G.halfspaceScaleH L a ≤ a v ∧ G.halfspaceScaleH L a < 1 ∧
      G.halfspaceScaleH L a • G.growthPolytope L ⊆
        basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) ∧
      ∀ p ∈ G.growthPolytope L,
        G.scaledSimplexFunctional L hG hσ hΔsub hΔ a p ≤ (G.halfspaceScaleH L a)⁻¹ := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  obtain ⟨ha_all, ha_v, -⟩ := (G.satisfiesCondA_def L v F a).mp ha
  have ha_pos : ∀ v', 0 < a v' := fun v' ↦ (ha_all v').1
  let ψ := G.scaledSimplexFunctional L hG hσ hΔsub hΔ a
  let S₀ : Finset (LatticeReal L) := insert 0 ((G.cyclesFinset L).image (G.cycleNormMap L))
  have hS₀_coe : (S₀ : Set (LatticeReal L)) = Set.range (G.cycleNormMap L) ∪ {0} := by
    ext x; simp [S₀, Set.union_singleton]
  let M : ℝ := S₀.sup' (Finset.insert_nonempty _ _) ψ
  have hP_le_M : ∀ p ∈ G.growthPolytope L, ψ p ≤ M := by
    refine fun p hp ↦ convexHull_min (t := {z : LatticeReal L | ψ z ≤ M})
      (fun z hz ↦ Finset.le_sup' ψ (Finset.mem_coe.mp hz)) (fun x hx y hy c d hc hd hcd ↦ ?_)
      (by rwa [G.growthPolytope_def, ← hS₀_coe] at hp)
    change ψ (c • x + d • y) ≤ M; have hx' : ψ x ≤ M := hx; have hy' : ψ y ≤ M := hy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx' hc, mul_le_mul_of_nonneg_left hy' hd,
      show c * M + d * M = M by rw [← add_mul, hcd, one_mul]]
  have hψ_v : ψ v.1 = (a v)⁻¹ := by
    rw [G.scaledSimplexFunctional_apply L hG hσ hΔsub hΔ a v.1, Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; rw [simplexCoord_eq_zero_of_ne _ _ _ hσ hΔsub hΔ hne, zero_div]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  have hav_inv_le_M : (a v)⁻¹ ≤ M :=
    hψ_v ▸ hP_le_M v.1 (hσ.isFace.subset (hΔsub (extremePoints_subset v.2)))
  have h1_lt_M : 1 < M := ((one_lt_inv₀ ha_v.1).mpr ha_v.2).trans_le hav_inv_le_M
  have hM_pos : 0 < M := zero_lt_one.trans h1_lt_M
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty _ _) ψ
  have hu₀_P : u₀ ∈ G.growthPolytope L := by
    rw [G.growthPolytope_def, ← hS₀_coe]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hu₀_mem)
  have hset_eq : {α : ℝ | 0 ≤ α ∧ α • G.growthPolytope L ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1)} = Set.Icc 0 M⁻¹ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hα0, hsub⟩ ↦ ⟨hα0, ?_⟩, fun ⟨hα0, hαM⟩ ↦ ⟨hα0, ?_⟩⟩
    · have hψu := (G.mem_basisHalfspace_scaled_iff L hG hσ hΔsub hΔ ha_pos).mp
        (hsub (Set.mem_smul_set.mpr ⟨u₀, hu₀_P, rfl⟩))
      rw [map_smul, smul_eq_mul, ← hu₀_eq] at hψu; rwa [← one_div, le_div_iff₀ hM_pos]
    · rintro _ ⟨p, hpP, rfl⟩
      rw [G.mem_basisHalfspace_scaled_iff L hG hσ hΔsub hΔ ha_pos, map_smul, smul_eq_mul]
      have hpM := hP_le_M p hpP; by_cases hp0 : ψ p ≤ 0; · nlinarith
      exact (mul_le_mul hαM hpM (not_le.mp hp0).le (inv_nonneg.mpr hM_pos.le)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
  have hh_eq : G.halfspaceScaleH L a = M⁻¹ := by
    rw [G.halfspaceScaleH_def, hset_eq, csSup_Icc (inv_nonneg.mpr hM_pos.le)]
  refine ⟨hh_eq ▸ inv_pos.mpr hM_pos, hh_eq ▸ (inv_le_comm₀ hM_pos ha_v.1).mpr hav_inv_le_M,
    hh_eq ▸ inv_lt_one_of_one_lt₀ h1_lt_M, ?_, fun p hp ↦ by
      rw [hh_eq, inv_inv]; exact hP_le_M p hp⟩
  have hmem : M⁻¹ ∈ Set.Icc 0 M⁻¹ := ⟨inv_nonneg.mpr hM_pos.le, le_rfl⟩
  rw [hh_eq]; rw [← hset_eq] at hmem; exact hmem.2

namespace StratifiedInvariants
variable {G L} {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
section ScaleH
variable (hG : G.IsStronglyConnected) (σ : Set (LatticeReal L))
  (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
  (v : Δ.extremePoints ℝ)
include hG

/-- Coordinate projection $\mathrm{proj}_{\Delta, v}$ for $\Delta \in T_\sigma$. -/
noncomputable abbrev vertexCoord : LatticeReal L →ₗ[ℝ] ℝ :=
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
    (G.zero_mem_interior_growthPolytope (L := L) hG) hσ
    ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
    ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ) v
theorem vertexCoord_self : inv.vertexCoord hG σ hσ hΔ v v.1 = 1 := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice; exact simplexCoord_self _ _ _ _ _ _ _
theorem vertexCoord_eq_zero_of_ne {u : Δ.extremePoints ℝ} (hne : v ≠ u) :
    inv.vertexCoord hG σ hσ hΔ v u.1 = 0 := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  exact simplexCoord_eq_zero_of_ne _ _ _ hσ _ _ hne
/-- Scaled lattice vector $\mathrm{cpx}_\sigma(v) v \in L$ for $\Delta \in T_\sigma$. -/
noncomputable abbrev cpxVec : L :=
  G.scaledCpxVec L (inv.condR σ hσ Δ hΔ v.1 v.2) hG hσ
    ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset v.2))

private theorem hVal_spec_core {F : Set (LatticeReal L)}
    (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    0 < inv.hVal σ hσ hΔ v F ∧ inv.hVal σ hσ hΔ v F ≤ inv.aVal σ hσ Δ hΔ v F v ∧
      inv.hVal σ hσ hΔ v F < 1 ∧ inv.hVal σ hσ hΔ v F • G.growthPolytope L ⊆
        basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦
          inv.aVal σ hσ Δ hΔ v F v' • v'.1) := by
  classical
  have hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  rw [inv.hVal_def]; obtain ⟨h1, h2, h3, h4, -⟩ := G.halfspaceScaleH_spec L hG hσ
    ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ) hΔ_simp
    (inv.condA σ hσ Δ hΔ v F hF)
  exact ⟨h1, h2, h3, h4⟩

private theorem hVal_pos {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    0 < inv.hVal σ hσ hΔ v F := (inv.hVal_spec_core hG σ hσ hΔ v hF).1
private theorem hVal_le_aVal {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F ≤ inv.aVal σ hσ Δ hΔ v F v := (inv.hVal_spec_core hG σ hσ hΔ v hF).2.1
private theorem hVal_lt_one {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F < 1 := (inv.hVal_spec_core hG σ hσ hΔ v hF).2.2.1
private theorem hVal_smul_growthPolytope_subset {F : Set (LatticeReal L)}
    (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.hVal σ hσ hΔ v F • G.growthPolytope L ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ inv.aVal σ hσ Δ hΔ v F v' • v'.1) :=
  (inv.hVal_spec_core hG σ hσ hΔ v hF).2.2.2
end ScaleH
omit [Nonempty V] in
theorem cpx_pos (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) :
    0 < inv.cpx σ v.1 := ((G.satisfiesCondR_def L σ v.1 _ _).mp (inv.condR σ hσ Δ hΔ v.1 v.2)).1

section ThresholdNonneg
variable (hG : G.IsStronglyConnected) (hΦ : IsPeriodicRealization L Φ) (σ : Set (LatticeReal L))
  (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
  (v : Δ.extremePoints ℝ)
include hG hΦ
theorem alphaF_nonneg {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    0 ≤ inv.alphaF σ hσ hΔ v F := by
  obtain ⟨_, ha_v, -⟩ := (G.satisfiesCondA_def L v F _).mp (inv.condA σ hσ Δ hΔ v F hF)
  have hh_pos := inv.hVal_pos hG σ hσ hΔ v hF; have hh_lt := inv.hVal_lt_one hG σ hσ hΔ v hF
  rw [inv.alphaF_def, G.alphaStepF_def]
  exact mul_nonneg (div_nonneg ha_v.1.le (sub_nonneg.mpr ha_v.2.le))
    (add_nonneg (add_nonneg (div_nonneg (G.distDiffLower_nonneg L hG Φ hΦ x₀) hh_pos.le)
      inv.c2Bound_nonneg) (mul_nonneg (div_nonneg (sub_nonneg.mpr hh_lt.le) hh_pos.le)
        (by positivity)))
theorem alphaVal_nonneg : 0 ≤ inv.alphaVal σ hσ hΔ v := by
  obtain ⟨F, hF⟩ := G.nonempty_minFacetHalfspaceCuts σ v.1
  exact (inv.alphaF_nonneg hG hΦ σ hσ hΔ v hF).trans (inv.alphaF_le_alphaVal σ hσ hΔ v hF)
theorem betaVertex_nonneg : 0 ≤ inv.betaVertex σ hσ hΔ v := by
  rw [inv.betaVertex_def]; exact (inv.alphaVal_nonneg hG hΦ σ hσ hΔ v).trans (le_max_left _ _)
theorem betaPrimeVertex_pos : 0 < inv.betaPrimeVertex σ hσ hΔ v := by
  rw [inv.betaPrimeVertex_def]; linarith [inv.betaVertex_nonneg hG hΦ σ hσ hΔ v,
    show (0 : ℝ) < (inv.cpx σ v.1 : ℝ) from Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ v)]
end ThresholdNonneg

theorem betaPrimeTotal_nonneg (hG : G.IsStronglyConnected) (hΦ : IsPeriodicRealization L Φ) :
    0 ≤ inv.betaPrimeTotal := by
  classical
  obtain ⟨p, hp⟩ := inv.nonempty_facetSimplexFinset hG
  obtain ⟨hσ, hΔ⟩ := inv.mem_facetSimplexFinset_iff.mp hp
  let _ : Fintype (p.2.extremePoints ℝ) := ((inv.rational_tri p.1 hσ).isPolytopeTriangulation
    |>.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hsum_nn : 0 ≤ inv.sumBetaPrimeVertex p.1 hσ hΔ := by
    rw [inv.sumBetaPrimeVertex_eq p.1 hσ hΔ]
    exact Finset.sum_nonneg fun v _ ↦ (inv.betaPrimeVertex_pos hG hΦ p.1 hσ hΔ v).le
  linarith [inv.c2Bound_add_sumBetaPrimeVertex_le_betaPrimeTotal p.1 hσ hΔ, inv.c2Bound_nonneg]
end StratifiedInvariants

/-! ### 2. Lemma 4.13 (`\label{lem:rs}`, lines 1592–1729) -/
omit [Nonempty V] in
private theorem quotientWalk_weight_le_maxEdgeWeight_mul_length (q : (G.quotientGraph L).Walk) :
    q.weight ≤ G.maxEdgeWeight L * q.length := by
  rw [q.weight_def, q.length_def]; induction q.edges with
  | nil => simp
  | cons qe qes ih =>
    obtain ⟨e, rfl⟩ := quotEdgeMk_surjective L qe
    have he : (G.quotientGraph L).edgeWeight (quotEdgeMk L e) ≤ G.maxEdgeWeight L := by
      simpa using G.edgeWeight_le_maxEdgeWeight (L := L) e
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

section Simplices
variable {Φ : V → LatticeReal L} {x₀ : V} {σ Δ : Set (LatticeReal L)}
section Lemma413
variable (hG : G.IsStronglyConnected) (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0)
  (inv : G.StratifiedInvariants L Φ x₀) (hσ : IsFacet (G.growthPolytope L) σ)
  (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) {y : V} (hy : Φ y ∈ coneOver Δ)
  {p : G.Walk} (hps : p.src = x₀) (hpt : p.tgt = y) (hpw : p.weight = G.dist x₀ y)
  {q₀ : (G.quotientGraph L).Walk} {a : (G.quotientGraph L).cycles →₀ ℕ} (hq₀_path : q₀.IsPath)
  (hq₀_src : q₀.src = (p.toQuotient L).src)
  (hchain : (p.toQuotient L).toChain = q₀.toChain + a.sum fun c k ↦ (k : ℤ) • c.1.toChain)
include hG hΦ hΦ0 hy p hps hpt hpw q₀ hq₀_path hq₀_src hchain

/-- For a shortest walk $p$ from $x_0$ to $y \in V_\Gamma \cap \Phi^{-1}(\mathrm{coneOver}(\Delta))$
decomposed into a quotient path $q_0$ and cycle multiplicities $a$, if the $v$-coordinate of
$\Phi(y)$ strictly exceeds the linear threshold `alphaStepF ... t`, then the weighted sum of cycle
multiplicities in $\mathrm{Cyc}_{\Gamma / L}(F)$ strictly exceeds $t$. -/
theorem cycle_weight_sum_gt_of_simplexCoord_gt_alphaStepF {F : Set (LatticeReal L)}
    (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) {t : ℝ}
    (hgt : G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v) (inv.hVal σ hσ hΔ v F) t <
      inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    t < ∑ q ∈ G.cyclesInFinset L F, (a q : ℝ) * (q.1.weight : ℝ) := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice; have := hG_per.finite_quotient_vertex
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  by_contra h_not_lt
  have h_le : ∑ q ∈ G.cyclesInFinset L F, (a q : ℝ) * (q.1.weight : ℝ) ≤ t := not_lt.mp h_not_lt
  let a_wt := inv.aVal σ hσ Δ hΔ v F; let h_val := inv.hVal σ hσ hΔ v F
  obtain ⟨ha_all, ha_v, ha_cut⟩ := (G.satisfiesCondA_def L v F a_wt).mp (inv.condA σ hσ Δ hΔ v F hF)
  have ha_pos : ∀ v', 0 < a_wt v' := fun v' ↦ (ha_all v').1
  obtain ⟨hh_pos, _, hh_lt1, _, hP_ψ⟩ :=
    G.halfspaceScaleH_spec L hG hσ hΔsub hΔ_simp (inv.condA σ hσ Δ hΔ v F hF)
  rw [← inv.hVal_def σ hσ hΔ v F] at hh_pos hh_lt1 hP_ψ
  let ψ := G.scaledSimplexFunctional L hG hσ hΔsub hΔ_simp a_wt
  let S_all := G.cyclesFinset L; let S₁ := G.cyclesInFinset L F
  let S₂ := S_all.filter fun q ↦ G.cycleNormMap L q ∉ F
  have hS₁_eq : S₁ = S_all.filter fun q ↦ G.cycleNormMap L q ∈ F := by ext q; simp [S₁, S_all]
  have hS_union : S₁ ∪ S₂ = S_all := hS₁_eq ▸ Finset.filter_union_filter_not_eq _ S_all
  have hS_disj : Disjoint S₁ S₂ := hS₁_eq ▸ Finset.disjoint_filter_filter_not _ _ _
  have ha_sum_chain : (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) =
      ∑ q ∈ S_all, (a q : ℤ) • q.1.toChain :=
    Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ fun _ _ ↦ by simp
  have hΦy_eq : Φ y = G.chainRealizationMap L Φ hΦ q₀.toChain +
      ∑ q ∈ S_all, (a q : ℝ) • LatticeReal.coeLattice L (G.cycleDisplacement L q.1 q.2) := by
    rw [show Φ y = G.chainRealizationMap L Φ hΦ (p.toQuotient L).toChain by
      rw [G.chainRealizationMap_toChain Φ hΦ p, G.walkVec_def, hps, hpt, hΦ0, sub_zero],
      hchain, ha_sum_chain, map_add, map_sum]; congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_zsmul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℝ]
    exact congrArg (a q • ·) (G.coeLattice_homologyMap Φ hΦ
      ⟨q.1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2⟩).symm
  let ℓ₀ : ℝ := (q₀.weight : ℝ); let ℓ₁ : ℝ := ∑ q ∈ S₁, (a q : ℝ) * (q.1.weight : ℝ)
  let ℓ₂ : ℝ := ∑ q ∈ S₂, (a q : ℝ) * (q.1.weight : ℝ)
  have hdist_split : ℓ₀ + ℓ₁ + ℓ₂ = (G.dist x₀ y : ℝ) := by
    have hw := congrArg (G.quotientGraph L).chainWeight hchain
    rw [ha_sum_chain, map_add, map_sum, chainWeight_toChain, Walk.toQuotient_weight,
      chainWeight_toChain, hpw] at hw
    have hreal : (G.dist x₀ y : ℝ) = ℓ₀ + ∑ q ∈ S_all, (a q : ℝ) * (q.1.weight : ℝ) := by
      dsimp only [ℓ₀]; exact_mod_cast (by simpa [chainWeight_toChain] using hw :
        (G.dist x₀ y : ℤ) = (q₀.weight : ℤ) + ∑ q ∈ S_all, (a q : ℤ) * (q.1.weight : ℤ))
    rw [← hS_union, Finset.sum_union hS_disj] at hreal; linarith
  have hℓ₀_le : ℓ₀ ≤ (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ) := by
    dsimp only [ℓ₀]; exact_mod_cast (G.quotientWalk_weight_le_maxEdgeWeight_mul_length L q₀).trans
      (Nat.mul_le_mul_left (G.maxEdgeWeight L) hq₀_path.length_le_card_sub_one)
  have hψ_q₀ : ψ (G.chainRealizationMap L Φ hΦ q₀.toChain) ≤
      (G.distDiffLower L Φ x₀ + ℓ₀) / h_val := by
    obtain ⟨p_q, hp_qP, hp_q_eq⟩ := Set.mem_smul_set.mp
      (G.chainRealizationMap_toChain_mem_smul_growthPolytope L hG Φ hΦ x₀ q₀
        (by simpa [hps] using hq₀_src))
    rw [← hp_q_eq, map_smul, smul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hP_ψ p_q hp_qP)
      (add_nonneg (G.distDiffLower_nonneg L hG Φ hΦ x₀) (Nat.cast_nonneg _))
  have hψ_S₁ : ψ (∑ q ∈ S₁, (a q : ℝ) •
      LatticeReal.coeLattice L (G.cycleDisplacement L q.1 q.2)) ≤ ℓ₁ / h_val := by
    rw [map_sum, Finset.sum_div]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [← G.weight_smul_cycleNormMap (L := L) q, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hP_ψ _ (G.cycleNormMap_mem_growthPolytope (L := L) q))
      (by positivity)
  have hψ_S₂ : ψ (∑ q ∈ S₂, (a q : ℝ) •
      LatticeReal.coeLattice L (G.cycleDisplacement L q.1 q.2)) ≤ ℓ₂ := by
    rw [map_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← G.weight_smul_cycleNormMap (L := L) q, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ((G.mem_basisHalfspace_scaled_iff L hG hσ hΔsub
      hΔ_simp ha_pos).mp (ha_cut ⟨⟨q, rfl⟩, (Finset.mem_filter.mp hq).2⟩))
  have hψ_y : ψ (Φ y) ≤ G.distDiffLower L Φ x₀ / h_val + ((1 - h_val) / h_val) *
      (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ)) +
      (G.dist x₀ y : ℝ) := by
    rw [hΦy_eq, ← hS_union, Finset.sum_union hS_disj, map_add, map_add]
    have hh_ne : h_val ≠ 0 := hh_pos.ne'
    have halg : (G.distDiffLower L Φ x₀ + ℓ₀) / h_val + ℓ₁ / h_val + ℓ₂ =
        G.distDiffLower L Φ x₀ / h_val + ((1 - h_val) / h_val) * (ℓ₀ + ℓ₁) +
          (ℓ₀ + ℓ₁ + ℓ₂) := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left (show ℓ₀ + ℓ₁ ≤ t + (G.maxEdgeWeight L : ℝ) *
      ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ) by linarith)
      (div_nonneg (sub_nonneg.mpr hh_lt1.le) hh_pos.le)]
  have hdist_le_C2 : (G.dist x₀ y : ℝ) ≤ inv.c2Bound +
      ∑ v' : Δ.extremePoints ℝ, simplexCoord _ hP h0 hσ hΔsub hΔ_simp v' (Φ y) := by
    have h1 := (G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y).trans
      inv.distDiffUpper_le
    rw [G.growthPolytopeDist_def, hΦ0, sub_zero,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔsub hΔ_simp hy] at h1; linarith
  have hcoord_nn := (mem_coneOver_simplex_iff _ hP h0 hσ hΔsub hΔ_simp).mp hy
  have hdiff_ge : ((1 - a_wt v) / a_wt v) * simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) ≤
      ψ (Φ y) - ∑ v' : Δ.extremePoints ℝ, simplexCoord _ hP h0 hσ hΔsub hΔ_simp v' (Φ y) := by
    change _ ≤ G.scaledSimplexFunctional L hG hσ hΔsub hΔ_simp a_wt (Φ y) - _
    rw [G.scaledSimplexFunctional_apply L hG hσ hΔsub hΔ_simp a_wt (Φ y),
      ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hv_eq : simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) / a_wt v -
        simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) =
        ((1 - a_wt v) / a_wt v) * simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) := by
      have := (ha_pos v).ne'; field_simp
    linarith [Finset.sum_nonneg fun v' (_ : v' ∈ Finset.univ.erase v) ↦ sub_nonneg.mpr
      ((le_div_iff₀ (ha_pos v')).mpr (mul_le_of_le_one_right (hcoord_nn v') (ha_all v').2))]
  have hmul := mul_le_mul_of_nonneg_left (show ((1 - a_wt v) / a_wt v) *
      simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) ≤ G.distDiffLower L Φ x₀ / h_val + inv.c2Bound +
      ((1 - h_val) / h_val) *
        (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ)) by linarith)
    (div_pos ha_v.1 (sub_pos.mpr ha_v.2)).le
  have hcancel : (a_wt v / (1 - a_wt v)) *
      (((1 - a_wt v) / a_wt v) * simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y)) =
      simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) := by
    have : 1 - a_wt v ≠ 0 := (sub_pos.mpr ha_v.2).ne'; have := (ha_pos v).ne'; field_simp
  rw [hcancel, ← G.alphaStepF_def L Φ x₀ inv.c2Bound (a_wt v) h_val t] at hmul
  exact not_lt_of_ge hmul hgt

/-- When the $v$-coordinate of $\Phi(y) \in \mathrm{coneOver}(\Delta)$ strictly exceeds
$\alpha_{\Delta, v}$, the cycle-weight sum on every minimal boundary cut
$F \in \mathcal{H}''_{\sigma, v}$ strictly exceeds $r^F_{\sigma, v}$. -/
theorem cycle_weight_sum_gt_rVal_of_simplexCoord_gt_alphaVal
    (hgt : inv.alphaVal σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y))
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.rVal σ v.1 F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight := by
  have hgt_F := lt_of_le_of_lt (inv.alphaF_le_alphaVal σ hσ hΔ v hF) hgt
  rw [inv.alphaF_def] at hgt_F
  exact_mod_cast G.cycle_weight_sum_gt_of_simplexCoord_gt_alphaStepF L hG hΦ hΦ0 inv hσ hΔ v hy
    hps hpt hpw hq₀_path hq₀_src hchain hF hgt_F

/-- When the $v$-coordinate of $\Phi(y) \in \mathrm{coneOver}(\Delta)$ strictly exceeds
$\alpha'_{\Delta, v}$, the cycle-weight sum on every minimal boundary cut
$F \in \mathcal{H}''_{\sigma, v}$ strictly exceeds $s^F_{\sigma, v}$. -/
theorem cycle_weight_sum_gt_sVal_of_simplexCoord_gt_alphaPrimeVal
    (hgt : inv.alphaPrimeVal σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y))
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.sVal σ v.1 F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight := by
  have hgt_F := lt_of_le_of_lt (inv.alphaPrimeF_le_alphaPrimeVal σ hσ hΔ v hF) hgt
  rw [inv.alphaPrimeF_def] at hgt_F
  exact_mod_cast G.cycle_weight_sum_gt_of_simplexCoord_gt_alphaStepF L hG hΦ hΦ0 inv hσ hΔ v hy
    hps hpt hpw hq₀_path hq₀_src hchain hF hgt_F
end Lemma413

/-! ### 3. Theorems 4.14–4.16 (`\label{thm:mod}`, `\label{thm:gen}`, `\label{thm:free}`) -/

private theorem cycleChain_homology_and_weight (hG : G.IsStronglyConnected)
    (inv : G.StratifiedInvariants L Φ x₀) (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) {b : (G.quotientGraph L).cycles → ℕ}
    (hb_eq : LatticeReal.coeLattice L
      (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
      (inv.cpx σ v.1 : ℝ) • v.1) :
    let z_b : (G.quotientGraph L).homology1 :=
      ⟨∑ q ∈ G.cyclesInFinset L σ, (b q : ℤ) • q.1.toChain,
        sum_mem fun q _ ↦ zsmul_mem ((G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2) _⟩
    G.homologyMap L z_b = inv.cpxVec hG σ hσ hΔ v ∧
      (G.quotientGraph L).chainWeight z_b.1 = (inv.cpx σ v.1 : ℤ) := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hvσ := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset v.2)
  let φ := facetFunctional (G.growthPolytope L) hP h0 σ hσ
  have hb_wt : ∑ q ∈ G.cyclesInFinset L σ, b q * q.1.weight = inv.cpx σ v.1 := by
    have hφ_eq := congrArg φ hb_eq
    rw [map_sum, map_sum, map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ hvσ,
      mul_one] at hφ_eq
    have hsum : ∑ q ∈ G.cyclesInFinset L σ,
        φ (LatticeReal.coeLattice L (b q • G.cycleDisplacement L q.1 q.2)) =
        ((∑ q ∈ G.cyclesInFinset L σ, b q * q.1.weight : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [map_nsmul, ← G.weight_smul_cycleNormMap (L := L) q, map_nsmul, map_smul, nsmul_eq_mul,
        smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ ((G.mem_cyclesInFinset_iff L).mp hq),
        mul_one, Nat.cast_mul]
    exact Nat.cast_injective (hsum.symm.trans hφ_eq)
  intro z_b; refine ⟨?_, ?_⟩
  · symm; apply G.scaledCpxVec_eq_of_coeLattice_eq L (inv.condR σ hσ Δ hΔ v.1 v.2) hG hσ hvσ
    rw [← hb_eq, show z_b = ∑ q ∈ G.cyclesInFinset L σ, b q •
      (⟨q.1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2⟩ :
        (G.quotientGraph L).homology1) by ext1; simp [z_b], map_sum]; congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_nsmul]; rfl
  · dsimp only [z_b]; rw [map_sum, ← hb_wt, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [chainWeight_toChain]

section Periodicity
variable (hG : G.IsStronglyConnected) (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0)
  (inv : G.StratifiedInvariants L Φ x₀) (hσ : IsFacet (G.growthPolytope L) σ)
  (hΔ : Δ ∈ inv.tri σ hσ)
include hG hΦ hΦ0

/-- Upper bound on the distance after forward period translation: if $\Phi(y) \in
\mathrm{coneOver}(\Delta)$ has $v$-coordinate strictly above $\alpha_{\Delta, v}$, then
$d_\Gamma(x_0, \mathrm{cpx}_\sigma(v) v + y) \le d_\Gamma(x_0, y) + \mathrm{cpx}_\sigma(v)$. -/
theorem dist_vadd_scaledCpxVec_le (v : Δ.extremePoints ℝ) {y : V} (hy : Φ y ∈ coneOver Δ)
    (hgt : inv.alphaVal σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    G.dist x₀ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) ≤ G.dist x₀ y + inv.cpx σ v.1 := by
  classical
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (hG.coe_dist x₀ y).symm
  obtain ⟨q₀, a, hwalk, hq₀_s, hq₀_t, _, _, hchain, _⟩ :=
    exists_walkablePair_of_walk (p.toQuotient L)
  obtain ⟨b, hb_supp, hb_eq⟩ :=
    ((G.satisfiesCondR_def L σ v.1 _ _).mp (inv.condR σ hσ Δ hΔ v.1 v.2)).2 (fun q ↦ a q)
      fun F hF ↦ G.cycle_weight_sum_gt_rVal_of_simplexCoord_gt_alphaVal L hG hΦ hΦ0 inv hσ hΔ v hy
        hps hpt hpw hwalk.1 hq₀_s hchain hgt hF
  let b₀ : (G.quotientGraph L).cycles →₀ ℕ := Finsupp.onFinset (G.cyclesInFinset L σ)
    (fun q ↦ if q ∈ G.cyclesInFinset L σ then b q else 0) fun _ hq ↦ (ite_ne_right_iff.mp hq).1
  let a' : (G.quotientGraph L).cycles →₀ ℕ := a + b₀
  obtain ⟨_, q', hq'_s, hq'_t, hq'_chain⟩ := hwalk.of_support_eq (show a.support = a'.support by
    ext q; simp only [Finsupp.mem_support_iff, a', Finsupp.coe_add, Pi.add_apply, b₀,
      Finsupp.onFinset_apply]
    refine ⟨fun _ ↦ by omega, fun hsum ↦ ?_⟩; split_ifs at hsum with hq
    · rcases Nat.eq_zero_or_pos (b q) with _ | hbq_pos; · omega
      exact (hb_supp q hbq_pos).2.ne'
    · omega)
  have hq'_src : q'.src = quotVertexMk L x₀ := hq'_s.trans (by simpa [hps] using hq₀_s)
  let p' := G.liftWalk L q' x₀ hq'_src
  let z_b : (G.quotientGraph L).homology1 := ⟨∑ q ∈ G.cyclesInFinset L σ, (b q : ℤ) • q.1.toChain,
    sum_mem fun q _ ↦ zsmul_mem ((G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2) _⟩
  have hchain_p' : (p'.toQuotient L).toChain = (p.toQuotient L).toChain + z_b.1 := by
    rw [G.toQuotient_liftWalk, hq'_chain, hchain, add_assoc]; congr 1
    rw [Finsupp.sum_of_support_subset a' (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp),
      show z_b.1 = ∑ q ∈ G.cyclesFinset L, (b₀ q : ℤ) • q.1.toChain by
        dsimp only [z_b, b₀]; rw [← Finset.sum_subset (s₁ := G.cyclesInFinset L σ)
          (s₂ := G.cyclesFinset L) (fun q _ ↦ G.mem_cyclesFinset L q)
          (fun _ _ _ ↦ by dsimp only [Finsupp.onFinset_apply]; split_ifs; simp)]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Finsupp.onFinset_apply]; split_ifs; rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [a', add_smul]
  obtain ⟨htgt_p', hw_p'⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add (p := p) (p' := p')
    (hps.trans (G.src_liftWalk q' x₀ hq'_src).symm) (by rw [G.toQuotient_liftWalk, hq'_t, hq₀_t])
    z_b hchain_p'
  obtain ⟨hhom_zb, hw_zb⟩ := G.cycleChain_homology_and_weight L hG inv hσ hΔ v hb_eq
  rw [hpt, hhom_zb] at htgt_p'; rw [hpw, hw_zb, ← Nat.cast_add] at hw_p'
  exact Int.ofNat_inj.mp hw_p' ▸ G.dist_le_walk_weight p' (G.src_liftWalk q' x₀ hq'_src) htgt_p'

/-- Backward period-subtraction bound: if $\Phi(y) \in \mathrm{coneOver}(\Delta)$ has $v$-coordinate
strictly above $\alpha'_{\Delta, v}$, then $\mathrm{cpx}_\sigma(v) \le d_\Gamma(x_0, y)$ and
$d_\Gamma(x_0, -\mathrm{cpx}_\sigma(v) v + y) \le d_\Gamma(x_0, y) - \mathrm{cpx}_\sigma(v)$. -/
theorem cpx_le_dist_and_dist_neg_vadd_scaledCpxVec_le (v : Δ.extremePoints ℝ) {y : V}
    (hy : Φ y ∈ coneOver Δ)
    (hgt : inv.alphaPrimeVal σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    inv.cpx σ v.1 ≤ G.dist x₀ y ∧
      G.dist x₀ ((-inv.cpxVec hG σ hσ hΔ v) +ᵥ y) ≤ G.dist x₀ y - inv.cpx σ v.1 := by
  classical
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (hG.coe_dist x₀ y).symm
  obtain ⟨q₀, a, hwalk, hq₀_s, hq₀_t, _, _, hchain, _⟩ :=
    exists_walkablePair_of_walk (p.toQuotient L)
  obtain ⟨b, _, hb_le, hb_eq, hb_cov⟩ :=
    ((G.satisfiesCondS_def L σ v.1 _ _).mp (inv.condS σ hσ Δ hΔ v.1 v.2)).2 (fun q ↦ a q)
      fun F hF ↦ G.cycle_weight_sum_gt_sVal_of_simplexCoord_gt_alphaPrimeVal L hG hΦ hΦ0 inv hσ hΔ v
        hy hps hpt hpw hwalk.1 hq₀_s hchain hgt hF
  let a'_fn (q : (G.quotientGraph L).cycles) : ℕ :=
    if q ∈ G.cyclesInFinset L σ then a q - b q else a q
  let a' : (G.quotientGraph L).cycles →₀ ℕ := Finsupp.onFinset a.support a'_fn fun q hq ↦ by
    by_contra hnot; simp [a'_fn, Finsupp.notMem_support_iff.mp hnot] at hq
  obtain ⟨_, q', hq'_s, hq'_t, hq'_chain⟩ := hwalk.of_support_subset_of_forall_subset
    (show a'.support ⊆ a.support from fun q hq ↦ by
      by_contra hnot; simp [a', a'_fn, Finsupp.notMem_support_iff.mp hnot] at hq)
    fun q hqa hqa' ↦ by
      have haq_pos : 0 < a q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqa)
      have ha'0 : a' q = 0 := Finsupp.notMem_support_iff.mp hqa'
      simp only [a', Finsupp.onFinset_apply, a'_fn] at ha'0; split_ifs at ha'0 with hqσ
      · have hq_in := (G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp hqσ)
        obtain ⟨q', hq'_in, _, hsupp_sub'⟩ := hb_cov q hq_in (by have := hb_le q hq_in; omega)
        have hq'σ := (G.mem_cyclesInFinset_iff L).mpr ((G.mem_cyclesIn_iff L).mp hq'_in)
        exact ⟨q', Finsupp.mem_support_iff.mpr
          (by dsimp only [a', Finsupp.onFinset_apply, a'_fn]; split_ifs; omega), hsupp_sub'⟩
      · omega
  have hq'_src : q'.src = quotVertexMk L x₀ := hq'_s.trans (by simpa [hps] using hq₀_s)
  let p' := G.liftWalk L q' x₀ hq'_src
  let z_b : (G.quotientGraph L).homology1 := ⟨∑ q ∈ G.cyclesInFinset L σ, (b q : ℤ) • q.1.toChain,
    sum_mem fun q _ ↦ zsmul_mem ((G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2) _⟩
  have hchain_p' : (p'.toQuotient L).toChain = (p.toQuotient L).toChain - z_b.1 := by
    rw [G.toQuotient_liftWalk, hq'_chain, hchain, add_sub_assoc]; congr 1
    rw [Finsupp.sum_of_support_subset a' (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp),
      show z_b.1 = ∑ q ∈ G.cyclesFinset L,
        ((if q ∈ G.cyclesInFinset L σ then b q else 0 : ℕ) : ℤ) • q.1.toChain by
        dsimp only [z_b]; rw [← Finset.sum_subset (s₁ := G.cyclesInFinset L σ)
          (s₂ := G.cyclesFinset L) (fun q _ ↦ G.mem_cyclesFinset L q)
          (fun _ _ _ ↦ by split_ifs; simp)]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs; rfl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [a', Finsupp.onFinset_apply, a'_fn]; split_ifs with hqσ
    · rw [← sub_smul, Nat.cast_sub
        (hb_le q ((G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp hqσ)))]
    · simp
  obtain ⟨htgt_p', hw_p'⟩ := G.tgt_eq_neg_homologyMap_vadd_of_toChain_sub (p := p) (p' := p')
    (hps.trans (G.src_liftWalk q' x₀ hq'_src).symm) (by rw [G.toQuotient_liftWalk, hq'_t, hq₀_t])
    z_b hchain_p'
  obtain ⟨hhom_zb, hw_zb⟩ := G.cycleChain_homology_and_weight L hG inv hσ hΔ v hb_eq
  rw [hpt, hhom_zb] at htgt_p'; rw [hpw, hw_zb] at hw_p'
  refine ⟨by omega, (show p'.weight = G.dist x₀ y - inv.cpx σ v.1 by omega) ▸
    G.dist_le_walk_weight p' (G.src_liftWalk q' x₀ hq'_src) htgt_p'⟩

/-- Exact distance additivity along a simplex ray: if $\Phi(y) \in \mathrm{coneOver}(\Delta)$ has
$v$-coordinate strictly above $\beta_{\Delta, v}$, then
$d_\Gamma(x_0, \mathrm{cpx}_\sigma(v) v + y) = d_\Gamma(x_0, y) + \mathrm{cpx}_\sigma(v)$. -/
theorem dist_vadd_scaledCpxVec_eq (v : Δ.extremePoints ℝ) {y : V} (hy : Φ y ∈ coneOver Δ)
    (hgt : inv.betaVertex σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    G.dist x₀ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) = G.dist x₀ y + inv.cpx σ v.1 := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice; rw [inv.betaVertex_def] at hgt
  have hle₁ := G.dist_vadd_scaledCpxVec_le L hG hΦ hΦ0 inv hσ hΔ v hy
    (lt_of_le_of_lt (le_max_left _ _) hgt)
  have hΦ_shift : Φ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) = (inv.cpx σ v.1 : ℝ) • v.1 + Φ y := by
    rw [hΦ, LatticeReal.vadd_def, G.coeLattice_scaledCpxVec]
  have hy₁_cone : Φ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) ∈ coneOver Δ := hΦ_shift ▸
    (Submodule.span ℝ≥0 Δ).add_mem
      (smul_mem_coneOver (Nat.cast_nonneg _) (subset_coneOver Δ (extremePoints_subset v.2))) hy
  have hα'_lt : inv.alphaPrimeVal σ hσ hΔ v <
      inv.vertexCoord hG σ hσ hΔ v (Φ (inv.cpxVec hG σ hσ hΔ v +ᵥ y)) := by
    have hsub_lt := lt_of_le_of_lt (le_max_right _ _) hgt
    dsimp only [StratifiedInvariants.vertexCoord] at hsub_lt ⊢
    rw [hΦ_shift, map_add, map_smul, smul_eq_mul, simplexCoord_self, mul_one]; linarith
  obtain ⟨_, hle₂⟩ := G.cpx_le_dist_and_dist_neg_vadd_scaledCpxVec_le L hG hΦ hΦ0 inv hσ hΔ v
    hy₁_cone hα'_lt
  rw [neg_vadd_vadd] at hle₂; omega
/-- Multi-vertex distance additivity: for $\Phi(y) \in \mathrm{coneOver}(\Delta)$ and nonnegative
integer multiplicities $m \colon V(\Delta) \to \mathbb{N}$ supported on vertices whose coordinate
strictly exceeds $\beta_{\Delta, v}$, translating $y$ by $\sum_v m(v) \mathrm{cpx}_\sigma(v) v$
adds $\sum_v m(v) \mathrm{cpx}_\sigma(v)$ to $d_\Gamma(x_0, y)$. -/
theorem dist_sum_nsmul_scaledCpxVec_vadd_eq [Fintype (Δ.extremePoints ℝ)] {y : V}
    (hy : Φ y ∈ coneOver Δ) (m : Δ.extremePoints ℝ → ℕ)
    (hm : ∀ v : Δ.extremePoints ℝ, 0 < m v →
      inv.betaVertex σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    G.dist x₀ ((∑ v : Δ.extremePoints ℝ, m v • inv.cpxVec hG σ hσ hΔ v) +ᵥ y) =
      G.dist x₀ y + ∑ v : Δ.extremePoints ℝ, m v * inv.cpx σ v.1 := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  have hstep : ∀ (v : Δ.extremePoints ℝ) (k : ℕ) {z : V}, Φ z ∈ coneOver Δ →
      (0 < k → inv.betaVertex σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ z)) →
      G.dist x₀ ((k • inv.cpxVec hG σ hσ hΔ v) +ᵥ z) = G.dist x₀ z + k * inv.cpx σ v.1 := by
    intro v k; induction k with
    | zero => intros; simp
    | succ k ih =>
      intro z hz hk; rcases k.eq_zero_or_pos with rfl | hk_pos
      · simpa using G.dist_vadd_scaledCpxVec_eq L hG hΦ hΦ0 inv hσ hΔ v hz (hk Nat.zero_lt_one)
      · have hgt₀ := hk (Nat.succ_pos k)
        have hz' : Φ ((k • inv.cpxVec hG σ hσ hΔ v) +ᵥ z) ∈ coneOver Δ := by
          rw [hΦ, LatticeReal.vadd_def, map_nsmul, G.coeLattice_scaledCpxVec,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          exact (Submodule.span ℝ≥0 Δ).add_mem
            (smul_mem_coneOver (by positivity) (subset_coneOver Δ (extremePoints_subset v.2))) hz
        have hgt' : inv.betaVertex σ hσ hΔ v <
            inv.vertexCoord hG σ hσ hΔ v (Φ ((k • inv.cpxVec hG σ hσ hΔ v) +ᵥ z)) := by
          dsimp only [StratifiedInvariants.vertexCoord] at hgt₀ ⊢
          rw [hΦ, LatticeReal.vadd_def, map_add, map_nsmul, G.coeLattice_scaledCpxVec,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul, smul_eq_mul, simplexCoord_self,
            mul_one]; nlinarith [show (0 : ℝ) ≤ (inv.cpx σ v.1 : ℝ) from Nat.cast_nonneg _]
        rw [succ_nsmul, add_comm (k • _), add_vadd,
          G.dist_vadd_scaledCpxVec_eq L hG hΦ hΦ0 inv hσ hΔ v hz' hgt', ih hz (fun _ ↦ hgt₀),
          Nat.succ_mul, add_assoc]
  suffices hs : ∀ s : Finset (Δ.extremePoints ℝ),
      G.dist x₀ ((∑ v ∈ s, m v • inv.cpxVec hG σ hσ hΔ v) +ᵥ y) =
        G.dist x₀ y + ∑ v ∈ s, m v * inv.cpx σ v.1 from hs Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert v₀ s hv₀ ih =>
    let z : V := (∑ v ∈ s, m v • inv.cpxVec hG σ hσ hΔ v) +ᵥ y
    have hz_Φ : Φ z = ∑ v ∈ s, ((m v * inv.cpx σ v.1 : ℕ) : ℝ) • v.1 + Φ y := by
      dsimp only [z]; rw [hΦ, LatticeReal.vadd_def, map_sum]; congr 1
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          Nat.cast_mul]
    have hz_cone : Φ z ∈ coneOver Δ := hz_Φ ▸ (Submodule.span ℝ≥0 Δ).add_mem
      (Submodule.sum_mem _ fun v _ ↦ smul_mem_coneOver (Nat.cast_nonneg _)
        (subset_coneOver Δ (extremePoints_subset v.2))) hy
    have hz_coord : inv.vertexCoord hG σ hσ hΔ v₀ (Φ z) = inv.vertexCoord hG σ hσ hΔ v₀ (Φ y) := by
      dsimp only [StratifiedInvariants.vertexCoord]
      rw [hz_Φ, map_add, map_sum, Finset.sum_eq_zero, zero_add]; intro v hv
      rw [map_smul, smul_eq_mul, simplexCoord_eq_zero_of_ne _ _ _ hσ _ _
        (fun h : v₀ = v ↦ hv₀ (h ▸ hv)), mul_zero]
    rw [Finset.sum_insert hv₀, Finset.sum_insert hv₀, add_vadd,
      hstep v₀ (m v₀) hz_cone (fun hp ↦ hz_coord ▸ hm v₀ hp), ih, add_comm (m v₀ * _), add_assoc]
end Periodicity
end Simplices
/-! ### 4. Theorem 4.24 (`\label{thm:C2}`, lines 2180–2252) -/
namespace StratifiedInvariants
variable {G L} {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
/-- Union $L^{\le \beta'} := \bigcup_{\sigma, \Delta} L^{\le \beta'}_\Delta$ of the $\beta'$-bounded
simplex cone boxes across all facets $\sigma$ of $P_\Gamma$ and simplices $\Delta \in T_\sigma$. -/
@[expose] noncomputable def coneTruncatedTotal (hG : G.IsStronglyConnected) : Set (LatticeReal L) :=
  ⋃ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    (Δ : Set (LatticeReal L)) (hΔ : Δ ∈ inv.tri σ hσ),
    G.coneTruncated L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
      ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
      (inv.betaPrimeVertex σ hσ hΔ)
theorem coneTruncatedTotal_def (hG : G.IsStronglyConnected) :
    inv.coneTruncatedTotal hG = ⋃ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
      (Δ : Set (LatticeReal L)) (hΔ : Δ ∈ inv.tri σ hσ),
      G.coneTruncated L hG hσ ((inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ)
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ)
        (inv.betaPrimeVertex σ hσ hΔ) := rfl
theorem zero_mem_coneTruncatedTotal (hG : G.IsStronglyConnected) (hΦ : IsPeriodicRealization L Φ) :
    (0 : LatticeReal L) ∈ inv.coneTruncatedTotal hG := by
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  obtain ⟨⟨σ, Δ⟩, hp⟩ := inv.nonempty_facetSimplexFinset hG
  obtain ⟨hσ, hΔ⟩ := inv.mem_facetSimplexFinset_iff.mp hp
  exact Set.mem_iUnion₂.mpr ⟨σ, hσ, Set.mem_iUnion₂.mpr ⟨Δ, hΔ,
    (G.mem_coneTruncated_iff L hG hσ _ _ _).mpr ⟨zero_mem_coneOver Δ, fun v ↦ by
      rw [map_zero]; exact (inv.betaPrimeVertex_pos hG hΦ σ hσ hΔ v).le⟩⟩⟩
end StratifiedInvariants
section C2Formula
variable {Φ : V → LatticeReal L} {x₀ : V} (hG : G.IsStronglyConnected)
  (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
include hG hΦ hΦ0 inv
/-- Inclusion $V_\Gamma \cap \Phi^{-1}(L^{\le \beta'}) \subseteq B_{\lfloor \beta' \rfloor}$. -/
theorem preimage_coneTruncatedTotal_subset_ball :
    {y : V | Φ y ∈ inv.coneTruncatedTotal hG} ⊆ G.ball x₀ ⌊inv.betaPrimeTotal⌋₊ := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  intro y hy; obtain ⟨σ, hσ, hy₁⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨Δ, hΔ, hy_trunc⟩ := Set.mem_iUnion₂.mp hy₁
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  obtain ⟨hy_cone, hy_le⟩ := (G.mem_coneTruncated_iff L hG hσ hΔsub hΔ_simp _).mp hy_trunc
  have h1 := (G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y).trans
    inv.distDiffUpper_le
  have h2 : G.growthPolytopeDist L Φ x₀ y ≤ inv.sumBetaPrimeVertex σ hσ hΔ := by
    rw [G.growthPolytopeDist_def, hΦ0, sub_zero,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔsub hΔ_simp hy_cone,
      inv.sumBetaPrimeVertex_eq σ hσ hΔ]
    exact Finset.sum_le_sum fun v _ ↦ hy_le v
  have h3 := inv.c2Bound_add_sumBetaPrimeVertex_le_betaPrimeTotal σ hσ hΔ
  rw [G.mem_ball_iff, ← hG.coe_dist x₀ y]; exact Nat.cast_le.mpr (Nat.le_floor (by linarith))
theorem nonempty_preimage_coneTruncatedTotal :
    {y : V | Φ y ∈ inv.coneTruncatedTotal hG}.Nonempty :=
  ⟨x₀, by rw [Set.mem_ofPred_eq, hΦ0]; exact inv.zero_mem_coneTruncatedTotal hG hΦ⟩
theorem finite_preimage_coneTruncatedTotal :
    {y : V | Φ y ∈ inv.coneTruncatedTotal hG}.Finite :=
  (G.finite_ball L x₀ ⌊inv.betaPrimeTotal⌋₊).subset
    (G.preimage_coneTruncatedTotal_subset_ball L hG hΦ hΦ0 inv)
/-- Every vertex $y \in V_\Gamma$ admits a period-reduced representative $y'$ inside the truncated
cone preimage $\Phi^{-1}(L^{\le \beta'})$ with the exact same difference
$d_\Gamma(x_0, y') - d_{P_\Gamma, \Phi}(x_0, y') = d_\Gamma(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y)$.
-/
theorem exists_mem_coneTruncatedTotal_dist_sub_eq (y : V) :
    ∃ y' : V, Φ y' ∈ inv.coneTruncatedTotal hG ∧
      (G.dist x₀ y' : ℝ) - G.growthPolytopeDist L Φ x₀ y' =
        (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  obtain ⟨σ, hσ, hy_σ⟩ := exists_isFacet_mem_coneOver hP h0
    (by rw [G.finrank_latticeReal (L := L)]; exact hG_per.pos_dim) (Φ y)
  obtain ⟨t_σ, ht_σ, w_σ, hw_σ, htw_eq⟩ :=
    (mem_coneOver_iff hσ.nonempty (hP.of_isFace hσ.isFace).convex).mp hy_σ
  obtain ⟨Δ, hΔ, hw_Δ⟩ := Set.mem_iUnion₂.mp
    ((inv.rational_tri σ hσ).isPolytopeTriangulation.eq_biUnion ▸ hw_σ)
  have hy_Δ : Φ y ∈ coneOver Δ := htw_eq ▸ smul_mem_coneOver ht_σ (subset_coneOver Δ hw_Δ)
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  have hy_nn := (mem_coneOver_simplex_iff _ hP h0 hσ hΔsub hΔ_simp).mp hy_Δ
  let m (v : Δ.extremePoints ℝ) : ℕ := ⌈(simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) -
      inv.betaPrimeVertex σ hσ hΔ v) / (inv.cpx σ v.1 : ℝ)⌉₊
  let y' : V := (-∑ v, m v • inv.cpxVec hG σ hσ hΔ v) +ᵥ y
  have hy_back : (∑ v, m v • inv.cpxVec hG σ hσ hΔ v) +ᵥ y' = y := vadd_neg_vadd _ y
  have hcoord (v : Δ.extremePoints ℝ) :
      simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) =
        ((m v * inv.cpx σ v.1 : ℕ) : ℝ) + simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') := by
    rw [← hy_back, hΦ, LatticeReal.vadd_def, map_add, map_sum, map_sum, Finset.sum_eq_single v]
    · rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        Nat.cast_mul, map_smul, smul_eq_mul, simplexCoord_self, mul_one]
    · intro u _ huv
      rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        map_smul, smul_eq_mul, simplexCoord_eq_zero_of_ne _ hP h0 hσ hΔsub hΔ_simp huv.symm,
        mul_zero]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  have hcpx_pos (v : Δ.extremePoints ℝ) : 0 < (inv.cpx σ v.1 : ℝ) :=
    Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ v)
  have hy'_le (v : Δ.extremePoints ℝ) :
      simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') ≤ inv.betaPrimeVertex σ hσ hΔ v := by
    have hceil := (div_le_iff₀ (hcpx_pos v)).mp (Nat.le_ceil ((simplexCoord _ hP h0 hσ hΔsub
      hΔ_simp v (Φ y) - inv.betaPrimeVertex σ hσ hΔ v) / (inv.cpx σ v.1 : ℝ)))
    have hc := hcoord v; rw [Nat.cast_mul] at hc; linarith
  have hy'_gt (v : Δ.extremePoints ℝ) (hpos : 0 < m v) :
      inv.betaVertex σ hσ hΔ v < simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y') := by
    have hlt_c : (m v : ℝ) < (simplexCoord _ hP h0 hσ hΔsub hΔ_simp v (Φ y) -
        inv.betaPrimeVertex σ hσ hΔ v) / (inv.cpx σ v.1 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Nat.ceil_pos.mp hpos).le
    have hlt := mul_lt_mul_of_pos_right hlt_c (hcpx_pos v)
    rw [add_mul, div_mul_cancel₀ _ (hcpx_pos v).ne', one_mul, inv.betaPrimeVertex_def] at hlt
    have hc := hcoord v; rw [Nat.cast_mul] at hc; linarith
  have hy'_cone : Φ y' ∈ coneOver Δ := by
    rw [mem_coneOver_simplex_iff _ hP h0 hσ hΔsub hΔ_simp]; intro v
    rcases Nat.eq_zero_or_pos (m v) with hm0 | hm_pos
    · have hc := hcoord v; rw [hm0, zero_mul, Nat.cast_zero, zero_add] at hc; exact hc ▸ hy_nn v
    · exact (inv.betaVertex_nonneg hG hΦ σ hσ hΔ v).trans (hy'_gt v hm_pos).le
  have hy'_tot : Φ y' ∈ inv.coneTruncatedTotal hG := Set.mem_iUnion₂.mpr ⟨σ, hσ,
    Set.mem_iUnion₂.mpr ⟨Δ, hΔ, (G.mem_coneTruncated_iff L hG hσ hΔsub hΔ_simp _).mpr
      ⟨hy'_cone, hy'_le⟩⟩⟩
  have hdist_eq : G.dist x₀ y = G.dist x₀ y' + ∑ v, m v * inv.cpx σ v.1 :=
    hy_back ▸ G.dist_sum_nsmul_scaledCpxVec_vadd_eq L hG hΦ hΦ0 inv hσ hΔ hy'_cone m hy'_gt
  have hdist_r : (G.dist x₀ y : ℝ) =
      (G.dist x₀ y' : ℝ) + ∑ v, ((m v * inv.cpx σ v.1 : ℕ) : ℝ) := by
    rw [hdist_eq, Nat.cast_add, Nat.cast_sum]
  have hPdist_eq : G.growthPolytopeDist L Φ x₀ y =
      G.growthPolytopeDist L Φ x₀ y' + ∑ v, ((m v * inv.cpx σ v.1 : ℕ) : ℝ) := by
    simp only [G.growthPolytopeDist_def, hΦ0, sub_zero,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔsub hΔ_simp hy_Δ,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔsub hΔ_simp hy'_cone]
    rw [add_comm, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ hcoord v
  exact ⟨y', hy'_tot, by linarith⟩
/-- Exact finite-maximum formula for $C_2(\Gamma, \Phi, x_0)$ over the finite truncated-cone
preimage $\{ y \in V_\Gamma \mid \Phi(y) \in L^{\le \beta'} \}$. -/
theorem distDiffUpper_eq_sup'_coneTruncatedTotal :
    G.distDiffUpper L Φ x₀ = (G.finite_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv).toFinset.sup'
      ((G.finite_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv).toFinset_nonempty.mpr
        (G.nonempty_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv))
      (fun y ↦ (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) := by
  have hfin := G.finite_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv
  refine le_antisymm (by
    rw [G.distDiffUpper_def]; refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy', heq⟩ := G.exists_mem_coneTruncatedTotal_dist_sub_eq L hG hΦ hΦ0 inv y
    dsimp only; rw [← heq]; exact Finset.le_sup'
      (fun z ↦ (G.dist x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z) (hfin.mem_toFinset.mpr hy'))
    (Finset.sup'_le _ _ fun y _ ↦ G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y)
/-- There exists a vertex $y \in V_\Gamma$ with $\Phi(y) \in L^{\le \beta'}$ attaining
$C_2(\Gamma, \Phi, x_0) = d_\Gamma(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y)$. -/
theorem exists_mem_coneTruncatedTotal_distDiffUpper_eq :
    ∃ y : V, Φ y ∈ inv.coneTruncatedTotal hG ∧
      G.distDiffUpper L Φ x₀ = (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y := by
  have hfin := G.finite_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv
  obtain ⟨y, hy, hsup⟩ := Finset.exists_mem_eq_sup'
    (hfin.toFinset_nonempty.mpr (G.nonempty_preimage_coneTruncatedTotal L hG hΦ hΦ0 inv))
    (fun z ↦ (G.dist x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z)
  exact ⟨y, hfin.mem_toFinset.mp hy,
    (G.distDiffUpper_eq_sup'_coneTruncatedTotal L hG hΦ hΦ0 inv).trans hsup⟩
/-- Exact finite-maximum formula for $C_2(\Gamma, \Phi, x_0)$ over the metric ball
$B_{\lfloor \beta' \rfloor}(x_0)$ of radius $\lfloor \beta' \rfloor$. -/
theorem distDiffUpper_eq_sup'_ball_betaPrimeTotal :
    G.distDiffUpper L Φ x₀ = (G.finite_ball L x₀ ⌊inv.betaPrimeTotal⌋₊).toFinset.sup'
      ((G.finite_ball L x₀ ⌊inv.betaPrimeTotal⌋₊).toFinset_nonempty.mpr ⟨x₀, by simp⟩)
      (fun y ↦ (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) := by
  have hfin_ball := G.finite_ball L x₀ ⌊inv.betaPrimeTotal⌋₊
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun y _ ↦
    G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y)
  obtain ⟨y, hy_tot, hEq⟩ := G.exists_mem_coneTruncatedTotal_distDiffUpper_eq L hG hΦ hΦ0 inv
  rw [hEq]; exact Finset.le_sup' (fun z ↦ (G.dist x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z)
    (hfin_ball.mem_toFinset.mpr (G.preimage_coneTruncatedTotal_subset_ball L hG hΦ hΦ0 inv hy_tot))
/-- There exists a vertex $y \in B_{\lfloor \beta' \rfloor}(x_0)$ attaining
$C_2(\Gamma, \Phi, x_0) = d_\Gamma(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y)$. -/
theorem exists_mem_ball_betaPrimeTotal_distDiffUpper_eq :
    ∃ y ∈ G.ball x₀ ⌊inv.betaPrimeTotal⌋₊,
      G.distDiffUpper L Φ x₀ = (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y := by
  have hfin_ball := G.finite_ball L x₀ ⌊inv.betaPrimeTotal⌋₊
  obtain ⟨y, hy, hsup⟩ := Finset.exists_mem_eq_sup' (hfin_ball.toFinset_nonempty.mpr ⟨x₀, by simp⟩)
    (fun z ↦ (G.dist x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z)
  exact ⟨y, hfin_ball.mem_toFinset.mp hy,
    (G.distDiffUpper_eq_sup'_ball_betaPrimeTotal L hG hΦ hΦ0 inv).trans hsup⟩
end C2Formula
end StratifiedDistance
end WeightedDirectedGraph
end Papers.arxiv_2310_19569
