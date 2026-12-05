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

public import Papers.arxiv_2310_19569.StratifiedModule
public import Papers.arxiv_2310_19569.CycleAdaptedTriangulation
public import Papers.arxiv_2310_19569.TriangulationHalfspaces
public import Papers.arxiv_2310_19569.SeparatingInvariants

/-!
# Existence of Stratified Invariants and Unconditional Theorem 1.3 (`\label{thm:intro}`)

Packages Lemmas 4.1, 4.5, 4.8, and Proposition 3.14(2) into canonical `StratifiedInvariants`
(`exists_canonical_stratifiedInvariants`, `nonempty_stratifiedInvariants`), and proves the
unconditional Section 1 stratified Ehrhart module theorem (`exists_stratified_ehrhart_module`,
Theorem 1.3 `\label{thm:intro}`, `bound_v12.tex` lines 218–261) without assuming $\Phi(x_0) = 0$.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2310_19569
open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal
namespace WeightedDirectedGraph
section BetaBounds
variable {V E : Type*} {G : WeightedDirectedGraph V E} {L : Type*}
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
namespace StratifiedInvariants

/-- Monotonicity $\beta_{\Delta, \Delta'} \le \beta_{\Delta, \Delta}$ for $\Delta \in T_\sigma$. -/
theorem betaFace_le_self (hG : G.IsStronglyConnected) {Φ : V → LatticeReal L} {x₀ : V}
    (hΦ : IsPeriodicRealization L Φ) (inv : G.StratifiedInvariants L Φ x₀)
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (Δ' : Set (LatticeReal L)) :
    inv.betaFace σ hσ hΔ Δ' ≤ inv.betaFace σ hσ hΔ Δ := by
  classical
  have : Nonempty V := ⟨x₀⟩
  let _ : Fintype (Δ.extremePoints ℝ) := ((inv.rational_tri σ hσ).isPolytopeTriangulation
    |>.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  rw [inv.betaFace_eq_sum σ hσ hΔ Δ', inv.betaFace_eq_sum σ hσ hΔ Δ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, v.2⟩)
    fun v _ _ ↦ inv.betaVertex_nonneg hG hΦ σ hσ hΔ v

/-- For any face $\Delta'$ of $\Delta \in T_\sigma$, $C'_2 + \beta_{\Delta, \Delta'} \le \beta$. -/
theorem c2Bound_add_betaFace_le_betaTotal_of_isFace (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ)
    (inv : G.StratifiedInvariants L Φ x₀) (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    {Δ' : Set (LatticeReal L)} (_hΔ' : IsFace Δ Δ') :
    inv.c2Bound + inv.betaFace σ hσ hΔ Δ' ≤ inv.betaTotal := by
  linarith [inv.betaFace_le_self hG hΦ σ hσ hΔ Δ', inv.c2Bound_add_betaFace_le_betaTotal σ hσ hΔ]

/-- Nonnegativity $0 \le \beta$ of the global threshold `inv.betaTotal`. -/
theorem betaTotal_nonneg (hG : G.IsStronglyConnected) {Φ : V → LatticeReal L} {x₀ : V}
    (hΦ : IsPeriodicRealization L Φ) (inv : G.StratifiedInvariants L Φ x₀) :
    0 ≤ inv.betaTotal := by
  classical
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨⟨σ, Δ⟩, hp⟩ := inv.nonempty_facetSimplexFinset hG
  obtain ⟨hσ, hΔ⟩ := inv.mem_facetSimplexFinset_iff.mp hp
  let _ : Fintype (Δ.extremePoints ℝ) := ((inv.rational_tri σ hσ).isPolytopeTriangulation
    |>.isAffineSimplexOfDim hΔ).extremePoints_finite.fintype
  have hface_nn : 0 ≤ inv.betaFace σ hσ hΔ Δ := by
    rw [inv.betaFace_eq_sum σ hσ hΔ Δ]
    exact Finset.sum_nonneg fun v _ ↦ inv.betaVertex_nonneg hG hΦ σ hσ hΔ v
  linarith [inv.c2Bound_add_betaFace_le_betaTotal σ hσ hΔ, inv.c2Bound_nonneg]

end StratifiedInvariants
end BetaBounds

/-! ### 1. Canonical Construction of `StratifiedInvariants` (Section 4.1) -/

section ExistenceInvariants
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private noncomputable def mkCanonicalInvariants (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (x₀ : V) (C'₂ : ℝ) (hC'₂_nn : 0 ≤ C'₂)
    (hC'₂_le : G.distDiffUpper L Φ x₀ ≤ C'₂) : G.StratifiedInvariants L Φ x₀ :=
  have : Nonempty V := ⟨x₀⟩
  let triFn (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) :=
    (G.exists_rational_cycleAdapted_triangulation hG hσ).choose
  have htri (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) :
      IsRationalTriangulation L σ (triFn σ hσ) ∧ G.IsCycleAdaptedTriangulation L σ (triFn σ hσ) :=
    (G.exists_rational_cycleAdapted_triangulation hG hσ).choose_spec
  { tri := triFn, rational_tri := fun σ hσ ↦ (htri σ hσ).1, adapted_tri := fun σ hσ ↦ (htri σ hσ).2
    cpx := G.constructedCpx L, rVal := fun _ _ ↦ G.constructedR L, sVal := G.constructedS L
    condR := fun σ hσ _ hΔ _ hv ↦ G.satisfiesCondR_constructed
      ((htri σ hσ).1.isPolytopeTriangulation.subset hΔ (extremePoints_subset hv))
      ((htri σ hσ).1.extremePoints_subset_ratSpan L hΔ hv)
    condS := fun σ hσ _ hΔ _ hv ↦ G.satisfiesCondS_constructed hG hσ
      ((htri σ hσ).1.isPolytopeTriangulation.subset hΔ (extremePoints_subset hv))
      ((htri σ hσ).1.extremePoints_subset_ratSpan L hΔ hv)
    aVal := fun σ hσ _ hΔ v F ↦
      have := Classical.propDecidable (F ∈ G.minFacetHalfspaceCuts L σ v.1)
      if hF : F ∈ G.minFacetHalfspaceCuts L σ v.1 then
        (G.exists_satisfiesCondA L hG hσ (htri σ hσ).1.isPolytopeTriangulation
          (htri σ hσ).2 hΔ v hF).choose else fun _ ↦ 1
    condA := fun σ hσ _ hΔ v F hF ↦ by
      classical simp only [hF, ↓reduceDIte]
      exact (G.exists_satisfiesCondA L hG hσ (htri σ hσ).1.isPolytopeTriangulation
        (htri σ hσ).2 hΔ v hF).choose_spec
    c2Bound := C'₂, c2Bound_nonneg := hC'₂_nn, distDiffUpper_le := hC'₂_le }

/-- Every strongly connected periodic graph with a periodic realization $\Phi$ and basepoint $x_0$
admits a canonical `StratifiedInvariants` package whose cycle invariants equal `constructedCpx`,
`constructedR`, and `constructedS`, satisfying the exact gap identity
$\beta_{\Delta, v} = \alpha'_{\Delta, v} - \mathrm{cpx}_\sigma(v)$ at every simplex vertex. -/
theorem exists_canonical_stratifiedInvariants (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    ∃ inv : G.StratifiedInvariants L Φ x₀,
      inv.cpx = G.constructedCpx L ∧ (∀ σ v, inv.rVal σ v = G.constructedR L) ∧
      inv.sVal = G.constructedS L ∧
      ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
        {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ),
        inv.betaVertex σ hσ hΔ v = inv.alphaPrimeVal σ hσ hΔ v - (inv.cpx σ v.1 : ℝ) := by
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨C'₂, hC'₂_nn, hC'₂_le⟩ := G.exists_c2Bound L hG Φ hΦ x₀
  exact ⟨G.mkCanonicalInvariants L hG Φ x₀ C'₂ hC'₂_nn hC'₂_le, rfl, fun _ _ ↦ rfl, rfl,
    fun _ hσ _ hΔ v ↦ StratifiedInvariants.betaVertex_eq_alphaPrimeVal_sub_cpx G L hG _ hσ hΔ v
      rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

/-- Every strongly connected periodic graph with a periodic realization $\Phi$ and basepoint $x_0$
admits a `StratifiedInvariants` package. -/
theorem nonempty_stratifiedInvariants (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    Nonempty (G.StratifiedInvariants L Φ x₀) :=
  let ⟨inv, _⟩ := G.exists_canonical_stratifiedInvariants L hG Φ hΦ x₀; ⟨inv⟩

end ExistenceInvariants

/-! ### 2. Unconditional Theorem 1.3 (`\label{thm:intro}`) Without `\Phi(x_0) = 0` -/

section UncenteredStratifiedEhrhart
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

private theorem cycle_weight_sum_gt_uncentered [Nonempty V] (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ)
    (inv : G.StratifiedInvariants L Φ x₀) {σ Δ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1)
    (hc2 : G.distDiffUpper L Φ x₀ + polytopeDist (G.growthPolytope L) (-Φ x₀) +
      polytopeDist (G.growthPolytope L) (Φ x₀) / inv.hVal σ hσ hΔ v F ≤ inv.c2Bound)
    {y : V} (hy : Φ y ∈ coneOver Δ) {p : G.Walk} (hps : p.src = x₀) (hpt : p.tgt = y)
    (hpw : p.weight = G.dist x₀ y) {q₀ : (G.quotientGraph L).Walk}
    {a : (G.quotientGraph L).cycles →₀ ℕ} (hq₀_path : q₀.IsPath)
    (hq₀_src : q₀.src = (p.toQuotient L).src)
    (hchain : (p.toQuotient L).toChain = q₀.toChain + a.sum fun c k ↦ (k : ℤ) • c.1.toChain)
    {t : ℝ} (hgt : G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v)
      (inv.hVal σ hσ hΔ v F) t < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    t < ∑ q ∈ G.cyclesInFinset L F, (a q : ℝ) * (q.1.weight : ℝ) := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice; have := hG_per.finite_quotient_vertex
  let P := G.growthPolytope L; let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  by_contra h_not_lt
  have h_le : ∑ q ∈ G.cyclesInFinset L F, (a q : ℝ) * (q.1.weight : ℝ) ≤ t := not_lt.mp h_not_lt
  let a_wt := inv.aVal σ hσ Δ hΔ v F; let h_val := inv.hVal σ hσ hΔ v F
  obtain ⟨ha_all, ha_v, ha_cut⟩ := (G.satisfiesCondA_def L v F a_wt).mp (inv.condA σ hσ Δ hΔ v F hF)
  have ha_pos : ∀ v', 0 < a_wt v' := fun v' ↦ (ha_all v').1
  have hh_pos : 0 < h_val := inv.hVal_pos hG σ hσ hΔ v hF
  have hh_lt1 : h_val < 1 := inv.hVal_lt_one hG σ hσ hΔ v hF
  let ψ : LatticeReal L →ₗ[ℝ] ℝ :=
    ∑ v' : Δ.extremePoints ℝ, (a_wt v')⁻¹ • simplexCoord P hP h0 hσ hΔsub hΔ_simp v'
  have hψ_iff (z : LatticeReal L) :
      z ∈ basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a_wt v' • v'.1) ↔ ψ z ≤ 1 := by
    rw [mem_basisHalfspace_scaled_iff P hP h0 hσ hΔsub hΔ_simp ha_pos]
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hP_ψ (z : LatticeReal L) (hz : z ∈ P) : ψ z ≤ h_val⁻¹ := by
    have hle1 := (hψ_iff (h_val • z)).mp
      (inv.hVal_smul_growthPolytope_subset hG σ hσ hΔ v hF ⟨z, hz, rfl⟩)
    rw [map_smul, smul_eq_mul] at hle1; rw [← one_div, le_div_iff₀ hh_pos]; linarith
  have hψ_x₀ : ψ (Φ x₀) ≤ polytopeDist P (Φ x₀) / h_val := by
    obtain ⟨p₀, hp₀, hx₀p⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 (Φ x₀))
    conv_lhs => rw [← hx₀p]
    rw [map_smul, smul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hP_ψ p₀ hp₀) (polytopeDist_nonneg P (Φ x₀))
  let S_all := G.cyclesFinset L; let S₁ := G.cyclesInFinset L F
  let S₂ := S_all.filter fun q ↦ G.cycleNormMap L q ∉ F
  have hS₁_eq : S₁ = S_all.filter fun q ↦ G.cycleNormMap L q ∈ F := by ext q; simp [S₁, S_all]
  have hS_union : S₁ ∪ S₂ = S_all := hS₁_eq ▸ Finset.filter_union_filter_not_eq _ S_all
  have hS_disj : Disjoint S₁ S₂ := hS₁_eq ▸ Finset.disjoint_filter_filter_not _ _ _
  have ha_sum_chain : (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) =
      ∑ q ∈ S_all, (a q : ℤ) • q.1.toChain :=
    Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ fun _ _ ↦ by simp
  have hΦy_eq : Φ y = Φ x₀ + (G.chainRealizationMap L Φ hΦ q₀.toChain +
      ∑ q ∈ S_all, (a q : ℝ) • LatticeReal.coeLattice L (G.cycleDisplacement L q.1 q.2)) := by
    have hsub : Φ y - Φ x₀ = G.chainRealizationMap L Φ hΦ (p.toQuotient L).toChain := by
      rw [G.chainRealizationMap_toChain Φ hΦ p, G.walkVec_def, hps, hpt]
    rw [eq_add_of_sub_eq hsub, add_comm _ (Φ x₀), hchain, ha_sum_chain, map_add, map_sum]; congr 2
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
    dsimp only [ℓ₀]; have hqw : q₀.weight ≤ G.maxEdgeWeight L * q₀.length := by
      rw [q₀.weight_def, q₀.length_def]; induction q₀.edges with
      | nil => simp
      | cons qe _ ih =>
        obtain ⟨e, rfl⟩ := quotEdgeMk_surjective L qe
        have he : (G.quotientGraph L).edgeWeight (quotEdgeMk L e) ≤ G.maxEdgeWeight L := by
          simpa using G.edgeWeight_le_maxEdgeWeight (L := L) e
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    exact_mod_cast hqw.trans (Nat.mul_le_mul_left _ hq₀_path.length_le_card_sub_one)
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
    exact mul_le_of_le_one_right (by positivity)
      ((hψ_iff _).mp (ha_cut ⟨⟨q, rfl⟩, (Finset.mem_filter.mp hq).2⟩))
  have hψ_y : ψ (Φ y) ≤ polytopeDist P (Φ x₀) / h_val + G.distDiffLower L Φ x₀ / h_val +
      ((1 - h_val) / h_val) *
        (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ)) +
      (G.dist x₀ y : ℝ) := by
    rw [hΦy_eq, ← hS_union, Finset.sum_union hS_disj, map_add, map_add, map_add]
    have hh_ne : h_val ≠ 0 := hh_pos.ne'
    have halg : (G.distDiffLower L Φ x₀ + ℓ₀) / h_val + ℓ₁ / h_val + ℓ₂ =
        G.distDiffLower L Φ x₀ / h_val + ((1 - h_val) / h_val) * (ℓ₀ + ℓ₁) +
          (ℓ₀ + ℓ₁ + ℓ₂) := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left (show ℓ₀ + ℓ₁ ≤ t + (G.maxEdgeWeight L : ℝ) *
      ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ) by linarith)
      (div_nonneg (sub_nonneg.mpr hh_lt1.le) hh_pos.le)]
  have hdist_le : (G.dist x₀ y : ℝ) ≤ G.distDiffUpper L Φ x₀ + polytopeDist P (-Φ x₀) +
      ∑ v' : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ_simp v' (Φ y) := by
    have h1 := G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y
    have htri : G.growthPolytopeDist L Φ x₀ y ≤ polytopeDist P (Φ y) + polytopeDist P (-Φ x₀) := by
      rw [G.growthPolytopeDist_def, sub_eq_add_neg]; exact polytopeDist_add_le hP h0 (Φ y) (-Φ x₀)
    rw [polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ_simp hy] at htri; linarith
  have hcoord_nn := (mem_coneOver_simplex_iff P hP h0 hσ hΔsub hΔ_simp).mp hy
  have hdiff_ge : ((1 - a_wt v) / a_wt v) * simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) ≤
      ψ (Φ y) - ∑ v' : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ_simp v' (Φ y) := by
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hv_eq : (a_wt v)⁻¹ * simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) -
        simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) =
        ((1 - a_wt v) / a_wt v) * simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) := by
      have := (ha_pos v).ne'; field_simp
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase v, ((a_wt x)⁻¹ *
        simplexCoord P hP h0 hσ hΔsub hΔ_simp x (Φ y) -
          simplexCoord P hP h0 hσ hΔsub hΔ_simp x (Φ y)) := Finset.sum_nonneg fun v' _ ↦
      sub_nonneg.mpr <| by
        rw [inv_mul_eq_div, le_div_iff₀ (ha_pos v')]
        exact mul_le_of_le_one_right (hcoord_nn v') (ha_all v').2
    linarith
  have hmul := mul_le_mul_of_nonneg_left (show ((1 - a_wt v) / a_wt v) *
      simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) ≤ G.distDiffLower L Φ x₀ / h_val + inv.c2Bound +
      ((1 - h_val) / h_val) *
        (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ)) by linarith)
    (div_pos ha_v.1 (sub_pos.mpr ha_v.2)).le
  have hcancel : (a_wt v / (1 - a_wt v)) *
      (((1 - a_wt v) / a_wt v) * simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y)) =
      simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) := by
    have : 1 - a_wt v ≠ 0 := (sub_pos.mpr ha_v.2).ne'; have := (ha_pos v).ne'; field_simp
  rw [hcancel, ← G.alphaStepF_def L Φ x₀ inv.c2Bound (a_wt v) h_val t] at hmul
  exact not_lt_of_ge hmul hgt

private theorem dist_vadd_scaledCpxVec_eq_uncentered [Nonempty V] (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ)
    (inv : G.StratifiedInvariants L Φ x₀) {σ Δ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (hc2 : ∀ F ∈ G.minFacetHalfspaceCuts L σ v.1,
      G.distDiffUpper L Φ x₀ + polytopeDist (G.growthPolytope L) (-Φ x₀) +
        polytopeDist (G.growthPolytope L) (Φ x₀) / inv.hVal σ hσ hΔ v F ≤ inv.c2Bound)
    {y : V} (hy : Φ y ∈ coneOver Δ)
    (hgt : inv.betaVertex σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y)) :
    G.dist x₀ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) = G.dist x₀ y + inv.cpx σ v.1 := by
  classical
  have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hvσ := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset v.2)
  let φ := facetFunctional (G.growthPolytope L) hP h0 σ hσ
  have hhom_wt : ∀ b : (G.quotientGraph L).cycles → ℕ,
      LatticeReal.coeLattice L
        (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
        (inv.cpx σ v.1 : ℝ) • v.1 →
      let z_b : (G.quotientGraph L).homology1 := ⟨∑ q ∈ G.cyclesInFinset L σ,
        (b q : ℤ) • q.1.toChain,
        sum_mem fun q _ ↦ zsmul_mem ((G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2) _⟩
      G.homologyMap L z_b = inv.cpxVec hG σ hσ hΔ v ∧
        (G.quotientGraph L).chainWeight z_b.1 = (inv.cpx σ v.1 : ℤ) := by
    intro b hb_eq z_b; have hφ_eq := congrArg φ hb_eq
    rw [map_sum, map_sum, map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ hvσ,
      mul_one] at hφ_eq
    have hsum : ∑ q ∈ G.cyclesInFinset L σ,
        φ (LatticeReal.coeLattice L (b q • G.cycleDisplacement L q.1 q.2)) =
        ((∑ q ∈ G.cyclesInFinset L σ, b q * q.1.weight : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [map_nsmul, ← G.weight_smul_cycleNormMap (L := L) q, map_nsmul, map_smul, nsmul_eq_mul,
        smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ ((G.mem_cyclesInFinset_iff L).mp hq),
        mul_one, Nat.cast_mul]
    refine ⟨(G.scaledCpxVec_eq_of_coeLattice_eq L (inv.condR σ hσ Δ hΔ v.1 v.2) hG hσ hvσ (by
      rw [← hb_eq, show z_b = ∑ q ∈ G.cyclesInFinset L σ, b q •
        (⟨q.1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle q.2⟩ :
          (G.quotientGraph L).homology1) by ext1; simp [z_b], map_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_nsmul]; rfl)).symm, ?_⟩
    dsimp only [z_b]; rw [map_sum, ← Nat.cast_injective (hsum.symm.trans hφ_eq), Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [chainWeight_toChain]
  have hzb_ext (b : (G.quotientGraph L).cycles → ℕ) :
      (∑ q ∈ G.cyclesInFinset L σ, (b q : ℤ) • q.1.toChain) = ∑ q ∈ G.cyclesFinset L,
        ((if q ∈ G.cyclesInFinset L σ then b q else 0 : ℕ) : ℤ) • q.1.toChain := by
    rw [← Finset.sum_subset (s₁ := G.cyclesInFinset L σ) (s₂ := G.cyclesFinset L)
      (fun q _ ↦ G.mem_cyclesFinset L q) (fun _ _ _ ↦ by split_ifs; simp)]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs; rfl
  rw [inv.betaVertex_def] at hgt
  have hle₁ : G.dist x₀ (inv.cpxVec hG σ hσ hΔ v +ᵥ y) ≤ G.dist x₀ y + inv.cpx σ v.1 := by
    obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (hG.coe_dist x₀ y).symm
    obtain ⟨q₀, a, hwalk, hq₀_s, hq₀_t, _, _, hchain, _⟩ :=
      exists_walkablePair_of_walk (p.toQuotient L)
    obtain ⟨b, hb_supp, hb_eq⟩ := ((G.satisfiesCondR_def L σ v.1 _ _).mp
      (inv.condR σ hσ Δ hΔ v.1 v.2)).2 (fun q ↦ a q) fun F hF ↦ by
        have hgt_F := lt_of_le_of_lt (inv.alphaF_le_alphaVal σ hσ hΔ v hF)
          (lt_of_le_of_lt (le_max_left _ _) hgt)
        rw [inv.alphaF_def] at hgt_F
        exact_mod_cast G.cycle_weight_sum_gt_uncentered L hG hΦ inv hσ hΔ v hF (hc2 F hF) hy hps
          hpt hpw hwalk.1 hq₀_s hchain hgt_F
    let b₀ : (G.quotientGraph L).cycles →₀ ℕ := Finsupp.onFinset (G.cyclesInFinset L σ)
      (fun q ↦ if q ∈ G.cyclesInFinset L σ then b q else 0) fun _ hq ↦ (ite_ne_right_iff.mp hq).1
    let a' : (G.quotientGraph L).cycles →₀ ℕ := a + b₀
    obtain ⟨_, q', hq'_s, hq'_t, hq'_chain⟩ := hwalk.of_support_eq (show a.support = a'.support by
      ext q; simp only [Finsupp.mem_support_iff, a', Finsupp.coe_add, Pi.add_apply, b₀,
        Finsupp.onFinset_apply]
      refine ⟨fun _ ↦ by omega, fun hsum ↦ ?_⟩; split_ifs at hsum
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
        Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp)]
      dsimp only [z_b]; rw [hzb_ext b, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [a', b₀, add_smul]
    obtain ⟨htgt_p', hw_p'⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add (p := p) (p' := p')
      (hps.trans (G.src_liftWalk q' x₀ hq'_src).symm) (by rw [G.toQuotient_liftWalk, hq'_t, hq₀_t])
      z_b hchain_p'
    obtain ⟨hhom_zb, hw_zb⟩ := hhom_wt b hb_eq
    rw [hpt, hhom_zb] at htgt_p'; rw [hpw, hw_zb, ← Nat.cast_add] at hw_p'
    exact Int.ofNat_inj.mp hw_p' ▸ G.dist_le_walk_weight p' (G.src_liftWalk q' x₀ hq'_src) htgt_p'
  let y₁ : V := inv.cpxVec hG σ hσ hΔ v +ᵥ y
  have hΦ_shift : Φ y₁ = (inv.cpx σ v.1 : ℝ) • v.1 + Φ y := by
    dsimp only [y₁]; rw [hΦ, LatticeReal.vadd_def, G.coeLattice_scaledCpxVec]
  have hy₁_cone : Φ y₁ ∈ coneOver Δ := hΦ_shift ▸ (Submodule.span ℝ≥0 Δ).add_mem
    (smul_mem_coneOver (Nat.cast_nonneg _) (subset_coneOver Δ (extremePoints_subset v.2))) hy
  have hα'_lt : inv.alphaPrimeVal σ hσ hΔ v < inv.vertexCoord hG σ hσ hΔ v (Φ y₁) := by
    have hsub_lt := lt_of_le_of_lt (le_max_right _ _) hgt
    rw [hΦ_shift, map_add, map_smul, smul_eq_mul, inv.vertexCoord_self, mul_one]; linarith
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (hG.coe_dist x₀ y₁).symm
  obtain ⟨q₀, a, hwalk, hq₀_s, hq₀_t, _, _, hchain, _⟩ :=
    exists_walkablePair_of_walk (p.toQuotient L)
  obtain ⟨b, _, hb_le, hb_eq, hb_cov⟩ := ((G.satisfiesCondS_def L σ v.1 _ _).mp
    (inv.condS σ hσ Δ hΔ v.1 v.2)).2 (fun q ↦ a q) fun F hF ↦ by
      have hgt_F := lt_of_le_of_lt (inv.alphaPrimeF_le_alphaPrimeVal σ hσ hΔ v hF) hα'_lt
      rw [inv.alphaPrimeF_def] at hgt_F
      exact_mod_cast G.cycle_weight_sum_gt_uncentered L hG hΦ inv hσ hΔ v hF (hc2 F hF) hy₁_cone
        hps hpt hpw hwalk.1 hq₀_s hchain hgt_F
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
      Finsupp.sum_of_support_subset a (fun q _ ↦ G.mem_cyclesFinset L q) _ (fun _ _ ↦ by simp)]
    dsimp only [z_b]; rw [hzb_ext b, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl ?_
    intro q _; dsimp only [a', Finsupp.onFinset_apply, a'_fn]; split_ifs with hqσ
    · rw [← sub_smul, Nat.cast_sub
        (hb_le q ((G.mem_cyclesIn_iff L).mpr ((G.mem_cyclesInFinset_iff L).mp hqσ)))]
    · simp
  obtain ⟨htgt_p', hw_p'⟩ := G.tgt_eq_neg_homologyMap_vadd_of_toChain_sub (p := p) (p' := p')
    (hps.trans (G.src_liftWalk q' x₀ hq'_src).symm) (by rw [G.toQuotient_liftWalk, hq'_t, hq₀_t])
    z_b hchain_p'
  obtain ⟨hhom_zb, hw_zb⟩ := hhom_wt b hb_eq
  rw [hpt, hhom_zb, show (-inv.cpxVec hG σ hσ hΔ v) +ᵥ y₁ = y from neg_vadd_vadd _ y] at htgt_p'
  rw [hpw, hw_zb] at hw_p'
  have hle₂ := G.dist_le_walk_weight p' (G.src_liftWalk q' x₀ hq'_src) htgt_p'
  dsimp only [y₁] at hw_p'; omega

private theorem dist_sum_nsmul_uncentered [Nonempty V] (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ)
    (inv : G.StratifiedInvariants L Φ x₀) {σ Δ : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ) [Fintype (Δ.extremePoints ℝ)]
    (hc2 : ∀ (v : Δ.extremePoints ℝ) (F : Set (LatticeReal L)),
      F ∈ G.minFacetHalfspaceCuts L σ v.1 →
      G.distDiffUpper L Φ x₀ + polytopeDist (G.growthPolytope L) (-Φ x₀) +
        polytopeDist (G.growthPolytope L) (Φ x₀) / inv.hVal σ hσ hΔ v F ≤ inv.c2Bound)
    {y : V} (hy : Φ y ∈ coneOver Δ) (m : Δ.extremePoints ℝ → ℕ)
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
      intro z hz hk; rcases k.eq_zero_or_pos with rfl | _
      · simpa using G.dist_vadd_scaledCpxVec_eq_uncentered L hG hΦ inv hσ hΔ v (hc2 v) hz
          (hk Nat.zero_lt_one)
      · have hgt₀ := hk (Nat.succ_pos k)
        have hz' : Φ ((k • inv.cpxVec hG σ hσ hΔ v) +ᵥ z) ∈ coneOver Δ := by
          rw [hΦ, LatticeReal.vadd_def, map_nsmul, G.coeLattice_scaledCpxVec,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          exact (Submodule.span ℝ≥0 Δ).add_mem
            (smul_mem_coneOver (by positivity) (subset_coneOver Δ (extremePoints_subset v.2))) hz
        have hgt' : inv.betaVertex σ hσ hΔ v <
            inv.vertexCoord hG σ hσ hΔ v (Φ ((k • inv.cpxVec hG σ hσ hΔ v) +ᵥ z)) := by
          rw [hΦ, LatticeReal.vadd_def, map_add, map_nsmul, G.coeLattice_scaledCpxVec,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul, smul_eq_mul, inv.vertexCoord_self,
            mul_one]; nlinarith [show (0 : ℝ) ≤ (inv.cpx σ v.1 : ℝ) from Nat.cast_nonneg _]
        rw [succ_nsmul, add_comm (k • _), add_vadd,
          G.dist_vadd_scaledCpxVec_eq_uncentered L hG hΦ inv hσ hΔ v (hc2 v) hz' hgt',
          ih hz (fun _ ↦ hgt₀), Nat.succ_mul, add_assoc]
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
      rw [hz_Φ, map_add, map_sum, Finset.sum_eq_zero, zero_add]; intro v hv
      rw [map_smul, smul_eq_mul, inv.vertexCoord_eq_zero_of_ne hG σ hσ hΔ v₀
        (fun h : v₀ = v ↦ hv₀ (h ▸ hv)), mul_zero]
    rw [Finset.sum_insert hv₀, Finset.sum_insert hv₀, add_vadd,
      hstep v₀ (m v₀) hz_cone (fun hp ↦ hz_coord ▸ hm v₀ hp), ih, add_comm (m v₀ * _), add_assoc]

private theorem sum_extremePoints_lift {M : Type*} [AddCommMonoid M]
    {Δ Δ'' : Set (LatticeReal L)} (hΔ'' : IsFace Δ Δ'') [Fintype (Δ.extremePoints ℝ)]
    [Fintype (Δ''.extremePoints ℝ)]
    [DecidablePred (fun x : LatticeReal L ↦ x ∈ Δ''.extremePoints ℝ)]
    (b : Δ''.extremePoints ℝ → ℕ) (f : Δ.extremePoints ℝ → ℕ → M) (hf0 : ∀ v, f v 0 = 0) :
    (∑ u : Δ''.extremePoints ℝ, f ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩ (b u)) =
      ∑ v : Δ.extremePoints ℝ,
        f v (if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0) := by
  rw [show (∑ u : Δ''.extremePoints ℝ, f ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩ (b u)) =
    ∑ v ∈ Finset.univ.filter (fun v : Δ.extremePoints ℝ ↦ v.1 ∈ Δ''.extremePoints ℝ),
      f v (if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0) from
    Finset.sum_bij' (fun u _ ↦ ⟨u.1, mem_extremePoints_of_isFace hΔ'' u.2⟩)
      (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl) fun u _ ↦ by
        split_ifs with hv; · exact congrArg (f _) (congrArg b (Subtype.ext rfl))
        · exact False.elim (hv u.2)]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ ?_
  have : v.1 ∉ Δ''.extremePoints ℝ := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  split_ifs; exact hf0 v

/-- **Theorem 1.3 (`\label{thm:intro}`, `bound_v12.tex` lines 230–261)** — For any strongly
connected periodic graph $(\Gamma, L)$, basepoint $x_0$, and periodic realization $\Phi$ (without
$\Phi(x_0) = 0$), there exists `inv : G.StratifiedInvariants L Φ x₀` ($\beta \ge 0$,
$\mathrm{cpx}_\sigma(v) > 0$, $\beta_{\Delta, v} \ge 0$) satisfying Condition $(\spadesuit)$. -/
theorem exists_stratified_ehrhart_module (hG : G.IsStronglyConnected) (x₀ : V)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) :
    have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
    ∃ inv : G.StratifiedInvariants L Φ x₀, 0 ≤ inv.betaTotal ∧
      (∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
        {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ),
        0 < inv.cpx σ v.1 ∧ 0 ≤ inv.betaVertex σ hσ hΔ v) ∧
      ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
        {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) {Δ' : Set (LatticeReal L)}
        (hΔ' : IsFace Δ Δ') {Δ'' : Set (LatticeReal L)} (hΔ'' : IsFace Δ' Δ''),
        let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
        let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
        let hΔ''_Δ : IsFace Δ Δ'' := hΔ_simp.isFace_trans hΔ' hΔ''
        let L_str := G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ''
        let L_bar := G.coneFundDomain L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ)
          (inv.betaPrimeVertex σ hσ hΔ) Δ' Δ''
        let S_bar := G.graphSurfaceCone L Φ x₀ L_bar
        let V_Δ'' := (hΔ_simp.isPolytope.of_isFace hΔ''_Δ).extremePoints_finite.toFinset
        IsFreeAddMonoidSet (G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ)
          (G.epigraphCone L Φ x₀ L_str) S_bar ∧ S_bar.Finite ∧
        ∀ dy ∈ S_bar, (dy.1 : ℝ) ≤ inv.betaTotal + ∑ v ∈ V_Δ'', (inv.cpx σ v : ℝ) := by
  classical
  have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
  let P := G.growthPolytope L; let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  obtain ⟨C₀, hC₀_nn, hC₀_le⟩ := G.exists_c2Bound L hG Φ hΦ x₀
  let inv₀ := G.mkCanonicalInvariants L hG Φ x₀ C₀ hC₀_nn hC₀_le
  let hscales : Finset ℝ := insert 1 <| inv₀.facetSimplexFinset.attach.biUnion fun p ↦
    let hmem := inv₀.mem_facetSimplexFinset_iff.mp p.2
    let hΔ_s := (inv₀.rational_tri p.1.1 hmem.choose).isPolytopeTriangulation.isAffineSimplexOfDim
      hmem.choose_spec
    hΔ_s.extremePoints_finite.toFinset.attach.biUnion fun v ↦
      (G.finite_minFacetHalfspaceCuts p.1.1 v.1).toFinset.image (inv₀.hVal p.1.1 hmem.choose
        hmem.choose_spec ⟨v.1, hΔ_s.extremePoints_finite.mem_toFinset.mp v.2⟩)
  let h_min : ℝ := hscales.inf' (Finset.insert_nonempty _ _) id
  have hh_min_pos : 0 < h_min := by
    rw [Finset.lt_inf'_iff]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨p, _, hx₁⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨v, _, hx₂⟩ := Finset.mem_biUnion.mp hx₁
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hx₂
      let hmem := inv₀.mem_facetSimplexFinset_iff.mp p.2
      exact inv₀.hVal_pos hG p.1.1 hmem.choose hmem.choose_spec _
        ((G.finite_minFacetHalfspaceCuts p.1.1 v.1).mem_toFinset.mp hF)
  let m₀ : ℝ := polytopeDist P (Φ x₀); let m₁ : ℝ := polytopeDist P (-Φ x₀)
  let C'₂ : ℝ := G.distDiffUpper L Φ x₀ + m₁ + m₀ / h_min
  have hC'₂_ge : G.distDiffUpper L Φ x₀ ≤ C'₂ := by
    dsimp only [C'₂]; linarith [polytopeDist_nonneg P (-Φ x₀),
      div_nonneg (polytopeDist_nonneg P (Φ x₀)) hh_min_pos.le]
  let inv := G.mkCanonicalInvariants L hG Φ x₀ C'₂
    ((G.distDiffUpper_nonneg L hG Φ hΦ x₀).trans hC'₂_ge) hC'₂_ge
  have hc2_bound : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet P σ) {Δ : Set (LatticeReal L)}
      (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) {F : Set (LatticeReal L)},
      F ∈ G.minFacetHalfspaceCuts L σ v.1 →
      G.distDiffUpper L Φ x₀ + m₁ + m₀ / inv.hVal σ hσ hΔ v F ≤ inv.c2Bound := by
    intro σ hσ Δ hΔ v F hF
    have hp : (σ, Δ) ∈ inv₀.facetSimplexFinset := inv₀.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
    let hmem := inv₀.mem_facetSimplexFinset_iff.mp hp
    let hΔ_s := (inv₀.rational_tri σ hmem.choose).isPolytopeTriangulation.isAffineSimplexOfDim
      hmem.choose_spec
    have hh_eq : inv.hVal σ hσ hΔ v F = inv₀.hVal σ hmem.choose hmem.choose_spec ⟨v.1,
        hΔ_s.extremePoints_finite.mem_toFinset.mp (hΔ_s.extremePoints_finite.mem_toFinset.mpr v.2)⟩
        F := by rw [inv.hVal_def, inv₀.hVal_def]; rfl
    have hmem_sc : inv.hVal σ hσ hΔ v F ∈ hscales := hh_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨⟨(σ, Δ), hp⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr
        ⟨⟨v.1, hΔ_s.extremePoints_finite.mem_toFinset.mpr v.2⟩, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨F, (G.finite_minFacetHalfspaceCuts σ v.1).mem_toFinset.mpr hF,
            rfl⟩⟩⟩)
    have hdiv : m₀ / inv.hVal σ hσ hΔ v F ≤ m₀ / h_min := div_le_div_of_nonneg_left
      (polytopeDist_nonneg P (Φ x₀)) hh_min_pos (Finset.inf'_le id hmem_sc)
    change G.distDiffUpper L Φ x₀ + m₁ + m₀ / inv.hVal σ hσ hΔ v F ≤ C'₂; dsimp only [C'₂]; linarith
  refine ⟨inv, inv.betaTotal_nonneg hG hΦ, fun σ hσ _ hΔ v ↦
    ⟨inv.cpx_pos σ hσ hΔ v, inv.betaVertex_nonneg hG hΦ σ hσ hΔ v⟩, ?_⟩
  intro σ hσ Δ hΔ Δ' hΔ' Δ'' hΔ'' hΔsub hΔ_simp hΔ''_Δ L_str L_bar S_bar V_Δ''
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let _ : Fintype (Δ''.extremePoints ℝ) :=
    (hΔ_simp.isPolytope.of_isFace hΔ''_Δ).extremePoints_finite.fintype
  have hext_sub' : Δ''.extremePoints ℝ ⊆ Δ'.extremePoints ℝ :=
    hΔ''.extremePoints_eq ▸ Set.inter_subset_left
  let gen := G.stratifiedSubmonoidGen L inv hG σ hσ hΔ Δ'' hΔ''_Δ
  have hM_eq := G.stratifiedSubmonoid_eq_gradedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ
  let emb (u : Δ''.extremePoints ℝ) : Δ.extremePoints ℝ :=
    ⟨u.1, mem_extremePoints_of_isFace hΔ''_Δ u.2⟩
  let liftB (b : Δ''.extremePoints ℝ → ℕ) (v : Δ.extremePoints ℝ) : ℕ :=
    if hv : v.1 ∈ Δ''.extremePoints ℝ then b ⟨v.1, hv⟩ else 0
  have hlift_vec (b : Δ''.extremePoints ℝ → ℕ) :
      ∑ u, b u • (gen u).2 = ∑ v : Δ.extremePoints ℝ, liftB b v • inv.cpxVec hG σ hσ hΔ v := by
    simp only [gen, G.stratifiedSubmonoidGen_def]
    exact sum_extremePoints_lift L hΔ''_Δ b (fun v k ↦ k • inv.cpxVec hG σ hσ hΔ v) fun _ ↦
      zero_smul _ _
  have hlift_wt (b : Δ''.extremePoints ℝ → ℕ) :
      ∑ u, b u * (gen u).1 = ∑ v : Δ.extremePoints ℝ, liftB b v * inv.cpx σ v.1 := by
    simp only [gen, G.stratifiedSubmonoidGen_def]
    exact sum_extremePoints_lift L hΔ''_Δ b (fun v k ↦ k * inv.cpx σ v.1) fun _ ↦ zero_mul _
  have hcoord_shift (b : Δ''.extremePoints ℝ → ℕ) (z : V) (v : Δ.extremePoints ℝ) :
      simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ ((∑ u, b u • (gen u).2) +ᵥ z)) =
        ((liftB b v * inv.cpx σ v.1 : ℕ) : ℝ) + simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ z) := by
    rw [hlift_vec b, hΦ, LatticeReal.vadd_def, map_add, map_sum, map_sum, Finset.sum_eq_single v]
    · rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        Nat.cast_mul, map_smul, smul_eq_mul, simplexCoord_self, mul_one]
    · intro u _ huv
      rw [map_nsmul, G.coeLattice_scaledCpxVec, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul,
        smul_eq_mul, simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ_simp huv.symm, mul_zero]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))
  have hS_deg : ∀ dy ∈ S_bar, (dy.1 : ℝ) ≤ inv.betaTotal + ∑ v ∈ V_Δ'', (inv.cpx σ v : ℝ) := by
    rintro ⟨d, y⟩ hmem; obtain ⟨rfl, hy_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hmem
    obtain ⟨hy_cone', hy_le, hy_gt_le⟩ :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy_bar
    obtain ⟨_, hy_zero⟩ := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
    have h1 := G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ y
    have htri : G.growthPolytopeDist L Φ x₀ y ≤ polytopeDist P (Φ y) + m₁ := by
      rw [G.growthPolytopeDist_def, sub_eq_add_neg]; exact polytopeDist_add_le hP h0 (Φ y) (-Φ x₀)
    have hc2_m1 : G.distDiffUpper L Φ x₀ + m₁ ≤ inv.c2Bound := by
      change G.distDiffUpper L Φ x₀ + m₁ ≤ C'₂; dsimp only [C'₂]
      linarith [div_nonneg (polytopeDist_nonneg P (Φ x₀)) hh_min_pos.le]
    let F' := (Finset.univ : Finset (Δ.extremePoints ℝ)).filter fun v ↦ v.1 ∈ Δ'.extremePoints ℝ
    let F'' := (Finset.univ : Finset (Δ.extremePoints ℝ)).filter fun v ↦ v.1 ∈ Δ''.extremePoints ℝ
    have hsum_V : ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ) = ∑ v ∈ V_Δ'', (inv.cpx σ v : ℝ) :=
      Finset.sum_bij (fun v _ ↦ v.1)
        (fun _ hv ↦ (hΔ_simp.isPolytope.of_isFace hΔ''_Δ).extremePoints_finite.mem_toFinset.mpr
          (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦
          let hw'' := (hΔ_simp.isPolytope.of_isFace hΔ''_Δ).extremePoints_finite.mem_toFinset.mp hw
          ⟨⟨w, mem_extremePoints_of_isFace hΔ''_Δ hw''⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw''⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hPdist : polytopeDist P (Φ y) ≤
        inv.betaFace σ hσ hΔ Δ' + ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ) := by
      rw [polytopeDist_eq_sum_simplexCoord P hP h0 hσ hΔsub hΔ_simp (coneOver_mono hΔ'.subset
        hy_cone'), inv.betaFace_eq_sum σ hσ hΔ Δ']
      have hsum_F' : ∑ v : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) =
          ∑ v ∈ F', simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) :=
        (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦
          hy_zero v fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)).symm
      have hcpx_sum : ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ) =
          ∑ v ∈ F', if v.1 ∈ Δ''.extremePoints ℝ then (inv.cpx σ v.1 : ℝ) else 0 := by
        rw [← sum_filter]; congr 1; ext v
        simp only [F', F'', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨hext_sub' h, h⟩, And.right⟩
      change _ ≤ ∑ v ∈ F', inv.betaVertex σ hσ hΔ v + ∑ v ∈ F'', (inv.cpx σ v.1 : ℝ)
      rw [hsum_F', hcpx_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun v hv ↦ ?_
      split_ifs with hv''
      · rw [← inv.betaPrimeVertex_def]; exact (hy_gt_le v hv'').2
      · rw [add_zero]; exact hy_le v ⟨(Finset.mem_filter.mp hv).2, hv''⟩
    rw [← hsum_V]; linarith [inv.c2Bound_add_betaFace_le_betaTotal_of_isFace hG hΦ σ hσ hΔ hΔ']
  have hS_fin : S_bar.Finite := by
    let R_max : ℝ := inv.betaTotal + ∑ v ∈ V_Δ'', (inv.cpx σ v : ℝ)
    refine ((G.finite_ball L x₀ ⌊R_max⌋₊).image fun y ↦ (G.dist x₀ y, y)).subset ?_
    rintro ⟨d, y⟩ hmem; obtain ⟨rfl, _⟩ := (G.mem_graphSurfaceCone_iff L).mp hmem
    exact ⟨y, (G.mem_ball_iff _ _ _).mpr ((hG.coe_dist x₀ y) ▸ Nat.cast_le.mpr (Nat.le_floor
      (hS_deg _ hmem))), rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, hS_fin, hS_deg⟩
  · rintro ⟨d, y⟩ hmem; obtain ⟨rfl, hy_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hmem
    obtain ⟨hy_cone, hy_le, hy_gt_le⟩ :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy_bar
    exact (G.mem_epigraphCone_iff_dist_le L hG).mpr ⟨le_rfl, (G.mem_coneStratum_iff L hG hσ hΔsub
      hΔ_simp _ Δ' Δ'').mpr ⟨hy_cone, hy_le, fun v hv ↦ (hy_gt_le v hv).1⟩⟩
  · rintro m hm ⟨d, y⟩ hdy; rw [hM_eq, mem_gradedSubmonoid_iff] at hm; obtain ⟨a, b, rfl⟩ := hm
    obtain ⟨hd_ge, hy_str⟩ := (G.mem_epigraphCone_iff_dist_le L hG).mp hdy
    obtain ⟨hy_cone', hy_le, hy_gt⟩ :=
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mp hy_str
    obtain ⟨hy_nn, hy_zero⟩ := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
    rw [gradedSubmonoidHom_apply, gradedVAdd_def, G.mem_epigraphCone_iff_dist_le L hG]
    refine ⟨?_, ?_⟩
    · change G.dist x₀ ((∑ u, b u • (gen u).2) +ᵥ y) ≤ (a + ∑ u, b u * (gen u).1) + d
      have hdist_sh : G.dist x₀ ((∑ u, b u • (gen u).2) +ᵥ y) =
          G.dist x₀ y + ∑ u, b u * (gen u).1 := by
        rw [hlift_vec b, hlift_wt b]
        exact G.dist_sum_nsmul_uncentered L hG hΦ inv hσ hΔ (fun v F hF ↦ hc2_bound σ hσ hΔ v hF)
          (coneOver_mono hΔ'.subset hy_cone') (liftB b) fun v hpos ↦
            hy_gt v (by by_contra hnot; simp [liftB, hnot] at hpos)
      omega
    · dsimp only; refine (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mpr
        ⟨(mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ_simp hΔ').mpr
          ⟨fun v hv ↦ by rw [hcoord_shift b y v]; exact add_nonneg (Nat.cast_nonneg _) (hy_nn v hv),
           fun v hv ↦ by
             rw [hcoord_shift b y v, hy_zero v hv,
               show liftB b v = 0 from dite_eq_right_iff.mpr fun h ↦ absurd (hext_sub' h) hv]
             simp⟩,
         fun v hv ↦ by
           rw [hcoord_shift b y v,
             show liftB b v = 0 from dite_eq_right_iff.mpr fun h ↦ absurd h hv.2]
           simpa using hy_le v hv,
         fun v hv ↦ by rw [hcoord_shift b y v]; exact
           lt_of_lt_of_le (hy_gt v hv) (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  · rintro ⟨d, y⟩ hdy; obtain ⟨hd_ge, hy_str⟩ := (G.mem_epigraphCone_iff_dist_le L hG).mp hdy
    obtain ⟨hy_cone', hy_le, hy_gt⟩ :=
      (G.mem_coneStratum_iff L hG hσ hΔsub hΔ_simp _ Δ' Δ'').mp hy_str
    obtain ⟨hy_nn, hy_zero⟩ := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ_simp hΔ').mp hy_cone'
    let b (u : Δ''.extremePoints ℝ) : ℕ := ⌈(simplexCoord P hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
      inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ)⌉₊
    let y' : V := (-∑ u, b u • (gen u).2) +ᵥ y
    have hy_back : (∑ u, b u • (gen u).2) +ᵥ y' = y := vadd_neg_vadd _ y
    have hcoord_y' (v : Δ.extremePoints ℝ) : simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y') =
        simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y) - ((liftB b v * inv.cpx σ v.1 : ℕ) : ℝ) := by
      have hc := hcoord_shift b y' v; rw [hy_back] at hc; linarith
    have hy'_gt_le (v : Δ.extremePoints ℝ) (hv : v.1 ∈ Δ''.extremePoints ℝ) :
        inv.betaVertex σ hσ hΔ v < simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y') ∧
          simplexCoord P hP h0 hσ hΔsub hΔ_simp v (Φ y') ≤ inv.betaPrimeVertex σ hσ hΔ v := by
      let u : Δ''.extremePoints ℝ := ⟨v.1, hv⟩; have hemb : emb u = v := Subtype.ext rfl
      have hcpx_pos : 0 < (inv.cpx σ v.1 : ℝ) := Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ v)
      rw [hcoord_y' v, show liftB b v = b u by simp [liftB, hv, u], Nat.cast_mul]; refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (b u) with hb0 | hb_pos
        · rw [hb0, Nat.cast_zero, zero_mul, sub_zero]; exact hy_gt v hv
        · have hlt_c : (b u : ℝ) < (simplexCoord P hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
              inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ) + 1 :=
            Nat.ceil_lt_add_one (Nat.ceil_pos.mp hb_pos).le
          rw [hemb] at hlt_c; have hlt := mul_lt_mul_of_pos_right hlt_c hcpx_pos
          rw [add_mul, div_mul_cancel₀ _ hcpx_pos.ne', one_mul, inv.betaPrimeVertex_def] at hlt
          linarith
      · have hceil := (div_le_iff₀ hcpx_pos).mp (Nat.le_ceil
          ((simplexCoord P hP h0 hσ hΔsub hΔ_simp (emb u) (Φ y) -
            inv.betaPrimeVertex σ hσ hΔ (emb u)) / (inv.cpx σ u.1 : ℝ)))
        rw [hemb] at hceil; linarith
    have hy'_cone' : Φ y' ∈ coneOver Δ' := (mem_coneOver_isFace_iff P hP h0 hσ hΔsub hΔ_simp
      hΔ').mpr ⟨fun v hv ↦ by
        by_cases hv'' : v.1 ∈ Δ''.extremePoints ℝ
        · exact (inv.betaVertex_nonneg hG hΦ σ hσ hΔ v).trans (hy'_gt_le v hv'').1.le
        · rw [hcoord_y' v, show liftB b v = 0 by simp [liftB, hv'']]; simpa using hy_nn v hv,
      fun v hv ↦ by
        rw [hcoord_y' v, hy_zero v hv,
          show liftB b v = 0 from dite_eq_right_iff.mpr fun h ↦ absurd (hext_sub' h) hv]
        simp⟩
    have hy'_bar : Φ y' ∈ L_bar := (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mpr
      ⟨hy'_cone', fun v hv ↦ by
        rw [hcoord_y' v, show liftB b v = 0 by simp [liftB, hv.2]]; simpa using hy_le v hv,
       fun v hv ↦ hy'_gt_le v hv⟩
    have hdist_eq : G.dist x₀ y = G.dist x₀ y' + ∑ u, b u * (gen u).1 := by
      rw [← hy_back, hlift_vec b, hlift_wt b]
      exact G.dist_sum_nsmul_uncentered L hG hΦ inv hσ hΔ (fun v F hF ↦ hc2_bound σ hσ hΔ v hF)
        (coneOver_mono hΔ'.subset hy'_cone') (liftB b) fun v hpos ↦
          (hy'_gt_le v (by by_contra hnot; simp [liftB, hnot] at hpos)).1
    let a : ℕ := d - G.dist x₀ y
    let m₀' : G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ'' hΔ''_Δ :=
      ⟨gradedSubmonoidHom gen (a, b), hM_eq ▸ (mem_gradedSubmonoid_iff gen _).mpr ⟨a, b, rfl⟩⟩
    let s₀ : S_bar := ⟨(G.dist x₀ y', y'), (G.mem_graphSurfaceCone_iff L).mpr ⟨rfl, hy'_bar⟩⟩
    refine ⟨(m₀', s₀),
      Prod.ext (by change (a + ∑ u, b u * (gen u).1) + G.dist x₀ y' = d; omega) hy_back, ?_⟩
    rintro ⟨⟨m₁', hm₁⟩, ⟨⟨d₁, y₁⟩, hs₁⟩⟩ hms₁
    obtain ⟨rfl, hy₁_bar⟩ := (G.mem_graphSurfaceCone_iff L).mp hs₁
    rw [hM_eq, mem_gradedSubmonoid_iff] at hm₁; obtain ⟨a₁, b₁, rfl⟩ := hm₁
    have hy₁_eq : (∑ u, b₁ u • (gen u).2) +ᵥ y₁ = y :=
      by simpa [gradedSubmonoidHom_apply, gradedVAdd_def] using congrArg Prod.snd hms₁
    have hd₁_eq : (a₁ + ∑ u, b₁ u * (gen u).1) + G.dist x₀ y₁ = d :=
      by simpa [gradedSubmonoidHom_apply, gradedVAdd_def] using congrArg Prod.fst hms₁
    obtain ⟨_, _, hy₁_gt_le⟩ :=
      (G.mem_coneFundDomain_iff L hG hσ hΔsub hΔ_simp _ _ Δ' Δ'').mp hy₁_bar
    have hb_eq : b₁ = b := by
      funext u; have hc₁ := hcoord_shift b₁ y₁ (emb u); have hc₀ := hcoord_shift b y' (emb u)
      rw [hy₁_eq, show liftB b₁ (emb u) = b₁ u by simp [liftB, emb, u.2], Nat.cast_mul] at hc₁
      rw [hy_back, show liftB b (emb u) = b u by simp [liftB, emb, u.2], Nat.cast_mul] at hc₀
      have hbd₁ := hy₁_gt_le (emb u) u.2; have hbd₀ := hy'_gt_le (emb u) u.2
      have hcpx_pos : 0 < (inv.cpx σ (emb u).1 : ℝ) :=
        Nat.cast_pos.mpr (inv.cpx_pos σ hσ hΔ (emb u))
      rw [inv.betaPrimeVertex_def] at hbd₁ hbd₀
      rcases lt_trichotomy (b₁ u) (b u) with hlt | h | hgt
      · have : (b₁ u : ℝ) + 1 ≤ (b u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [hc₁.symm.trans hc₀, hbd₁.2, hbd₀.1, hcpx_pos]
      · exact h
      · have : (b u : ℝ) + 1 ≤ (b₁ u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith [hc₁.symm.trans hc₀, hbd₁.1, hbd₀.2, hcpx_pos]
    subst hb_eq
    have hy₁_y' : y₁ = y' := by
      simpa only [neg_vadd_vadd] using
        congrArg ((-∑ u, b u • (gen u).2) +ᵥ ·) (hy₁_eq.trans hy_back.symm)
    subst hy₁_y'; have ha₁_eq : a₁ = a := by omega
    subst ha₁_eq; rfl
end UncenteredStratifiedEhrhart
end WeightedDirectedGraph
end Papers.arxiv_2310_19569
