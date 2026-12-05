module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, "Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties", arXiv:2306.00710 (v1),
https://arxiv.org/abs/2306.00710. Original paper copyright (c) 2023 Fabio V. Difonzo, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Papers.arxiv_2306_00710.Setting

import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability

/-!
# Analytical Properties of Generalized Barycentric Coordinate Set-Valued Maps

Formalizes Section 4 (`Analytical Properties of Λ(p) and Γ(p)`), the
continuity-equivalence bridge in Section 3 (line 311), and the reduced-map semidifferentiability
remark in Section 5 (line 407) of Fabio V. Difonzo, *Set-Valued Analysis of Generalized Barycentric
Coordinates and Their Geometric Properties* (`arXiv:2306.00710v1`).

## Main declarations

- **USC, LSC, selection & reduced continuity**: `isClosed_graph_gbcSet`,
  `isClosed_graph_gbcSet_on`, `isOuterSemicontinuousAt_gbcSet`, `isOuterSemicontinuousOn_gbcSet`,
  `isLocallyBoundedSetValuedOn_gbcSet`, `isUpperSemicontinuousSetValuedOn_gbcSet`,
  `eventually_gbcSet_subset_of_isOpen`, `exists_lipschitz_gbcSet`,
  `exists_tendsto_gbcSet_of_tendsto`, `isLowerSemicontinuousSetValuedOn_gbcSet`,
  `isContinuousSetValuedOn_gbcSet`, `minNormGbc`, `mem_gbcSet_minNormGbc`,
  `isFeasibleGbc_minNormGbc`, `isMinOn_sq_sum_minNormGbc`, `minNormGbc_of_notMem`,
  `eq_minNormGbc_iff`, `continuousOn_minNormGbc`, `exists_continuousOn_isFeasibleGbc`,
  `isUpperSemicontinuousSetValuedOn_reducedGbcSet_iff`,
  `isLowerSemicontinuousSetValuedOn_reducedGbcSet_iff`,
  `isContinuousSetValuedOn_reducedGbcSet_iff_gbcSet`,
  `isUpperSemicontinuousSetValuedOn_reducedGbcSet`, `isOuterSemicontinuousOn_reducedGbcSet`,
  `isLowerSemicontinuousSetValuedOn_reducedGbcSet`, `isContinuousSetValuedOn_reducedGbcSet`.
- **Semidifferentiability, Euclidean transfer & witnesses**: `kpDiffQuotient`,
  `IsKPSemidifferentiableAt`, `seqSetLimsup_kpDiffQuotient_subset_graphicalDeriv`,
  `IsKPSemidifferentiableAt.eq_graphicalDeriv`,
  `isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ`,
  `IsKPSemidifferentiableWithinAt`, `gbcTangentCone`, `graphicalDeriv_gbcSet_eq_gbcTangentCone`,
  `gbcTangentCone_nonempty_iff_mem_posTangentConeAt`, `kpDiffQuotient_gbcSet_eq_gbcTangentCone`,
  `isKPSemidifferentiableWithinAt_gbcSet`,
  `fderivWithin_mem_gbcTangentCone_of_hasFDerivWithinAt`,
  `tendsto_inv_mul_infDist_gbcSet_of_hasFDerivWithinAt`,
  `hasAubinPropertyAt_gbcSet_of_mem_interior`, `isKPSemidifferentiableAt_gbcSet_of_mem_interior`,
  `isSemidifferentiableAt_gbcSet_of_mem_interior`,
  `isSemidifferentiableAt_gbcSet_selection_of_differentiableAt`,
  `isSemidifferentiableAt_reducedGbcSet_of_mem_interior`,
  `isKPSemidifferentiableAt_reducedGbcSet_of_mem_interior`, `euclideanGbcSet`,
  `isUpperSemicontinuousSetValuedOn_euclideanGbcSet`,
  `isLowerSemicontinuousSetValuedOn_euclideanGbcSet`,
  `isContinuousSetValuedOn_euclideanGbcSet`,
  `isSemidifferentiableAt_euclideanGbcSet_of_mem_interior`,
  `isKPSemidifferentiableAt_euclideanGbcSet_of_mem_interior`,
  `contDiff_unitSquareBilinearCoords`, `differentiable_unitSquareBilinearCoords`,
  `zero_mem_vertexPolytope_unitSquareMatrix`, `not_isKPSemidifferentiableAt_unitSquare_zero`,
  `not_isSemidifferentiableAt_unitSquare_zero`, `disproof_thm_semidiff_ambient_boundary`,
  `isKPSemidifferentiableWithinAt_unitSquare_zero`, `unitSquare_interior_semidiff_witness`,
  `unitSquare_interior_reduced_semidiff_witness` (in `Papers.arxiv_2306_00710`).

## Source correspondence & errata

Source: `setValuedAnalysisBC_3.tex` (`arXiv:2306.00710v1`,
Section 3 line 311, Section 4 lines 313–399, and Section 5 line 407).

- Proposition 4.1: `isClosed_graph_gbcSet`, `isClosed_graph_gbcSet_on`,
  `isOuterSemicontinuousOn_gbcSet`, `isUpperSemicontinuousSetValuedOn_gbcSet`,
  `eventually_gbcSet_subset_of_isOpen`.
- Proposition 4.2: `exists_lipschitz_gbcSet`,
  `exists_tendsto_gbcSet_of_tendsto`, `isLowerSemicontinuousSetValuedOn_gbcSet` (replaces the
  paper's full-column-rank claim on $V \in \mathbb{R}^{d \times n}$ when $n > d$ with Hoffman's
  polyhedral Lipschitz bound).
- Section 3 line 311 & Corollary 4.3: `isContinuousSetValuedOn_gbcSet`, `minNormGbc`,
  `continuousOn_minNormGbc`, `isUpperSemicontinuousSetValuedOn_reducedGbcSet_iff`,
  `isLowerSemicontinuousSetValuedOn_reducedGbcSet_iff`,
  `isContinuousSetValuedOn_reducedGbcSet_iff_gbcSet`, `isContinuousSetValuedOn_reducedGbcSet`.
- Definition 4.4, Theorem 4.5 & Section 5 line 407: `kpDiffQuotient`,
  `IsKPSemidifferentiableAt`, `IsKPSemidifferentiableWithinAt`,
  `graphicalDeriv_gbcSet_eq_gbcTangentCone`, `isKPSemidifferentiableWithinAt_gbcSet` (on $P$),
  `isSemidifferentiableAt_gbcSet_of_mem_interior`,
  `isSemidifferentiableAt_gbcSet_selection_of_differentiableAt`,
  `isSemidifferentiableAt_reducedGbcSet_of_mem_interior`,
  `isKPSemidifferentiableAt_reducedGbcSet_of_mem_interior` (ambient semidifferentiability on
  $\mathrm{int}(P)$; refuted at $\partial P$ in `disproof_thm_semidiff_ambient_boundary`).
-/

public section

open Filter Function Matrix Metric Set
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2306_00710

open Convex

/-! ### 1. Closed graph and upper semicontinuity of `Λ` (Proposition 4.1) -/

section UpperSemicontinuity
variable {d n : ℕ}

/-- The graph `SetValuedMap.graph (gbcSet V)` is closed in `(Fin d → ℝ) × (Fin n → ℝ)`. -/
theorem isClosed_graph_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    IsClosed (SetValuedMap.graph (gbcSet V)) := by
  have heq : SetValuedMap.graph (gbcSet V) =
      {q : (Fin d → ℝ) × (Fin n → ℝ) | (gbcMatrix V).mulVecLin q.2 = gbcRhs q.1} ∩
        (Prod.snd ⁻¹' Set.Ici (0 : Fin n → ℝ)) := by
    ext ⟨p, w⟩
    rw [SetValuedMap.mem_graph_iff, mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix]
    rfl
  have hcont_rhs : Continuous (fun q : (Fin d → ℝ) × (Fin n → ℝ) ↦ gbcRhs q.1) :=
    continuous_pi fun r ↦ match r with
      | Sum.inl k => (continuous_apply k).comp continuous_fst |>.congr fun q ↦
          (gbcRhs_inl q.1 k).symm
      | Sum.inr u => continuous_const.congr fun q ↦ (gbcRhs_inr q.1 u).symm
  rw [heq]
  exact (isClosed_eq ((gbcMatrix V).mulVecLin.continuous_of_finiteDimensional.comp continuous_snd)
    hcont_rhs).inter (isClosed_Ici.preimage continuous_snd)

/-- The domain-restricted graph `{(p, w) | p ∈ vertexPolytope V ∧ w ∈ gbcSet V p}` is closed. -/
theorem isClosed_graph_gbcSet_on (V : Matrix (Fin d) (Fin n) ℝ) :
    IsClosed {q : (Fin d → ℝ) × (Fin n → ℝ) | q.1 ∈ vertexPolytope V ∧ q.2 ∈ gbcSet V q.1} := by
  have heq : {q : (Fin d → ℝ) × (Fin n → ℝ) | q.1 ∈ vertexPolytope V ∧ q.2 ∈ gbcSet V q.1} =
      SetValuedMap.graph (gbcSet V) := by
    ext ⟨p, w⟩; rw [Set.mem_ofPred_eq, SetValuedMap.mem_graph_iff, mem_gbcSet_iff]
    exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hw.mem_vertexPolytope, hw⟩⟩
  rw [heq]; exact isClosed_graph_gbcSet V

/-- At every point `p : Fin d → ℝ`, `gbcSet V` is sequentially outer semicontinuous. -/
theorem isOuterSemicontinuousAt_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    Dynamics.IsOuterSemicontinuousAt (gbcSet V) p :=
  Dynamics.isOuterSemicontinuousAt_iff.mpr fun _ _ _ hps hmem hws ↦
    SetValuedMap.mem_graph_iff.mp ((isClosed_graph_gbcSet V).mem_of_tendsto (hps.prodMk_nhds hws)
      (Eventually.of_forall fun k ↦ SetValuedMap.mem_graph_iff.mpr (hmem k)))

/-- `gbcSet V` is outer semicontinuous on `vertexPolytope V`. -/
theorem isOuterSemicontinuousOn_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsOuterSemicontinuousOn (gbcSet V) (vertexPolytope V) :=
  Dynamics.isOuterSemicontinuousOn_of_isClosed_graph (isClosed_graph_gbcSet_on V)

/-- `gbcSet V` is locally bounded on `vertexPolytope V`. -/
theorem isLocallyBoundedSetValuedOn_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsLocallyBoundedSetValuedOn (gbcSet V) (vertexPolytope V) :=
  Dynamics.isLocallyBoundedSetValuedOn_iff.mpr fun _ _ ↦
    Dynamics.isLocallyBoundedSetValuedWithinAt_iff.mpr ⟨Set.univ, Filter.univ_mem,
      (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).isBounded.subset
        (Set.iUnion₂_subset fun q _ ↦ gbcSet_subset_unitCube V q)⟩

/-- `gbcSet V` is upper semicontinuous on `vertexPolytope V`. -/
theorem isUpperSemicontinuousSetValuedOn_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (gbcSet V) (vertexPolytope V) :=
  Dynamics.isUpperSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
    (isOuterSemicontinuousOn_gbcSet V p hp).isUpperSemicontinuousSetValuedWithinAt
      (isLocallyBoundedSetValuedOn_gbcSet V p hp)

/-- Open-superset upper semicontinuity of `gbcSet V` on `vertexPolytope V`. -/
theorem eventually_gbcSet_subset_of_isOpen {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hsub : gbcSet V p ⊆ U) :
    ∀ᶠ q in 𝓝[vertexPolytope V] p, gbcSet V q ⊆ U := by
  obtain ⟨ν, hν, hthick⟩ := (isCompact_gbcSet V p).exists_thickening_subset_open hU hsub
  obtain ⟨δ, hδ, hM⟩ := Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mp
    (isUpperSemicontinuousSetValuedOn_gbcSet V p hp) ν hν
  exact eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun q hdist hq ↦ (hM q hq hdist).trans hthick⟩)
end UpperSemicontinuity

/-! ### 2. Global Hoffman Lipschitz bound and lower semicontinuity of `Λ` (Proposition 4.2) -/

section LowerSemicontinuity
variable {d n : ℕ}

private abbrev GbcConstraintIdx (d n : ℕ) : Type := (Fin d ⊕ Unit) ⊕ ((Fin d ⊕ Unit) ⊕ Fin n)

private def gbcHalfspaceMatrix (V : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (GbcConstraintIdx d n) (Fin n) ℝ := Matrix.of fun row j ↦ match row with
  | Sum.inl r => gbcMatrix V r j | Sum.inr (Sum.inl r) => -gbcMatrix V r j
  | Sum.inr (Sum.inr i) => if i = j then -1 else 0

private def gbcHalfspaceRhs (p : Fin d → ℝ) : GbcConstraintIdx d n → ℝ := fun row ↦ match row with
  | Sum.inl r => gbcRhs p r | Sum.inr (Sum.inl r) => -gbcRhs p r | Sum.inr (Sum.inr _) => 0

private lemma halfspacePolyhedron_gbcHalfspaceMatrix_eq (V : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin d → ℝ) :
    (gbcHalfspaceMatrix V).halfspacePolyhedron (gbcHalfspaceRhs (n := n) p) = gbcSet V p := by
  ext w
  have hpos (r) : (gbcHalfspaceMatrix V *ᵥ w) (Sum.inl r) = (gbcMatrix V *ᵥ w) r := by
    simp [gbcHalfspaceMatrix, Matrix.mulVec, dotProduct]
  have hneg (r) : (gbcHalfspaceMatrix V *ᵥ w) (Sum.inr (Sum.inl r)) = -((gbcMatrix V *ᵥ w) r) := by
    simp [gbcHalfspaceMatrix, Matrix.mulVec, dotProduct]
  have hidx (i) : (gbcHalfspaceMatrix V *ᵥ w) (Sum.inr (Sum.inr i)) = -w i := by
    simp [gbcHalfspaceMatrix, Matrix.mulVec, dotProduct]
  rw [Matrix.mem_halfspacePolyhedron_iff, mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix]
  refine ⟨fun h ↦ ⟨funext fun r ↦ ?_, fun i ↦ ?_⟩, fun ⟨heq, hnonneg⟩ row ↦ ?_⟩
  · have hle := h (Sum.inl r); have hge := h (Sum.inr (Sum.inl r))
    rw [hpos, gbcHalfspaceRhs] at hle; rw [hneg, gbcHalfspaceRhs] at hge; linarith
  · have hi := h (Sum.inr (Sum.inr i)); rw [hidx, gbcHalfspaceRhs] at hi; change 0 ≤ w i; linarith
  · match row with
    | Sum.inl r => rw [hpos, heq, gbcHalfspaceRhs]
    | Sum.inr (Sum.inl r) => rw [hneg, heq, gbcHalfspaceRhs]
    | Sum.inr (Sum.inr i) => have hi : 0 ≤ w i := hnonneg i; rw [hidx, gbcHalfspaceRhs]; linarith

private lemma norm_gbcHalfspaceRhs_sub_le (p q : Fin d → ℝ) :
    ‖gbcHalfspaceRhs (n := n) p - gbcHalfspaceRhs (n := n) q‖ ≤ ‖p - q‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (p - q))]; intro row
  match row with
  | Sum.inl (Sum.inl k) => simpa [gbcHalfspaceRhs] using norm_le_pi_norm (p - q) k
  | Sum.inl (Sum.inr _) | Sum.inr (Sum.inl (Sum.inr _)) | Sum.inr (Sum.inr _) =>
    simp [gbcHalfspaceRhs]
  | Sum.inr (Sum.inl (Sum.inl k)) =>
    rw [Pi.sub_apply, gbcHalfspaceRhs, gbcHalfspaceRhs, gbcRhs_inl, gbcRhs_inl, Real.norm_eq_abs,
      show -p k - -q k = -(p k - q k) by ring, abs_neg]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) k

/-- Global Hoffman Lipschitz stability of `gbcSet V` on `vertexPolytope V`. -/
theorem exists_lipschitz_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    ∃ L > 0, ∀ p ∈ vertexPolytope V, ∀ q ∈ vertexPolytope V, ∀ w ∈ gbcSet V p,
      ∃ u ∈ gbcSet V q, dist u w ≤ L * dist q p := by
  obtain ⟨L, hL_pos, hHoff⟩ :=
    PaperLib.Optimization.exists_uniform_hoffman_dist_rhs (gbcHalfspaceMatrix V)
  refine ⟨L, hL_pos, fun p _ q hq w hw ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hHoff ((halfspacePolyhedron_gbcHalfspaceMatrix_eq V q).symm ▸
    (mem_vertexPolytope_iff_gbcSet_nonempty V q).mp hq) w
    ((halfspacePolyhedron_gbcHalfspaceMatrix_eq V p).symm ▸ hw)
  rw [halfspacePolyhedron_gbcHalfspaceMatrix_eq] at hu
  exact ⟨u, hu, (dist_comm u w).trans_le (hdist.trans
    ((mul_le_mul_of_nonneg_left (norm_gbcHalfspaceRhs_sub_le p q) hL_pos.le).trans_eq
      (by rw [dist_comm q p, dist_eq_norm])))⟩

/-- Sequential lower-semicontinuity recovery for `gbcSet V` along sequences in `vertexPolytope V`.
-/
theorem exists_tendsto_gbcSet_of_tendsto {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) {ps : ℕ → Fin d → ℝ} (hps : ∀ k, ps k ∈ vertexPolytope V)
    (hlim : Tendsto ps atTop (𝓝 p)) {w : Fin n → ℝ} (hw : w ∈ gbcSet V p) :
    ∃ ws : ℕ → Fin n → ℝ, (∀ k, ws k ∈ gbcSet V (ps k)) ∧ Tendsto ws atTop (𝓝 w) := by
  obtain ⟨L, _, hLip⟩ := exists_lipschitz_gbcSet V
  choose ws hws_mem hws_dist using fun k ↦ hLip p hp (ps k) (hps k) w hw
  have hzero : Tendsto (fun k ↦ L * dist (ps k) p) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hlim)
  exact ⟨ws, hws_mem, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) hws_dist hzero)⟩

/-- `gbcSet V` is lower semicontinuous on `vertexPolytope V`. -/
theorem isLowerSemicontinuousSetValuedOn_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (gbcSet V) (vertexPolytope V) := by
  obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_gbcSet V
  refine Dynamics.isLowerSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
    Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mpr fun w hw ε hε ↦
      ⟨ε / L, div_pos hε hL_pos, fun q hq hdist ↦ ?_⟩
  obtain ⟨u, hu, hdu⟩ := hLip p hp q hq w hw
  exact ⟨u, hu, hdu.trans_lt ((mul_lt_mul_of_pos_left hdist hL_pos).trans_eq
    (mul_div_cancel₀ ε hL_pos.ne'))⟩
end LowerSemicontinuity

/-! ### 3. Continuity of `Λ`, continuous selection, and continuity of `Γ` (Corollary 4.3) -/

section ContinuityAndSelection
variable {d n m : ℕ}

/-- `gbcSet V` is continuous on `vertexPolytope V`. -/
theorem isContinuousSetValuedOn_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsContinuousSetValuedOn (gbcSet V) (vertexPolytope V) :=
  Dynamics.isContinuousSetValuedOn_iff_and.mpr
    ⟨isUpperSemicontinuousSetValuedOn_gbcSet V, isLowerSemicontinuousSetValuedOn_gbcSet V⟩

/-- Canonical minimum-Euclidean-norm generalized barycentric coordinate map (`0` outside `P`). -/
noncomputable def minNormGbc (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) : Fin n → ℝ :=
  @dite _ (p ∈ vertexPolytope V) (Classical.propDecidable _)
    (fun hp ↦ ((isCompact_gbcSet V p).exists_isMinOn
      ((mem_vertexPolytope_iff_gbcSet_nonempty V p).mp hp)
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2).continuousOn).choose)
    (fun _ ↦ 0)
theorem minNormGbc_def (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    minNormGbc V p = @dite _ (p ∈ vertexPolytope V) (Classical.propDecidable _)
      (fun hp ↦ ((isCompact_gbcSet V p).exists_isMinOn
        ((mem_vertexPolytope_iff_gbcSet_nonempty V p).mp hp)
        (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).pow 2).continuousOn).choose) (fun _ ↦ 0) := by rfl

/-- When `p ∈ vertexPolytope V`, `minNormGbc V p` belongs to `gbcSet V p`. -/
theorem mem_gbcSet_minNormGbc {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) : minNormGbc V p ∈ gbcSet V p := by
  rw [minNormGbc_def]; split_ifs
  exact ((isCompact_gbcSet V p).exists_isMinOn ((mem_vertexPolytope_iff_gbcSet_nonempty V p).mp hp)
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).pow 2).continuousOn).choose_spec.1

/-- When `p ∈ vertexPolytope V`, `minNormGbc V p` is feasible for `p`. -/
theorem isFeasibleGbc_minNormGbc {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) : IsFeasibleGbc V p (minNormGbc V p) :=
  mem_gbcSet_iff.mp (mem_gbcSet_minNormGbc hp)

/-- When `p ∈ vertexPolytope V`, `minNormGbc V p` minimizes `∑ i, (u i) ^ 2` on `gbcSet V p`. -/
theorem isMinOn_sq_sum_minNormGbc {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) :
    IsMinOn (fun u : Fin n → ℝ ↦ ∑ i, (u i) ^ 2) (gbcSet V p) (minNormGbc V p) := by
  rw [minNormGbc_def]; split_ifs
  exact ((isCompact_gbcSet V p).exists_isMinOn ((mem_vertexPolytope_iff_gbcSet_nonempty V p).mp hp)
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).pow 2).continuousOn).choose_spec.2

/-- Outside `vertexPolytope V`, `minNormGbc V p` takes the value `0`. -/
theorem minNormGbc_of_notMem {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∉ vertexPolytope V) : minNormGbc V p = 0 := by rw [minNormGbc_def]; split_ifs; rfl

private lemma sum_sq_sub_le_two_mul_of_isMinOn {S : Set (Fin n → ℝ)} (hconv : Convex ℝ S)
    {w₀ v : Fin n → ℝ} (hw₀ : w₀ ∈ S) (hmin : IsMinOn (fun u : Fin n → ℝ ↦ ∑ i, (u i) ^ 2) S w₀)
    (hv : v ∈ S) : ∑ i, (v i - w₀ i) ^ 2 ≤ 2 * (∑ i, (v i) ^ 2 - ∑ i, (w₀ i) ^ 2) := by
  let m : Fin n → ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • v
  have hle : ∑ i, (w₀ i) ^ 2 ≤ ∑ i, (m i) ^ 2 :=
    hmin (hconv hw₀ hv (by norm_num) (by norm_num) (by norm_num))
  have hid : ∑ i, (v i - w₀ i) ^ 2 + 4 * ∑ i, (m i) ^ 2 =
      2 * ∑ i, (w₀ i) ^ 2 + 2 * ∑ i, (v i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (by
      simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  linarith

/-- Uniqueness characterization of `minNormGbc V p` on `vertexPolytope V`. -/
theorem eq_minNormGbc_iff {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) {w : Fin n → ℝ} :
    w = minNormGbc V p ↔
      w ∈ gbcSet V p ∧ IsMinOn (fun u : Fin n → ℝ ↦ ∑ i, (u i) ^ 2) (gbcSet V p) w := by
  refine ⟨fun h ↦ h ▸ ⟨mem_gbcSet_minNormGbc hp, isMinOn_sq_sum_minNormGbc hp⟩,
    fun ⟨hw_mem, hw_min⟩ ↦ ?_⟩
  have h₁ : ∑ i, (minNormGbc V p i) ^ 2 ≤ ∑ i, (w i) ^ 2 := isMinOn_sq_sum_minNormGbc hp hw_mem
  have h₂ : ∑ i, (w i) ^ 2 ≤ ∑ i, (minNormGbc V p i) ^ 2 := hw_min (mem_gbcSet_minNormGbc hp)
  have hbound := sum_sq_sub_le_two_mul_of_isMinOn (convex_gbcSet V p)
    (mem_gbcSet_minNormGbc hp) (isMinOn_sq_sum_minNormGbc hp) hw_mem
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (le_antisymm (by linarith : ∑ i, (w i - minNormGbc V p i) ^ 2 ≤ 0)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))

/-- `minNormGbc V` is continuous on `vertexPolytope V`. -/
theorem continuousOn_minNormGbc (V : Matrix (Fin d) (Fin n) ℝ) :
    ContinuousOn (minNormGbc V) (vertexPolytope V) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun qs q hlim ↦ ?_
  have hqs_mem : ∀ k, (qs k : Fin d → ℝ) ∈ vertexPolytope V := fun k ↦ (qs k).2
  have hq_mem : (q : Fin d → ℝ) ∈ vertexPolytope V := q.2
  have hqs_lim := continuous_subtype_val.continuousAt.tendsto.comp hlim
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  obtain ⟨φ, hφ, hφ_ge⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
  obtain ⟨wStar, -, ψ, hψ, hwStar_lim⟩ :=
    (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).isSeqCompact
      (fun k ↦ gbcSet_subset_unitCube V _ (mem_gbcSet_minNormGbc (hqs_mem (φ k))))
  have hsub := (hφ.comp hψ).tendsto_atTop
  have hwStar_mem := isOuterSemicontinuousOn_gbcSet V q hq_mem (fun k ↦ hqs_mem (φ (ψ k)))
    (hqs_lim.comp hsub) (fun k ↦ mem_gbcSet_minNormGbc (hqs_mem (φ (ψ k)))) hwStar_lim
  let f : (Fin n → ℝ) → ℝ := fun u ↦ ∑ i, (u i) ^ 2
  have hf_cont : Continuous f :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
  have hwStar_min : IsMinOn f (gbcSet V q) wStar := fun u hu ↦ by
    obtain ⟨us, hus_mem, hus_lim⟩ := exists_tendsto_gbcSet_of_tendsto hq_mem hqs_mem hqs_lim hu
    exact le_of_tendsto_of_tendsto ((hf_cont.tendsto wStar).comp hwStar_lim)
      ((hf_cont.tendsto u).comp (hus_lim.comp hsub)) (Eventually.of_forall fun k ↦
        isMinOn_sq_sum_minNormGbc (hqs_mem (φ (ψ k))) (hus_mem (φ (ψ k))))
  rw [(eq_minNormGbc_iff hq_mem).mpr ⟨hwStar_mem, hwStar_min⟩] at hwStar_lim
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hwStar_lim ε hε
  exact not_lt_of_ge (hφ_ge (ψ K)) (hK K le_rfl)

/-- Every `V` admits a feasible coordinate map `τ` continuous on `vertexPolytope V`. -/
theorem exists_continuousOn_isFeasibleGbc (V : Matrix (Fin d) (Fin n) ℝ) :
    ∃ τ : (Fin d → ℝ) → (Fin n → ℝ),
      ContinuousOn τ (vertexPolytope V) ∧ ∀ p ∈ vertexPolytope V, IsFeasibleGbc V p (τ p) :=
  ⟨minNormGbc V, continuousOn_minNormGbc V, fun _ hp ↦ isFeasibleGbc_minNormGbc hp⟩

private lemma exists_norm_le_mul_norm_mulVec_of_injective {N : Matrix (Fin n) (Fin m) ℝ}
    (hinj : Function.Injective N.mulVecLin) : ∃ C > 0, ∀ c : Fin m → ℝ, ‖c‖ ≤ C * ‖N *ᵥ c‖ := by
  by_cases hm : 0 < m
  · have he₀_mem : (fun _ : Fin m ↦ (1 : ℝ)) ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; simp
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn ⟨_, he₀_mem⟩
        (continuous_norm.comp N.mulVecLin.continuous_of_finiteDimensional).continuousOn
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_self] at hc₀_mem; norm_num at hc₀_mem
    have hpos : 0 < ‖N *ᵥ c₀‖ := norm_pos_iff.mpr fun h0 ↦
      hc₀_ne (hinj (by simpa [Matrix.mulVecLin_apply] using h0))
    refine ⟨(‖N *ᵥ c₀‖)⁻¹, inv_pos.mpr hpos, fun c ↦ ?_⟩
    by_cases hc : c = 0
    · simp [hc]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hunit : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hcn.le), inv_mul_cancel₀ hcn.ne']
      have hmin : ‖N *ᵥ c₀‖ ≤ ‖N *ᵥ (‖c‖⁻¹ • c)‖ := hc₀_min hunit
      rw [Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcn.le)] at hmin
      have hmul : ‖N *ᵥ c₀‖ * ‖c‖ ≤ ‖N *ᵥ c‖ := by
        have h := mul_le_mul_of_nonneg_right hmin hcn.le
        rwa [mul_comm (‖c‖⁻¹), mul_assoc, inv_mul_cancel₀ hcn.ne', mul_one] at h
      exact (inv_mul_cancel_left₀ hpos.ne' ‖c‖).symm.trans_le
        (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le))
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
    exact ⟨1, zero_lt_one, fun c ↦ by simp [Subsingleton.elim c 0]⟩

private lemma dist_affineParam_lt {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)}
    {C r : ℝ} (hC_pos : 0 < C) (hC : ∀ c : Fin m → ℝ, ‖c‖ ≤ C * ‖N *ᵥ c‖) {p q : Fin d → ℝ}
    {cp cq : Fin m → ℝ} (hd_w : dist (τ q + N *ᵥ cq) (τ p + N *ᵥ cp) < r / (2 * C))
    (hd_τ : dist (τ q) (τ p) < r / (2 * C)) : dist cq cp < r := by
  have hN_lt : ‖N *ᵥ (cq - cp)‖ < r / C := by
    calc ‖N *ᵥ (cq - cp)‖ = ‖((τ q + N *ᵥ cq) - (τ p + N *ᵥ cp)) - (τ q - τ p)‖ := by
          rw [Matrix.mulVec_sub, show ((τ q + N *ᵥ cq) - (τ p + N *ᵥ cp)) - (τ q - τ p) =
            N *ᵥ cq - N *ᵥ cp by abel]
      _ ≤ ‖(τ q + N *ᵥ cq) - (τ p + N *ᵥ cp)‖ + ‖τ q - τ p‖ := norm_sub_le _ _
      _ = dist (τ q + N *ᵥ cq) (τ p + N *ᵥ cp) + dist (τ q) (τ p) := by
          rw [dist_eq_norm, dist_eq_norm]
      _ < r / (2 * C) + r / (2 * C) := add_lt_add hd_w hd_τ
      _ = r / C := by field_simp [hC_pos.ne']; ring
  exact (dist_eq_norm cq cp).trans_lt ((hC (cq - cp)).trans_lt
    ((mul_lt_mul_of_pos_left hN_lt hC_pos).trans_eq (mul_div_cancel₀ r hC_pos.ne')))

private lemma dist_affineImage_lt {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)}
    {K r : ℝ} (hK_pos : 0 < K) (hK : ∀ c : Fin m → ℝ, ‖N *ᵥ c‖ ≤ K * ‖c‖) {p q : Fin d → ℝ}
    {cp cq : Fin m → ℝ} (hd_c : dist cq cp < r / (2 * K)) (hd_τ : dist (τ q) (τ p) < r / 2) :
    dist (τ q + N *ᵥ cq) (τ p + N *ᵥ cp) < r := by
  have hN_lt : ‖N *ᵥ (cq - cp)‖ < r / 2 := (hK (cq - cp)).trans_lt (by
    rw [← dist_eq_norm]; exact (mul_lt_mul_of_pos_left hd_c hK_pos).trans_eq
      (by field_simp [hK_pos.ne']))
  calc dist (τ q + N *ᵥ cq) (τ p + N *ᵥ cp) = ‖(τ q - τ p) + N *ᵥ (cq - cp)‖ := by
        rw [dist_eq_norm, Matrix.mulVec_sub, show (τ q + N *ᵥ cq) - (τ p + N *ᵥ cp) =
          (τ q - τ p) + (N *ᵥ cq - N *ᵥ cp) by abel]
    _ ≤ ‖τ q - τ p‖ + ‖N *ᵥ (cq - cp)‖ := norm_add_le _ _
    _ = dist (τ q) (τ p) + ‖N *ᵥ (cq - cp)‖ := by rw [dist_eq_norm]
    _ < r / 2 + r / 2 := add_lt_add hd_τ hN_lt
    _ = r := by ring

private lemma exists_norm_mulVec_le (N : Matrix (Fin n) (Fin m) ℝ) :
    ∃ K > 0, ∀ c : Fin m → ℝ, ‖N *ᵥ c‖ ≤ K * ‖c‖ := by
  let fN : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := N.mulVecLin.toContinuousLinearMap
  exact ⟨‖fN‖ + 1, by positivity, fun c ↦
    (fN.le_opNorm c).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg c))⟩

private lemma exists_min_ball_of_continuousWithinAt {τ : (Fin d → ℝ) → (Fin n → ℝ)}
    {S : Set (Fin d → ℝ)} (hτ_cont : ContinuousOn τ S) {p : Fin d → ℝ} (hp : p ∈ S)
    {δ₁ r : ℝ} (hδ₁ : 0 < δ₁) (hr : 0 < r) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∀ q ∈ S, dist q p < δ → dist (τ q) (τ p) < r := by
  obtain ⟨δ₂, hδ₂, hτ⟩ := Metric.continuousWithinAt_iff.mp (hτ_cont p hp) r hr
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _,
    fun q hq hd ↦ hτ hq (hd.trans_le (min_le_right _ _))⟩

section ReducedContinuity
variable {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
  {τ : (Fin d → ℝ) → (Fin n → ℝ)}

/-- Under full nullspace rank and continuous feasible `τ` on `S ⊆ vertexPolytope V`, upper
semicontinuity of `reducedGbcSet N τ` on `S` is equivalent to upper semicontinuity of `gbcSet V`
on `S`. -/
theorem isUpperSemicontinuousSetValuedOn_reducedGbcSet_iff {S : Set (Fin d → ℝ)}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hS : S ⊆ vertexPolytope V) (hτ_feas : ∀ p ∈ S, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ S) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (reducedGbcSet N τ) S ↔
      Dynamics.IsUpperSemicontinuousSetValuedOn (gbcSet V) S := by
  have hsub : ∀ p ∈ S, affineGbcSet N τ p = gbcSet V p := fun p hp ↦
    have _ := hS hp; affineGbcSet_eq_gbcSet hN (hτ_feas p hp)
  refine ⟨fun husc ↦ ?_, fun husc ↦ ?_⟩
  · obtain ⟨K, hK_pos, hK⟩ := exists_norm_mulVec_le N
    refine Dynamics.isUpperSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
      Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mpr fun ν hν ↦ ?_
    obtain ⟨δ₁, hδ₁, hM⟩ := Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mp
      (husc p hp) (ν / (2 * K)) (div_pos hν (by positivity))
    obtain ⟨δ, hδ, hδ_le, hτ⟩ := exists_min_ball_of_continuousWithinAt hτ_cont hp hδ₁ (half_pos hν)
    refine ⟨δ, hδ, fun q hq hdist wq hwq ↦ ?_⟩
    rcases mem_affineGbcSet_iff.mp ((hsub q hq).symm ▸ hwq) with ⟨cq, hcq, rfl⟩
    obtain ⟨cp, hcp, hd_c⟩ := Metric.mem_thickening_iff.mp (hM q hq (hdist.trans_le hδ_le) hcq)
    exact Metric.mem_thickening_iff.mpr ⟨τ p + N *ᵥ cp,
      (hsub p hp) ▸ mem_affineGbcSet_iff.mpr ⟨cp, hcp, rfl⟩,
      dist_affineImage_lt hK_pos hK hd_c (hτ q hq hdist)⟩
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_norm_le_mul_norm_mulVec_of_injective (injective_mulVecLin_of_range_eq_ker hker hN)
    refine Dynamics.isUpperSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
      Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mpr fun ν hν ↦ ?_
    have hε : 0 < ν / (2 * C) := div_pos hν (by positivity)
    obtain ⟨δ₁, hδ₁, hM⟩ :=
      Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff.mp (husc p hp) (ν / (2 * C)) hε
    obtain ⟨δ, hδ, hδ_le, hτ⟩ := exists_min_ball_of_continuousWithinAt hτ_cont hp hδ₁ hε
    refine ⟨δ, hδ, fun q hq hdist cq hcq ↦ ?_⟩
    obtain ⟨wp, hwp, hd_w⟩ := Metric.mem_thickening_iff.mp
      (hM q hq (hdist.trans_le hδ_le) ((hsub q hq) ▸ mem_affineGbcSet_iff.mpr ⟨cq, hcq, rfl⟩))
    rcases mem_affineGbcSet_iff.mp ((hsub p hp).symm ▸ hwp) with ⟨cp, hcp, rfl⟩
    exact Metric.mem_thickening_iff.mpr ⟨cp, hcp,
      dist_affineParam_lt hC_pos hC hd_w (hτ q hq hdist)⟩

/-- Under full nullspace rank and continuous feasible `τ` on `S ⊆ vertexPolytope V`, lower
semicontinuity of `reducedGbcSet N τ` on `S` is equivalent to lower semicontinuity of `gbcSet V`
on `S`. -/
theorem isLowerSemicontinuousSetValuedOn_reducedGbcSet_iff {S : Set (Fin d → ℝ)}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hS : S ⊆ vertexPolytope V) (hτ_feas : ∀ p ∈ S, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ S) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (reducedGbcSet N τ) S ↔
      Dynamics.IsLowerSemicontinuousSetValuedOn (gbcSet V) S := by
  have hsub : ∀ p ∈ S, affineGbcSet N τ p = gbcSet V p := fun p hp ↦
    have _ := hS hp; affineGbcSet_eq_gbcSet hN (hτ_feas p hp)
  refine ⟨fun hlsc ↦ ?_, fun hlsc ↦ ?_⟩
  · obtain ⟨K, hK_pos, hK⟩ := exists_norm_mulVec_le N
    refine Dynamics.isLowerSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
      Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mpr fun wp hwp ε hε ↦ ?_
    rcases mem_affineGbcSet_iff.mp ((hsub p hp).symm ▸ hwp) with ⟨cp, hcp, rfl⟩
    obtain ⟨δ₁, hδ₁, hM⟩ := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mp
      (hlsc p hp) cp hcp (ε / (2 * K)) (div_pos hε (by positivity))
    obtain ⟨δ, hδ, hδ_le, hτ⟩ := exists_min_ball_of_continuousWithinAt hτ_cont hp hδ₁ (half_pos hε)
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    obtain ⟨cq, hcq, hd_c⟩ := hM q hq (hdist.trans_le hδ_le)
    exact ⟨τ q + N *ᵥ cq, (hsub q hq) ▸ mem_affineGbcSet_iff.mpr ⟨cq, hcq, rfl⟩,
      dist_affineImage_lt hK_pos hK hd_c (hτ q hq hdist)⟩
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_norm_le_mul_norm_mulVec_of_injective (injective_mulVecLin_of_range_eq_ker hker hN)
    refine Dynamics.isLowerSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
      Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mpr fun cp hcp ε hε ↦ ?_
    have hη : 0 < ε / (2 * C) := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁, hM⟩ := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.mp
      (hlsc p hp) (τ p + N *ᵥ cp) ((hsub p hp) ▸ mem_affineGbcSet_iff.mpr ⟨cp, hcp, rfl⟩)
      (ε / (2 * C)) hη
    obtain ⟨δ, hδ, hδ_le, hτ⟩ := exists_min_ball_of_continuousWithinAt hτ_cont hp hδ₁ hη
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    obtain ⟨wq, hwq, hd_w⟩ := hM q hq (hdist.trans_le hδ_le)
    rcases mem_affineGbcSet_iff.mp ((hsub q hq).symm ▸ hwq) with ⟨cq, hcq, rfl⟩
    exact ⟨cq, hcq, dist_affineParam_lt hC_pos hC hd_w (hτ q hq hdist)⟩

/-- Under full nullspace rank and continuous feasible `τ` on `S ⊆ vertexPolytope V`, continuity of
`reducedGbcSet N τ` on `S` is equivalent to continuity of `gbcSet V` on `S`. -/
theorem isContinuousSetValuedOn_reducedGbcSet_iff_gbcSet {S : Set (Fin d → ℝ)}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hS : S ⊆ vertexPolytope V) (hτ_feas : ∀ p ∈ S, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ S) :
    Dynamics.IsContinuousSetValuedOn (reducedGbcSet N τ) S ↔
      Dynamics.IsContinuousSetValuedOn (gbcSet V) S := by
  rw [Dynamics.isContinuousSetValuedOn_iff_and, Dynamics.isContinuousSetValuedOn_iff_and]
  exact and_congr (isUpperSemicontinuousSetValuedOn_reducedGbcSet_iff hker hN hS hτ_feas hτ_cont)
    (isLowerSemicontinuousSetValuedOn_reducedGbcSet_iff hker hN hS hτ_feas hτ_cont)

/-- Under full nullspace rank and continuous feasible `τ`, `reducedGbcSet N τ` is USC on `P`. -/
theorem isUpperSemicontinuousSetValuedOn_reducedGbcSet
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ_feas : ∀ p ∈ vertexPolytope V, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ (vertexPolytope V)) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (reducedGbcSet N τ) (vertexPolytope V) :=
  (isUpperSemicontinuousSetValuedOn_reducedGbcSet_iff hker hN Subset.rfl hτ_feas hτ_cont).mpr
    (isUpperSemicontinuousSetValuedOn_gbcSet V)

/-- Under full nullspace rank and continuous feasible `τ`, `reducedGbcSet N τ` is OSC on `P`. -/
theorem isOuterSemicontinuousOn_reducedGbcSet
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ_feas : ∀ p ∈ vertexPolytope V, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ (vertexPolytope V)) :
    Dynamics.IsOuterSemicontinuousOn (reducedGbcSet N τ) (vertexPolytope V) := fun p hp ↦
  (isUpperSemicontinuousSetValuedOn_reducedGbcSet hker hN hτ_feas hτ_cont p
    hp).isOuterSemicontinuousWithinAt (isClosed_reducedGbcSet N τ p)

/-- Under full nullspace rank and continuous feasible `τ`, `reducedGbcSet N τ` is LSC on `P`. -/
theorem isLowerSemicontinuousSetValuedOn_reducedGbcSet
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ_feas : ∀ p ∈ vertexPolytope V, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ (vertexPolytope V)) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (reducedGbcSet N τ) (vertexPolytope V) :=
  (isLowerSemicontinuousSetValuedOn_reducedGbcSet_iff hker hN Subset.rfl hτ_feas hτ_cont).mpr
    (isLowerSemicontinuousSetValuedOn_gbcSet V)

/-- Under full nullspace rank and continuous feasible `τ`, `reducedGbcSet N τ` is continuous on `P`.
-/
theorem isContinuousSetValuedOn_reducedGbcSet
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ_feas : ∀ p ∈ vertexPolytope V, IsFeasibleGbc V p (τ p))
    (hτ_cont : ContinuousOn τ (vertexPolytope V)) :
    Dynamics.IsContinuousSetValuedOn (reducedGbcSet N τ) (vertexPolytope V) :=
  (isContinuousSetValuedOn_reducedGbcSet_iff_gbcSet hker hN Subset.rfl hτ_feas hτ_cont).mpr
    (isContinuousSetValuedOn_gbcSet V)
end ReducedContinuity
end ContinuityAndSelection

/-! ### 4. Kuratowski–Painlevé semidifferentiability (Definition 4.4 and Theorem 4.5) -/

section KPSemidifferentiabilityDefs
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The difference-quotient set `(fun y' ↦ t⁻¹ • (y' - y)) '' F (x + t • h)`. -/
noncomputable def kpDiffQuotient (F : X → Set Y) (x : X) (y : Y) (t : ℝ) (h : X) : Set Y :=
  (fun y' ↦ t⁻¹ • (y' - y)) '' F (x + t • h)
theorem kpDiffQuotient_def (F : X → Set Y) (x : X) (y : Y) (t : ℝ) (h : X) :
    kpDiffQuotient F x y t h = (fun y' ↦ t⁻¹ • (y' - y)) '' F (x + t • h) := by rfl
@[simp, grind =] theorem mem_kpDiffQuotient_iff {F : X → Set Y} {x h : X} {y v : Y} {t : ℝ} :
    v ∈ kpDiffQuotient F x y t h ↔ ∃ y' ∈ F (x + t • h), t⁻¹ • (y' - y) = v := by rfl

/-- When `t ≠ 0`, `v ∈ kpDiffQuotient F x y t h` iff `y + t • v ∈ F (x + t • h)`. -/
theorem mem_kpDiffQuotient_iff_of_ne_zero {F : X → Set Y} {x h : X} {y v : Y} {t : ℝ} (ht : t ≠ 0) :
    v ∈ kpDiffQuotient F x y t h ↔ y + t • v ∈ F (x + t • h) := by
  rw [mem_kpDiffQuotient_iff]; refine ⟨fun ⟨y', hy', hy'v⟩ ↦ ?_, fun hv ↦ ⟨y + t • v, hv, ?_⟩⟩
  · rwa [← hy'v, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
end KPSemidifferentiabilityDefs

section KPSemidifferentiabilityTopologicalDefs
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Ambient Kuratowski–Painlevé semidifferentiability of `F : X → Set Y` at `(x, y)`. -/
def IsKPSemidifferentiableAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ ∀ h₀ : X, ∃ D : Set Y, ∀ (t : ℕ → ℝ) (h : ℕ → X),
    (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) →
      TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D
theorem isKPSemidifferentiableAt_def (F : X → Set Y) (x : X) (y : Y) :
    IsKPSemidifferentiableAt F x y = ((x, y) ∈ SetValuedMap.graph F ∧ ∀ h₀ : X, ∃ D : Set Y,
      ∀ (t : ℕ → ℝ) (h : ℕ → X), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) →
        TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
        TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D) := by rfl
@[simp, grind =] theorem isKPSemidifferentiableAt_iff {F : X → Set Y} {x : X} {y : Y} :
    IsKPSemidifferentiableAt F x y ↔ (x, y) ∈ SetValuedMap.graph F ∧ ∀ h₀ : X, ∃ D : Set Y,
      ∀ (t : ℕ → ℝ) (h : ℕ → X), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) →
        TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
        TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D := by rfl

/-- Domain-relative Kuratowski–Painlevé semidifferentiability of `F` within `S` at `(x, y)`. -/
def IsKPSemidifferentiableWithinAt (F : X → Set Y) (S : Set X) (x : X) (y : Y) : Prop :=
  x ∈ S ∧ y ∈ F x ∧ ∀ h₀ ∈ posTangentConeAt S x, ∃ D : Set Y, D.Nonempty ∧
    ∀ (t : ℕ → ℝ) (h : ℕ → X), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) →
      (∀ k, x + t k • h k ∈ S) →
        TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
        TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D
theorem isKPSemidifferentiableWithinAt_def (F : X → Set Y) (S : Set X) (x : X) (y : Y) :
    IsKPSemidifferentiableWithinAt F S x y = (x ∈ S ∧ y ∈ F x ∧ ∀ h₀ ∈ posTangentConeAt S x,
      ∃ D : Set Y, D.Nonempty ∧ ∀ (t : ℕ → ℝ) (h : ℕ → X), (∀ k, 0 < t k) →
        Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ k, x + t k • h k ∈ S) →
          TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
          TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D) := by rfl
@[simp, grind =]
theorem isKPSemidifferentiableWithinAt_iff {F : X → Set Y} {S : Set X} {x : X} {y : Y} :
    IsKPSemidifferentiableWithinAt F S x y ↔ x ∈ S ∧ y ∈ F x ∧ ∀ h₀ ∈ posTangentConeAt S x,
      ∃ D : Set Y, D.Nonempty ∧ ∀ (t : ℕ → ℝ) (h : ℕ → X), (∀ k, 0 < t k) →
        Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ k, x + t k • h k ∈ S) →
          TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D ∧
          TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) = D := by rfl
end KPSemidifferentiabilityTopologicalDefs

section KPSemidifferentiabilityBridge
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Along `t ↓ 0` and `h → h₀`, the KP upper limit lies in `graphicalDeriv F x y h₀`. -/
theorem seqSetLimsup_kpDiffQuotient_subset_graphicalDeriv (F : X → Set Y) (x : X) (y : Y)
    {h₀ : X} {t : ℕ → ℝ} {h : ℕ → X} (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hh_lim : Tendsto h atTop (𝓝 h₀)) :
    TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) ⊆
      VariationalAnalysis.graphicalDeriv F x y h₀ := fun _ hv ↦ by
  obtain ⟨φ, u, hφ, hu_lim, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hv
  rw [VariationalAnalysis.mem_graphicalDeriv_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  exact ⟨t ∘ φ, fun k ↦ (h (φ k), u k), fun k ↦ ht_pos (φ k), ht_lim.comp hφ.tendsto_atTop,
    (hh_lim.comp hφ.tendsto_atTop).prodMk_nhds hu_lim, fun k ↦ SetValuedMap.mem_graph_iff.mpr
      ((mem_kpDiffQuotient_iff_of_ne_zero (ht_pos (φ k)).ne').mp (hu_mem k))⟩

/-- Under `IsKPSemidifferentiableAt F x y`, KP limits equal `graphicalDeriv F x y h₀`. -/
theorem IsKPSemidifferentiableAt.eq_graphicalDeriv {F : X → Set Y} {x : X} {y : Y}
    (hF : IsKPSemidifferentiableAt F x y) (h₀ : X) {t : ℕ → ℝ} {h : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀)) :
    TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) =
        VariationalAnalysis.graphicalDeriv F x y h₀ ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient F x y (t k) (h k)) =
        VariationalAnalysis.graphicalDeriv F x y h₀ := by
  obtain ⟨D, hD⟩ := (isKPSemidifferentiableAt_iff.mp hF).2 h₀
  have hD_eq : D = VariationalAnalysis.graphicalDeriv F x y h₀ := by
    refine Subset.antisymm ?_ fun v hv ↦ ?_
    · let t₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have ht₀_pos : ∀ k, 0 < t₀ k := fun _ ↦ by positivity
      rw [← (hD t₀ (fun _ ↦ h₀) ht₀_pos
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) tendsto_const_nhds).2]
      exact seqSetLimsup_kpDiffQuotient_subset_graphicalDeriv F x y ht₀_pos
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) tendsto_const_nhds
    · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp
          (VariationalAnalysis.mem_graphicalDeriv_iff.mp hv) with ⟨s, w, hs_pos, hs_lim, hw_lim, hw⟩
      rw [← (hD s (fun k ↦ (w k).1) hs_pos hs_lim ((continuous_fst.tendsto (h₀, v)).comp hw_lim)).1,
        TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
      exact ⟨fun k ↦ (w k).2, (continuous_snd.tendsto (h₀, v)).comp hw_lim,
        Eventually.of_forall fun k ↦ (mem_kpDiffQuotient_iff_of_ne_zero (hs_pos k).ne').mpr
          (SetValuedMap.mem_graph_iff.mp (hw k))⟩
  rw [← hD_eq]; exact hD t h ht_pos ht_lim hh_lim

/-- Equivalence between `VariationalAnalysis.IsSemidifferentiableAt` and
`IsKPSemidifferentiableAt` plus `SetValuedMap.dom (graphicalDeriv F x y) = Set.univ`. -/
theorem isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ
    {F : X → Set Y} {x : X} {y : Y} :
    VariationalAnalysis.IsSemidifferentiableAt F x y ↔
      IsKPSemidifferentiableAt F x y ∧
        SetValuedMap.dom (VariationalAnalysis.graphicalDeriv F x y) = Set.univ := by
  rw [VariationalAnalysis.isSemidifferentiableAt_iff]
  refine ⟨fun ⟨hxy, hdom, hseq⟩ ↦ ⟨isKPSemidifferentiableAt_iff.mpr ⟨hxy, fun h₀ ↦
      ⟨VariationalAnalysis.graphicalDeriv F x y h₀, fun t h ht_pos ht_lim hh_lim ↦ ?_⟩⟩, hdom⟩,
    fun ⟨hkp, hdom⟩ ↦ ⟨(isKPSemidifferentiableAt_iff.mp hkp).1, hdom,
      fun h₀ v hv t h ht_pos ht_lim hh_lim ↦ ?_⟩⟩
  · have hsub_inf : VariationalAnalysis.graphicalDeriv F x y h₀ ⊆
        TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient F x y (t k) (h k)) := fun v hv ↦ by
      obtain ⟨vSeq, hv_lim, hv_mem⟩ := hseq h₀ v hv t h ht_pos ht_lim hh_lim
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr ⟨vSeq, hv_lim,
        hv_mem.mono fun k hk ↦ (mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne').mpr hk⟩
    have hsub_sup := seqSetLimsup_kpDiffQuotient_subset_graphicalDeriv F x y ht_pos ht_lim hh_lim
    have hinf_le_sup := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup
      (fun k ↦ kpDiffQuotient F x y (t k) (h k))
    exact ⟨Subset.antisymm (hinf_le_sup.trans hsub_sup) hsub_inf,
      Subset.antisymm hsub_sup (hsub_inf.trans hinf_le_sup)⟩
  · rw [← (hkp.eq_graphicalDeriv h₀ ht_pos ht_lim hh_lim).1,
      TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto] at hv
    rcases hv with ⟨vSeq, hv_lim, hv_mem⟩
    exact ⟨vSeq, hv_lim, hv_mem.mono fun k hk ↦
      (mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne').mp hk⟩
end KPSemidifferentiabilityBridge

section GbcSemidifferentiability
variable {d n : ℕ}

/-- Linearized tangent cone `{ξ | V *ᵥ ξ = h₀ ∧ ∑ i, ξ i = 0 ∧ ∀ i, y i = 0 → 0 ≤ ξ i}`. -/
def gbcTangentCone (V : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) (h₀ : Fin d → ℝ) :
    Set (Fin n → ℝ) := {ξ | V *ᵥ ξ = h₀ ∧ ∑ i, ξ i = 0 ∧ ∀ i, y i = 0 → 0 ≤ ξ i}
theorem gbcTangentCone_def (V : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) (h₀ : Fin d → ℝ) :
    gbcTangentCone V y h₀ = {ξ | V *ᵥ ξ = h₀ ∧ ∑ i, ξ i = 0 ∧ ∀ i, y i = 0 → 0 ≤ ξ i} := by rfl
@[simp, grind =] theorem mem_gbcTangentCone_iff {V : Matrix (Fin d) (Fin n) ℝ} {y ξ : Fin n → ℝ}
    {h₀ : Fin d → ℝ} :
    ξ ∈ gbcTangentCone V y h₀ ↔ V *ᵥ ξ = h₀ ∧ ∑ i, ξ i = 0 ∧ ∀ i, y i = 0 → 0 ≤ ξ i := by rfl

private lemma exists_pos_forall_Icc_add_smul_mem_gbcSet {V : Matrix (Fin d) (Fin n) ℝ}
    {p h₀ : Fin d → ℝ} {y ξ : Fin n → ℝ} (hy : y ∈ gbcSet V p) (hξ : ξ ∈ gbcTangentCone V y h₀) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, y + t • ξ ∈ gbcSet V (p + t • h₀) := by
  classical
  rw [mem_gbcSet_iff] at hy; rw [mem_gbcTangentCone_iff] at hξ
  let step : Fin n → ℝ := fun i ↦ if ξ i < 0 then y i / (-ξ i) else 1
  have hstep_pos : ∀ i : Fin n, 0 < step i := fun i ↦ by
    dsimp only [step]; split_ifs with hlt
    · exact div_pos (lt_of_le_of_ne (hy.apply_nonneg i)
        (fun hy0 ↦ not_lt_of_ge (hξ.2.2 i hy0.symm) hlt)) (neg_pos.mpr hlt)
    · exact zero_lt_one
  let B : Finset ℝ := insert 1 (Finset.univ.image step)
  let δ : ℝ := B.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hr' with ⟨i, _, rfl⟩; exact hstep_pos i
  refine ⟨δ, hδ_pos, fun t ht ↦ mem_gbcSet_iff.mpr (isFeasibleGbc_iff.mpr
    ⟨⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy.mulVec_eq, hξ.1],
      by simp [Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hy.sum_eq_one, hξ.2.1]⟩,
      fun i ↦ ?_⟩)⟩
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : ξ i < 0
  · have hδ_le : δ ≤ y i / (-ξ i) := by
      simpa [step, hlt] using Finset.min'_le B (step i)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem step (Finset.mem_univ i)))
    linarith [(le_div_iff₀ (neg_pos.mpr hlt)).mp (ht.2.trans hδ_le)]
  · exact add_nonneg (hy.apply_nonneg i) (mul_nonneg ht.1 (le_of_not_gt hlt))

private lemma exists_seq_Icc_tendsto_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ (∀ k, t k ≤ δ) ∧ Tendsto t atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ δ * (1 / (((k + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (δ * 0)) :=
    tendsto_const_nhds.mul ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1))
  rw [mul_zero] at h1
  exact ⟨fun k ↦ δ / ((k : ℝ) + 2), fun _ ↦ div_pos hδ (by positivity),
    fun _ ↦ div_le_self hδ.le (by linarith), h1.congr fun _ ↦ by push_cast; ring⟩

/-- At every `y ∈ gbcSet V p`, `graphicalDeriv (gbcSet V) p y h₀ = gbcTangentCone V y h₀`. -/
theorem graphicalDeriv_gbcSet_eq_gbcTangentCone (V : Matrix (Fin d) (Fin n) ℝ) {p : Fin d → ℝ}
    {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) (h₀ : Fin d → ℝ) :
    VariationalAnalysis.graphicalDeriv (gbcSet V) p y h₀ = gbcTangentCone V y h₀ := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp
        (VariationalAnalysis.mem_graphicalDeriv_iff.mp hξ) with ⟨t, w, ht_pos, _, hw_lim, hw_mem⟩
    rw [mem_gbcSet_iff] at hy
    have hξ_lim := (continuous_snd.tendsto (h₀, ξ)).comp hw_lim
    have hfeas : ∀ k, IsFeasibleGbc V (p + t k • (w k).1) (y + t k • (w k).2) := fun k ↦
      mem_gbcSet_iff.mp (SetValuedMap.mem_graph_iff.mp (hw_mem k))
    refine mem_gbcTangentCone_iff.mpr ⟨?_, ?_, fun i hy0 ↦ ?_⟩
    · have hmul_eq : ∀ k, V *ᵥ (w k).2 = (w k).1 := fun k ↦ by
        have hk := (hfeas k).mulVec_eq
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy.mulVec_eq] at hk
        exact smul_right_injective (Fin d → ℝ) (ht_pos k).ne' (add_left_cancel hk)
      exact tendsto_nhds_unique
        (((V.mulVecLin.continuous_of_finiteDimensional.tendsto ξ).comp hξ_lim).congr hmul_eq)
        ((continuous_fst.tendsto (h₀, ξ)).comp hw_lim)
    · have hsum_eq : ∀ k, ∑ i, (w k).2 i = 0 := fun k ↦ by
        have hk := (hfeas k).sum_eq_one
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy.sum_eq_one] at hk
        exact (mul_eq_zero.mp (by linarith : t k * ∑ i, (w k).2 i = 0)).resolve_left (ht_pos k).ne'
      exact tendsto_nhds_unique
        (tendsto_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).tendsto ξ).comp hξ_lim)
        (by simp [hsum_eq])
    · refine ge_of_tendsto' (((continuous_apply i).tendsto ξ).comp hξ_lim) fun k ↦ ?_
      have hk := (hfeas k).apply_nonneg i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, zero_add] at hk
      exact nonneg_of_mul_nonneg_right hk (ht_pos k)
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Icc_add_smul_mem_gbcSet hy hξ
    obtain ⟨t, ht_pos, ht_le, ht_lim⟩ := exists_seq_Icc_tendsto_zero hδ_pos
    exact VariationalAnalysis.mem_graphicalDeriv_iff.mpr
      (VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨t, fun _ ↦ (h₀, ξ), ht_pos, ht_lim, tendsto_const_nhds,
          fun k ↦ SetValuedMap.mem_graph_iff.mpr (hδ (t k) ⟨(ht_pos k).le, ht_le k⟩)⟩)

/-- `(gbcTangentCone V y h₀).Nonempty ↔ h₀ ∈ posTangentConeAt (vertexPolytope V) p`. -/
theorem gbcTangentCone_nonempty_iff_mem_posTangentConeAt (V : Matrix (Fin d) (Fin n) ℝ)
    {p : Fin d → ℝ} {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) (h₀ : Fin d → ℝ) :
    (gbcTangentCone V y h₀).Nonempty ↔ h₀ ∈ posTangentConeAt (vertexPolytope V) p := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun hh₀ ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Icc_add_smul_mem_gbcSet hy hξ
    obtain ⟨t, ht_pos, ht_le, ht_lim⟩ := exists_seq_Icc_tendsto_zero hδ_pos
    exact VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, fun _ ↦ h₀, ht_pos, ht_lim, tendsto_const_nhds,
        fun k ↦ (mem_gbcSet_iff.mp (hδ (t k) ⟨(ht_pos k).le, ht_le k⟩)).mem_vertexPolytope⟩
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hh₀ with
      ⟨t, h, ht_pos, ht_lim, hh_lim, hmem⟩
    obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_gbcSet V
    choose u hu_mem hu_dist using fun k ↦
      hLip p (mem_gbcSet_iff.mp hy).mem_vertexPolytope (p + t k • h k) (hmem k) y hy
    let ξSeq : ℕ → Fin n → ℝ := fun k ↦ (t k)⁻¹ • (u k - y)
    have hξ_norm : ∀ k, ‖ξSeq k‖ ≤ L * ‖h k‖ := fun k ↦ by
      have hle := hu_dist k
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht_pos k).le] at hle
      dsimp only [ξSeq]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (ht_pos k).le)).trans_eq
        (by field_simp [(ht_pos k).ne'])
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hh_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖h₀‖)))
    obtain ⟨ξ, -, φ, hφ, hξ_lim⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) (L * (‖h₀‖ + 1))).isSeqCompact fun k ↦
        Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le ((hξ_norm (k + K)).trans
          (mul_le_mul_of_nonneg_left (hK (k + K) (Nat.le_add_left K k)).le hL_pos.le)))
    have hshift := (tendsto_add_atTop_nat K).comp hφ.tendsto_atTop
    refine ⟨ξ, ?_⟩
    rw [← graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀,
      VariationalAnalysis.mem_graphicalDeriv_iff,
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ t (φ k + K), fun k ↦ (h (φ k + K), ξSeq (φ k + K)),
      fun k ↦ ht_pos (φ k + K), ht_lim.comp hshift, (hh_lim.comp hshift).prodMk_nhds hξ_lim,
      fun k ↦ SetValuedMap.mem_graph_iff.mpr ?_⟩
    change y + t (φ k + K) • ξSeq (φ k + K) ∈ gbcSet V (p + t (φ k + K) • h (φ k + K))
    dsimp only [ξSeq]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k + K)).ne', one_smul,
      add_sub_cancel]; exact hu_mem (φ k + K)

/-- KP sequential limits of `kpDiffQuotient (gbcSet V) p y (t k) (h k)` equal
`gbcTangentCone V y h₀` whenever `p + t k • h k ∈ vertexPolytope V` eventually. -/
theorem kpDiffQuotient_gbcSet_eq_gbcTangentCone {V : Matrix (Fin d) (Fin n) ℝ} {p h₀ : Fin d → ℝ}
    {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) {t : ℕ → ℝ} {h : ℕ → Fin d → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀))
    (hmem : ∀ᶠ k in atTop, p + t k • h k ∈ vertexPolytope V) :
    TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient (gbcSet V) p y (t k) (h k)) =
        gbcTangentCone V y h₀ ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient (gbcSet V) p y (t k) (h k)) =
        gbcTangentCone V y h₀ := by
  have hsup_sub :
      TopologicalSpace.seqSetLimsup (fun k ↦ kpDiffQuotient (gbcSet V) p y (t k) (h k)) ⊆
        gbcTangentCone V y h₀ := graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀ ▸
    seqSetLimsup_kpDiffQuotient_subset_graphicalDeriv (gbcSet V) p y ht_pos ht_lim hh_lim
  have hsub_inf : gbcTangentCone V y h₀ ⊆
      TopologicalSpace.seqSetLiminf (fun k ↦ kpDiffQuotient (gbcSet V) p y (t k) (h k)) := by
    intro ξ hξ; obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Icc_add_smul_mem_gbcSet hy hξ
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hmem.and ((ht_lim.eventually (Iio_mem_nhds hδ_pos)).mono
      fun k hk ↦ (⟨(ht_pos k).le, hk.le⟩ : t k ∈ Set.Icc (0 : ℝ) δ)))
    obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_gbcSet V
    have hex : ∀ k : ℕ, ∃ u : Fin n → ℝ, K ≤ k → u ∈ gbcSet V (p + t k • h k) ∧
        dist u (y + t k • ξ) ≤ L * dist (p + t k • h k) (p + t k • h₀) := fun k ↦ by
      by_cases hk : K ≤ k
      · have hy_ray : y + t k • ξ ∈ gbcSet V (p + t k • h₀) := hδ (t k) (hK k hk).2
        obtain ⟨u, hu_mem, hu_dist⟩ := hLip (p + t k • h₀)
          (mem_gbcSet_iff.mp hy_ray).mem_vertexPolytope (p + t k • h k) (hK k hk).1
          (y + t k • ξ) hy_ray
        exact ⟨u, fun _ ↦ ⟨hu_mem, hu_dist⟩⟩
      · exact ⟨0, fun hk' ↦ (hk hk').elim⟩
    choose u hu using hex
    let ξSeq : ℕ → Fin n → ℝ := fun k ↦ if K ≤ k then (t k)⁻¹ • (u k - y) else ξ
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨ξSeq, tendsto_iff_norm_sub_tendsto_zero.mpr ?_, eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩⟩
    · have hlim0 : Tendsto (fun k ↦ L * ‖h k - h₀‖) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hh_lim)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0
      dsimp only [ξSeq]; split_ifs with hk
      · obtain ⟨_, hu_dist⟩ := hu k hk
        have hdiff_ξ : (t k)⁻¹ • (u k - y) - ξ = (t k)⁻¹ • (u k - (y + t k • ξ)) := by
          conv_lhs => rw [show ξ = (t k)⁻¹ • (t k • ξ) by
            rw [smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]]
          rw [← smul_sub, sub_sub]
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (ht_pos k).le] at hu_dist
        rw [hdiff_ξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
        exact (mul_le_mul_of_nonneg_left hu_dist (inv_nonneg.mpr (ht_pos k).le)).trans_eq
          (by field_simp [(ht_pos k).ne'])
      · exact sub_self ξ ▸ norm_zero.le.trans (mul_nonneg hL_pos.le (norm_nonneg _))
    · rw [mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne']; simp only [ξSeq, hk, ↓reduceIte]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]; exact (hu k hk).1
  have hinf_le_sup := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup
    (fun k ↦ kpDiffQuotient (gbcSet V) p y (t k) (h k))
  exact ⟨Subset.antisymm (hinf_le_sup.trans hsup_sub) hsub_inf,
    Subset.antisymm hsup_sub (hsub_inf.trans hinf_le_sup)⟩

/-- Domain-relative Kuratowski–Painlevé semidifferentiability of `gbcSet V` on `vertexPolytope V`.
-/
theorem isKPSemidifferentiableWithinAt_gbcSet (V : Matrix (Fin d) (Fin n) ℝ) {p : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) :
    IsKPSemidifferentiableWithinAt (gbcSet V) (vertexPolytope V) p y :=
  isKPSemidifferentiableWithinAt_iff.mpr ⟨hp, hy, fun h₀ hh₀ ↦ ⟨gbcTangentCone V y h₀,
    (gbcTangentCone_nonempty_iff_mem_posTangentConeAt V hy h₀).mpr hh₀,
    fun _ _ ht_pos ht_lim hh_lim hmem ↦
      kpDiffQuotient_gbcSet_eq_gbcTangentCone hy ht_pos ht_lim hh_lim (Eventually.of_forall hmem)⟩⟩

private lemma tendsto_secant_of_hasFDerivWithinAt {lam : (Fin d → ℝ) → (Fin n → ℝ)}
    {J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} {S : Set (Fin d → ℝ)} {p h₀ : Fin d → ℝ}
    (hderiv : HasFDerivWithinAt lam J S p) {t : ℕ → ℝ} {h : ℕ → Fin d → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀))
    (hmem : ∀ᶠ k in atTop, p + t k • h k ∈ S) :
    Tendsto (fun k ↦ (t k)⁻¹ • (lam (p + t k • h k) - lam p)) atTop (𝓝 (J h₀)) := by
  have hq_lim : Tendsto (fun k ↦ p + t k • h k) atTop (𝓝[S] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add (ht_lim.smul hh_lim), hmem⟩
  have herr_tendsto :
      Tendsto (fun k ↦ (t k)⁻¹ • (lam (p + t k • h k) - lam p - J (t k • h k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := ε / (‖h₀‖ + 2); have hδ_pos : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hq_lim.eventually (hderiv.isLittleO.bound hδ_pos),
      hh_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖h₀‖))] with k hk hhk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    have hk' : ‖lam (p + t k • h k) - lam p - J (t k • h k)‖ ≤ δ * (t k * ‖h k‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le] using hk
    have hle : (t k)⁻¹ * ‖lam (p + t k • h k) - lam p - J (t k • h k)‖ ≤ δ * ‖h k‖ :=
      (mul_le_mul_of_nonneg_left hk' (inv_nonneg.mpr (ht_pos k).le)).trans_eq
        (by field_simp [(ht_pos k).ne'])
    exact hle.trans_lt ((mul_le_mul_of_nonneg_left hhk.le hδ_pos.le).trans_lt
      ((mul_lt_mul_of_pos_left (by linarith) hδ_pos).trans_eq (div_mul_cancel₀ ε (by positivity))))
  have hsum : Tendsto (fun k ↦
      (t k)⁻¹ • (lam (p + t k • h k) - lam p - J (t k • h k)) + J (h k)) atTop (𝓝 (0 + J h₀)) :=
    herr_tendsto.add ((J.continuous.tendsto h₀).comp hh_lim)
  rw [zero_add] at hsum
  exact hsum.congr fun k ↦ by
    rw [J.map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul, sub_add_cancel]

/-- If a feasible selection `lam` has relative Fréchet derivative `J` within `vertexPolytope V` at
`p`, then `J h₀ ∈ gbcTangentCone V (lam p) h₀` on `posTangentConeAt (vertexPolytope V) p`. -/
theorem fderivWithin_mem_gbcTangentCone_of_hasFDerivWithinAt {V : Matrix (Fin d) (Fin n) ℝ}
    {lam : (Fin d → ℝ) → (Fin n → ℝ)} {J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} {p h₀ : Fin d → ℝ}
    (hp : p ∈ vertexPolytope V) (hlam : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (lam q))
    (hderiv : HasFDerivWithinAt lam J (vertexPolytope V) p)
    (hh₀ : h₀ ∈ posTangentConeAt (vertexPolytope V) p) :
    J h₀ ∈ gbcTangentCone V (lam p) h₀ := by
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hh₀ with
    ⟨t, h, ht_pos, ht_lim, hh_lim, hmem⟩
  rw [← (kpDiffQuotient_gbcSet_eq_gbcTangentCone (mem_gbcSet_iff.mpr (hlam p hp)) ht_pos ht_lim
    hh_lim (Eventually.of_forall hmem)).1, TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  refine ⟨fun k ↦ (t k)⁻¹ • (lam (p + t k • h k) - lam p),
    tendsto_secant_of_hasFDerivWithinAt hderiv ht_pos ht_lim hh_lim (Eventually.of_forall hmem),
    Eventually.of_forall fun k ↦ ?_⟩
  rw [mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne', smul_smul,
    mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel, mem_gbcSet_iff]
  exact hlam (p + t k • h k) (hmem k)

/-- Normalized distance limit along `vertexPolytope V` for a relatively differentiable feasible
selection `lam`. -/
theorem tendsto_inv_mul_infDist_gbcSet_of_hasFDerivWithinAt {V : Matrix (Fin d) (Fin n) ℝ}
    {lam : (Fin d → ℝ) → (Fin n → ℝ)} {J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} {p h₀ : Fin d → ℝ}
    (hlam : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (lam q))
    (hderiv : HasFDerivWithinAt lam J (vertexPolytope V) p) {t : ℕ → ℝ} {h : ℕ → Fin d → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀))
    (hmem : ∀ᶠ k in atTop, p + t k • h k ∈ vertexPolytope V) :
    (∀ᶠ k in atTop, (gbcSet V (p + t k • h k)).Nonempty) ∧
      Tendsto (fun k ↦ (t k)⁻¹ * Metric.infDist (lam p + t k • J h₀) (gbcSet V (p + t k • h k)))
        atTop (𝓝 0) := by
  refine ⟨hmem.mono fun k hk ↦ (mem_vertexPolytope_iff_gbcSet_nonempty V _).mp hk,
    squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (inv_nonneg.mpr (ht_pos k).le) Metric.infDist_nonneg) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_secant_of_hasFDerivWithinAt hderiv ht_pos ht_lim hh_lim hmem))⟩
  filter_upwards [hmem] with k hk
  have hinf_le := Metric.infDist_le_dist_of_mem (x := lam p + t k • J h₀)
    (mem_gbcSet_iff.mpr (hlam _ hk))
  have hsub : lam (p + t k • h k) - (lam p + t k • J h₀) =
      t k • ((t k)⁻¹ • (lam (p + t k • h k) - lam p) - J h₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, sub_add_eq_sub_sub]
  refine (mul_le_mul_of_nonneg_left hinf_le (inv_nonneg.mpr (ht_pos k).le)).trans_eq ?_
  rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (ht_pos k).le,
    inv_mul_cancel_left₀ (ht_pos k).ne']

private lemma eventually_add_smul_mem_of_mem_interior {V : Matrix (Fin d) (Fin n) ℝ}
    {p h₀ : Fin d → ℝ} (hp : p ∈ interior (vertexPolytope V)) {t : ℕ → ℝ} {h : ℕ → Fin d → ℝ}
    (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀)) :
    ∀ᶠ k in atTop, p + t k • h k ∈ vertexPolytope V :=
  ((by simpa using tendsto_const_nhds.add (ht_lim.smul hh_lim) :
    Tendsto (fun k ↦ p + t k • h k) atTop (𝓝 p)).eventually
      (isOpen_interior.mem_nhds hp)).mono fun _ hk ↦ interior_subset hk

/-- At every `p ∈ interior (vertexPolytope V)` and `y ∈ gbcSet V p`, `gbcSet V` satisfies the Aubin
property at `(p, y)`. -/
theorem hasAubinPropertyAt_gbcSet_of_mem_interior (V : Matrix (Fin d) (Fin n) ℝ) {p : Fin d → ℝ}
    (hp : p ∈ interior (vertexPolytope V)) {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) :
    VariationalAnalysis.HasAubinPropertyAt (gbcSet V) p y := by
  obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_gbcSet V
  refine VariationalAnalysis.hasAubinPropertyAt_iff.mpr ⟨SetValuedMap.mem_graph_iff.mpr hy,
    ⟨Set.univ, Filter.univ_mem, by simpa using isClosed_graph_gbcSet V⟩,
    interior (vertexPolytope V), isOpen_interior.mem_nhds hp, Set.univ, Filter.univ_mem,
    L, hL_pos.le, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ ↦ ?_⟩
  obtain ⟨y₂, hy₂, hdist⟩ := hLip x₁ (interior_subset hx₁) x₂ (interior_subset hx₂) y₁ hy₁.1
  exact ⟨y₂, hy₂, by simpa [dist_comm y₂ y₁, dist_comm x₂ x₁, dist_eq_norm] using hdist⟩

/-- At every `p ∈ interior (vertexPolytope V)` and `y ∈ gbcSet V p`, `gbcSet V` is ambiently
Kuratowski–Painlevé semidifferentiable at `(p, y)`. -/
theorem isKPSemidifferentiableAt_gbcSet_of_mem_interior (V : Matrix (Fin d) (Fin n) ℝ)
    {p : Fin d → ℝ} (hp : p ∈ interior (vertexPolytope V)) {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) :
    IsKPSemidifferentiableAt (gbcSet V) p y :=
  isKPSemidifferentiableAt_iff.mpr ⟨SetValuedMap.mem_graph_iff.mpr hy,
    fun h₀ ↦ ⟨gbcTangentCone V y h₀, fun _ _ ht_pos ht_lim hh_lim ↦
      kpDiffQuotient_gbcSet_eq_gbcTangentCone hy ht_pos ht_lim hh_lim
        (eventually_add_smul_mem_of_mem_interior hp ht_lim hh_lim)⟩⟩

/-- At every `p ∈ interior (vertexPolytope V)` and `y ∈ gbcSet V p`, `gbcSet V` is
semidifferentiable (`VariationalAnalysis.IsSemidifferentiableAt`) at `(p, y)`. -/
theorem isSemidifferentiableAt_gbcSet_of_mem_interior (V : Matrix (Fin d) (Fin n) ℝ)
    {p : Fin d → ℝ} (hp : p ∈ interior (vertexPolytope V)) {y : Fin n → ℝ} (hy : y ∈ gbcSet V p) :
    VariationalAnalysis.IsSemidifferentiableAt (gbcSet V) p y := by
  refine isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ.mpr
    ⟨isKPSemidifferentiableAt_gbcSet_of_mem_interior V hp hy, Set.eq_univ_of_forall fun h₀ ↦ ?_⟩
  rw [SetValuedMap.mem_dom_iff, graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀,
    gbcTangentCone_nonempty_iff_mem_posTangentConeAt V hy h₀,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually]
  exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ h₀, fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), tendsto_const_nhds,
    eventually_add_smul_mem_of_mem_interior hp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      tendsto_const_nhds⟩

/-- Interior selection semidifferentiability for a differentiable feasible selection `lam`. -/
theorem isSemidifferentiableAt_gbcSet_selection_of_differentiableAt {V : Matrix (Fin d) (Fin n) ℝ}
    {lam : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} (hp : p ∈ interior (vertexPolytope V))
    (hlam : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (lam q)) (hdiff : DifferentiableAt ℝ lam p) :
    IsKPSemidifferentiableAt (gbcSet V) p (lam p) ∧
      VariationalAnalysis.IsSemidifferentiableAt (gbcSet V) p (lam p) ∧
      (∀ h₀ : Fin d → ℝ,
        fderiv ℝ lam p h₀ ∈ VariationalAnalysis.graphicalDeriv (gbcSet V) p (lam p) h₀) ∧
      (∀ (h₀ : Fin d → ℝ) (t : ℕ → ℝ) (h : ℕ → Fin d → ℝ),
        (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) →
          (∀ᶠ k in atTop, (gbcSet V (p + t k • h k)).Nonempty) ∧
            Tendsto (fun k ↦ (t k)⁻¹ * Metric.infDist (lam p + t k • fderiv ℝ lam p h₀)
              (gbcSet V (p + t k • h k))) atTop (𝓝 0)) := by
  have hp_mem : p ∈ vertexPolytope V := interior_subset hp
  have hy : lam p ∈ gbcSet V p := mem_gbcSet_iff.mpr (hlam p hp_mem)
  have hsemi := isSemidifferentiableAt_gbcSet_of_mem_interior V hp hy
  have hfderiv_within := hdiff.hasFDerivAt.hasFDerivWithinAt (s := vertexPolytope V)
  refine ⟨isKPSemidifferentiableAt_gbcSet_of_mem_interior V hp hy, hsemi, fun h₀ ↦ ?_,
    fun h₀ t h ht_pos ht_lim hh_lim ↦ tendsto_inv_mul_infDist_gbcSet_of_hasFDerivWithinAt hlam
      hfderiv_within ht_pos ht_lim hh_lim
      (eventually_add_smul_mem_of_mem_interior hp ht_lim hh_lim)⟩
  have hh₀_dom :
      h₀ ∈ SetValuedMap.dom (VariationalAnalysis.graphicalDeriv (gbcSet V) p (lam p)) := by
    simp [(VariationalAnalysis.isSemidifferentiableAt_iff.mp hsemi).2.1]
  rw [SetValuedMap.mem_dom_iff, graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀,
    gbcTangentCone_nonempty_iff_mem_posTangentConeAt V hy h₀] at hh₀_dom
  rw [graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀]
  exact fderivWithin_mem_gbcTangentCone_of_hasFDerivWithinAt hp_mem hlam hfderiv_within hh₀_dom

private lemma reducedGbcSet_sequential_recovery {d n m : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c : Fin m → ℝ}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hp : p ∈ interior (vertexPolytope V))
    (hτ_feas : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (τ q))
    {J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} (hτ_w : HasFDerivWithinAt τ J (vertexPolytope V) p)
    (hc : c ∈ reducedGbcSet N τ p)
    (hsemi : VariationalAnalysis.IsSemidifferentiableAt (gbcSet V) p (τ p + N *ᵥ c))
    {L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)} (hLN : ∀ v, L (N *ᵥ v) = v)
    {h₀ : Fin d → ℝ} {v : Fin m → ℝ} (hξ : J h₀ + N *ᵥ v ∈ gbcTangentCone V (τ p + N *ᵥ c) h₀)
    {t : ℕ → ℝ} {h : ℕ → Fin d → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_lim : Tendsto t atTop (𝓝 0)) (hh_lim : Tendsto h atTop (𝓝 h₀)) :
    ∃ vSeq : ℕ → Fin m → ℝ, Tendsto vSeq atTop (𝓝 v) ∧
      ∀ᶠ k in atTop, c + t k • vSeq k ∈ reducedGbcSet N τ (p + t k • h k) := by
  have hp_mem : p ∈ vertexPolytope V := interior_subset hp
  let y : Fin n → ℝ := τ p + N *ᵥ c
  have hy : y ∈ gbcSet V p :=
    affineGbcSet_eq_gbcSet hN (hτ_feas p hp_mem) ▸ mem_affineGbcSet_iff.mpr ⟨c, hc, rfl⟩
  obtain ⟨ξSeq, hξ_lim, hξ_mem⟩ := (VariationalAnalysis.isSemidifferentiableAt_iff.mp hsemi).2.2
    h₀ (J h₀ + N *ᵥ v) (graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀ ▸ hξ) t h ht_pos
    ht_lim hh_lim
  have hp_ev := eventually_add_smul_mem_of_mem_interior hp ht_lim hh_lim
  let sec : ℕ → Fin n → ℝ := fun k ↦ (t k)⁻¹ • (τ (p + t k • h k) - τ p)
  have hsec_lim := tendsto_secant_of_hasFDerivWithinAt hτ_w ht_pos ht_lim hh_lim hp_ev
  refine ⟨fun k ↦ L (ξSeq k - sec k), ?_, ?_⟩
  · have hsub := hξ_lim.sub hsec_lim; rw [add_sub_cancel_left] at hsub
    exact ((L.continuous_of_finiteDimensional.tendsto (N *ᵥ v)).comp hsub).trans (by rw [hLN v])
  · filter_upwards [hξ_mem, hp_ev] with k hkξ hkp
    have ht_ne : t k ≠ 0 := (ht_pos k).ne'
    have hker_k : ξSeq k - sec k ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
      have h0 : gbcMatrix V *ᵥ (t k • (ξSeq k - sec k)) = 0 := by
        rw [show t k • (ξSeq k - sec k) = (y + t k • ξSeq k - τ (p + t k • h k)) - (y - τ p) from
          by dsimp only [sec]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]; abel,
          Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
          (mem_gbcSet_iff.mp hkξ).gbcMatrix_mulVec_eq, (hτ_feas _ hkp).gbcMatrix_mulVec_eq,
          (mem_gbcSet_iff.mp hy).gbcMatrix_mulVec_eq, (hτ_feas p hp_mem).gbcMatrix_mulVec_eq,
          sub_self, sub_self, sub_self]
      rw [Matrix.mulVec_smul] at h0
      exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp h0).resolve_left ht_ne)
    rcases hN ▸ hker_k with ⟨u, hu⟩
    have hcomb : τ (p + t k • h k) + N *ᵥ (c + t k • L (ξSeq k - sec k)) = y + t k • ξSeq k := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, show N *ᵥ (L (ξSeq k - sec k)) =
        ξSeq k - sec k from by rw [← hu, Matrix.mulVecLin_apply, hLN]]
      dsimp only [sec, y]; rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]; abel
    exact mem_reducedGbcSet_iff.mpr (hcomb ▸ (mem_gbcSet_iff.mp hkξ).nonneg)

private lemma graphicalDeriv_reducedGbcSet_mem_gbcTangentCone {d n m : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c : Fin m → ℝ}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hp : p ∈ interior (vertexPolytope V))
    (hτ_feas : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (τ q))
    {J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} (hτ_w : HasFDerivWithinAt τ J (vertexPolytope V) p)
    (hy : τ p + N *ᵥ c ∈ gbcSet V p) {h₀ : Fin d → ℝ} {v : Fin m → ℝ}
    (hv : v ∈ VariationalAnalysis.graphicalDeriv (reducedGbcSet N τ) p c h₀) :
    J h₀ + N *ᵥ v ∈ gbcTangentCone V (τ p + N *ᵥ c) h₀ := by
  let y : Fin n → ℝ := τ p + N *ᵥ c
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp
    (VariationalAnalysis.mem_graphicalDeriv_iff.mp hv) with ⟨t, w, ht_pos, ht_lim, hw_lim, hw_mem⟩
  have hh_lim := (continuous_fst.tendsto (h₀, v)).comp hw_lim
  have hp_ev := eventually_add_smul_mem_of_mem_interior hp ht_lim hh_lim
  let sec : ℕ → Fin n → ℝ := fun k ↦ (t k)⁻¹ • (τ (p + t k • (w k).1) - τ p)
  have hξ_lim := (tendsto_secant_of_hasFDerivWithinAt hτ_w ht_pos ht_lim hh_lim hp_ev).add
    ((N.mulVecLin.continuous_of_finiteDimensional.tendsto v).comp
      ((continuous_snd.tendsto (h₀, v)).comp hw_lim))
  rw [← graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀, VariationalAnalysis.mem_graphicalDeriv_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually]
  refine ⟨t, fun k ↦ ((w k).1, sec k + N *ᵥ (w k).2), ht_pos, ht_lim,
    hh_lim.prodMk_nhds hξ_lim, hp_ev.mono fun k hkp ↦ ?_⟩
  rw [SetValuedMap.mem_graph_iff]
  change y + t k • (sec k + N *ᵥ (w k).2) ∈ gbcSet V (p + t k • (w k).1)
  have hcomb : y + t k • (sec k + N *ᵥ (w k).2) =
      τ (p + t k • (w k).1) + N *ᵥ (c + t k • (w k).2) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
    dsimp only [sec, y]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]; abel
  exact hcomb ▸ (affineGbcSet_eq_gbcSet hN (hτ_feas _ hkp) ▸
    mem_affineGbcSet_iff.mpr ⟨c + t k • (w k).2, SetValuedMap.mem_graph_iff.mp (hw_mem k), rfl⟩)

/-- At every interior point `p ∈ interior (vertexPolytope V)` where a feasible coordinate map `τ`
is differentiable, `reducedGbcSet N τ` is semidifferentiable at `(p, c)` for every
`c ∈ reducedGbcSet N τ p`. -/
theorem isSemidifferentiableAt_reducedGbcSet_of_mem_interior {d n m : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c : Fin m → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hp : p ∈ interior (vertexPolytope V))
    (hτ_feas : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (τ q))
    (hτ_diff : DifferentiableAt ℝ τ p) (hc : c ∈ reducedGbcSet N τ p) :
    VariationalAnalysis.IsSemidifferentiableAt (reducedGbcSet N τ) p c := by
  have hp_mem : p ∈ vertexPolytope V := interior_subset hp
  let y : Fin n → ℝ := τ p + N *ᵥ c
  have hy : y ∈ gbcSet V p :=
    affineGbcSet_eq_gbcSet hN (hτ_feas p hp_mem) ▸ mem_affineGbcSet_iff.mpr ⟨c, hc, rfl⟩
  let J : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ τ p
  have hτ_w : HasFDerivWithinAt τ J (vertexPolytope V) p := hτ_diff.hasFDerivAt.hasFDerivWithinAt
  have hsemi := isSemidifferentiableAt_gbcSet_of_mem_interior V hp hy
  obtain ⟨L, hLN⟩ := N.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_mulVecLin_of_range_eq_ker hker hN))
  have hLN_app : ∀ v, L (N *ᵥ v) = v := fun v ↦ LinearMap.congr_fun hLN v
  refine VariationalAnalysis.isSemidifferentiableAt_iff.mpr
    ⟨SetValuedMap.mem_graph_iff.mpr hc, Set.eq_univ_of_forall fun h₀ ↦ ?_,
      fun _ _ hv _ _ ht_pos ht_lim hh_lim ↦ reducedGbcSet_sequential_recovery hN hp hτ_feas hτ_w hc
        hsemi hLN_app (graphicalDeriv_reducedGbcSet_mem_gbcTangentCone hN hp hτ_feas hτ_w hy hv)
        ht_pos ht_lim hh_lim⟩
  have hJ_mem : J h₀ ∈ gbcTangentCone V (τ p) h₀ := by
    rw [← graphicalDeriv_gbcSet_eq_gbcTangentCone V (mem_gbcSet_iff.mpr (hτ_feas p hp_mem)) h₀]
    exact (isSemidifferentiableAt_gbcSet_selection_of_differentiableAt hp hτ_feas hτ_diff).2.2.1 h₀
  rcases SetValuedMap.mem_dom_iff.mp (by
      simp [(VariationalAnalysis.isSemidifferentiableAt_iff.mp hsemi).2.1] :
        h₀ ∈ SetValuedMap.dom (VariationalAnalysis.graphicalDeriv (gbcSet V) p y)) with ⟨ξ, hξ⟩
  rw [graphicalDeriv_gbcSet_eq_gbcTangentCone V hy h₀] at hξ
  have hdiff_ker : ξ - J h₀ ∈ LinearMap.range N.mulVecLin := by
    rw [hN, mem_ker_gbcMatrix_mulVecLin_iff, Matrix.mulVec_sub, hξ.1, hJ_mem.1, sub_self]
    exact ⟨rfl, by simp [Pi.sub_apply, Finset.sum_sub_distrib, hξ.2.1, hJ_mem.2.1]⟩
  rcases hdiff_ker with ⟨v, hv_eq⟩
  have hξ_eq : J h₀ + N *ᵥ v = ξ := by change J h₀ + N.mulVecLin v = ξ; rw [hv_eq]; abel
  let t₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht₀_pos : ∀ k, 0 < t₀ k := fun _ ↦ by positivity
  have ht₀_lim : Tendsto t₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨vSeq, hv_lim, hv_mem⟩ := reducedGbcSet_sequential_recovery hN hp hτ_feas hτ_w hc hsemi
    hLN_app (hξ_eq ▸ hξ) ht₀_pos ht₀_lim tendsto_const_nhds
  exact SetValuedMap.mem_dom_iff.mpr ⟨v, VariationalAnalysis.mem_graphicalDeriv_iff.mpr
    (VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
      ⟨t₀, fun k ↦ (h₀, vSeq k), ht₀_pos, ht₀_lim, tendsto_const_nhds.prodMk_nhds hv_lim,
        hv_mem.mono fun _ hk ↦ SetValuedMap.mem_graph_iff.mpr hk⟩)⟩

/-- At every interior point `p ∈ interior (vertexPolytope V)` where a feasible coordinate map `τ`
is differentiable, `reducedGbcSet N τ` is ambiently Kuratowski–Painlevé semidifferentiable at
`(p, c)` for every `c ∈ reducedGbcSet N τ p`. -/
theorem isKPSemidifferentiableAt_reducedGbcSet_of_mem_interior {d n m : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c : Fin m → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hp : p ∈ interior (vertexPolytope V))
    (hτ_feas : ∀ q ∈ vertexPolytope V, IsFeasibleGbc V q (τ q))
    (hτ_diff : DifferentiableAt ℝ τ p) (hc : c ∈ reducedGbcSet N τ p) :
    IsKPSemidifferentiableAt (reducedGbcSet N τ) p c :=
  (isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ.mp
    (isSemidifferentiableAt_reducedGbcSet_of_mem_interior hker hN hp hτ_feas hτ_diff hc)).1
end GbcSemidifferentiability

/-! ### 5. Euclidean `ℓ₂`-norm transfer and unit-square boundary/interior witnesses -/

section EuclideanTransfer
variable {d n : ℕ}

/-- The generalized barycentric coordinate correspondence on Euclidean `ℓ₂` spaces
`EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin n))` induced by `EuclideanSpace.equiv`. -/
noncomputable def euclideanGbcSet (V : Matrix (Fin d) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm '' gbcSet V (EuclideanSpace.equiv (Fin d) ℝ p)
theorem euclideanGbcSet_def (V : Matrix (Fin d) (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    euclideanGbcSet V p =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' gbcSet V (EuclideanSpace.equiv (Fin d) ℝ p) := by rfl
@[simp, grind =] theorem mem_euclideanGbcSet_iff {V : Matrix (Fin d) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ euclideanGbcSet V p ↔
      IsFeasibleGbc V (EuclideanSpace.equiv (Fin d) ℝ p) (EuclideanSpace.equiv (Fin n) ℝ w) := by
  rw [euclideanGbcSet_def, Set.mem_image]
  refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_, fun hw ↦ ⟨EuclideanSpace.equiv (Fin n) ℝ w, mem_gbcSet_iff.mpr hw,
    (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply w⟩⟩
  rw [← hwu, (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]; exact mem_gbcSet_iff.mp hu

private lemma mapsTo_euclideanEquiv_symm_image (V : Matrix (Fin d) (Fin n) ℝ) :
    Set.MapsTo (EuclideanSpace.equiv (Fin d) ℝ)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V) (vertexPolytope V) := by
  rintro _ ⟨q, hq, rfl⟩; rwa [(EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply]

/-- `euclideanGbcSet V` is upper semicontinuous on `(EuclideanSpace.equiv (Fin d) ℝ).symm '' P`. -/
theorem isUpperSemicontinuousSetValuedOn_euclideanGbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn (euclideanGbcSet V)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ; let en := EuclideanSpace.equiv (Fin n) ℝ
  have hmap := mapsTo_euclideanEquiv_symm_image V
  exact Dynamics.isUpperSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
    (((isOuterSemicontinuousOn_gbcSet V).comp_continuousOn ed.continuous.continuousOn
      hmap).image_homeomorph en.symm.toHomeomorph p hp).isUpperSemicontinuousSetValuedWithinAt
      (((isLocallyBoundedSetValuedOn_gbcSet V).comp_continuousOn ed.continuous.continuousOn
        hmap).image_lipschitzWith en.symm.toContinuousLinearMap.lipschitzWith p hp)

/-- `euclideanGbcSet V` is lower semicontinuous on `(EuclideanSpace.equiv (Fin d) ℝ).symm '' P`. -/
theorem isLowerSemicontinuousSetValuedOn_euclideanGbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsLowerSemicontinuousSetValuedOn (euclideanGbcSet V)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ; let en := EuclideanSpace.equiv (Fin n) ℝ
  have hmap := mapsTo_euclideanEquiv_symm_image V
  refine Dynamics.isLowerSemicontinuousSetValuedOn_iff.mpr fun p hp ↦
    Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff.mpr fun U hU ⟨w, hw, hwU⟩ ↦ ?_
  rw [euclideanGbcSet_def] at hw; rcases hw with ⟨u, hu, rfl⟩
  filter_upwards [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff.mp
    ((isLowerSemicontinuousSetValuedOn_gbcSet V (ed p) (hmap hp)).comp_continuousWithinAt
      ed.continuous.continuousWithinAt hmap) (hU.preimage en.symm.continuous) ⟨u, hu, hwU⟩] with
    q ⟨v, hv, hvU⟩
  exact ⟨en.symm v, by rw [euclideanGbcSet_def]; exact ⟨v, hv, rfl⟩, hvU⟩

/-- `euclideanGbcSet V` is continuous on `(EuclideanSpace.equiv (Fin d) ℝ).symm '' P`. -/
theorem isContinuousSetValuedOn_euclideanGbcSet (V : Matrix (Fin d) (Fin n) ℝ) :
    Dynamics.IsContinuousSetValuedOn (euclideanGbcSet V)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V) :=
  Dynamics.isContinuousSetValuedOn_iff_and.mpr
    ⟨isUpperSemicontinuousSetValuedOn_euclideanGbcSet V,
      isLowerSemicontinuousSetValuedOn_euclideanGbcSet V⟩

/-- `euclideanGbcSet V` is semidifferentiable on `interior ((EuclideanSpace.equiv ...).symm '' P)`.
-/
theorem isSemidifferentiableAt_euclideanGbcSet_of_mem_interior (V : Matrix (Fin d) (Fin n) ℝ)
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ euclideanGbcSet V p) :
    VariationalAnalysis.IsSemidifferentiableAt (euclideanGbcSet V) p y := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ; let en := EuclideanSpace.equiv (Fin n) ℝ
  have hp' : ed p ∈ interior (vertexPolytope V) := by
    have hp_hom : p ∈ interior (⇑ed.symm.toHomeomorph '' vertexPolytope V) := hp
    rw [← ed.symm.toHomeomorph.image_interior (vertexPolytope V)] at hp_hom
    rcases hp_hom with ⟨q, hq, rfl⟩; exact (ed.apply_symm_apply q).symm ▸ hq
  have hy' : en y ∈ gbcSet V (ed p) := mem_gbcSet_iff.mpr (mem_euclideanGbcSet_iff.mp hy)
  have hsemi := isSemidifferentiableAt_gbcSet_of_mem_interior V hp' hy'
  have hgr : SetValuedMap.graph (euclideanGbcSet V) =
      (ed.prodCongr en) ⁻¹' SetValuedMap.graph (gbcSet V) := by
    ext ⟨q, w⟩; rw [Set.mem_preimage, SetValuedMap.mem_graph_iff, SetValuedMap.mem_graph_iff,
      mem_euclideanGbcSet_iff, mem_gbcSet_iff]; rfl
  have hderiv_iff : ∀ u v, v ∈ VariationalAnalysis.graphicalDeriv (euclideanGbcSet V) p y u ↔
      en v ∈ VariationalAnalysis.graphicalDeriv (gbcSet V) (ed p) (en y) (ed u) := fun u v ↦ by
    rw [VariationalAnalysis.mem_graphicalDeriv_iff, VariationalAnalysis.mem_graphicalDeriv_iff,
      hgr, VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv]; rfl
  rw [VariationalAnalysis.isSemidifferentiableAt_iff] at hsemi ⊢
  refine ⟨SetValuedMap.mem_graph_iff.mpr hy, Set.eq_univ_of_forall fun u ↦ ?_,
    fun u v hv t uSeq ht_pos ht_lim hu_lim ↦ ?_⟩
  · rcases SetValuedMap.mem_dom_iff.mp (by simp [hsemi.2.1] :
        ed u ∈ SetValuedMap.dom (VariationalAnalysis.graphicalDeriv (gbcSet V) (ed p) (en y))) with
      ⟨v₀, hv₀⟩
    exact SetValuedMap.mem_dom_iff.mpr ⟨en.symm v₀, (hderiv_iff u (en.symm v₀)).mpr
      (by rwa [en.apply_symm_apply])⟩
  · obtain ⟨vSeq, hv_lim, hv_mem⟩ := hsemi.2.2 (ed u) (en v) ((hderiv_iff u v).mp hv) t
      (fun k ↦ ed (uSeq k)) ht_pos ht_lim ((ed.continuous.tendsto u).comp hu_lim)
    refine ⟨fun k ↦ en.symm (vSeq k), ((en.symm.continuous.tendsto (en v)).comp hv_lim).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp), hv_mem.mono fun k hk ↦ ?_⟩
    rw [mem_euclideanGbcSet_iff, show en (y + t k • en.symm (vSeq k)) = en y + t k • vSeq k from
      by rw [map_add, map_smul, en.apply_symm_apply]]
    exact mem_gbcSet_iff.mp hk

/-- `euclideanGbcSet V` is KP-semidifferentiable on `interior ((EuclideanSpace.equiv ...).symm ''
P)`. -/
theorem isKPSemidifferentiableAt_euclideanGbcSet_of_mem_interior (V : Matrix (Fin d) (Fin n) ℝ)
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior ((EuclideanSpace.equiv (Fin d) ℝ).symm '' vertexPolytope V))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ euclideanGbcSet V p) :
    IsKPSemidifferentiableAt (euclideanGbcSet V) p y :=
  (isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ.mp
    (isSemidifferentiableAt_euclideanGbcSet_of_mem_interior V hp hy)).1
end EuclideanTransfer

section UnitSquareWitnesses
/-- `unitSquareBilinearCoords` is smooth (`C^∞`) on `Fin 2 → ℝ`. -/
theorem contDiff_unitSquareBilinearCoords : ContDiff ℝ ⊤ unitSquareBilinearCoords := by
  have hc0 : ContDiff ℝ ⊤ (fun q : Fin 2 → ℝ ↦ q 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : ContDiff ℝ ⊤ (fun q : Fin 2 → ℝ ↦ q 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : ContDiff ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) := contDiff_const
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    unitSquareBilinearCoords_zero, unitSquareBilinearCoords_one, unitSquareBilinearCoords_two,
    unitSquareBilinearCoords_three]
  · exact (h1.sub hc0).mul (h1.sub hc1)
  · exact hc0.mul (h1.sub hc1)
  · exact hc0.mul hc1
  · exact (h1.sub hc0).mul hc1

/-- `unitSquareBilinearCoords` is differentiable everywhere on `Fin 2 → ℝ`. -/
theorem differentiable_unitSquareBilinearCoords : Differentiable ℝ unitSquareBilinearCoords :=
  contDiff_unitSquareBilinearCoords.differentiable (by simp)

/-- The origin `0 : Fin 2 → ℝ` belongs to `vertexPolytope unitSquareMatrix`. -/
theorem zero_mem_vertexPolytope_unitSquareMatrix :
    (0 : Fin 2 → ℝ) ∈ vertexPolytope unitSquareMatrix := by
  rw [vertexPolytope_unitSquareMatrix]; exact ⟨le_rfl, fun _ ↦ zero_le_one⟩

/-- Boundary discrepancy witness: ambient KP semidifferentiability fails at `(0, τ 0)`. -/
theorem not_isKPSemidifferentiableAt_unitSquare_zero :
    ¬ IsKPSemidifferentiableAt (gbcSet unitSquareMatrix) 0 (unitSquareBilinearCoords 0) := by
  intro hkp; let h₀ : Fin 2 → ℝ := ![1, 0]
  obtain ⟨D, hD⟩ := (isKPSemidifferentiableAt_iff.mp hkp).2 h₀
  obtain ⟨t, ht_pos, ht_le_one, ht_lim⟩ := exists_seq_Icc_tendsto_zero zero_lt_one
  let hA : ℕ → Fin 2 → ℝ := fun _ ↦ h₀; let hB : ℕ → Fin 2 → ℝ := fun k ↦ ![1, -t k]
  have hhB_lim : Tendsto hB atTop (𝓝 h₀) := tendsto_pi_nhds.mpr fun i ↦ by
    fin_cases i <;> [simp [hB, h₀]; simpa [hB, h₀] using ht_lim.neg]
  have hmem_D : (![-1, 1, 0, 0] : Fin 4 → ℝ) ∈ D := by
    rw [← (hD t hA ht_pos ht_lim tendsto_const_nhds).1,
      TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
    refine ⟨fun _ ↦ ![-1, 1, 0, 0], tendsto_const_nhds, Eventually.of_forall fun k ↦ ?_⟩
    rw [mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne', mem_gbcSet_iff]
    have hq_mem : (0 : Fin 2 → ℝ) + t k • hA k ∈ vertexPolytope unitSquareMatrix := by
      rw [vertexPolytope_unitSquareMatrix]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [hA, h₀, (ht_pos k).le, ht_le_one k]
    rw [show unitSquareBilinearCoords 0 + t k • (![-1, 1, 0, 0] : Fin 4 → ℝ) =
        unitSquareBilinearCoords ((0 : Fin 2 → ℝ) + t k • hA k) from
      by ext j; fin_cases j <;> simp [hA, h₀]; ring]
    exact isFeasibleGbc_unitSquareBilinearCoords hq_mem
  have hB_empty : ∀ k,
      kpDiffQuotient (gbcSet unitSquareMatrix) 0 (unitSquareBilinearCoords 0) (t k) (hB k) = ∅ :=
    fun k ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      rw [mem_kpDiffQuotient_iff_of_ne_zero (ht_pos k).ne', mem_gbcSet_iff] at hv
      have hp_mem := hv.mem_vertexPolytope; rw [vertexPolytope_unitSquareMatrix] at hp_mem
      have hcoord1 := hp_mem.1 1
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, hB,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord1
      linarith [mul_neg_of_pos_of_neg (ht_pos k) (neg_neg_of_pos (ht_pos k))]
  rw [show D = ∅ by rw [← (hD t hB ht_pos ht_lim hhB_lim).2]; simp [hB_empty]] at hmem_D
  exact hmem_D

/-- Unrestricted Rockafellar–Wets semidifferentiability fails at
`(0, unitSquareBilinearCoords 0)`. -/
theorem not_isSemidifferentiableAt_unitSquare_zero :
    ¬ VariationalAnalysis.IsSemidifferentiableAt (gbcSet unitSquareMatrix) 0
        (unitSquareBilinearCoords 0) := fun h ↦
  not_isKPSemidifferentiableAt_unitSquare_zero
    (isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ.mp h).1

/-- Bundled boundary disproof of ambient semidifferentiability on the canonical unit square:
all standing hypotheses hold at `0` with smooth feasible `unitSquareBilinearCoords`, yet both
ambient Kuratowski–Painlevé and Rockafellar–Wets semidifferentiability fail. -/
theorem disproof_thm_semidiff_ambient_boundary :
    (2 : ℕ) < 4 ∧
      Module.finrank ℝ (LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin) = 4 - 2 - 1 ∧
      LinearMap.range unitSquareNullMatrix.mulVecLin =
        LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin ∧
      (∀ s : Finset (Fin 4), s.card = 3 →
        AffineIndependent ℝ (fun i : s ↦ unitSquareMatrix.transpose i)) ∧
      (vertexPolytope unitSquareMatrix).extremePoints ℝ = Set.range unitSquareMatrix.transpose ∧
      (0 : Fin 2 → ℝ) ∈ vertexPolytope unitSquareMatrix ∧
      (∀ q ∈ vertexPolytope unitSquareMatrix,
        IsFeasibleGbc unitSquareMatrix q (unitSquareBilinearCoords q)) ∧
      ContDiff ℝ ⊤ unitSquareBilinearCoords ∧ DifferentiableAt ℝ unitSquareBilinearCoords 0 ∧
      ((0 : Fin 2 → ℝ), unitSquareBilinearCoords 0) ∈ SetValuedMap.graph (gbcSet unitSquareMatrix) ∧
      ¬ IsKPSemidifferentiableAt (gbcSet unitSquareMatrix) 0 (unitSquareBilinearCoords 0) ∧
      ¬ VariationalAnalysis.IsSemidifferentiableAt (gbcSet unitSquareMatrix) 0
          (unitSquareBilinearCoords 0) :=
  ⟨by omega, finrank_ker_gbcMatrix_unitSquareMatrix, range_unitSquareNullMatrix_eq_ker,
    fun _ hs ↦ affineIndependent_unitSquareMatrix_of_card_eq_three hs,
    extremePoints_vertexPolytope_unitSquareMatrix, zero_mem_vertexPolytope_unitSquareMatrix,
    fun _ hq ↦ isFeasibleGbc_unitSquareBilinearCoords hq, contDiff_unitSquareBilinearCoords,
    differentiable_unitSquareBilinearCoords 0, SetValuedMap.mem_graph_iff.mpr (mem_gbcSet_iff.mpr
      (isFeasibleGbc_unitSquareBilinearCoords zero_mem_vertexPolytope_unitSquareMatrix)),
    not_isKPSemidifferentiableAt_unitSquare_zero, not_isSemidifferentiableAt_unitSquare_zero⟩

/-- Domain-relative KP semidifferentiability holds at `(0, unitSquareBilinearCoords 0)`. -/
theorem isKPSemidifferentiableWithinAt_unitSquare_zero :
    IsKPSemidifferentiableWithinAt (gbcSet unitSquareMatrix) (vertexPolytope unitSquareMatrix) 0
      (unitSquareBilinearCoords 0) :=
  isKPSemidifferentiableWithinAt_gbcSet unitSquareMatrix zero_mem_vertexPolytope_unitSquareMatrix
    (mem_gbcSet_iff.mpr (isFeasibleGbc_unitSquareBilinearCoords
      zero_mem_vertexPolytope_unitSquareMatrix))

/-- Joint non-vacuity witness on the canonical unit square at `unitSquareCenter = (1/2, 1/2)`. -/
theorem unitSquare_interior_semidiff_witness :
    (2 : ℕ) < 4 ∧
      Module.finrank ℝ (LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin) = 4 - 2 - 1 ∧
      LinearMap.range unitSquareNullMatrix.mulVecLin =
        LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin ∧
      unitSquareCenter ∈ interior (vertexPolytope unitSquareMatrix) ∧
      (∀ q ∈ vertexPolytope unitSquareMatrix,
        IsFeasibleGbc unitSquareMatrix q (unitSquareBilinearCoords q)) ∧
      DifferentiableAt ℝ unitSquareBilinearCoords unitSquareCenter ∧
      Dynamics.IsContinuousSetValuedOn (gbcSet unitSquareMatrix) (vertexPolytope unitSquareMatrix) ∧
      Dynamics.IsContinuousSetValuedOn
        (reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords)
          (vertexPolytope unitSquareMatrix) ∧
      IsKPSemidifferentiableAt (gbcSet unitSquareMatrix) unitSquareCenter
        (unitSquareBilinearCoords unitSquareCenter) ∧
      VariationalAnalysis.IsSemidifferentiableAt (gbcSet unitSquareMatrix) unitSquareCenter
        (unitSquareBilinearCoords unitSquareCenter) :=
  let hsel := isSemidifferentiableAt_gbcSet_selection_of_differentiableAt
    unitSquareCenter_mem_interior_vertexPolytope
    (fun _ hq ↦ isFeasibleGbc_unitSquareBilinearCoords hq)
    (differentiable_unitSquareBilinearCoords unitSquareCenter)
  ⟨by omega, finrank_ker_gbcMatrix_unitSquareMatrix, range_unitSquareNullMatrix_eq_ker,
    unitSquareCenter_mem_interior_vertexPolytope,
    fun _ hq ↦ isFeasibleGbc_unitSquareBilinearCoords hq,
    differentiable_unitSquareBilinearCoords unitSquareCenter,
    isContinuousSetValuedOn_gbcSet unitSquareMatrix,
    isContinuousSetValuedOn_reducedGbcSet finrank_ker_gbcMatrix_unitSquareMatrix
      range_unitSquareNullMatrix_eq_ker (fun _ hq ↦ isFeasibleGbc_unitSquareBilinearCoords hq)
      differentiable_unitSquareBilinearCoords.continuous.continuousOn,
    hsel.1, hsel.2.1⟩

/-- Interior semidifferentiability witness for `reducedGbcSet` at `(unitSquareCenter, 0)`. -/
theorem unitSquare_interior_reduced_semidiff_witness :
    (0 : Fin 1 → ℝ) ∈
        reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords unitSquareCenter ∧
      VariationalAnalysis.IsSemidifferentiableAt
        (reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords) unitSquareCenter 0 ∧
      IsKPSemidifferentiableAt
        (reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords) unitSquareCenter 0 :=
  have hc0 : (0 : Fin 1 → ℝ) ∈
      reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords unitSquareCenter :=
    zero_mem_reducedGbcSet_of_isFeasibleGbc unitSquareNullMatrix
      (isFeasibleGbc_unitSquareBilinearCoords
        (interior_subset unitSquareCenter_mem_interior_vertexPolytope))
  let hsemi := isSemidifferentiableAt_reducedGbcSet_of_mem_interior
    finrank_ker_gbcMatrix_unitSquareMatrix range_unitSquareNullMatrix_eq_ker
    unitSquareCenter_mem_interior_vertexPolytope
    (fun _ hq ↦ isFeasibleGbc_unitSquareBilinearCoords hq)
    (differentiable_unitSquareBilinearCoords unitSquareCenter) hc0
  ⟨hc0, hsemi, (isSemidifferentiableAt_iff_isKPSemidifferentiableAt_and_dom_eq_univ.mp hsemi).1⟩
end UnitSquareWitnesses
end Papers.arxiv_2306_00710
