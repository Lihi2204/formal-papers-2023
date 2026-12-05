module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.MinMaxNetwork
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Equilibrium Existence, Variational Optimality, and Theorem 2 Convergence

This module formalizes constrained equilibrium existence and uniqueness (via Banach fixed point),
variational optimality, quantitative cost-excess decay, Theorem 2
convergence in tangent-subspace, operator-norm, and Gram-space regimes, two-sided unconstrained
rates, and step-size corollaries from Section 3 of Lohmiller, Gassert, and
Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.exists_unique_constrained_minmax_equilibrium_of_tangent` and
  `exists_unique_constrained_minmax_equilibrium`: existence and uniqueness of constrained
  MinMax equilibria under tangent-subspace or global operator-norm contraction.
- `Papers.arxiv_2306_09253.fixedPieceCost_le_of_constrained_equilibrium`,
  `quadraticCost_le_of_constrained_equilibrium`, `quadraticCost_sub_equilibrium_le_of_tangent`,
  and `quadraticCost_sub_equilibrium_le`: variational optimality and quantitative exponential
  cost-excess bounds.
- `Papers.arxiv_2306_09253.minmax_constrained_learning_convergence_of_tangent`,
  `minmax_constrained_learning_convergence`, `minmax_constrained_learning_convergence_of_gram`,
  `minmax_measurement_error_convergence_of_constrained_unconstrained`, and
  `minmax_unconstrained_learning_two_sided_rate`: Theorem 2 global
  exponential convergence in tangent-subspace, parameter-space, and measurement-space regimes.
- `Papers.arxiv_2306_09253.minmax_constrained_learning_nonexpansive_of_stepSize` and
  `Papers.arxiv_2306_09253.minmax_constrained_learning_of_stepSize`: step-size
  non-expansiveness and strict exponential convergence corollaries.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section EquilibriumAndConvergence

variable {N J M : ℕ}

private lemma staticEdgeNormal_zero_mem (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ) :
    (0 : EuclideanSpace ℝ (ParamIdx K N)) ∈
      feasibleSet (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) i := by
  rw [mem_feasibleSet_iff, isFeasibleState_iff]; intro l; rw [inner_zero_right, add_zero]

private lemma isTangentMetricUpperContracting_static (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) {σMax : ℝ}
    (htang : ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) σMax)
    (i : ℕ) (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hW : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) :
    IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
      (fun _ ↦ 1)
      (paramContractionOp K xMeas α kStar :
        EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
      i (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) i (paramPack W)) σMax := by
  have hg : edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar i =
      edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 :=
    edgeConstraintNormal_static K kind xMeas kStar i
  have hact_eq :
      activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) i (paramPack W) =
      activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) 0 (paramPack W) := by
    ext l
    simp only [mem_activeConstraints_iff, linearConstraintVal_apply, hg]
  have hsub_eq :
      activeTangentSubspace (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) i
        (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) i (paramPack W)) =
      activeTangentSubspace (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) 0
        (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) := by
    ext dx
    simp only [mem_activeTangentSubspace_iff, hact_eq, hg]
  rw [isTangentMetricUpperContracting_iff]
  intro dx hdx
  rw [hsub_eq] at hdx
  exact (isTangentMetricUpperContracting_iff ..).mp (htang W hW) dx hdx

private lemma isTangentMetricUpperContracting_of_opNorm_le (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j)) {σMax : ℝ}
    (hop : ‖paramContractionOp K xMeas α kStar‖ ≤ σMax)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
      (fun _ ↦ 1)
      (paramContractionOp K xMeas α kStar :
        EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
      0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) 0 (paramPack W)) σMax := by
  rw [isTangentMetricUpperContracting_iff]
  intro dx _
  have hone : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      ⟪v, Matrix.toEuclideanLin (1 : Matrix (ParamIdx K N) (ParamIdx K N) ℝ) v⟫ = ‖v‖ ^ 2 :=
    fun v ↦ by rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hone, hone]
  have hle : ‖paramContractionOp K xMeas α kStar dx‖ ≤ σMax * ‖dx‖ :=
    (ContinuousLinearMap.le_opNorm _ dx).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg dx))
  calc ‖paramContractionOp K xMeas α kStar dx‖ ^ 2 ≤ (σMax * ‖dx‖) ^ 2 := by
        nlinarith [norm_nonneg (paramContractionOp K xMeas α kStar dx),
          (norm_nonneg (paramContractionOp K xMeas α kStar dx)).trans hle]
    _ = σMax ^ 2 * ‖dx‖ ^ 2 := by ring

private lemma paramContractionOp_norm_sub_le_of_tangent (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax)
    (htang : ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) σMax)
    {u v : EuclideanSpace ℝ (ParamIdx K N)}
    (hu : IsFeasibleState (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0 u)
    (hv : IsFeasibleState (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0 v) :
    ‖paramContractionOp K xMeas α kStar (u - v)‖ ≤ σMax * ‖u - v‖ := by
  have h := norm_sub_le_of_tangent_upper_contracting
    (f := fun z _ ↦ fixedPieceUnconstrainedStep K xMeas (fun _ ↦ 0) α kStar z)
    (g := edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (h := fun _ _ ↦ 0) (i := 0) hσ0
    (fun z _ ↦ (hasFDerivAt_fixedPieceUnconstrainedStep K xMeas (fun _ ↦ 0) α kStar
      z).differentiableAt)
    (fun z hz ↦ by
      have htanW := htang (paramUnpack z)
        ((isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar 0
          (paramUnpack z)).mp (by simpa only [paramPack_paramUnpack] using hz))
      rw [paramPack_paramUnpack] at htanW
      rwa [(hasFDerivAt_fixedPieceUnconstrainedStep K xMeas (fun _ ↦ 0) α kStar z).fderiv])
    hv hu
  rwa [fixedPieceUnconstrainedStep_sub] at h

private lemma constrained_minmax_equilibrium_unique_of_tangent (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (htang : ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) σMax)
    {W₁ W₂ : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (h₁ : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 W₁ W₁)
    (h₂ : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 W₂ W₂) :
    W₁ = W₂ := by
  rcases (isConstrainedMinMaxStep_iff ..).mp h₁ with ⟨_, _, hs₁⟩
  rcases (isConstrainedMinMaxStep_iff ..).mp h₂ with ⟨_, _, hs₂⟩
  have hfeas₁ : IsFeasibleState (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
      (fun _ _ ↦ 0) 0 (paramPack W₁) := by
    simpa only [isFeasibleState_iff, edgeConstraintNormal_static K kind xMeas kStar 1] using
      ((isConstrainedStep_iff ..).mp hs₁).2.1
  have hfeas₂ : IsFeasibleState (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
      (fun _ _ ↦ 0) 0 (paramPack W₂) := by
    simpa only [isFeasibleState_iff, edgeConstraintNormal_static K kind xMeas kStar 1] using
      ((isConstrainedStep_iff ..).mp hs₂).2.1
  have hle : ‖paramPack W₁ - paramPack W₂‖ ≤ σMax * ‖paramPack W₁ - paramPack W₂‖ := by
    calc ‖paramPack W₁ - paramPack W₂‖
        ≤ ‖fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack W₁) -
            fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack W₂)‖ :=
          isConstrainedStep_norm_sub_le (f :=
            fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v) hs₁ hs₂
      _ = ‖paramContractionOp K xMeas α kStar (paramPack W₁ - paramPack W₂)‖ := by
          rw [fixedPieceUnconstrainedStep_sub]
      _ ≤ σMax * ‖paramPack W₁ - paramPack W₂‖ :=
          paramContractionOp_norm_sub_le_of_tangent K kind xMeas α kStar hσ0 htang hfeas₁ hfeas₂
  have hnorm0 : ‖paramPack W₁ - paramPack W₂‖ = 0 := by
    nlinarith [norm_nonneg (paramPack W₁ - paramPack W₂)]
  simpa only [paramUnpack_paramPack] using
    congr_arg paramUnpack (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0.le))

/-- Existence and uniqueness of a constrained MinMax equilibrium `WStar` for static measurements
when `0 ≤ σMax < 1` and `paramContractionOp` satisfies `IsTangentMetricUpperContracting` on
`activeTangentSubspace` along every edge-feasible weight configuration, proved via Banach
fixed-point (`ContractingWith.efixedPoint`) on the closed convex nonempty polyhedron of
edge-feasible weights. -/
theorem exists_unique_constrained_minmax_equilibrium_of_tangent (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (htang : ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) σMax) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      ∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j) := by
  let g := edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar
  let h : ℕ → EdgeConstraintIdx K M kStar → ℝ := fun _ _ ↦ 0
  let f : EuclideanSpace ℝ (ParamIdx K N) → ℕ → EuclideanSpace ℝ (ParamIdx K N) :=
    fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v
  let S := feasibleSet g h 0
  have hex : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      ∃ xNext ∈ S, ∃ lam : EdgeConstraintIdx K M kStar → ℝ,
        IsConstrainedStep f g h 0 v xNext (activeConstraints g h (0 + 1) xNext) lam := fun v ↦
    let ⟨xNext, lam, hs⟩ :=
      exists_isConstrainedStep f g h 0 v ⟨0, staticEdgeNormal_zero_mem K kind xMeas kStar 1⟩
    ⟨xNext, (mem_feasibleSet_iff g h 0).mpr (by
      simpa only [isFeasibleState_iff, g, edgeConstraintNormal_static K kind xMeas kStar 1] using
        ((isConstrainedStep_iff f g h 0 v xNext _ _).mp hs).2.1), lam, hs⟩
  let stepS : S → S := fun u ↦ ⟨Classical.choose (hex u.1), (Classical.choose_spec (hex u.1)).1⟩
  have hstep_spec : ∀ u : S, ∃ lam, IsConstrainedStep f g h 0 u.1 (stepS u).1
      (activeConstraints g h (0 + 1) (stepS u).1) lam :=
    fun u ↦ (Classical.choose_spec (hex u.1)).2
  have hLip : LipschitzWith ⟨σMax, hσ0⟩ stepS := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    calc ‖(stepS u).1 - (stepS v).1‖
        ≤ ‖f u.1 0 - f v.1 0‖ :=
          isConstrainedStep_norm_sub_le (hstep_spec u).choose_spec (hstep_spec v).choose_spec
      _ = ‖paramContractionOp K xMeas α kStar (u.1 - v.1)‖ := by
          rw [fixedPieceUnconstrainedStep_sub]
      _ ≤ σMax * ‖u.1 - v.1‖ :=
          paramContractionOp_norm_sub_le_of_tangent K kind xMeas α kStar hσ0 htang
            ((mem_feasibleSet_iff g h 0).mp u.2) ((mem_feasibleSet_iff g h 0).mp v.2)
  have hContract : ContractingWith ⟨σMax, hσ0⟩ stepS := ⟨Subtype.mk_lt_mk.mpr hσ1, hLip⟩
  have : CompleteSpace S := (isClosed_feasibleSet g h 0).completeSpace_coe
  let vStar := ContractingWith.efixedPoint stepS hContract
    ⟨0, staticEdgeNormal_zero_mem K kind xMeas kStar 0⟩ (edist_ne_top _ _)
  have hfix : stepS vStar = vStar :=
    ContractingWith.efixedPoint_isFixedPt hContract (edist_ne_top _ _)
  have hWStar_step : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 (paramUnpack vStar.1) (paramUnpack vStar.1) := by
    obtain ⟨lam, hs⟩ := hstep_spec vStar; rw [hfix] at hs
    exact (isConstrainedMinMaxStep_iff ..).mpr ⟨activeConstraints g h (0 + 1) vStar.1, lam, by
      simpa only [paramPack_paramUnpack] using hs⟩
  exact ⟨paramUnpack vStar.1,
    ⟨hWStar_step, isConstrainedMinMaxStep_implies_edgeStayFeasible hWStar_step⟩,
    fun _ hW' ↦ constrained_minmax_equilibrium_unique_of_tangent K kind xMeas yMeas α kStar
      hσ0 hσ1 htang hW'.1 hWStar_step⟩

/-- Existence and uniqueness of a constrained MinMax equilibrium `WStar` for static measurements
when `0 ≤ σMax < 1` and `‖paramContractionOp K xMeas α kStar‖ ≤ σMax`, deduced from
`exists_unique_constrained_minmax_equilibrium_of_tangent`. -/
theorem exists_unique_constrained_minmax_equilibrium (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (hop : ‖paramContractionOp K xMeas α kStar‖ ≤ σMax) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      ∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j) :=
  exists_unique_constrained_minmax_equilibrium_of_tangent K kind xMeas yMeas α kStar hσ0 hσ1
    fun W _ ↦ isTangentMetricUpperContracting_of_opNorm_le K kind xMeas α kStar hop W

/-- Variational optimality of any constrained MinMax equilibrium `WStar`: `fixedPieceCost` at
`WStar` is at most `fixedPieceCost` at every edge-feasible weight configuration `W`. -/
theorem fixedPieceCost_le_of_constrained_equilibrium (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    {WStar W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (heq : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar)
    (hW : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) :
    fixedPieceCost K xMeas yMeas α kStar (paramPack WStar) ≤
      fixedPieceCost K xMeas yMeas α kStar (paramPack W) := by
  rcases (isConstrainedMinMaxStep_iff ..).mp heq with ⟨_, _, hstep⟩
  let a := fun m : Fin M ↦ activationParamVec K (kStar m) (xMeas m)
  have hvi : 0 ≤ ∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m) *
      (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫) := by
    have h0 := isConstrainedStep_inner_sub_nonneg hstep
      ((isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar (0 + 1) W).mpr hW)
    rw [show paramPack WStar - fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack WStar) =
        ∑ m : Fin M, (α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m)) • a m from by
      rw [fixedPieceUnconstrainedStep_apply, sub_sub_cancel], sum_inner] at h0
    exact h0.trans_eq (Finset.sum_congr rfl fun m _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right])
  have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ∑ m : Fin M,
      α m ^ 2 * (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [fixedPieceCost_apply, fixedPieceCost_apply]
  have hid : (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack W⟫ - yMeas m) ^ 2 =
      (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m) ^ 2 +
      (∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m) *
        (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫)) +
      (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫) ^ 2 := by
    rw [show ∑ m : Fin M, α m ^ 2 * (⟪a m, paramPack W⟫ - yMeas m) ^ 2 =
        ∑ m : Fin M, (α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m) ^ 2 +
          2 * (α m ^ 2 * (⟪a m, paramPack WStar⟫ - yMeas m) *
            (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫)) +
          α m ^ 2 * (⟪a m, paramPack W⟫ - ⟪a m, paramPack WStar⟫) ^ 2) from
        Finset.sum_congr rfl fun m _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  linarith

/-- Variational optimality of any constrained MinMax equilibrium `WStar` in terms of the full
piecewise-linear `quadraticCost` over all edge-feasible weight configurations `W`. -/
theorem quadraticCost_le_of_constrained_equilibrium (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {WStar W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (heq : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar)
    (hW : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) :
    quadraticCost K kind WStar xMeas yMeas α ≤ quadraticCost K kind W xMeas yMeas α := by
  have hfeasStar := isConstrainedMinMaxStep_implies_edgeStayFeasible heq
  rw [quadraticCost_eq_fixedPieceCost K kind xMeas yMeas α kStar WStar
        (fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex _ _ _ _).mp (hfeasStar m j)),
      quadraticCost_eq_fixedPieceCost K kind xMeas yMeas α kStar W
        (fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex _ _ _ _).mp (hW m j))]
  exact fixedPieceCost_le_of_constrained_equilibrium K kind xMeas yMeas α kStar heq hW

/-- Non-negative cost excess and quantitative exponential convergence bound for `quadraticCost`
relative to an arbitrary (possibly nonzero-cost) constrained equilibrium `WStar` under the
tangent-subspace contraction condition `htang`:
$0 \le V(\hat{\bf W}^k) - V(\hat{\bf W}^*) \le \|\Delta {\bf W}^0\|^2 \sigma_{\max}^{2k} +
2 \sqrt{V(\hat{\bf W}^*)} \|\Delta {\bf W}^0\| \sigma_{\max}^k$. -/
theorem quadraticCost_sub_equilibrium_le_of_tangent (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax ≤ 1)
    (htang : ∀ W' : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W')) σMax)
    {WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (heq : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar)
    {W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hW₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j))
    (htraj : ∀ i : ℕ, IsConstrainedMinMaxStep K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) :
    ∀ k : ℕ,
      0 ≤ quadraticCost K kind (W k) xMeas yMeas α -
        quadraticCost K kind WStar xMeas yMeas α ∧
      quadraticCost K kind (W k) xMeas yMeas α -
        quadraticCost K kind WStar xMeas yMeas α ≤
        ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k) +
          2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) *
            ‖paramPack (W 0) - paramPack WStar‖ * σMax ^ k := by
  have hfeasStar : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j) :=
    isConstrainedMinMaxStep_implies_edgeStayFeasible heq
  have hfeasW : ∀ k : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W k j) (xMeas m) (kStar m j) := fun k m j ↦
    Nat.rec (hW₀ m j)
      (fun n _ ↦ isConstrainedMinMaxStep_implies_edgeStayFeasible (htraj n) m j) k
  have hactStar : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (WStar j) (xMeas m) (kStar m j) :=
    fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex _ _ _ _).mp (hfeasStar m j)
  have hactW : ∀ k : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W k j) (xMeas m) (kStar m j) :=
    fun k m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex _ _ _ _).mp (hfeasW k m j)
  have hparam : ∀ k : ℕ,
      ‖paramPack (W k) - paramPack WStar‖ ≤ σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖ :=
    minmax_constrained_learning_contraction_of_tangent K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar hσ0
      (isTangentMetricUpperContracting_static K kind xMeas α kStar htang)
      hW₀ hfeasStar htraj
      (fun i ↦ (isConstrainedMinMaxStep_static_iff K kind xMeas yMeas α kStar i
        WStar WStar).mpr heq)
  intro k
  refine ⟨sub_nonneg.mpr (quadraticCost_le_of_constrained_equilibrium K kind xMeas yMeas α kStar
    heq (hfeasW k)), ?_⟩
  set v := paramPack (W k) - paramPack WStar
  let uStar : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 (fun m : Fin M ↦ α m * (networkEval K kind WStar (xMeas m) - yMeas m))
  have huStar_sq : ‖uStar‖ ^ 2 = 2 * quadraticCost K kind WStar xMeas yMeas α := by
    rw [quadraticCost_apply, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ m : Fin M, ‖uStar m‖ ^ 2) =
        ∑ m : Fin M, α m ^ 2 * (networkEval K kind WStar (xMeas m) - yMeas m) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [uStar, Real.norm_eq_abs, sq_abs]
      ring
    rw [hsum]
    ring
  have hdiff_net : ∀ m : Fin M,
      α m * (networkEval K kind (W k) (xMeas m) - yMeas m) =
        uStar m + featureMap K xMeas α kStar v m := fun m ↦ by
    simp only [uStar, featureMap_apply, v, inner_sub_right,
      inner_activationParamVec_eq_networkEval (hactW k m),
      inner_activationParamVec_eq_networkEval (hactStar m)]
    ring
  have hcost_diff :
      quadraticCost K kind (W k) xMeas yMeas α - quadraticCost K kind WStar xMeas yMeas α =
        ⟪uStar, featureMap K xMeas α kStar v⟫ +
          (1 / 2 : ℝ) * ‖featureMap K xMeas α kStar v‖ ^ 2 := by
    have hinner_eq : ⟪uStar, featureMap K xMeas α kStar v⟫ =
        ∑ m : Fin M, uStar m * featureMap K xMeas α kStar v m := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Real.inner_apply, mul_comm]
    rw [quadraticCost_apply, quadraticCost_apply, hinner_eq, EuclideanSpace.norm_sq_eq]
    have h1 :
        ∑ m : Fin M, α m ^ 2 * (networkEval K kind (W k) (xMeas m) - yMeas m) ^ 2 =
          ∑ m : Fin M, (uStar m + featureMap K xMeas α kStar v m) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [show α m ^ 2 * (networkEval K kind (W k) (xMeas m) - yMeas m) ^ 2 =
          (α m * (networkEval K kind (W k) (xMeas m) - yMeas m)) ^ 2 by ring, hdiff_net m]
    have h2 :
        ∑ m : Fin M, α m ^ 2 * (networkEval K kind WStar (xMeas m) - yMeas m) ^ 2 =
          ∑ m : Fin M, uStar m ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by simp only [uStar]; ring
    have h3 :
        ∑ m : Fin M, ‖featureMap K xMeas α kStar v m‖ ^ 2 =
          ∑ m : Fin M, featureMap K xMeas α kStar v m ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, h3, ← mul_sub, ← Finset.sum_sub_distrib]
    have h4 :
        ∑ m : Fin M, ((uStar m + featureMap K xMeas α kStar v m) ^ 2 - uStar m ^ 2) =
          ∑ m : Fin M, (2 * (uStar m * featureMap K xMeas α kStar v m) +
            featureMap K xMeas α kStar v m ^ 2) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hfeat_le : ‖featureMap K xMeas α kStar v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have hself : ⟪v, paramContractionOp K xMeas α kStar v⟫ =
        ‖v‖ ^ 2 - ‖featureMap K xMeas α kStar v‖ ^ 2 := by
      rw [paramContractionOp_eq_one_sub_adjoint_comp, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
        real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hop_v : ‖paramContractionOp K xMeas α kStar v‖ ≤ σMax * ‖v‖ :=
      paramContractionOp_norm_sub_le_of_tangent K kind xMeas α kStar hσ0 htang
        ((isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar 0 (W k)).mpr
          (hfeasW k))
        ((isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar 0 WStar).mpr
          hfeasStar)
    have hcs : -⟪v, paramContractionOp K xMeas α kStar v⟫ ≤ ‖v‖ ^ 2 :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by
        have h2 : σMax * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hσ1 (norm_nonneg _)
        nlinarith [norm_nonneg v, hop_v]))
    linarith
  have hv_sq : ‖v‖ ^ 2 ≤ ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k) := by
    have hsq : ‖v‖ ^ 2 ≤ (σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖) ^ 2 := by
      nlinarith [norm_nonneg v, norm_nonneg (paramPack (W 0) - paramPack WStar),
        pow_nonneg hσ0 k, hparam k]
    rwa [mul_pow, ← pow_mul, mul_comm k 2, mul_comm] at hsq
  have hinner_le : ⟪uStar, featureMap K xMeas α kStar v⟫ ≤
      2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) *
        ‖paramPack (W 0) - paramPack WStar‖ * σMax ^ k := by
    have hprod_sq : (‖uStar‖ * ‖featureMap K xMeas α kStar v‖) ^ 2 ≤
        (2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) * ‖v‖) ^ 2 := by
      rw [mul_pow, huStar_sq, mul_pow, mul_pow, Real.sq_sqrt (quadraticCost_nonneg ..)]
      nlinarith [quadraticCost_nonneg K kind WStar xMeas yMeas α, hfeat_le]
    have hprod : ‖uStar‖ * ‖featureMap K xMeas α kStar v‖ ≤
        2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) * ‖v‖ := by
      calc ‖uStar‖ * ‖featureMap K xMeas α kStar v‖
          = Real.sqrt ((‖uStar‖ * ‖featureMap K xMeas α kStar v‖) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) * ‖v‖) ^ 2) :=
            Real.sqrt_le_sqrt hprod_sq
        _ = 2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) * ‖v‖ :=
            Real.sqrt_sq (by positivity)
    calc ⟪uStar, featureMap K xMeas α kStar v⟫
        ≤ ‖uStar‖ * ‖featureMap K xMeas α kStar v‖ := real_inner_le_norm _ _
      _ ≤ 2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) * ‖v‖ := hprod
      _ ≤ 2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) *
            (σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖) :=
          mul_le_mul_of_nonneg_left (hparam k) (by positivity)
      _ = 2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) *
            ‖paramPack (W 0) - paramPack WStar‖ * σMax ^ k := by ring
  linarith

/-- Non-negative cost excess and quantitative exponential convergence bound for `quadraticCost`
relative to an arbitrary (possibly nonzero-cost) constrained equilibrium `WStar` when
`‖paramContractionOp K xMeas α kStar‖ ≤ σMax`. -/
theorem quadraticCost_sub_equilibrium_le (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax ≤ 1)
    (hop : ‖paramContractionOp K xMeas α kStar‖ ≤ σMax)
    {WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (heq : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar)
    {W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hW₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j))
    (htraj : ∀ i : ℕ, IsConstrainedMinMaxStep K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) :
    ∀ k : ℕ,
      0 ≤ quadraticCost K kind (W k) xMeas yMeas α -
        quadraticCost K kind WStar xMeas yMeas α ∧
      quadraticCost K kind (W k) xMeas yMeas α -
        quadraticCost K kind WStar xMeas yMeas α ≤
        ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k) +
          2 * Real.sqrt (quadraticCost K kind WStar xMeas yMeas α) *
            ‖paramPack (W 0) - paramPack WStar‖ * σMax ^ k :=
  quadraticCost_sub_equilibrium_le_of_tangent K kind xMeas yMeas α kStar hσ0 hσ1
    (fun W' _ ↦ isTangentMetricUpperContracting_of_opNorm_le K kind xMeas α kStar hop W')
    heq hW₀ htraj

/-- Tangent-subspace formulation of Theorem 2: global exponential
convergence, variational optimality, and equilibrium uniqueness for constrained MinMax learning
under `0 ≤ σMax < 1` and `IsTangentMetricUpperContracting` on `activeTangentSubspace`. -/
theorem minmax_constrained_learning_convergence_of_tangent (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (htang : ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W)) σMax) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j)) ∧
      (∀ W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j)) →
        (∀ i : ℕ, IsConstrainedMinMaxStep K kind
          (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) →
        (∀ k : ℕ,
          ‖paramPack (W k) - paramPack WStar‖ ≤
            σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖) ∧
        (quadraticCost K kind WStar xMeas yMeas α = 0 →
          ∀ k : ℕ,
            quadraticCost K kind (W k) xMeas yMeas α ≤
              ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k))) ∧
      (∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
        fixedPieceCost K xMeas yMeas α kStar (paramPack WStar) ≤
          fixedPieceCost K xMeas yMeas α kStar (paramPack W)) ∧
      (∀ WStat : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStat) = 0 →
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (WStat j) (xMeas m) (kStar m j)) →
        WStat = WStar) := by
  obtain ⟨WStar, ⟨hstepStar, hfeasStar⟩, huniq⟩ :=
    exists_unique_constrained_minmax_equilibrium_of_tangent K kind xMeas yMeas α kStar
      hσ0 hσ1 htang
  refine ⟨WStar, ⟨hstepStar, hfeasStar, ?_, ?_, ?_⟩, fun W' hW' ↦ huniq W' ⟨hW'.1, hW'.2.1⟩⟩
  · intro W hW₀ htraj
    have hparam := minmax_constrained_learning_contraction_of_tangent K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar hσ0
      (isTangentMetricUpperContracting_static K kind xMeas α kStar htang)
      hW₀ hfeasStar htraj
      (fun i ↦ (isConstrainedMinMaxStep_static_iff K kind xMeas yMeas α kStar i
        WStar WStar).mpr hstepStar)
    refine ⟨hparam, fun hzero k ↦ ?_⟩
    have hsub := (quadraticCost_sub_equilibrium_le_of_tangent K kind xMeas yMeas α kStar
      hσ0 hσ1.le htang hstepStar hW₀ htraj k).2
    rw [hzero, sub_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_mul, add_zero] at hsub
    exact hsub
  · exact fun _ hW ↦ fixedPieceCost_le_of_constrained_equilibrium K kind xMeas yMeas α kStar
      hstepStar hW
  · intro WStat hfderiv hfeasStat
    have hfix_unc := (fixedPieceUnconstrainedStep_eq_self_iff_fderiv_eq_zero K xMeas yMeas α kStar
      (paramPack WStat)).mpr hfderiv
    have hfeas_state := (isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar
      (0 + 1) WStat).mpr hfeasStat
    exact constrained_minmax_equilibrium_unique_of_tangent K kind xMeas yMeas α kStar hσ0 hσ1 htang
      ((isConstrainedMinMaxStep_iff ..).mpr
        ⟨∅, fun _ ↦ 0, (isConstrainedStep_iff _ _ _ _ _ _ ∅ (fun _ ↦ 0)).mpr
          ⟨by simp [hfix_unc], hfeas_state, fun _ hl ↦ absurd hl (Finset.notMem_empty _),
            fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩)
      hstepStar

/-- Theorem 2 (`\label{th:1Dv2dis}`, global exponential convergence of constrained MinMax learning)
for static measurements `(xMeas, yMeas, α)` with `0 ≤ σMax < 1` and
`‖paramContractionOp K xMeas α kStar‖ ≤ σMax`. -/
theorem minmax_constrained_learning_convergence (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (hop : ‖paramContractionOp K xMeas α kStar‖ ≤ σMax) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j)) ∧
      (∀ W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j)) →
        (∀ i : ℕ, IsConstrainedMinMaxStep K kind
          (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) →
        (∀ k : ℕ,
          ‖paramPack (W k) - paramPack WStar‖ ≤
            σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖) ∧
        (quadraticCost K kind WStar xMeas yMeas α = 0 →
          ∀ k : ℕ,
            quadraticCost K kind (W k) xMeas yMeas α ≤
              ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k))) ∧
      (∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
        fixedPieceCost K xMeas yMeas α kStar (paramPack WStar) ≤
          fixedPieceCost K xMeas yMeas α kStar (paramPack W)) ∧
      (∀ WStat : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStat) = 0 →
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (WStat j) (xMeas m) (kStar m j)) →
        WStat = WStar) :=
  minmax_constrained_learning_convergence_of_tangent K kind xMeas yMeas α kStar hσ0 hσ1
    fun W _ ↦ isTangentMetricUpperContracting_of_opNorm_le K kind xMeas α kStar hop W

/-- Gram-space formulation of Theorem 2 (`\label{th:1Dv2dis}`, `eq:ii1al`): when `featureMap` is
injective and the measurement-space contraction matrix ${\bf I} - {\bf K}$ has Euclidean operator
norm at most `σMax < 1`, global exponential convergence and equilibrium uniqueness hold in parameter
space. -/
theorem minmax_constrained_learning_convergence_of_gram (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ0 : 0 ≤ σMax) (hσ1 : σMax < 1)
    (hinj : Function.Injective (featureMap K xMeas α kStar))
    (hmat : ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ σMax) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j)) ∧
      (∀ W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j)) →
        (∀ i : ℕ, IsConstrainedMinMaxStep K kind
          (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) →
        (∀ k : ℕ,
          ‖paramPack (W k) - paramPack WStar‖ ≤
            σMax ^ k * ‖paramPack (W 0) - paramPack WStar‖) ∧
        (quadraticCost K kind WStar xMeas yMeas α = 0 →
          ∀ k : ℕ,
            quadraticCost K kind (W k) xMeas yMeas α ≤
              ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * σMax ^ (2 * k))) ∧
      (∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
        fixedPieceCost K xMeas yMeas α kStar (paramPack WStar) ≤
          fixedPieceCost K xMeas yMeas α kStar (paramPack W)) ∧
      (∀ WStat : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStat) = 0 →
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (WStat j) (xMeas m) (kStar m j)) →
        WStat = WStar) :=
  minmax_constrained_learning_convergence K kind xMeas yMeas α kStar hσ0 hσ1
    ((paramContractionOp_opNorm_le_gram_of_injective K xMeas α kStar hinj).trans hmat)

/-- Measurement-error exponential convergence (`\label{th:1Dv2dis}`, `eq:ii1al`) for constrained
MinMax learning trajectories when unconstrained steps remain edge-feasible (`EdgeStayFeasible`)
along the trajectory: $V(\hat{\bf W}^k) \le \sigma_{\max}^{2k} V(\hat{\bf W}^0)$ for all
$k \in \mathbb{N}$. -/
theorem minmax_measurement_error_convergence_of_constrained_unconstrained (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hmat : ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ σMax)
    (W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact₀ : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W 0 j) (xMeas m) (kStar m j))
    (hunc_feas : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (unconstrainedGradStep K kind xMeas yMeas α kStar (W i) j)
        (xMeas m) (kStar m j))
    (htraj : ∀ i : ℕ, IsConstrainedMinMaxStep K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) :
    ∀ k : ℕ,
      quadraticCost K kind (W k) xMeas yMeas α ≤
        σMax ^ (2 * k) * quadraticCost K kind (W 0) xMeas yMeas α := by
  have hact : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j) := fun i ↦ by
    cases i with
    | zero => exact hact₀
    | succ i => exact isConstrainedMinMaxStep_implies_isActiveBasicIndex (htraj i)
  have hstep : ∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i) :=
    fun i ↦ isConstrainedMinMaxStep_eq_unconstrainedGradStep_of_feasible
      (hact i) (hunc_feas i) (htraj i)
  exact minmax_measurement_error_convergence K kind xMeas yMeas α kStar hσ hmat W hact hstep

/-- Two-sided parameter-space exponential contraction/expansion rate (`\label{th:1Dv2dis}`,
`eq:Oii`) for unconstrained active-piece-preserving MinMax learning trajectories when
$\sigma_{\min} \|v\| \le \|P v\| \le \sigma_{\max} \|v\|$ for all $v$. -/
theorem minmax_unconstrained_learning_two_sided_rate (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMin σMax : ℝ} (hσMin : 0 ≤ σMin) (hσMax : 0 ≤ σMax)
    (hbounds : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      σMin * ‖v‖ ≤ ‖paramContractionOp K xMeas α kStar v‖ ∧
      ‖paramContractionOp K xMeas α kStar v‖ ≤ σMax * ‖v‖)
    {W₁ W₂ : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hact₁ : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W₁ i j) (xMeas m) (kStar m j))
    (hact₂ : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W₂ i j) (xMeas m) (kStar m j))
    (htraj₁ : ∀ i : ℕ,
      W₁ (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W₁ i))
    (htraj₂ : ∀ i : ℕ,
      W₂ (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W₂ i)) :
    ∀ k : ℕ,
      σMin ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ ≤
        ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ∧
      ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤
        σMax ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ := by
  have hone : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      ⟪v, Matrix.toEuclideanLin (1 : Matrix (ParamIdx K N) (ParamIdx K N) ℝ) v⟫ = ‖v‖ ^ 2 :=
    fun v ↦ by
      rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hnorm : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      Real.sqrt ⟪v, Matrix.toEuclideanLin
        (1 : Matrix (ParamIdx K N) (ParamIdx K N) ℝ) v⟫ = ‖v‖ :=
    fun v ↦ by rw [hone v, Real.sqrt_sq (norm_nonneg v)]
  have hmetric := discrete_unconstrained_metric_lower_bound
    (M := fun _ ↦ (1 : Matrix (ParamIdx K N) (ParamIdx K N) ℝ))
    (f := fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v)
    (g := edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
    (J := fun _ ↦ (paramContractionOp K xMeas α kStar :
      EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N)))
    (b := fun _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar 0)
    (A := fun _ ↦ ∅)
    hσMin hσMax (fun _ ↦ Matrix.PosDef.one.posSemidef)
    (fun _ x ↦ by
      have hsub := fixedPieceUnconstrainedStep_sub K xMeas yMeas α kStar x 0
      rw [sub_zero] at hsub
      exact eq_add_of_sub_eq hsub)
    (fun i ↦ (isTangentMetricContracting_iff _ _ _ i _ σMin σMax).mpr fun dx _ ↦ by
      rw [hone, hone]
      change σMin ^ 2 * ‖dx‖ ^ 2 ≤ ‖paramContractionOp K xMeas α kStar dx‖ ^ 2 ∧
        ‖paramContractionOp K xMeas α kStar dx‖ ^ 2 ≤ σMax ^ 2 * ‖dx‖ ^ 2
      obtain ⟨hlo, hhi⟩ := hbounds dx
      have hsq_lo : (σMin * ‖dx‖) ^ 2 ≤ ‖paramContractionOp K xMeas α kStar dx‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hσMin (norm_nonneg dx)) hlo 2
      have hsq_hi : ‖paramContractionOp K xMeas α kStar dx‖ ^ 2 ≤ (σMax * ‖dx‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hhi 2
      rw [mul_pow] at hsq_lo hsq_hi
      exact ⟨hsq_lo, hsq_hi⟩)
    (x₁ := fun i ↦ paramPack (W₁ i)) (x₂ := fun i ↦ paramPack (W₂ i))
    (fun i ↦ by
      rw [htraj₁ i]
      exact paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar
        (W₁ i) (hact₁ i))
    (fun i ↦ by
      rw [htraj₂ i]
      exact paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar
        (W₂ i) (hact₂ i))
    (fun i ↦ (mem_activeTangentSubspace_iff _ i _ _).mpr fun _ hl ↦
      absurd hl (Finset.notMem_empty _))
  intro k
  simpa only [hnorm] using hmetric k

end EquilibriumAndConvergence

section StepSizeCorollaries

variable {N J M : ℕ}

/-- Global non-expansiveness of constrained MinMax learning under the sharp step-size bound
$0 \le \alpha_m(i)$ and $\alpha_m(i) \|{\bf x}_m^i\| \le \frac{1}{\sqrt{M J}}$. -/
theorem minmax_constrained_learning_nonexpansive_of_stepSize (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hα : ∀ i : ℕ, ∀ m : Fin M, 0 ≤ α i m ∧ α i m * ‖xMeas i m‖ ≤ 1 / Real.sqrt (M * J))
    {W₁ W₂ : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hW₁₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₁ 0 j) (xMeas 0 m) (kStar m j))
    (hW₂₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₂ 0 j) (xMeas 0 m) (kStar m j))
    (htraj₁ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₁ i) (W₁ (i + 1)))
    (htraj₂ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₂ i) (W₂ (i + 1))) :
    ∀ k : ℕ, ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤ ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ := by
  have hle := minmax_constrained_learning_contraction K kind xMeas yMeas α kStar zero_le_one
    (fun i ↦ paramContractionOp_opNorm_le_one_of_stepSize K (xMeas i) (α i) kStar (hα i))
    hW₁₀ hW₂₀ htraj₁ htraj₂
  intro k; simpa only [one_pow, one_mul] using hle k

/-- Strict exponential convergence of constrained MinMax learning
combining the step-size bound $0 \le \alpha_m$, $\alpha_m \|{\bf x}_m\| \le \frac{1}{\sqrt{M J}}$
and Gram lower bound $\mu_{\min} \|v\|^2 \le \|\Phi v\|^2$ ($0 < \mu_{\min} \le 1$). -/
theorem minmax_constrained_learning_of_stepSize (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {μMin : ℝ} (hμ0 : 0 < μMin) (hμ1 : μMin ≤ 1)
    (hα : ∀ m : Fin M, 0 ≤ α m ∧ α m * ‖xMeas m‖ ≤ 1 / Real.sqrt (M * J))
    (hlower : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      μMin * ‖v‖ ^ 2 ≤ ‖featureMap K xMeas α kStar v‖ ^ 2) :
    ∃! WStar : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 WStar WStar ∧
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j)) ∧
      (∀ W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j)) →
        (∀ i : ℕ, IsConstrainedMinMaxStep K kind
          (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1))) →
        (∀ k : ℕ,
          ‖paramPack (W k) - paramPack WStar‖ ≤
            (1 - μMin) ^ k * ‖paramPack (W 0) - paramPack WStar‖) ∧
        (quadraticCost K kind WStar xMeas yMeas α = 0 →
          ∀ k : ℕ,
            quadraticCost K kind (W k) xMeas yMeas α ≤
              ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * (1 - μMin) ^ (2 * k))) ∧
      (∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (W j) (xMeas m) (kStar m j)) →
        fixedPieceCost K xMeas yMeas α kStar (paramPack WStar) ≤
          fixedPieceCost K xMeas yMeas α kStar (paramPack W)) ∧
      (∀ WStat : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
        fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStat) = 0 →
        (∀ m : Fin M, ∀ j : Fin J,
          EdgeStayFeasible (kind j) (WStat j) (xMeas m) (kStar m j)) →
        WStat = WStar) := by
  have hsum : (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) ≤ 1 := by
    by_cases hMJ : M = 0 ∨ J = 0
    · rcases hMJ with rfl | rfl <;> simp
    · push Not at hMJ
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMJ.1)
      have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMJ.2)
      have hsum_eq : (J : ℝ) * (∑ _m : Fin M, (1 : ℝ) / ((M : ℝ) * (J : ℝ))) = 1 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, mul_comm (J : ℝ) (M : ℝ),
          mul_one_div_cancel (mul_pos hM_pos hJ_pos).ne']
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hJ_pos.le).trans_eq
        hsum_eq
      have hsq : (α m * ‖xMeas m‖) ^ 2 ≤ (1 / Real.sqrt (M * J)) ^ 2 := by
        nlinarith [mul_nonneg (hα m).1 (norm_nonneg (xMeas m)), (hα m).2]
      rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
  have hop_top := paramContractionOp_strict_contraction_of_gram_lower K xMeas α kStar ⊤
    (fun _ _ ↦ trivial) hμ1 fun v _ ↦ ⟨hlower v, by
      have hq := (paramContractionOp_quad_nonneg_and_le_of_stepSize_sum K xMeas α kStar hsum v).1
      rw [paramContractionOp_eq_one_sub_adjoint_comp, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_self_eq_norm_sq,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hq
      linarith⟩
  exact minmax_constrained_learning_convergence K kind xMeas yMeas α kStar (sub_nonneg.mpr hμ1)
    (sub_lt_self 1 hμ0) ((ContinuousLinearMap.opNorm_le_iff (sub_nonneg.mpr hμ1)).mpr fun v ↦
      hop_top v trivial)

end StepSizeCorollaries

end Papers.arxiv_2306_09253
