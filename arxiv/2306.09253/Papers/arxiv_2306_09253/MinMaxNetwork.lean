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

public import Papers.arxiv_2306_09253.Defs
public import Papers.arxiv_2306_09253.ConstrainedStep
public import Papers.arxiv_2306_09253.ConstrainedContraction
public import Papers.arxiv_2306_09253.MinMaxSpectralConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constrained MinMax Network Dynamics, Contraction, and Topology Invariance

This module formalizes the edge-constrained MinMax parameter learning dynamics
(`eq:learning1Dv2`, `eq:xkxkdisx`), parameter-space contraction (Theorem 2),
and basic-neuron creation and pruning invariances from Section 3 of Lohmiller,
Gassert, and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.IsConstrainedMinMaxStep`, `isConstrainedMinMaxStep_iff`,
  `isConstrainedMinMaxStep_implies_edgeStayFeasible`,
  `isConstrainedMinMaxStep_implies_isActiveBasicIndex`, and
  `isConstrainedMinMaxStep_eq_unconstrainedGradStep_of_feasible`: edge-constrained MinMax
  parameter update dynamics (`eq:learning1Dv2`, `eq:xkxkdisx`) and reduction to
  `unconstrainedGradStep` when unconstrained updates remain edge-feasible.
- `Papers.arxiv_2306_09253.edgeConstraintNormal_static`, `isConstrainedMinMaxStep_static_iff`,
  and `hasFDerivAt_fixedPieceUnconstrainedStep`: static-measurement invariance and Fréchet
  derivative of the fixed-piece unconstrained update.
- `Papers.arxiv_2306_09253.minmax_constrained_learning_contraction`,
  `minmax_constrained_learning_contraction_switching`, and
  `minmax_constrained_learning_contraction_of_tangent`: parameter-space exponential contraction
  for fixed-piece, switching-piece, and tangent-subspace constrained MinMax trajectories.
- `Papers.arxiv_2306_09253.neuronEval_snoc_duplicate`, `neuronEval_snoc_inactive`, and
  `networkEval_snoc_zero_neuron`: invariance of neuron and network evaluations under basic-neuron
  duplication, inactive basic-neuron pruning, and zero-weight neuron creation or pruning.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section ConstrainedMinMaxDynamics

variable {N J M : ℕ}

/-- Constrained MinMax parameter update step (`eq:learning1Dv2`, `eq:xkxkdisx`):
$\hat{\bf W}^{i+1} = \hat{\bf W}^i - \frac{\partial V}{\partial \hat{\bf W}} +
\sum_{l \in \mathcal{A}} \lambda_l {\bf g}_l(i+1)$ subject to the edge-staying linear
inequality constraints (`eq:xkxkdisx`), active-set equality, and $\lambda_l \le 0$. -/
def IsConstrainedMinMaxStep (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (i : ℕ) (W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) : Prop :=
  ∃ (A : Finset (EdgeConstraintIdx K M kStar)) (lam : EdgeConstraintIdx K M kStar → ℝ),
    IsConstrainedStep
      (fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v)
      (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i
      (paramPack W) (paramPack WNext) A lam

@[simp]
theorem isConstrainedMinMaxStep_iff (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (i : ℕ) (W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W WNext ↔
      ∃ (A : Finset (EdgeConstraintIdx K M kStar)) (lam : EdgeConstraintIdx K M kStar → ℝ),
        IsConstrainedStep
          (fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v)
          (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i
          (paramPack W) (paramPack WNext) A lam :=
  Iff.rfl

/-- Every constrained MinMax update step preserves `EdgeStayFeasible` (`eq:xkxkdisx`) at `i + 1`. -/
theorem isConstrainedMinMaxStep_implies_edgeStayFeasible {K : Fin J → ℕ}
    {kind : Fin J → NeuronKind} {xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1))}
    {yMeas α : ℕ → Fin M → ℝ} {kStar : Fin M → (j : Fin J) → Fin (K j)} {i : ℕ}
    {W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W WNext) :
    ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (WNext j) (xMeas (i + 1) m) (kStar m j) :=
  let ⟨A, lam, hs⟩ := hstep
  (isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar (i + 1) WNext).mp
    ((isConstrainedStep_iff _ _ _ _ _ _ A lam).mp hs).2.1

/-- Every constrained MinMax update step preserves active basic-neuron selection at `i + 1`. -/
theorem isConstrainedMinMaxStep_implies_isActiveBasicIndex {K : Fin J → ℕ}
    [∀ j, NeZero (K j)] {kind : Fin J → NeuronKind}
    {xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1))}
    {yMeas α : ℕ → Fin M → ℝ} {kStar : Fin M → (j : Fin J) → Fin (K j)} {i : ℕ}
    {W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hstep : IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W WNext) :
    ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (WNext j) (xMeas (i + 1) m) (kStar m j) :=
  let ⟨A, lam, hs⟩ := hstep
  (isFeasibleState_edgeConstraintNormal_iff_isActive K kind xMeas kStar (i + 1) WNext).mp
    ((isConstrainedStep_iff _ _ _ _ _ _ A lam).mp hs).2.1

/-- When `W` has active indices `kStar` at `xMeas i` and the unconstrained gradient step remains
`EdgeStayFeasible` at `xMeas (i + 1)`, any constrained MinMax step coincides with
`unconstrainedGradStep`. -/
theorem isConstrainedMinMaxStep_eq_unconstrainedGradStep_of_feasible {K : Fin J → ℕ}
    [∀ j, NeZero (K j)] {kind : Fin J → NeuronKind}
    {xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1))}
    {yMeas α : ℕ → Fin M → ℝ} {kStar : Fin M → (j : Fin J) → Fin (K j)} {i : ℕ}
    {W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hact : ∀ m : Fin M, ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) (xMeas i m) (kStar m j))
    (hunc_feas : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (unconstrainedGradStep K kind (xMeas i) (yMeas i) (α i) kStar W j)
        (xMeas (i + 1) m) (kStar m j))
    (hstep : IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W WNext) :
    WNext = unconstrainedGradStep K kind (xMeas i) (yMeas i) (α i) kStar W := by
  rcases hstep with ⟨A, lam, hs⟩
  have hunc : IsConstrainedStep
      (fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v)
      (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i (paramPack W)
      (paramPack (unconstrainedGradStep K kind (xMeas i) (yMeas i) (α i) kStar W))
      ∅ (fun _ ↦ 0) := by
    rw [isConstrainedStep_iff]
    refine ⟨?_, ?_, fun _ hl ↦ absurd hl (Finset.notMem_empty _),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    · simp only [Finset.sum_empty, add_zero]
      exact paramPack_unconstrainedGradStep_eq_fixedPiece K kind (xMeas i) (yMeas i) (α i)
        kStar W hact
    · exact (isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar (i + 1) _).mpr hunc_feas
  simpa only [paramUnpack_paramPack] using
    congr_arg paramUnpack (isConstrainedStep_unique_of_same_input hs hunc)

/-- For static measurement inputs `fun _ ↦ xMeas`, the edge-staying constraint normal at time `i`
coincides with the edge-staying constraint normal at time `0`. -/
theorem edgeConstraintNormal_static (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ) :
    edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar i =
      edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 := by
  funext l
  suffices h : ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar i l -
      edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 l,
      edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar i l -
      edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 l⟫ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp h)
  rw [inner_sub_left, inner_edgeConstraintNormal, inner_edgeConstraintNormal, sub_self]

/-- For static measurements, targets, and weights, `IsConstrainedMinMaxStep` at step `i` is
equivalent to `IsConstrainedMinMaxStep` at step `0`. -/
theorem isConstrainedMinMaxStep_static_iff (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    (W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar i W WNext ↔
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 W WNext := by
  have hg : edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar =
      fun _ ↦ edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 :=
    funext (edgeConstraintNormal_static K kind xMeas kStar)
  rw [isConstrainedMinMaxStep_iff, isConstrainedMinMaxStep_iff]
  nth_rw 1 [hg]
  nth_rw 2 [hg]
  simp only [isConstrainedStep_iff, isFeasibleState_iff, mem_activeConstraints_iff,
    linearConstraintVal_apply]

end ConstrainedMinMaxDynamics

section ParameterSpaceContraction

variable {N J M : ℕ}

/-- The Fréchet derivative of the affine fixed-piece unconstrained update
`fixedPieceUnconstrainedStep` at any point `v` is the linear contraction operator
`paramContractionOp`. -/
theorem hasFDerivAt_fixedPieceUnconstrainedStep (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    HasFDerivAt (fixedPieceUnconstrainedStep K xMeas yMeas α kStar)
      (paramContractionOp K xMeas α kStar) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, show (fun h ↦
      fixedPieceUnconstrainedStep K xMeas yMeas α kStar (v + h) -
        fixedPieceUnconstrainedStep K xMeas yMeas α kStar v -
        paramContractionOp K xMeas α kStar h) = 0 from by
    ext h p; rw [fixedPieceUnconstrainedStep_sub, add_sub_cancel_left, sub_self]; rfl]
  exact Asymptotics.isLittleO_zero _ _

/-- Theorem 2 (`\label{th:1Dv2dis}`, parameter-space exponential contraction for possibly
time-varying measurements): under `0 ≤ σMax` and `‖paramContractionOp K (xMeas i) (α i) kStar‖ ≤
σMax`, any two edge-feasible constrained MinMax trajectories `W₁, W₂` satisfy
$\|\mathrm{pack}({\bf W}_1^k) - \mathrm{pack}({\bf W}_2^k)\| \le \sigma_{\max}^k
\|\mathrm{pack}({\bf W}_1^0) - \mathrm{pack}({\bf W}_2^0)\|$. -/
theorem minmax_constrained_learning_contraction (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hop : ∀ i : ℕ, ‖paramContractionOp K (xMeas i) (α i) kStar‖ ≤ σMax)
    {W₁ W₂ : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hW₁₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₁ 0 j) (xMeas 0 m) (kStar m j))
    (hW₂₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₂ 0 j) (xMeas 0 m) (kStar m j))
    (htraj₁ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₁ i) (W₁ (i + 1)))
    (htraj₂ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₂ i) (W₂ (i + 1))) :
    ∀ k : ℕ, ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤
      σMax ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ :=
  discrete_constrained_contraction_of_opNorm_le hσ
    (fun i z _ ↦ HasFDerivAt.differentiableAt
      (hasFDerivAt_fixedPieceUnconstrainedStep K (xMeas i) (yMeas i) (α i) kStar z))
    (fun i z _ ↦ by
      rw [HasFDerivAt.fderiv
        (hasFDerivAt_fixedPieceUnconstrainedStep K (xMeas i) (yMeas i) (α i) kStar z)]
      exact hop i)
    ((isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar 0 (W₁ 0)).mpr hW₁₀)
    ((isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar 0 (W₂ 0)).mpr hW₂₀)
    (fun i ↦ (isConstrainedMinMaxStep_iff K kind xMeas yMeas α kStar i
      (W₁ i) (W₁ (i + 1))).mp (htraj₁ i))
    (fun i ↦ (isConstrainedMinMaxStep_iff K kind xMeas yMeas α kStar i
      (W₂ i) (W₂ (i + 1))).mp (htraj₂ i))

private lemma constrained_minmax_step_norm_sub_le (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    {σMax : ℝ} (hop : ‖paramContractionOp K (xMeas i) (α i) kStar‖ ≤ σMax)
    {W₁ W₂ W₁Next W₂Next : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (h₁ : IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W₁ W₁Next)
    (h₂ : IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i W₂ W₂Next) :
    ‖paramPack W₁Next - paramPack W₂Next‖ ≤ σMax * ‖paramPack W₁ - paramPack W₂‖ := by
  rcases h₁ with ⟨_, _, hs₁⟩
  rcases h₂ with ⟨_, _, hs₂⟩
  have hstep := isConstrainedStep_norm_sub_le (f :=
    fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v) hs₁ hs₂
  rw [fixedPieceUnconstrainedStep_sub] at hstep
  exact hstep.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))

/-- Switching-piece extension of Theorem 2: parameter-space exponential
contraction for constrained MinMax trajectories under time-varying active index selections
`kStar : ℕ → Fin M → (j : Fin J) → Fin (K j)` (allowing transitions across boundary
intersections) whenever `0 ≤ σMax` and `‖paramContractionOp K (xMeas i) (α i) (kStar i)‖ ≤ σMax`
for all `i`. -/
theorem minmax_constrained_learning_contraction_switching (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : ℕ → Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hop : ∀ i : ℕ, ‖paramContractionOp K (xMeas i) (α i) (kStar i)‖ ≤ σMax)
    {W₁ W₂ : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (htraj₁ : ∀ i : ℕ,
      IsConstrainedMinMaxStep K kind xMeas yMeas α (kStar i) i (W₁ i) (W₁ (i + 1)))
    (htraj₂ : ∀ i : ℕ,
      IsConstrainedMinMaxStep K kind xMeas yMeas α (kStar i) i (W₂ i) (W₂ (i + 1))) :
    ∀ k : ℕ, ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤
      σMax ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    exact (constrained_minmax_step_norm_sub_le K kind xMeas yMeas α (kStar k) k
      (hop k) (htraj₁ k) (htraj₂ k)).trans
      ((mul_le_mul_of_nonneg_left ih hσ).trans_eq (by ring))

/-- Tangent-subspace formulation of Theorem 2: parameter-space exponential
contraction when `paramContractionOp` satisfies `IsTangentMetricUpperContracting` on
`activeTangentSubspace` along every feasible weight configuration. -/
theorem minmax_constrained_learning_contraction_of_tangent (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (htang : ∀ i : ℕ, ∀ W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)),
      (∀ m : Fin M, ∀ j : Fin J,
        EdgeStayFeasible (kind j) (W j) (xMeas i m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind xMeas kStar) (fun _ ↦ 1)
        (paramContractionOp K (xMeas i) (α i) kStar :
          EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N))
        i (activeConstraints (edgeConstraintNormal K kind xMeas kStar)
          (fun _ _ ↦ 0) i (paramPack W)) σMax)
    {W₁ W₂ : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    (hW₁₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₁ 0 j) (xMeas 0 m) (kStar m j))
    (hW₂₀ : ∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (W₂ 0 j) (xMeas 0 m) (kStar m j))
    (htraj₁ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₁ i) (W₁ (i + 1)))
    (htraj₂ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind xMeas yMeas α kStar i (W₂ i) (W₂ (i + 1))) :
    ∀ k : ℕ, ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤
      σMax ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖ := by
  refine discrete_constrained_contraction hσ
    (fun i z _ ↦ HasFDerivAt.differentiableAt
      (hasFDerivAt_fixedPieceUnconstrainedStep K (xMeas i) (yMeas i) (α i) kStar z))
    (fun i z hz ↦ ?_)
    ((isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar 0 (W₁ 0)).mpr hW₁₀)
    ((isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar 0 (W₂ 0)).mpr hW₂₀)
    (fun i ↦ (isConstrainedMinMaxStep_iff K kind xMeas yMeas α kStar i
      (W₁ i) (W₁ (i + 1))).mp (htraj₁ i))
    (fun i ↦ (isConstrainedMinMaxStep_iff K kind xMeas yMeas α kStar i
      (W₂ i) (W₂ (i + 1))).mp (htraj₂ i))
  have htanW := htang i (paramUnpack z)
    ((isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar i (paramUnpack z)).mp
      (by simpa only [paramPack_paramUnpack] using hz))
  rw [paramPack_paramUnpack] at htanW
  rwa [HasFDerivAt.fderiv
    (hasFDerivAt_fixedPieceUnconstrainedStep K (xMeas i) (yMeas i) (α i) kStar z)]

end ParameterSpaceContraction

section TopologyCreationAndPruning

variable {N J : ℕ}

/-- Duplicating any basic neuron `w k₀` in a `min` or `max` neuron leaves `neuronEval`
invariant. -/
theorem neuronEval_snoc_duplicate {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (k₀ : Fin K)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    neuronEval kind (Fin.snoc w (w k₀)) x = neuronEval kind w x := by
  let w' : Fin (K + 1) → EuclideanSpace ℝ (Fin (N + 1)) := Fin.snoc w (w k₀)
  have hcast : ∀ k : Fin K, w' k.castSucc = w k :=
    Fin.snoc_castSucc (α := fun _ ↦ EuclideanSpace ℝ (Fin (N + 1))) (p := w) (x := w k₀)
  have hlast : w' (Fin.last K) = w k₀ :=
    Fin.snoc_last (α := fun _ ↦ EuclideanSpace ℝ (Fin (N + 1))) (p := w) (x := w k₀)
  change neuronEval kind w' x = neuronEval kind w x
  cases kind
  · rw [neuronEval_minNeuron, neuronEval_minNeuron]
    refine le_antisymm
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    · exact (Finset.inf'_le (fun r : Fin (K + 1) ↦ ⟪x, w' r⟫)
        (Finset.mem_univ k.castSucc)).trans_eq (congr_arg (⟪x, ·⟫) (hcast k))
    · refine Fin.lastCases
        (motive := fun k : Fin (K + 1) ↦
          (Finset.univ.inf' Finset.univ_nonempty fun r : Fin K ↦ ⟪x, w r⟫) ≤ ⟪x, w' k⟫)
        ?_ (fun k' ↦ ?_) k
      · exact (Finset.inf'_le (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k₀)).trans_eq
          (congr_arg (⟪x, ·⟫) hlast).symm
      · exact (Finset.inf'_le (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k')).trans_eq
          (congr_arg (⟪x, ·⟫) (hcast k')).symm
  · rw [neuronEval_maxNeuron, neuronEval_maxNeuron]
    refine le_antisymm
      ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
      ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    · refine Fin.lastCases
        (motive := fun k : Fin (K + 1) ↦
          ⟪x, w' k⟫ ≤ Finset.univ.sup' Finset.univ_nonempty fun r : Fin K ↦ ⟪x, w r⟫)
        ?_ (fun k' ↦ ?_) k
      · exact (congr_arg (⟪x, ·⟫) hlast).trans_le
          (Finset.le_sup' (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k₀))
      · exact (congr_arg (⟪x, ·⟫) (hcast k')).trans_le
          (Finset.le_sup' (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k'))
    · exact (congr_arg (⟪x, ·⟫) (hcast k)).symm.trans_le
        (Finset.le_sup' (fun r : Fin (K + 1) ↦ ⟪x, w' r⟫) (Finset.mem_univ k.castSucc))

/-- Appending (or pruning) a basic neuron `wNew` that never improves upon `neuronEval kind w x`
at `x` leaves `neuronEval` invariant. -/
theorem neuronEval_snoc_inactive {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (wNew : EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1)))
    (hinactive : match kind with
      | .minNeuron => neuronEval .minNeuron w x ≤ ⟪x, wNew⟫
      | .maxNeuron => ⟪x, wNew⟫ ≤ neuronEval .maxNeuron w x) :
    neuronEval kind (Fin.snoc w wNew) x = neuronEval kind w x := by
  let w' : Fin (K + 1) → EuclideanSpace ℝ (Fin (N + 1)) := Fin.snoc w wNew
  have hcast : ∀ k : Fin K, w' k.castSucc = w k :=
    Fin.snoc_castSucc (α := fun _ ↦ EuclideanSpace ℝ (Fin (N + 1))) (p := w) (x := wNew)
  have hlast : w' (Fin.last K) = wNew :=
    Fin.snoc_last (α := fun _ ↦ EuclideanSpace ℝ (Fin (N + 1))) (p := w) (x := wNew)
  change neuronEval kind w' x = neuronEval kind w x
  cases kind
  · dsimp only at hinactive
    rw [neuronEval_minNeuron] at hinactive
    rw [neuronEval_minNeuron, neuronEval_minNeuron]
    refine le_antisymm
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    · exact (Finset.inf'_le (fun r : Fin (K + 1) ↦ ⟪x, w' r⟫)
        (Finset.mem_univ k.castSucc)).trans_eq (congr_arg (⟪x, ·⟫) (hcast k))
    · refine Fin.lastCases
        (motive := fun k : Fin (K + 1) ↦
          (Finset.univ.inf' Finset.univ_nonempty fun r : Fin K ↦ ⟪x, w r⟫) ≤ ⟪x, w' k⟫)
        ?_ (fun k' ↦ ?_) k
      · exact hinactive.trans_eq (congr_arg (⟪x, ·⟫) hlast).symm
      · exact (Finset.inf'_le (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k')).trans_eq
          (congr_arg (⟪x, ·⟫) (hcast k')).symm
  · dsimp only at hinactive
    rw [neuronEval_maxNeuron] at hinactive
    rw [neuronEval_maxNeuron, neuronEval_maxNeuron]
    refine le_antisymm
      ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
      ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    · refine Fin.lastCases
        (motive := fun k : Fin (K + 1) ↦
          ⟪x, w' k⟫ ≤ Finset.univ.sup' Finset.univ_nonempty fun r : Fin K ↦ ⟪x, w r⟫)
        ?_ (fun k' ↦ ?_) k
      · exact (congr_arg (⟪x, ·⟫) hlast).trans_le hinactive
      · exact (congr_arg (⟪x, ·⟫) (hcast k')).trans_le
          (Finset.le_sup' (fun r : Fin K ↦ ⟪x, w r⟫) (Finset.mem_univ k'))
    · exact (congr_arg (⟪x, ·⟫) (hcast k)).symm.trans_le
        (Finset.le_sup' (fun r : Fin (K + 1) ↦ ⟪x, w' r⟫) (Finset.mem_univ k.castSucc))

private lemma neuronEval_cast {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] (hK : K₁ = K₂)
    (kind : NeuronKind) (w₁ : Fin K₁ → EuclideanSpace ℝ (Fin (N + 1)))
    (w₂ : Fin K₂ → EuclideanSpace ℝ (Fin (N + 1)))
    (hw : ∀ k : Fin K₁, w₁ k = w₂ ⟨k.val, hK ▸ k.isLt⟩)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    neuronEval kind w₁ x = neuronEval kind w₂ x := by
  cases kind
  · rw [neuronEval_minNeuron, neuronEval_minNeuron]
    refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun k₂ _ ↦ ?_)
      ((Finset.le_inf'_iff _ _).mpr fun k₁ _ ↦ ?_)
    · have hk_eq : w₁ ⟨k₂.val, hK.symm ▸ k₂.isLt⟩ = w₂ k₂ :=
        (hw ⟨k₂.val, hK.symm ▸ k₂.isLt⟩).trans (congr_arg w₂ (Fin.ext rfl))
      exact (Finset.inf'_le (fun r : Fin K₁ ↦ ⟪x, w₁ r⟫)
        (Finset.mem_univ ⟨k₂.val, hK.symm ▸ k₂.isLt⟩)).trans_eq (congr_arg (⟪x, ·⟫) hk_eq)
    · exact (Finset.inf'_le (fun r : Fin K₂ ↦ ⟪x, w₂ r⟫)
        (Finset.mem_univ ⟨k₁.val, hK ▸ k₁.isLt⟩)).trans_eq (congr_arg (⟪x, ·⟫) (hw k₁)).symm
  · rw [neuronEval_maxNeuron, neuronEval_maxNeuron]
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun k₁ _ ↦ ?_)
      ((Finset.sup'_le_iff _ _).mpr fun k₂ _ ↦ ?_)
    · exact (congr_arg (⟪x, ·⟫) (hw k₁)).trans_le
        (Finset.le_sup' (fun r : Fin K₂ ↦ ⟪x, w₂ r⟫) (Finset.mem_univ ⟨k₁.val, hK ▸ k₁.isLt⟩))
    · have hk_eq : w₁ ⟨k₂.val, hK.symm ▸ k₂.isLt⟩ = w₂ k₂ :=
        (hw ⟨k₂.val, hK.symm ▸ k₂.isLt⟩).trans (congr_arg w₂ (Fin.ext rfl))
      exact (congr_arg (⟪x, ·⟫) hk_eq).symm.trans_le
        (Finset.le_sup' (fun r : Fin K₁ ↦ ⟪x, w₁ r⟫)
          (Finset.mem_univ ⟨k₂.val, hK.symm ▸ k₂.isLt⟩))

private lemma neuronEval_zero {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (hw : ∀ k : Fin K, w k = 0)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    neuronEval kind w x = 0 := by
  cases kind
  · rw [neuronEval_minNeuron]
    exact le_antisymm
      ((Finset.inf'_le (fun k : Fin K ↦ ⟪x, w k⟫) (Finset.mem_univ 0)).trans_eq
        (by rw [hw 0, inner_zero_right]))
      ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ by rw [hw k, inner_zero_right])
  · rw [neuronEval_maxNeuron]
    exact le_antisymm
      ((Finset.sup'_le_iff _ _).mpr fun k _ ↦ by rw [hw k, inner_zero_right])
      ((Finset.le_sup' (fun k : Fin K ↦ ⟪x, w k⟫) (Finset.mem_univ 0)).trans_eq'
        (by rw [hw 0, inner_zero_right]))

/-- Appending (or pruning) a neuron whose basic-neuron weights are all zero leaves
`networkEval` invariant. -/
theorem networkEval_snoc_zero_neuron (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (kNew : ℕ) [NeZero kNew] (kindNew : NeuronKind)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    let K' : Fin (J + 1) → ℕ := Fin.snoc K kNew
    let W' : (j : Fin (J + 1)) → Fin (K' j) → EuclideanSpace ℝ (Fin (N + 1)) :=
      fun j k ↦ if h : j.val < J then
        W ⟨j.val, h⟩ ⟨k.val,
          (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := K) (x := kNew) ⟨j.val, h⟩) ▸ k.isLt⟩
      else 0
    (by
      have : ∀ j, NeZero (K' j) := fun j ↦
        ⟨by dsimp [K', Fin.snoc]; split_ifs <;> exact NeZero.ne _⟩
      exact networkEval K' (Fin.snoc kind kindNew) W' x = networkEval K kind W x) := by
  intro K' W'
  have hK' : ∀ j, NeZero (K' j) := fun j ↦
    ⟨by dsimp [K', Fin.snoc]; split_ifs <;> exact NeZero.ne _⟩
  dsimp only
  rw [networkEval_apply, networkEval_apply, Fin.sum_univ_castSucc]
  rw [Fin.snoc_last (α := fun _ ↦ NeuronKind) (p := kind) (x := kindNew)]
  have hlast : neuronEval kindNew (W' (Fin.last J)) x = 0 := by
    refine neuronEval_zero kindNew (W' (Fin.last J)) (fun k ↦ ?_) x
    dsimp only [W']
    split_ifs with h
    · exact absurd h (lt_irrefl J)
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc (α := fun _ ↦ NeuronKind) (p := kind) (x := kindNew) j]
  have hcast_K := Fin.snoc_castSucc (α := fun _ ↦ ℕ) (p := K) (x := kNew) j
  refine neuronEval_cast hcast_K (kind j) (W' j.castSucc) (W j) (fun k ↦ ?_) x
  dsimp only [W']
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

end TopologyCreationAndPruning

end Papers.arxiv_2306_09253
