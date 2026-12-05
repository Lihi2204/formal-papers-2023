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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Duality, Gradient Bridges, and Rank-Nullity Equivalences for MinMax Networks

This module formalizes the differential gradient bridges, measurement-space error dynamics, KKT
edge-constraint equivalence, feature-map / Gram-matrix operator duality (`eq:Oii` vs. `eq:ii1al`),
quadratic form bounds, and spectral intertwining and rank-nullity operator-norm equivalences from
Section 3 (`\label{jndis}`, Theorem 2) of Lohmiller, Gassert, and Slotine,
"MinMax Networks" (`arXiv:2306.09253v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.hasFDerivAt_fixedPieceCost`, `fderiv_fixedPieceCost`,
  `fixedPieceUnconstrainedStep_eq_self_iff_fderiv_eq_zero`, and
  `hasFDerivAt_quadraticCost_of_strictActive`: Fréchet derivative of the fixed-piece and piecewise
  quadratic costs and equilibrium characterization $\frac{\partial V}{\partial \hat{\bf W}_j} = 0$.
- `Papers.arxiv_2306_09253.measurement_error_unconstrained_step` and
  `weighted_measurement_error_unconstrained_step`: equivalence between unconstrained parameter
  gradient descent (`eq:unconlear`) and measurement-space error dynamics (`eq:yi1`).
- `Papers.arxiv_2306_09253.isFeasibleState_edgeConstraintNormal_iff`,
  `isFeasibleState_edgeConstraintNormal_iff_isActive`, and `minmaxConstrainedStep_to_isKKTPoint`:
  bridges between edge-staying linear constraints (`eq:xkxkdisx`), active basic neurons, and KKT
  stationarity.
- `Papers.arxiv_2306_09253.featureMap`, `featureMap_adjoint_apply`,
  `paramContractionOp_eq_one_sub_adjoint_comp`, `measurementGramMatrix_eq_comp_adjoint`,
  `measurementGramMatrix_quad_eq_sum_norm_sq`, `measurementGramMatrix_posSemidef`,
  `measurementGramMatrix_quad_le`, and `opNorm_le_of_symmetric_quad_le`: exact operator duality
  between `paramContractionOp` (`eq:Oii`) and ${\bf I} - {\bf K}$ (`eq:ii1al`) and Cauchy–Schwarz
  quadratic form bounds.
- `Papers.arxiv_2306_09253.paramContractionOp_comp_featureMap_adjoint`,
  `featureMap_comp_paramContractionOp`, `paramContractionOp_exists_eigenvalue_one_of_card_lt`,
  `measurementGramMatrix_exists_eigenvalue_one_of_card_lt`,
  `paramContractionOp_opNorm_le_gram_of_injective`,
  `gram_opNorm_le_paramContractionOp_of_adjoint_injective`, and
  `paramContractionOp_opNorm_eq_gram_of_card_eq`: spectral intertwining between `paramContractionOp`
  and ${\bf I} - {\bf K}$, unit eigenvalues from dimension mismatch, and exact operator-norm
  equality when parameter and measurement dimensions match.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix Topology

private theorem lp_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  change WithLp.ofLp (∑ i ∈ s, f i) a = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

section GradientAndMeasurementBridges

variable {N J M : ℕ}

/-- Fréchet derivative of the fixed-piece quadratic cost `fixedPieceCost` at `v`. -/
theorem hasFDerivAt_fixedPieceCost (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    HasFDerivAt (fixedPieceCost K xMeas yMeas α kStar)
      (innerSL ℝ (v - fixedPieceUnconstrainedStep K xMeas yMeas α kStar v)) v := by
  have hterm : ∀ m : Fin M,
      HasFDerivAt
        (fun u : EuclideanSpace ℝ (ParamIdx K N) ↦
          α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), u⟫ - yMeas m) ^ 2)
        ((2 * (α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m))) •
          innerSL ℝ (activationParamVec K (kStar m) (xMeas m))) v := fun m ↦ by
    have h1 : HasFDerivAt
        (fun u : EuclideanSpace ℝ (ParamIdx K N) ↦
          (⟪activationParamVec K (kStar m) (xMeas m), u⟫ - yMeas m) ^ 2)
        (((2 : ℕ) •
          (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m) ^ (2 - 1)) •
          innerSL ℝ (activationParamVec K (kStar m) (xMeas m))) v :=
      (((innerSL ℝ (activationParamVec K (kStar m) (xMeas m))).hasFDerivAt (x := v)).sub_const
        (yMeas m)).pow 2
    have h2 := h1.const_mul (α m ^ 2)
    convert h2 using 1
    ext u
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply]
    ring
  have hsum : HasFDerivAt
      (fun u : EuclideanSpace ℝ (ParamIdx K N) ↦
        (1 / 2 : ℝ) * ∑ m : Fin M,
          α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), u⟫ - yMeas m) ^ 2)
      ((1 / 2 : ℝ) • ∑ m : Fin M,
        (2 * (α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m))) •
          innerSL ℝ (activationParamVec K (kStar m) (xMeas m))) v := by
    convert (HasFDerivAt.sum fun m _ ↦ hterm m).const_mul (1 / 2 : ℝ) using 1
    ext u
    simp only [Finset.sum_apply]
  have hfn :
      (fun u : EuclideanSpace ℝ (ParamIdx K N) ↦
        (1 / 2 : ℝ) * ∑ m : Fin M,
          α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), u⟫ - yMeas m) ^ 2) =
      fixedPieceCost K xMeas yMeas α kStar := by
    ext u; rw [fixedPieceCost_apply]
  rw [hfn] at hsum
  convert hsum using 1
  have hdiff : v - fixedPieceUnconstrainedStep K xMeas yMeas α kStar v =
      ∑ m : Fin M, (α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m)) •
        activationParamVec K (kStar m) (xMeas m) := by
    rw [fixedPieceUnconstrainedStep_apply, sub_sub_cancel]
  rw [hdiff, map_sum]
  ext u
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_smul, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Explicit Fréchet derivative formula for `fixedPieceCost`. -/
theorem fderiv_fixedPieceCost (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) v =
      innerSL ℝ (v - fixedPieceUnconstrainedStep K xMeas yMeas α kStar v) :=
  (hasFDerivAt_fixedPieceCost K xMeas yMeas α kStar v).fderiv

/-- Equilibrium condition $\frac{\partial V}{\partial \hat{\bf W}_j} = {\bf 0}$ in Theorem 2:
`v` is a fixed point of `fixedPieceUnconstrainedStep` iff the Fréchet
derivative of `fixedPieceCost` vanishes at `v`. -/
theorem fixedPieceUnconstrainedStep_eq_self_iff_fderiv_eq_zero (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    fixedPieceUnconstrainedStep K xMeas yMeas α kStar v = v ↔
      fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) v = 0 := by
  rw [fderiv_fixedPieceCost, ← map_zero (innerSL ℝ), innerSL_inj, sub_eq_zero, eq_comm]

private lemma strictActive_isActive {N J M : ℕ} (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hstrict : ∀ (m : Fin M) (j : Fin J) (k : Fin (K j)), k ≠ kStar m j →
      match kind j with
      | .minNeuron => ⟪xMeas m, W j (kStar m j)⟫ < ⟪xMeas m, W j k⟫
      | .maxNeuron => ⟪xMeas m, W j k⟫ < ⟪xMeas m, W j (kStar m j)⟫)
    (m : Fin M) (j : Fin J) :
    IsActiveBasicIndex (kind j) (W j) (xMeas m) (kStar m j) := by
  rw [← edgeStayFeasible_iff_isActiveBasicIndex]
  cases hkind : kind j
  · rw [edgeStayFeasible_min_iff]; intro k
    by_cases hk : k = kStar m j
    · subst hk; simp
    · have hlt := hstrict m j k hk; rw [hkind] at hlt; linarith
  · rw [edgeStayFeasible_max_iff]; intro k
    by_cases hk : k = kStar m j
    · subst hk; simp
    · have hlt := hstrict m j k hk; rw [hkind] at hlt; linarith

/-- When `kStar m j` strictly attains the `min`/`max` for every `(m, j)` at `W`, `quadraticCost`
agrees with `fixedPieceCost` on a neighborhood of `paramPack W`. -/
theorem quadraticCost_eventuallyEq_fixedPieceCost_of_strictActive (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hstrict : ∀ (m : Fin M) (j : Fin J) (k : Fin (K j)), k ≠ kStar m j →
      match kind j with
      | .minNeuron => ⟪xMeas m, W j (kStar m j)⟫ < ⟪xMeas m, W j k⟫
      | .maxNeuron => ⟪xMeas m, W j k⟫ < ⟪xMeas m, W j (kStar m j)⟫) :
    (fun u ↦ quadraticCost K kind (paramUnpack u) xMeas yMeas α) =ᶠ[𝓝 (paramPack W)]
      fixedPieceCost K xMeas yMeas α kStar := by
  have hslot_cont : ∀ (j : Fin J) (k : Fin (K j)) (x : EuclideanSpace ℝ (Fin (N + 1))),
      Continuous fun u : EuclideanSpace ℝ (ParamIdx K N) ↦ ⟪x, paramUnpack u j k⟫ := by
    intro j k x
    have heq : (fun u : EuclideanSpace ℝ (ParamIdx K N) ↦ ⟪x, paramUnpack u j k⟫) =
        fun u ↦ ∑ r : Fin (N + 1), x r * u ⟨j, k, r⟩ := by
      ext u; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, paramUnpack_apply, mul_comm]
    rw [heq]
    refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul (PiLp.continuous_apply 2 _ ⟨j, k, a⟩)).add ih
  have hevt_strict : ∀ᶠ u in 𝓝 (paramPack W),
      ∀ (m : Fin M) (j : Fin J) (k : Fin (K j)), k ≠ kStar m j →
        match kind j with
        | .minNeuron => ⟪xMeas m, paramUnpack u j (kStar m j)⟫ < ⟪xMeas m, paramUnpack u j k⟫
        | .maxNeuron => ⟪xMeas m, paramUnpack u j k⟫ < ⟪xMeas m, paramUnpack u j (kStar m j)⟫ := by
    refine Filter.eventually_all.2 fun m ↦ Filter.eventually_all.2 fun j ↦
      Filter.eventually_all.2 fun k ↦ ?_
    by_cases hk : k = kStar m j
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hk hne
    · have hm := hstrict m j k hk
      cases hkind : kind j <;> simp only [hkind] at hm ⊢
      · exact ((hslot_cont j (kStar m j) (xMeas m)).continuousAt.eventually_lt
          (hslot_cont j k (xMeas m)).continuousAt
          (by simpa [paramUnpack_paramPack] using hm)).mono fun _ hu _ ↦ hu
      · exact ((hslot_cont j k (xMeas m)).continuousAt.eventually_lt
          (hslot_cont j (kStar m j) (xMeas m)).continuousAt
          (by simpa [paramUnpack_paramPack] using hm)).mono fun _ hu _ ↦ hu
  refine hevt_strict.mono fun u hu ↦ ?_
  dsimp only
  rw [quadraticCost_eq_fixedPieceCost K kind xMeas yMeas α kStar (paramUnpack u)
      (strictActive_isActive K kind xMeas kStar (paramUnpack u) hu),
    paramPack_paramUnpack]

/-- Fréchet derivative of `quadraticCost` at a strictly active weight configuration `W`. -/
theorem hasFDerivAt_quadraticCost_of_strictActive (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hstrict : ∀ (m : Fin M) (j : Fin J) (k : Fin (K j)), k ≠ kStar m j →
      match kind j with
      | .minNeuron => ⟪xMeas m, W j (kStar m j)⟫ < ⟪xMeas m, W j k⟫
      | .maxNeuron => ⟪xMeas m, W j k⟫ < ⟪xMeas m, W j (kStar m j)⟫) :
    HasFDerivAt (fun u ↦ quadraticCost K kind (paramUnpack u) xMeas yMeas α)
      (innerSL ℝ
        (paramPack W - paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar W)))
      (paramPack W) := by
  rw [paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar W
    (strictActive_isActive K kind xMeas kStar W hstrict)]
  exact (hasFDerivAt_fixedPieceCost K xMeas yMeas α kStar (paramPack W)).congr_of_eventuallyEq
    (quadraticCost_eventuallyEq_fixedPieceCost_of_strictActive K kind xMeas yMeas α kStar W hstrict)

/-- Equivalence between unconstrained parameter gradient descent (`eq:unconlear`) and
measurement estimation dynamics (`eq:yi1`) when active indices `kStar` are preserved:
$\tilde{y}_n^{i+1} = \tilde{y}_n^i - \sum_{j=1}^J \sum_{m=1}^M
\langle {\bf A}_j({\bf x}_n), {\bf A}_j({\bf x}_m) \rangle \alpha_m^2 \tilde{y}_m^i$. -/
theorem measurement_error_unconstrained_step (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact₀ : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W j) (xMeas m) (kStar m j))
    (hact₁ : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j)
        (unconstrainedGradStep K kind xMeas yMeas α kStar W j)
        (xMeas m) (kStar m j))
    (n : Fin M) :
    networkEval K kind (unconstrainedGradStep K kind xMeas yMeas α kStar W) (xMeas n) - yMeas n =
      (networkEval K kind W (xMeas n) - yMeas n) -
        ∑ j : Fin J, ∑ m : Fin M,
          (∑ k : Fin (K j), ⟪activationVec (kStar n j) (xMeas n) k,
            activationVec (kStar m j) (xMeas m) k⟫) *
          (α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m)) := by
  rw [← sum_inner_activationVec_eq_networkEval (hact₁ n),
    ← sum_inner_activationVec_eq_networkEval (hact₀ n)]
  suffices hdiff :
      (∑ j : Fin J, ∑ k : Fin (K j),
        ⟪activationVec (kStar n j) (xMeas n) k,
          unconstrainedGradStep K kind xMeas yMeas α kStar W j k⟫) -
      (∑ j : Fin J, ∑ k : Fin (K j),
        ⟪activationVec (kStar n j) (xMeas n) k, W j k⟫) =
      - ∑ j : Fin J, ∑ m : Fin M,
        (∑ k : Fin (K j), ⟪activationVec (kStar n j) (xMeas n) k,
          activationVec (kStar m j) (xMeas m) k⟫) *
        (α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m)) by
    linarith
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  simp only [unconstrainedGradStep_apply, inner_sub_right, sub_sub_cancel_left,
    Finset.sum_neg_distrib, neg_inj, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Weighted measurement-space error update identity using `measurementGramMatrix`:
$\alpha_n \tilde{y}_n^{i+1} =
  \alpha_n \tilde{y}_n^i - \sum_{m=1}^M K_{nm} (\alpha_m \tilde{y}_m^i)$. -/
theorem weighted_measurement_error_unconstrained_step (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact₀ : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W j) (xMeas m) (kStar m j))
    (hact₁ : ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j)
        (unconstrainedGradStep K kind xMeas yMeas α kStar W j)
        (xMeas m) (kStar m j))
    (n : Fin M) :
    α n * (networkEval K kind (unconstrainedGradStep K kind xMeas yMeas α kStar W) (xMeas n) -
        yMeas n) =
      α n * (networkEval K kind W (xMeas n) - yMeas n) -
        ∑ m : Fin M, measurementGramMatrix xMeas α kStar n m *
          (α m * (networkEval K kind W (xMeas m) - yMeas m)) := by
  rw [measurement_error_unconstrained_step K kind xMeas yMeas α kStar W hact₀ hact₁ n,
    mul_sub, Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [measurementGramMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Polyhedral feasibility of `edgeConstraintNormal` at `paramPack W` is equivalent to
`EdgeStayFeasible` across all measurements and neurons. -/
theorem isFeasibleState_edgeConstraintNormal_iff (K : Fin J → ℕ)
    (kind : Fin J → NeuronKind) (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    IsFeasibleState (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i (paramPack W) ↔
      ∀ m : Fin M, ∀ j : Fin J, EdgeStayFeasible (kind j) (W j) (xMeas i m) (kStar m j) := by
  rw [isFeasibleState_iff]
  constructor
  · intro hfeas m j
    cases hkind : kind j
    · rw [edgeStayFeasible_min_iff]
      intro k
      by_cases hk : k = kStar m j
      · subst hk; simp
      · let l : EdgeConstraintIdx K M kStar := ⟨(m, ⟨j, k⟩), hk⟩
        have hl := hfeas l
        rw [add_zero, inner_edgeConstraintNormal_paramPack, hkind] at hl
        exact hl
    · rw [edgeStayFeasible_max_iff]
      intro k
      by_cases hk : k = kStar m j
      · subst hk; simp
      · let l : EdgeConstraintIdx K M kStar := ⟨(m, ⟨j, k⟩), hk⟩
        have hl := hfeas l
        rw [add_zero, inner_edgeConstraintNormal_paramPack, hkind] at hl
        exact hl
  · intro hedge l
    rw [add_zero, inner_edgeConstraintNormal_paramPack]
    rcases l with ⟨⟨m, ⟨j, k⟩⟩, hk⟩
    dsimp only
    have hmj := hedge m j
    cases hkind : kind j
    · dsimp only
      rw [hkind, edgeStayFeasible_min_iff] at hmj
      exact hmj k
    · dsimp only
      rw [hkind, edgeStayFeasible_max_iff] at hmj
      exact hmj k

/-- Polyhedral feasibility of `edgeConstraintNormal` at `paramPack W` is equivalent to
`IsActiveBasicIndex` across all measurements and neurons. -/
theorem isFeasibleState_edgeConstraintNormal_iff_isActive (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    IsFeasibleState (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i (paramPack W) ↔
      ∀ m : Fin M, ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) (xMeas i m) (kStar m j) := by
  rw [isFeasibleState_edgeConstraintNormal_iff]
  exact forall₂_congr fun m j ↦ edgeStayFeasible_iff_isActiveBasicIndex (kind j) (W j) (xMeas i m)
    (kStar m j)

/-- KKT and active-piece preservation bridge for constrained MinMax parameter updates. -/
theorem minmaxConstrainedStep_to_isKKTPoint (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : ℕ → Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    (W WNext : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    {A : Finset (EdgeConstraintIdx K M kStar)}
    {lam : EdgeConstraintIdx K M kStar → ℝ}
    (hstep : IsConstrainedStep
      (fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v)
      (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i
      (paramPack W) (paramPack WNext) A lam) :
    (projectionNLP
      (fun v t ↦ fixedPieceUnconstrainedStep K (xMeas t) (yMeas t) (α t) kStar v)
      (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0) i
      (paramPack W)).IsKKTPoint (paramPack WNext) Empty.elim (-lam) ∧
    (∀ m : Fin M, ∀ j : Fin J,
      EdgeStayFeasible (kind j) (WNext j) (xMeas (i + 1) m) (kStar m j)) ∧
    (∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (WNext j) (xMeas (i + 1) m) (kStar m j)) := by
  have hfeas : IsFeasibleState (edgeConstraintNormal K kind xMeas kStar) (fun _ _ ↦ 0)
      (i + 1) (paramPack WNext) :=
    ((isConstrainedStep_iff _ _ _ _ _ _ _ _).mp hstep).2.1
  exact ⟨isConstrainedStep_to_isKKTPoint hstep,
    (isFeasibleState_edgeConstraintNormal_iff K kind xMeas kStar (i + 1) WNext).mp hfeas,
    (isFeasibleState_edgeConstraintNormal_iff_isActive K kind xMeas kStar (i + 1) WNext).mp hfeas⟩

end GradientAndMeasurementBridges

section SpectralDualityAndConvergence

variable {N J M : ℕ}

/-- Weighted active-feature linear operator $\Phi : \mathbb{R}^{\mathrm{ParamIdx}} \to \mathbb{R}^M$
mapping parameter vector `v` to $m \mapsto \alpha_m \langle {\bf A}(k^*(m), {\bf x}_m),
  {\bf v} \rangle$. -/
noncomputable def featureMap (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    EuclideanSpace ℝ (ParamIdx K N) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun m : Fin M ↦
        α m * ⟪activationParamVec K (kStar m) (xMeas m), v⟫)
     map_add' := fun u v ↦ by
       ext m
       simp only [WithLp.ofLp_add, Pi.add_apply, inner_add_right, mul_add]
     map_smul' := fun c v ↦ by
       ext m
       simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
         inner_smul_right]
       ring } :
    EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M)).toContinuousLinearMap

@[simp]
theorem featureMap_apply (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) (m : Fin M) :
    featureMap K xMeas α kStar v m =
      α m * ⟪activationParamVec K (kStar m) (xMeas m), v⟫ := by
  rw [featureMap]
  rfl

/-- Adjoint of `featureMap`: $\Phi^* u = \sum_{m=1}^M (u_m \alpha_m) {\bf A}(k^*(m), {\bf x}_m)$. -/
theorem featureMap_adjoint_apply (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (u : EuclideanSpace ℝ (Fin M)) :
    (featureMap K xMeas α kStar).adjoint u =
      ∑ m : Fin M, (u m * α m) • activationParamVec K (kStar m) (xMeas m) := by
  have hall : ∀ v : EuclideanSpace ℝ (ParamIdx K N),
      ⟪(featureMap K xMeas α kStar).adjoint u, v⟫ =
      ⟪∑ m : Fin M, (u m * α m) • activationParamVec K (kStar m) (xMeas m), v⟫ := fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, featureMap_apply, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hself : ⟪(featureMap K xMeas α kStar).adjoint u -
      ∑ m : Fin M, (u m * α m) • activationParamVec K (kStar m) (xMeas m),
      (featureMap K xMeas α kStar).adjoint u -
      ∑ m : Fin M, (u m * α m) • activationParamVec K (kStar m) (xMeas m)⟫ = 0 := by
    rw [inner_sub_left, hall, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Parameter-space contraction operator (`eq:Oii`) equals $I - \Phi^* \Phi$. -/
theorem paramContractionOp_eq_one_sub_adjoint_comp (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    paramContractionOp K xMeas α kStar =
      ContinuousLinearMap.id ℝ _ -
        (featureMap K xMeas α kStar).adjoint.comp (featureMap K xMeas α kStar) := by
  ext v p
  simp only [paramContractionOp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, featureMap_adjoint_apply, featureMap_apply, PiLp.sub_apply]
  congr 1
  rw [lp_sum_apply, lp_sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Measurement-space contraction operator (`eq:ii1al`) equals $I - \Phi \Phi^*$. -/
theorem measurementGramMatrix_eq_comp_adjoint {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    (Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ -
        (featureMap K xMeas α kStar).comp (featureMap K xMeas α kStar).adjoint := by
  ext u n
  change (((1 : Matrix (Fin M) (Fin M) ℝ) -
    measurementGramMatrix xMeas α kStar).mulVec u.ofLp) n = _
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, PiLp.sub_apply,
    featureMap_apply, featureMap_adjoint_apply, inner_sum, inner_smul_right, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [measurementGramMatrix_eq_inner_activationParamVec]
  ring

/-- Quadratic form identity for `measurementGramMatrix`. -/
theorem measurementGramMatrix_quad_eq_sum_norm_sq {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : Fin M → ℝ) :
    ∑ n : Fin M, ∑ m : Fin M, v n * measurementGramMatrix xMeas α kStar n m * v m =
      ∑ j : Fin J, ∑ k : Fin (K j),
        ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 v
  have hnorm_adj : ‖(featureMap K xMeas α kStar).adjoint u‖ ^ 2 =
      ∑ j : Fin J, ∑ k : Fin (K j),
        ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2 := by
    rw [featureMap_adjoint_apply]
    have hpack : (∑ m : Fin M, (u m * α m) • activationParamVec K (kStar m) (xMeas m)) =
        paramPack (fun j ↦ ∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m)) := by
      ext ⟨j, k, r⟩
      rw [lp_sum_apply, paramPack_apply]
      dsimp only
      rw [Finset.sum_apply, lp_sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, activationParamVec_apply,
        activationVec_apply, u]
      split_ifs <;> rfl
    rw [hpack, norm_sq_paramPack]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    ext r
    rw [Finset.sum_apply, lp_sum_apply, lp_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rfl
  rw [← hnorm_adj, ← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, featureMap_apply, featureMap_adjoint_apply, inner_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_right, measurementGramMatrix_eq_inner_activationParamVec]
  dsimp only [u]
  ring

/-- The measurement-space Gram matrix ${\bf K}$ is symmetric positive semidefinite. -/
theorem measurementGramMatrix_posSemidef {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    (measurementGramMatrix xMeas α kStar).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext n m
    simp only [Matrix.conjTranspose_apply, measurementGramMatrix_apply, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm]
    ring
  · intro (x : Fin M →₀ ℝ)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hq := measurementGramMatrix_quad_eq_sum_norm_sq xMeas α kStar (fun m ↦ x m)
    have heq : (∑ n : Fin M, x.sum fun m xm ↦
        star (x n) * measurementGramMatrix xMeas α kStar n m * xm) =
        ∑ n : Fin M, ∑ m : Fin M,
          x n * measurementGramMatrix xMeas α kStar n m * x m := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial]
    rw [heq, hq]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Sharp Cauchy–Schwarz upper bound on the Gram matrix quadratic form:
$\sum_{n,m} v_n K_{nm} v_m \le
J \left(\sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2\right) \left(\sum_{m=1}^M v_m^2\right)$. -/
theorem measurementGramMatrix_quad_le {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : Fin M → ℝ) :
    ∑ n : Fin M, ∑ m : Fin M, v n * measurementGramMatrix xMeas α kStar n m * v m ≤
      (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * (∑ m : Fin M, v m ^ 2) := by
  rw [measurementGramMatrix_quad_eq_sum_norm_sq]
  have hper_j : ∀ j : Fin J,
      ∑ k : Fin (K j),
        ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2 ≤
      (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * (∑ m : Fin M, v m ^ 2) := by
    intro j
    have hper_k : ∀ k : Fin (K j),
        ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2 ≤
        (∑ m : Fin M, v m ^ 2) *
          (∑ m : Fin M, (α m * ‖activationVec (kStar m j) (xMeas m) k‖) ^ 2) := by
      intro k
      have hnorm :
          ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ≤
            ∑ m : Fin M, |v m| * (|α m| * ‖activationVec (kStar m j) (xMeas m) k‖) := by
        calc
          ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖
              ≤ ∑ m : Fin M, ‖(v m * α m) • activationVec (kStar m j) (xMeas m) k‖ :=
                norm_sum_le _ _
          _ = ∑ m : Fin M, |v m| * (|α m| * ‖activationVec (kStar m j) (xMeas m) k‖) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      have hsq1 :
          ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2 ≤
            (∑ m : Fin M, |v m| * (|α m| * ‖activationVec (kStar m j) (xMeas m) k‖)) ^ 2 := by
        nlinarith [norm_nonneg
          (∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
        (fun m ↦ |v m|) (fun m ↦ |α m| * ‖activationVec (kStar m j) (xMeas m) k‖)
      have hsq_abs1 : (∑ m : Fin M, |v m| ^ 2) = ∑ m : Fin M, v m ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ sq_abs (v m)
      have hsq_abs2 :
          (∑ m : Fin M, (|α m| * ‖activationVec (kStar m j) (xMeas m) k‖) ^ 2) =
            ∑ m : Fin M, (α m * ‖activationVec (kStar m j) (xMeas m) k‖) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, sq_abs, mul_pow]
      rw [hsq_abs1, hsq_abs2] at hcs
      exact hsq1.trans hcs
    calc
      ∑ k : Fin (K j),
          ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2
          ≤ ∑ k : Fin (K j), (∑ m : Fin M, v m ^ 2) *
              (∑ m : Fin M, (α m * ‖activationVec (kStar m j) (xMeas m) k‖) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hper_k k
      _ = (∑ m : Fin M, v m ^ 2) *
            ∑ m : Fin M, ∑ k : Fin (K j),
              (α m * ‖activationVec (kStar m j) (xMeas m) k‖) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (∑ m : Fin M, v m ^ 2) * ∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_eq_single (kStar m j)]
            · simp [mul_pow]
            · intro k _ hk; simp [activationVec_of_ne hk]
            · intro hmem; exact absurd (Finset.mem_univ (kStar m j)) hmem
      _ = (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * (∑ m : Fin M, v m ^ 2) := mul_comm _ _
  calc
    ∑ j : Fin J, ∑ k : Fin (K j),
        ‖∑ m : Fin M, (v m * α m) • activationVec (kStar m j) (xMeas m) k‖ ^ 2
        ≤ ∑ _j : Fin J, (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * (∑ m : Fin M, v m ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hper_j j
    _ = (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * (∑ m : Fin M, v m ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- General Hilbert-space operator norm bound from symmetric positive-semidefinite quadratic form
bounds: if `S : H →L[ℝ] H` is symmetric and $0 \le \langle v, S v \rangle \le C \|v\|^2$ with
$0 \le C$, then $\|S\| \le C$. -/
theorem opNorm_le_of_symmetric_quad_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hSymm : ∀ u v : H, ⟪u, S v⟫ = ⟪v, S u⟫)
    {C : ℝ} (hC : 0 ≤ C) (hQuad : ∀ v : H, 0 ≤ ⟪v, S v⟫ ∧ ⟪v, S v⟫ ≤ C * ‖v‖ ^ 2) :
    ‖S‖ ≤ C := by
  rw [ContinuousLinearMap.opNorm_le_iff hC]
  intro x
  by_cases hSx : ‖S x‖ = 0
  · rw [hSx]; exact mul_nonneg hC (norm_nonneg x)
  · have hx_ne : x ≠ 0 := by intro hx; subst hx; simp at hSx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hSx_pos : 0 < ‖S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSx)
    let a : ℝ := ‖S x‖ / ‖x‖
    have hw_nonneg : 0 ≤ ⟪a • x - S x, S (a • x - S x)⟫ := (hQuad (a • x - S x)).1
    have hexp : ⟪a • x - S x, S (a • x - S x)⟫ =
        a ^ 2 * ⟪x, S x⟫ - 2 * a * ‖S x‖ ^ 2 + ⟪S x, S (S x)⟫ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real, hSymm x (S x),
        real_inner_self_eq_norm_sq]
      ring
    have ha_sq : a ^ 2 * ‖x‖ ^ 2 = ‖S x‖ ^ 2 := by
      dsimp [a]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')]
    have h1 : a ^ 2 * ⟪x, S x⟫ ≤ C * ‖S x‖ ^ 2 := by
      calc a ^ 2 * ⟪x, S x⟫ ≤ a ^ 2 * (C * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hQuad x).2 (sq_nonneg a)
        _ = C * (a ^ 2 * ‖x‖ ^ 2) := by ring
        _ = C * ‖S x‖ ^ 2 := by rw [ha_sq]
    have h2 : ⟪S x, S (S x)⟫ ≤ C * ‖S x‖ ^ 2 := (hQuad (S x)).2
    have ha_le : a * ‖S x‖ ^ 2 ≤ C * ‖S x‖ ^ 2 := by linarith
    have hdiv : a ≤ C := le_of_mul_le_mul_right ha_le (sq_pos_of_pos hSx_pos)
    dsimp [a] at hdiv
    exact (div_le_iff₀ hx_pos).mp hdiv

/-- Upper bound on $\|\Phi v\|^2$ in terms of the weighted input norm sum
$J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2$. -/
theorem norm_sq_featureMap_le_stepSize_sum (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    ‖featureMap K xMeas α kStar v‖ ^ 2 ≤
      (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hper_m : ∀ m : Fin M,
      ‖featureMap K xMeas α kStar v m‖ ^ 2 ≤
        (J : ℝ) * (α m ^ 2 * ‖xMeas m‖ ^ 2) * ‖v‖ ^ 2 := by
    intro m
    rw [Real.norm_eq_abs, sq_abs, featureMap_apply, mul_pow, inner_activationParamVec_eq_sum]
    have hinner :
        (∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫) ^ 2 ≤
          (J : ℝ) * ‖xMeas m‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 :
          (∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫) ^ 2 ≤
            (∑ j : Fin J, ‖xMeas m‖ * ‖paramUnpack v j (kStar m j)‖) ^ 2 := by
        have habs :
            |∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫| ≤
              ∑ j : Fin J, ‖xMeas m‖ * ‖paramUnpack v j (kStar m j)‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm _ _)
        have hsum_nn :
            0 ≤ ∑ j : Fin J, ‖xMeas m‖ * ‖paramUnpack v j (kStar m j)‖ :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (norm_nonneg (xMeas m)) (norm_nonneg (paramUnpack v j (kStar m j)))
        rw [← sq_abs (∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫)]
        nlinarith [abs_nonneg (∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫), hsum_nn]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J))
        (fun _ ↦ ‖xMeas m‖) (fun j ↦ ‖paramUnpack v j (kStar m j)‖)
      have hsub_norm :
          (∑ j : Fin J, ‖paramUnpack v j (kStar m j)‖ ^ 2) ≤ ‖v‖ ^ 2 := by
        conv_rhs => rw [← paramPack_paramUnpack v, norm_sq_paramPack]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.single_le_sum (f := fun k : Fin (K j) ↦ ‖paramUnpack v j k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ (kStar m j))
      have hmul_le :
          (∑ _j : Fin J, ‖xMeas m‖ ^ 2) * (∑ j : Fin J, ‖paramUnpack v j (kStar m j)‖ ^ 2) ≤
            (J : ℝ) * ‖xMeas m‖ ^ 2 * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left hsub_norm
          (mul_nonneg (Nat.cast_nonneg J) (sq_nonneg ‖xMeas m‖))
      exact h1.trans (hcs.trans hmul_le)
    calc α m ^ 2 * (∑ j : Fin J, ⟪xMeas m, paramUnpack v j (kStar m j)⟫) ^ 2
        ≤ α m ^ 2 * ((J : ℝ) * ‖xMeas m‖ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ = (J : ℝ) * (α m ^ 2 * ‖xMeas m‖ ^ 2) * ‖v‖ ^ 2 := by ring
  calc ∑ m : Fin M, ‖featureMap K xMeas α kStar v m‖ ^ 2
      ≤ ∑ m : Fin M, (J : ℝ) * (α m ^ 2 * ‖xMeas m‖ ^ 2) * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hper_m m
    _ = (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) * ‖v‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Pointwise step-size bound $\alpha_m \|{\bf x}_m\| \le \frac{1}{\sqrt{M J}}$ implies
$J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2 \le 1$. -/
theorem stepSize_sum_le_one_of_pointwise {M J : ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (hα : ∀ m : Fin M, 0 ≤ α m ∧ α m * ‖xMeas m‖ ≤ 1 / Real.sqrt (M * J)) :
    (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) ≤ 1 := by
  by_cases hMJ : M = 0 ∨ J = 0
  · rcases hMJ with rfl | rfl <;> simp
  · push Not at hMJ
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMJ.1)
    have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMJ.2)
    have hterm : ∀ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2 ≤ 1 / ((M : ℝ) * (J : ℝ)) := by
      intro m
      have hm := (hα m).2
      have hnn : 0 ≤ α m * ‖xMeas m‖ := mul_nonneg (hα m).1 (norm_nonneg _)
      have hsq : (α m * ‖xMeas m‖) ^ 2 ≤ (1 / Real.sqrt (M * J)) ^ 2 := by
        nlinarith
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    calc (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2)
        ≤ (J : ℝ) * (∑ _m : Fin M, 1 / ((M : ℝ) * (J : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m) hJ_pos.le
      _ = (J : ℝ) * ((M : ℝ) * (1 / ((M : ℝ) * (J : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp

/-- Quadratic form identity $\langle v, P v \rangle = \|v\|^2 - \|\Phi v\|^2$ for
`paramContractionOp`. -/
theorem inner_paramContractionOp_self (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪v, paramContractionOp K xMeas α kStar v⟫ =
      ‖v‖ ^ 2 - ‖featureMap K xMeas α kStar v‖ ^ 2 := by
  rw [paramContractionOp_eq_one_sub_adjoint_comp, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Symmetry of `paramContractionOp`: $\langle u, P v \rangle = \langle v, P u \rangle$. -/
theorem paramContractionOp_symmetric (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (u v : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪u, paramContractionOp K xMeas α kStar v⟫ = ⟪v, paramContractionOp K xMeas α kStar u⟫ := by
  simp only [paramContractionOp_eq_one_sub_adjoint_comp, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm u v, real_inner_comm (featureMap K xMeas α kStar u) _]

private lemma isSymmetric_one_sub_adjoint_comp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℝ] E₂) :
    (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪(ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) u, v⟫ =
    ⟪u, (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v⟫
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

private lemma map_one_sub_adjoint_comp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℝ] E₂) (v : E₁) :
    A ((ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v) =
      (ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint) (A v) := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]

private lemma one_le_opNorm_one_sub_adjoint_comp_of_mem_ker
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℝ] E₂) {v : E₁} (hv_ne : v ≠ 0) (hv_ker : A v = 0) :
    (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v = v ∧
      1 ≤ ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ := by
  have hfix : (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v = v := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      hv_ker, map_zero, sub_zero]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hle : 1 * ‖v‖ ≤ ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ * ‖v‖ := by
    calc 1 * ‖v‖ = ‖(ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v‖ := by
          rw [one_mul, hfix]
      _ ≤ ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
  exact ⟨hfix, le_of_mul_le_mul_right hle hv_pos⟩

private lemma exists_fixed_and_one_le_opNorm_of_finrank_lt
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (hfin : Module.finrank ℝ E₂ < Module.finrank ℝ E₁) :
    ∃ v : E₁, v ≠ 0 ∧ (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A) v = v ∧
      1 ≤ ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ := by
  have hker : LinearMap.ker A.toLinearMap ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_ker : A v = 0 := LinearMap.mem_ker.mp hv_mem
  obtain ⟨hfix, hnorm⟩ := one_le_opNorm_one_sub_adjoint_comp_of_mem_ker A hv_ne hv_ker
  exact ⟨v, hv_ne, hfix, hnorm⟩

private lemma opNorm_one_sub_adjoint_comp_le_of_eigenvalue_bound
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ i : Fin (Module.finrank ℝ E₁),
      |(isSymmetric_one_sub_adjoint_comp A).eigenvalues rfl i| ≤ C) :
    ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ ≤ C := by
  let P : E₁ →L[ℝ] E₁ := ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A
  let hP := isSymmetric_one_sub_adjoint_comp A
  let b := hP.eigenvectorBasis (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  let μ := hP.eigenvalues (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  rw [ContinuousLinearMap.opNorm_le_iff hC]
  intro v
  have hsq : ‖P v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    calc ‖P v‖ ^ 2
        = ‖b.repr (P v)‖ ^ 2 := by rw [b.repr.norm_map]
      _ = ∑ i : Fin (Module.finrank ℝ E₁), ‖b.repr (P v) i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
      _ = ∑ i : Fin (Module.finrank ℝ E₁), (μ i) ^ 2 * ‖b.repr v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have happ : b.repr (P v) i = μ i * b.repr v i :=
            hP.eigenvectorBasis_apply_self_apply rfl v i
          rw [happ, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
      _ ≤ ∑ i : Fin (Module.finrank ℝ E₁), C ^ 2 * ‖b.repr v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hμ_sq : (μ i) ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs (μ i)]
            exact sq_le_sq' (by linarith [abs_nonneg (μ i), hμ i]) (hμ i)
          exact mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg _)
      _ = C ^ 2 * ∑ i : Fin (Module.finrank ℝ E₁), ‖b.repr v i‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = C ^ 2 * ‖b.repr v‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]
      _ = (C * ‖v‖) ^ 2 := by rw [b.repr.norm_map, mul_pow]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hC (norm_nonneg v))).2

private lemma abs_eigenvalue_one_sub_adjoint_comp_le_of_ne_one
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (i : Fin (Module.finrank ℝ E₁))
    (hμ1 : (isSymmetric_one_sub_adjoint_comp A).eigenvalues rfl i ≠ 1) :
    |(isSymmetric_one_sub_adjoint_comp A).eigenvalues rfl i| ≤
      ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
  let P : E₁ →L[ℝ] E₁ := ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A
  let Q : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint
  let hP := isSymmetric_one_sub_adjoint_comp A
  let b := hP.eigenvectorBasis (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  let μ := hP.eigenvalues (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  have hw_ne : b i ≠ 0 := b.orthonormal.ne_zero i
  have hPw : P (b i) = μ i • b i := hP.apply_eigenvectorBasis rfl i
  have hAw_ne : A (b i) ≠ 0 := by
    intro haw
    have hfix : P (b i) = (1 : ℝ) • b i := by
      rw [one_smul]
      exact (one_le_opNorm_one_sub_adjoint_comp_of_mem_ker A hw_ne haw).1
    have hsub : (μ i - 1) • b i = 0 := by
      rw [sub_smul, ← hPw, ← hfix, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact hμ1 (sub_eq_zero.mp h0)
    · exact hw_ne h0
  have hAw_pos : 0 < ‖A (b i)‖ := norm_pos_iff.mpr hAw_ne
  have hQAw : Q (A (b i)) = μ i • A (b i) := by
    rw [← map_one_sub_adjoint_comp A (b i)]
    change A (P (b i)) = μ i • A (b i)
    rw [hPw, map_smul]
  have hle : |μ i| * ‖A (b i)‖ ≤ ‖Q‖ * ‖A (b i)‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, ← hQAw]
    exact ContinuousLinearMap.le_opNorm Q (A (b i))
  exact le_of_mul_le_mul_right hle hAw_pos

private lemma abs_eigenvalue_one_sub_adjoint_comp_le_max_one
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (i : Fin (Module.finrank ℝ E₁)) :
    |(isSymmetric_one_sub_adjoint_comp A).eigenvalues rfl i| ≤
      max 1 ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
  let hP := isSymmetric_one_sub_adjoint_comp A
  let μ := hP.eigenvalues (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  by_cases hμ1 : μ i = 1
  · change |μ i| ≤ max 1 _
    rw [hμ1, abs_one]
    exact le_max_left 1 _
  · exact (abs_eigenvalue_one_sub_adjoint_comp_le_of_ne_one A i hμ1).trans (le_max_right 1 _)

private lemma opNorm_one_sub_adjoint_comp_le_of_injective
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (hinj : Function.Injective A) :
    ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ ≤
      ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
  let P : E₁ →L[ℝ] E₁ := ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A
  let Q : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint
  let hP := isSymmetric_one_sub_adjoint_comp A
  let b := hP.eigenvectorBasis (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  let μ := hP.eigenvalues (rfl : Module.finrank ℝ E₁ = Module.finrank ℝ E₁)
  refine opNorm_one_sub_adjoint_comp_le_of_eigenvalue_bound A (norm_nonneg Q) fun i ↦ ?_
  have hμ_ne : μ i ≠ 1 := by
    intro hμ1
    have hPw : P (b i) = b i := by
      have h := hP.apply_eigenvectorBasis rfl i
      change P (b i) = μ i • b i at h
      rwa [hμ1, one_smul] at h
    have hadj : A.adjoint (A (b i)) = 0 := by
      have hsub : b i - A.adjoint (A (b i)) = b i := hPw
      exact sub_eq_self.mp hsub
    have hnorm_sq : ‖A (b i)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hadj,
        inner_zero_right]
    have hAw : A (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hw0 : b i = 0 := hinj (hAw.trans (map_zero A).symm)
    exact b.orthonormal.ne_zero i hw0
  exact abs_eigenvalue_one_sub_adjoint_comp_le_of_ne_one A i hμ_ne

private lemma ker_adjoint_eq_range_orthogonal
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℝ] E₂) :
    LinearMap.ker A.adjoint.toLinearMap = (LinearMap.range A.toLinearMap)ᗮ := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hu y hy
    rcases hy with ⟨v, rfl⟩
    have hu' : A.adjoint u = 0 := hu
    change ⟪A v, u⟫ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hu', inner_zero_right]
  · intro hu
    suffices hself : ⟪A.adjoint u, A.adjoint u⟫ = 0 from inner_self_eq_zero.mp hself
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact hu (A (A.adjoint u)) ⟨A.adjoint u, rfl⟩

private lemma injective_iff_adjoint_injective_of_finrank_eq
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (hfin : Module.finrank ℝ E₁ = Module.finrank ℝ E₂) :
    Function.Injective A ↔ Function.Injective A.adjoint := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range A.toLinearMap)
  rw [← ker_adjoint_eq_range_orthogonal A] at h2
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker A.toLinearMap) =
        Module.finrank ℝ (LinearMap.ker A.adjoint.toLinearMap) := by
    omega
  change Function.Injective A.toLinearMap ↔ Function.Injective A.adjoint.toLinearMap
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero,
    ← Submodule.finrank_eq_zero, hker_dim]

private lemma opNorm_one_sub_adjoint_comp_eq_of_finrank_eq
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] E₂) (hfin : Module.finrank ℝ E₁ = Module.finrank ℝ E₂) :
    ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ =
      ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
  by_cases hinj : Function.Injective A
  · have hinj' : Function.Injective A.adjoint :=
      (injective_iff_adjoint_injective_of_finrank_eq A hfin).mp hinj
    have h1 := opNorm_one_sub_adjoint_comp_le_of_injective A hinj
    have h2 := opNorm_one_sub_adjoint_comp_le_of_injective A.adjoint hinj'
    rw [ContinuousLinearMap.adjoint_adjoint] at h2
    exact le_antisymm h1 h2
  · have hinj' : ¬ Function.Injective A.adjoint := by
      rwa [← injective_iff_adjoint_injective_of_finrank_eq A hfin]
    have hker1 : LinearMap.ker A.toLinearMap ≠ ⊥ := by
      rwa [ne_eq, LinearMap.ker_eq_bot]
    have hker2 : LinearMap.ker A.adjoint.toLinearMap ≠ ⊥ := by
      rwa [ne_eq, LinearMap.ker_eq_bot]
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker1
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker2
    have hP_ge : 1 ≤ ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ :=
      (one_le_opNorm_one_sub_adjoint_comp_of_mem_ker A hv_ne (LinearMap.mem_ker.mp hv_mem)).2
    have hQ_ge : 1 ≤ ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
      have h :=
        (one_le_opNorm_one_sub_adjoint_comp_of_mem_ker A.adjoint hu_ne
          (LinearMap.mem_ker.mp hu_mem)).2
      rwa [ContinuousLinearMap.adjoint_adjoint] at h
    have hP_le : ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ ≤
        ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ := by
      refine opNorm_one_sub_adjoint_comp_le_of_eigenvalue_bound A
        (norm_nonneg (ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint)) fun i ↦ ?_
      exact (abs_eigenvalue_one_sub_adjoint_comp_le_max_one A i).trans
        (max_le hQ_ge le_rfl)
    have hQ_le : ‖ContinuousLinearMap.id ℝ E₂ - A.comp A.adjoint‖ ≤
        ‖ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A‖ := by
      have h := opNorm_one_sub_adjoint_comp_le_of_eigenvalue_bound A.adjoint
        (norm_nonneg (ContinuousLinearMap.id ℝ E₁ - A.adjoint.comp A)) fun i ↦ ?_
      · rwa [ContinuousLinearMap.adjoint_adjoint] at h
      · have hm := abs_eigenvalue_one_sub_adjoint_comp_le_max_one A.adjoint i
        conv_rhs at hm => rw [ContinuousLinearMap.adjoint_adjoint]
        exact hm.trans (max_le hP_ge le_rfl)
    exact le_antisymm hP_le hQ_le

/-- Intertwining between `paramContractionOp` (`eq:Oii`) and ${\bf I} - {\bf K}$ (`eq:ii1al`) via
`(featureMap K xMeas α kStar).adjoint`. -/
theorem paramContractionOp_comp_featureMap_adjoint (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (u : EuclideanSpace ℝ (Fin M)) :
    paramContractionOp K xMeas α kStar ((featureMap K xMeas α kStar).adjoint u) =
      (featureMap K xMeas α kStar).adjoint
        ((Matrix.toEuclideanLin
          ((1 : Matrix (Fin M) (Fin M) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u) := by
  rw [paramContractionOp_eq_one_sub_adjoint_comp, measurementGramMatrix_eq_comp_adjoint]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]

/-- Intertwining between `paramContractionOp` (`eq:Oii`) and ${\bf I} - {\bf K}$ (`eq:ii1al`) via
`featureMap K xMeas α kStar`. -/
theorem featureMap_comp_paramContractionOp (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    featureMap K xMeas α kStar (paramContractionOp K xMeas α kStar v) =
      (Matrix.toEuclideanLin
        ((1 : Matrix (Fin M) (Fin M) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap
        (featureMap K xMeas α kStar v) := by
  rw [paramContractionOp_eq_one_sub_adjoint_comp, measurementGramMatrix_eq_comp_adjoint]
  exact map_one_sub_adjoint_comp (featureMap K xMeas α kStar) v

/-- Overparameterized regime (`Fintype.card (Fin M) < Fintype.card (ParamIdx K N)`):
`paramContractionOp` has a nonzero eigenvector with eigenvalue `1`, so
`1 ≤ ‖paramContractionOp K xMeas α kStar‖`. -/
theorem paramContractionOp_exists_eigenvalue_one_of_card_lt (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hcard : Fintype.card (Fin M) < Fintype.card (ParamIdx K N)) :
    ∃ v : EuclideanSpace ℝ (ParamIdx K N),
      v ≠ 0 ∧ paramContractionOp K xMeas α kStar v = v ∧
      1 ≤ ‖paramContractionOp K xMeas α kStar‖ := by
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) <
        Module.finrank ℝ (EuclideanSpace ℝ (ParamIdx K N)) := by
    simpa [finrank_euclideanSpace] using hcard
  rw [paramContractionOp_eq_one_sub_adjoint_comp]
  exact exists_fixed_and_one_le_opNorm_of_finrank_lt (featureMap K xMeas α kStar) hfin

/-- Overdetermined regime (`Fintype.card (ParamIdx K N) < Fintype.card (Fin M)`):
${\bf I} - {\bf K}$ has a nonzero eigenvector with eigenvalue `1`, so `1 ≤ ‖Q‖`. -/
theorem measurementGramMatrix_exists_eigenvalue_one_of_card_lt (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hcard : Fintype.card (ParamIdx K N) < Fintype.card (Fin M)) :
    let Q := (Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap
    ∃ u : EuclideanSpace ℝ (Fin M), u ≠ 0 ∧ Q u = u ∧ 1 ≤ ‖Q‖ := by
  intro Q
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (ParamIdx K N)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) := by
    simpa [finrank_euclideanSpace] using hcard
  have hQ : Q = ContinuousLinearMap.id ℝ _ -
      ((featureMap K xMeas α kStar).adjoint).adjoint.comp
        (featureMap K xMeas α kStar).adjoint := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact measurementGramMatrix_eq_comp_adjoint xMeas α kStar
  rw [hQ]
  exact exists_fixed_and_one_le_opNorm_of_finrank_lt
    (featureMap K xMeas α kStar).adjoint hfin

/-- Spectral norm dominance $\|P\|_{\mathrm{op}} \le \|{\bf I} - {\bf K}\|_{\mathrm{op}}$ when
`featureMap K xMeas α kStar` is injective. -/
theorem paramContractionOp_opNorm_le_gram_of_injective (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hinj : Function.Injective (featureMap K xMeas α kStar)) :
    ‖paramContractionOp K xMeas α kStar‖ ≤
      ‖(Matrix.toEuclideanLin
        ((1 : Matrix (Fin M) (Fin M) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ := by
  rw [paramContractionOp_eq_one_sub_adjoint_comp, measurementGramMatrix_eq_comp_adjoint]
  exact opNorm_one_sub_adjoint_comp_le_of_injective (featureMap K xMeas α kStar) hinj

/-- Spectral norm dominance $\|{\bf I} - {\bf K}\|_{\mathrm{op}} \le \|P\|_{\mathrm{op}}$ when
`(featureMap K xMeas α kStar).adjoint` is injective. -/
theorem gram_opNorm_le_paramContractionOp_of_adjoint_injective (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hinj : Function.Injective (featureMap K xMeas α kStar).adjoint) :
    ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤
      ‖paramContractionOp K xMeas α kStar‖ := by
  rw [paramContractionOp_eq_one_sub_adjoint_comp, measurementGramMatrix_eq_comp_adjoint]
  have h := opNorm_one_sub_adjoint_comp_le_of_injective
    (featureMap K xMeas α kStar).adjoint hinj
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- Exact operator-norm equality $\|P\|_{\mathrm{op}} = \|{\bf I} - {\bf K}\|_{\mathrm{op}}$ when
parameter and measurement dimensions match
(`Fintype.card (ParamIdx K N) = Fintype.card (Fin M)`). -/
theorem paramContractionOp_opNorm_eq_gram_of_card_eq (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hcard : Fintype.card (ParamIdx K N) = Fintype.card (Fin M)) :
    ‖paramContractionOp K xMeas α kStar‖ =
      ‖(Matrix.toEuclideanLin
        ((1 : Matrix (Fin M) (Fin M) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ := by
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℝ (ParamIdx K N)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) := by
    simpa [finrank_euclideanSpace] using hcard
  rw [paramContractionOp_eq_one_sub_adjoint_comp, measurementGramMatrix_eq_comp_adjoint]
  exact opNorm_one_sub_adjoint_comp_eq_of_finrank_eq (featureMap K xMeas α kStar) hfin

end SpectralDualityAndConvergence

end Papers.arxiv_2306_09253
