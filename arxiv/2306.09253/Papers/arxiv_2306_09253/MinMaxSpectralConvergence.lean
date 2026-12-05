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

public import Papers.arxiv_2306_09253.MinMaxSpectral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spectral Operator Bounds and Measurement-Space Convergence for MinMax Networks

This module formalizes the parameter-space and measurement-space operator norm bounds
(`eq:Oii`, `eq:ii1al`), subspace/projected strict contraction bounds from Gram lower bounds, and
Theorem 2 measurement-space exponential convergence and two-sided rates
from Section 3 of Lohmiller, Gassert, and Slotine, "MinMax Networks"
(`arXiv:2306.09253v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.paramContractionOp_quad_nonneg_and_le_of_stepSize_sum`,
  `paramContractionOp_opNorm_le_of_stepSize_sum`, and
  `paramContractionOp_opNorm_le_one_of_stepSize`: quadratic-form and sharp step-size operator norm
  bounds for `paramContractionOp`.
- `Papers.arxiv_2306_09253.measurementGramMatrix_opNorm_le_of_stepSize_sum` and
  `measurementGramMatrix_opNorm_le_one_of_stepSize`: step-size operator norm bounds for
  ${\bf I} - {\bf K}$.
- `Papers.arxiv_2306_09253.paramContractionOp_strict_contraction_of_gram_lower` and
  `starProjection_paramContractionOp_strict_contraction_of_gram_lower`: invariant-subspace and
  projected strict contraction from Gram lower bounds.
- `Papers.arxiv_2306_09253.errVec_norm_sq_and_step`,
  `minmax_measurement_error_convergence`, and `minmax_measurement_error_two_sided_rate`: Theorem 2
  measurement-space error dynamics and two-sided exponential convergence bounds.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section SpectralConvergence

variable {N J M : ℕ}

/-- Quadratic form bounds $0 \le \langle v, P v \rangle \le \|v\|^2$ for `paramContractionOp`
under $J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2 \le 1$. -/
theorem paramContractionOp_quad_nonneg_and_le_of_stepSize_sum (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hsum : (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) ≤ 1)
    (v : EuclideanSpace ℝ (ParamIdx K N)) :
    0 ≤ ⟪v, paramContractionOp K xMeas α kStar v⟫ ∧
      ⟪v, paramContractionOp K xMeas α kStar v⟫ ≤ ‖v‖ ^ 2 := by
  rw [inner_paramContractionOp_self]
  have hle : ‖featureMap K xMeas α kStar v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (norm_sq_featureMap_le_stepSize_sum K xMeas α kStar v).trans
      (mul_le_of_le_one_left (sq_nonneg _) hsum)
  exact ⟨sub_nonneg.mpr hle, sub_le_self _ (sq_nonneg _)⟩

/-- Operator norm bound $\|P\|_{\mathrm{op}} \le 1$ for `paramContractionOp` (`eq:Oii`) when
$J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2 \le 1$. -/
theorem paramContractionOp_opNorm_le_of_stepSize_sum (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hsum : (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) ≤ 1) :
    ‖paramContractionOp K xMeas α kStar‖ ≤ 1 :=
  opNorm_le_of_symmetric_quad_le (paramContractionOp K xMeas α kStar)
    (paramContractionOp_symmetric K xMeas α kStar) zero_le_one
    (fun v ↦ by
      simpa only [one_mul] using
        paramContractionOp_quad_nonneg_and_le_of_stepSize_sum K xMeas α kStar hsum v)

/-- Sharp sufficient step-size bound for `paramContractionOp` (`eq:Oii`): if
$0 \le \alpha_m$ and $\alpha_m \|{\bf x}_m\| \le \frac{1}{\sqrt{M J}}$ for all $m$, then
$\|P\|_{\mathrm{op}} \le 1$. -/
theorem paramContractionOp_opNorm_le_one_of_stepSize (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hα : ∀ m : Fin M, 0 ≤ α m ∧ α m * ‖xMeas m‖ ≤ 1 / Real.sqrt (M * J)) :
    ‖paramContractionOp K xMeas α kStar‖ ≤ 1 :=
  paramContractionOp_opNorm_le_of_stepSize_sum K xMeas α kStar
    (stepSize_sum_le_one_of_pointwise xMeas α hα)

/-- Operator norm bound $\|{\bf I} - {\bf K}\|_{\mathrm{op}} \le 1$ (`eq:ii1al`) when
$J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2 \le 1$. -/
theorem measurementGramMatrix_opNorm_le_of_stepSize_sum {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hsum : (J : ℝ) * (∑ m : Fin M, α m ^ 2 * ‖xMeas m‖ ^ 2) ≤ 1) :
    ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ 1 := by
  let Q : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap
  have hQ_eq : Q = ContinuousLinearMap.id ℝ _ -
      (featureMap K xMeas α kStar).comp (featureMap K xMeas α kStar).adjoint :=
    measurementGramMatrix_eq_comp_adjoint xMeas α kStar
  have hSymm : ∀ u v : EuclideanSpace ℝ (Fin M), ⟪u, Q v⟫ = ⟪v, Q u⟫ := fun u v ↦ by
    rw [hQ_eq]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      inner_sub_right]
    rw [← ContinuousLinearMap.adjoint_inner_left (featureMap K xMeas α kStar),
      ← ContinuousLinearMap.adjoint_inner_left (featureMap K xMeas α kStar),
      real_inner_comm u v, real_inner_comm ((featureMap K xMeas α kStar).adjoint u) _]
  have hQuad : ∀ u : EuclideanSpace ℝ (Fin M), 0 ≤ ⟪u, Q u⟫ ∧ ⟪u, Q u⟫ ≤ 1 * ‖u‖ ^ 2 := by
    intro u
    have hinner : ⟪u, Q u⟫ = ‖u‖ ^ 2 -
        ∑ n : Fin M, ∑ m : Fin M, u n * measurementGramMatrix xMeas α kStar n m * u m := by
      rw [hQ_eq, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right, real_inner_self_eq_norm_sq]
      congr 1
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, featureMap_apply, featureMap_adjoint_apply, inner_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_right, measurementGramMatrix_eq_inner_activationParamVec]
      ring
    rw [hinner, one_mul]
    have hnonneg := measurementGramMatrix_quad_eq_sum_norm_sq xMeas α kStar u
    have hle := (measurementGramMatrix_quad_le xMeas α kStar u).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun m _ ↦ sq_nonneg _) hsum)
    have hnorm_sq : (∑ m : Fin M, u m ^ 2) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq] at hle
    refine ⟨sub_nonneg.mpr hle, sub_le_self _ ?_⟩
    rw [hnonneg]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  exact opNorm_le_of_symmetric_quad_le Q hSymm zero_le_one hQuad

/-- Sharp sufficient step-size bound for ${\bf I} - {\bf K}$ (`eq:ii1al`): if
$0 \le \alpha_m$ and $\alpha_m \|{\bf x}_m\| \le \frac{1}{\sqrt{M J}}$ for all $m$, then
$\|{\bf I} - {\bf K}\|_{\mathrm{op}} \le 1$. -/
theorem measurementGramMatrix_opNorm_le_one_of_stepSize {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (hα : ∀ m : Fin M, 0 ≤ α m ∧ α m * ‖xMeas m‖ ≤ 1 / Real.sqrt (M * J)) :
    ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ 1 :=
  measurementGramMatrix_opNorm_le_of_stepSize_sum xMeas α kStar
    (stepSize_sum_le_one_of_pointwise xMeas α hα)

/-- Strict contraction on a `paramContractionOp`-invariant submodule `E₀` when the Gram operator
$\Phi^* \Phi$ satisfies $\mu_{\min} \|v\|^2 \le \|\Phi v\|^2 \le \|v\|^2$ on `E₀`. -/
theorem paramContractionOp_strict_contraction_of_gram_lower (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (E₀ : Submodule ℝ (EuclideanSpace ℝ (ParamIdx K N)))
    (hInv : ∀ v ∈ E₀, paramContractionOp K xMeas α kStar v ∈ E₀)
    {μMin : ℝ} (hμ1 : μMin ≤ 1)
    (hgram : ∀ v ∈ E₀,
      μMin * ‖v‖ ^ 2 ≤ ‖featureMap K xMeas α kStar v‖ ^ 2 ∧
      ‖featureMap K xMeas α kStar v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∀ v ∈ E₀, ‖paramContractionOp K xMeas α kStar v‖ ≤ (1 - μMin) * ‖v‖ := by
  let S : E₀ →L[ℝ] E₀ :=
    { toFun := fun v ↦ ⟨paramContractionOp K xMeas α kStar v.1, hInv v.1 v.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul _ c v.1)
      cont :=
        ((paramContractionOp K xMeas α kStar).continuous.comp
          continuous_subtype_val).subtype_mk _ }
  have hSymm : ∀ u v : E₀, ⟪u, S v⟫ = ⟪v, S u⟫ := fun u v ↦
    paramContractionOp_symmetric K xMeas α kStar u.1 v.1
  have hQuad : ∀ v : E₀, 0 ≤ ⟪v, S v⟫ ∧ ⟪v, S v⟫ ≤ (1 - μMin) * ‖v‖ ^ 2 := by
    intro v
    change 0 ≤ ⟪v.1, paramContractionOp K xMeas α kStar v.1⟫ ∧
      ⟪v.1, paramContractionOp K xMeas α kStar v.1⟫ ≤ (1 - μMin) * ‖v.1‖ ^ 2
    rw [inner_paramContractionOp_self]
    have hv := hgram v.1 v.2
    exact ⟨sub_nonneg.mpr hv.2, by linarith⟩
  have hnorm := opNorm_le_of_symmetric_quad_le S hSymm (sub_nonneg.mpr hμ1) hQuad
  intro v hv
  exact (ContinuousLinearMap.le_opNorm S ⟨v, hv⟩).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- Projected strict contraction on an arbitrary submodule `E₀` (such as `activeTangentSubspace`,
without requiring invariance of `E₀` under `paramContractionOp`) when $\|\Phi w\|^2 \le \|w\|^2$
globally and $\mu_{\min} \|v\|^2 \le \|\Phi v\|^2$ on `E₀`. -/
theorem starProjection_paramContractionOp_strict_contraction_of_gram_lower (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (E₀ : Submodule ℝ (EuclideanSpace ℝ (ParamIdx K N)))
    {μMin : ℝ} (hμ1 : μMin ≤ 1)
    (hglobal : ∀ w : EuclideanSpace ℝ (ParamIdx K N),
      ‖featureMap K xMeas α kStar w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hlower : ∀ v ∈ E₀, μMin * ‖v‖ ^ 2 ≤ ‖featureMap K xMeas α kStar v‖ ^ 2) :
    ∀ v ∈ E₀,
      ‖E₀.starProjection (paramContractionOp K xMeas α kStar v)‖ ≤ (1 - μMin) * ‖v‖ := by
  let S : E₀ →L[ℝ] E₀ :=
    E₀.subtypeL.adjoint.comp ((paramContractionOp K xMeas α kStar).comp E₀.subtypeL)
  have hSymm : ∀ u v : E₀, ⟪u, S v⟫ = ⟪v, S u⟫ := fun u v ↦ by
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      Submodule.coe_subtypeL]
    exact paramContractionOp_symmetric K xMeas α kStar u.1 v.1
  have hQuad : ∀ v : E₀, 0 ≤ ⟪v, S v⟫ ∧ ⟪v, S v⟫ ≤ (1 - μMin) * ‖v‖ ^ 2 := by
    intro v
    have hinner : ⟪v, S v⟫ = ⟪(v : EuclideanSpace ℝ (ParamIdx K N)),
        paramContractionOp K xMeas α kStar v⟫ := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        Submodule.coe_subtypeL]
      rfl
    rw [hinner, inner_paramContractionOp_self]
    have h1 := hglobal v.1
    have h2 := hlower v.1 v.2
    exact ⟨sub_nonneg.mpr h1, by change ‖v.1‖ ^ 2 - _ ≤ (1 - μMin) * ‖v.1‖ ^ 2; linarith⟩
  have hnorm := opNorm_le_of_symmetric_quad_le S hSymm (sub_nonneg.mpr hμ1) hQuad
  intro v hv
  have hadj_proj : (E₀.subtypeL.adjoint (paramContractionOp K xMeas α kStar v) :
      EuclideanSpace ℝ (ParamIdx K N)) =
      E₀.starProjection (paramContractionOp K xMeas α kStar v) := by
    set w := paramContractionOp K xMeas α kStar v
    have hmem : (E₀.subtypeL.adjoint w : EuclideanSpace ℝ (ParamIdx K N)) -
        E₀.starProjection w ∈ E₀ :=
      E₀.sub_mem (E₀.subtypeL.adjoint w).2 (by
        rw [Submodule.starProjection_apply]
        exact (E₀.orthogonalProjectionOnto w).2)
    have hzero : ⟪(E₀.subtypeL.adjoint w : EuclideanSpace ℝ (ParamIdx K N)) -
        E₀.starProjection w,
        (E₀.subtypeL.adjoint w : EuclideanSpace ℝ (ParamIdx K N)) -
        E₀.starProjection w⟫ = 0 := by
      let d : E₀ := ⟨_, hmem⟩
      have hd1 : ⟪d, E₀.subtypeL.adjoint w⟫ = ⟪(d : EuclideanSpace ℝ (ParamIdx K N)), w⟫ :=
        ContinuousLinearMap.adjoint_inner_right E₀.subtypeL d w
      have hd2 : ⟪(d : EuclideanSpace ℝ (ParamIdx K N)), w - E₀.starProjection w⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero w d d.2
      rw [inner_sub_right] at hd2
      have hd1' : ⟪(d : EuclideanSpace ℝ (ParamIdx K N)),
          (E₀.subtypeL.adjoint w : EuclideanSpace ℝ (ParamIdx K N))⟫ =
          ⟪(d : EuclideanSpace ℝ (ParamIdx K N)), w⟫ := hd1
      rw [inner_sub_right]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hle := (ContinuousLinearMap.le_opNorm S ⟨v, hv⟩).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  simpa [S, ← hadj_proj] using hle

/-- Quadratic-cost identity and linear measurement-error step recurrence
$\mathbf{e}^{i+1} = ({\bf I} - {\bf K}) \mathbf{e}^i$ along an active-index-preserving
unconstrained gradient descent trajectory. -/
theorem errVec_norm_sq_and_step (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j))
    (hstep : ∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) :
    let errVec : ℕ → EuclideanSpace ℝ (Fin M) := fun i ↦
      WithLp.toLp 2 (fun m : Fin M ↦ α m * (networkEval K kind (W i) (xMeas m) - yMeas m))
    (∀ i : ℕ, quadraticCost K kind (W i) xMeas yMeas α = (1 / 2 : ℝ) * ‖errVec i‖ ^ 2) ∧
    (∀ i : ℕ, errVec (i + 1) = (Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap (errVec i)) := by
  intro errVec
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [quadraticCost_apply, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [errVec, Real.norm_eq_abs, sq_abs]
    ring
  · ext n
    have hact_next : ∀ m : Fin M, ∀ j : Fin J,
        IsActiveBasicIndex (kind j)
          (unconstrainedGradStep K kind xMeas yMeas α kStar (W i) j)
          (xMeas m) (kStar m j) := by
      rw [← hstep i]; exact hact (i + 1)
    change (errVec (i + 1)).ofLp n =
      (((1 : Matrix (Fin M) (Fin M) ℝ) - measurementGramMatrix xMeas α kStar).mulVec
        (errVec i).ofLp) n
    simp only [errVec, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [hstep i]
    exact weighted_measurement_error_unconstrained_step K kind xMeas yMeas α kStar (W i)
      (hact i) hact_next n

/-- Theorem 2 (`\label{th:1Dv2dis}`, measurement-error exponential convergence):
For static measurements ${\bf x}_m^{i+1} = {\bf x}_m^i$, static target values $y_m$, and
static weights $\alpha_m$, if unconstrained gradient descent (`eq:unconlear`) preserves the active
basic indices $k^*(m, j)$ across steps (such as in concave-side learning) and the contraction
matrix ${\bf I} - {\bf K}$ (`eq:ii1al`) has Euclidean operator norm bounded by
$\sigma_{\max} \ge 0$, then the quadratic cost contracts exponentially:
$V(\hat{\bf W}^k) \le \sigma_{\max}^{2k} V(\hat{\bf W}^0)$ for all $k \in \mathbb{N}$. -/
theorem minmax_measurement_error_convergence (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hmat : ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ σMax)
    (W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j))
    (hstep : ∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) :
    ∀ k : ℕ,
      quadraticCost K kind (W k) xMeas yMeas α ≤
        σMax ^ (2 * k) * quadraticCost K kind (W 0) xMeas yMeas α := by
  obtain ⟨herr_norm_sq, herr_step⟩ :=
    errVec_norm_sq_and_step K kind xMeas yMeas α kStar W hact hstep
  set errVec : ℕ → EuclideanSpace ℝ (Fin M) := fun i ↦
    WithLp.toLp 2 (fun m : Fin M ↦ α m * (networkEval K kind (W i) (xMeas m) - yMeas m))
  have herr_bound : ∀ k : ℕ, ‖errVec k‖ ≤ σMax ^ k * ‖errVec 0‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [herr_step k]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hmat ih (norm_nonneg _) hσ).trans_eq (by ring))
  intro k
  rw [herr_norm_sq k, herr_norm_sq 0]
  have hsq : ‖errVec k‖ ^ 2 ≤ (σMax ^ k * ‖errVec 0‖) ^ 2 := by
    nlinarith [herr_bound k, norm_nonneg (errVec k), pow_nonneg hσ k, norm_nonneg (errVec 0)]
  calc (1 / 2 : ℝ) * ‖errVec k‖ ^ 2
      ≤ (1 / 2 : ℝ) * (σMax ^ k * ‖errVec 0‖) ^ 2 := by linarith
    _ = σMax ^ (2 * k) * ((1 / 2 : ℝ) * ‖errVec 0‖ ^ 2) := by rw [pow_mul, mul_pow]; ring

/-- Two-sided measurement-space exponential convergence/expansion rate (`\label{th:1Dv2dis}`,
`eq:ii1al`): for static measurements, weights, and active indices `kStar`, if unconstrained
gradient descent (`eq:unconlear`) preserves active basic indices across steps and
$\sigma_{\min} \|u\| \le \|({\bf I} - {\bf K}) u\| \le \sigma_{\max} \|u\|$ with
$0 \le \sigma_{\min}, \sigma_{\max}$, then
$\sigma_{\min}^{2k} V(\hat{\bf W}^0) \le V(\hat{\bf W}^k)$ and
$V(\hat{\bf W}^k) \le \sigma_{\max}^{2k} V(\hat{\bf W}^0)$ for all $k \in \mathbb{N}$. -/
theorem minmax_measurement_error_two_sided_rate (K : Fin J → ℕ)
    [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    {σMin σMax : ℝ} (hσMin : 0 ≤ σMin) (hσMax : 0 ≤ σMax)
    (hmat : ∀ u : EuclideanSpace ℝ (Fin M),
      σMin * ‖u‖ ≤ ‖(Matrix.toEuclideanLin
        ((1 : Matrix (Fin M) (Fin M) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ∧
      ‖(Matrix.toEuclideanLin
        ((1 : Matrix (Fin M) (Fin M) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ≤ σMax * ‖u‖)
    (W : ℕ → (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ i : ℕ, ∀ m : Fin M, ∀ j : Fin J,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j))
    (hstep : ∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) :
    ∀ k : ℕ,
      σMin ^ (2 * k) * quadraticCost K kind (W 0) xMeas yMeas α ≤
        quadraticCost K kind (W k) xMeas yMeas α ∧
      quadraticCost K kind (W k) xMeas yMeas α ≤
        σMax ^ (2 * k) * quadraticCost K kind (W 0) xMeas yMeas α := by
  have hupper := minmax_measurement_error_convergence K kind xMeas yMeas α kStar hσMax
    ((ContinuousLinearMap.opNorm_le_iff hσMax).mpr fun u ↦ (hmat u).2) W hact hstep
  obtain ⟨herr_norm_sq, herr_step⟩ :=
    errVec_norm_sq_and_step K kind xMeas yMeas α kStar W hact hstep
  set errVec : ℕ → EuclideanSpace ℝ (Fin M) := fun i ↦
    WithLp.toLp 2 (fun m : Fin M ↦ α m * (networkEval K kind (W i) (xMeas m) - yMeas m))
  have herr_lower : ∀ k : ℕ, σMin ^ k * ‖errVec 0‖ ≤ ‖errVec k‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [herr_step k]
      calc σMin ^ (k + 1) * ‖errVec 0‖
          = σMin * (σMin ^ k * ‖errVec 0‖) := by ring
        _ ≤ σMin * ‖errVec k‖ := mul_le_mul_of_nonneg_left ih hσMin
        _ ≤ ‖(Matrix.toEuclideanLin
            ((1 : Matrix (Fin M) (Fin M) ℝ) -
              measurementGramMatrix xMeas α kStar)).toContinuousLinearMap (errVec k)‖ :=
            (hmat (errVec k)).1
  intro k
  refine ⟨?_, hupper k⟩
  rw [herr_norm_sq k, herr_norm_sq 0]
  have h0_nn : 0 ≤ σMin ^ k * ‖errVec 0‖ := mul_nonneg (pow_nonneg hσMin k) (norm_nonneg _)
  have hsq : (σMin ^ k * ‖errVec 0‖) ^ 2 ≤ ‖errVec k‖ ^ 2 := by
    nlinarith [herr_lower k, h0_nn, norm_nonneg (errVec k)]
  calc σMin ^ (2 * k) * ((1 / 2 : ℝ) * ‖errVec 0‖ ^ 2)
      = (1 / 2 : ℝ) * (σMin ^ k * ‖errVec 0‖) ^ 2 := by rw [pow_mul, mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) * ‖errVec k‖ ^ 2 := by linarith

end SpectralConvergence

end Papers.arxiv_2306_09253
