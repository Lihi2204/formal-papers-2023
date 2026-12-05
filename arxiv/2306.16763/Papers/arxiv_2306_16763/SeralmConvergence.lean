module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.SeralmConcentration

/-!
# Probabilistic Non-Asymptotic and Asymptotic Convergence of S-ERALM

Adapted multi-step Gauss–Seidel S-ERALM trajectories on `SeralmSampleSpace`, repaired kernel
spectral-norm and Poisson sample-size conditions, non-asymptotic probabilistic stationarity
convergence, and asymptotic convergence in probability under mesh refinement under standard Lean
axioms.

## Main declarations

* `IsAdaptedSeralmTrajectory`: adapted Gauss–Seidel trajectory `(X, Xtilde)` on
  `SeralmSampleSpace` with step size `alpha ∈ (0, 1]`.
* `HasSeralmKernelSampling`: repaired kernel spectral-norm, Poisson sample-size, and subproblem
  optimality/dual-scaling conditions on `Feas`.
* `seralm_average_residual_prob_bound`: non-asymptotic probabilistic stationarity convergence of
  S-ERALM on the implication event `{ω | ω ∈ Feas → ...}` (`Feasᶜ ∪ ...`) and jointly on
  `{ω ∈ Feas | ...}`.
* `seralm_asymptotic_average_residual_in_prob`: asymptotic convergence in probability of the
  S-ERALM average stationarity residual to `0` as mesh dimension grows.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3, Theorem 2, and Corollary 2, & Appendix B: `IsAdaptedSeralmTrajectory`,
  `HasSeralmKernelSampling`, `seralm_average_residual_prob_bound`,
  `seralm_asymptotic_average_residual_in_prob`.

## Formalization Notes

* Section 4, Theorem 2 uses the clamped Boole single-step
  probability `seralmStepProb` for the coupled sample-cardinality and spectral-norm events, and
  Assumption 3 / Appendix B require nonnegative block gradients `C_{jk} ≥ 0` and bounded
  `dualScalingFactor` on the subproblem-feasible event `Feas` (counterexamples in `SeralmErrata`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2306_16763

private lemma continuous_l2_opNorm_coords {m n : ℕ} :
    Continuous (fun z : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun j k ↦ z (j, k)‖) := by
  let e := EuclideanSpace.equiv (Fin m × Fin n) ℝ
  let g : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ ‖Matrix.of fun j k ↦ e u (j, k)‖
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq]
    refine (abs_norm_sub_norm_le _ _).trans ((l2_opNorm_le_matNorm _).trans_eq ?_)
    rw [matNorm_def, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  convert hlip.continuous.comp e.symm.continuous using 1; ext z; simp [g, e]

/-! ### Adapted S-ERALM trajectories and kernel/sampling regime -/

/-- Adapted Gauss–Seidel iterate trajectory `(X, Xtilde)` on `SeralmSampleSpace m n tMax` with
constant step size `alpha ∈ (0, 1]` starting from `X₀ ∈ multiTransportPolytope a b`. -/
def IsAdaptedSeralmTrajectory {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (alpha : ℝ) (tMax : ℕ)
    (X₀ : BlockMatrix m n) (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n) : Prop :=
  0 < alpha ∧ alpha ≤ 1 ∧ X₀ ∈ multiTransportPolytope a b ∧ (∀ ω, X ω 0 = X₀) ∧
  (∀ ω (t : Fin tMax) i, Xtilde ω t.val i ∈ transportPolytope (a i) (b i)) ∧
  (∀ ω (t : Fin tMax) i,
    X ω (t.val + 1) i = (1 - alpha) • X ω t.val i + alpha • Xtilde ω t.val i) ∧
  (∀ (t : Fin tMax) i j k, Measurable fun ω : SeralmSampleSpace m n tMax ↦ Xtilde ω t.val i j k) ∧
  (∀ (t : Fin tMax) i (ω₁ ω₂ : SeralmSampleSpace m n tMax),
    (∀ (s : Fin tMax) j, (s < t ∨ (s = t ∧ j ≤ i)) → ω₁ s j = ω₂ s j) →
    Xtilde ω₁ t.val i = Xtilde ω₂ t.val i)

theorem isAdaptedSeralmTrajectory_def {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (alpha : ℝ) (tMax : ℕ)
    (X₀ : BlockMatrix m n) (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n) :
    IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde =
      (0 < alpha ∧ alpha ≤ 1 ∧ X₀ ∈ multiTransportPolytope a b ∧ (∀ ω, X ω 0 = X₀) ∧
      (∀ ω (t : Fin tMax) i, Xtilde ω t.val i ∈ transportPolytope (a i) (b i)) ∧
      (∀ ω (t : Fin tMax) i,
        X ω (t.val + 1) i = (1 - alpha) • X ω t.val i + alpha • Xtilde ω t.val i) ∧
      (∀ (t : Fin tMax) i j k,
        Measurable fun ω : SeralmSampleSpace m n tMax ↦ Xtilde ω t.val i j k) ∧
      (∀ (t : Fin tMax) i (ω₁ ω₂ : SeralmSampleSpace m n tMax),
        (∀ (s : Fin tMax) j, (s < t ∨ (s = t ∧ j ≤ i)) → ω₁ s j = ω₂ s j) →
        Xtilde ω₁ t.val i = Xtilde ω₂ t.val i)) := rfl

@[simp, grind =]
theorem isAdaptedSeralmTrajectory_iff {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {alpha : ℝ} {tMax : ℕ}
    {X₀ : BlockMatrix m n} {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n} :
    IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde ↔
      0 < alpha ∧ alpha ≤ 1 ∧ X₀ ∈ multiTransportPolytope a b ∧ (∀ ω, X ω 0 = X₀) ∧
      (∀ ω (t : Fin tMax) i, Xtilde ω t.val i ∈ transportPolytope (a i) (b i)) ∧
      (∀ ω (t : Fin tMax) i,
        X ω (t.val + 1) i = (1 - alpha) • X ω t.val i + alpha • Xtilde ω t.val i) ∧
      (∀ (t : Fin tMax) i j k,
        Measurable fun ω : SeralmSampleSpace m n tMax ↦ Xtilde ω t.val i j k) ∧
      (∀ (t : Fin tMax) i (ω₁ ω₂ : SeralmSampleSpace m n tMax),
        (∀ (s : Fin tMax) j, (s < t ∨ (s = t ∧ j ≤ i)) → ω₁ s j = ω₂ s j) →
        Xtilde ω₁ t.val i = Xtilde ω₂ t.val i) := Iff.rfl

/-- Repaired kernel spectral-norm, Poisson sample-size, and subproblem optimality/dual-scaling
conditions on `Feas ⊆ SeralmSampleSpace m n tMax`. -/
def HasSeralmKernelSampling {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lamHat gamma nu c1 c2_hat eps : ℝ) (n_s : Fin N → ℕ) (tMax : ℕ)
    (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
    (Feas : Set (SeralmSampleSpace m n tMax)) : Prop :=
  (1 / 2 < nu ∧ nu ≤ 1) ∧ 0 < c1 ∧ 0 ≤ c2_hat ∧ (0 ≤ gamma ∧ gamma < 1) ∧ 0 < eps ∧
  (∀ i, 0 < minMarginWeight (a i) (b i)) ∧
  (∀ ω (t : Fin tMax) i,
    let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
    let C := grad i P_cur
    (∀ j k, 0 ≤ C j k) ∧ (((m i + n i : ℕ) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C lamHat‖) ∧
    (∀ j k, (n_s i : ℝ) * samplingProb gamma (a i) (b i) (X ω t.val i) j k ≤ 1)) ∧
  (∀ i, 8 * ((m i + n i : ℕ) : ℝ) ^ (1 - 2 * nu) * (Real.log ((m i + n i : ℕ) : ℝ)) ^ 4 /
      ((1 - gamma) * minMarginWeight (a i) (b i) * (Real.log (1 + eps)) ^ 4) ≤ (n_s i : ℝ)) ∧
  (∀ ω ∈ Feas, ∀ (t : Fin tMax) i,
    let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
    let C := grad i P_cur
    let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
    let I := unifSampledSupport pStar (ω t i)
    let Chat := effectiveCost C lamHat pStar I
    let Ψhat := sampledKernel (gibbsKernel C lamHat) pStar I
    Xtilde ω t.val i ∈ Matrix.sparseTransportPolytope I (a i) (b i) ∧
    IsMinOn (fun T ↦ matInner Chat T + lamHat * negEntropy T)
      (Matrix.sparseTransportPolytope I (a i) (b i)) (Xtilde ω t.val i) ∧
    ∃ uStar vStar,
      IsMinOn (Function.uncurry (dualObj (a i) (b i) lamHat Ψhat)) Set.univ (uStar, vStar) ∧
      dualScalingFactor lamHat Ψhat uStar vStar ≤ c2_hat)

theorem hasSeralmKernelSampling_def {N : ℕ} {m n : Fin N → ℕ}
    (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lamHat gamma nu c1 c2_hat eps : ℝ) (n_s : Fin N → ℕ) (tMax : ℕ)
    (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
    (Feas : Set (SeralmSampleSpace m n tMax)) :
    HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas =
      ((1 / 2 < nu ∧ nu ≤ 1) ∧ 0 < c1 ∧ 0 ≤ c2_hat ∧ (0 ≤ gamma ∧ gamma < 1) ∧ 0 < eps ∧
      (∀ i, 0 < minMarginWeight (a i) (b i)) ∧
      (∀ ω (t : Fin tMax) i,
        let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
        let C := grad i P_cur
        (∀ j k, 0 ≤ C j k) ∧ (((m i + n i : ℕ) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C lamHat‖) ∧
        (∀ j k, (n_s i : ℝ) * samplingProb gamma (a i) (b i) (X ω t.val i) j k ≤ 1)) ∧
      (∀ i, 8 * ((m i + n i : ℕ) : ℝ) ^ (1 - 2 * nu) * (Real.log ((m i + n i : ℕ) : ℝ)) ^ 4 /
          ((1 - gamma) * minMarginWeight (a i) (b i) * (Real.log (1 + eps)) ^ 4) ≤ (n_s i : ℝ)) ∧
      (∀ ω ∈ Feas, ∀ (t : Fin tMax) i,
        let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
        let C := grad i P_cur
        let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
        let I := unifSampledSupport pStar (ω t i)
        let Chat := effectiveCost C lamHat pStar I
        let Ψhat := sampledKernel (gibbsKernel C lamHat) pStar I
        Xtilde ω t.val i ∈ Matrix.sparseTransportPolytope I (a i) (b i) ∧
        IsMinOn (fun T ↦ matInner Chat T + lamHat * negEntropy T)
          (Matrix.sparseTransportPolytope I (a i) (b i)) (Xtilde ω t.val i) ∧
        ∃ uStar vStar,
          IsMinOn (Function.uncurry (dualObj (a i) (b i) lamHat Ψhat)) Set.univ (uStar, vStar) ∧
          dualScalingFactor lamHat Ψhat uStar vStar ≤ c2_hat)) := rfl

@[simp, grind =]
theorem hasSeralmKernelSampling_iff {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lamHat gamma nu c1 c2_hat eps : ℝ} {n_s : Fin N → ℕ} {tMax : ℕ}
    {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    {Feas : Set (SeralmSampleSpace m n tMax)} :
    HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas ↔
      (1 / 2 < nu ∧ nu ≤ 1) ∧ 0 < c1 ∧ 0 ≤ c2_hat ∧ (0 ≤ gamma ∧ gamma < 1) ∧ 0 < eps ∧
      (∀ i, 0 < minMarginWeight (a i) (b i)) ∧
      (∀ ω (t : Fin tMax) i,
        let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
        let C := grad i P_cur
        (∀ j k, 0 ≤ C j k) ∧ (((m i + n i : ℕ) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C lamHat‖) ∧
        (∀ j k, (n_s i : ℝ) * samplingProb gamma (a i) (b i) (X ω t.val i) j k ≤ 1)) ∧
      (∀ i, 8 * ((m i + n i : ℕ) : ℝ) ^ (1 - 2 * nu) * (Real.log ((m i + n i : ℕ) : ℝ)) ^ 4 /
          ((1 - gamma) * minMarginWeight (a i) (b i) * (Real.log (1 + eps)) ^ 4) ≤ (n_s i : ℝ)) ∧
      (∀ ω ∈ Feas, ∀ (t : Fin tMax) i,
        let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
        let C := grad i P_cur
        let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
        let I := unifSampledSupport pStar (ω t i)
        let Chat := effectiveCost C lamHat pStar I
        let Ψhat := sampledKernel (gibbsKernel C lamHat) pStar I
        Xtilde ω t.val i ∈ Matrix.sparseTransportPolytope I (a i) (b i) ∧
        IsMinOn (fun T ↦ matInner Chat T + lamHat * negEntropy T)
          (Matrix.sparseTransportPolytope I (a i) (b i)) (Xtilde ω t.val i) ∧
        ∃ uStar vStar,
          IsMinOn (Function.uncurry (dualObj (a i) (b i) lamHat Ψhat)) Set.univ (uStar, vStar) ∧
          dualScalingFactor lamHat Ψhat uStar vStar ≤ c2_hat) := Iff.rfl

/-- Every iterate `X ω s` (`s ≤ tMax`) of an adapted S-ERALM trajectory stays in
`multiTransportPolytope a b`. -/
theorem IsAdaptedSeralmTrajectory.mem_polytope {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {alpha : ℝ} {tMax : ℕ}
    {X₀ : BlockMatrix m n} {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde)
    (ω : SeralmSampleSpace m n tMax) : ∀ s ≤ tMax, X ω s ∈ multiTransportPolytope a b
  | 0, _ => htraj.2.2.2.1 ω ▸ htraj.2.2.1
  | s + 1, hs => fun i ↦ by
      let t : Fin tMax := ⟨s, hs⟩
      rw [show X ω (s + 1) i = X ω (t.val + 1) i from rfl, htraj.2.2.2.2.2.1 ω t i]
      exact convex_transportPolytope (a i) (b i) (htraj.mem_polytope ω s (Nat.le_of_lt hs) i)
        (htraj.2.2.2.2.1 ω t i) (sub_nonneg.2 htraj.2.1) htraj.1.le (sub_add_cancel 1 alpha)

private lemma IsAdaptedSeralmTrajectory.measurable_X {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {alpha : ℝ} {tMax : ℕ}
    {X₀ : BlockMatrix m n} {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde) :
    ∀ s ≤ tMax, ∀ i j k, Measurable fun ω : SeralmSampleSpace m n tMax ↦ X ω s i j k
  | 0, _, i, j, k => by
      simpa only [htraj.2.2.2.1] using (measurable_const : Measurable fun _ ↦ X₀ i j k)
  | s + 1, hs, i, j, k => by
      let t : Fin tMax := ⟨s, hs⟩
      have hupd : (fun ω ↦ X ω (s + 1) i j k) = fun ω ↦
          (1 - alpha) * X ω s i j k + alpha * Xtilde ω t.val i j k := by
        ext ω; simpa [Matrix.add_apply, Matrix.smul_apply] using
          congrArg (fun M ↦ M j k) (htraj.2.2.2.2.2.1 ω t i)
      rw [hupd]
      exact ((htraj.measurable_X s (Nat.le_of_lt hs) i j k).const_mul (1 - alpha)).add
        ((htraj.2.2.2.2.2.2.1 t i j k).const_mul alpha)

private lemma IsAdaptedSeralmTrajectory.eq_of_lt {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {alpha : ℝ} {tMax : ℕ}
    {X₀ : BlockMatrix m n} {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde) :
    ∀ s ≤ tMax, ∀ ω₁ ω₂ : SeralmSampleSpace m n tMax,
      (∀ (r : Fin tMax) j, r.val < s → ω₁ r j = ω₂ r j) → X ω₁ s = X ω₂ s
  | 0, _, ω₁, ω₂, _ => by rw [htraj.2.2.2.1 ω₁, htraj.2.2.2.1 ω₂]
  | s + 1, hs, ω₁, ω₂, hω => funext fun i ↦ by
      let t : Fin tMax := ⟨s, hs⟩
      rw [show X ω₁ (s + 1) i = X ω₁ (t.val + 1) i from rfl, htraj.2.2.2.2.2.1 ω₁ t i,
        show X ω₂ (s + 1) i = X ω₂ (t.val + 1) i from rfl, htraj.2.2.2.2.2.1 ω₂ t i,
        htraj.eq_of_lt s (Nat.le_of_lt hs) ω₁ ω₂ fun r j hr ↦ hω r j (Nat.lt_succ_of_lt hr),
        htraj.2.2.2.2.2.2.2 t i ω₁ ω₂ fun r j hrj ↦
          hω r j (hrj.elim Nat.lt_succ_of_lt fun ⟨heq, _⟩ ↦ heq ▸ Nat.lt_succ_self s)]

/-- Predictability of `X ω t.val` and `updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val` with
respect to strict lexicographic predecessors `(t', i') < (t, i)`. -/
theorem IsAdaptedSeralmTrajectory.predictable_at {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {alpha : ℝ} {tMax : ℕ}
    {X₀ : BlockMatrix m n} {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b alpha tMax X₀ X Xtilde)
    (t : Fin tMax) (i : Fin N) {ω₁ ω₂ : SeralmSampleSpace m n tMax}
    (hω : ∀ (t' : Fin tMax) (i' : Fin N), (t' < t ∨ (t' = t ∧ i' < i)) → ω₁ t' i' = ω₂ t' i') :
    X ω₁ t.val = X ω₂ t.val ∧
    updatePrefix (X ω₁ t.val) (X ω₁ (t.val + 1)) i.val =
      updatePrefix (X ω₂ t.val) (X ω₂ (t.val + 1)) i.val := by
  have hXt := htraj.eq_of_lt t.val (Nat.le_of_lt t.isLt) ω₁ ω₂ fun r j hr ↦ hω r j (Or.inl hr)
  refine ⟨hXt, funext fun j ↦ ?_⟩
  by_cases hji : (j : ℕ) < i.val
  · rw [updatePrefix_apply_lt _ _ hji, updatePrefix_apply_lt _ _ hji,
      htraj.2.2.2.2.2.1 ω₁ t j, htraj.2.2.2.2.2.1 ω₂ t j, hXt,
      htraj.2.2.2.2.2.2.2 t j ω₁ ω₂ fun r l hrl ↦
        hω r l (hrl.elim Or.inl fun ⟨hr, hl⟩ ↦ Or.inr ⟨hr, lt_of_le_of_lt hl hji⟩)]
  · rw [updatePrefix_apply_ge _ _ (not_lt.1 hji), updatePrefix_apply_ge _ _ (not_lt.1 hji), hXt]

private lemma measurable_grad_entry_of_lipschitz {N : ℕ} {m n : Fin N → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {L : ℝ}
    {f : BlockMatrix m n → ℝ} {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {P : Ω → BlockMatrix m n}
    (hP_mem : ∀ ω, P ω ∈ multiTransportPolytope a b)
    (hP_meas : ∀ l r c, Measurable fun ω ↦ P ω l r c)
    (i : Fin N) (j : Fin (m i)) (k : Fin (n i)) :
    Measurable fun ω ↦ grad i (P ω) j k := by
  let Idx := Σ l : Fin N, Fin (m l) × Fin (n l)
  let toBlock : (Idx → ℝ) → BlockMatrix m n := fun v l ↦ Matrix.of fun r c ↦ v ⟨l, (r, c)⟩
  let ofBlock : BlockMatrix m n → (Idx → ℝ) := fun Y p ↦ Y p.1 p.2.1 p.2.2
  have hto_of : ∀ Y, toBlock (ofBlock Y) = Y := fun Y ↦ by funext l; ext r c; rfl
  let S : Set (Idx → ℝ) := {v | toBlock v ∈ multiTransportPolytope a b}
  have hvec_m : Measurable (fun ω ↦ ofBlock (P ω)) :=
    measurable_pi_iff.2 fun p ↦ hP_meas p.1 p.2.1 p.2.2
  let φ : Ω → S := fun ω ↦
    ⟨ofBlock (P ω), by dsimp only [S]; rw [Set.mem_ofPred, hto_of]; exact hP_mem ω⟩
  let g : S → ℝ := fun u ↦ grad i (toBlock u.1) j k
  let K_lip : ℝ := L * Real.sqrt (Fintype.card Idx : ℝ)
  have hK_nn : 0 ≤ K_lip := mul_nonneg hL.1 (Real.sqrt_nonneg _)
  have hg_lip : LipschitzWith (Real.toNNReal K_lip) g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal K_lip hK_nn, Subtype.dist_eq]
    have hent : |grad i (toBlock u.1) j k - grad i (toBlock v.1) j k| ≤
        matNorm (grad i (toBlock u.1) - grad i (toBlock v.1)) := by
      refine le_of_sq_le_sq ?_ (matNorm_nonneg _); rw [sq_abs, matNorm_sq]
      exact (Finset.single_le_sum
        (f := fun k' ↦ ((grad i (toBlock u.1) - grad i (toBlock v.1)) j k') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum
          (f := fun j' ↦ ∑ k', ((grad i (toBlock u.1) - grad i (toBlock v.1)) j' k') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    have hbn : blockNorm (toBlock u.1 - toBlock v.1) ≤
        Real.sqrt (Fintype.card Idx : ℝ) * dist u.1 v.1 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      rw [blockNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hsum_idx : (∑ l : Fin N, (matNorm ((toBlock u.1 - toBlock v.1) l)) ^ 2) =
          ∑ p : Idx, (u.1 p - v.1 p) ^ 2 := by
        simp_rw [matNorm_sq]; rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Fintype.sum_prod_type]; rfl
      rw [hsum_idx]
      exact (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by
        have hd : |u.1 p - v.1 p| ≤ dist u.1 v.1 := by
          simpa only [Real.dist_eq] using dist_le_pi_dist u.1 v.1 p
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact (hent.trans (hL.2.2 i _ u.2 _ v.2)).trans
      ((mul_le_mul_of_nonneg_left hbn hL.1).trans_eq (by dsimp only [K_lip]; ring))
  have hgf : (fun ω ↦ grad i (P ω) j k) = g ∘ φ := funext fun ω ↦ by simp [g, φ, hto_of]
  rw [hgf]
  exact hg_lip.continuous.measurable.comp hvec_m.subtype_mk

private lemma ratio_one_sub_le {r s : ℝ} (hrs : r ≤ s) (hs1 : s < 1) :
    r / (1 - r) ≤ s / (1 - s) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma seralm_det_residual_on_good {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L : ℝ} (hL_pos : 0 < L) {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) (fLow : ℝ)
    (hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y)
    {lamHat : ℝ} (hlam : 0 < lamHat) {tMax : ℕ} (htMax_pos : 0 < tMax) {X₀ : BlockMatrix m n}
    {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (f X₀) fLow tMax)
      tMax X₀ X Xtilde)
    {gamma nu c1 c2_hat eps : ℝ} {n_s : Fin N → ℕ} {Feas : Set (SeralmSampleSpace m n tMax)}
    (hsamp : HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas)
    {zeta iota : ℝ} (hzeta : 0 ≤ zeta)
    (hdim : ∀ i, Real.exp (Real.sqrt (seralmSpectralConst c1 eps zeta)) < ((m i + n i : ℕ) : ℝ))
    {ω : SeralmSampleSpace m n tMax} (hFeas : ω ∈ Feas)
    (hgood : ∀ (t : Fin tMax) (i : Fin N),
      let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
      let Ψ := gibbsKernel (grad i P_cur) lamHat
      let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
      let I := unifSampledSupport pStar (ω t i)
      ((I.card : ℝ) < (n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) ∧
      ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ <
        seralmSpectralConst c1 eps zeta / (Real.log ((m i + n i : ℕ) : ℝ)) ^ 2) :
    let alpha := eralmOptimalStepSize a b L (f X₀) fLow tMax
    let c3 := seralmSpectralConst c1 eps zeta
    (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat) (fun _ ↦ alpha)
      (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
      (fun i ↦ unifSampledSupport
        (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
      (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
    0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t) ∧
    (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t) ≤
      seralmUpperBound a b L (f X₀) fLow tMax lamHat gamma iota c2_hat c3 n_s := by
  intro alpha c3
  obtain ⟨hnu, hc1, hc2_hat, hgamma, heps, hw, hkern, hns_lb, hsub⟩ := hsamp
  have hc3_pos : 0 < c3 := seralmSpectralConst_pos hc1 heps hzeta
  have hsteps : ∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat) (fun _ ↦ alpha)
      (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
      (fun i ↦ unifSampledSupport
        (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
      (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1)) := fun t ↦
    ⟨fun _ ↦ hlam, fun _ ↦ ⟨htraj.1, htraj.2.1⟩, fun i ↦ (hsub ω hFeas t i).1,
      fun i ↦ (hsub ω hFeas t i).2.1, fun i ↦ htraj.2.2.2.2.2.1 ω t i⟩
  refine ⟨hsteps, mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs ↦
    totalResidual_nonneg grad (htraj.mem_polytope ω s (Nat.le_of_lt (Finset.mem_range.1 hs)))), ?_⟩
  let dBar := maxDiamBound a b; let hBar := maxNegEntropyOuterProd a b
  have hdBar_pos : 0 < dBar := maxDiamBound_pos hN ha hb ha1 hb1
  let err_i : Fin N → ℝ := fun i ↦ 2 * lamHat * hBar +
    lamHat * dBar * (Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
      Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) +
    lamHat * ((c2_hat * c3) / ((Real.log ((m i + n i : ℕ) : ℝ)) ^ 2 - c3))
  have hstep_res : ∀ t : Fin tMax, totalResidual a b grad (X ω t.val) ≤
      (f (X ω t.val) - f (X ω (t.val + 1))) / alpha +
      2 * dBar ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha + ∑ i : Fin N, err_i i := by
    intro t
    have hXt_mem := htraj.mem_polytope ω t.val (Nat.le_of_lt t.isLt)
    have hXn_mem := htraj.mem_polytope ω (t.val + 1) (Nat.succ_le_of_lt t.isLt)
    have hblock_diff : blockNorm (X ω (t.val + 1) - X ω t.val) ≤
        2 * dBar * alpha * Real.sqrt N := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hdBar_pos.le)
        htraj.1.le) (Real.sqrt_nonneg _))
      rw [blockNorm_sq]
      have hterm : ∀ j : Fin N, (matNorm ((X ω (t.val + 1) - X ω t.val) j)) ^ 2 ≤
          (2 * dBar * alpha) ^ 2 := fun j ↦ by
        have hsub_j : (X ω (t.val + 1) - X ω t.val) j =
            alpha • (Xtilde ω t.val j - X ω t.val j) := by
          change X ω (t.val + 1) j - X ω t.val j = _
          rw [htraj.2.2.2.2.2.1 ω t j, sub_smul, one_smul, smul_sub]; abel
        have h1 : matNorm ((X ω (t.val + 1) - X ω t.val) j) ≤ 2 * dBar * alpha := by
          rw [hsub_j, matNorm_smul, abs_of_pos htraj.1]
          have hd := (matNorm_sub_le_two_mul_diamBound (htraj.2.2.2.2.1 ω t j) (hXt_mem j)).trans
            (mul_le_mul_of_nonneg_left (diamBound_le_maxDiamBound a b j) zero_le_two)
          exact (mul_le_mul_of_nonneg_left hd htraj.1.le).trans_eq (by ring)
        exact pow_le_pow_left₀ (matNorm_nonneg _) h1 2
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by simp [mul_pow (2 * dBar * alpha), Real.sq_sqrt (Nat.cast_nonneg N)]; ring)
    have hper_i : ∀ i : Fin N, alpha * blockResidual a b grad i (X ω t.val) ≤
        f (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val) -
          f (updatePrefix (X ω t.val) (X ω (t.val + 1)) (i.val + 1)) +
        2 * dBar ^ 2 * alpha ^ 2 * L * (2 * Real.sqrt N + 1) + alpha * err_i i := fun i ↦ by
      let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val; let C := grad i P_cur
      let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
      let I := unifSampledSupport pStar (ω t i)
      let Ψ := gibbsKernel C lamHat; let Ψhat := sampledKernel Ψ pStar I
      obtain ⟨Xbar, hXbar_mem, hXbar_min⟩ :=
        exists_isMinOn_linear_transportPolytope ⟨X ω t.val i, hXt_mem i⟩ C
      have hdecomp := (hsteps t).step_residual_bound hL hXt_mem i hXbar_mem hXbar_min
      obtain ⟨hcard_lt, hspec_lt⟩ := hgood t i
      let Mi : ℝ := ((m i + n i : ℕ) : ℝ)
      have hM_gt_exp : Real.exp (Real.sqrt c3) < Mi := hdim i
      have hM_pos : 0 < Mi := lt_of_lt_of_le (Real.exp_pos _) hM_gt_exp.le
      have hlogM_gt : Real.sqrt c3 < Real.log Mi :=
        Real.log_exp (Real.sqrt c3) ▸ Real.log_lt_log (Real.exp_pos _) hM_gt_exp
      have hc3_lt_sq : c3 < (Real.log Mi) ^ 2 := by
        simpa [Real.sq_sqrt hc3_pos.le] using
          pow_lt_pow_left₀ hlogM_gt (Real.sqrt_nonneg c3) (by norm_num : 2 ≠ 0)
      have hlogM_pos : 0 < Real.log Mi := lt_of_lt_of_le (Real.sqrt_pos.2 hc3_pos) hlogM_gt.le
      have hns_pos : 0 < n_s i := Nat.cast_pos.1 <| lt_of_lt_of_le
        (div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM_pos _))
          (pow_pos hlogM_pos 4)) (mul_pos (mul_pos (sub_pos.2 hgamma.2) (hw i))
            (pow_pos (Real.log_pos (by linarith)) 4))) (hns_lb i)
      have hmn_pos : 0 < m i ∧ 0 < n i := by
        by_contra hnot; have hwi := hw i; simp [minMarginWeight_def, hnot] at hwi
      have hXi_nn := (mem_transportPolytope_iff.1 (hXt_mem i)).1
      have hlb_le1 : (1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ) ≤ 1 := by
        have h1 := one_sub_gamma_mul_minMarginWeight_le_samplingProb (a := a i) (b := b i)
          hgamma.1 hgamma.2.le hmn_pos.1 hmn_pos.2 hXi_nn ⟨0, hmn_pos.1⟩ ⟨0, hmn_pos.2⟩
        have h2 := (hkern ω t i).2.2 ⟨0, hmn_pos.1⟩ ⟨0, hmn_pos.2⟩
        nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n_s i))]
      have hI2 : matInner (C - effectiveCost C lamHat pStar I) (Xtilde ω t.val i) ≤
          lamHat * dBar * (Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
            Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) := by
        refine (seralm_effectiveCost_error_le hlam hgamma.1 hgamma.2 (hw i) hns_pos hXi_nn
          (hkern ω t i).2.2 I (htraj.2.2.2.2.1 ω t i)).trans ?_
        have hlog_nn := Real.log_nonneg ((one_le_div (mul_pos (mul_pos (sub_pos.2 hgamma.2)
          (hw i)) (Nat.cast_pos.2 hns_pos))).2 hlb_le1)
        have h1 : diamBound (a i) (b i) * lamHat ≤ dBar * lamHat :=
          mul_le_mul_of_nonneg_right (diamBound_le_maxDiamBound a b i) hlam.le
        have h2 : diamBound (a i) (b i) * lamHat * Real.sqrt (I.card : ℝ) ≤
            dBar * lamHat * Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) :=
          mul_le_mul h1 (Real.sqrt_le_sqrt hcard_lt.le) (Real.sqrt_nonneg _)
            (mul_nonneg hdBar_pos.le hlam.le)
        exact (mul_le_mul_of_nonneg_right h2 hlog_nn).trans_eq (by ring)
      have hΨ_pos : 0 < ‖Ψ‖ := lt_of_lt_of_le
        (div_pos (Real.rpow_pos_of_pos hM_pos nu) hc1) (hkern ω t i).2.1
      have hs_lt1 : c3 / (Real.log Mi) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hlogM_pos)).2 hc3_lt_sq
      have herr_lt : ‖Ψhat - Ψ‖ < ‖Ψ‖ := (div_lt_one hΨ_pos).1 (hspec_lt.trans hs_lt1)
      obtain ⟨hXt_sp, hXt_min, uStar, vStar, hdual_min, hscale⟩ := hsub ω hFeas t i
      have hI1_raw := seralm_subproblem_error_I1_le (ha i) (hb i) (ha1 i) (hb1 i) hlam C
        (fun j k _ ↦ by
          have h1 := one_sub_gamma_mul_minMarginWeight_le_samplingProb (a := a i) (b := b i)
            hgamma.1 hgamma.2.le hmn_pos.1 hmn_pos.2 hXi_nn j k
          change 0 < inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) j k
          rw [inclusionProb_def]
          exact lt_min zero_lt_one (mul_pos (Nat.cast_pos.2 hns_pos)
            (lt_of_lt_of_le (mul_pos (sub_pos.2 hgamma.2) (hw i)) h1)))
        hXt_sp hXt_min hXbar_mem hXbar_min hdual_min herr_lt hscale
      have hrat_le : ‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖) ≤ c3 / ((Real.log Mi) ^ 2 - c3) := by
        rw [show ‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖) = (‖Ψhat - Ψ‖ / ‖Ψ‖) / (1 - ‖Ψhat - Ψ‖ / ‖Ψ‖) by
              field_simp [hΨ_pos.ne', (sub_pos.2 herr_lt).ne'],
            show c3 / ((Real.log Mi) ^ 2 - c3) =
              (c3 / (Real.log Mi) ^ 2) / (1 - c3 / (Real.log Mi) ^ 2) by
              field_simp [hlogM_pos.ne', (sub_pos.2 hc3_lt_sq).ne']]
        exact ratio_one_sub_le hspec_lt.le hs_lt1
      have hI1 : matInner (effectiveCost C lamHat pStar I) (Xtilde ω t.val i) - matInner C Xbar ≤
          lamHat * ((c2_hat * c3) / ((Real.log Mi) ^ 2 - c3)) + 2 * lamHat * hBar := by
        have hm1 := mul_le_mul_of_nonneg_left hrat_le (mul_nonneg hc2_hat hlam.le)
        have hm2 := mul_le_mul_of_nonneg_left (neg_negEntropy_outerProd_le a b i)
          (mul_nonneg zero_le_two hlam.le)
        linarith [show c2_hat * lamHat * (c3 / ((Real.log Mi) ^ 2 - c3)) =
          lamHat * ((c2_hat * c3) / ((Real.log Mi) ^ 2 - c3)) by ring]
      have hP_mem := updatePrefix_mem_multiTransportPolytope hXt_mem hXn_mem i.val
      have hP_diff : blockNorm (X ω t.val - P_cur) ≤ 2 * dBar * alpha * Real.sqrt N := by
        rw [blockNorm_sub_comm]
        refine (le_of_sq_le_sq ?_ (blockNorm_nonneg _)).trans hblock_diff
        rw [blockNorm_sq, blockNorm_sq]; refine Finset.sum_le_sum fun j _ ↦ ?_
        change (matNorm (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val j - X ω t.val j)) ^ 2 ≤ _
        by_cases hj : (j : ℕ) < i.val
        · rw [updatePrefix_apply_lt _ _ hj]; rfl
        · rw [updatePrefix_apply_ge _ _ (not_lt.1 hj), sub_self, matNorm_zero,
            zero_pow two_ne_zero]; exact sq_nonneg _
      have hres_shift : blockResidual a b grad i (X ω t.val) - blockResidual a b grad i P_cur ≤
          4 * dBar ^ 2 * L * alpha * Real.sqrt N := by
        have h1 := (le_abs_self _).trans (abs_blockResidual_sub_le hL hXt_mem hP_mem
          (updatePrefix_apply_ge (X ω t.val) (X ω (t.val + 1)) le_rfl).symm)
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (diamBound_le_maxDiamBound a b i) zero_le_two) hL_pos.le)
          hP_diff (blockNorm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hdBar_pos.le) hL_pos.le)
        linarith
      have hquad : 2 * (diamBound (a i) (b i) * alpha) ^ 2 * L ≤ 2 * dBar ^ 2 * alpha ^ 2 * L := by
        have hd_sq := pow_le_pow_left₀ (mul_nonneg (diamBound_nonneg _ _) htraj.1.le)
          (mul_le_mul_of_nonneg_right (diamBound_le_maxDiamBound a b i) htraj.1.le) 2
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_sq zero_le_two)
          hL_pos.le).trans_eq (by ring)
      have ha_res := mul_le_mul_of_nonneg_left hres_shift htraj.1.le
      have ha_err := mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) htraj.1.le
      dsimp only [err_i, Mi]; linarith [hdecomp]
    have htel : ∑ i : Fin N, (f (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val) -
          f (updatePrefix (X ω t.val) (X ω (t.val + 1)) (i.val + 1))) =
        f (X ω t.val) - f (X ω (t.val + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (updatePrefix (X ω t.val) (X ω (t.val + 1)) k) -
        f (updatePrefix (X ω t.val) (X ω (t.val + 1)) (k + 1))) N,
        Finset.sum_range_sub', updatePrefix_zero, updatePrefix_all]
    have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ ↦ hper_i i
    rw [← Finset.mul_sum, ← totalResidual_def] at hsum_i
    simp only [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_i
    have hdiv := (div_le_div_iff_of_pos_right htraj.1).2 hsum_i
    rw [mul_div_cancel_left₀ _ htraj.1.ne'] at hdiv
    refine hdiv.trans_eq ?_; dsimp only [alpha]; field_simp [htraj.1.ne']
  have hsum_t : ∑ s ∈ Finset.range tMax, totalResidual a b grad (X ω s) ≤
      (f X₀ - fLow) / alpha +
        (tMax : ℝ) * (2 * dBar ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha +
          ∑ i : Fin N, err_i i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ totalResidual a b grad (X ω s)) tMax]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun (t : Fin tMax) _ ↦ hstep_res t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have htel_t : ∑ t : Fin tMax, (f (X ω t.val) - f (X ω (t.val + 1))) / alpha =
        (f X₀ - f (X ω tMax)) / alpha := by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
        (fun s ↦ f (X ω s) - f (X ω (s + 1))) tMax, Finset.sum_range_sub', htraj.2.2.2.1 ω]
    rw [htel_t] at hs
    have hf_end : (f X₀ - f (X ω tMax)) / alpha ≤ (f X₀ - fLow) / alpha :=
      div_le_div_of_nonneg_right
        (by linarith [hfLow (X ω tMax) (htraj.mem_polytope ω tMax le_rfl)]) htraj.1.le
    linarith
  have htMax_r : (0 : ℝ) < (tMax : ℝ) := Nat.cast_pos.2 htMax_pos
  let K_c : ℝ := 2 * dBar ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1)
  have hK_pos : 0 < K_c := mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two
    (sq_pos_of_pos hdBar_pos)) hL_pos) (Nat.cast_pos.2 hN)) (by positivity)
  have hgap_nn : 0 ≤ f X₀ - fLow := sub_nonneg.2 (hfLow X₀ htraj.2.2.1)
  have halpha_eq : alpha = Real.sqrt ((f X₀ - fLow) / (K_c * (tMax : ℝ))) := by
    dsimp only [alpha, K_c, dBar]; rw [eralmOptimalStepSize_def]
    rw [show (1 / maxDiamBound a b) = Real.sqrt (1 / (maxDiamBound a b) ^ 2) by
      rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hdBar_pos.le],
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hdBar_pos.ne']
  have hbal : (f X₀ - fLow) / ((tMax : ℝ) * alpha) + K_c * alpha ≤
      2 * dBar * (2 * (N : ℝ) + 1) * Real.sqrt (L * (f X₀ - fLow) / (tMax : ℝ)) := by
    have hsq : alpha ^ 2 = (f X₀ - fLow) / (K_c * (tMax : ℝ)) := by
      rw [halpha_eq, Real.sq_sqrt (by positivity)]
    have hterm1 : (f X₀ - fLow) / ((tMax : ℝ) * alpha) = K_c * alpha := by
      rw [div_eq_iff (mul_pos htMax_r htraj.1).ne',
        show K_c * alpha * ((tMax : ℝ) * alpha) = K_c * (tMax : ℝ) * alpha ^ 2 by ring,
        hsq, mul_div_cancel₀ _ (mul_pos hK_pos htMax_r).ne']
    have hKalpha : K_c * alpha = Real.sqrt (K_c * (f X₀ - fLow) / (tMax : ℝ)) := by
      calc K_c * alpha = Real.sqrt (K_c ^ 2) * Real.sqrt ((f X₀ - fLow) / (K_c * (tMax : ℝ))) := by
            rw [Real.sqrt_sq hK_pos.le, ← halpha_eq]
        _ = Real.sqrt (K_c ^ 2 * ((f X₀ - fLow) / (K_c * (tMax : ℝ)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (K_c * (f X₀ - fLow) / (tMax : ℝ)) := by congr 1; field_simp [hK_pos.ne']
    have hK_le : K_c * (f X₀ - fLow) / (tMax : ℝ) ≤
        (dBar * (2 * (N : ℝ) + 1)) ^ 2 * (L * (f X₀ - fLow) / (tMax : ℝ)) := by
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ htMax_r.le
      have hlt := mul_le_mul_of_nonneg_left (two_mul_nat_mul_two_sqrt_add_one_lt_sq N).le
        (mul_nonneg (sq_nonneg dBar) hL_pos.le)
      dsimp only [K_c]; nlinarith
    have hrt := (Real.sqrt_le_sqrt hK_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    linarith
  have havg_le : (1 / (tMax : ℝ)) * ∑ s ∈ Finset.range tMax, totalResidual a b grad (X ω s) ≤
      ((f X₀ - fLow) / ((tMax : ℝ) * alpha) + K_c * alpha) + ∑ i : Fin N, err_i i := by
    refine (mul_le_mul_of_nonneg_left hsum_t (by positivity)).trans_eq ?_
    dsimp only [K_c, alpha]; field_simp [htMax_r.ne', htraj.1.ne']; ring
  have herr_eq : ∑ i : Fin N, err_i i =
      2 * (N : ℝ) * lamHat * hBar + lamHat * dBar *
        (∑ i : Fin N, Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
          Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) +
      lamHat * ∑ i : Fin N, (c2_hat * c3) / ((Real.log ((m i + n i : ℕ) : ℝ)) ^ 2 - c3) := by
    simp only [err_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [seralmUpperBound_def]; dsimp only [dBar, hBar] at hbal herr_eq; linarith

/-! ### Non-asymptotic probabilistic convergence of S-ERALM -/

/-- **Non-asymptotic probabilistic convergence of S-ERALM**: under `HasBlockLipschitzGrad`,
unit-mass nonnegative marginals, adapted trajectory `IsAdaptedSeralmTrajectory` with optimal step
size `eralmOptimalStepSize`, and `HasSeralmKernelSampling` on `Feas`, if `m i + n i > max(152,
exp(√c₃))` (`ζ > 0`, `ι > 0`), then:
1. the implication event `{ω | ω ∈ Feas → ...}` (`Feasᶜ ∪ ...`, where S-ERALM executes exact
   subproblem steps and achieves `0 ≤ avgRes ω ≤ seralmUpperBound ...` whenever `ω ∈ Feas`) has
   probability at least `∏ i, seralmStepProb ^ tMax`;
2. when `Feas` is measurable, the joint event `{ω ∈ Feas | ...}` has probability at least
   `∏ i, seralmStepProb ^ tMax - (1 - P.real Feas)`. -/
theorem seralm_average_residual_prob_bound {N : ℕ} {m n : Fin N → ℕ}
    {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L : ℝ} (hL_pos : 0 < L) {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) (fLow : ℝ)
    (hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y)
    {lamHat : ℝ} (hlam : 0 < lamHat) {tMax : ℕ} (htMax_pos : 0 < tMax) {X₀ : BlockMatrix m n}
    {X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n}
    (htraj : IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (f X₀) fLow tMax)
      tMax X₀ X Xtilde)
    {gamma nu c1 c2_hat eps : ℝ} {n_s : Fin N → ℕ} {Feas : Set (SeralmSampleSpace m n tMax)}
    (hsamp : HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas)
    {zeta iota : ℝ} (hzeta : 0 < zeta) (hiota : 0 < iota)
    (hdim : ∀ i, 152 < m i + n i ∧
      Real.exp (Real.sqrt (seralmSpectralConst c1 eps zeta)) < ((m i + n i : ℕ) : ℝ)) :
    let c3 := seralmSpectralConst c1 eps zeta
    let ub := seralmUpperBound a b L (f X₀) fLow tMax lamHat gamma iota c2_hat c3 n_s
    let avgRes : SeralmSampleSpace m n tMax → ℝ :=
      fun ω ↦ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t)
    ∏ i : Fin N, (seralmStepProb (m i) (n i) eps zeta iota) ^ tMax ≤
      (seralmMeasure m n tMax).real {ω | ω ∈ Feas →
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub} ∧
    (MeasurableSet Feas →
      ∏ i : Fin N, (seralmStepProb (m i) (n i) eps zeta iota) ^ tMax -
        (1 - (seralmMeasure m n tMax).real Feas) ≤
      (seralmMeasure m n tMax).real {ω ∈ Feas |
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub}) := by
  intro c3 ub avgRes
  let E : Fin tMax → Fin N → SeralmSampleSpace m n tMax → Prop := fun t i ω ↦
    let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
    let Ψ := gibbsKernel (grad i P_cur) lamHat
    let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
    let I := unifSampledSupport pStar (ω t i)
    ((I.card : ℝ) < (n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) ∧
    ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ < c3 / (Real.log ((m i + n i : ℕ) : ℝ)) ^ 2
  have hE_meas : ∀ t i, MeasurableSet {ω : SeralmSampleSpace m n tMax | E t i ω} := fun t i ↦ by
    have hP_mem := fun ω ↦ updatePrefix_mem_multiTransportPolytope
      (htraj.mem_polytope ω t.val (Nat.le_of_lt t.isLt))
      (htraj.mem_polytope ω (t.val + 1) (Nat.succ_le_of_lt t.isLt)) i.val
    have hP_meas : ∀ l r c, Measurable fun ω : SeralmSampleSpace m n tMax ↦
        updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val l r c := fun l r c ↦ by
      by_cases hli : (l : ℕ) < i.val
      · simpa only [updatePrefix_apply_lt _ _ hli] using
          htraj.measurable_X (t.val + 1) (Nat.succ_le_of_lt t.isLt) l r c
      · simpa only [updatePrefix_apply_ge _ _ (not_lt.1 hli)] using
          htraj.measurable_X t.val (Nat.le_of_lt t.isLt) l r c
    have hΨ_meas : ∀ j k, Measurable fun ω ↦
        gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat j k :=
      fun j k ↦ Real.continuous_exp.measurable.comp
        ((measurable_grad_entry_of_lipschitz hL hP_mem hP_meas i j k).neg.div_const lamHat)
    have hp_meas : ∀ j k, Measurable fun ω ↦ inclusionProb (n_s i)
        (samplingProb gamma (a i) (b i) (X ω t.val i)) j k := fun j k ↦ by
      simp only [inclusionProb_def, samplingProb_def]
      have hsum_m : Measurable fun ω ↦ ∑ j', ∑ k', X ω t.val i j' k' :=
        Finset.measurable_sum _ fun j' _ ↦ Finset.measurable_sum _ fun k' _ ↦
          htraj.measurable_X t.val (Nat.le_of_lt t.isLt) i j' k'
      exact measurable_const.min ((((htraj.measurable_X t.val (Nat.le_of_lt t.isLt) i j k).div
        hsum_m).const_mul gamma).add_const _ |>.const_mul (n_s i : ℝ))
    have hmem_meas : ∀ q : Fin (m i) × Fin (n i), MeasurableSet {ω : SeralmSampleSpace m n tMax |
        ω t i q < inclusionProb (n_s i)
          (samplingProb gamma (a i) (b i) (X ω t.val i)) q.1 q.2} := fun q ↦
      measurableSet_lt ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp
        (measurable_pi_apply t))) (hp_meas q.1 q.2)
    have hcard_m : Measurable (fun ω : SeralmSampleSpace m n tMax ↦
        ((unifSampledSupport (inclusionProb (n_s i)
          (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i)).card : ℝ)) := by
      have heq : (fun ω : SeralmSampleSpace m n tMax ↦ ((unifSampledSupport (inclusionProb (n_s i)
            (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i)).card : ℝ)) =
          fun ω ↦ ∑ q : Fin (m i) × Fin (n i), if ω t i q < inclusionProb (n_s i)
            (samplingProb gamma (a i) (b i) (X ω t.val i)) q.1 q.2 then (1 : ℝ) else 0 := by
        classical ext ω
        have hf : unifSampledSupport (inclusionProb (n_s i)
            (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i) =
            Finset.univ.filter fun q ↦ ω t i q < inclusionProb (n_s i)
              (samplingProb gamma (a i) (b i) (X ω t.val i)) q.1 q.2 := by
          ext q; simp [mem_unifSampledSupport_iff]
        rw [hf, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [heq]; exact Finset.measurable_sum _ fun q _ ↦
        Measurable.ite (hmem_meas q) measurable_const measurable_const
    let coordDiff : SeralmSampleSpace m n tMax → (Fin (m i) × Fin (n i) → ℝ) := fun ω q ↦
      (if ω t i q < inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) q.1 q.2
       then gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val))
              lamHat q.1 q.2 /
            inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) q.1 q.2
       else 0) -
        gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat q.1 q.2
    have hcoordDiff_m : Measurable coordDiff := measurable_pi_iff.2 fun q ↦
      (Measurable.ite (hmem_meas q) ((hΨ_meas q.1 q.2).div (hp_meas q.1 q.2))
        measurable_const).sub (hΨ_meas q.1 q.2)
    have hdiff_m : Measurable (fun ω : SeralmSampleSpace m n tMax ↦
        ‖sampledKernel (gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val))
            lamHat) (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
            (unifSampledSupport (inclusionProb (n_s i)
              (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i)) -
          gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat‖) := by
      have heq_d : (fun ω : SeralmSampleSpace m n tMax ↦
          ‖sampledKernel (gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val))
              lamHat) (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
              (unifSampledSupport (inclusionProb (n_s i)
                (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i)) -
            gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat‖) =
          (fun z : Fin (m i) × Fin (n i) → ℝ ↦ ‖Matrix.of fun j k ↦ z (j, k)‖) ∘ coordDiff := by
        ext ω; simp only [Function.comp_apply, coordDiff]; congr 1; ext j k
        by_cases hjk : (j, k) ∈ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i)
        · simp [mem_unifSampledSupport_iff.1 hjk]
        · simp [mt mem_unifSampledSupport_iff.2 hjk]
      rw [heq_d]
      exact continuous_l2_opNorm_coords.measurable.comp hcoordDiff_m
    let coordDen : SeralmSampleSpace m n tMax → (Fin (m i) × Fin (n i) → ℝ) := fun ω q ↦
      gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat q.1 q.2
    have hcoordDen_m : Measurable coordDen := measurable_pi_iff.2 fun q ↦ hΨ_meas q.1 q.2
    have hden_m : Measurable (fun ω : SeralmSampleSpace m n tMax ↦
        ‖gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat‖) := by
      have heq_n : (fun ω : SeralmSampleSpace m n tMax ↦
          ‖gibbsKernel (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat‖) =
          (fun z : Fin (m i) × Fin (n i) → ℝ ↦ ‖Matrix.of fun j k ↦ z (j, k)‖) ∘ coordDen := by
        ext ω; simp only [Function.comp_apply, coordDen]; congr 1
      rw [heq_n]
      exact continuous_l2_opNorm_coords.measurable.comp hcoordDen_m
    exact (measurableSet_lt hcard_m measurable_const).inter
      (measurableSet_lt (hdiff_m.div hden_m) measurable_const)
  have hE_adapt : ∀ t i (ω₁ ω₂ : SeralmSampleSpace m n tMax),
      (∀ t' i', (t' < t ∨ (t' = t ∧ i' ≤ i)) → ω₁ t' i' = ω₂ t' i') →
      (E t i ω₁ ↔ E t i ω₂) := fun t i ω₁ ω₂ hω ↦ by
    obtain ⟨hX_eq, hP_eq⟩ := htraj.predictable_at t i fun t' i' hlt ↦
      hω t' i' (hlt.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2.le⟩)
    dsimp only [E]; rw [hP_eq, hX_eq, hω t i (Or.inr ⟨rfl, le_rfl⟩)]
  have hE_cond : ∀ t i (ω : SeralmSampleSpace m n tMax),
      (∀ t' i', (t' < t ∨ (t' = t ∧ i' < i)) → E t' i' ω) →
      seralmStepProb (m i) (n i) eps zeta iota ≤
        (unifStepMeasure (m i) (n i)).real
          {u | E t i (Function.update ω t (Function.update (ω t) i u))} := fun t i ω _ ↦ by
    have hset_eq : {u | E t i (Function.update ω t (Function.update (ω t) i u))} =
        {u |
          let pStar := inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))
          let Ψ := gibbsKernel
            (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val)) lamHat
          let I := unifSampledSupport pStar u
          ((I.card : ℝ) < (n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) ∧
          ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ < c3 / (Real.log ((m i + n i : ℕ) : ℝ)) ^ 2} := by
      ext u; let ω' := Function.update ω t (Function.update (ω t) i u)
      obtain ⟨hX_eq, hP_eq⟩ := htraj.predictable_at t i (ω₁ := ω') (ω₂ := ω) fun t' i' hlt ↦ by
        rcases hlt with ht' | ⟨rfl, hi'⟩
        · simp [ω', Function.update_of_ne ht'.ne]
        · simp [ω', Function.update_of_ne hi'.ne]
      change E t i ω' ↔ _
      dsimp only [E]; rw [hP_eq, hX_eq, show ω' t i = u by simp [ω']]; rfl
    rw [hset_eq]
    obtain ⟨hnu, hc1, _, hgamma, heps, hw, hkern, hns_lb, _⟩ := hsamp
    exact unifStepMeasure_goodSampling_prob_ge (Nat.le_of_lt (hdim i).1) (ha1 i) (hw i) hnu.2
      hlam hc1 hgamma heps hzeta.le hiota (htraj.mem_polytope ω t.val (Nat.le_of_lt t.isLt) i)
      (hkern ω t i).1 (hkern ω t i).2.1 (hkern ω t i).2.2 (hns_lb i)
  have hprod_le := seralmMeasure_forall_ge_prod hE_meas hE_adapt
    (fun i ↦ seralmStepProb_nonneg (m i) (n i) eps zeta iota) hE_cond
  let Q : SeralmSampleSpace m n tMax → Prop := fun ω ↦
    (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
      (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
      (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
      (fun i ↦ unifSampledSupport
        (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
      (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
    0 ≤ avgRes ω ∧ avgRes ω ≤ ub
  have himp : ∀ ω, (∀ t i, E t i ω) → ω ∈ Feas → Q ω := fun ω hgood hF ↦
    seralm_det_residual_on_good hN ha hb ha1 hb1 hL_pos hL fLow hfLow hlam htMax_pos htraj hsamp
      hzeta.le (fun i ↦ (hdim i).2) hF hgood
  refine ⟨hprod_le.trans (measureReal_mono fun ω hgood hF ↦ himp ω hgood hF), fun hFeas_m ↦ ?_⟩
  let A_good : Set (SeralmSampleSpace m n tMax) := {ω | ∀ t i, E t i ω}
  have hcov : A_good ⊆ (A_good ∩ Feas) ∪ Feasᶜ := fun ω hA ↦
    (em (ω ∈ Feas)).elim (fun hF ↦ Or.inl ⟨hA, hF⟩) Or.inr
  have hcov_le := (measureReal_mono hcov).trans
    (measureReal_union_le (μ := seralmMeasure m n tMax) _ _)
  have hsum_F := measureReal_add_measureReal_compl (μ := seralmMeasure m n tMax) hFeas_m
  rw [probReal_univ] at hsum_F
  have hinter_mono : (seralmMeasure m n tMax).real (A_good ∩ Feas) ≤
      (seralmMeasure m n tMax).real {ω ∈ Feas | Q ω} :=
    measureReal_mono fun ω ⟨hA, hF⟩ ↦ ⟨hF, himp ω hA hF⟩
  dsimp only [A_good, Q] at hprod_le hcov_le hinter_mono ⊢; linarith

/-! ### Asymptotic convergence in probability under mesh discretization -/

/-- **Asymptotic convergence in probability of S-ERALM**: under `HasDiscretizationScaling`,
`HasBalancedBlockSizes`, diverging total dimension `∑ i, (m k i + n k i) → +∞`, bounded initial
energy `f k (X₀ k) ≤ M`, `tMax k = Θ(∑ i, (m k i + n k i)^eta)` (`eta > theta`), sample sizes
`n_s k i = Θ(m k i * n k i * log^4(m k i + n k i) / (m k i + n k i)^(2 * nu - 1))`, and
`lamHat k * ∑ i, √(m k i * n k i) * log(m k i + n k i) → 0`, for every `δ > 0`:
1. `(seralmMeasure ...).real {ω | ω ∈ Feas k → 0 ≤ avgRes k ω ∧ avgRes k ω ≤ δ} → 1`;
2. if `Feas k` is eventually measurable and `(seralmMeasure ...).real (Feas k) → 1`, then
   `(seralmMeasure ...).real {ω ∈ Feas k | 0 ≤ avgRes k ω ∧ avgRes k ω ≤ δ} → 1`. -/
theorem seralm_asymptotic_average_residual_in_prob {N : ℕ} (hN : 0 < N)
    {m n : ℕ → Fin N → ℕ} {a : ∀ k i, Fin (m k i) → ℝ} {b : ∀ k i, Fin (n k i) → ℝ}
    {L : ℕ → ℝ} {f : ∀ k, BlockMatrix (m k) (n k) → ℝ}
    {grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ}
    {fLow q theta C_L xi M eta c_t C_t c_ns C_ns gamma nu c1 c2_hat eps : ℝ}
    (hdisc : HasDiscretizationScaling m n a b L f grad fLow q theta C_L)
    (hbal : HasBalancedBlockSizes m n xi)
    (hdiv : Tendsto (fun k ↦ ∑ i : Fin N, (m k i + n k i)) atTop atTop)
    (heta : theta < eta) (hct : 0 < c_t) (hCt : 0 < C_t) (hc_ns : 0 < c_ns) (hC_ns : 0 < C_ns)
    {tMax : ℕ → ℕ} {lamHat : ℕ → ℝ} {n_s : ℕ → Fin N → ℕ}
    {X₀ : ∀ k, BlockMatrix (m k) (n k)}
    {X Xtilde : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℕ → BlockMatrix (m k) (n k)}
    {Feas : ∀ k, Set (SeralmSampleSpace (m k) (n k) (tMax k))}
    (hfM : ∀ᶠ k in atTop, f k (X₀ k) ≤ M)
    (htMax_lo : ∀ᶠ k in atTop, c_t * (∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta) ≤ (tMax k : ℝ))
    (htMax_hi : ∀ᶠ k in atTop, (tMax k : ℝ) ≤ C_t * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta)
    (hns_lo : ∀ᶠ k in atTop, ∀ i : Fin N,
      c_ns * (((m k i : ℝ) * (n k i : ℝ) * (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * nu - 1))) ≤ (n_s k i : ℝ))
    (hns_hi : ∀ᶠ k in atTop, ∀ i : Fin N, (n_s k i : ℝ) ≤
      C_ns * (((m k i : ℝ) * (n k i : ℝ) * (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * nu - 1))))
    (hlam_pos : ∀ᶠ k in atTop, 0 < lamHat k)
    (hlam_o : Tendsto (fun k ↦ lamHat k * ∑ i : Fin N, Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) *
        Real.log ((m k i + n k i : ℕ) : ℝ)) atTop (nhds 0))
    (htraj : ∀ᶠ k in atTop, IsAdaptedSeralmTrajectory (a k) (b k)
      (eralmOptimalStepSize (a k) (b k) (L k) (f k (X₀ k)) fLow (tMax k))
      (tMax k) (X₀ k) (X k) (Xtilde k))
    (hsamp : ∀ᶠ k in atTop, HasSeralmKernelSampling (a k) (b k) (grad k) (lamHat k) gamma nu c1
      c2_hat eps (n_s k) (tMax k) (X k) (Xtilde k) (Feas k))
    {δ : ℝ} (hδ : 0 < δ) :
    let avgRes : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℝ := fun k ω ↦
      (1 / (tMax k : ℝ)) * ∑ t ∈ Finset.range (tMax k), totalResidual (a k) (b k) (grad k) (X k ω t)
    Tendsto (fun k ↦ (seralmMeasure (m k) (n k) (tMax k)).real
      {ω | ω ∈ Feas k → 0 ≤ avgRes k ω ∧ avgRes k ω ≤ δ}) atTop (nhds 1) ∧
    ((∀ᶠ k in atTop, MeasurableSet (Feas k)) →
      Tendsto (fun k ↦ (seralmMeasure (m k) (n k) (tMax k)).real (Feas k)) atTop (nhds 1) →
      Tendsto (fun k ↦ (seralmMeasure (m k) (n k) (tMax k)).real
        {ω ∈ Feas k | 0 ≤ avgRes k ω ∧ avgRes k ω ≤ δ}) atTop (nhds 1)) := by
  intro avgRes
  have ⟨_, htheta, _, hmn_ge1, hfLow, ha_nn, hb_nn, ha1, hb1, _, _, hLip⟩ := hdisc
  obtain ⟨_, hnu, hc1, hc2_hat, hgamma, heps, _, _, _, _⟩ := hsamp.exists
  have heta_nn : 0 ≤ eta := htheta.trans heta.le
  let iota : ℝ := 1; let zeta : ℝ := Real.sqrt eta * eps ^ 2 / 4 + 1
  have hzeta_pos : 0 < zeta := by dsimp only [zeta]; positivity
  have hzeta_gt : Real.sqrt eta * eps ^ 2 / 4 < zeta :=
    lt_add_of_pos_right (Real.sqrt eta * eps ^ 2 / 4) zero_lt_one
  let c3 := seralmSpectralConst c1 eps zeta
  have hc3_pos : 0 < c3 := seralmSpectralConst_pos hc1 heps hzeta_pos.le
  have hub_zero := seralm_asymptotic_rhs_tendsto_zero hN hdisc hbal hdiv hnu hgamma heta
    zero_lt_one hc2_hat hc3_pos.le hct hc_ns hC_ns
    (htraj.mono fun k hk ↦ hfLow k (X₀ k) hk.2.2.1) hfM htMax_lo hns_lo hns_hi
    (hlam_pos.mono fun _ h ↦ h.le) hlam_o (c3 := c3)
  have hp_one : Tendsto (fun k ↦ ∏ i : Fin N,
      (seralmStepProb (m k i) (n k i) eps zeta iota) ^ (tMax k)) atTop (nhds 1) := by
    refine (seralm_asymptotic_prob_tendsto_one hN hmn_ge1 hbal hdiv heta_nn heps
      hzeta_gt (by norm_num : (0 : ℝ) < iota) hCt htMax_hi).congr fun k ↦
      Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [seralmStepProb_def, mul_assoc]
  obtain ⟨_, hD_atTop⟩ := balanced_block_dim_tendsto_atTop hN hmn_ge1 hbal hdiv
  have hev_dim : ∀ᶠ k in atTop, ∀ i : Fin N, 152 < m k i + n k i ∧
      Real.exp (Real.sqrt c3) < ((m k i + n k i : ℕ) : ℝ) := by
    rw [Filter.eventually_all]; intro i
    filter_upwards [(hD_atTop i).eventually_gt_atTop 152,
      (hD_atTop i).eventually_gt_atTop (Real.exp (Real.sqrt c3))] with k hk1 hk2
    exact ⟨Nat.cast_lt.1 hk1, hk2⟩
  have hev_tMax : ∀ᶠ k in atTop, 0 < tMax k := htMax_lo.mono fun k hk ↦ by
    let i₀ : Fin N := ⟨0, hN⟩
    have hD_pos : (0 : ℝ) < ((m k i₀ + n k i₀ : ℕ) : ℝ) := Nat.cast_pos.2
      (lt_of_lt_of_le Nat.zero_lt_two (Nat.add_le_add (hmn_ge1 k i₀).1 (hmn_ge1 k i₀).2))
    have hpos : 0 < c_t * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta :=
      mul_pos hct (lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos eta)
        (Finset.single_le_sum (f := fun i : Fin N ↦ ((m k i + n k i : ℕ) : ℝ) ^ eta)
          (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) eta) (Finset.mem_univ i₀)))
    exact Nat.cast_pos.1 (lt_of_lt_of_le hpos hk)
  have hev_ub : ∀ᶠ k in atTop, seralmUpperBound (a k) (b k) (L k) (f k (X₀ k)) fLow (tMax k)
      (lamHat k) gamma iota c2_hat c3 (n_s k) ≤ δ :=
    (hub_zero.eventually (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp_one tendsto_const_nhds ?_
      (Eventually.of_forall fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [hev_tMax, hlam_pos, htraj, hsamp, hev_dim, hev_ub] with
      k htk hlk htrk hsk hdk hubk
    exact ((seralm_average_residual_prob_bound hN (ha_nn k) (hb_nn k) (ha1 k) (hb1 k) (hLip k).1
      (hLip k).2.1 fLow (hfLow k) hlk htk htrk hsk hzeta_pos zero_lt_one hdk).1).trans
      (measureReal_mono fun ω hω hF ↦ ⟨(hω hF).2.1, (hω hF).2.2.trans hubk⟩)
  · intro hFeas_m hFeas_lim
    have hlow : Tendsto (fun k ↦ ∏ i : Fin N,
        (seralmStepProb (m k i) (n k i) eps zeta iota) ^ (tMax k) -
        (1 - (seralmMeasure (m k) (n k) (tMax k)).real (Feas k))) atTop (nhds 1) := by
      simpa using hp_one.sub ((tendsto_const_nhds (x := (1 : ℝ))).sub hFeas_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [hev_tMax, hlam_pos, htraj, hsamp, hev_dim, hev_ub, hFeas_m] with
      k htk hlk htrk hsk hdk hubk hFm
    exact ((seralm_average_residual_prob_bound hN (ha_nn k) (hb_nn k) (ha1 k) (hb1 k) (hLip k).1
      (hLip k).2.1 fLow (hfLow k) hlk htk htrk hsk hzeta_pos zero_lt_one hdk).2 hFm).trans
      (measureReal_mono fun ω ⟨hF, _, h0, hub⟩ ↦ ⟨hF, h0, hub.trans hubk⟩)

end Papers.arxiv_2306_16763
