module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2309_08807.MomentDynamics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constrained Moment Optimal Control and Iterative QP Pulse Design

Formalizes Section V (`\eqref{eq:performance_index}`, `\eqref{eq:moment_optimization}`) and
Section V.A (Algorithm 1) of de Lima, Harter, Martin, and Zlotnik,
*"Optimal Ensemble Control of Matter-Wave Splitting in Bose-Einstein Condensates"*,
`arXiv:2309.08807v1`, under standard Lean axioms.

## Main declarations
- **Mask, OCP, & Parseval bound**: `Papers.arxiv_2309_08807.undesiredStateMask`,
  `Papers.arxiv_2309_08807.maskRealState`, `Papers.arxiv_2309_08807.norm_sq_maskRealState`,
  `Papers.arxiv_2309_08807.maskMomentState`, `Papers.arxiv_2309_08807.momentObjective`,
  `Papers.arxiv_2309_08807.ControlBounds`, `Papers.arxiv_2309_08807.AdmissibleControl`,
  `Papers.arxiv_2309_08807.continuumPerformanceIndex`,
  `Papers.arxiv_2309_08807.continuum_error_le_of_momentObjective`.
- **Algorithm 1 & QP**: `Papers.arxiv_2309_08807.momentRollout`,
  `Papers.arxiv_2309_08807.terminalRollout`, `Papers.arxiv_2309_08807.zohMomentStep`,
  `Papers.arxiv_2309_08807.sensitivityOp`,
  `Papers.arxiv_2309_08807.hasFDerivAt_terminalRollout`,
  `Papers.arxiv_2309_08807.iterQPHessian`, `Papers.arxiv_2309_08807.iterQPObjective`,
  `Papers.arxiv_2309_08807.iterQPMinimizer`,
  `Papers.arxiv_2309_08807.strictConvexOn_iterQPObjective`,
  `Papers.arxiv_2309_08807.existsUnique_minimizer_iterQPObjective`,
  `Papers.arxiv_2309_08807.iterQPObjective_minimizer_lt_zero`,
  `Papers.arxiv_2309_08807.lineDeriv_momentObjective_sq_lt_zero`,
  `Papers.arxiv_2309_08807.discreteAdmissibleVarSet`,
  `Papers.arxiv_2309_08807.existsUnique_constrained_minimizer_iterQPObjective`,
  `Papers.arxiv_2309_08807.algorithm1_counterexample`.

## Source correspondence
- Section V (`\eqref{eq:performance_index}`, `\eqref{eq:moment_optimization}`): `maskRealState`,
  `maskMomentState`, `momentObjective`, `ControlBounds`, `AdmissibleControl`,
  `continuumPerformanceIndex`, `continuum_error_le_of_momentObjective`.
- Section V.A (Algorithm 1): `terminalRollout`, `zohMomentStep`, `sensitivityOp`,
  `hasFDerivAt_terminalRollout`, `iterQPHessian`, `iterQPObjective`, `iterQPMinimizer`,
  `existsUnique_minimizer_iterQPObjective`, `lineDeriv_momentObjective_sq_lt_zero`,
  `discreteAdmissibleVarSet`, `existsUnique_constrained_minimizer_iterQPObjective`,
  `algorithm1_counterexample`.

## Formalization Notes
See `README.md#formalization-notes`: in Algorithm 1, line 9 writes
$A_{N_{\mathrm{steps}}-1} \cdots A_3 B_2$ instead of $A_{N_{\mathrm{steps}}} \cdots A_3 B_2$
(`hasFDerivAt_terminalRollout`), and lines 10–11 drop the factor $2$ on $f(m(T))^T H \Delta U$
relative to `gaussNewton_expansion_eq` (`algorithm1_counterexample`).
-/

@[expose] public section
namespace Papers.arxiv_2309_08807
noncomputable section
/-! ### 3. Undesired-Level Mask, Moment OCP, and Parseval Continuum Fidelity Guarantee -/

section MomentOCP
/-- Entrywise Hadamard mask $\mathbf{1}_{2(N^+ + 1)} - e_{n + 1} \otimes \mathbf{1}_2$. -/
def undesiredStateMask {Nplus : ℕ} (n : Fin (Nplus + 1)) : Fin (Nplus + 1) × Fin 2 → ℝ :=
  fun p ↦ if p.1 = n then 0 else 1
theorem undesiredStateMask_def {Nplus : ℕ} (n : Fin (Nplus + 1)) :
    undesiredStateMask n = fun p : Fin (Nplus + 1) × Fin 2 ↦ if p.1 = n then 0 else 1 := rfl
@[simp, grind =] theorem undesiredStateMask_apply {Nplus : ℕ} (n : Fin (Nplus + 1))
    (p : Fin (Nplus + 1) × Fin 2) : undesiredStateMask n p = if p.1 = n then 0 else 1 := rfl
/-- Hadamard-masked realified state retaining only components on undesired levels $k \ne n$. -/
def maskRealState {Nplus : ℕ} (n : Fin (Nplus + 1))
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ undesiredStateMask n p * x p)
theorem maskRealState_def {Nplus : ℕ} (n : Fin (Nplus + 1))
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    maskRealState n x = WithLp.toLp 2 (fun p ↦ undesiredStateMask n p * x p) := rfl
@[simp, grind =] theorem maskRealState_apply {Nplus : ℕ} (n : Fin (Nplus + 1))
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (p : Fin (Nplus + 1) × Fin 2) :
    maskRealState n x p = undesiredStateMask n p * x p := rfl
/-- `maskRealState n` bundled as a continuous $\mathbb{R}$-linear operator. -/
def maskRealStateCLM {Nplus : ℕ} (n : Fin (Nplus + 1)) :
    EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := maskRealState n
      map_add' := fun _ _ ↦ by ext p; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext p; simp }
@[simp, grind =] theorem maskRealStateCLM_apply {Nplus : ℕ} (n : Fin (Nplus + 1))
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    maskRealStateCLM n x = maskRealState n x := rfl
theorem norm_sq_maskRealState {Nplus : ℕ} (n : Fin (Nplus + 1))
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖maskRealState n (realifyState Nplus ψ)‖ ^ 2 = ‖ψ‖ ^ 2 - ‖ψ n‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin (Nplus + 1),
      (∑ r : Fin 2, ‖maskRealState n (realifyState Nplus ψ) (k, r)‖ ^ 2) =
        if k = n then 0 else ‖ψ k‖ ^ 2 := fun k ↦ by
    rw [Fin.sum_univ_two]; simp only [maskRealState_apply, undesiredStateMask_apply,
      realifyState_apply_zero, realifyState_apply_one, Real.norm_eq_abs, sq_abs]
    by_cases hk : k = n
    · simp [hk]
    · simp only [hk, ↓reduceIte, one_mul]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp_rw [hterm]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (Nplus + 1)))
    (fun k ↦ if k = n then (0 : ℝ) else ‖ψ k‖ ^ 2) (Finset.mem_univ n)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (Nplus + 1)))
    (fun k ↦ ‖ψ k‖ ^ 2) (Finset.mem_univ n)
  have he : (∑ k ∈ Finset.univ.erase n, if k = n then (0 : ℝ) else ‖ψ k‖ ^ 2) =
      ∑ k ∈ Finset.univ.erase n, ‖ψ k‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)
  rw [ite_eq_left rfl, zero_add] at h1; linarith
theorem norm_sq_maskRealState_conjComplexState {Nplus : ℕ} (n : Fin (Nplus + 1))
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖maskRealState n (realifyState Nplus (conjComplexState Nplus ψ))‖ ^ 2 =
      ‖ψ‖ ^ 2 - ‖ψ n‖ ^ 2 := by
  rw [norm_sq_maskRealState, norm_conjComplexState, conjComplexState_apply, Complex.norm_conj]
theorem maskRealState_eq_zero_iff {Nplus : ℕ} (n : Fin (Nplus + 1))
    {ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hψ : ‖ψ‖ = 1) :
    maskRealState n (realifyState Nplus ψ) = 0 ↔ ‖ψ n‖ = 1 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_maskRealState, hψ, one_pow, sub_eq_zero]
  exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith),
    fun h ↦ by rw [h, one_pow]⟩
theorem maskRealState_conjComplexState_eq_zero_iff {Nplus : ℕ} (n : Fin (Nplus + 1))
    {ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hψ : ‖ψ‖ = 1) :
    maskRealState n (realifyState Nplus (conjComplexState Nplus ψ)) = 0 ↔ ‖ψ n‖ = 1 := by
  rw [maskRealState_eq_zero_iff n (by simp [hψ]), conjComplexState_apply, Complex.norm_conj]
/-- Hadamard-masked moment vector $f(m)$ in the $N$-mode moment space. -/
def maskMomentState {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  WithLp.toLp 2 (fun q ↦ undesiredStateMask n q.2 * m q)
theorem maskMomentState_def {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    maskMomentState n m = WithLp.toLp 2 (fun q ↦ undesiredStateMask n q.2 * m q) := rfl
@[simp, grind =] theorem maskMomentState_apply {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (q : Fin N × (Fin (Nplus + 1) × Fin 2)) :
    maskMomentState n m q = undesiredStateMask n q.2 * m q := rfl
/-- `maskMomentState n` bundled as a continuous $\mathbb{R}$-linear operator. -/
def maskMomentStateCLM {N Nplus : ℕ} (n : Fin (Nplus + 1)) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := maskMomentState n
      map_add' := fun _ _ ↦ by ext q; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext q; simp }
@[simp, grind =] theorem maskMomentStateCLM_apply {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    maskMomentStateCLM n m = maskMomentState n m := rfl
@[simp] theorem momentBlock_maskMomentState {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (j : Fin N) :
    momentBlock (maskMomentState n m) j = maskRealState n (momentBlock m j) := by ext p; simp
/-- Terminal moment-space objective $\lVert f(m(T)) \rVert_2$ of Equation
(`\eqref{eq:moment_optimization}`). -/
def momentObjective {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (mT : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) : ℝ := ‖maskMomentState n mT‖
theorem momentObjective_def {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (mT : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    momentObjective n mT = ‖maskMomentState n mT‖ := rfl
theorem momentObjective_sq_eq_sum {N Nplus : ℕ} (n : Fin (Nplus + 1))
    (mT : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) :
    momentObjective n mT ^ 2 = ∑ j : Fin N, ‖maskRealState n (momentBlock mT j)‖ ^ 2 := by
  rw [momentObjective_def, norm_sq_eq_sum_momentBlock]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [momentBlock_maskMomentState]
/-- Box amplitude and slew-rate bounds $(\Omega_{\min}, \Omega_{\max}, \Delta\Omega_{\min},
\Delta\Omega_{\max})$ for Equation (`\eqref{eq:moment_optimization}`). -/
@[ext] structure ControlBounds where
  /-- Lower bound $\Omega_{\min}$ on control amplitude $\Omega(t)$. -/
  Ωmin : ℝ
  /-- Upper bound $\Omega_{\max}$ on control amplitude $\Omega(t)$. -/
  Ωmax : ℝ
  /-- Lower bound $\Delta\Omega_{\min}$ on control slew rate $\dot{\Omega}(t)$. -/
  ΔΩmin : ℝ
  /-- Upper bound $\Delta\Omega_{\max}$ on control slew rate $\dot{\Omega}(t)$. -/
  ΔΩmax : ℝ
/-- Admissibility predicate for $\Omega : \mathbb{R} \to \mathbb{R}$ on $[0, T]$. -/
def AdmissibleControl (b : ControlBounds) (T : ℝ) (Ω : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, b.Ωmin ≤ Ω t ∧ Ω t ≤ b.Ωmax) ∧
    ∃ Ωdot : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Ω (Ωdot t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, b.ΔΩmin ≤ Ωdot t ∧ Ωdot t ≤ b.ΔΩmax)
theorem admissibleControl_def (b : ControlBounds) (T : ℝ) (Ω : ℝ → ℝ) :
    AdmissibleControl b T Ω = ((∀ t ∈ Set.Icc 0 T, b.Ωmin ≤ Ω t ∧ Ω t ≤ b.Ωmax) ∧
      ∃ Ωdot : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Ω (Ωdot t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, b.ΔΩmin ≤ Ωdot t ∧ Ωdot t ≤ b.ΔΩmax)) := rfl
@[simp, grind =] theorem admissibleControl_iff (b : ControlBounds) (T : ℝ) (Ω : ℝ → ℝ) :
    AdmissibleControl b T Ω ↔ ((∀ t ∈ Set.Icc 0 T, b.Ωmin ≤ Ω t ∧ Ω t ≤ b.Ωmax) ∧
      ∃ Ωdot : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Ω (Ωdot t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, b.ΔΩmin ≤ Ωdot t ∧ Ωdot t ≤ b.ΔΩmax)) := Iff.rfl
/-- Real-valued control bounds ($\Omega \in [-100, 100]$, $\dot{\Omega} \in [-500, 500]$). -/
def paperRealBounds : ControlBounds := ⟨-100, 100, -500, 500⟩
/-- Nonnegative control bounds ($\Omega \in [0, 100]$, $\dot{\Omega} \in [-500, 500]$). -/
def paperPosBounds : ControlBounds := ⟨0, 100, -500, 500⟩
/-- Benchmark initial pulse guess $U_0(t) = 2.5 + \sin(t)$ from Section V.A. -/
def paperInitialGuess (t : ℝ) : ℝ := (5 / 2 : ℝ) + Real.sin t
theorem paperInitialGuess_def (t : ℝ) : paperInitialGuess t = (5 / 2 : ℝ) + Real.sin t := rfl
theorem admissibleControl_paperPosBounds_paperInitialGuess :
    AdmissibleControl paperPosBounds 3 paperInitialGuess := by
  refine ⟨fun t _ ↦ ?_, fun t ↦ Real.cos t, fun t _ ↦ ((Real.hasDerivAt_sin t).const_add
    (5 / 2 : ℝ)).hasDerivWithinAt, fun t _ ↦ ?_⟩
  · have h := Real.sin_mem_Icc t; simp only [paperPosBounds, paperInitialGuess]; grind
  · have h := Real.cos_mem_Icc t; simp only [paperPosBounds]; grind
theorem admissibleControl_paperRealBounds_paperInitialGuess :
    AdmissibleControl paperRealBounds 3 paperInitialGuess := by
  rcases admissibleControl_paperPosBounds_paperInitialGuess with ⟨h1, Ωdot, h2, h3⟩
  refine ⟨fun t ht ↦ ?_, Ωdot, h2, h3⟩
  have hb := h1 t ht; simp only [paperRealBounds, paperPosBounds] at hb ⊢; grind
/-- Target diffraction-level modulus distance $\lVert |e_n| - |\psi(\varepsilon)| \rVert_2$. -/
def stateTargetError {Nplus : ℕ} (n : Fin (Nplus + 1)) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ℝ := ‖(WithLp.toLp 2 (fun k : Fin (Nplus + 1) ↦ if k = n then (1 : ℝ) else 0) :
      EuclideanSpace ℝ (Fin (Nplus + 1))) - WithLp.toLp 2 (fun k : Fin (Nplus + 1) ↦ ‖ψ k‖)‖
theorem stateTargetError_def {Nplus : ℕ} (n : Fin (Nplus + 1))
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) : stateTargetError n ψ =
      ‖(WithLp.toLp 2 (fun k : Fin (Nplus + 1) ↦ if k = n then (1 : ℝ) else 0) :
          EuclideanSpace ℝ (Fin (Nplus + 1))) -
        WithLp.toLp 2 (fun k : Fin (Nplus + 1) ↦ ‖ψ k‖)‖ := rfl
theorem stateTargetError_sq {Nplus : ℕ} (n : Fin (Nplus + 1))
    {ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hψ : ‖ψ‖ = 1) :
    stateTargetError n ψ ^ 2 = 2 * (1 - ‖ψ n‖) := by
  rw [stateTargetError_def, PiLp.norm_sq_eq_of_L2]
  have hnorm_sq : (∑ k : Fin (Nplus + 1), ‖ψ k‖ ^ 2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2, hψ, one_pow]
  have hexp : ∀ k : Fin (Nplus + 1),
      ‖((WithLp.toLp 2 (fun j : Fin (Nplus + 1) ↦ if j = n then (1 : ℝ) else 0) -
          WithLp.toLp 2 (fun j : Fin (Nplus + 1) ↦ ‖ψ j‖)) :
          EuclideanSpace ℝ (Fin (Nplus + 1))) k‖ ^ 2 =
        (if k = n then 1 - 2 * ‖ψ n‖ else 0) + ‖ψ k‖ ^ 2 := fun k ↦ by
    change ‖(if k = n then (1 : ℝ) else 0) - ‖ψ k‖‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]; by_cases hk : k = n <;> simp [hk]; ring
  simp_rw [hexp, Finset.sum_add_distrib, hnorm_sq, Finset.sum_ite_eq', Finset.mem_univ]; simp; ring
/-- Continuum ensemble performance index $I_e$ of Equation (`\eqref{eq:performance_index}`). -/
def continuumPerformanceIndex {Nplus : ℕ} (n : Fin (Nplus + 1)) (δ : ℝ)
    (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) : ℝ :=
  ∫ ε in (1 - δ)..(1 + δ), stateTargetError n (ψT ε)
theorem continuumPerformanceIndex_def {Nplus : ℕ} (n : Fin (Nplus + 1)) (δ : ℝ)
    (ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) : continuumPerformanceIndex n δ ψT =
      ∫ ε in (1 - δ)..(1 + δ), stateTargetError n (ψT ε) := rfl
private lemma intervalIntegral_sq_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) MeasureTheory.volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hsub : 0 < b - a := sub_pos.mpr hlt; set c := (∫ t in a..b, f t) / (b - a)
    have hpos : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun t ↦ (f t - c) ^ 2) = fun t ↦ f t ^ 2 - (2 * c) * f t + c ^ 2 from
        funext fun t ↦ by ring,
      intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hpos
    have hmul := mul_le_mul_of_nonneg_left hpos hsub.le
    have hcancel : (b - a) * ((∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) +
        (b - a) * c ^ 2) = (b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 := by
      dsimp [c]; field_simp [hsub.ne']; ring
    linarith
private lemma continuous_conjComplexState (Nplus : ℕ) : Continuous (conjComplexState Nplus :
    EuclideanSpace ℂ (Fin (Nplus + 1)) → EuclideanSpace ℂ (Fin (Nplus + 1))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k))
private lemma continuousOn_xT {Nplus : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hψ_cont : ContinuousOn ψT (ensembleInterval δ)) :
    ContinuousOn (fun εStar ↦ realifyState Nplus (conjComplexState Nplus
      (ψT (affineEnsembleParam δ εStar)))) (Set.Icc (-1 : ℝ) 1) :=
  (realifyState Nplus).continuous.continuousOn.comp
    ((continuous_conjComplexState Nplus).continuousOn.comp (hψ_cont.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      fun _ hε ↦ (affineEnsembleParam_mem_ensembleInterval_iff hδ).mpr hε)
      (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
/-- **Parseval / Cauchy–Schwarz Continuum Fidelity Guarantee**. -/
theorem continuum_error_le_of_momentObjective {N Nplus : ℕ} (n : Fin (Nplus + 1))
    {δ : ℝ} (hδ : 0 < δ) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hψ_cont : ContinuousOn ψT (ensembleInterval δ))
    (hψ_unit : ∀ ε ∈ ensembleInterval δ, ‖ψT ε‖ = 1) :
    let xT : ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
      fun εStar ↦ realifyState Nplus (conjComplexState Nplus (ψT (affineEnsembleParam δ εStar)))
    Summable (fun k : ℕ ↦ ‖maskRealState n (vecLegendreMoment xT k)‖ ^ 2) ∧
      continuumPerformanceIndex n δ ψT ^ 2 ≤ 4 * δ ^ 2 *
        (momentObjective n (exactTruncatedMoment N (fun _ ↦ xT) 0) ^ 2 +
          ∑' j : ℕ, ‖maskRealState n (vecLegendreMoment xT (N + j))‖ ^ 2) := by
  dsimp only
  let xT : ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
    fun εStar ↦ realifyState Nplus (conjComplexState Nplus (ψT (affineEnsembleParam δ εStar)))
  let yT : ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) := fun εStar ↦ maskRealState n (xT εStar)
  have hxT_cont := continuousOn_xT hδ hψ_cont
  have hyT_cont : ContinuousOn yT (Set.Icc (-1 : ℝ) 1) :=
    (maskRealStateCLM n).continuous.continuousOn.comp hxT_cont (Set.mapsTo_univ _ _)
  have hyT_mom : ∀ k : ℕ, vecLegendreMoment yT k = maskRealState n (vecLegendreMoment xT k) :=
    fun k ↦ vecLegendreMoment_comp_continuousLinearMap (maskRealStateCLM n) hxT_cont k
  have hsumm : Summable (fun k : ℕ ↦ ‖maskRealState n (vecLegendreMoment xT k)‖ ^ 2) := by
    simpa only [← hyT_mom] using summable_norm_sq_vecLegendreMoment hyT_cont
  refine ⟨hsumm, ?_⟩
  have hparseval : (∑' k : ℕ, ‖maskRealState n (vecLegendreMoment xT k)‖ ^ 2) =
      ∫ εStar in (-1 : ℝ)..1, ‖yT εStar‖ ^ 2 := by
    simpa only [← hyT_mom] using tsum_norm_sq_vecLegendreMoment hyT_cont
  have hsplit_sum : (∑' k : ℕ, ‖maskRealState n (vecLegendreMoment xT k)‖ ^ 2) =
      momentObjective n (exactTruncatedMoment N (fun _ ↦ xT) 0) ^ 2 +
        ∑' j : ℕ, ‖maskRealState n (vecLegendreMoment xT (N + j))‖ ^ 2 := by
    rw [← hsumm.sum_add_tsum_nat_add N, momentObjective_sq_eq_sum]; congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖maskRealState n (vecLegendreMoment xT k)‖ ^ 2)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [momentBlock_exactTruncatedMoment]
    · exact tsum_congr fun j ↦ by rw [add_comm j N]
  have herr_le : ∀ ε ∈ ensembleInterval δ, stateTargetError n (ψT ε) ^ 2 ≤
      2 * ‖maskRealState n (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2 := by
    intro ε hε; have hψ1 := hψ_unit ε hε
    have hnorm_n_le : ‖ψT ε n‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [← hψ1, PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k ↦ ‖ψT ε k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ n)
    rw [stateTargetError_sq n hψ1, norm_sq_maskRealState_conjComplexState, hψ1, one_pow]
    nlinarith [norm_nonneg (ψT ε n), hnorm_n_le]
  have h_err_cont : ContinuousOn (fun ε ↦ stateTargetError n (ψT ε)) (ensembleInterval δ) := by
    have hc : Continuous (stateTargetError n) := by
      refine continuous_norm.comp (continuous_const.sub ?_)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        continuous_norm.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k))
    exact hc.continuousOn.comp hψ_cont (Set.mapsTo_univ _ _)
  have hcs : continuumPerformanceIndex n δ ψT ^ 2 ≤
      2 * δ * ∫ ε in (1 - δ)..(1 + δ), stateTargetError n (ψT ε) ^ 2 := by
    simpa only [continuumPerformanceIndex_def, show (1 + δ) - (1 - δ) = 2 * δ by ring] using
      intervalIntegral_sq_le_mul_integral_sq (by linarith)
        (h_err_cont.intervalIntegrable_of_Icc (by linarith))
        ((h_err_cont.pow 2).intervalIntegrable_of_Icc (by linarith))
  have hcov : (∫ εStar in (-1 : ℝ)..1, ‖yT εStar‖ ^ 2) = δ⁻¹ * ∫ ε in (1 - δ)..(1 + δ),
        ‖maskRealState n (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2 := by
    rw [show (fun εStar : ℝ ↦ ‖yT εStar‖ ^ 2) = fun εStar ↦ ‖maskRealState n
        (realifyState Nplus (conjComplexState Nplus (ψT (δ * εStar + 1))))‖ ^ 2 from
        funext fun εStar ↦ by simp [yT, xT, affineEnsembleParam_def, add_comm],
      intervalIntegral.integral_comp_mul_add (fun ε ↦ ‖maskRealState n
        (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2) hδ.ne' (1 : ℝ)]
    simp only [smul_eq_mul]; congr 2 <;> ring
  have hmask_cont : ContinuousOn (fun ε ↦
      ‖maskRealState n (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2)
      (ensembleInterval δ) := ((continuous_norm.comp ((maskRealStateCLM n).continuous.comp
      ((realifyState Nplus).continuous.comp (continuous_conjComplexState Nplus)))).pow
      2).continuousOn.comp hψ_cont (Set.mapsTo_univ _ _)
  have h_int_mono : (∫ ε in (1 - δ)..(1 + δ), stateTargetError n (ψT ε) ^ 2) ≤
      2 * ∫ ε in (1 - δ)..(1 + δ),
        ‖maskRealState n (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((h_err_cont.pow 2).intervalIntegrable_of_Icc (by linarith))
      ((hmask_cont.intervalIntegrable_of_Icc (by linarith)).const_mul 2) herr_le
  calc continuumPerformanceIndex n δ ψT ^ 2
      ≤ 2 * δ * ∫ ε in (1 - δ)..(1 + δ), stateTargetError n (ψT ε) ^ 2 := hcs
    _ ≤ 2 * δ * (2 * ∫ ε in (1 - δ)..(1 + δ),
          ‖maskRealState n (realifyState Nplus (conjComplexState Nplus (ψT ε)))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_int_mono (by positivity)
    _ = 4 * δ ^ 2 * ∫ εStar in (-1 : ℝ)..1, ‖yT εStar‖ ^ 2 := by
        rw [hcov]; field_simp [hδ.ne']; ring
    _ = 4 * δ ^ 2 * (momentObjective n (exactTruncatedMoment N (fun _ ↦ xT) 0) ^ 2 +
          ∑' j : ℕ, ‖maskRealState n (vecLegendreMoment xT (N + j))‖ ^ 2) := by
        rw [← hparseval, hsplit_sum]
theorem forall_norm_coord_eq_one_of_forall_maskRealState_eq_zero {Nplus : ℕ}
    (n : Fin (Nplus + 1)) {δ : ℝ} (hδ : 0 < δ) {ψT : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hψ_cont : ContinuousOn ψT (ensembleInterval δ))
    (hψ_unit : ∀ ε ∈ ensembleInterval δ, ‖ψT ε‖ = 1)
    (hzero : ∀ k : ℕ, maskRealState n (vecLegendreMoment
      (fun εStar ↦ realifyState Nplus (conjComplexState Nplus (ψT (affineEnsembleParam δ εStar))))
      k) = 0) :
    ∀ ε ∈ ensembleInterval δ, ‖ψT ε n‖ = 1 := by
  let xT : ℝ → EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
    fun εStar ↦ realifyState Nplus (conjComplexState Nplus (ψT (affineEnsembleParam δ εStar)))
  have hxT_cont := continuousOn_xT hδ hψ_cont
  have hy_zero := eq_zero_on_Icc_of_forall_vecLegendreMoment_eq_zero
    ((maskRealStateCLM n).continuous.continuousOn.comp hxT_cont (Set.mapsTo_univ _ _))
    fun k ↦ by
      change vecLegendreMoment (fun εStar ↦ maskRealStateCLM n (xT εStar)) k = 0
      rw [vecLegendreMoment_comp_continuousLinearMap (maskRealStateCLM n) hxT_cont k]
      exact hzero k
  intro ε hε
  obtain ⟨εStar, hεStar, rfl⟩ := (image_affineEnsembleParam_Icc hδ.le).symm ▸ hε
  exact (maskRealState_conjComplexState_eq_zero_iff n (hψ_unit _
    ((affineEnsembleParam_mem_ensembleInterval_iff hδ).mpr hεStar))).mp (hy_zero εStar hεStar)
end MomentOCP
/-! ### 4. Algorithm 1: Discrete Rollout, ZOH Step, Sensitivity Matrix $H$, and Regularized QP -/
section IterativeQP
/-- Discrete-time rollout of the state sequence $m_0, \dots, m_k$. -/
def momentRollout {Nsteps : ℕ} {E : Type*} (F : Fin Nsteps → E → ℝ → E) (m₀ : E)
    (U : Fin Nsteps → ℝ) : (k : ℕ) → k ≤ Nsteps → E
  | 0, _ => m₀
  | k + 1, hk => F ⟨k, hk⟩ (momentRollout F m₀ U k (Nat.le_of_lt hk)) (U ⟨k, hk⟩)
theorem momentRollout_zero {Nsteps : ℕ} {E : Type*} (F : Fin Nsteps → E → ℝ → E) (m₀ : E)
    (U : Fin Nsteps → ℝ) : momentRollout F m₀ U 0 (Nat.zero_le _) = m₀ := rfl
theorem momentRollout_succ {Nsteps : ℕ} {E : Type*} (F : Fin Nsteps → E → ℝ → E) (m₀ : E)
    (U : Fin Nsteps → ℝ) (k : ℕ) (hk : k + 1 ≤ Nsteps) : momentRollout F m₀ U (k + 1) hk =
      F ⟨k, hk⟩ (momentRollout F m₀ U k (Nat.le_of_lt hk)) (U ⟨k, hk⟩) := rfl
/-- Terminal state $m(T) = m_{N_{\mathrm{steps}}}$ of the discrete rollout. -/
def terminalRollout {Nsteps : ℕ} {E : Type*} (F : Fin Nsteps → E → ℝ → E) (m₀ : E)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : E := momentRollout F m₀ U.ofLp Nsteps le_rfl
theorem terminalRollout_def {Nsteps : ℕ} {E : Type*} (F : Fin Nsteps → E → ℝ → E) (m₀ : E)
    (U : EuclideanSpace ℝ (Fin Nsteps)) :
    terminalRollout F m₀ U = momentRollout F m₀ U.ofLp Nsteps le_rfl := rfl
/-- Exact zero-order-hold (ZOH) step propagator $\exp(\Delta t \, M(\omega_r, \delta, u)) m$. -/
def zohMomentStep (N Nplus : ℕ) (ωr δ Δt : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (u : ℝ) :
    EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
  NormedSpace.exp (Δt • becMomentCLM N Nplus ωr δ u) m
theorem zohMomentStep_def (N Nplus : ℕ) (ωr δ Δt : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (u : ℝ) : zohMomentStep N Nplus ωr
      δ Δt m u = NormedSpace.exp (Δt • becMomentCLM N Nplus ωr δ u) m := rfl
theorem norm_zohMomentStep (N Nplus : ℕ) (ωr δ Δt : ℝ)
    (m : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (u : ℝ) :
    ‖zohMomentStep N Nplus ωr δ Δt m u‖ = ‖m‖ := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) :=
    fun t ↦ NormedSpace.exp (t • becMomentCLM N Nplus ωr δ u) m
  have h0 : ψ 0 = m := by
    dsimp [ψ]; rw [zero_smul ℝ (becMomentCLM N Nplus ωr δ u), NormedSpace.exp_zero]; rfl
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (becMomentRHS N Nplus ωr δ u (ψ t)) t := fun t ↦ by
    refine ((hasDerivAt_exp_smul_const' (becMomentCLM N Nplus ωr δ u) t).clm_apply
      (hasDerivAt_const t m)).congr_deriv ?_
    change (becMomentCLM N Nplus ωr δ u * NormedSpace.exp (t • becMomentCLM N Nplus ωr δ u)) m +
      (NormedSpace.exp (t • becMomentCLM N Nplus ωr δ u)) 0 = becMomentRHS N Nplus ωr δ u (ψ t)
    simp [ψ, ContinuousLinearMap.mul_def]
  rcases le_total 0 Δt with hΔ | hΔ
  · simpa [ψ, zohMomentStep_def, h0] using
      norm_eq_of_becMomentODE (Ω := fun _ ↦ u) hΔ
        (fun t _ ↦ hderiv t) Δt (Set.right_mem_Icc.mpr hΔ)
  · simpa [ψ, zohMomentStep_def, h0] using
      (norm_eq_of_becMomentODE (Ω := fun _ ↦ u) hΔ (fun t _ ↦ hderiv t) 0
        (Set.right_mem_Icc.mpr hΔ)).symm
theorem differentiable_zohMomentStep (N Nplus : ℕ) (ωr δ Δt : ℝ) :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) × ℝ ↦
      zohMomentStep N Nplus ωr δ Δt p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))
  let L0 : E →L[ℝ] E := becMomentCLM N Nplus ωr δ 0
  let L1 : E →L[ℝ] E := becMomentCLM N Nplus ωr δ 1 - L0
  have haff : ∀ u : ℝ, becMomentCLM N Nplus ωr δ u = L0 + u • L1 := fun u ↦ by
    ext m q; simp only [L0, L1, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      becMomentCLM_apply, becMomentRHS_apply]
    have haff_entry : ∀ q₁ q₂ : Fin N × (Fin (Nplus + 1) × Fin 2),
        becMomentMatrix N Nplus ωr δ u q₁ q₂ = becMomentMatrix N Nplus ωr δ 0 q₁ q₂ +
          u * (becMomentMatrix N Nplus ωr δ 1 q₁ q₂ - becMomentMatrix N Nplus ωr δ 0 q₁ q₂) :=
      fun q₁ q₂ ↦ by simp only [becMomentMatrix_apply, becMatrix_apply]; ring
    simp_rw [haff_entry, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hexp_diff : Differentiable ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    fun A ↦ (NormedSpace.exp_analytic A).differentiableAt
  have hmap_diff : Differentiable ℝ (fun u : ℝ ↦ Δt • (L0 + u • L1)) :=
    ((differentiable_const L0).add (differentiable_id.smul_const L1)).const_smul Δt
  have hcomp : (fun p : E × ℝ ↦ zohMomentStep N Nplus ωr δ Δt p.1 p.2) =
      fun p : E × ℝ ↦ (NormedSpace.exp (Δt • (L0 + p.2 • L1))) p.1 := by
    ext p q; simp [zohMomentStep_def, haff]
  rw [hcomp]
  exact (hexp_diff.comp (hmap_diff.comp differentiable_snd)).clm_apply differentiable_fst
/-- Prefix sensitivity operator propagated forward along local Jacobians $A, B$. -/
def sensitivityPrefixOp {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E) :
    (k : ℕ) → k ≤ Nsteps → (EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
  | 0, _ => 0
  | k + 1, hk => (A ⟨k, hk⟩).comp (sensitivityPrefixOp A B k (Nat.le_of_lt hk)) +
      (PiLp.proj 2 (fun _ : Fin Nsteps ↦ ℝ) ⟨k, hk⟩).smulRight (B ⟨k, hk⟩)
theorem sensitivityPrefixOp_zero {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E) :
    sensitivityPrefixOp A B 0 (Nat.zero_le _) = 0 := rfl
theorem sensitivityPrefixOp_succ {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E) (k : ℕ) (hk : k + 1 ≤ Nsteps) :
    sensitivityPrefixOp A B (k + 1) hk =
      (A ⟨k, hk⟩).comp (sensitivityPrefixOp A B k (Nat.le_of_lt hk)) +
        (PiLp.proj 2 (fun _ : Fin Nsteps ↦ ℝ) ⟨k, hk⟩).smulRight (B ⟨k, hk⟩) := rfl
/-- Exact discrete sensitivity operator $H : \mathbb{R}^{N_{\mathrm{steps}}} \to_L E$ of
Algorithm 1. -/
def sensitivityOp {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E) :
    EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E := sensitivityPrefixOp A B Nsteps le_rfl
theorem sensitivityOp_def {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E) :
    sensitivityOp A B = sensitivityPrefixOp A B Nsteps le_rfl := rfl
/-- Product of state transition Jacobians $A_{k - 1} \cdots A_j$. -/
def stateTransitionProduct {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) : (k j : ℕ) → j ≤ k → k ≤ Nsteps → (E →L[ℝ] E)
  | 0, _, _, _ => ContinuousLinearMap.id ℝ E
  | k + 1, j, hj, hk => if _ : j = k + 1 then ContinuousLinearMap.id ℝ E
    else (A ⟨k, hk⟩).comp (stateTransitionProduct A k j (by omega) (Nat.le_of_lt hk))
theorem stateTransitionProduct_succ {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Fin Nsteps → (E →L[ℝ] E)) (k j : ℕ) (hj : j ≤ k)
    (hk : k + 1 ≤ Nsteps) : stateTransitionProduct A (k + 1) j (Nat.le_succ_of_le hj) hk =
      (A ⟨k, hk⟩).comp (stateTransitionProduct A k j hj (Nat.le_of_lt hk)) := by
  simp [stateTransitionProduct, show j ≠ k + 1 by omega]
theorem sensitivityOp_apply {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E)
    (ΔU : EuclideanSpace ℝ (Fin Nsteps)) : sensitivityOp A B ΔU =
      ∑ j : Fin Nsteps, ΔU j • stateTransitionProduct A Nsteps (j.1 + 1) j.2 le_rfl (B j) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ Nsteps),
      sensitivityPrefixOp A B k hk ΔU = ∑ j : Fin Nsteps, if hj : j.1 < k then
          ΔU j • stateTransitionProduct A k (j.1 + 1) hj hk (B j) else 0 := by
    intro k hk; induction k with
    | zero => simp [sensitivityPrefixOp_zero]
    | succ m ih =>
      rw [sensitivityPrefixOp_succ, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.comp_apply, ih (Nat.le_of_lt hk),
        ContinuousLinearMap.smulRight_apply, map_sum, PiLp.proj_apply]
      let jm : Fin Nsteps := ⟨m, hk⟩
      have hterm : ∀ j : Fin Nsteps,
          (if hj : j.1 < m + 1 then
            ΔU j • stateTransitionProduct A (m + 1) (j.1 + 1) hj hk (B j) else 0) =
          (A jm (if hj : j.1 < m then
            ΔU j • stateTransitionProduct A m (j.1 + 1) hj (Nat.le_of_lt hk) (B j) else 0)) +
            (if j = jm then ΔU jm • B jm else 0) := fun j ↦ by
        by_cases hjm : j = jm
        · subst hjm; simp [jm, stateTransitionProduct]
        · have hjne : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
          by_cases hlt : j.1 < m
          · simp only [show j.1 < m + 1 by omega, ↓reduceDIte, hlt, hjm, ↓reduceIte, add_zero]
            rw [stateTransitionProduct_succ A m (j.1 + 1) hlt hk,
              ContinuousLinearMap.comp_apply, map_smul]
          · simp [show ¬j.1 < m + 1 by omega, hlt, hjm]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  rw [sensitivityOp_def, hpref Nsteps le_rfl]
  exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.2
/-- **Exact First-Order Sensitivity Theorem for Algorithm 1**. -/
theorem hasFDerivAt_terminalRollout {Nsteps : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Fin Nsteps → E → ℝ → E) (m₀ : E) (U : EuclideanSpace ℝ (Fin Nsteps))
    (A : Fin Nsteps → (E →L[ℝ] E)) (B : Fin Nsteps → E)
    (hF : ∀ (k : ℕ) (hk : k < Nsteps),
      HasFDerivAt (fun p : E × ℝ ↦ F ⟨k, hk⟩ p.1 p.2)
        ((A ⟨k, hk⟩).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight (B ⟨k, hk⟩)))
        (momentRollout F m₀ U.ofLp k (Nat.le_of_lt hk), U ⟨k, hk⟩)) :
    HasFDerivAt (terminalRollout F m₀) (sensitivityOp A B) U := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ Nsteps),
      HasFDerivAt (fun V : EuclideanSpace ℝ (Fin Nsteps) ↦ momentRollout F m₀ V.ofLp k hk)
        (sensitivityPrefixOp A B k hk) U := by
    intro k hk; induction k with
    | zero => simpa only [momentRollout_zero, sensitivityPrefixOp_zero] using
        hasFDerivAt_const m₀ U
    | succ m ih =>
      refine ((hF m hk).comp U
        ((ih (Nat.le_of_lt hk)).prodMk (PiLp.hasFDerivAt_apply 2 U ⟨m, hk⟩))).congr_fderiv ?_
      ext v; simp [sensitivityPrefixOp_succ]
  exact hpref Nsteps le_rfl

section QP
variable {Nsteps : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Symmetric positive-definite Hessian operator $H^\dagger H + \lambda I$ of Algorithm 1. -/
def iterQPHessian (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) :
    EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] EuclideanSpace ℝ (Fin Nsteps) :=
  H.adjoint.comp H + lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Nsteps))
theorem iterQPHessian_def (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) : iterQPHessian H
    lam = H.adjoint.comp H + lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Nsteps)) := rfl
@[simp, grind =] theorem iterQPHessian_apply (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin Nsteps)) :
    iterQPHessian H lam v = H.adjoint (H v) + lam • v := rfl
theorem inner_iterQPHessian_self (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin Nsteps)) :
    inner ℝ v (iterQPHessian H lam v) = ‖H v‖ ^ 2 + lam * ‖v‖ ^ 2 := by
  rw [iterQPHessian_apply, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [real_inner_self_eq_norm_sq]
theorem injective_iterQPHessian (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
    {lam : ℝ} (hlam : 0 < lam) : Function.Injective (iterQPHessian H lam) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have h0 : inner ℝ v (iterQPHessian H lam v) = 0 := by rw [hv, inner_zero_right]
  have hle : lam * ‖v‖ ^ 2 ≤ 0 := by linarith [inner_iterQPHessian_self H lam v, sq_nonneg ‖H v‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _)))
/-- Invertible linear equivalence for `iterQPHessian H lam` when $\lambda > 0$. -/
def iterQPHessianEquiv (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin Nsteps) ≃L[ℝ] EuclideanSpace ℝ (Fin Nsteps) :=
  (LinearEquiv.ofBijective (iterQPHessian H lam).toLinearMap ⟨injective_iterQPHessian H hlam,
    LinearMap.surjective_of_injective (injective_iterQPHessian H hlam)⟩).toContinuousLinearEquiv
theorem iterQPHessianEquiv_apply (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ}
    (hlam : 0 < lam) (v : EuclideanSpace ℝ (Fin Nsteps)) :
    iterQPHessianEquiv H hlam v = iterQPHessian H lam v := rfl
/-- Regularized quadratic program objective of Algorithm 1 (lines 10–11). -/
def iterQPObjective (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) (fT : E)
    (ΔU : EuclideanSpace ℝ (Fin Nsteps)) : ℝ :=
  inner ℝ ΔU (H.adjoint (H ΔU)) + lam * ‖ΔU‖ ^ 2 + inner ℝ fT (H ΔU)
theorem iterQPObjective_def (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) (fT : E)
    (ΔU : EuclideanSpace ℝ (Fin Nsteps)) : iterQPObjective H lam fT ΔU =
      inner ℝ ΔU (H.adjoint (H ΔU)) + lam * ‖ΔU‖ ^ 2 + inner ℝ fT (H ΔU) := rfl
@[simp] theorem iterQPObjective_zero (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ)
    (fT : E) : iterQPObjective H lam fT 0 = 0 := by simp [iterQPObjective_def]
theorem gaussNewton_expansion_eq (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) (fT : E)
    (ΔU : EuclideanSpace ℝ (Fin Nsteps)) :
    ‖fT + H ΔU‖ ^ 2 + lam * ‖ΔU‖ ^ 2 = ‖fT‖ ^ 2 + iterQPObjective H lam ((2 : ℝ) • fT) ΔU := by
  rw [iterQPObjective_def, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, norm_add_sq_real]; ring
theorem continuous_iterQPObjective (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) (fT : E) :
    Continuous (iterQPObjective H lam fT) := by unfold iterQPObjective; fun_prop
/-- Closed-form global minimizer $\Delta U^* = (H^\dagger H + \lambda I)^{-1}
(-\frac{1}{2} H^\dagger f(m(T)))$. -/
def iterQPMinimizer (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (fT : E) : EuclideanSpace ℝ (Fin Nsteps) :=
  (iterQPHessianEquiv H hlam).symm (-(1 / 2 : ℝ) • H.adjoint fT)
theorem iterQPMinimizer_def (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (fT : E) : iterQPMinimizer H hlam fT =
      (iterQPHessianEquiv H hlam).symm (-(1 / 2 : ℝ) • H.adjoint fT) := rfl
theorem iterQPHessian_iterQPMinimizer (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ}
    (hlam : 0 < lam) (fT : E) :
    iterQPHessian H lam (iterQPMinimizer H hlam fT) = -(1 / 2 : ℝ) • H.adjoint fT := by
  rw [iterQPMinimizer_def, ← iterQPHessianEquiv_apply H hlam,
    (iterQPHessianEquiv H hlam).apply_symm_apply]
theorem iterQPObjective_add_sub (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) (lam : ℝ) (fT : E)
    (u d : EuclideanSpace ℝ (Fin Nsteps)) : iterQPObjective H lam fT (u + d) -
      iterQPObjective H lam fT u =
      inner ℝ ((2 : ℝ) • iterQPHessian H lam u + H.adjoint fT) d +
        (‖H d‖ ^ 2 + lam * ‖d‖ ^ 2) := by
  simp only [iterQPObjective_def, map_add, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, norm_add_sq_real,
    iterQPHessian_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm (H d) (H u), real_inner_comm d u]; ring
/-- **Strict Convexity** of `iterQPObjective H lam fT` whenever $\lambda > 0$. -/
theorem strictConvexOn_iterQPObjective (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ}
    (hlam : 0 < lam) (fT : E) : StrictConvexOn ℝ Set.univ (iterQPObjective H lam fT) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩; set z := a • u + b • v; set d := u - v
  have hu : u = z + b • d := by calc u = (a + b) • u := by rw [hab, one_smul]
    _ = _ := by dsimp [z, d]; module
  have hv : v = z + (-a) • d := by calc v = (a + b) • v := by rw [hab, one_smul]
    _ = _ := by dsimp [z, d]; module
  have hqu := iterQPObjective_add_sub H lam fT z (b • d); rw [← hu] at hqu
  have hqv := iterQPObjective_add_sub H lam fT z ((-a) • d); rw [← hv] at hqv
  simp only [map_smul, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow,
    sq_abs] at hqu hqv
  have hpos : 0 < a * b * (‖H d‖ ^ 2 + lam * ‖d‖ ^ 2) := mul_pos (mul_pos ha hb)
    (by linarith [sq_nonneg ‖H d‖,
      mul_pos hlam (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)))])
  change iterQPObjective H lam fT z < a * iterQPObjective H lam fT u +
    b * iterQPObjective H lam fT v
  have hcomb : a * iterQPObjective H lam fT u + b * iterQPObjective H lam fT v -
      iterQPObjective H lam fT z = a * (iterQPObjective H lam fT u - iterQPObjective H lam fT z) +
        b * (iterQPObjective H lam fT v - iterQPObjective H lam fT z) := by
    calc _ = a * iterQPObjective H lam fT u + b * iterQPObjective H lam fT v -
          (a + b) * iterQPObjective H lam fT z := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hqu, hqv] at hcomb
  have hlin : a * (inner ℝ ((2 : ℝ) • iterQPHessian H lam z + H.adjoint fT) d * b +
      (b ^ 2 * ‖H d‖ ^ 2 + lam * (b ^ 2 * ‖d‖ ^ 2))) +
      b * (inner ℝ ((2 : ℝ) • iterQPHessian H lam z + H.adjoint fT) d * (-a) +
      (a ^ 2 * ‖H d‖ ^ 2 + lam * (a ^ 2 * ‖d‖ ^ 2))) =
      a * b * (a + b) * (‖H d‖ ^ 2 + lam * ‖d‖ ^ 2) := by ring
  rw [hab, mul_one] at hlin; linarith
private lemma isMinOn_iterQPMinimizer (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
    {lam : ℝ} (hlam : 0 < lam) (fT : E) :
    IsMinOn (iterQPObjective H lam fT) Set.univ (iterQPMinimizer H hlam fT) := by
  rw [isMinOn_iff]; intro ΔU _
  have hdiff := iterQPObjective_add_sub H lam fT (iterQPMinimizer H hlam fT)
    (ΔU - iterQPMinimizer H hlam fT)
  have hgrad : (2 : ℝ) • iterQPHessian H lam (iterQPMinimizer H hlam fT) + H.adjoint fT = 0 := by
    rw [iterQPHessian_iterQPMinimizer]; simp [smul_smul]
  rw [add_sub_cancel, hgrad, inner_zero_left, zero_add] at hdiff
  linarith [add_nonneg (sq_nonneg ‖H (ΔU - iterQPMinimizer H hlam fT)‖)
    (mul_nonneg hlam.le (sq_nonneg ‖ΔU - iterQPMinimizer H hlam fT‖))]
/-- **Existence and Uniqueness of the Unconstrained Optimal Control Variation** in Algorithm 1. -/
theorem existsUnique_minimizer_iterQPObjective (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
    {lam : ℝ} (hlam : 0 < lam) (fT : E) :
    ∃! ΔU : EuclideanSpace ℝ (Fin Nsteps), IsMinOn (iterQPObjective H lam fT) Set.univ ΔU :=
  ⟨iterQPMinimizer H hlam fT, isMinOn_iterQPMinimizer H hlam fT, fun _ hΔU ↦
    (strictConvexOn_iterQPObjective H hlam fT).eq_of_isMinOn hΔU
      (isMinOn_iterQPMinimizer H hlam fT) trivial trivial⟩
/-- **Strict QP Objective Descent**: whenever $H^\dagger f(m(T)) \ne 0$ and $\lambda > 0$,
$Q(\Delta U^*) < 0$ and $\langle f(m(T)), H \Delta U^* \rangle < 0$. -/
theorem iterQPObjective_minimizer_lt_zero (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E)
    {lam : ℝ} (hlam : 0 < lam) {fT : E} (hfT : H.adjoint fT ≠ 0) :
    iterQPObjective H lam fT (iterQPMinimizer H hlam fT) < 0 ∧
      inner ℝ fT (H (iterQPMinimizer H hlam fT)) < 0 := by
  let ΔUStar := iterQPMinimizer H hlam fT
  have hne : ΔUStar ≠ 0 := fun hzero ↦ hfT <| by
    have hnorm := iterQPHessian_iterQPMinimizer H hlam fT
    change iterQPHessian H lam ΔUStar = _ at hnorm
    rw [hzero, map_zero] at hnorm; simpa [smul_smul] using (congr_arg ((-(2 : ℝ)) • ·) hnorm).symm
  have hpos_quad : 0 < ‖H ΔUStar‖ ^ 2 + lam * ‖ΔUStar‖ ^ 2 := by
    linarith [sq_nonneg ‖H ΔUStar‖, mul_pos hlam (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))]
  have hval : iterQPObjective H lam fT ΔUStar = -(‖H ΔUStar‖ ^ 2 + lam * ‖ΔUStar‖ ^ 2) := by
    have hdiff := iterQPObjective_add_sub H lam fT ΔUStar (-ΔUStar)
    have hgrad : (2 : ℝ) • iterQPHessian H lam ΔUStar + H.adjoint fT = 0 := by
      rw [iterQPHessian_iterQPMinimizer]; simp [smul_smul]
    rw [add_neg_cancel, iterQPObjective_zero, hgrad, inner_zero_left, zero_add, map_neg, norm_neg,
      norm_neg] at hdiff; linarith
  have hdef : iterQPObjective H lam fT ΔUStar =
      (‖H ΔUStar‖ ^ 2 + lam * ‖ΔUStar‖ ^ 2) + inner ℝ fT (H ΔUStar) := by
    rw [iterQPObjective_def, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact ⟨by linarith, by linarith⟩
/-- **Existence and Uniqueness for Constrained Algorithm 1 QP Subproblems**. -/
theorem existsUnique_constrained_minimizer_iterQPObjective
    (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam) (fT : E)
    {K : Set (EuclideanSpace ℝ (Fin Nsteps))} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) :
    ∃! ΔU : EuclideanSpace ℝ (Fin Nsteps), ΔU ∈ K ∧ IsMinOn (iterQPObjective H lam fT) K ΔU := by
  obtain ⟨ΔUStar, hmem, hmin⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_iterQPObjective H lam fT).continuousOn
  exact ⟨ΔUStar, ⟨hmem, hmin⟩, fun ΔU ⟨hΔU_mem, hΔU_min⟩ ↦ ((strictConvexOn_iterQPObjective H hlam
    fT).subset (Set.subset_univ K) hK_convex).eq_of_isMinOn hΔU_min hmin hΔU_mem hmem⟩
end QP
/-- **First-Order Descent of `momentObjective` Along the Algorithm 1 Step**. -/
theorem lineDeriv_momentObjective_sq_lt_zero {N Nplus Nsteps : ℕ} (n : Fin (Nplus + 1))
    (F : Fin Nsteps → EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)) → ℝ →
      EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (m₀ : EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2))) (U : EuclideanSpace ℝ (Fin Nsteps))
    (H : EuclideanSpace ℝ (Fin Nsteps) →L[ℝ]
      EuclideanSpace ℝ (Fin N × (Fin (Nplus + 1) × Fin 2)))
    (hRoll : HasFDerivAt (terminalRollout F m₀) H U) {lam : ℝ} (hlam : 0 < lam)
    (hgrad : ((maskMomentStateCLM n).comp H).adjoint
      (maskMomentState n (terminalRollout F m₀ U)) ≠ 0) :
    let Hmasked := (maskMomentStateCLM n).comp H
    let fT := maskMomentState n (terminalRollout F m₀ U)
    let ΔUStar := iterQPMinimizer Hmasked hlam fT
    lineDeriv ℝ (fun V ↦ momentObjective n (terminalRollout F m₀ V) ^ 2) U ΔUStar < 0 := by
  dsimp only; let Hmasked := (maskMomentStateCLM n).comp H
  let fT := maskMomentState n (terminalRollout F m₀ U)
  have hobj_eq : (fun V ↦ momentObjective n (terminalRollout F m₀ V) ^ 2) = fun V ↦ inner ℝ
      (maskMomentStateCLM n (terminalRollout F m₀ V))
      (maskMomentStateCLM n (terminalRollout F m₀ V)) := by
    ext V; rw [momentObjective_def, ← real_inner_self_eq_norm_sq]; rfl
  have hinner_fderiv : HasFDerivAt (fun V ↦ inner ℝ (maskMomentStateCLM n (terminalRollout F m₀ V))
        (maskMomentStateCLM n (terminalRollout F m₀ V)))
      ((2 : ℝ) • ((innerSL ℝ fT).comp Hmasked)) U := by
    refine (((maskMomentStateCLM n).hasFDerivAt.comp U hRoll).inner ℝ
      ((maskMomentStateCLM n).hasFDerivAt.comp U hRoll)).congr_fderiv ?_; ext v
    change inner ℝ fT (Hmasked v) + inner ℝ (Hmasked v) fT = (2 : ℝ) * inner ℝ fT (Hmasked v)
    rw [real_inner_comm (Hmasked v) fT, two_mul]
  rw [hobj_eq, hinner_fderiv.differentiableAt.lineDeriv_eq_fderiv, hinner_fderiv.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]; linarith [(iterQPObjective_minimizer_lt_zero Hmasked hlam hgrad).2]
/-- Discrete-time admissible control-variation polytope for Equation
(`\eqref{eq:moment_optimization}`) and Algorithm 1. -/
def discreteAdmissibleVarSet {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : Set (EuclideanSpace ℝ (Fin Nsteps)) :=
  {ΔU | (∀ i : Fin Nsteps, b.Ωmin ≤ U i + ΔU i ∧ U i + ΔU i ≤ b.Ωmax) ∧
    ∀ i : ℕ, (hi : i + 1 < Nsteps) →
      b.ΔΩmin * Δt ≤ (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ∧
      (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ≤ b.ΔΩmax * Δt}
theorem discreteAdmissibleVarSet_def {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : discreteAdmissibleVarSet b Δt U =
      {ΔU | (∀ i : Fin Nsteps, b.Ωmin ≤ U i + ΔU i ∧ U i + ΔU i ≤ b.Ωmax) ∧
        ∀ i : ℕ, (hi : i + 1 < Nsteps) → b.ΔΩmin * Δt ≤ (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) -
            (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ∧ (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) -
            (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ≤ b.ΔΩmax * Δt} := rfl
theorem convex_discreteAdmissibleVarSet {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : Convex ℝ (discreteAdmissibleVarSet b Δt U) := by
  intro x hx y hy a b' ha hb' hab
  have hconv : ∀ p q l u : ℝ, l ≤ p ∧ p ≤ u → l ≤ q ∧ q ≤ u →
      l ≤ a * p + b' * q ∧ a * p + b' * q ≤ u := fun p q l u hp hq ↦
    ⟨by have h := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
          (mul_le_mul_of_nonneg_left hq.1 hb'); rw [← add_mul, hab, one_mul] at h; exact h,
     by have h := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
          (mul_le_mul_of_nonneg_left hq.2 hb'); rw [← add_mul, hab, one_mul] at h; exact h⟩
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [show U i + (a • x + b' • y) i = a * (U i + x i) + b' * (U i + y i) by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc U i + (a * x i + b' * y i) = (a + b') * U i + (a * x i + b' * y i) := by
            rw [hab, one_mul]
        _ = _ := by ring]
    exact hconv _ _ _ _ (hx.1 i) (hy.1 i)
  · rw [show (U ⟨i + 1, hi⟩ + (a • x + b' • y) ⟨i + 1, hi⟩) -
          (U ⟨i, by omega⟩ + (a • x + b' • y) ⟨i, by omega⟩) =
        a * ((U ⟨i + 1, hi⟩ + x ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + x ⟨i, by omega⟩)) +
          b' * ((U ⟨i + 1, hi⟩ + y ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + y ⟨i, by omega⟩)) by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (U ⟨i + 1, hi⟩ + (a * x ⟨i + 1, hi⟩ + b' * y ⟨i + 1, hi⟩)) -
            (U ⟨i, by omega⟩ + (a * x ⟨i, by omega⟩ + b' * y ⟨i, by omega⟩))
          = (a + b') * (U ⟨i + 1, hi⟩ - U ⟨i, by omega⟩) +
              (a * (x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩) +
                b' * (y ⟨i + 1, hi⟩ - y ⟨i, by omega⟩)) := by rw [hab, one_mul]; ring
        _ = _ := by ring]
    exact hconv _ _ _ _ (hx.2 i hi) (hy.2 i hi)
theorem isClosed_discreteAdmissibleVarSet {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : IsClosed (discreteAdmissibleVarSet b Δt U) := by
  have heq : discreteAdmissibleVarSet b Δt U =
      (⋂ i : Fin Nsteps, {ΔU | b.Ωmin ≤ U i + ΔU i ∧ U i + ΔU i ≤ b.Ωmax}) ∩
      (⋂ i : ℕ, ⋂ (hi : i + 1 < Nsteps), {ΔU |
        b.ΔΩmin * Δt ≤ (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ∧
        (U ⟨i + 1, hi⟩ + ΔU ⟨i + 1, hi⟩) - (U ⟨i, by omega⟩ + ΔU ⟨i, by omega⟩) ≤
          b.ΔΩmax * Δt}) := by ext ΔU; simp [discreteAdmissibleVarSet]
  rw [heq]; exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_Icc.preimage
      (continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)))
    (isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ isClosed_Icc.preimage
      ((continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i + 1, hi⟩ : Fin Nsteps))).sub
        (continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i, by omega⟩ : Fin Nsteps)))))
theorem isCompact_discreteAdmissibleVarSet {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    (U : EuclideanSpace ℝ (Fin Nsteps)) : IsCompact (discreteAdmissibleVarSet b Δt U) := by
  let R : ℝ := Real.sqrt (∑ i : Fin Nsteps, (max |b.Ωmin - U i| |b.Ωmax - U i|) ^ 2)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin Nsteps)) R).of_isClosed_subset
    (isClosed_discreteAdmissibleVarSet b Δt U) fun ΔU hΔU ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_; have hi := hΔU.1 i
  have habs : |ΔU i| ≤ max |b.Ωmin - U i| |b.Ωmax - U i| := abs_le.mpr
    ⟨by linarith [hi.1, neg_abs_le (b.Ωmin - U i), le_max_left |b.Ωmin - U i| |b.Ωmax - U i|],
     by linarith [hi.2, le_abs_self (b.Ωmax - U i), le_max_right |b.Ωmin - U i| |b.Ωmax - U i|]⟩
  rw [Real.norm_eq_abs, sq_abs]; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
theorem zero_mem_discreteAdmissibleVarSet {Nsteps : ℕ} (b : ControlBounds) (Δt : ℝ)
    {U : EuclideanSpace ℝ (Fin Nsteps)} (hamp : ∀ i : Fin Nsteps, b.Ωmin ≤ U i ∧ U i ≤ b.Ωmax)
    (hslew : ∀ i : ℕ, (hi : i + 1 < Nsteps) → b.ΔΩmin * Δt ≤ U ⟨i + 1, hi⟩ - U ⟨i, by omega⟩ ∧
      U ⟨i + 1, hi⟩ - U ⟨i, by omega⟩ ≤ b.ΔΩmax * Δt) :
    (0 : EuclideanSpace ℝ (Fin Nsteps)) ∈ discreteAdmissibleVarSet b Δt U :=
  ⟨fun i ↦ by simpa using hamp i, fun i hi ↦ by simpa using hslew i hi⟩
theorem zero_mem_discreteAdmissibleVarSet_paperInitialGuess (Nsteps : ℕ) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (t₀ : ℝ) :
    let U₀ : EuclideanSpace ℝ (Fin Nsteps) :=
      WithLp.toLp 2 (fun i : Fin Nsteps ↦ paperInitialGuess (t₀ + (i.1 : ℝ) * Δt))
    (0 : EuclideanSpace ℝ (Fin Nsteps)) ∈ discreteAdmissibleVarSet paperPosBounds Δt U₀ := by
  dsimp only
  refine zero_mem_discreteAdmissibleVarSet paperPosBounds Δt (fun i ↦ ?_) (fun i hi ↦ ?_)
  · have hsin := Real.sin_mem_Icc (t₀ + (i.1 : ℝ) * Δt)
    simp only [paperPosBounds, paperInitialGuess]; grind
  · simp only [paperInitialGuess, paperPosBounds]
    have hlip := Real.abs_sin_sub_sin_le (t₀ + ((⟨i + 1, hi⟩ : Fin Nsteps).1 : ℝ) * Δt)
      (t₀ + ((⟨i, by omega⟩ : Fin Nsteps).1 : ℝ) * Δt)
    rw [show t₀ + ((i + 1 : ℕ) : ℝ) * Δt - (t₀ + (i : ℝ) * Δt) = Δt by push_cast; ring,
      abs_of_nonneg hΔt] at hlip
    have habs : |Real.sin (t₀ + ((i + 1 : ℕ) : ℝ) * Δt) - Real.sin (t₀ + (i : ℝ) * Δt)| ≤
        500 * Δt := hlip.trans (by linarith [hΔt])
    rw [abs_le] at habs
    have heq : (WithLp.toLp 2 (fun j : Fin Nsteps ↦ (5 / 2 : ℝ) + Real.sin (t₀ + (j.1 : ℝ) * Δt)))
        ⟨i + 1, hi⟩ - (WithLp.toLp 2 (fun j : Fin Nsteps ↦ (5 / 2 : ℝ) +
          Real.sin (t₀ + (j.1 : ℝ) * Δt))) ⟨i, by omega⟩ =
        Real.sin (t₀ + ((i + 1 : ℕ) : ℝ) * Δt) - Real.sin (t₀ + (i : ℝ) * Δt) := by simp
    change -(500 : ℝ) * Δt ≤ _ ∧ _ ≤ (500 : ℝ) * Δt
    rw [heq]; constructor <;> linarith [habs.1, habs.2]
/-- Concrete counterexample to the written sensitivity index and unscaled QP linear term in
Algorithm 1 (`\label{alg:Iterative}`, lines 9–11): for two time steps (`Nsteps = 2`) on `ℝ` with
$A_1 = 2 I$, $B_0 = 1$, $B_1 = 0$, residual $f_T = 1$, and $\lambda = 1$, the exact sensitivity
operator maps $e_0 \mapsto 2 \ne 1$, and the unscaled QP objective `iterQPObjective H 1 1` has
minimizer $-1 / 5$ rather than the Gauss–Newton minimizer $-2 / 5$ of
`‖1 + H ΔU‖ ^ 2 + ‖ΔU‖ ^ 2`. -/
theorem algorithm1_counterexample :
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      sensitivityOp (fun _ : Fin 2 ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (fun i : Fin 2 ↦ if i.1 = 0 then (1 : ℝ) else 0)
    H (EuclideanSpace.single 0 1) ≠ (1 : ℝ) ∧
      iterQPMinimizer H zero_lt_one (1 : ℝ) ≠
        iterQPMinimizer H zero_lt_one ((2 : ℝ) • (1 : ℝ)) := by
  dsimp only
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    sensitivityOp (fun _ : Fin 2 ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun i : Fin 2 ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have hH0 : H (EuclideanSpace.single 0 1) = 2 := by
    rw [sensitivityOp_apply, Fin.sum_univ_two]
    simp [stateTransitionProduct]
  have hH1 : H (EuclideanSpace.single 1 1) = 0 := by
    rw [sensitivityOp_apply, Fin.sum_univ_two]
    simp [stateTransitionProduct]
  refine ⟨by rw [hH0]; norm_num, fun hEq ↦ ?_⟩
  have hhess := congr_arg (iterQPHessian H 1) hEq
  rw [iterQPHessian_iterQPMinimizer, iterQPHessian_iterQPMinimizer, map_smul] at hhess
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hhess
  have hadj : H.adjoint (1 : ℝ) 0 = 2 := by
    have hin : inner ℝ (H.adjoint (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) =
        inner ℝ (1 : ℝ) (H (EuclideanSpace.single 0 1)) :=
      ContinuousLinearMap.adjoint_inner_left H (EuclideanSpace.single 0 1) (1 : ℝ)
    rw [hH0, PiLp.inner_apply, Fin.sum_univ_two] at hin
    simpa [real_inner_eq_re_inner] using hin
  simp only [PiLp.smul_apply, smul_eq_mul, hadj] at h0
  linarith

end IterativeQP
end
end Papers.arxiv_2309_08807
end
