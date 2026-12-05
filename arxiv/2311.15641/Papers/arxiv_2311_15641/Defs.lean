module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.IndirectLyapunov
public import PaperLib.Dynamics.Hyperbolic.DiscreteStability

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Dynamical System Carriers, Conditions `(C1)` and `(C2)`, and Conservation Law Preliminaries

This module formalizes the foundational continuous-time and discrete-time dynamical system
carriers, stability/invariance preliminaries, and conservation law predicates from
`arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Sections 1–2) on `EuclideanSpace ℝ (Fin n)`
under standard Lean axioms:

1. **Continuous-time dynamical systems and conditions `(C1)` and `(C2)`**:
   equilibrium sets (`equilibriumSet`, `equilibriumSetOn`, `stableEquilibriumSet`,
   `stableEquilibriumSetOn`), Condition `(C1)` (`SatisfiesConditionC1`, `HasConditionC1`),
   Condition `(C2)` (`SatisfiesConditionC2`, `SatisfiesConditionC2On`), matrix Jacobians
   (`jacobianMatrix`), characteristic eigenvalues (`eigenvalueSet`), Lyapunov's indirect method,
   the hyperbolic stability-instability dichotomy, and Horváth–Smith orthant positive invariance.
2. **Conservation laws**:
   total and subset populations (`totalPop`, `subPop`), direct conservation law (`SatisfiesDCL`),
   generalized conservation law (`SatisfiesGCL`), and sub-conservation law (`SatisfiesSCL`),
   together with their continuous-time trajectory constancy, Peano characterization, and
   exponential monotone convergence.
3. **Discrete-time preliminaries**:
   fixed-point sets (`discreteEquilibriumSet`), positive-iterate stability characterization,
   discrete indirect Lyapunov method, and discrete hyperbolic fixed-point dichotomy.

## Main declarations

* `Papers.arxiv_2311_15641.equilibriumSet`, `Papers.arxiv_2311_15641.stableEquilibriumSet`.
* `Papers.arxiv_2311_15641.SatisfiesConditionC1`,
  `Papers.arxiv_2311_15641.SatisfiesConditionC2`,
  `Papers.arxiv_2311_15641.SatisfiesConditionC2On`.
* `Papers.arxiv_2311_15641.jacobianMatrix`, `Papers.arxiv_2311_15641.eigenvalueSet`.
* `Papers.arxiv_2311_15641.SatisfiesDCL`, `Papers.arxiv_2311_15641.SatisfiesGCL`,
  `Papers.arxiv_2311_15641.SatisfiesSCL`.
* `Papers.arxiv_2311_15641.discreteEquilibriumSet`,
  `Papers.arxiv_2311_15641.discreteIndirectLyapunov_las`,
  `Papers.arxiv_2311_15641.discreteIndirectLyapunov_unstable`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`):
  - `\label{eq:1}`, `\label{eq:2}` (lines 109–123): `equilibriumSet`, `SatisfiesConditionC1`,
    `HasConditionC1`, `SatisfiesConditionC2`, `SatisfiesConditionC2On`.
  - `\label{def2.1}`, `\label{remark2.2}` (lines 161–193):
    `ODE.IsLyapunovStable`, `ODE.IsLocallyAsymptoticallyStable`, `continuousIndirectLyapunov_las`,
    `continuousIndirectLyapunov_unstable`, `hyperbolicEquilibrium_dichotomy`.
  - `\label{theorem2.1}` and Remark (lines 196–202): `orthant_nonneg_of_inward_unique`,
    `isPositivelyInvariant_nonnegOrthant_of_conditionC1`.
  - Subsection 2.2 (lines 204–234): `totalPop`, `subPop`, `SatisfiesDCL`, `SatisfiesGCL`,
    `SatisfiesSCL`, `totalPop_const_of_satisfiesDCL`, `satisfiesDCL_iff_forall_localSol_const`,
    `totalPop_eq_and_tendsto_of_satisfiesGCL`.
  - `\label{def2.2}`, and Remark (lines 246–270):
    `discreteEquilibriumSet`, `isDiscreteLyapunovStable_iff_pos_iter`,
    `discreteIndirectLyapunov_las`, `discreteIndirectLyapunov_unstable`,
    `discreteHyperbolicFixedPt_dichotomy`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Filter Matrix Metric Polynomial Set Topology

/-! ### 1. Equilibria, Conditions `(C1)` and `(C2)`, and Continuous-Time Preliminaries -/

section ContinuousPrelims

variable {n : ℕ}

/-- Set of equilibrium points `{y ∈ ℝⁿ | f(y) = 0}` of the autonomous ODE `y' = f(y)`. -/
def equilibriumSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | f y = 0}

theorem equilibriumSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    equilibriumSet f = {y | f y = 0} := by rfl

@[simp, grind =]
theorem mem_equilibriumSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ equilibriumSet f ↔ f y = 0 := by exact Iff.rfl

/-- Set of equilibrium points `{y ∈ Ω | f(y) = 0}` restricted to a state-space region `Ω`. -/
def equilibriumSetOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ Ω | f y = 0}

theorem equilibriumSetOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    equilibriumSetOn f Ω = {y ∈ Ω | f y = 0} := by rfl

@[simp, grind =]
theorem mem_equilibriumSetOn_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ equilibriumSetOn f Ω ↔ y ∈ Ω ∧ f y = 0 := by exact Iff.rfl

@[simp]
theorem equilibriumSetOn_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    equilibriumSetOn f univ = equilibriumSet f := by
  ext y; simp

/-- Set `ℰ_C^S` of locally asymptotically stable equilibria of `y' = f(y)`. -/
def stableEquilibriumSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ equilibriumSet f | ODE.IsLocallyAsymptoticallyStable f y}

theorem stableEquilibriumSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stableEquilibriumSet f = {y ∈ equilibriumSet f | ODE.IsLocallyAsymptoticallyStable f y} := by
  rfl

@[simp, grind =]
theorem mem_stableEquilibriumSet_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ stableEquilibriumSet f ↔ f y = 0 ∧ ODE.IsLocallyAsymptoticallyStable f y := by
  exact Iff.rfl

/-- Set of locally asymptotically stable equilibria of `y' = f(y)` belonging to `Ω`. -/
def stableEquilibriumSetOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ equilibriumSetOn f Ω | ODE.IsLocallyAsymptoticallyStable f y}

theorem stableEquilibriumSetOn_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    stableEquilibriumSetOn f Ω =
      {y ∈ equilibriumSetOn f Ω | ODE.IsLocallyAsymptoticallyStable f y} := by rfl

@[simp, grind =]
theorem mem_stableEquilibriumSetOn_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ stableEquilibriumSetOn f Ω ↔
      (y ∈ Ω ∧ f y = 0) ∧ ODE.IsLocallyAsymptoticallyStable f y := by exact Iff.rfl

@[simp]
theorem stableEquilibriumSetOn_univ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stableEquilibriumSetOn f univ = stableEquilibriumSet f := by
  ext y; simp

/-- **Condition `(C1)`** with parameter `α ∈ ℝ`: `f(y) + α y ≥ 0` entrywise for all `y ∈ ℝⁿ₊`. -/
def SatisfiesConditionC1 (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) : Prop :=
  ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, 0 ≤ f y i + α * y i

theorem satisfiesConditionC1_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) :
    SatisfiesConditionC1 f α =
      (∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, 0 ≤ f y i + α * y i) := by rfl

@[simp, grind =]
theorem satisfiesConditionC1_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} :
    SatisfiesConditionC1 f α ↔
      ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, 0 ≤ f y i + α * y i := by exact Iff.rfl

/-- Existential form of Condition `(C1)`: there exists `α ∈ ℝ` with `SatisfiesConditionC1 f α`. -/
def HasConditionC1 (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ α : ℝ, SatisfiesConditionC1 f α

theorem hasConditionC1_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasConditionC1 f = (∃ α : ℝ, SatisfiesConditionC1 f α) := by rfl

@[simp, grind =]
theorem hasConditionC1_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasConditionC1 f ↔ ∃ α : ℝ, SatisfiesConditionC1 f α := by exact Iff.rfl

/-- **Condition `(C2)`** restricted to a region `Ω ⊆ ℝⁿ`: `equilibriumSetOn f Ω` is finite and
every equilibrium in `Ω` is hyperbolic. -/
def SatisfiesConditionC2On (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (equilibriumSetOn f Ω).Finite ∧ ∀ y ∈ equilibriumSetOn f Ω, ODE.IsHyperbolicEquilibrium f y

theorem satisfiesConditionC2On_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesConditionC2On f Ω =
      ((equilibriumSetOn f Ω).Finite ∧
        ∀ y ∈ equilibriumSetOn f Ω, ODE.IsHyperbolicEquilibrium f y) := by rfl

@[simp, grind =]
theorem satisfiesConditionC2On_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    SatisfiesConditionC2On f Ω ↔
      (equilibriumSetOn f Ω).Finite ∧
        ∀ y ∈ equilibriumSetOn f Ω, ODE.IsHyperbolicEquilibrium f y := by exact Iff.rfl

/-- **Condition `(C2)`** on `ℝⁿ`: `equilibriumSet f` is finite and every equilibrium of `f` is
hyperbolic. -/
def SatisfiesConditionC2 (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (equilibriumSet f).Finite ∧ ∀ y ∈ equilibriumSet f, ODE.IsHyperbolicEquilibrium f y

theorem satisfiesConditionC2_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesConditionC2 f =
      ((equilibriumSet f).Finite ∧ ∀ y ∈ equilibriumSet f, ODE.IsHyperbolicEquilibrium f y) := by
  rfl

@[simp, grind =]
theorem satisfiesConditionC2_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    SatisfiesConditionC2 f ↔
      (equilibriumSet f).Finite ∧ ∀ y ∈ equilibriumSet f, ODE.IsHyperbolicEquilibrium f y := by
  exact Iff.rfl

theorem satisfiesConditionC2On_univ_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    SatisfiesConditionC2On f univ ↔ SatisfiesConditionC2 f := by
  simp

/-- Standard-basis Jacobian matrix `J(y) ∈ ℝ^{n × n}` of `f : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)` at `y`, defined via `Matrix.toEuclideanCLM.symm (fderiv ℝ f y)`. -/
noncomputable def jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ f y)

theorem jacobianMatrix_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f y = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ f y) := by
  rfl

@[simp]
theorem toEuclideanCLM_jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f y) = fderiv ℝ f y :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ f y)

@[simp]
theorem charpoly_jacobianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix f y).charpoly =
      (fderiv ℝ f y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).charpoly := by
  rw [← Matrix.charpoly_toEuclideanCLM (jacobianMatrix f y), toEuclideanCLM_jacobianMatrix]

/-- If `HasFDerivAt f (Matrix.toEuclideanCLM M) y`, then `jacobianMatrix f y = M`. -/
theorem jacobianMatrix_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (hf : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) y) :
    jacobianMatrix f y = M := by
  rw [jacobianMatrix_def, hf.fderiv, StarAlgEquiv.symm_apply_apply]

/-- Complex eigenvalue set `σ(M) = {z ∈ ℂ | aeval z M.charpoly = 0}` of a real `n × n` matrix. -/
def eigenvalueSet (M : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  {z : ℂ | Polynomial.aeval z M.charpoly = 0}

theorem eigenvalueSet_def (M : Matrix (Fin n) (Fin n) ℝ) :
    eigenvalueSet M = {z : ℂ | Polynomial.aeval z M.charpoly = 0} := by rfl

@[simp, grind =]
theorem mem_eigenvalueSet_iff {M : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} :
    z ∈ eigenvalueSet M ↔ Polynomial.aeval z M.charpoly = 0 := by exact Iff.rfl

/-- Every real `n × n` matrix has finitely many complex eigenvalues. -/
theorem finite_eigenvalueSet (M : Matrix (Fin n) (Fin n) ℝ) : (eigenvalueSet M).Finite := by
  let pℂ : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ)
  have hp : pℂ ≠ 0 := (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  refine (Finset.finite_toSet pℂ.roots.toFinset).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap]
  exact hz

/-- **Lyapunov's indirect method — stable branch**: if `f(y*) = 0`, `f` has Jacobian matrix `A`
at `y*`, and every eigenvalue of `A` has strictly negative real part, then `y*` is locally
asymptotically stable. -/
theorem continuousIndirectLyapunov_las {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f ystar = 0) (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ystar)
    (hneg : ∀ z ∈ eigenvalueSet A, z.re < 0) :
    ODE.IsLocallyAsymptoticallyStable f ystar :=
  ODE.isLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable hf0 hf'
    (Matrix.isHurwitzStable_iff.mpr hneg)

/-- **Lyapunov's indirect method — unstable branch**: if `f(y*) = 0`, `f` is `C¹` on a
neighborhood of `y*` with Jacobian matrix `A` at `y*`, and `A` has an eigenvalue with strictly
positive real part, then `y*` is unstable. -/
theorem continuousIndirectLyapunov_unstable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f ystar = 0) (hf_c1 : ContDiffAt ℝ 1 f ystar)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ystar)
    (hpos : ∃ z ∈ eigenvalueSet A, 0 < z.re) :
    ¬ ODE.IsLyapunovStable f ystar := by
  rcases hpos with ⟨z, hz, hzre⟩
  exact ODE.not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos hf0 hf_c1 hf'
    ⟨z, hz, hzre⟩

/-- **Hyperbolic equilibrium dichotomy**: at any `C¹` hyperbolic equilibrium `y*` of `f`, either
all eigenvalues of `jacobianMatrix f y*` have strictly negative real part and `y*` is locally
asymptotically stable, or some eigenvalue has strictly positive real part and `y*` is unstable. -/
theorem hyperbolicEquilibrium_dichotomy {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} (hhyp : ODE.IsHyperbolicEquilibrium f ystar)
    (hf_c1 : ContDiffAt ℝ 1 f ystar) :
    ((∀ z ∈ eigenvalueSet (jacobianMatrix f ystar), z.re < 0) ∧
        ODE.IsLocallyAsymptoticallyStable f ystar) ∨
      ((∃ z ∈ eigenvalueSet (jacobianMatrix f ystar), 0 < z.re) ∧
        ¬ ODE.IsLyapunovStable f ystar) := by
  rcases ODE.isHyperbolicEquilibrium_iff.mp hhyp with ⟨hf0, A, hfA, hAhyp⟩
  have hfderiv : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f ystar)) ystar := by
    rw [toEuclideanCLM_jacobianMatrix]
    exact (hf_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hAeq : A = Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f ystar) := hfA.unique hfderiv
  have hJhyp : (jacobianMatrix f ystar).IsSpectrallyHyperbolic :=
    (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff _).mp (hAeq ▸ hAhyp)
  by_cases hall : ∀ z ∈ eigenvalueSet (jacobianMatrix f ystar), z.re < 0
  · exact Or.inl ⟨hall, continuousIndirectLyapunov_las hf0 hfderiv hall⟩
  · push Not at hall
    rcases hall with ⟨z, hz, hz_nonneg⟩
    have hz_pos : 0 < z.re :=
      lt_of_le_of_ne hz_nonneg (Matrix.isSpectrallyHyperbolic_iff.mp hJhyp z hz).symm
    exact Or.inr ⟨⟨z, hz, hz_pos⟩, continuousIndirectLyapunov_unstable hf0 hf_c1 hfderiv
      ⟨z, hz, hz_pos⟩⟩

/-- **Horváth–Smith orthant nonnegativity theorem**: if `f` is continuous, local forward IVPs
starting in `ℝⁿ₊` are unique, and `f_i(y) ≥ 0` whenever `y ∈ ℝⁿ₊` has `y_i = 0`, then every local
forward solution starting at `y₀ ∈ ℝⁿ₊` remains in `ℝⁿ₊`. -/
theorem orthant_nonneg_of_inward_unique {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ ODE.nonnegOrthant (Fin n), ∀ τ ≥ 0,
      ∀ u v : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsLocalForwardODESol f univ z₀ τ u → ODE.IsLocalForwardODESol f univ z₀ τ v →
        EqOn u v (Icc 0 τ))
    (hf_inward : ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ f y i)
    {y₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin n)) (hy : ODE.IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin n) :=
  ODE.mem_nonnegOrthant_of_inward_of_unique hf_cont hf_uniq hf_inward hy₀ hy

/-- **Positive invariance of `ℝⁿ₊` under Condition `(C1)`**: if `f` is continuous with unique
forward IVPs from `ℝⁿ₊` and satisfies `HasConditionC1`, then `ℝⁿ₊` is positively invariant for
`y' = f(y)`. -/
theorem isPositivelyInvariant_nonnegOrthant_of_conditionC1
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ ODE.nonnegOrthant (Fin n), ∀ τ ≥ 0,
      ∀ u v : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsLocalForwardODESol f univ z₀ τ u → ODE.IsLocalForwardODESol f univ z₀ τ v →
        EqOn u v (Icc 0 τ))
    (hc1 : HasConditionC1 f) :
    ODE.IsPositivelyInvariant f (ODE.nonnegOrthant (Fin n)) := by
  rcases hc1 with ⟨α, hα⟩
  refine ODE.isPositivelyInvariant_nonnegOrthant_of_inward_of_unique hf_cont hf_uniq
    fun y hy i hyi ↦ ?_
  simpa only [hyi, mul_zero, add_zero] using hα y hy i

end ContinuousPrelims

/-! ### 2. Direct, Generalized, and Sub-Conservation Laws -/

section ConservationDefs

variable {n : ℕ}

/-- Total population `P_T(y) = ∑_{i=1}^n y_i` on `EuclideanSpace ℝ (Fin n)`. -/
def totalPop (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, y i

theorem totalPop_def (y : EuclideanSpace ℝ (Fin n)) : totalPop y = ∑ i : Fin n, y i := by rfl

@[simp, grind =]
theorem totalPop_apply (y : EuclideanSpace ℝ (Fin n)) : totalPop y = ∑ i : Fin n, y i := by rfl

/-- Sub-population `P_S(y) = ∑_{i ∈ S} y_i` over an index subset `S ⊆ Fin n`. -/
def subPop (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ S, y i

theorem subPop_def (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    subPop S y = ∑ i ∈ S, y i := by rfl

@[simp, grind =]
theorem subPop_apply (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    subPop S y = ∑ i ∈ S, y i := by rfl

theorem subPop_univ (y : EuclideanSpace ℝ (Fin n)) : subPop Finset.univ y = totalPop y := by rfl

/-- **Direct conservation law (DCL)**: `∑_i f_i(y) = 0` for all `y ∈ ℝⁿ`. -/
def SatisfiesDCL (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = 0

theorem satisfiesDCL_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesDCL f = (∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = 0) := by rfl

@[simp, grind =]
theorem satisfiesDCL_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    SatisfiesDCL f ↔ ∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = 0 := by exact Iff.rfl

/-- **Generalized conservation law (GCL)** with parameters `a₁, b₁ > 0`:
`∑_i f_i(y) = a₁ - b₁ P_T(y)` for all `y ∈ ℝⁿ`. -/
def SatisfiesGCL (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a₁ b₁ : ℝ) : Prop :=
  0 < a₁ ∧ 0 < b₁ ∧ ∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = a₁ - b₁ * totalPop y

theorem satisfiesGCL_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a₁ b₁ : ℝ) :
    SatisfiesGCL f a₁ b₁ =
      (0 < a₁ ∧ 0 < b₁ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = a₁ - b₁ * totalPop y) := by
  rfl

@[simp, grind =]
theorem satisfiesGCL_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ : ℝ} :
    SatisfiesGCL f a₁ b₁ ↔
      0 < a₁ ∧ 0 < b₁ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), totalPop (f y) = a₁ - b₁ * totalPop y := by
  exact Iff.rfl

/-- **Sub-conservation law (SCL)** on a subset `S ⊆ Fin n` of size `2 ≤ |S| ≤ n`: the partial sum
`P_S(y) = ∑_{i ∈ S} y_i` satisfies either `dP_S/dt = 0` or `dP_S/dt = a₁ - b₁ P_S` with
`a₁, b₁ > 0`. -/
def SatisfiesSCL (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) : Prop :=
  2 ≤ S.card ∧
    ((∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = 0) ∨
      ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ 0 < b₁ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = a₁ - b₁ * subPop S y)

theorem satisfiesSCL_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) :
    SatisfiesSCL f S = (2 ≤ S.card ∧
      ((∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = 0) ∨
        ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ 0 < b₁ ∧
          ∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = a₁ - b₁ * subPop S y)) := by rfl

@[simp, grind =]
theorem satisfiesSCL_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Finset (Fin n)} :
    SatisfiesSCL f S ↔ 2 ≤ S.card ∧
      ((∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = 0) ∨
        ∃ a₁ b₁ : ℝ, 0 < a₁ ∧ 0 < b₁ ∧
          ∀ y : EuclideanSpace ℝ (Fin n), subPop S (f y) = a₁ - b₁ * subPop S y) := by
  exact Iff.rfl

private lemma hasDerivWithinAt_subPop_comp (S : Finset (Fin n))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y v s t) :
    HasDerivWithinAt (fun τ ↦ subPop S (y τ)) (subPop S v) s t := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ i ∈ S, EuclideanSpace.proj i
  have hL : ∀ z : EuclideanSpace ℝ (Fin n), L z = subPop S z := fun z ↦ by simp [L, subPop]
  simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivWithinAt t hy

/-- Under `SatisfiesDCL f`, the total population `P_T(y(t))` is constant along every local forward
ODE solution of `y' = f(y)`. -/
theorem totalPop_const_of_satisfiesDCL {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hdcl : SatisfiesDCL f) {y₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ODE.IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, totalPop (y t) = totalPop y₀ := fun t ht ↦ by
  have heq := ODE.sum_eq_const_of_sum_deriv_eq_zero
    (hy.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hy.hasDerivWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (fun s _ ↦ hdcl (y s)) t ⟨ht.1, le_rfl⟩
  simpa only [totalPop, hy.apply_zero] using heq

/-- Trajectory characterization of `SatisfiesDCL`: for continuous `f`, `SatisfiesDCL f` holds iff
every local forward solution of `y' = f(y)` on a positive horizon has constant total population. -/
theorem satisfiesDCL_iff_forall_localSol_const
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    SatisfiesDCL f ↔ ∀ (y₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ), 0 < T →
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsLocalForwardODESol f univ y₀ T y →
        ∀ t ∈ Icc 0 T, totalPop (y t) = totalPop y₀ := by
  refine ⟨fun hdcl y₀ T _ y hy t ht ↦ totalPop_const_of_satisfiesDCL hdcl hy t ht, fun hsol y₀ ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall y₀ 1).image hf).isBounded.subset_closedBall 0
  let L : ℝ := max M₀ 1
  have hL : 0 < L := by positivity
  let δ : ℝ := 1 / L
  have hδ : 0 < δ := div_pos one_pos hL
  have hmul : L * max (δ - 0) (0 - 0) ≤ 1 := by
    rw [sub_zero, sub_self, max_eq_left hδ.le]
    exact le_of_eq (mul_div_cancel₀ 1 hL.ne')
  obtain ⟨y, _, hy0, _, hy_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := fun _ : ℝ ↦ f) (tmin := 0) (tmax := δ) (t₀ := 0) (x₀ := y₀) (a := 1) (L := L)
      ⟨le_rfl, hδ.le⟩ zero_le_one hL.le hmul (hf.comp continuous_snd).continuousOn
      fun _ _ z hz ↦ by
        have hz' := hM₀ ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hz'
        exact hz'.trans (le_max_left M₀ 1)
  have hysol : ODE.IsLocalForwardODESol f univ y₀ δ y :=
    ⟨hδ.le, hy0, fun _ _ ↦ mem_univ _, hy_deriv⟩
  have hconst := hsol y₀ δ hδ y hysol
  have hd1 : HasDerivWithinAt (fun t ↦ totalPop (y t)) (totalPop (f y₀)) (Icc 0 δ) 0 := by
    simpa only [subPop_univ, hy0] using
      hasDerivWithinAt_subPop_comp Finset.univ (hy_deriv 0 ⟨le_rfl, hδ.le⟩)
  have hd2 : HasDerivWithinAt (fun t ↦ totalPop (y t)) 0 (Icc 0 δ) 0 :=
    (hasDerivWithinAt_const 0 (Icc 0 δ) (totalPop y₀)).congr (fun t ht ↦ hconst t ht)
      (hconst 0 ⟨le_rfl, hδ.le⟩)
  have hu : UniqueDiffWithinAt ℝ (Icc 0 δ) 0 := uniqueDiffOn_Icc hδ 0 ⟨le_rfl, hδ.le⟩
  rw [← hd1.derivWithin hu, hd2.derivWithin hu]

/-- Under `SatisfiesGCL f a₁ b₁`, along any global forward solution `y` of `y' = f(y)`, the total
population satisfies `P_T(y(t)) = a₁ / b₁ + (P_T(y(0)) - a₁ / b₁) exp(-b₁ t)` for all `t ≥ 0`,
converges to `a₁ / b₁` as `t → ∞`, and is monotone on `[0, ∞)`. -/
theorem totalPop_eq_and_tendsto_of_satisfiesGCL
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a₁ b₁ : ℝ}
    (hgcl : SatisfiesGCL f a₁ b₁) {y₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ODE.IsGlobalForwardODESol f univ y₀ y) :
    (∀ t ≥ 0, totalPop (y t) = a₁ / b₁ + (totalPop y₀ - a₁ / b₁) * Real.exp (-b₁ * t)) ∧
      Tendsto (fun t ↦ totalPop (y t)) atTop (𝓝 (a₁ / b₁)) ∧
      (MonotoneOn (fun t ↦ totalPop (y t)) (Ici 0) ∨
        AntitoneOn (fun t ↦ totalPop (y t)) (Ici 0)) := by
  rcases hgcl with ⟨_, hb₁, hsum⟩
  let u : ℝ → ℝ := fun t ↦ totalPop (y t) - a₁ / b₁
  have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (-b₁ * u t) (Ici 0) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_subPop_comp Finset.univ (hy.hasDerivWithinAt ht)
    rw [subPop_univ, hsum (y t)] at hd
    have hlin : a₁ - b₁ * totalPop (y t) = -b₁ * u t := by
      dsimp [u]
      have : a₁ / b₁ * b₁ = a₁ := div_mul_cancel₀ a₁ hb₁.ne'
      linarith
    exact (hd.sub_const (a₁ / b₁)).congr_deriv hlin
  have hu_eq : ∀ t ≥ 0, u t = u 0 * Real.exp (-b₁ * t) :=
    ODE.eq_mul_exp_of_hasDerivWithinAt_mul hu_deriv
  have hformula : ∀ t ≥ 0,
      totalPop (y t) = a₁ / b₁ + (totalPop y₀ - a₁ / b₁) * Real.exp (-b₁ * t) := fun t ht ↦ by
    have h := hu_eq t ht
    dsimp [u] at h
    rw [hy.apply_zero] at h
    linarith
  refine ⟨hformula, ?_, ?_⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-b₁ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb₁))
    have hlim : Tendsto (fun t : ℝ ↦ a₁ / b₁ + (totalPop y₀ - a₁ / b₁) * Real.exp (-b₁ * t))
        atTop (𝓝 (a₁ / b₁)) := by
      simpa [mul_zero, add_zero] using
        tendsto_const_nhds.add (hexp.const_mul (totalPop y₀ - a₁ / b₁))
    exact hlim.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hformula t ht).symm)
  · rcases le_total (totalPop y₀) (a₁ / b₁) with hle | hge
    · refine Or.inl fun s hs t ht hst ↦ ?_
      change totalPop (y s) ≤ totalPop (y t)
      rw [hformula s hs, hformula t ht]
      have hexp_le : Real.exp (-b₁ * t) ≤ Real.exp (-b₁ * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · refine Or.inr fun s hs t ht hst ↦ ?_
      change totalPop (y t) ≤ totalPop (y s)
      rw [hformula s hs, hformula t ht]
      have hexp_le : Real.exp (-b₁ * t) ≤ Real.exp (-b₁ * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith

end ConservationDefs

/-! ### 3. Discrete-Time Preliminaries -/

section DiscretePrelims

variable {n : ℕ}

/-- Set of fixed points `{y ∈ ℝⁿ | g(y) = y}` of a discrete-time map `y_{k+1} = g(y_k)`. -/
def discreteEquilibriumSet (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | g y = y}

theorem discreteEquilibriumSet_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    discreteEquilibriumSet g = {y | g y = y} := by rfl

@[simp, grind =]
theorem mem_discreteEquilibriumSet_iff
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ discreteEquilibriumSet g ↔ g y = y := by exact Iff.rfl

/-- Equivalence between quantifying over `k > 0` and quantifying over all `k : ℕ` in
`Dynamics.IsDiscreteLyapunovStable`. -/
theorem isDiscreteLyapunovStable_iff_pos_iter
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} :
    Dynamics.IsDiscreteLyapunovStable g ystar ↔
      g ystar = ystar ∧ ∀ ε > 0, ∃ δ > 0, ∀ y₀ : EuclideanSpace ℝ (Fin n),
        ‖y₀ - ystar‖ < δ → ∀ k : ℕ, 0 < k → ‖g^[k] y₀ - ystar‖ < ε := by
  refine ⟨fun h ↦ ⟨h.isFixedPt, fun ε hε ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := Dynamics.isDiscreteLyapunovStable_iff_norm.mp h ε hε
    exact ⟨δ, hδ, fun y₀ hy₀ k _ ↦ hb y₀ hy₀ k⟩
  · rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h ε hε
    refine ⟨min δ ε, lt_min hδ hε, fun y₀ hy₀ k ↦ ?_⟩
    rcases k with _ | k
    · simpa using hy₀.trans_le (min_le_right δ ε)
    · exact hb y₀ (hy₀.trans_le (min_le_left δ ε)) (k + 1) (Nat.succ_pos k)

/-- **Discrete indirect Lyapunov method — stable branch**: if `g(y*) = y*`, `g` has Jacobian `J`
at `y*`, and all eigenvalues of `J` lie strictly inside the unit circle (`‖z‖ < 1`), then `y*` is
discrete-time locally asymptotically stable. -/
theorem discreteIndirectLyapunov_las {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hg0 : g ystar = ystar) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) J) ystar)
    (hin : ∀ z ∈ eigenvalueSet J, ‖z‖ < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g ystar :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isSchurStable
    hg0 hg' (Matrix.isSchurStable_iff_forall_aeval_charpoly_norm_lt_one.mpr hin)

/-- **Discrete indirect Lyapunov method — unstable branch**: if `g(y*) = y*`, `g` has Jacobian `J`
at `y*`, and some eigenvalue of `J` lies strictly outside the unit circle (`1 < ‖z‖`), then `y*`
is discrete-time unstable. -/
theorem discreteIndirectLyapunov_unstable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hg0 : g ystar = ystar) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) J) ystar)
    (hout : ∃ z ∈ eigenvalueSet J, 1 < ‖z‖) :
    ¬ Dynamics.IsDiscreteLyapunovStable g ystar := by
  rcases hout with ⟨z, hz, hznorm⟩
  exact Dynamics.not_isDiscreteLyapunovStable_euclidean_of_hasFDerivAt_matrix_exists_norm_gt_one
    hg0 hg' ⟨z, hz, hznorm⟩

/-- **Discrete hyperbolic fixed-point dichotomy**: at any discrete-time hyperbolic fixed point `y*`
of `g`, either every eigenvalue of `jacobianMatrix g y*` has modulus `< 1` and `y*` is locally
asymptotically stable, or some eigenvalue has modulus `> 1` and `y*` is unstable. -/
theorem discreteHyperbolicFixedPt_dichotomy
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ystar : EuclideanSpace ℝ (Fin n)} (hhyp : Dynamics.IsDiscreteHyperbolicFixedPt g ystar) :
    ((∀ z ∈ eigenvalueSet (jacobianMatrix g ystar), ‖z‖ < 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable g ystar) ∨
      ((∃ z ∈ eigenvalueSet (jacobianMatrix g ystar), 1 < ‖z‖) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable g ystar) := by
  rcases hhyp with ⟨hg0, T, hgT, hThyp⟩
  have hgJ : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix g ystar)) ystar := by
    rwa [toEuclideanCLM_jacobianMatrix, hgT.fderiv]
  have hTeq : T = Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix g ystar) := hgT.unique hgJ
  have hJhyp : (jacobianMatrix g ystar).IsDiscreteHyperbolic :=
    (Matrix.isDiscreteHyperbolic_toEuclideanCLM_iff _).mp (hTeq ▸ hThyp)
  by_cases hall : ∀ z ∈ eigenvalueSet (jacobianMatrix g ystar), ‖z‖ < 1
  · exact Or.inl ⟨hall, discreteIndirectLyapunov_las hg0 hgJ hall⟩
  · push Not at hall
    rcases hall with ⟨z, hz, hz_ge⟩
    have hz_gt : 1 < ‖z‖ :=
      lt_of_le_of_ne hz_ge (Matrix.isDiscreteHyperbolic_iff.mp hJhyp z hz).symm
    exact Or.inr ⟨⟨z, hz, hz_gt⟩, discreteIndirectLyapunov_unstable hg0 hgJ ⟨z, hz, hz_gt⟩⟩

end DiscretePrelims

end Papers.arxiv_2311_15641
