module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2305_08613.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Klein–Majda Long-Wave Reduction and Crow Linear Stability

This module formalizes the first two analytical subsections of Section 4 of Iakunin and Vega
(`arXiv:2305.08613v2`): the relation of the main antiparallel vortex filament PDE to the symmetric
regularized Klein–Majda system in the long-wave regime, and the Crow linear stability analysis
around the translating straight antiparallel filament pair.

## Main declarations

* `Papers.«arxiv-2305.08613».kleinMajdaRHS`, `kleinMajdaRHS_def`, `SatisfiesKleinMajdaSystem`:
  printed 3D-embedded regularized Klein–Majda system (`\label{eq:klein_majda}`).
* `Papers.«arxiv-2305.08613».SatisfiesReducedKleinMajda`, `rosenheadKleinMajdaRHS`,
  `rosenheadKleinMajdaRHS_def`, `SatisfiesRosenheadKleinMajdaSystem`,
  `satisfiesRosenheadKleinMajdaSystem_iff_reduced`: reduced symmetric Klein–Majda PDE
  (`\label{eq:km_reduced}`) and its exact equivalence with the Rosenhead-consistent Klein–Majda
  pair (`kleinMajdaCurve`, `kleinMajdaCurve_def`).
* `Papers.«arxiv-2305.08613».longWaveAnsatz`, `longWaveAnsatz_def`, `longWaveLeadingTerm`,
  `longWaveLeadingTerm_def`, `norm_longWave_cancelled_sub_le`, `longWave_cancelled_isBigO`,
  `longWave_uncancelled_isBigO`, `longWaveVectorPDE_iff_reducedKleinMajda`: long-wave ansatz
  (`\label{eq:long_waves}`), quantitative and asymptotic `O(a ξ)` error bounds, and equivalence of
  the leading-order vector PDE with `SatisfiesReducedKleinMajda`.
* `Papers.«arxiv-2305.08613».crowTranslatingVelocity`, `crowTranslatingVelocity_def`,
  `translatingStraightVortex`, `translatingStraightVortex_def`,
  `satisfiesAntiparallelVortexPDE_translatingStraightVortex`: exact translating straight-line
  solution (`\label{eq:velocity}`).
* `Papers.«arxiv-2305.08613».crowPerturbedVortex`, `crowPerturbedVortex_def`, `crowMatrix`,
  `crowMatrix_def`, `printedCrowMatrix`, `printedCrowMatrix_def`, `crowLinearResidual`,
  `crowLinearResidual_def`, `crowPerturbedVortex_pde_isBigO_sq`: sinusoidal perturbation
  (`\label{eq:perturbed_line}`) and exact `O(δ²)` linearization to the `3 × 3` Crow operator.
* `Papers.«arxiv-2305.08613».charpoly_crowMatrix`, `charpoly_crowMatrix_eq_printed`,
  `crowCriticalFrequency`, `crowCriticalFrequency_def`, `crowCriticalWavelength`,
  `crowCriticalWavelength_def`, `crowInstability_iff`, `crowInstability_wavelength_iff`,
  `crowScaling_non_reduction`, `crowBenchmark_hasUnstableEigenvalue`: spectral characterization of
  the Crow instability (`\label{eq:crow_waves}`), parameter-scaling independence, and benchmark
  unstable-mode verification.

## Source correspondence

* `analysis.tex` (`arXiv:2305.08613v2`), lines 5–50
  (`\label{eq:klein_majda}`, `\label{eq:km_reduced}`, `\label{eq:long_waves}`), lines 51–112
  (`\label{eq:perturbed_line}`, `\label{eq:velocity}`, `\label{eq:eigen_value_problem}`,
  `\label{eq:crow_waves}`).
* `results.tex` (`arXiv:2305.08613v2`), lines 10–14 (benchmark
  Crow-wave parameters `ε = 0.05`, `b = 0.11`, `r_c = 0.025`).

## Formalization notes

* `errata_kleinMajda_reduction_counterexample` (`analysis.tex`, lines 12–27, `arXiv:2305.08613v2`):
  the printed display `\eqref{eq:klein_majda}` omits the interaction factor `2` of
  `\eqref{eq:intro_klein_model}` and the core-radius factor `4` of
  `\eqref{eq:rosenhead_regularization}`, reducing to `2 x₁ / (4 x₁² + r_c²)` rather than
  `x₁ / (x₁² + r_c²)` in `\eqref{eq:km_reduced}`.
* `errata_crowMatrix_entry_counterexample` (`analysis.tex`, lines 78 and 87, `arXiv:2305.08613v2`):
  differentiating `cos(ω s)` with respect to `s` introduces a chain-rule factor `ω` in the `(3, 2)`
  entry `-ε b ω / (b² + r_c²)` of the linearized operator, omitted in
  `\eqref{eq:eigen_value_problem}`; the characteristic polynomial and instability threshold
  `\eqref{eq:crow_waves}` are unaffected (`charpoly_crowMatrix_eq_printed`).
-/

public section

namespace Papers.arxiv_2305_08613

open Asymptotics Filter Polynomial

section KleinMajdaReduction

private lemma deriv_reflectX1_comp (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (fun q ↦ reflectX1 (γ q)) s = reflectX1 (deriv γ s) := by
  by_cases hγ : DifferentiableAt ℝ γ s
  · exact deriv_reflectX1 hγ
  · have hnot : ¬ DifferentiableAt ℝ (fun q ↦ reflectX1 (γ q)) s := fun hg ↦
      hγ (by
        simpa only [reflectX1_reflectX1] using
          (hasDerivAt_reflectX1 hg.hasDerivAt).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hγ,
      reflectX1_zero]

private lemma neg_vec3Cross_e₃_reflectX1 (v : EuclideanSpace ℝ (Fin 3)) :
    -vec3Cross e₃ (reflectX1 v) = reflectX1 (vec3Cross e₃ v) := by
  apply vec3_ext <;> simp

private noncomputable def kmGenRHS (cNum cDen Γ σ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ / (4 * Real.pi)) • vec3Cross e₃
    (σ • deriv (deriv X) s -
      (‖X s - Y s‖ ^ 2 + cDen * r_c ^ 2)⁻¹ • (cNum • (X s - Y s)))

private lemma kmGenRHS_reflectX1 (cNum cDen Γ σ r_c : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    -kmGenRHS cNum cDen Γ σ r_c (fun q ↦ reflectX1 (X q)) X s =
      reflectX1 (kmGenRHS cNum cDen Γ σ r_c X (fun q ↦ reflectX1 (X q)) s) := by
  have hd2 : deriv (deriv (fun q ↦ reflectX1 (X q))) s = reflectX1 (deriv (deriv X) s) := by
    rw [funext (deriv_reflectX1_comp X), deriv_reflectX1_comp]
  have hdiff : reflectX1 (X s) - X s = reflectX1 (X s - reflectX1 (X s)) := by
    rw [reflectX1_sub, reflectX1_reflectX1]
  have hnorm : ‖reflectX1 (X s) - X s‖ = ‖X s - reflectX1 (X s)‖ := by
    rw [hdiff, norm_reflectX1]
  dsimp only [kmGenRHS]
  rw [hd2, hnorm, hdiff, ← reflectX1_smul, ← reflectX1_smul, ← reflectX1_smul, ← reflectX1_sub,
    ← smul_neg, neg_vec3Cross_e₃_reflectX1, reflectX1_smul]

/-- Right-hand side `(Γ / (4π)) e₃ ∧ (σ X_{ss} - (X - Y) / (‖X - Y‖² + r_c²))` of the printed
three-dimensional regularized Klein–Majda equation. -/
noncomputable def kleinMajdaRHS (Γ σ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ / (4 * Real.pi)) • vec3Cross e₃
    (σ • deriv (deriv X) s - (‖X s - Y s‖ ^ 2 + r_c ^ 2)⁻¹ • (X s - Y s))

lemma kleinMajdaRHS_def (Γ σ r_c : ℝ) (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    kleinMajdaRHS Γ σ r_c X Y s =
      (Γ / (4 * Real.pi)) • vec3Cross e₃
        (σ • deriv (deriv X) s - (‖X s - Y s‖ ^ 2 + r_c ^ 2)⁻¹ • (X s - Y s)) := by rfl

/-- Pointwise satisfaction of the coupled regularized Klein–Majda system for an antiparallel
vortex pair `(X, Y)`. -/
def SatisfiesKleinMajdaSystem (Γ σ r_c : ℝ)
    (X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ X s τ) t = kleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ Y q t) s ∧
    deriv (fun τ ↦ Y s τ) t = -kleinMajdaRHS Γ σ r_c (fun q ↦ Y q t) (fun q ↦ X q t) s

@[simp]
lemma satisfiesKleinMajdaSystem_iff (Γ σ r_c : ℝ)
    (X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    SatisfiesKleinMajdaSystem Γ σ r_c X Y s t ↔
      deriv (fun τ ↦ X s τ) t = kleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ Y q t) s ∧
        deriv (fun τ ↦ Y s τ) t =
          -kleinMajdaRHS Γ σ r_c (fun q ↦ Y q t) (fun q ↦ X q t) s := by rfl

/-- Reflection equivariance of `kleinMajdaRHS` under `Y = reflectX1 ∘ X`. -/
theorem kleinMajdaRHS_reflectX1 (Γ σ r_c : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    -kleinMajdaRHS Γ σ r_c (fun q ↦ reflectX1 (X q)) X s =
      reflectX1 (kleinMajdaRHS Γ σ r_c X (fun q ↦ reflectX1 (X q)) s) := by
  simpa [kmGenRHS, kleinMajdaRHS_def] using kmGenRHS_reflectX1 1 1 Γ σ r_c X s

/-- Under reflection symmetry `Y = reflectX1 ∘ X`, the coupled Klein–Majda system reduces to the
first equation alone. -/
theorem satisfiesKleinMajdaSystem_reflectX1_iff (Γ σ r_c : ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    SatisfiesKleinMajdaSystem Γ σ r_c X (fun q τ ↦ reflectX1 (X q τ)) s t ↔
      deriv (fun τ ↦ X s τ) t =
        kleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ reflectX1 (X q t)) s := by
  rw [satisfiesKleinMajdaSystem_iff, deriv_reflectX1_comp (fun τ ↦ X s τ) t,
    kleinMajdaRHS_reflectX1]
  exact and_iff_left_of_imp fun h ↦ congrArg reflectX1 h

/-- Three-dimensional graph embedding `(x₁(s, t), x₂(s, t), s)` of a nearly parallel Klein–Majda
filament. -/
def kleinMajdaCurve (x₁ x₂ : ℝ → ℝ → ℝ) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (x₁ s t) (x₂ s t) s

lemma kleinMajdaCurve_def (x₁ x₂ : ℝ → ℝ → ℝ) (s t : ℝ) :
    kleinMajdaCurve x₁ x₂ s t = vec3Mk (x₁ s t) (x₂ s t) s := by rfl

private lemma deriv_two_kleinMajdaCurve {x₁ x₂ : ℝ → ℝ → ℝ} {s τ : ℝ}
    (hx₁ : ContDiff ℝ 2 (fun q ↦ x₁ q τ)) (hx₂ : ContDiff ℝ 2 (fun q ↦ x₂ q τ)) :
    deriv (deriv (fun q ↦ kleinMajdaCurve x₁ x₂ q τ)) s =
      vec3Mk (deriv (deriv (fun q ↦ x₁ q τ)) s) (deriv (deriv (fun q ↦ x₂ q τ)) s) 0 := by
  have hd1 : deriv (fun q ↦ kleinMajdaCurve x₁ x₂ q τ) =
      fun q ↦ vec3Mk (deriv (fun u ↦ x₁ u τ) q) (deriv (fun u ↦ x₂ u τ) q) 1 := by
    ext q i
    have hq := hasDerivAt_vec3Mk
      ((hx₁.differentiable (by norm_num) q).hasDerivAt)
      ((hx₂.differentiable (by norm_num) q).hasDerivAt) (hasDerivAt_id q)
    exact congrFun (congrArg WithLp.ofLp hq.deriv) i
  rw [hd1]
  have hx₁' := ((contDiff_succ_iff_deriv.mp hx₁).2.2.differentiable one_ne_zero) s
  have hx₂' := ((contDiff_succ_iff_deriv.mp hx₂).2.2.differentiable one_ne_zero) s
  exact (hasDerivAt_vec3Mk hx₁'.hasDerivAt hx₂'.hasDerivAt (hasDerivAt_const s (1 : ℝ))).deriv

private lemma kmGen_coord_iff {cNum cDen Γ σ r_c : ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hΓ : Γ ≠ 0) (hσ : σ ≠ 0)
    (hx₁_t : DifferentiableAt ℝ (fun τ ↦ x₁ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₂_t : DifferentiableAt ℝ (fun τ ↦ x₂ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₁_s : ContDiff ℝ 2 (fun q ↦ x₁ q (Γ / (4 * Real.pi) * σ * t)))
    (hx₂_s : ContDiff ℝ 2 (fun q ↦ x₂ q (Γ / (4 * Real.pi) * σ * t))) :
    let α := Γ / (4 * Real.pi) * σ
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun q t' ↦ kleinMajdaCurve x₁ x₂ q (α * t')
    deriv (fun t' ↦ X s t') t = kmGenRHS cNum cDen Γ σ r_c (fun q ↦ X q t)
        (fun q ↦ reflectX1 (X q t)) s ↔
      deriv (fun τ ↦ x₁ s τ) (α * t) = -deriv (deriv (fun q ↦ x₂ q (α * t))) s ∧
        deriv (fun τ ↦ x₂ s τ) (α * t) =
          deriv (deriv (fun q ↦ x₁ q (α * t))) s -
            (1 / σ) * (cNum * (2 * x₁ s (α * t)) /
              (4 * x₁ s (α * t) ^ 2 + cDen * r_c ^ 2)) := by
  intro α X
  have hα : α ≠ 0 := mul_ne_zero (div_ne_zero hΓ (mul_ne_zero four_ne_zero Real.pi_ne_zero)) hσ
  have hlin : HasDerivAt (fun t' ↦ α * t') α t :=
    ((hasDerivAt_id t).const_mul α).congr_deriv (mul_one α)
  have hdt : deriv (fun t' ↦ X s t') t =
      vec3Mk (α * deriv (fun τ ↦ x₁ s τ) (α * t)) (α * deriv (fun τ ↦ x₂ s τ) (α * t)) 0 :=
    (hasDerivAt_vec3Mk ((hx₁_t.hasDerivAt.scomp t hlin).congr_deriv (by ring))
      ((hx₂_t.hasDerivAt.scomp t hlin).congr_deriv (by ring)) (hasDerivAt_const t s)).deriv
  have hd2 := deriv_two_kleinMajdaCurve (s := s) hx₁_s hx₂_s
  have hsub : X s t - reflectX1 (X s t) = vec3Mk (2 * x₁ s (α * t)) 0 0 := by
    apply vec3_ext <;> simp [X, kleinMajdaCurve]; ring
  have hnsq : ‖X s t - reflectX1 (X s t)‖ ^ 2 = 4 * x₁ s (α * t) ^ 2 := by
    rw [hsub, norm_sq_vec3]; simp; ring
  rw [hdt]; dsimp only [kmGenRHS]
  change vec3Mk _ _ 0 = (Γ / (4 * Real.pi)) • vec3Cross e₃
    (σ • deriv (deriv (fun q ↦ kleinMajdaCurve x₁ x₂ q (α * t))) s -
      (‖X s t - reflectX1 (X s t)‖ ^ 2 + cDen * r_c ^ 2)⁻¹ •
        (cNum • (X s t - reflectX1 (X s t)))) ↔ _
  rw [hd2, hnsq, hsub]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, PiLp.smul_apply, smul_eq_mul,
      vec3Cross_apply_zero, vec3Cross_apply_one, e₃_apply_zero, e₃_apply_one, e₃_apply_two,
      PiLp.sub_apply] at h0 h1
    refine ⟨mul_left_cancel₀ hα (by dsimp [α] at h0 ⊢; linarith),
      mul_left_cancel₀ hα (by dsimp [α] at h1 ⊢; field_simp [hσ] at h1 ⊢; linarith)⟩
  · rintro ⟨h0, h1⟩
    apply vec3_ext
    · simp [h0, α]; ring
    · simp [h1, α]; field_simp [hσ]
    · simp

/-- Exact coordinate reduction of the printed Klein–Majda system under rescaled time
`τ = (Γ / (4π)) σ t` and `ε = 1 / σ`, yielding the interaction term `2 x₁ / (4 x₁² + r_c²)`. -/
theorem satisfiesKleinMajdaSystem_printed_iff {Γ σ r_c : ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hΓ : Γ ≠ 0) (hσ : σ ≠ 0)
    (hx₁_t : DifferentiableAt ℝ (fun τ ↦ x₁ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₂_t : DifferentiableAt ℝ (fun τ ↦ x₂ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₁_s : ContDiff ℝ 2 (fun q ↦ x₁ q (Γ / (4 * Real.pi) * σ * t)))
    (hx₂_s : ContDiff ℝ 2 (fun q ↦ x₂ q (Γ / (4 * Real.pi) * σ * t))) :
    let α := Γ / (4 * Real.pi) * σ
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun q t' ↦ kleinMajdaCurve x₁ x₂ q (α * t')
    SatisfiesKleinMajdaSystem Γ σ r_c X (fun q t' ↦ reflectX1 (X q t')) s t ↔
      deriv (fun τ ↦ x₁ s τ) (α * t) = -deriv (deriv (fun q ↦ x₂ q (α * t))) s ∧
        deriv (fun τ ↦ x₂ s τ) (α * t) =
          deriv (deriv (fun q ↦ x₁ q (α * t))) s -
            (1 / σ) * (2 * x₁ s (α * t) / (4 * x₁ s (α * t) ^ 2 + r_c ^ 2)) := by
  intro α X
  rw [satisfiesKleinMajdaSystem_reflectX1_iff]
  simpa [kmGenRHS, kleinMajdaRHS_def] using
    kmGen_coord_iff (cNum := 1) (cDen := 1) (r_c := r_c) hΓ hσ hx₁_t hx₂_t hx₁_s hx₂_s

/-- Reduced symmetric planar Klein–Majda system `x_{1,t} = -x_{2,ss}` and
`x_{2,t} = x_{1,ss} - ε x₁ / (x₁² + r_c²)`. -/
def SatisfiesReducedKleinMajda (ε r_c : ℝ) (x₁ x₂ : ℝ → ℝ → ℝ) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ x₁ s τ) t = -deriv (deriv (fun q ↦ x₂ q t)) s ∧
    deriv (fun τ ↦ x₂ s τ) t =
      deriv (deriv (fun q ↦ x₁ q t)) s - ε * x₁ s t / (x₁ s t ^ 2 + r_c ^ 2)

@[simp]
lemma satisfiesReducedKleinMajda_iff (ε r_c : ℝ) (x₁ x₂ : ℝ → ℝ → ℝ) (s t : ℝ) :
    SatisfiesReducedKleinMajda ε r_c x₁ x₂ s t ↔
      deriv (fun τ ↦ x₁ s τ) t = -deriv (deriv (fun q ↦ x₂ q t)) s ∧
        deriv (fun τ ↦ x₂ s τ) t =
          deriv (deriv (fun q ↦ x₁ q t)) s - ε * x₁ s t / (x₁ s t ^ 2 + r_c ^ 2) := by rfl

/-- Rosenhead-consistent regularized Klein–Majda right-hand side retaining the circulation
prefactor `2` and regularized core denominator `‖X - Y‖² + 4 r_c²`. -/
noncomputable def rosenheadKleinMajdaRHS (Γ σ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Γ / (4 * Real.pi)) • vec3Cross e₃
    (σ • deriv (deriv X) s - (‖X s - Y s‖ ^ 2 + 4 * r_c ^ 2)⁻¹ • ((2 : ℝ) • (X s - Y s)))

lemma rosenheadKleinMajdaRHS_def (Γ σ r_c : ℝ)
    (X Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    rosenheadKleinMajdaRHS Γ σ r_c X Y s =
      (Γ / (4 * Real.pi)) • vec3Cross e₃
        (σ • deriv (deriv X) s -
          (‖X s - Y s‖ ^ 2 + 4 * r_c ^ 2)⁻¹ • ((2 : ℝ) • (X s - Y s))) := by rfl

/-- Coupled Klein–Majda PDE using the Rosenhead-consistent interaction kernel
`2 (X - Y) / (‖X - Y‖² + 4 r_c²)`. -/
def SatisfiesRosenheadKleinMajdaSystem (Γ σ r_c : ℝ)
    (X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ X s τ) t = rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ Y q t) s ∧
    deriv (fun τ ↦ Y s τ) t =
      -rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ Y q t) (fun q ↦ X q t) s

@[simp]
lemma satisfiesRosenheadKleinMajdaSystem_iff (Γ σ r_c : ℝ)
    (X Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    SatisfiesRosenheadKleinMajdaSystem Γ σ r_c X Y s t ↔
      deriv (fun τ ↦ X s τ) t =
        rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ Y q t) s ∧
      deriv (fun τ ↦ Y s τ) t =
        -rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ Y q t) (fun q ↦ X q t) s := by rfl

/-- Under reflection symmetry `Y = reflectX1 ∘ X` and rescaled time `τ = (Γ / (4π)) σ t` with
`ε = 1 / σ`, `SatisfiesRosenheadKleinMajdaSystem` reduces to `SatisfiesReducedKleinMajda`. -/
theorem satisfiesRosenheadKleinMajdaSystem_iff_reduced {Γ σ r_c : ℝ} {x₁ x₂ : ℝ → ℝ → ℝ}
    {s t : ℝ} (hΓ : Γ ≠ 0) (hσ : σ ≠ 0)
    (hx₁_t : DifferentiableAt ℝ (fun τ ↦ x₁ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₂_t : DifferentiableAt ℝ (fun τ ↦ x₂ s τ) (Γ / (4 * Real.pi) * σ * t))
    (hx₁_s : ContDiff ℝ 2 (fun q ↦ x₁ q (Γ / (4 * Real.pi) * σ * t)))
    (hx₂_s : ContDiff ℝ 2 (fun q ↦ x₂ q (Γ / (4 * Real.pi) * σ * t))) :
    let α := Γ / (4 * Real.pi) * σ
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun q t' ↦ kleinMajdaCurve x₁ x₂ q (α * t')
    SatisfiesRosenheadKleinMajdaSystem Γ σ r_c X (fun q t' ↦ reflectX1 (X q t')) s t ↔
      SatisfiesReducedKleinMajda (1 / σ) r_c x₁ x₂ s (α * t) := by
  intro α X
  have hrefl : -rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ reflectX1 (X q t)) (fun q ↦ X q t) s =
      reflectX1
        (rosenheadKleinMajdaRHS Γ σ r_c (fun q ↦ X q t) (fun q ↦ reflectX1 (X q t)) s) := by
    simpa [kmGenRHS, rosenheadKleinMajdaRHS_def] using
      kmGenRHS_reflectX1 2 4 Γ σ r_c (fun q ↦ X q t) s
  rw [satisfiesRosenheadKleinMajdaSystem_iff, deriv_reflectX1_comp (fun t' ↦ X s t') t,
    hrefl, and_iff_left_of_imp (fun h ↦ congrArg reflectX1 h)]
  have hgen := kmGen_coord_iff (cNum := 2) (cDen := 4) (r_c := r_c) hΓ hσ hx₁_t hx₂_t hx₁_s hx₂_s
  dsimp only [kmGenRHS] at hgen
  rw [rosenheadKleinMajdaRHS_def]
  refine hgen.trans ?_
  rw [satisfiesReducedKleinMajda_iff]
  have hcancel : (1 / σ) * (2 * (2 * x₁ s (α * t)) / (4 * x₁ s (α * t) ^ 2 + 4 * r_c ^ 2)) =
      (1 / σ) * x₁ s (α * t) / (x₁ s (α * t) ^ 2 + r_c ^ 2) := by
    have hnum : 2 * (2 * x₁ s (α * t)) = 4 * x₁ s (α * t) := by ring
    have h4 : 4 * x₁ s (α * t) ^ 2 + 4 * r_c ^ 2 = 4 * (x₁ s (α * t) ^ 2 + r_c ^ 2) := by ring
    rw [hnum, h4, mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)]; ring
  rw [hcancel]

/-- Counterexample on smooth translating straight filaments (`x₁ = 1`, `x₂ = -t / 2`, `r_c = 1`,
`Γ = 4π`, `σ = 1`, `ε = 1`): `SatisfiesReducedKleinMajda` and `SatisfiesRosenheadKleinMajdaSystem`
hold everywhere, whereas `SatisfiesKleinMajdaSystem` fails (`2 / 5 ≠ 1 / 2`). -/
theorem errata_kleinMajda_reduction_counterexample (s t : ℝ) :
    let x₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let x₂ : ℝ → ℝ → ℝ := fun _ τ ↦ -τ / 2
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := kleinMajdaCurve x₁ x₂
    let Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun q τ ↦ reflectX1 (X q τ)
    SatisfiesReducedKleinMajda 1 1 x₁ x₂ s t ∧
      SatisfiesRosenheadKleinMajdaSystem (4 * Real.pi) 1 1 X Y s t ∧
      ¬ SatisfiesKleinMajdaSystem (4 * Real.pi) 1 1 X Y s t := by
  intro x₁ x₂ X Y
  have hscale : 4 * Real.pi / (4 * Real.pi) * (1 : ℝ) = 1 := by field_simp [Real.pi_ne_zero]
  have hx₂_d : HasDerivAt (fun τ : ℝ ↦ -τ / 2) (-1 / 2) t :=
    (((hasDerivAt_id t).neg).div_const (2 : ℝ)).congr_deriv (by ring)
  have hred : SatisfiesReducedKleinMajda 1 1 x₁ x₂ s t := by
    rw [satisfiesReducedKleinMajda_iff, hx₂_d.deriv]; simp [x₁, x₂]; norm_num
  have hros : SatisfiesRosenheadKleinMajdaSystem (4 * Real.pi) 1 1 X Y s t := by
    have hiff := satisfiesRosenheadKleinMajdaSystem_iff_reduced (r_c := 1) (x₁ := x₁) (x₂ := x₂)
      (s := s) (t := t) (mul_ne_zero four_ne_zero Real.pi_ne_zero) one_ne_zero
      (differentiableAt_const 1) (by rw [hscale, one_mul]; exact hx₂_d.differentiableAt)
      contDiff_const contDiff_const
    dsimp only at hiff; simp only [hscale, one_mul, div_one] at hiff
    exact hiff.mpr hred
  refine ⟨hred, hros, fun hkm ↦ ?_⟩
  have hiff := satisfiesKleinMajdaSystem_printed_iff (r_c := 1) (x₁ := x₁) (x₂ := x₂)
    (s := s) (t := t) (mul_ne_zero four_ne_zero Real.pi_ne_zero) one_ne_zero
    (differentiableAt_const 1) (by rw [hscale, one_mul]; exact hx₂_d.differentiableAt)
    contDiff_const contDiff_const
  dsimp only at hiff; simp only [hscale, one_mul, div_one] at hiff
  have h2 := (hiff.mp hkm).2
  rw [hx₂_d.deriv] at h2; simp [x₁] at h2; norm_num at h2

end KleinMajdaReduction

section LongWaveReduction

/-- Long-wave perturbation ansatz `X(s, t) = s e₃ + a X₂(ξ s, τ t)`. -/
noncomputable def longWaveAnsatz (a ξ τ : ℝ)
    (X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  s • e₃ + a • X₂ (ξ * s) (τ * t)

lemma longWaveAnsatz_def (a ξ τ : ℝ)
    (X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    longWaveAnsatz a ξ τ X₂ s t = s • e₃ + a • X₂ (ξ * s) (τ * t) := by rfl

/-- Amplitude-rescaled leading-order PDE residual
`τ ∂_v X₂ - ξ² (e₃ ∧ ∂_{uu} X₂) + (ε x₁^{(2)} / (r_c² + (a x₁^{(2)})²)) e₂`. -/
noncomputable def longWaveLeadingTerm (ε r_c a ξ τ : ℝ)
    (X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  τ • deriv (fun v' ↦ X₂ (ξ * s) v') (τ * t) -
    ξ ^ 2 • vec3Cross e₃ (deriv (deriv (fun u' ↦ X₂ u' (τ * t))) (ξ * s)) +
    (ε * X₂ (ξ * s) (τ * t) 0 / (r_c ^ 2 + (a * X₂ (ξ * s) (τ * t) 0) ^ 2)) • e₂

lemma longWaveLeadingTerm_def (ε r_c a ξ τ : ℝ)
    (X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    longWaveLeadingTerm ε r_c a ξ τ X₂ s t =
      τ • deriv (fun v' ↦ X₂ (ξ * s) v') (τ * t) -
        ξ ^ 2 • vec3Cross e₃ (deriv (deriv (fun u' ↦ X₂ u' (τ * t))) (ξ * s)) +
        (ε * X₂ (ξ * s) (τ * t) 0 / (r_c ^ 2 + (a * X₂ (ξ * s) (τ * t) 0) ^ 2)) • e₂ := by rfl

private lemma longWave_uncancelled_eq {ε r_c a ξ τ : ℝ}
    {X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX₂_e₃ : ∀ u v, X₂ u v 2 = 0)
    (hX₂_s : ContDiff ℝ 2 (fun u ↦ X₂ u (τ * t)))
    (hX₂_t : DifferentiableAt ℝ (fun v ↦ X₂ (ξ * s) v) (τ * t)) :
    let U := X₂ (ξ * s) (τ * t)
    let Uu := deriv (fun u ↦ X₂ u (τ * t)) (ξ * s)
    let Uuu := deriv (deriv (fun u ↦ X₂ u (τ * t))) (ξ * s)
    let N := Real.sqrt (1 + (a * ξ) ^ 2 * ‖Uu‖ ^ 2)
    (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
      antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
      a • longWaveLeadingTerm ε r_c a ξ τ X₂ s t =
      (a * ξ ^ 2 * (1 - (N ^ 3)⁻¹)) • vec3Cross e₃ Uuu -
        (a ^ 2 * ξ ^ 3 / N ^ 3) • vec3Cross Uu Uuu -
        (a * ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2) * (1 - N⁻¹)) • e₂ +
        (a ^ 2 * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)) • vec3Cross Uu e₁ := by
  intro U Uu Uuu N
  have hdt : deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t =
      (a * τ) • deriv (fun v' ↦ X₂ (ξ * s) v') (τ * t) := by
    have hlin : HasDerivAt (fun t' ↦ τ * t') τ t :=
      ((hasDerivAt_id t).const_mul τ).congr_deriv (mul_one τ)
    have hcomp := (hX₂_t.hasDerivAt.scomp t hlin).const_smul a
    exact (((hasDerivAt_const t (s • e₃)).add hcomp).congr_deriv
      (by simp [smul_smul, mul_comm τ])).deriv
  have hd1_all : deriv (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) =
      fun s' ↦ e₃ + (a * ξ) • deriv (fun u ↦ X₂ u (τ * t)) (ξ * s') := by
    ext s' i
    have hlin : HasDerivAt (fun q ↦ ξ * q) ξ s' :=
      ((hasDerivAt_id s').const_mul ξ).congr_deriv (mul_one ξ)
    have hu := hX₂_s.differentiable (by norm_num) (ξ * s')
    have h1 := ((hasDerivAt_id s').smul_const e₃).congr_deriv (one_smul ℝ e₃)
    have h2 : HasDerivAt (fun q ↦ a • X₂ (ξ * q) (τ * t))
        ((a * ξ) • deriv (fun u ↦ X₂ u (τ * t)) (ξ * s')) s' :=
      ((hu.hasDerivAt.scomp s' hlin).const_smul a).congr_deriv (smul_smul a ξ _)
    exact congrFun (congrArg WithLp.ofLp (h1.add h2).deriv) i
  have hd1 : deriv (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s = e₃ + (a * ξ) • Uu := by
    rw [hd1_all]
  have hd2 : deriv (deriv (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t)) s = (a * ξ ^ 2) • Uuu := by
    rw [hd1_all]
    have hlin : HasDerivAt (fun q ↦ ξ * q) ξ s :=
      ((hasDerivAt_id s).const_mul ξ).congr_deriv (mul_one ξ)
    have hu' := ((contDiff_succ_iff_deriv.mp hX₂_s).2.2.differentiable one_ne_zero) (ξ * s)
    have hcomp := (hu'.hasDerivAt.scomp s hlin).const_smul (a * ξ)
    exact (((hasDerivAt_const s e₃).add hcomp).congr_deriv
      (by simp [Uuu, smul_smul, sq, mul_assoc, mul_comm ξ])).deriv
  have hUu2 : Uu 2 = 0 := by
    rw [deriv_vec3_apply (hX₂_s.differentiable (by norm_num) (ξ * s)) 2]
    simp [hX₂_e₃]
  have hnorm : ‖deriv (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s‖ = N := by
    dsimp only [N]
    rw [hd1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3, norm_sq_vec3]
    congr 1; simp [hUu2]; ring
  have hx0 : longWaveAnsatz a ξ τ X₂ s t 0 = a * U 0 := by simp [longWaveAnsatz, U]
  rw [hdt, antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def,
    interactionFactor_def, hx0, hnorm, hd1, hd2, longWaveLeadingTerm_def,
    vec3Cross_add_left, vec3Cross_smul_right, vec3Cross_smul_left, vec3Cross_smul_right,
    vec3Cross_add_left, vec3Cross_e₃_e₁, vec3Cross_smul_left]
  apply vec3_ext <;> simp [U, Uu, Uuu, add_comm (r_c ^ 2), div_eq_mul_inv] <;> ring

/-- Explicit quantitative `O(a ξ)` bound on the amplitude-cancelled long-wave residual for all
`a ≠ 0` and `|a ξ| ≤ 1`. -/
theorem norm_longWave_cancelled_sub_le {ε r_c a ξ τ : ℝ}
    {X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hrc : r_c ≠ 0) (ha : a ≠ 0) (haξ : |a * ξ| ≤ 1)
    (hX₂_e₃ : ∀ u v, X₂ u v 2 = 0)
    (hX₂_s : ContDiff ℝ 2 (fun u ↦ X₂ u (τ * t)))
    (hX₂_t : DifferentiableAt ℝ (fun v ↦ X₂ (ξ * s) v) (τ * t)) :
    let U := X₂ (ξ * s) (τ * t)
    let Uu := deriv (fun u ↦ X₂ u (τ * t)) (ξ * s)
    let Uuu := deriv (deriv (fun u ↦ X₂ u (τ * t))) (ξ * s)
    ‖a⁻¹ • (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
        antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
      longWaveLeadingTerm ε r_c a ξ τ X₂ s t‖ ≤
      (ξ ^ 2 * (2 * ‖Uu‖ ^ 2 * ‖Uuu‖ + ‖Uu‖ * ‖Uuu‖) +
        |ε| * |U 0| / r_c ^ 2 * (‖Uu‖ ^ 2 + ‖Uu‖)) * |a * ξ| := by
  intro U Uu Uuu
  let N := Real.sqrt (1 + (a * ξ) ^ 2 * ‖Uu‖ ^ 2)
  have h1le_sq : 1 ≤ 1 + (a * ξ) ^ 2 * ‖Uu‖ ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hN_ge : 1 ≤ N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1le_sq
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge
  have hN_sq : N ^ 2 = 1 + (a * ξ) ^ 2 * ‖Uu‖ ^ 2 := Real.sq_sqrt (zero_le_one.trans h1le_sq)
  have haξ_sq_le : (a * ξ) ^ 2 ≤ |a * ξ| := by rw [← sq_abs]; nlinarith [abs_nonneg (a * ξ)]
  have hN_inv_nonneg : 0 ≤ 1 - N⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hN_ge)
  have hN_inv_le : 1 - N⁻¹ ≤ |a * ξ| * ‖Uu‖ ^ 2 := by
    have hstep : (1 - N⁻¹) * (N * (N + 1)) = (a * ξ) ^ 2 * ‖Uu‖ ^ 2 := by
      calc (1 - N⁻¹) * (N * (N + 1)) = (N - 1) * (N + 1) := by field_simp [hN_pos.ne']
        _ = (a * ξ) ^ 2 * ‖Uu‖ ^ 2 := by linarith [hN_sq]
    have hle1 : 1 - N⁻¹ ≤ (a * ξ) ^ 2 * ‖Uu‖ ^ 2 := by
      have hp : 1 ≤ N * (N + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp hN_inv_nonneg]
    exact hle1.trans (mul_le_mul_of_nonneg_right haξ_sq_le (sq_nonneg _))
  have hN3_pos : 0 < N ^ 3 := pow_pos hN_pos 3
  have hN3_inv_nonneg : 0 ≤ 1 - (N ^ 3)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hN_ge))
  have hN3_inv_le : 1 - (N ^ 3)⁻¹ ≤ 2 * |a * ξ| * ‖Uu‖ ^ 2 := by
    have hd : 0 ≤ N - 1 := sub_nonneg.mpr hN_ge
    have hpoly : N ^ 3 - 1 ≤ 2 * (N ^ 2 - 1) * N ^ 3 := by
      have hid : 2 * (N ^ 2 - 1) * N ^ 3 - (N ^ 3 - 1) =
          (N - 1) + 11 * (N - 1) ^ 2 + 17 * (N - 1) ^ 3 +
            10 * (N - 1) ^ 4 + 2 * (N - 1) ^ 5 := by ring
      nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, pow_nonneg hd 5]
    have hdiv : 1 - (N ^ 3)⁻¹ ≤ 2 * ((a * ξ) ^ 2 * ‖Uu‖ ^ 2) := by
      have hrew : 1 - (N ^ 3)⁻¹ = (N ^ 3 - 1) / N ^ 3 := by field_simp [hN3_pos.ne']
      have hN2_sub : N ^ 2 - 1 = (a * ξ) ^ 2 * ‖Uu‖ ^ 2 := by linarith [hN_sq]
      rw [hN2_sub] at hpoly
      rw [hrew, div_le_iff₀ hN3_pos]
      exact hpoly
    nlinarith [mul_le_mul_of_nonneg_right haξ_sq_le (sq_nonneg ‖Uu‖)]
  have hdecomp : a⁻¹ • (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
        antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
      longWaveLeadingTerm ε r_c a ξ τ X₂ s t =
      (ξ ^ 2 * (1 - (N ^ 3)⁻¹)) • vec3Cross e₃ Uuu -
        (a * ξ ^ 3 / N ^ 3) • vec3Cross Uu Uuu -
        (ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2) * (1 - N⁻¹)) • e₂ +
        (a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)) • vec3Cross Uu e₁ := by
    have hsmul := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ a⁻¹ • v)
      (longWave_uncancelled_eq (ε := ε) (r_c := r_c) (a := a) hX₂_e₃ hX₂_s hX₂_t)
    dsimp only at hsmul
    rw [smul_sub, inv_smul_smul₀ ha] at hsmul; rw [hsmul]
    apply vec3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      U, Uu, Uuu, N] <;> field_simp [ha, hN_pos.ne']
  rw [hdecomp]
  have hrc_pos : 0 < r_c ^ 2 := sq_pos_of_ne_zero hrc
  have hden_ge : r_c ^ 2 ≤ r_c ^ 2 + (a * U 0) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hfrac_le : |ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2)| ≤ |ε| * |U 0| / r_c ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hrc_pos hden_ge)]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg ε) (abs_nonneg (U 0))) hrc_pos hden_ge
  have ht1 : ‖(ξ ^ 2 * (1 - (N ^ 3)⁻¹)) • vec3Cross e₃ Uuu‖ ≤
      ξ ^ 2 * (2 * ‖Uu‖ ^ 2 * ‖Uuu‖) * |a * ξ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ξ) hN3_inv_nonneg)]
    have hcr : ‖vec3Cross e₃ Uuu‖ ≤ ‖Uuu‖ := by simpa using norm_vec3Cross_le e₃ Uuu
    calc ξ ^ 2 * (1 - (N ^ 3)⁻¹) * ‖vec3Cross e₃ Uuu‖
        ≤ ξ ^ 2 * (2 * |a * ξ| * ‖Uu‖ ^ 2) * ‖Uuu‖ := by gcongr
      _ = ξ ^ 2 * (2 * ‖Uu‖ ^ 2 * ‖Uuu‖) * |a * ξ| := by ring
  have ht2 : ‖(a * ξ ^ 3 / N ^ 3) • vec3Cross Uu Uuu‖ ≤
      ξ ^ 2 * (‖Uu‖ * ‖Uuu‖) * |a * ξ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN3_pos]
    have habs : |a * ξ ^ 3| = |a * ξ| * ξ ^ 2 := by
      calc |a * ξ ^ 3| = |(a * ξ) * ξ ^ 2| := by ring_nf
        _ = |a * ξ| * ξ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    have hnum : |a * ξ ^ 3| / N ^ 3 ≤ |a * ξ| * ξ ^ 2 := by
      rw [habs]; exact div_le_self (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (one_le_pow₀ hN_ge)
    calc |a * ξ ^ 3| / N ^ 3 * ‖vec3Cross Uu Uuu‖
        ≤ (|a * ξ| * ξ ^ 2) * (‖Uu‖ * ‖Uuu‖) :=
          mul_le_mul hnum (norm_vec3Cross_le Uu Uuu) (norm_nonneg _) (by positivity)
      _ = ξ ^ 2 * (‖Uu‖ * ‖Uuu‖) * |a * ξ| := by ring
  have ht3 : ‖(ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2) * (1 - N⁻¹)) • e₂‖ ≤
      (|ε| * |U 0| / r_c ^ 2 * ‖Uu‖ ^ 2) * |a * ξ| := by
    rw [norm_smul, norm_e₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hN_inv_nonneg]
    calc |ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2)| * (1 - N⁻¹)
        ≤ (|ε| * |U 0| / r_c ^ 2) * (|a * ξ| * ‖Uu‖ ^ 2) :=
          mul_le_mul hfrac_le hN_inv_le hN_inv_nonneg (by positivity)
      _ = (|ε| * |U 0| / r_c ^ 2 * ‖Uu‖ ^ 2) * |a * ξ| := by ring
  have ht4 : ‖(a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)) • vec3Cross Uu e₁‖ ≤
      (|ε| * |U 0| / r_c ^ 2 * ‖Uu‖) * |a * ξ| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcr : ‖vec3Cross Uu e₁‖ ≤ ‖Uu‖ := by simpa using norm_vec3Cross_le Uu e₁
    have hrew : a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N) =
        (a * ξ) * (ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2)) / N := by rw [← div_div]; ring
    have hsc : |a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)| ≤
        |a * ξ| * (|ε| * |U 0| / r_c ^ 2) := by
      rw [hrew, abs_div, abs_mul, abs_of_pos hN_pos]
      exact (div_le_self (by positivity) hN_ge).trans
        (mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _))
    calc |a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)| * ‖vec3Cross Uu e₁‖
        ≤ (|a * ξ| * (|ε| * |U 0| / r_c ^ 2)) * ‖Uu‖ :=
          mul_le_mul hsc hcr (norm_nonneg _) (by positivity)
      _ = (|ε| * |U 0| / r_c ^ 2 * ‖Uu‖) * |a * ξ| := by ring
  have htri : ∀ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 3),
      ‖v₁ - v₂ - v₃ + v₄‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ := fun v₁ v₂ v₃ v₄ ↦ by
    have h1 := norm_add_le (v₁ - v₂ - v₃) v₄
    have h2 := norm_sub_le (v₁ - v₂) v₃
    have h3 := norm_sub_le v₁ v₂
    linarith
  linarith [htri ((ξ ^ 2 * (1 - (N ^ 3)⁻¹)) • vec3Cross e₃ Uuu)
    ((a * ξ ^ 3 / N ^ 3) • vec3Cross Uu Uuu)
    ((ε * U 0 / (r_c ^ 2 + (a * U 0) ^ 2) * (1 - N⁻¹)) • e₂)
    ((a * ξ * ε * U 0 / ((r_c ^ 2 + (a * U 0) ^ 2) * N)) • vec3Cross Uu e₁)]

/-- Asymptotic `O(a ξ)` reduction for the amplitude-cancelled long-wave PDE residual as `a → 0`
(`a ≠ 0`). -/
theorem longWave_cancelled_isBigO {ε r_c ξ τ : ℝ}
    {X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hrc : r_c ≠ 0) (hX₂_e₃ : ∀ u v, X₂ u v 2 = 0)
    (hX₂_s : ContDiff ℝ 2 (fun u ↦ X₂ u (τ * t)))
    (hX₂_t : DifferentiableAt ℝ (fun v ↦ X₂ (ξ * s) v) (τ * t)) :
    (fun a ↦
      a⁻¹ • (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
        antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
      longWaveLeadingTerm ε r_c a ξ τ X₂ s t) =O[nhdsWithin 0 {0}ᶜ] (fun a ↦ a * ξ) := by
  let U := X₂ (ξ * s) (τ * t)
  let Uu := deriv (fun u ↦ X₂ u (τ * t)) (ξ * s)
  let Uuu := deriv (deriv (fun u ↦ X₂ u (τ * t))) (ξ * s)
  let C := ξ ^ 2 * (2 * ‖Uu‖ ^ 2 * ‖Uuu‖ + ‖Uu‖ * ‖Uuu‖) +
    |ε| * |U 0| / r_c ^ 2 * (‖Uu‖ ^ 2 + ‖Uu‖)
  have h_small : ∀ᶠ a : ℝ in nhds (0 : ℝ), |a * ξ| ≤ 1 := by
    have hcont : Continuous (fun a : ℝ ↦ |a * ξ|) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simp : |(0 : ℝ) * ξ| < 1))
  refine IsBigO.of_bound C ?_
  filter_upwards [nhdsWithin_le_nhds h_small, self_mem_nhdsWithin] with a haξ ha0
  simpa [C, U, Uu, Uuu, Real.norm_eq_abs] using
    norm_longWave_cancelled_sub_le hrc ha0 haξ hX₂_e₃ hX₂_s hX₂_t

/-- Asymptotic `O(a² ξ)` bound on the full neighborhood `nhds 0` (including `a = 0`) after
multiplying the amplitude-cancelled long-wave equation by `a`. -/
theorem longWave_uncancelled_isBigO {ε r_c ξ τ : ℝ}
    {X₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hrc : r_c ≠ 0) (hX₂_e₃ : ∀ u v, X₂ u v 2 = 0)
    (hX₂_s : ContDiff ℝ 2 (fun u ↦ X₂ u (τ * t)))
    (hX₂_t : DifferentiableAt ℝ (fun v ↦ X₂ (ξ * s) v) (τ * t)) :
    (fun a ↦
      (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
        antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
      a • longWaveLeadingTerm ε r_c a ξ τ X₂ s t) =O[nhds 0] (fun a ↦ a ^ 2 * ξ) := by
  let U := X₂ (ξ * s) (τ * t)
  let Uu := deriv (fun u ↦ X₂ u (τ * t)) (ξ * s)
  let Uuu := deriv (deriv (fun u ↦ X₂ u (τ * t))) (ξ * s)
  let C := ξ ^ 2 * (2 * ‖Uu‖ ^ 2 * ‖Uuu‖ + ‖Uu‖ * ‖Uuu‖) +
    |ε| * |U 0| / r_c ^ 2 * (‖Uu‖ ^ 2 + ‖Uu‖)
  have h_small : ∀ᶠ a : ℝ in nhds (0 : ℝ), |a * ξ| ≤ 1 := by
    have hcont : Continuous (fun a : ℝ ↦ |a * ξ|) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simp : |(0 : ℝ) * ξ| < 1))
  refine IsBigO.of_bound C ?_
  filter_upwards [h_small] with a haξ
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := longWave_uncancelled_eq (ε := ε) (r_c := r_c) (a := 0) (ξ := ξ)
      hX₂_e₃ hX₂_s hX₂_t
    dsimp only at h0; rw [h0]; simp
  · have hmul : (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
          antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
        a • longWaveLeadingTerm ε r_c a ξ τ X₂ s t =
        a • (a⁻¹ • (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
          antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
          longWaveLeadingTerm ε r_c a ξ τ X₂ s t) := by rw [smul_sub, smul_inv_smul₀ ha0]
    rw [hmul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hle := norm_longWave_cancelled_sub_le (ε := ε) hrc ha0 haξ hX₂_e₃ hX₂_s hX₂_t
    dsimp only at hle
    calc |a| * ‖a⁻¹ • (deriv (fun t' ↦ longWaveAnsatz a ξ τ X₂ s t') t -
            antiparallelFilamentRHS ε r_c (fun s' ↦ longWaveAnsatz a ξ τ X₂ s' t) s) -
          longWaveLeadingTerm ε r_c a ξ τ X₂ s t‖
        ≤ |a| * (C * |a * ξ|) := mul_le_mul_of_nonneg_left hle (abs_nonneg a)
      _ = C * |a ^ 2 * ξ| := by rw [abs_mul, abs_mul, abs_pow]; ring

/-- Equivalence of the leading-order long-wave vector PDE
`X_t = e₃ ∧ X_{ss} - (ε x₁ / (r_c² + x₁²)) e₂` with `SatisfiesReducedKleinMajda`. -/
theorem longWaveVectorPDE_iff_reducedKleinMajda {ε r_c : ℝ} {x₁ x₂ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hx₁_t : DifferentiableAt ℝ (fun τ ↦ x₁ s τ) t)
    (hx₂_t : DifferentiableAt ℝ (fun τ ↦ x₂ s τ) t)
    (hx₁_s : ContDiff ℝ 2 (fun q ↦ x₁ q t))
    (hx₂_s : ContDiff ℝ 2 (fun q ↦ x₂ q t)) :
    let X := kleinMajdaCurve x₁ x₂
    deriv (fun τ ↦ X s τ) t =
      vec3Cross e₃ (deriv (deriv (fun q ↦ X q t)) s) -
        (ε * x₁ s t / (r_c ^ 2 + x₁ s t ^ 2)) • e₂ ↔
      SatisfiesReducedKleinMajda ε r_c x₁ x₂ s t := by
  intro X
  have hdt : deriv (fun τ ↦ X s τ) t =
      vec3Mk (deriv (fun τ ↦ x₁ s τ) t) (deriv (fun τ ↦ x₂ s τ) t) 0 :=
    (hasDerivAt_vec3Mk hx₁_t.hasDerivAt hx₂_t.hasDerivAt (hasDerivAt_const t s)).deriv
  rw [hdt, deriv_two_kleinMajdaCurve (s := s) hx₁_s hx₂_s, satisfiesReducedKleinMajda_iff]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec3Cross_apply_zero, vec3Cross_apply_one, e₃_apply_zero, e₃_apply_one, e₃_apply_two,
      e₂_apply_zero, e₂_apply_one] at h0 h1
    exact ⟨by linarith, by rw [add_comm (x₁ s t ^ 2)]; linarith⟩
  · rintro ⟨h0, h1⟩
    apply vec3_ext
    · simp [h0]
    · simp [h1, add_comm (r_c ^ 2)]
    · simp

end LongWaveReduction

section CrowInstability

/-- Translating velocity `v = -ε b / (b² + r_c²)` of an unperturbed antiparallel pair of straight
vortex lines (`\label{eq:velocity}`, `analysis.tex` line 62). -/
noncomputable def crowTranslatingVelocity (ε r_c b : ℝ) : ℝ :=
  -ε * b / (b ^ 2 + r_c ^ 2)

lemma crowTranslatingVelocity_def (ε r_c b : ℝ) :
    crowTranslatingVelocity ε r_c b = -ε * b / (b ^ 2 + r_c ^ 2) := by rfl

/-- Unperturbed translating straight filament `X(s, t) = b e₁ + v t e₂ + s e₃` (`analysis.tex`,
lines 55–63). -/
noncomputable def translatingStraightVortex (ε r_c b s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  b • e₁ + (crowTranslatingVelocity ε r_c b * t) • e₂ + s • e₃

lemma translatingStraightVortex_def (ε r_c b s t : ℝ) :
    translatingStraightVortex ε r_c b s t =
      b • e₁ + (crowTranslatingVelocity ε r_c b * t) • e₂ + s • e₃ := by rfl

/-- The translating straight filament pair solves `SatisfiesAntiparallelVortexPDE` identically for
all `(s, t)`. -/
theorem satisfiesAntiparallelVortexPDE_translatingStraightVortex (ε r_c b s t : ℝ) :
    SatisfiesAntiparallelVortexPDE ε r_c (translatingStraightVortex ε r_c b) s t := by
  rw [satisfiesAntiparallelVortexPDE_iff]
  have hdt : deriv (fun τ ↦ translatingStraightVortex ε r_c b s τ) t =
      crowTranslatingVelocity ε r_c b • e₂ := by
    have hlin := ((hasDerivAt_id t).const_mul (crowTranslatingVelocity ε r_c b)).congr_deriv
      (mul_one _)
    exact ((((hasDerivAt_const t (b • e₁)).add (hlin.smul_const e₂)).add
      (hasDerivAt_const t (s • e₃))).congr_deriv (by simp)).deriv
  have hd1_all : deriv (fun q ↦ translatingStraightVortex ε r_c b q t) = fun _ ↦ e₃ := by
    ext q i
    have hq := (hasDerivAt_const q (b • e₁ + (crowTranslatingVelocity ε r_c b * t) • e₂)).add
      ((hasDerivAt_id q).smul_const e₃)
    simpa [translatingStraightVortex] using congrFun (congrArg WithLp.ofLp hq.deriv) i
  have hd1 : deriv (fun q ↦ translatingStraightVortex ε r_c b q t) s = e₃ := by rw [hd1_all]
  have hd2 : deriv (deriv (fun q ↦ translatingStraightVortex ε r_c b q t)) s = 0 := by
    rw [hd1_all, deriv_const]
  rw [hdt, antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def, hd1, hd2]
  apply vec3_ext <;>
    simp [translatingStraightVortex, crowTranslatingVelocity, interactionFactor_def, neg_div]

/-- Sinusoidally perturbed translating vortex filament (`\label{eq:perturbed_line}`,
`analysis.tex` lines 55–57). -/
noncomputable def crowPerturbedVortex (ε r_c b μ ω α β γ δ s t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  translatingStraightVortex ε r_c b s t +
    (δ * Real.exp (μ * t)) •
      vec3Mk (α * Real.cos (ω * s)) (β * Real.cos (ω * s)) (γ * Real.sin (ω * s))

lemma crowPerturbedVortex_def (ε r_c b μ ω α β γ δ s t : ℝ) :
    crowPerturbedVortex ε r_c b μ ω α β γ δ s t =
      translatingStraightVortex ε r_c b s t +
        (δ * Real.exp (μ * t)) •
          vec3Mk (α * Real.cos (ω * s)) (β * Real.cos (ω * s)) (γ * Real.sin (ω * s)) := by rfl

/-- Repaired `3 × 3` Crow stability matrix retaining the chain-rule factor `ω` in entry `(2, 1)`. -/
noncomputable def crowMatrix (ε r_c b ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => ω ^ 2
    | 1, 0 => -ω ^ 2 - ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2
    | 2, 1 => -ε * b * ω / (b ^ 2 + r_c ^ 2)
    | _, _ => 0

lemma crowMatrix_def (ε r_c b ω : ℝ) :
    crowMatrix ε r_c b ω =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => ω ^ 2
        | 1, 0 => -ω ^ 2 - ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2
        | 2, 1 => -ε * b * ω / (b ^ 2 + r_c ^ 2)
        | _, _ => 0 := by rfl

/-- Printed `3 × 3` Crow stability matrix (`\label{eq:eigen_value_problem}`, `analysis.tex`
lines 84–88), omitting the factor `ω` in entry `(2, 1)`. -/
noncomputable def printedCrowMatrix (ε r_c b ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => ω ^ 2
    | 1, 0 => -ω ^ 2 - ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2
    | 2, 1 => -ε * b / (b ^ 2 + r_c ^ 2)
    | _, _ => 0

lemma printedCrowMatrix_def (ε r_c b ω : ℝ) :
    printedCrowMatrix ε r_c b ω =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => ω ^ 2
        | 1, 0 => -ω ^ 2 - ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2
        | 2, 1 => -ε * b / (b ^ 2 + r_c ^ 2)
        | _, _ => 0 := by rfl

/-- Spatial mode residual corresponding to `(μ I - crowMatrix ε r_c b ω) (α, β, γ)ᵀ` on the
`(cos(ω s), cos(ω s), sin(ω s))` Fourier basis (`analysis.tex`, lines 73–80). -/
noncomputable def crowLinearResidual (ε r_c b μ ω α β γ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let coeff := μ • ![α, β, γ] - (crowMatrix ε r_c b ω).mulVec ![α, β, γ]
  vec3Mk (coeff 0 * Real.cos (ω * s)) (coeff 1 * Real.cos (ω * s)) (coeff 2 * Real.sin (ω * s))

lemma crowLinearResidual_def (ε r_c b μ ω α β γ s : ℝ) :
    crowLinearResidual ε r_c b μ ω α β γ s =
      let coeff := μ • ![α, β, γ] - (crowMatrix ε r_c b ω).mulVec ![α, β, γ]
      vec3Mk (coeff 0 * Real.cos (ω * s))
        (coeff 1 * Real.cos (ω * s)) (coeff 2 * Real.sin (ω * s)) := by rfl

private lemma crowLinearResidual_apply_zero (ε r_c b μ ω α β γ s : ℝ) :
    crowLinearResidual ε r_c b μ ω α β γ s 0 = (μ * α - ω ^ 2 * β) * Real.cos (ω * s) := by
  dsimp only [crowLinearResidual]; rw [vec3Mk_apply_zero]; congr 1
  simp [crowMatrix, Matrix.vecHead, Matrix.vecTail]; ring

private lemma crowLinearResidual_apply_one (ε r_c b μ ω α β γ s : ℝ) :
    crowLinearResidual ε r_c b μ ω α β γ s 1 =
      (μ * β - (-ω ^ 2 - ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2) * α) *
        Real.cos (ω * s) := by
  dsimp only [crowLinearResidual]; rw [vec3Mk_apply_one]; congr 1
  simp [crowMatrix, Matrix.vecHead, Matrix.vecTail]; ring

private lemma crowLinearResidual_apply_two (ε r_c b μ ω α β γ s : ℝ) :
    crowLinearResidual ε r_c b μ ω α β γ s 2 =
      (μ * γ - (-ε * b * ω / (b ^ 2 + r_c ^ 2)) * β) * Real.sin (ω * s) := by
  dsimp only [crowLinearResidual]; rw [vec3Mk_apply_two]; congr 1
  simp [crowMatrix, Matrix.vecHead, Matrix.vecTail]; ring

private lemma crowPerturbed_deriv_s (ε r_c b μ ω α β γ δ s t : ℝ) :
    deriv (fun q ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ q t) s =
      e₃ + (δ * Real.exp (μ * t)) •
        vec3Mk (-α * ω * Real.sin (ω * s))
          (-β * ω * Real.sin (ω * s)) (γ * ω * Real.cos (ω * s)) := by
  have hlin : HasDerivAt (fun q ↦ ω * q) ω s :=
    ((hasDerivAt_id s).const_mul ω).congr_deriv (mul_one ω)
  have hc : HasDerivAt (fun q ↦ Real.cos (ω * q)) (-ω * Real.sin (ω * s)) s :=
    ((Real.hasDerivAt_cos (ω * s)).scomp s hlin).congr_deriv (by ring)
  have hs : HasDerivAt (fun q ↦ Real.sin (ω * q)) (ω * Real.cos (ω * s)) s :=
    ((Real.hasDerivAt_sin (ω * s)).scomp s hlin).congr_deriv (by ring)
  have hca : HasDerivAt (fun q ↦ α * Real.cos (ω * q)) (-α * ω * Real.sin (ω * s)) s :=
    (hc.const_mul α).congr_deriv (by ring)
  have hcb : HasDerivAt (fun q ↦ β * Real.cos (ω * q)) (-β * ω * Real.sin (ω * s)) s :=
    (hc.const_mul β).congr_deriv (by ring)
  have hsg : HasDerivAt (fun q ↦ γ * Real.sin (ω * q)) (γ * ω * Real.cos (ω * s)) s :=
    (hs.const_mul γ).congr_deriv (by ring)
  have hp := hasDerivAt_vec3Mk hca hcb hsg
  have hbase : HasDerivAt (fun q ↦ translatingStraightVortex ε r_c b q t) e₃ s :=
    ((hasDerivAt_const s (b • e₁ + (crowTranslatingVelocity ε r_c b * t) • e₂)).add
      ((hasDerivAt_id s).smul_const e₃)).congr_deriv (by simp)
  exact (hbase.add (hp.const_smul (δ * Real.exp (μ * t)))).deriv

private lemma crowPerturbed_deriv_ss (ε r_c b μ ω α β γ δ s t : ℝ) :
    deriv (deriv (fun q ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ q t)) s =
      (δ * Real.exp (μ * t)) •
        vec3Mk (-α * ω ^ 2 * Real.cos (ω * s))
          (-β * ω ^ 2 * Real.cos (ω * s)) (-γ * ω ^ 2 * Real.sin (ω * s)) := by
  rw [funext fun q ↦ crowPerturbed_deriv_s ε r_c b μ ω α β γ δ q t]
  have hlin : HasDerivAt (fun q ↦ ω * q) ω s :=
    ((hasDerivAt_id s).const_mul ω).congr_deriv (mul_one ω)
  have hc : HasDerivAt (fun q ↦ Real.cos (ω * q)) (-ω * Real.sin (ω * s)) s :=
    ((Real.hasDerivAt_cos (ω * s)).scomp s hlin).congr_deriv (by ring)
  have hs : HasDerivAt (fun q ↦ Real.sin (ω * q)) (ω * Real.cos (ω * s)) s :=
    ((Real.hasDerivAt_sin (ω * s)).scomp s hlin).congr_deriv (by ring)
  have hsa : HasDerivAt (fun q ↦ -α * ω * Real.sin (ω * q)) (-α * ω ^ 2 * Real.cos (ω * s)) s :=
    (hs.const_mul (-α * ω)).congr_deriv (by ring)
  have hsb : HasDerivAt (fun q ↦ -β * ω * Real.sin (ω * q)) (-β * ω ^ 2 * Real.cos (ω * s)) s :=
    (hs.const_mul (-β * ω)).congr_deriv (by ring)
  have hcg : HasDerivAt (fun q ↦ γ * ω * Real.cos (ω * q)) (-γ * ω ^ 2 * Real.sin (ω * s)) s :=
    (hc.const_mul (γ * ω)).congr_deriv (by ring)
  have hp := hasDerivAt_vec3Mk hsa hsb hcg
  have htot : HasDerivAt
      (fun q ↦ e₃ + (δ * Real.exp (μ * t)) •
        vec3Mk (-α * ω * Real.sin (ω * q))
          (-β * ω * Real.sin (ω * q)) (γ * ω * Real.cos (ω * q)))
      ((δ * Real.exp (μ * t)) •
        vec3Mk (-α * ω ^ 2 * Real.cos (ω * s))
          (-β * ω ^ 2 * Real.cos (ω * s)) (-γ * ω ^ 2 * Real.sin (ω * s))) s :=
    ((hasDerivAt_const s e₃).add (hp.const_smul (δ * Real.exp (μ * t)))).congr_deriv (by simp)
  exact htot.deriv

private lemma isBigO_sq_of_continuousAt_zero {H : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContinuousAt H 0) :
    (fun δ ↦ δ ^ 2 • H δ) =O[nhds 0] (fun δ ↦ δ ^ 2) := by
  have hmem : ∀ᶠ δ in nhds (0 : ℝ), ‖H δ‖ ≤ ‖H 0‖ + 1 :=
    hH.norm.preimage_mem_nhds (Iic_mem_nhds (lt_add_one ‖H 0‖))
  refine IsBigO.of_bound (‖H 0‖ + 1) ?_
  filter_upwards [hmem] with δ hδ
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)

/-- Exact `O(δ²)` linearization of the antiparallel vortex PDE around `translatingStraightVortex`,
yielding the repaired Crow operator `crowMatrix` (`analysis.tex`, lines 70–91). -/
theorem crowPerturbedVortex_pde_isBigO_sq {ε r_c b μ ω α β γ s t : ℝ}
    (hbrc : b ^ 2 + r_c ^ 2 ≠ 0) :
    (fun δ ↦
      (deriv (fun τ ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ s τ) t -
        antiparallelFilamentRHS ε r_c
          (fun q ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ q t) s) -
      (δ * Real.exp (μ * t)) • crowLinearResidual ε r_c b μ ω α β γ s) =O[nhds 0]
      (fun δ ↦ δ ^ 2) := by
  let E := Real.exp (μ * t)
  let A := E * α * Real.cos (ω * s)
  let B := E * γ * ω * Real.cos (ω * s)
  let K := (α ^ 2 + β ^ 2) * (E * ω * Real.sin (ω * s)) ^ 2
  let P := vec3Mk (α * Real.cos (ω * s)) (β * Real.cos (ω * s)) (γ * Real.sin (ω * s))
  let P' := vec3Mk (-α * ω * Real.sin (ω * s))
    (-β * ω * Real.sin (ω * s)) (γ * ω * Real.cos (ω * s))
  let P'' := vec3Mk (-α * ω ^ 2 * Real.cos (ω * s))
    (-β * ω ^ 2 * Real.cos (ω * s)) (-γ * ω ^ 2 * Real.sin (ω * s))
  let N : ℝ → ℝ := fun δ ↦ Real.sqrt (K * δ ^ 2 + (1 + δ * B) ^ 2)
  have hdt : ∀ δ, deriv (fun τ ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ s τ) t =
      crowTranslatingVelocity ε r_c b • e₂ + (δ * E * μ) • P := by
    intro δ
    have hlin1 : HasDerivAt (fun τ ↦ crowTranslatingVelocity ε r_c b * τ)
        (crowTranslatingVelocity ε r_c b) t :=
      ((hasDerivAt_id t).const_mul (crowTranslatingVelocity ε r_c b)).congr_deriv (mul_one _)
    have hbase : HasDerivAt (fun τ ↦ translatingStraightVortex ε r_c b s τ)
        (crowTranslatingVelocity ε r_c b • e₂) t :=
      (((hasDerivAt_const t (b • e₁)).add (hlin1.smul_const e₂)).add
        (hasDerivAt_const t (s • e₃))).congr_deriv (by simp)
    have hlin2 : HasDerivAt (fun τ ↦ μ * τ) μ t :=
      ((hasDerivAt_id t).const_mul μ).congr_deriv (mul_one _)
    have hexp : HasDerivAt (fun τ ↦ δ * Real.exp (μ * τ)) (δ * E * μ) t :=
      (((Real.hasDerivAt_exp (μ * t)).scomp t hlin2).const_mul δ).congr_deriv (by dsimp [E]; ring)
    exact (hbase.add (hexp.smul_const P)).deriv
  have hnormT : ∀ δ, ‖e₃ + (δ * E) • P'‖ = N δ := by
    intro δ
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]
    congr 1; simp [K, B, P']; ring
  let q1 : ℝ → ℝ := fun δ ↦
    -(2 * B + δ * (K + B ^ 2)) * (1 + N δ + N δ ^ 2) / (N δ ^ 3 * (1 + N δ))
  let q2 : ℝ → ℝ := fun δ ↦
    (ε * (r_c ^ 2 - b ^ 2 - δ * A * b) / (((b + δ * A) ^ 2 + r_c ^ 2) * (b ^ 2 + r_c ^ 2))) * A
  let q3 : ℝ → ℝ := fun δ ↦
    -(2 * B + δ * (K + B ^ 2)) / (N δ * (1 + N δ))
  let q4 : ℝ → ℝ := fun δ ↦
    A ^ 2 * (ε * b * (b ^ 2 - 3 * r_c ^ 2) + δ * A * ε * (b ^ 2 - r_c ^ 2)) /
      (((b + δ * A) ^ 2 + r_c ^ 2) * (b ^ 2 + r_c ^ 2) ^ 2)
  let q5 : ℝ → ℝ := fun δ ↦
    -K / (N δ * (1 + δ * B + N δ))
  let H : ℝ → EuclideanSpace ℝ (Fin 3) := fun δ ↦
    -(E * q1 δ) • vec3Cross e₃ P'' -
      (E ^ 2 / N δ ^ 3) • vec3Cross P' P'' +
      (interactionFactor ε r_c (b + δ * A) * q5 δ + q4 δ) • e₂ +
      ((q2 δ / N δ + interactionFactor ε r_c b * q3 δ) * (E * β * ω * Real.sin (ω * s))) • e₃
  have hN0 : N 0 = 1 := by simp [N]
  have hN_cont : Continuous N := by fun_prop
  have hH_cont : ContinuousAt H 0 := by
    have hN0_ne : N 0 ≠ 0 := by rw [hN0]; exact one_ne_zero
    have hN3_ne : N 0 ^ 3 ≠ 0 := pow_ne_zero 3 hN0_ne
    have h1N_ne : 1 + N 0 ≠ 0 := by rw [hN0]; norm_num
    have h1BN_ne : 1 + (0 : ℝ) * B + N 0 ≠ 0 := by rw [hN0]; norm_num
    have hbA_ne : (b + (0 : ℝ) * A) ^ 2 + r_c ^ 2 ≠ 0 := by simpa using hbrc
    have hq1 : ContinuousAt q1 0 := by
      dsimp only [q1]
      exact (Continuous.continuousAt (by fun_prop)).div
        (Continuous.continuousAt (by fun_prop)) (mul_ne_zero hN3_ne h1N_ne)
    have hq2 : ContinuousAt q2 0 := by
      dsimp only [q2]
      have hnum : Continuous fun δ : ℝ ↦ ε * (r_c ^ 2 - b ^ 2 - δ * A * b) := by fun_prop
      have hden : Continuous fun δ : ℝ ↦ ((b + δ * A) ^ 2 + r_c ^ 2) * (b ^ 2 + r_c ^ 2) := by
        fun_prop
      exact (hnum.continuousAt.div hden.continuousAt (mul_ne_zero hbA_ne hbrc)).mul
        continuousAt_const
    have hq3 : ContinuousAt q3 0 := by
      dsimp only [q3]
      exact (Continuous.continuousAt (by fun_prop)).div
        (Continuous.continuousAt (by fun_prop)) (mul_ne_zero hN0_ne h1N_ne)
    have hq4 : ContinuousAt q4 0 := by
      dsimp only [q4]
      exact (Continuous.continuousAt (by fun_prop)).div
        (Continuous.continuousAt (by fun_prop)) (mul_ne_zero hbA_ne (pow_ne_zero 2 hbrc))
    have hq5 : ContinuousAt q5 0 := by
      dsimp only [q5]
      exact continuousAt_const.div
        (Continuous.continuousAt (by fun_prop)) (mul_ne_zero hN0_ne h1BN_ne)
    have hif : ContinuousAt (fun δ ↦ interactionFactor ε r_c (b + δ * A)) 0 := by
      have heq : (fun δ : ℝ ↦ interactionFactor ε r_c (b + δ * A)) =
          fun δ : ℝ ↦ ε * (b + δ * A) / ((b + δ * A) ^ 2 + r_c ^ 2) :=
        funext fun δ ↦ interactionFactor_def ε r_c (b + δ * A)
      rw [heq]
      exact (Continuous.continuousAt (by fun_prop : Continuous fun δ : ℝ ↦ ε * (b + δ * A))).div
        (Continuous.continuousAt (by fun_prop : Continuous fun δ : ℝ ↦ (b + δ * A) ^ 2 + r_c ^ 2))
        hbA_ne
    have hlia2 : ContinuousAt (fun δ ↦ E ^ 2 / N δ ^ 3) 0 :=
      continuousAt_const.div (hN_cont.pow 3).continuousAt hN3_ne
    dsimp only [H]
    exact (((((continuousAt_const.mul hq1).neg.smul continuousAt_const).sub
      (hlia2.smul continuousAt_const)).add
      (((hif.mul hq5).add hq4).smul continuousAt_const)).add
      ((((hq2.div hN_cont.continuousAt hN0_ne).add
        (continuousAt_const.mul hq3)).mul continuousAt_const).smul continuousAt_const))
  have hev : (fun δ ↦
      (deriv (fun τ ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ s τ) t -
        antiparallelFilamentRHS ε r_c
          (fun q ↦ crowPerturbedVortex ε r_c b μ ω α β γ δ q t) s) -
      (δ * E) • crowLinearResidual ε r_c b μ ω α β γ s) =ᶠ[nhds 0]
      fun δ ↦ δ ^ 2 • H δ := by
    have hopen : ∀ᶠ δ : ℝ in nhds (0 : ℝ),
        0 < 1 + δ * B ∧ (b + δ * A) ^ 2 + r_c ^ 2 ≠ 0 := by
      have h1 : ∀ᶠ δ : ℝ in nhds (0 : ℝ), 0 < 1 + δ * B := by
        have hcont : Continuous fun δ : ℝ ↦ 1 + δ * B := by fun_prop
        exact hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simp : (0 : ℝ) < 1 + 0 * B))
      have h2 : ∀ᶠ δ : ℝ in nhds (0 : ℝ), (b + δ * A) ^ 2 + r_c ^ 2 ≠ 0 :=
        (by fun_prop : Continuous fun δ : ℝ ↦ (b + δ * A) ^ 2 + r_c ^ 2).continuousAt.eventually_ne
          (by simpa using hbrc)
      exact h1.and h2
    filter_upwards [hopen] with δ ⟨h1B_pos, hden_ne⟩
    have hN_pos : 0 < N δ := Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (by dsimp [K]; positivity) (sq_pos_of_pos h1B_pos))
    have hN_sq : N δ ^ 2 = K * δ ^ 2 + (1 + δ * B) ^ 2 :=
      Real.sq_sqrt (by dsimp [K]; positivity)
    have hN_sq' : 1 - N δ ^ 2 = -(δ * (2 * B + δ * (K + B ^ 2))) := by linarith [hN_sq]
    have hid_q1 : (N δ ^ 3)⁻¹ - 1 = δ * q1 δ := by
      dsimp only [q1]
      have h1N : 1 + N δ ≠ 0 := by linarith
      have hN3 : N δ ^ 3 ≠ 0 := pow_ne_zero 3 hN_pos.ne'
      calc (N δ ^ 3)⁻¹ - 1
          = (1 - N δ ^ 2) * (1 + N δ + N δ ^ 2) / (N δ ^ 3 * (1 + N δ)) := by
            field_simp [hN3, h1N]; ring
        _ = δ * (-(2 * B + δ * (K + B ^ 2)) * (1 + N δ + N δ ^ 2) /
              (N δ ^ 3 * (1 + N δ))) := by rw [hN_sq']; ring
    have hid_q3 : (N δ)⁻¹ - 1 = δ * q3 δ := by
      dsimp only [q3]
      have h1N : 1 + N δ ≠ 0 := by linarith
      calc (N δ)⁻¹ - 1 = (1 - N δ ^ 2) / (N δ * (1 + N δ)) := by
            field_simp [hN_pos.ne', h1N]; ring
        _ = δ * (-(2 * B + δ * (K + B ^ 2)) / (N δ * (1 + N δ))) := by rw [hN_sq']; ring
    have hid_q2 : interactionFactor ε r_c (b + δ * A) - interactionFactor ε r_c b = δ * q2 δ := by
      dsimp only [q2]
      rw [interactionFactor_def, interactionFactor_def]
      field_simp [hden_ne, hbrc]; ring
    have hid_q4 : interactionFactor ε r_c (b + δ * A) - interactionFactor ε r_c b -
        δ * A * (ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2) = δ ^ 2 * q4 δ := by
      dsimp only [q4]
      rw [interactionFactor_def, interactionFactor_def]
      field_simp [hden_ne, hbrc]; ring
    have hid_q5 : (1 + δ * B) / N δ - 1 = δ ^ 2 * q5 δ := by
      dsimp only [q5]
      have h1BN : 1 + δ * B + N δ ≠ 0 := by linarith
      have hdiff : (1 + δ * B) ^ 2 - N δ ^ 2 = -K * δ ^ 2 := by linarith [hN_sq]
      calc (1 + δ * B) / N δ - 1
          = ((1 + δ * B) ^ 2 - N δ ^ 2) / (N δ * (1 + δ * B + N δ)) := by
            field_simp [hN_pos.ne', h1BN]; ring
        _ = δ ^ 2 * (-K / (N δ * (1 + δ * B + N δ))) := by rw [hdiff]; ring
    have hid_int2 : interactionFactor ε r_c (b + δ * A) / N δ - interactionFactor ε r_c b =
        δ * (q2 δ / N δ + interactionFactor ε r_c b * q3 δ) := by
      have hsplit : interactionFactor ε r_c (b + δ * A) / N δ - interactionFactor ε r_c b =
          (interactionFactor ε r_c (b + δ * A) - interactionFactor ε r_c b) / N δ +
            interactionFactor ε r_c b * ((N δ)⁻¹ - 1) := by field_simp [hN_pos.ne']; ring
      rw [hsplit, hid_q2, hid_q3]; ring
    have hid_int1 : interactionFactor ε r_c (b + δ * A) * ((1 + δ * B) / N δ) -
        interactionFactor ε r_c b -
        δ * A * (ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2) =
        δ ^ 2 * (interactionFactor ε r_c (b + δ * A) * q5 δ + q4 δ) := by
      have hsplit : interactionFactor ε r_c (b + δ * A) * ((1 + δ * B) / N δ) -
          interactionFactor ε r_c b -
          δ * A * (ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2) =
          interactionFactor ε r_c (b + δ * A) * ((1 + δ * B) / N δ - 1) +
            (interactionFactor ε r_c (b + δ * A) - interactionFactor ε r_c b -
              δ * A * (ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2)) := by ring
      rw [hsplit, hid_q5, hid_q4]; ring
    have hH_exp : δ ^ 2 • H δ =
        -(δ * E * ((N δ ^ 3)⁻¹ - 1)) • vec3Cross e₃ P'' -
          (δ ^ 2 * E ^ 2 / N δ ^ 3) • vec3Cross P' P'' +
          (interactionFactor ε r_c (b + δ * A) * ((1 + δ * B) / N δ) -
            interactionFactor ε r_c b -
            δ * A * (ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2)) • e₂ +
          (δ * (interactionFactor ε r_c (b + δ * A) / N δ - interactionFactor ε r_c b) *
            (E * β * ω * Real.sin (ω * s))) • e₃ := by
      have hq1_mul : δ ^ 2 * -(E * q1 δ) = -(δ * E * ((N δ ^ 3)⁻¹ - 1)) := by
        rw [hid_q1]; ring
      have hint2_mul : δ ^ 2 * ((q2 δ / N δ + interactionFactor ε r_c b * q3 δ) *
            (E * β * ω * Real.sin (ω * s))) =
          δ * (interactionFactor ε r_c (b + δ * A) / N δ - interactionFactor ε r_c b) *
            (E * β * ω * Real.sin (ω * s)) := by
        rw [hid_int2]; ring
      dsimp only [H]
      rw [smul_add, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
        hq1_mul, ← hid_int1, hint2_mul, mul_div_assoc']
    have hx0 : crowPerturbedVortex ε r_c b μ ω α β γ δ s t 0 = b + δ * A := by
      simp [crowPerturbedVortex, translatingStraightVortex, A, E]; ring
    rw [hdt δ, antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def,
      crowPerturbed_deriv_s, crowPerturbed_deriv_ss, hx0]
    change (crowTranslatingVelocity ε r_c b • e₂ + (δ * E * μ) • P) -
        ((‖e₃ + (δ * E) • P'‖ ^ 3)⁻¹ • vec3Cross (e₃ + (δ * E) • P') ((δ * E) • P'') +
          -(interactionFactor ε r_c (b + δ * A) / ‖e₃ + (δ * E) • P'‖) •
            vec3Cross (e₃ + (δ * E) • P') e₁) -
        (δ * E) • crowLinearResidual ε r_c b μ ω α β γ s = δ ^ 2 • H δ
    rw [hnormT δ, hH_exp]
    apply vec3_ext
    · simp [P, P', P'', crowLinearResidual_apply_zero]
      field_simp [hN_pos.ne']; ring
    · have hb_if : crowTranslatingVelocity ε r_c b = -interactionFactor ε r_c b := by
        rw [crowTranslatingVelocity_def, interactionFactor_def]; ring
      simp [P, P', P'', hb_if, crowLinearResidual_apply_one, A, B]
      field_simp [hN_pos.ne']; ring
    · have hif_b : interactionFactor ε r_c b = ε * b / (b ^ 2 + r_c ^ 2) :=
        interactionFactor_def ε r_c b
      simp [P, P', P'', crowLinearResidual_apply_two, hif_b]
      field_simp [hN_pos.ne', hbrc]; ring
  exact (isBigO_sq_of_continuousAt_zero hH_cont).congr' hev.symm EventuallyEq.rfl

/-- Explicit `(3, 2)` linearization entry verification and counterexample to `printedCrowMatrix`:
at `ε = 1, r_c = 0, b = 1, ω = 2, β = 1, s = π / 4, t = 0` (and for positive core radius
`r_c = 1 / 2 < b = 1`), the `δ`-derivative at `0` of the third component of
`antiparallelFilamentRHS` equals `-2` (resp. `-8 / 5`), whereas `printedCrowMatrix` gives `-1`
(resp. `-4 / 5`). -/
theorem errata_crowMatrix_entry_counterexample :
    deriv (fun δ ↦
        antiparallelFilamentRHS 1 0
          (fun q ↦ crowPerturbedVortex 1 0 1 0 2 0 1 0 δ q 0) (Real.pi / 4) 2) 0 = -2 ∧
      ((printedCrowMatrix 1 0 1 2).mulVec ![0, 1, 0]) 2 = -1 ∧
      deriv (fun δ ↦
        antiparallelFilamentRHS 1 (1 / 2)
          (fun q ↦ crowPerturbedVortex 1 (1 / 2) 1 0 2 0 1 0 δ q 0) (Real.pi / 4) 2) 0 =
        -8 / 5 ∧
      ((printedCrowMatrix 1 (1 / 2) 1 2).mulVec ![0, 1, 0]) 2 = -4 / 5 := by
  have hgen : ∀ r_c : ℝ, 1 ^ 2 + r_c ^ 2 ≠ 0 →
      deriv (fun δ ↦
        antiparallelFilamentRHS 1 r_c
          (fun q ↦ crowPerturbedVortex 1 r_c 1 0 2 0 1 0 δ q 0) (Real.pi / 4) 2) 0 =
        -2 / (1 + r_c ^ 2) := by
    intro r_c _
    have h2pi : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    have heq : ∀ δ, antiparallelFilamentRHS 1 r_c
        (fun q ↦ crowPerturbedVortex 1 r_c 1 0 2 0 1 0 δ q 0) (Real.pi / 4) 2 =
        -(1 / (1 + r_c ^ 2)) * (2 * δ) / Real.sqrt (4 * δ ^ 2 + 1) := by
      intro δ
      rw [antiparallelFilamentRHS_def, liaVelocity_def, interactionVelocity_def,
        crowPerturbed_deriv_s, crowPerturbed_deriv_ss]
      have hx0 : crowPerturbedVortex 1 r_c 1 0 2 0 1 0 δ (Real.pi / 4) 0 0 = 1 := by
        simp [crowPerturbedVortex, translatingStraightVortex, h2pi]
      have hnorm : ‖e₃ + (δ * Real.exp (0 * 0)) •
          vec3Mk (-0 * 2 * Real.sin (2 * (Real.pi / 4)))
            (-1 * 2 * Real.sin (2 * (Real.pi / 4)))
            (0 * 2 * Real.cos (2 * (Real.pi / 4)))‖ = Real.sqrt (4 * δ ^ 2 + 1) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]; congr 1; simp [h2pi]; ring
      rw [hx0, hnorm]; simp [h2pi, interactionFactor_def]; ring
    simp_rw [heq]
    have hnum : HasDerivAt (fun δ : ℝ ↦ -(1 / (1 + r_c ^ 2)) * (2 * δ))
        (-2 / (1 + r_c ^ 2)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (-(1 / (1 + r_c ^ 2)))).congr_deriv
        (by ring)
    have hin : HasDerivAt (fun δ : ℝ ↦ 4 * δ ^ 2 + 1) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 4).add
        (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun δ : ℝ ↦ Real.sqrt (4 * δ ^ 2 + 1)) 0 0 :=
      ((Real.hasDerivAt_sqrt (by norm_num : (4 * (0 : ℝ) ^ 2 + 1) ≠ 0)).scomp 0 hin).congr_deriv
        (by norm_num)
    exact ((hnum.div hden (by norm_num)).congr_deriv (by norm_num)).deriv
  refine ⟨by simpa using hgen 0 (by norm_num), ?_, ?_, ?_⟩
  · dsimp only [Matrix.mulVec, dotProduct]
    simp [Fin.sum_univ_three, printedCrowMatrix]
  · rw [hgen (1 / 2) (by norm_num)]; norm_num
  · dsimp only [Matrix.mulVec, dotProduct]
    simp [Fin.sum_univ_three, printedCrowMatrix]; norm_num

/-- Explicit characteristic polynomial of `crowMatrix`. -/
theorem charpoly_crowMatrix (ε r_c b ω : ℝ) :
    (crowMatrix ε r_c b ω).charpoly =
      X * (X ^ 2 + C (ω ^ 2 * (ω ^ 2 + ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2))) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp [crowMatrix_def, Matrix.sub_apply]; ring

/-- The omitted factor `ω` in entry `(2, 1)` of `printedCrowMatrix` does not alter the
characteristic polynomial. -/
theorem charpoly_crowMatrix_eq_printed (ε r_c b ω : ℝ) :
    (crowMatrix ε r_c b ω).charpoly = (printedCrowMatrix ε r_c b ω).charpoly := by
  rw [charpoly_crowMatrix, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp [printedCrowMatrix_def, Matrix.sub_apply]; ring

/-- Critical Crow wavenumber `ω_c = √(ε (b² - r_c²)) / (b² + r_c²)` (`\label{eq:crow_waves}`,
`analysis.tex` line 96). -/
noncomputable def crowCriticalFrequency (ε r_c b : ℝ) : ℝ :=
  Real.sqrt (ε * (b ^ 2 - r_c ^ 2)) / (b ^ 2 + r_c ^ 2)

lemma crowCriticalFrequency_def (ε r_c b : ℝ) :
    crowCriticalFrequency ε r_c b =
      Real.sqrt (ε * (b ^ 2 - r_c ^ 2)) / (b ^ 2 + r_c ^ 2) := by rfl

/-- Critical Crow wavelength `(2π b / √ε) ((1 + (r_c / b)²) / √(1 - (r_c / b)²))`
(`\label{eq:crow_waves}`, `analysis.tex` line 97). -/
noncomputable def crowCriticalWavelength (ε r_c b : ℝ) : ℝ :=
  (2 * Real.pi * b / Real.sqrt ε) * ((1 + (r_c / b) ^ 2) / Real.sqrt (1 - (r_c / b) ^ 2))

lemma crowCriticalWavelength_def (ε r_c b : ℝ) :
    crowCriticalWavelength ε r_c b =
      (2 * Real.pi * b / Real.sqrt ε) *
        ((1 + (r_c / b) ^ 2) / Real.sqrt (1 - (r_c / b) ^ 2)) := by rfl

/-- Crow linear instability criterion (`\label{eq:crow_waves}`, `analysis.tex` lines 92–99):
for `0 < ε`, `0 ≤ r_c < b`, and `0 < ω`, the complexified Crow operator admits an eigenvalue with
strictly positive real part if and only if `ω < crowCriticalFrequency ε r_c b`. -/
theorem crowInstability_iff {ε r_c b ω : ℝ}
    (hε : 0 < ε) (hrc : 0 ≤ r_c) (hb : r_c < b) (hω : 0 < ω) :
    (∃ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((crowMatrix ε r_c b ω).map Complex.ofReal)) μ ∧
        0 < μ.re) ↔
      ω < crowCriticalFrequency ε r_c b := by
  let D : ℝ := ω ^ 2 * (ω ^ 2 + ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2)
  have hbrc_pos : 0 < b ^ 2 + r_c ^ 2 := by have := lt_of_le_of_lt hrc hb; positivity
  have hsub_pos : 0 < b ^ 2 - r_c ^ 2 := by nlinarith
  have heig_iff : ∀ μ : ℂ,
      Module.End.HasEigenvalue
        (Matrix.toLin' ((crowMatrix ε r_c b ω).map Complex.ofReal)) μ ↔
      μ * (μ ^ 2 + (D : ℂ)) = 0 := by
    intro μ
    have hmap : (crowMatrix ε r_c b ω).map Complex.ofReal =
        (crowMatrix ε r_c b ω).map (algebraMap ℝ ℂ) := rfl
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hmap,
      Matrix.charpoly_map, charpoly_crowMatrix]
    simp [Polynomial.IsRoot, D]
  have hD_lt_iff : D < 0 ↔ ω < crowCriticalFrequency ε r_c b := by
    have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
    have h1 : D < 0 ↔ ω ^ 2 < ε * (b ^ 2 - r_c ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2 := by
      dsimp only [D]
      have heq : ε * (r_c ^ 2 - b ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2 =
          -(ε * (b ^ 2 - r_c ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2) := by ring
      rw [heq]
      refine ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hω2_pos (by linarith)⟩
      contrapose! h
      exact mul_nonneg hω2_pos.le (by linarith)
    rw [h1, crowCriticalFrequency_def]
    have hrhs_pos : 0 < Real.sqrt (ε * (b ^ 2 - r_c ^ 2)) / (b ^ 2 + r_c ^ 2) :=
      div_pos (Real.sqrt_pos.mpr (mul_pos hε hsub_pos)) hbrc_pos
    have hsq_rhs : (Real.sqrt (ε * (b ^ 2 - r_c ^ 2)) / (b ^ 2 + r_c ^ 2)) ^ 2 =
        ε * (b ^ 2 - r_c ^ 2) / (b ^ 2 + r_c ^ 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_pos hε hsub_pos).le]
    rw [← hsq_rhs]; exact sq_lt_sq₀ hω.le hrhs_pos.le
  rw [← hD_lt_iff]
  constructor
  · rintro ⟨μ, hμ_eig, hμ_re⟩
    rw [heig_iff] at hμ_eig
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_re
    have hsq : μ ^ 2 + (D : ℂ) = 0 := (mul_eq_zero.mp hμ_eig).resolve_left hμ_ne
    have him := congrArg Complex.im hsq
    have hre := congrArg Complex.re hsq
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero,
      Complex.zero_im] at him
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re] at hre
    have him0 : μ.im = 0 := by nlinarith
    rw [him0] at hre; nlinarith [sq_pos_of_pos hμ_re]
  · intro hD
    have hpos : 0 < Real.sqrt (-D) := Real.sqrt_pos.mpr (neg_pos.mpr hD)
    refine ⟨(Real.sqrt (-D) : ℂ), ?_, by simpa using hpos⟩
    rw [heig_iff]; apply mul_eq_zero_of_right; norm_cast
    rw [Real.sq_sqrt (neg_pos.mpr hD).le]; ring

/-- Wavelength formulation of the Crow instability threshold (`\label{eq:crow_waves}`,
`analysis.tex` lines 96–98). -/
theorem crowInstability_wavelength_iff {ε r_c b ω : ℝ}
    (hε : 0 < ε) (hrc : 0 ≤ r_c) (hb : r_c < b) (hω : 0 < ω) :
    ω < crowCriticalFrequency ε r_c b ↔
      crowCriticalWavelength ε r_c b < 2 * Real.pi / ω := by
  have hb_pos : 0 < b := lt_of_le_of_lt hrc hb
  have hsub_pos : 0 < b ^ 2 - r_c ^ 2 := by nlinarith
  have hrat_pos : 0 < 1 - (r_c / b) ^ 2 := by
    have hlt : (r_c / b) ^ 2 < 1 := by rw [div_pow, div_lt_one (sq_pos_of_pos hb_pos)]; nlinarith
    linarith
  have hfreq_pos : 0 < crowCriticalFrequency ε r_c b :=
    div_pos (Real.sqrt_pos.mpr (mul_pos hε hsub_pos)) (by positivity)
  have hprod : crowCriticalWavelength ε r_c b = 2 * Real.pi / crowCriticalFrequency ε r_c b := by
    rw [crowCriticalWavelength_def, crowCriticalFrequency_def]
    have h1 : b ^ 2 - r_c ^ 2 = b ^ 2 * (1 - (r_c / b) ^ 2) := by field_simp [hb_pos.ne']
    have h2 : b ^ 2 + r_c ^ 2 = b ^ 2 * (1 + (r_c / b) ^ 2) := by field_simp [hb_pos.ne']
    rw [h1, Real.sqrt_mul hε.le, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le, h2]
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hsrat : Real.sqrt (1 - (r_c / b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrat_pos).ne'
    have h1p : 1 + (r_c / b) ^ 2 ≠ 0 := by positivity
    field_simp [hb_pos.ne', hsε, hsrat, h1p]
  rw [hprod, div_lt_div_iff₀ hfreq_pos hω]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h Real.two_pi_pos,
    fun h ↦ lt_of_mul_lt_mul_left h Real.two_pi_pos.le⟩

/-- Parameter non-reduction property (`analysis.tex`, lines 108–110): scaling `(ε, r_c, b)` by
`k > 0` (`k ≠ 1`) preserves `ε / b`, `r_c / b`, and `crowTranslatingVelocity`, while scaling
`crowCriticalWavelength` by `√k ≠ 1`. -/
theorem crowScaling_non_reduction {ε r_c b k : ℝ}
    (hε : 0 < ε) (hrc : 0 ≤ r_c) (hb : r_c < b) (hk : 0 < k) (hk1 : k ≠ 1) :
    (k * ε) / (k * b) = ε / b ∧
      (k * r_c) / (k * b) = r_c / b ∧
      crowTranslatingVelocity (k * ε) (k * r_c) (k * b) = crowTranslatingVelocity ε r_c b ∧
      crowCriticalWavelength (k * ε) (k * r_c) (k * b) =
        Real.sqrt k * crowCriticalWavelength ε r_c b ∧
      crowCriticalWavelength (k * ε) (k * r_c) (k * b) ≠ crowCriticalWavelength ε r_c b := by
  have hb_pos : 0 < b := lt_of_le_of_lt hrc hb
  have hbrc_pos : 0 < b ^ 2 + r_c ^ 2 := by positivity
  have hscale : crowCriticalWavelength (k * ε) (k * r_c) (k * b) =
      Real.sqrt k * crowCriticalWavelength ε r_c b := by
    rw [crowCriticalWavelength_def, crowCriticalWavelength_def, mul_div_mul_left r_c b hk.ne']
    have hpref : 2 * Real.pi * (k * b) / Real.sqrt (k * ε) =
        Real.sqrt k * (2 * Real.pi * b / Real.sqrt ε) := by
      rw [Real.sqrt_mul hk.le]
      have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
      have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      field_simp [hsk, hsε]
      rw [Real.sq_sqrt hk.le]
    rw [hpref, mul_assoc]
  refine ⟨mul_div_mul_left ε b hk.ne', mul_div_mul_left r_c b hk.ne', ?_, hscale, fun heq ↦ ?_⟩
  · rw [crowTranslatingVelocity_def, crowTranslatingVelocity_def]
    have hden : (k * b) ^ 2 + (k * r_c) ^ 2 = k ^ 2 * (b ^ 2 + r_c ^ 2) := by ring
    rw [hden]; field_simp [hk.ne', hbrc_pos.ne']
  · have hrat_pos : 0 < 1 - (r_c / b) ^ 2 := by
      have hlt : (r_c / b) ^ 2 < 1 := by rw [div_pow, div_lt_one (sq_pos_of_pos hb_pos)]; nlinarith
      linarith
    have hw_pos : 0 < crowCriticalWavelength ε r_c b :=
      mul_pos (div_pos (mul_pos Real.two_pi_pos hb_pos) (Real.sqrt_pos.mpr hε))
        (div_pos (by positivity) (Real.sqrt_pos.mpr hrat_pos))
    rw [hscale] at heq
    have hsk1 : Real.sqrt k = 1 := mul_right_cancel₀ hw_pos.ne' (by linarith)
    exact hk1 (by rw [← Real.sq_sqrt hk.le, hsk1, one_pow])

/-- Concrete non-vacuity verification on the paper's Crow-wave simulation parameters
`ε = 0.05`, `r_c = 0.025`, `b = 0.11` (`results.tex`, lines 11–14): the fundamental periodic mode
`ω = 1` on `[0, 2π]` is strictly Crow-unstable. -/
theorem crowBenchmark_hasUnstableEigenvalue :
    ∃ μ : ℂ,
      Module.End.HasEigenvalue
        (Matrix.toLin' ((crowMatrix (1 / 20) (1 / 40) (11 / 100) 1).map Complex.ofReal)) μ ∧
      0 < μ.re := by
  rw [crowInstability_iff (by norm_num) (by norm_num) (by norm_num) zero_lt_one,
    crowCriticalFrequency_def, lt_div_iff₀ (by norm_num), one_mul]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (11 / 100) ^ 2 + (1 / 40) ^ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end CrowInstability

end Papers.arxiv_2305_08613

end
