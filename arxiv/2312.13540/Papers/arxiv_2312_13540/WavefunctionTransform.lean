module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13540.Basic

import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Multi-Particle Wavefunction Transformation Under Frame Superpositions

This module formalizes the one-particle and $N$-particle wavefunction transformation laws of
Section IV of Elliott Tammaro, Hunter Angle, and Edmund Mbadu,
*"Considering a Superposition of Classical Reference Frames"*, `arXiv:2312.13540v1` (*Journal of
Mathematical Physics* 64(12), 2023), under standard Lean axioms.

Given a complex-valued reference-frame wavefunctional `Ψ : ComplexMeasure RigidEuclidean3`
relating frames $O'$ and $O$ and a multi-particle wavefunction `ψ : Config3 N → ℝ → ℂ` in $O$,
the transformed wavefunction in $O'$ is
$\psi'(x', t) = \int_{E(3)} \psi(g(x'_1), \dots, g(x'_N), t)\,d\Psi(g)$. We establish:

- Diagonal rigid Euclidean action `diagEuclideanAction` on $N$-particle spatial configurations
  `Config3 N` together with isometry, continuity, and measurability APIs;
- Single-particle and multi-particle wavefunction transforms `transformWavefunction1` and
  `transformWavefunction`, linearity in both the wavefunction and the wavefunctional, Dirac
  evaluation, and composition compatibility under vector-measure convolution `∗ₘᵥ`;
- Compactly supported complex measures `IsCompactlySupportedMeasure`, closure under Dirac masses,
  linear combinations, compactly supported densities, and pushforward from $SO(3)$, together with
  integrability of continuous spatial observables.

## Source correspondence

- Source file: `SuperpositionofReferenceFrames.tex`
  (`arXiv:2312.13540v1`, Section IV, lines 181–188):
  - `\label{wavefunctiontrans}` and `\label{wtmp}` (lines 183–187): `Config3`,
    `diagEuclideanAction`, `transformWavefunction`, `transformWavefunction1`,
    `transformWavefunction_deltaFrame`, `transformWavefunction1_deltaFrame`,
    `transformWavefunction_mconv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function MeasureTheory Metric Set Topology
open scoped Matrix Real
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Multi-Particle Spatial Configurations and Wavefunction Transformation -/

/-- Configuration space $(\mathbb{R}^3)^N$ of $N$ quantum particles in three dimensions. -/
abbrev Config3 (N : ℕ) := Fin N → EuclideanSpace ℝ (Fin 3)

/-- Diagonal action of a rigid Euclidean motion $g \in E(3)$ on an $N$-particle spatial
configuration $(x_1, \dots, x_N) \mapsto (g(x_1), \dots, g(x_N))$. -/
def diagEuclideanAction {N : ℕ} (g : RigidEuclidean3) (x : Config3 N) : Config3 N :=
  fun I ↦ g (x I)

theorem diagEuclideanAction_def {N : ℕ} (g : RigidEuclidean3) (x : Config3 N) :
    diagEuclideanAction g x = fun I ↦ g (x I) := by
  rfl

@[simp, grind =]
theorem diagEuclideanAction_apply {N : ℕ} (g : RigidEuclidean3) (x : Config3 N) (I : Fin N) :
    diagEuclideanAction g x I = g (x I) := by
  rfl

@[simp, grind =]
theorem diagEuclideanAction_one {N : ℕ} (x : Config3 N) :
    diagEuclideanAction (1 : RigidEuclidean3) x = x := by
  ext I i; rfl

@[simp, grind =]
theorem diagEuclideanAction_mul {N : ℕ} (g₁ g₂ : RigidEuclidean3) (x : Config3 N) :
    diagEuclideanAction (g₁ * g₂) x = diagEuclideanAction g₁ (diagEuclideanAction g₂ x) := by
  ext I i; rfl

/-- Diagonal action commutes with single-particle coordinate updates. -/
theorem diagEuclideanAction_update {N : ℕ} (g : RigidEuclidean3) (x : Config3 N) (I : Fin N)
    (y : EuclideanSpace ℝ (Fin 3)) :
    diagEuclideanAction g (Function.update x I y) =
      Function.update (diagEuclideanAction g x) I (g y) := by
  ext J i
  by_cases h : J = I
  · subst h; simp
  · simp [h]

/-- `diagEuclideanAction g` acts as an isometry on `Config3 N`. -/
theorem isometry_diagEuclideanAction {N : ℕ} (g : RigidEuclidean3) :
    Isometry (diagEuclideanAction g : Config3 N → Config3 N) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Pi.norm_def, Pi.norm_def]
  congr 2; ext I
  simp only [Pi.sub_apply, ← nnDist_eq_nnNorm, diagEuclideanAction_apply, g.isometry.nndist_eq]

/-- Joint continuity of `(g, x) ↦ diagEuclideanAction g x` on `RigidEuclidean3 × Config3 N`. -/
@[continuity, fun_prop]
theorem continuous_diagEuclideanAction {N : ℕ} :
    Continuous (fun p : RigidEuclidean3 × Config3 N ↦ diagEuclideanAction p.1 p.2) :=
  continuous_pi fun I ↦
    continuous_eval.comp (continuous_fst.prodMk ((continuous_apply I).comp continuous_snd))

/-- Joint Borel measurability of `(g, x) ↦ diagEuclideanAction g x`. -/
@[fun_prop]
theorem measurable_diagEuclideanAction {N : ℕ} :
    Measurable (fun p : RigidEuclidean3 × Config3 N ↦ diagEuclideanAction p.1 p.2) :=
  continuous_diagEuclideanAction.measurable

/-- Continuity of the orbit map `g ↦ diagEuclideanAction g x` for fixed `x : Config3 N`. -/
@[continuity, fun_prop]
theorem continuous_diagEuclideanAction_left {N : ℕ} (x : Config3 N) :
    Continuous (fun g : RigidEuclidean3 ↦ diagEuclideanAction g x) :=
  continuous_diagEuclideanAction.comp (continuous_id.prodMk continuous_const)

/-- Borel measurability of the orbit map `g ↦ diagEuclideanAction g x`. -/
@[fun_prop]
theorem measurable_diagEuclideanAction_left {N : ℕ} (x : Config3 N) :
    Measurable (fun g : RigidEuclidean3 ↦ diagEuclideanAction g x) :=
  (continuous_diagEuclideanAction_left x).measurable

/-- Continuity of `x ↦ diagEuclideanAction g x` for fixed `g : RigidEuclidean3`. -/
@[continuity, fun_prop]
theorem continuous_diagEuclideanAction_right {N : ℕ} (g : RigidEuclidean3) :
    Continuous (diagEuclideanAction g : Config3 N → Config3 N) :=
  (isometry_diagEuclideanAction g).continuous

/-- Borel measurability of `x ↦ diagEuclideanAction g x` for fixed `g : RigidEuclidean3`. -/
@[fun_prop]
theorem measurable_diagEuclideanAction_right {N : ℕ} (g : RigidEuclidean3) :
    Measurable (diagEuclideanAction g : Config3 N → Config3 N) :=
  (continuous_diagEuclideanAction_right g).measurable

/-- Multi-particle wavefunction transformation rule:
$\psi'(x', t) = \int_{E(3)} \psi(g(x'_1), \dots, g(x'_N), t)\,d\Psi(g)$. -/
def transformWavefunction {N : ℕ} (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) : ℂ :=
  ∫ᵛ g, ψ (diagEuclideanAction g x') t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]

theorem transformWavefunction_def {N : ℕ} (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    transformWavefunction Ψ ψ x' t =
      ∫ᵛ g, ψ (diagEuclideanAction g x') t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  rfl

/-- Single-particle wavefunction transformation rule. -/
def transformWavefunction1 (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  transformWavefunction Ψ (fun x τ ↦ ψ (x 0) τ) (fun _ : Fin 1 ↦ x') t

theorem transformWavefunction1_def (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    transformWavefunction1 Ψ ψ x' t =
      transformWavefunction Ψ (fun x τ ↦ ψ (x 0) τ) (fun _ : Fin 1 ↦ x') t := by
  rfl

/-- Direct integral representation of the single-particle wavefunction transform. -/
theorem transformWavefunction1_eq_integral (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    transformWavefunction1 Ψ ψ x' t =
      ∫ᵛ g, ψ (g x') t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  rfl

/-- Additivity of `transformWavefunction` in the wavefunction argument. -/
theorem transformWavefunction_add_fun {N : ℕ} (Ψ : ComplexMeasure RigidEuclidean3)
    {ψ₁ ψ₂ : Config3 N → ℝ → ℂ} {x' : Config3 N} {t : ℝ}
    (h₁ : Ψ.Integrable (fun g ↦ ψ₁ (diagEuclideanAction g x') t))
    (h₂ : Ψ.Integrable (fun g ↦ ψ₂ (diagEuclideanAction g x') t)) :
    transformWavefunction Ψ (fun x τ ↦ ψ₁ x τ + ψ₂ x τ) x' t =
      transformWavefunction Ψ ψ₁ x' t + transformWavefunction Ψ ψ₂ x' t := by
  simpa [transformWavefunction_def] using
    VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ) h₁ h₂

/-- Complex scalar homogeneity of `transformWavefunction` in the wavefunction argument. -/
theorem transformWavefunction_smul_fun {N : ℕ} (Ψ : ComplexMeasure RigidEuclidean3)
    (c : ℂ) (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    transformWavefunction Ψ (fun x τ ↦ c * ψ x τ) x' t =
      c * transformWavefunction Ψ ψ x' t := by
  simp [transformWavefunction_def, VectorMeasure.integral_const_mul]

/-- Additivity of `transformWavefunction` in the frame wavefunctional `Ψ`. -/
theorem transformWavefunction_add_measure {N : ℕ} (Ψ₁ Ψ₂ : ComplexMeasure RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ)
    (h₁ : Ψ₁.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (h₂ : Ψ₂.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t)) :
    transformWavefunction (Ψ₁ + Ψ₂) ψ x' t =
      transformWavefunction Ψ₁ ψ x' t + transformWavefunction Ψ₂ ψ x' t := by
  simpa [transformWavefunction_def] using
    VectorMeasure.integral_add_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℂ) h₁ h₂

/-- Complex scalar homogeneity of `transformWavefunction` in the frame wavefunctional `Ψ`. -/
theorem transformWavefunction_smul_measure {N : ℕ} (c : ℂ) (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    transformWavefunction (c • Ψ) ψ x' t = c * transformWavefunction Ψ ψ x' t := by
  simp [transformWavefunction_def]

/-- Evaluating `transformWavefunction` on a collapsed Dirac frame `deltaFrame g₀` recovers
`ψ (diagEuclideanAction g₀ x') t`. -/
@[simp]
theorem transformWavefunction_deltaFrame {N : ℕ} (g₀ : RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    transformWavefunction (deltaFrame g₀) ψ x' t = ψ (diagEuclideanAction g₀ x') t := by
  rw [transformWavefunction_def, deltaFrame_def, VectorMeasure.integral_dirac]
  simp

/-- Evaluating `transformWavefunction1` on a collapsed Dirac frame `deltaFrame g₀` recovers
`ψ (g₀ x') t`. -/
@[simp]
theorem transformWavefunction1_deltaFrame (g₀ : RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    transformWavefunction1 (deltaFrame g₀) ψ x' t = ψ (g₀ x') t := by
  simp [transformWavefunction1_def]

/-- Explicit superposition evaluation of `transformWavefunction` on a linear combination of two
Dirac frame states `c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂`. -/
theorem transformWavefunction_two_deltaFrame {N : ℕ} (c₁ c₂ : ℂ) (g₁ g₂ : RigidEuclidean3)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    transformWavefunction (c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) ψ x' t =
      c₁ * ψ (diagEuclideanAction g₁ x') t + c₂ * ψ (diagEuclideanAction g₂ x') t := by
  have hi : ∀ (c : ℂ) (g₀ : RigidEuclidean3),
      (c • deltaFrame g₀).Integrable (fun g ↦ ψ (diagEuclideanAction g x') t) := by
    intro c g₀
    rw [VectorMeasure.Integrable, deltaFrame_def, VectorMeasure.variation_smul,
      VectorMeasure.variation_dirac, ENNReal.smul_def, smul_smul]
    exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [transformWavefunction_add_measure _ _ ψ x' t (hi c₁ g₁) (hi c₂ g₂),
    transformWavefunction_smul_measure, transformWavefunction_smul_measure,
    transformWavefunction_deltaFrame, transformWavefunction_deltaFrame]

/-- Composition compatibility of wavefunction transformations under vector-measure convolution. -/
theorem transformWavefunction_mconv_of_integrable {N : ℕ}
    (Ψ₁ Ψ₂ : ComplexMeasure RigidEuclidean3) (ψ : Config3 N → ℝ → ℂ)
    (x'' : Config3 N) (t : ℝ)
    (hf : Integrable (fun g ↦ ψ (diagEuclideanAction g x'') t)
      (Ψ₁.variation ∗ₘ Ψ₂.variation)) :
    transformWavefunction (Ψ₁ ∗ₘᵥ Ψ₂) ψ x'' t =
      transformWavefunction Ψ₂ (transformWavefunction Ψ₁ ψ) x'' t := by
  rw [transformWavefunction_def, VectorMeasure.integral_mconv_mul_symm hf]
  simp_rw [diagEuclideanAction_mul]
  rfl

/-- Composition compatibility from product integrability when `ψ (·) t` is `a.e.` strongly
measurable with respect to `Ψ₁.variation ∗ₘ Ψ₂.variation`. -/
theorem transformWavefunction_mconv {N : ℕ}
    (Ψ₁ Ψ₂ : ComplexMeasure RigidEuclidean3) (ψ : Config3 N → ℝ → ℂ)
    (x'' : Config3 N) (t : ℝ)
    (haesm : AEStronglyMeasurable (fun g ↦ ψ (diagEuclideanAction g x'') t)
      (Ψ₁.variation ∗ₘ Ψ₂.variation))
    (hint : Integrable
      (fun p : RigidEuclidean3 × RigidEuclidean3 ↦
        ψ (diagEuclideanAction (p.1 * p.2) x'') t)
      (Ψ₁.variation.prod Ψ₂.variation)) :
    transformWavefunction (Ψ₁ ∗ₘᵥ Ψ₂) ψ x'' t =
      transformWavefunction Ψ₂ (transformWavefunction Ψ₁ ψ) x'' t :=
  transformWavefunction_mconv_of_integrable Ψ₁ Ψ₂ ψ x'' t
    ((integrable_map_measure haesm measurable_mul.aemeasurable).mpr hint)

/-- Composition compatibility when `ψ (·) t` is continuous and uniformly bounded. -/
theorem transformWavefunction_mconv_of_bounded {N : ℕ}
    (Ψ₁ Ψ₂ : ComplexMeasure RigidEuclidean3) (ψ : Config3 N → ℝ → ℂ)
    (x'' : Config3 N) (t : ℝ) (hcont : Continuous (fun x ↦ ψ x t))
    {C : ℝ} (hb : ∀ x, ‖ψ x t‖ ≤ C) :
    transformWavefunction (Ψ₁ ∗ₘᵥ Ψ₂) ψ x'' t =
      transformWavefunction Ψ₂ (transformWavefunction Ψ₁ ψ) x'' t :=
  transformWavefunction_mconv_of_integrable Ψ₁ Ψ₂ ψ x'' t
    (Integrable.of_bound
      ((hcont.comp (continuous_diagEuclideanAction_left x'')).aestronglyMeasurable)
      C (Eventually.of_forall fun _ ↦ hb _))

/-- One-particle composition compatibility when `ψ (·) t` is continuous and uniformly bounded. -/
theorem transformWavefunction1_mconv_of_bounded
    (Ψ₁ Ψ₂ : ComplexMeasure RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x'' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hcont : Continuous (fun x ↦ ψ x t)) {C : ℝ} (hb : ∀ x, ‖ψ x t‖ ≤ C) :
    transformWavefunction1 (Ψ₁ ∗ₘᵥ Ψ₂) ψ x'' t =
      transformWavefunction1 Ψ₂ (transformWavefunction1 Ψ₁ ψ) x'' t := by
  have h := transformWavefunction_mconv_of_bounded Ψ₁ Ψ₂ (fun x τ ↦ ψ (x 0) τ)
    (fun _ : Fin 1 ↦ x'') t (hcont.comp (continuous_apply 0)) (fun x ↦ hb (x 0))
  rw [transformWavefunction1_def, h, transformWavefunction1_def, transformWavefunction_def,
    transformWavefunction_def]
  congr 1 with g

/-! ### 2. Compactly Supported Complex Measures and Integrability -/

section CompactSupport

/-- A complex measure `Ψ` is compactly supported on `K` when `K` is compact and `Ψ.variation`
vanishes outside `K`. -/
def IsCompactlySupportedMeasure {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (Ψ : ComplexMeasure G) (K : Set G) : Prop :=
  IsCompact K ∧ Ψ.variation Kᶜ = 0

theorem isCompactlySupportedMeasure_def {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (Ψ : ComplexMeasure G) (K : Set G) :
    IsCompactlySupportedMeasure Ψ K ↔ IsCompact K ∧ Ψ.variation Kᶜ = 0 := by
  rfl

/-- Extract compactness of the support set from `IsCompactlySupportedMeasure Ψ K`. -/
theorem IsCompactlySupportedMeasure.isCompact {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {Ψ : ComplexMeasure G} {K : Set G} (hΨ : IsCompactlySupportedMeasure Ψ K) :
    IsCompact K :=
  ((isCompactlySupportedMeasure_def Ψ K).mp hΨ).1

/-- Extract vanishing of `Ψ.variation` on `Kᶜ` from `IsCompactlySupportedMeasure Ψ K`. -/
theorem IsCompactlySupportedMeasure.variation_compl_eq_zero {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] {Ψ : ComplexMeasure G} {K : Set G}
    (hΨ : IsCompactlySupportedMeasure Ψ K) :
    Ψ.variation Kᶜ = 0 :=
  ((isCompactlySupportedMeasure_def Ψ K).mp hΨ).2

/-- The zero complex measure is compactly supported on `∅`. -/
theorem isCompactlySupportedMeasure_zero {G : Type*} [TopologicalSpace G] [MeasurableSpace G] :
    IsCompactlySupportedMeasure (0 : ComplexMeasure G) ∅ := by
  rw [isCompactlySupportedMeasure_def]
  exact ⟨isCompact_empty, by simp⟩

/-- A Dirac frame measure `deltaFrame g₀` is compactly supported on `{g₀}`. -/
theorem isCompactlySupportedMeasure_deltaFrame {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (g₀ : G) :
    IsCompactlySupportedMeasure (deltaFrame g₀) {g₀} := by
  rw [isCompactlySupportedMeasure_def, deltaFrame_def, VectorMeasure.variation_dirac]
  exact ⟨isCompact_singleton, by simp⟩

/-- Scaling a compactly supported complex measure preserves compact support on `K`. -/
theorem isCompactlySupportedMeasure_smul {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {Ψ : ComplexMeasure G} {K : Set G} (hΨ : IsCompactlySupportedMeasure Ψ K) (c : ℂ) :
    IsCompactlySupportedMeasure (c • Ψ) K := by
  rw [isCompactlySupportedMeasure_def] at hΨ ⊢
  refine ⟨hΨ.1, ?_⟩
  rw [VectorMeasure.variation_smul, smul_apply, hΨ.2, smul_zero]

/-- Adding two compactly supported complex measures gives compact support on `K₁ ∪ K₂`. -/
theorem isCompactlySupportedMeasure_add {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {Ψ₁ Ψ₂ : ComplexMeasure G} {K₁ K₂ : Set G}
    (h₁ : IsCompactlySupportedMeasure Ψ₁ K₁) (h₂ : IsCompactlySupportedMeasure Ψ₂ K₂) :
    IsCompactlySupportedMeasure (Ψ₁ + Ψ₂) (K₁ ∪ K₂) := by
  rw [isCompactlySupportedMeasure_def] at h₁ h₂ ⊢
  refine ⟨h₁.1.union h₂.1, ?_⟩
  have hle : (Ψ₁ + Ψ₂).variation (K₁ ∪ K₂)ᶜ ≤
      Ψ₁.variation (K₁ ∪ K₂)ᶜ + Ψ₂.variation (K₁ ∪ K₂)ᶜ :=
    VectorMeasure.variation_add_le (K₁ ∪ K₂)ᶜ
  have h1 : Ψ₁.variation (K₁ ∪ K₂)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) h₁.2
  have h2 : Ψ₂.variation (K₁ ∪ K₂)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) h₂.2
  rw [h1, h2, zero_add] at hle
  exact le_zero_iff.mp hle

/-- A density wavefunctional `wavefunctionalOfDensity μ₀ Ψ` vanishing outside a compact set `K`
is compactly supported on `K`. -/
theorem isCompactlySupportedMeasure_wavefunctionalOfDensity {G : Type*} [TopologicalSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) (Ψ : G → ℂ)
    {K : Set G} (hK : IsCompact K) (hsupp : ∀ g, g ∉ K → Ψ g = 0) :
    IsCompactlySupportedMeasure (wavefunctionalOfDensity μ₀ Ψ) K := by
  rw [isCompactlySupportedMeasure_def, wavefunctionalOfDensity_def]
  refine ⟨hK, ?_⟩
  have hle : (μ₀.withDensityᵥ Ψ).variation Kᶜ ≤ (μ₀.withDensity fun g ↦ ‖Ψ g‖ₑ) Kᶜ :=
    Measure.variation_withDensityᵥ_le μ₀ Ψ Kᶜ
  rw [withDensity_apply _ hK.isClosed.measurableSet.compl] at hle
  have hzero : ∫⁻ g in Kᶜ, ‖Ψ g‖ₑ ∂μ₀ = 0 :=
    MeasureTheory.setLIntegral_eq_zero hK.isClosed.measurableSet.compl
      fun g hg ↦ by simp [hsupp g hg]
  exact le_zero_iff.mp (hle.trans hzero.le)

/-- Pushing forward any complex measure on the compact group $SO(3)$ into $E(3)$ produces a
compactly supported complex measure on the image of $SO(3)$. -/
theorem isCompactlySupportedMeasure_map_so3
    (Ψ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    IsCompactlySupportedMeasure
      (Ψ.map (Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3)))
      (Set.range (Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3))) := by
  rw [isCompactlySupportedMeasure_def]
  let φ := Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3)
  have hK : IsCompact (Set.range φ) :=
    isCompact_range Matrix.SpecialOrthogonalGroup.continuous_toAffineIsometryEquiv
  refine ⟨hK, ?_⟩
  have hle : (Ψ.map φ).variation (Set.range φ)ᶜ ≤ (Ψ.variation.map φ) (Set.range φ)ᶜ :=
    VectorMeasure.variation_map_le (Set.range φ)ᶜ
  have hm : MeasurableSet (Set.range φ)ᶜ := hK.isClosed.measurableSet.compl
  rw [Measure.map_apply Matrix.SpecialOrthogonalGroup.measurable_toAffineIsometryEquiv hm,
    Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at hle
  exact le_zero_iff.mp hle

/-- Integrability of `g ↦ f (diagEuclideanAction g x')` against a compactly supported measure
when `f` is continuous. -/
theorem integrable_of_compactSupport_continuous {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {f : Config3 N → ℂ} (hf : Continuous f)
    (x' : Config3 N) :
    Ψ.Integrable (fun g ↦ f (diagEuclideanAction g x')) := by
  have hcont : Continuous (fun g : RigidEuclidean3 ↦ f (diagEuclideanAction g x')) :=
    hf.comp (continuous_diagEuclideanAction_left x')
  obtain ⟨C, hC⟩ :=
    (hΨ.1.image (continuous_diagEuclideanAction_left x')).exists_bound_of_continuousOn
      hf.continuousOn
  have hae : ∀ᵐ g ∂Ψ.variation, ‖f (diagEuclideanAction g x')‖ ≤ C := by
    filter_upwards [ae_iff.mpr hΨ.2] with g hg
    exact hC _ (Set.mem_image_of_mem _ hg)
  exact Integrable.of_bound hcont.aestronglyMeasurable C hae

end CompactSupport

end Papers.arxiv_2312_13540
