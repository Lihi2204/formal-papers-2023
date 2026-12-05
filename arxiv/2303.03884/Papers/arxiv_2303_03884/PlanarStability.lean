module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.QuadraticStochastic.SpectralPower
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Planar Jacobian Fixed-Point Classification (Definitions 1–2)

This module formalizes Definitions 1–2 of Z. S. Boxonov, *On dynamical systems of quadratic
stochastic operators constructed for bisexual populations* (`arXiv:2303.03884`, lines 375–387),
using genuine Fréchet derivatives (`fderiv ℝ f z` represented in `Module.Basis.finTwoProd ℝ`) and
complexified characteristic polynomials (`Matrix.charpoly`).

## Main declarations

- `Papers.«arxiv-2303.03884».jacobiMatrix2D`, `Papers.«arxiv-2303.03884».jacobiMatrix2D_def`,
  `Papers.«arxiv-2303.03884».jacobiMatrix2D_apply`
- `Papers.«arxiv-2303.03884».IsHyperbolicFixedPt2D`,
  `Papers.«arxiv-2303.03884».isHyperbolicFixedPt2D_def`,
  `Papers.«arxiv-2303.03884».isHyperbolicFixedPt2D_iff`
- `Papers.«arxiv-2303.03884».IsAttractingFixedPt2D`,
  `Papers.«arxiv-2303.03884».isAttractingFixedPt2D_def`,
  `Papers.«arxiv-2303.03884».isAttractingFixedPt2D_iff`,
  `Papers.«arxiv-2303.03884».isAttractingFixedPt2D_iff_norm_lt_one`
- `Papers.«arxiv-2303.03884».IsRepellingFixedPt2D`,
  `Papers.«arxiv-2303.03884».isRepellingFixedPt2D_def`,
  `Papers.«arxiv-2303.03884».isRepellingFixedPt2D_iff`,
  `Papers.«arxiv-2303.03884».isRepellingFixedPt2D_iff_one_lt_norm`
- `Papers.«arxiv-2303.03884».IsSaddleFixedPt2D`,
  `Papers.«arxiv-2303.03884».isSaddleFixedPt2D_def`,
  `Papers.«arxiv-2303.03884».isSaddleFixedPt2D_iff`,
  `Papers.«arxiv-2303.03884».isSaddleFixedPt2D_iff_exists_roots`

## Source correspondence

- `main.tex` (`arXiv:2303.03884`, lines 375–387):
  - Definition 1 (`\label{d1}`): `IsHyperbolicFixedPt2D`.
  - Definition 2 (`\label{d2}`): `IsAttractingFixedPt2D`,
    `IsRepellingFixedPt2D`, `IsSaddleFixedPt2D`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Function Matrix Polynomial

/-- The `2 × 2` Jacobian matrix of `f : ℝ × ℝ → ℝ × ℝ` at `z : ℝ × ℝ`, formed as the matrix of
`(fderiv ℝ f z).toLinearMap` in the standard basis `Module.Basis.finTwoProd ℝ`. -/
noncomputable def jacobiMatrix2D (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (fderiv ℝ f z).toLinearMap

/-- Definitional unfolding of `Dynamics.jacobiMatrix2D`. -/
theorem jacobiMatrix2D_def (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    jacobiMatrix2D f z =
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ f z).toLinearMap :=
  rfl

/-- Entrywise evaluation of `Dynamics.jacobiMatrix2D` via the standard basis
`Module.Basis.finTwoProd ℝ`. -/
theorem jacobiMatrix2D_apply (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) (i j : Fin 2) :
    jacobiMatrix2D f z i j =
      (Module.Basis.finTwoProd ℝ).repr ((fderiv ℝ f z) (Module.Basis.finTwoProd ℝ j)) i := by
  rw [jacobiMatrix2D_def, LinearMap.toMatrix_apply]
  rfl

/-- A differentiable fixed point `s` of `f : ℝ × ℝ → ℝ × ℝ` is hyperbolic if no complex eigenvalue
of its Jacobian `jacobiMatrix2D f s` lies on the unit circle. -/
def IsHyperbolicFixedPt2D (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) : Prop :=
  IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
    ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1

/-- Definitional unfolding of `Dynamics.IsHyperbolicFixedPt2D`. -/
theorem isHyperbolicFixedPt2D_def (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) :
    IsHyperbolicFixedPt2D f s =
      (IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1) :=
  rfl

/-- Logical characterization of `Dynamics.IsHyperbolicFixedPt2D`. -/
@[simp, grind =]
theorem isHyperbolicFixedPt2D_iff {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsHyperbolicFixedPt2D f s ↔
      IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≠ 1 :=
  Iff.rfl

/-- A hyperbolic fixed point `s` of `f` is attracting if every complex eigenvalue of its Jacobian
satisfies `‖μ‖ < 1`. -/
def IsAttractingFixedPt2D (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) : Prop :=
  IsHyperbolicFixedPt2D f s ∧
    ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ < 1

/-- Definitional unfolding of `Dynamics.IsAttractingFixedPt2D`. -/
theorem isAttractingFixedPt2D_def (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) :
    IsAttractingFixedPt2D f s =
      (IsHyperbolicFixedPt2D f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ < 1) :=
  rfl

/-- Logical characterization of `Dynamics.IsAttractingFixedPt2D`. -/
@[simp, grind =]
theorem isAttractingFixedPt2D_iff {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsAttractingFixedPt2D f s ↔
      IsHyperbolicFixedPt2D f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ < 1 :=
  Iff.rfl

/-- Streamlined characterization of `Dynamics.IsAttractingFixedPt2D` without the redundant
unit-circle condition. -/
theorem isAttractingFixedPt2D_iff_norm_lt_one {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsAttractingFixedPt2D f s ↔
      IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ < 1 := by
  rw [isAttractingFixedPt2D_iff, isHyperbolicFixedPt2D_iff]
  exact ⟨fun ⟨⟨hf, hd, _⟩, hlt⟩ ↦ ⟨hf, hd, hlt⟩,
    fun ⟨hf, hd, hlt⟩ ↦ ⟨⟨hf, hd, fun μ hμ ↦ (hlt μ hμ).ne⟩, hlt⟩⟩

/-- A hyperbolic fixed point `s` of `f` is repelling if every complex eigenvalue of its Jacobian
satisfies `1 < ‖μ‖`. -/
def IsRepellingFixedPt2D (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) : Prop :=
  IsHyperbolicFixedPt2D f s ∧
    ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖

/-- Definitional unfolding of `Dynamics.IsRepellingFixedPt2D`. -/
theorem isRepellingFixedPt2D_def (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) :
    IsRepellingFixedPt2D f s =
      (IsHyperbolicFixedPt2D f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖) :=
  rfl

/-- Logical characterization of `Dynamics.IsRepellingFixedPt2D`. -/
@[simp, grind =]
theorem isRepellingFixedPt2D_iff {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsRepellingFixedPt2D f s ↔
      IsHyperbolicFixedPt2D f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖ :=
  Iff.rfl

/-- Streamlined characterization of `Dynamics.IsRepellingFixedPt2D` without the redundant
unit-circle condition. -/
theorem isRepellingFixedPt2D_iff_one_lt_norm {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsRepellingFixedPt2D f s ↔
      IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
        ∀ μ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖ := by
  rw [isRepellingFixedPt2D_iff, isHyperbolicFixedPt2D_iff]
  exact ⟨fun ⟨⟨hf, hd, _⟩, hgt⟩ ↦ ⟨hf, hd, hgt⟩,
    fun ⟨hf, hd, hgt⟩ ↦ ⟨⟨hf, hd, fun μ hμ ↦ (hgt μ hμ).ne'⟩, hgt⟩⟩

/-- A hyperbolic fixed point `s` of `f` is a saddle if it is neither attracting nor
repelling. -/
def IsSaddleFixedPt2D (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) : Prop :=
  IsHyperbolicFixedPt2D f s ∧ ¬ IsAttractingFixedPt2D f s ∧ ¬ IsRepellingFixedPt2D f s

/-- Definitional unfolding of `Dynamics.IsSaddleFixedPt2D`. -/
theorem isSaddleFixedPt2D_def (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) :
    IsSaddleFixedPt2D f s =
      (IsHyperbolicFixedPt2D f s ∧ ¬ IsAttractingFixedPt2D f s ∧ ¬ IsRepellingFixedPt2D f s) :=
  rfl

/-- Logical characterization of `Dynamics.IsSaddleFixedPt2D`. -/
@[simp, grind =]
theorem isSaddleFixedPt2D_iff {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsSaddleFixedPt2D f s ↔
      IsHyperbolicFixedPt2D f s ∧ ¬ IsAttractingFixedPt2D f s ∧ ¬ IsRepellingFixedPt2D f s :=
  Iff.rfl

private lemma charpoly_finTwo_roots_card (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.charpoly.roots.card = 2 := by
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma charpoly_finTwo_isRoot_iff_eq_of_two_distinct (A : Matrix (Fin 2) (Fin 2) ℂ)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) (h1 : A.charpoly.IsRoot μ₁) (h2 : A.charpoly.IsRoot μ₂)
    (μ : ℂ) : A.charpoly.IsRoot μ ↔ μ = μ₁ ∨ μ = μ₂ := by
  have hne0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hm1 : μ₁ ∈ A.charpoly.roots := (Polynomial.mem_roots hne0).mpr h1
  have hm2 : μ₂ ∈ A.charpoly.roots := (Polynomial.mem_roots hne0).mpr h2
  have hcard : A.charpoly.roots.card = 2 := charpoly_finTwo_roots_card A
  obtain ⟨r₁, r₂, hr⟩ := Multiset.card_eq_two.mp hcard
  have hmem : ∀ r, r ∈ A.charpoly.roots ↔ r = r₁ ∨ r = r₂ := fun r ↦ by
    rw [hr]
    simp
  have h1' : μ₁ = r₁ ∨ μ₁ = r₂ := (hmem μ₁).mp hm1
  have h2' : μ₂ = r₁ ∨ μ₂ = r₂ := (hmem μ₂).mp hm2
  rw [← Polynomial.mem_roots hne0, hmem μ]
  rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
  · exact (hne rfl).elim
  · tauto
  · tauto
  · exact (hne rfl).elim

/-- A differentiable fixed point `s` of `f : ℝ × ℝ → ℝ × ℝ` is a saddle point if and only if its
complexified Jacobian has one eigenvalue with modulus strictly less than `1` and one eigenvalue with
modulus strictly greater than `1`. -/
theorem isSaddleFixedPt2D_iff_exists_roots {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ} :
    IsSaddleFixedPt2D f s ↔
      IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
        (∃ μ₁ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ₁ ∧ ‖μ₁‖ < 1) ∧
        (∃ μ₂ : ℂ, ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ₂ ∧ 1 < ‖μ₂‖) := by
  let A := (jacobiMatrix2D f s).map (algebraMap ℝ ℂ)
  change IsSaddleFixedPt2D f s ↔
    IsFixedPt f s ∧ DifferentiableAt ℝ f s ∧
      (∃ μ₁ : ℂ, A.charpoly.IsRoot μ₁ ∧ ‖μ₁‖ < 1) ∧
      (∃ μ₂ : ℂ, A.charpoly.IsRoot μ₂ ∧ 1 < ‖μ₂‖)
  constructor
  · rintro ⟨⟨hf, hd, hhyp⟩, hnot_att, hnot_rep⟩
    have hnot_lt : ¬ ∀ μ : ℂ, A.charpoly.IsRoot μ → ‖μ‖ < 1 := fun hlt ↦
      hnot_att ⟨⟨hf, hd, hhyp⟩, hlt⟩
    have hnot_gt : ¬ ∀ μ : ℂ, A.charpoly.IsRoot μ → 1 < ‖μ‖ := fun hgt ↦
      hnot_rep ⟨⟨hf, hd, hhyp⟩, hgt⟩
    push Not at hnot_lt hnot_gt
    obtain ⟨μ₂, hμ₂, hle⟩ := hnot_lt
    obtain ⟨μ₁, hμ₁, hge⟩ := hnot_gt
    exact ⟨hf, hd, ⟨μ₁, hμ₁, lt_of_le_of_ne hge (hhyp μ₁ hμ₁)⟩,
      ⟨μ₂, hμ₂, lt_of_le_of_ne hle (hhyp μ₂ hμ₂).symm⟩⟩
  · rintro ⟨hf, hd, ⟨μ₁, hμ₁, hlt⟩, ⟨μ₂, hμ₂, hgt⟩⟩
    have hne : μ₁ ≠ μ₂ := fun heq ↦ by
      rw [heq] at hlt
      linarith
    have hhyp : IsHyperbolicFixedPt2D f s := by
      refine ⟨hf, hd, fun μ hμ ↦ ?_⟩
      rcases (charpoly_finTwo_isRoot_iff_eq_of_two_distinct A hne hμ₁ hμ₂ μ).mp hμ with rfl | rfl
      · exact hlt.ne
      · exact hgt.ne'
    refine ⟨hhyp, fun hatt ↦ ?_, fun hrep ↦ ?_⟩
    · have := hatt.2 μ₂ hμ₂
      linarith
    · have := hrep.2 μ₁ hμ₁
      linarith

end Papers.arxiv_2303_03884
