/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2305_18344.RadialAngularODE
public import Papers.arxiv_2305_18344.SpinConnection

/-!
# Dirac Operator, Separation of Variables, and Harmonic Spinors on LeBrun--Zhang Metrics

This module formalizes the Dirac operator, separation of variables, and explicit harmonic spinors
on scalar-flat LeBrun--Zhang metrics studied in Zhuohua Cai and Xiao Zhang, *The Dirac equation
on metrics of Eguchi-Hanson type* (`arXiv:2305.18344v1`).

## Main declarations

* `diracOp`, `IsHarmonicSpinor`, `harmonicSpinorDiffSubmodule`, `harmonicSpinorSectionSubmodule`,
  `IsParallelSpinor.isHarmonicSpinor`: the Dirac operator on `TauCeti.WithMetric (ehMetric ...)`
  and harmonic spinors.
* `diracCoeffF1`, `diracCoeffF2`, `diracOp_apply_0`–`3`, `diracOp_eq_zero_iff_DE1`: coordinate
  Dirac equations.
* `separatedSpinor`, `sepVecL`, `sepVecR`, `diracOp_separatedSpinor_eq_zero_iff_SE`,
  `sepVecL_eq_zero_and_sepVecR_eq_zero_of_SE`, `diracOp_separatedSpinor_eq_zero_iff_LR0`:
  separation of variables for spinor fields.
* `harmonicSpinorProfile`, `harmonicSpinorAnsatz`, `harmonicSpinorSection`,
  `spinorNormSq_harmonicSpinorAnsatz`, `spinorNorm_harmonicSpinorAnsatz`,
  `diracOp_harmonicSpinorAnsatz_eq_zero`, `isHarmonicSpinor_harmonicSpinorAnsatz`,
  `exists_nonzero_harmonicSpinor_lebrunZhang`: explicit harmonic spinor family.

## Source correspondence

* `main.tex` (`arXiv:2305.18344v1`, Section 4, lines 390–509):
  * `\label{DE1}` (lines 436–446): `diracCoeffF1`, `diracCoeffF2`, `diracOp_apply_0`–`3`,
    `diracOp_eq_zero_iff_DE1`.
  * `\label{ST}` (lines 449–463), `\label{SE}` (lines 465–467), `\label{LR0}` (lines 489–491):
    `separatedSpinor`, `sepVecL`, `sepVecR`, `diracOp_separatedSpinor_eq_zero_iff_SE`,
    `sepVecL_eq_zero_and_sepVecR_eq_zero_of_SE`, `diracOp_separatedSpinor_eq_zero_iff_LR0`.
  * Theorem 4.1 (`\label{Thm4.1}`, lines 398–509): `harmonicSpinorProfile`,
    `harmonicSpinorAnsatz`, `harmonicSpinorSection`, `diracOp_harmonicSpinorAnsatz_eq_zero`,
    `isHarmonicSpinor_harmonicSpinorAnsatz`, `exists_nonzero_harmonicSpinor_lebrunZhang`.
-/

public section

namespace Papers.arxiv_2305_18344

open Bundle FiberBundle
open scoped ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Dirac Operator and Harmonic Spinors -/

section DiracOperator

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- The Dirac operator `𝒟 Φ = ∑ k, eₖ · ∇_{eₖ} Φ` on `TauCeti.WithMetric (ehMetric ...)`. -/
def diracOp (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) : Fin 4 → ℂ :=
  ∑ k : Fin 4, cliffordAction k
    (spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos k x))

/-- Unapplied definitional unfolding of `diracOp`. -/
theorem diracOp_def (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    diracOp hr₀ hf_smooth hf_pos Φ = fun x ↦
      ∑ k : Fin 4, cliffordAction k
        (spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos k x)) := by
  rfl

/-- Evaluation of `diracOp` at a point `x`. -/
@[simp, grind =]
theorem diracOp_apply (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    diracOp hr₀ hf_smooth hf_pos Φ x =
      ∑ k : Fin 4, cliffordAction k
        (spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos k x)) := by
  rfl

/-- Matrix-vector form of `diracOp`. -/
theorem diracOp_eq_sum_gammaMat
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    diracOp hr₀ hf_smooth hf_pos Φ x =
      ∑ k : Fin 4, gammaMat k *ᵥ
        spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x (ehFrame hr₀ hf_smooth hf_pos k x) := by
  simp only [diracOp_apply, cliffordAction_apply]

/-- The Dirac operator vanishes on the zero spinor field. -/
theorem diracOp_zero (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    diracOp hr₀ hf_smooth hf_pos 0 x = 0 := by
  rw [diracOp_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : spinCovariantDerivative hr₀ hf_smooth hf_pos 0 x = 0 :=
    (isParallelSpinor_zero hr₀ hf_smooth hf_pos).covariantDerivative_eq_zero x
  rw [h0, zero_apply, map_zero]

private theorem mdifferentiableAt_trivial_section_local
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℂ))
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℂ) (E := Bundle.Trivial _ (Fin 4 → ℂ)) y (Φ y)) x := by
  rw [mdifferentiableAt_section]
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hΦ

/-- Additivity of `diracOp` on spinors differentiable at `x`. -/
theorem diracOp_add {Φ Ψ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x)
    (hΨ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Ψ x) :
    diracOp hr₀ hf_smooth hf_pos (Φ + Ψ) x =
      diracOp hr₀ hf_smooth hf_pos Φ x + diracOp hr₀ hf_smooth hf_pos Ψ x := by
  have hadd := (spinCovariantDerivative hr₀ hf_smooth hf_pos).isCovariantDerivativeOnUniv.add
    (mdifferentiableAt_trivial_section_local hr₀ hf_smooth hf_pos hΦ)
    (mdifferentiableAt_trivial_section_local hr₀ hf_smooth hf_pos hΨ) (Set.mem_univ x)
  change spinCovariantDerivative hr₀ hf_smooth hf_pos (Φ + Ψ) x =
    spinCovariantDerivative hr₀ hf_smooth hf_pos Φ x +
      spinCovariantDerivative hr₀ hf_smooth hf_pos Ψ x at hadd
  simp only [diracOp_apply, hadd, add_apply, map_add, Finset.sum_add_distrib]

/-- `ℂ`-homogeneity of `diracOp` on spinors differentiable at `x`. -/
theorem diracOp_smul_complex (z : ℂ)
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos (z • Φ) x = z • diracOp hr₀ hf_smooth hf_pos Φ x := by
  simp only [diracOp_apply, spinCovariantDerivative_smul_complex hr₀ hf_smooth hf_pos z hΦ,
    smul_apply, map_smul, ← Finset.smul_sum]

/-- A spinor field `Φ` is harmonic if it is differentiable and satisfies `𝒟 Φ = 0` everywhere. -/
def IsHarmonicSpinor
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) : Prop :=
  MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ ∧
    ∀ x, diracOp hr₀ hf_smooth hf_pos Φ x = 0

/-- Definitional characterization of `IsHarmonicSpinor`. -/
theorem isHarmonicSpinor_def
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ ↔
      MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ ∧
        ∀ x, diracOp hr₀ hf_smooth hf_pos Φ x = 0 := by
  rfl

/-- The zero spinor field is harmonic. -/
@[simp]
theorem isHarmonicSpinor_zero : IsHarmonicSpinor hr₀ hf_smooth hf_pos 0 :=
  ⟨mdifferentiable_const, diracOp_zero hr₀ hf_smooth hf_pos⟩

/-- Any harmonic spinor field is `MDifferentiable`. -/
theorem IsHarmonicSpinor.mdifferentiable
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ) :
    MDifferentiable 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ :=
  hΦ.1

/-- The Dirac operator vanishes everywhere on a harmonic spinor field. -/
theorem IsHarmonicSpinor.diracOp_eq_zero
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    diracOp hr₀ hf_smooth hf_pos Φ x = 0 :=
  hΦ.2 x

/-- The sum of two harmonic spinor fields is harmonic. -/
theorem IsHarmonicSpinor.add
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ Ψ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ)
    (hΨ : IsHarmonicSpinor hr₀ hf_smooth hf_pos Ψ) :
    IsHarmonicSpinor hr₀ hf_smooth hf_pos (Φ + Ψ) := by
  refine ⟨hΦ.1.add hΨ.1, fun x ↦ ?_⟩
  rw [diracOp_add hr₀ hf_smooth hf_pos (hΦ.1 x) (hΨ.1 x), hΦ.2 x, hΨ.2 x, add_zero]

/-- Any constant complex scalar multiple of a harmonic spinor field is harmonic. -/
theorem IsHarmonicSpinor.smul
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r} (z : ℂ)
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ) :
    IsHarmonicSpinor hr₀ hf_smooth hf_pos (z • Φ) := by
  have hsmul : (fun x ↦ z • Φ x) =
      fun x ↦ mulVecCLM (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (Φ x) := by
    ext x i
    simp [Matrix.smul_mulVec]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [show z • Φ = fun y ↦ mulVecCLM (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (Φ y) from hsmul]
    exact (mulVecCLM (z • (1 : Matrix (Fin 4) (Fin 4) ℂ))).mdifferentiableAt.comp x (hΦ.1 x)
  · rw [diracOp_smul_complex hr₀ hf_smooth hf_pos z (hΦ.1 x), hΦ.2 x, smul_zero]

/-- A smooth section of the spinor bundle is harmonic iff its Dirac image vanishes pointwise. -/
@[simp, grind =]
theorem isHarmonicSpinor_section_iff
    (Φ : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯) :
    IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ ↔ ∀ x, diracOp hr₀ hf_smooth hf_pos Φ x = 0 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun x ↦ ?_, h⟩⟩
  have hm := Φ.mdifferentiableAt (x := x)
  rw [mdifferentiableAt_section] at hm
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hm

/-- The `ℂ`-submodule of `MDifferentiable` harmonic spinors in `M → Fin 4 → ℂ`. -/
def harmonicSpinorDiffSubmodule :
    Submodule ℂ (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) where
  carrier := {Φ | IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ}
  zero_mem' := isHarmonicSpinor_zero hr₀ hf_smooth hf_pos
  add_mem' hΦ hΨ := hΦ.add hΨ
  smul_mem' z _ hΦ := hΦ.smul z

@[simp, grind =]
theorem mem_harmonicSpinorDiffSubmodule_iff
    (Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) :
    Φ ∈ harmonicSpinorDiffSubmodule hr₀ hf_smooth hf_pos ↔
      IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ := by
  rfl

/-- The `ℂ`-submodule of smooth harmonic spinor sections on `TauCeti.WithMetric (ehMetric ...)`. -/
def harmonicSpinorSectionSubmodule :
    Submodule ℂ Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯ where
  carrier := {Φ | ∀ x, diracOp hr₀ hf_smooth hf_pos Φ x = 0}
  zero_mem' x := by
    change diracOp hr₀ hf_smooth hf_pos
      (0 : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ) x = 0
    exact diracOp_zero hr₀ hf_smooth hf_pos x
  add_mem' {Φ Ψ} hΦ hΨ := (((isHarmonicSpinor_section_iff _ _ _ Φ).mpr hΦ).add
    ((isHarmonicSpinor_section_iff _ _ _ Ψ).mpr hΨ)).2
  smul_mem' z {Φ} hΦ := (((isHarmonicSpinor_section_iff _ _ _ Φ).mpr hΦ).smul z).2

@[simp, grind =]
theorem mem_harmonicSpinorSectionSubmodule_iff
    (Φ : Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) (Fin 4 → ℂ)⟯) :
    Φ ∈ harmonicSpinorSectionSubmodule hr₀ hf_smooth hf_pos ↔
      ∀ x, diracOp hr₀ hf_smooth hf_pos Φ x = 0 := by
  rfl

/-- Every parallel spinor is harmonic. -/
theorem IsParallelSpinor.isHarmonicSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} {hr₀ : 0 ≤ r₀}
    {hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)} {hf_pos : ∀ r, r₀ < r → 0 < f r}
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    (hΦ : IsParallelSpinor hr₀ hf_smooth hf_pos Φ) :
    IsHarmonicSpinor hr₀ hf_smooth hf_pos Φ := by
  refine ⟨hΦ.mdifferentiable, fun x ↦ ?_⟩
  rw [diracOp_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hΦ.covariantDerivative_eq_zero x, zero_apply, map_zero]

end DiracOperator

/-! ### 2. Coordinate Dirac Equations -/

section CoordinateDiracEquations

/-- First radial connection coefficient `F₁(r) = f(r)/r + f'(r)/2 - 1/(r f(r))`. -/
def diracCoeffF1 (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f r / r + deriv f r / 2 - 1 / (r * f r)

/-- Unapplied definitional unfolding of `diracCoeffF1`. -/
theorem diracCoeffF1_def (f : ℝ → ℝ) :
    diracCoeffF1 f = fun r ↦ f r / r + deriv f r / 2 - 1 / (r * f r) := by
  rfl

/-- Applied evaluation of `diracCoeffF1`. -/
@[simp, grind =]
theorem diracCoeffF1_apply (f : ℝ → ℝ) (r : ℝ) :
    diracCoeffF1 f r = f r / r + deriv f r / 2 - 1 / (r * f r) := by
  rfl

/-- Second radial connection coefficient `F₂(r) = 2 f(r)/r + f'(r)/2 + 1/(r f(r))`. -/
def diracCoeffF2 (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * f r / r + deriv f r / 2 + 1 / (r * f r)

/-- Unapplied definitional unfolding of `diracCoeffF2`. -/
theorem diracCoeffF2_def (f : ℝ → ℝ) :
    diracCoeffF2 f = fun r ↦ 2 * f r / r + deriv f r / 2 + 1 / (r * f r) := by
  rfl

/-- Applied evaluation of `diracCoeffF2`. -/
@[simp, grind =]
theorem diracCoeffF2_apply (f : ℝ → ℝ) (r : ℝ) :
    diracCoeffF2 f r = 2 * f r / r + deriv f r / 2 + 1 / (r * f r) := by
  rfl

private lemma exp_I_ofReal (ψ : ℝ) :
    Complex.exp (Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) + Complex.I * (Real.sin ψ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [mul_comm]

private lemma exp_neg_I_ofReal (ψ : ℝ) :
    Complex.exp (-Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) - Complex.I * (Real.sin ψ : ℂ) := by
  rw [show -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I by simp [mul_comm],
    Complex.exp_mul_I]
  simp [sub_eq_add_neg, mul_comm]

private lemma angular_plus_mvfderiv_comb
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) (j : Fin 4) :
    let p := ehCoord hr₀ hf_smooth hf_pos x
    let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
    Complex.I * mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) j -
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) j =
      (2 / (p 0 : ℂ)) * Complex.exp (Complex.I * (p 3 : ℂ)) *
        (D (Pi.single 1 1) j -
          Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) j +
          Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 3 1) j) := by
  rw [mvfderiv_ehFrame_1 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_2 hr₀ hf_smooth hf_pos hΦ]
  dsimp only
  rw [exp_I_ofReal]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma angular_minus_mvfderiv_comb
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) (j : Fin 4) :
    let p := ehCoord hr₀ hf_smooth hf_pos x
    let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
    Complex.I * mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) j +
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) j =
      -((2 / (p 0 : ℂ)) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
        (D (Pi.single 1 1) j +
          Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) j -
          Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 3 1) j)) := by
  rw [mvfderiv_ehFrame_1 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_2 hr₀ hf_smooth hf_pos hΦ]
  dsimp only
  rw [exp_neg_I_ofReal]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- Coordinate formula for component `0` of `diracOp Φ x`. -/
theorem diracOp_apply_0
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos Φ x 0 =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (f (p 0) : ℂ) * D (Pi.single 0 1) 2 +
        (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 2 +
        (diracCoeffF2 f (p 0) : ℂ) * Φ x 2 +
        (2 / (p 0 : ℂ)) * Complex.exp (Complex.I * (p 3 : ℂ)) *
          (D (Pi.single 1 1) 3 -
            Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 3 +
            Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 3 1) 3) := by
  rw [diracOp_eq_sum_gammaMat, Fin.sum_univ_four, cliffordSum_mulVec_apply_0]
  rw [spinCovariantDerivative_ehFrame_0_components, spinCovariantDerivative_ehFrame_1_components,
    spinCovariantDerivative_ehFrame_2_components, spinCovariantDerivative_ehFrame_3_components]
  dsimp only
  have hcomb := angular_plus_mvfderiv_comb hr₀ hf_smooth hf_pos hΦ 3
  dsimp only at hcomb
  rw [mvfderiv_ehFrame_0 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_3 hr₀ hf_smooth hf_pos hΦ]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val, Fin.isValue, Complex.real_smul,
    smul_eq_mul, diracCoeffF2_apply]
  have hre : Complex.I *
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) 3 +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) * (-2 * Complex.I * Φ x 2)) -
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) 3 +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) * (-2 * Φ x 2)) =
      (Complex.I * mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) 3 -
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) 3) +
        (2 * (f (ehCoord hr₀ hf_smooth hf_pos x 0) : ℂ) /
          (ehCoord hr₀ hf_smooth hf_pos x 0 : ℂ)) * Φ x 2 := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [show ∀ a b c d : ℂ, a + b - c + d = (a + d) + (b - c) by intros; ring, hre, hcomb]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Coordinate formula for component `1` of `diracOp Φ x`. -/
theorem diracOp_apply_1
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos Φ x 1 =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (f (p 0) : ℂ) * D (Pi.single 0 1) 3 -
        (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 3 +
        (diracCoeffF2 f (p 0) : ℂ) * Φ x 3 -
        (2 / (p 0 : ℂ)) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
          (D (Pi.single 1 1) 2 +
            Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 2 -
            Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 3 1) 2) := by
  rw [diracOp_eq_sum_gammaMat, Fin.sum_univ_four, cliffordSum_mulVec_apply_1]
  rw [spinCovariantDerivative_ehFrame_0_components, spinCovariantDerivative_ehFrame_1_components,
    spinCovariantDerivative_ehFrame_2_components, spinCovariantDerivative_ehFrame_3_components]
  dsimp only
  have hcomb := angular_minus_mvfderiv_comb hr₀ hf_smooth hf_pos hΦ 2
  dsimp only at hcomb
  rw [mvfderiv_ehFrame_0 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_3 hr₀ hf_smooth hf_pos hΦ]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val, Fin.isValue, Complex.real_smul,
    smul_eq_mul, diracCoeffF2_apply]
  have hre : Complex.I *
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) 2 +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) * (-2 * Complex.I * Φ x 3)) +
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) 2 +
        ((f (ehCoord hr₀ hf_smooth hf_pos x 0) /
          (2 * ehCoord hr₀ hf_smooth hf_pos x 0) : ℝ) : ℂ) * (2 * Φ x 3)) =
      (Complex.I * mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 1 x) 2 +
        mvfderiv 𝓘(ℝ, Fin 4 → ℝ) Φ x (ehFrame hr₀ hf_smooth hf_pos 2 x) 2) +
        (2 * (f (ehCoord hr₀ hf_smooth hf_pos x 0) : ℂ) /
          (ehCoord hr₀ hf_smooth hf_pos x 0 : ℂ)) * Φ x 3 := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [show ∀ a b c d : ℂ, a + b + c - d = (a - d) + (b + c) by intros; ring, hre, hcomb]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Coordinate formula for component `2` of `diracOp Φ x`. -/
theorem diracOp_apply_2
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos Φ x 2 =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (-((f (p 0) : ℂ) * D (Pi.single 0 1) 0 -
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 0 +
          (diracCoeffF1 f (p 0) : ℂ) * Φ x 0 -
          (2 / (p 0 : ℂ)) * Complex.exp (Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 1 -
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 1 +
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 1))) := by
  rw [diracOp_eq_sum_gammaMat, Fin.sum_univ_four, cliffordSum_mulVec_apply_2]
  rw [spinCovariantDerivative_ehFrame_0_components, spinCovariantDerivative_ehFrame_1_components,
    spinCovariantDerivative_ehFrame_2_components, spinCovariantDerivative_ehFrame_3_components]
  dsimp only
  have hcomb := angular_plus_mvfderiv_comb hr₀ hf_smooth hf_pos hΦ 1
  dsimp only at hcomb
  rw [mvfderiv_ehFrame_0 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_3 hr₀ hf_smooth hf_pos hΦ]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Complex.real_smul, smul_eq_mul, diracCoeffF1_apply, mul_zero, add_zero]
  rw [show ∀ a b c d : ℂ, -a + b - c + d = (-a + d) + (b - c) by intros; ring, hcomb]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Coordinate formula for component `3` of `diracOp Φ x`. -/
theorem diracOp_apply_3
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos Φ x 3 =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      (-((f (p 0) : ℂ) * D (Pi.single 0 1) 1 +
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 1 +
          (diracCoeffF1 f (p 0) : ℂ) * Φ x 1 +
          (2 / (p 0 : ℂ)) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 0 +
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 0 -
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 0))) := by
  rw [diracOp_eq_sum_gammaMat, Fin.sum_univ_four, cliffordSum_mulVec_apply_3]
  rw [spinCovariantDerivative_ehFrame_0_components, spinCovariantDerivative_ehFrame_1_components,
    spinCovariantDerivative_ehFrame_2_components, spinCovariantDerivative_ehFrame_3_components]
  dsimp only
  have hcomb := angular_minus_mvfderiv_comb hr₀ hf_smooth hf_pos hΦ 0
  dsimp only at hcomb
  rw [mvfderiv_ehFrame_0 hr₀ hf_smooth hf_pos hΦ, mvfderiv_ehFrame_3 hr₀ hf_smooth hf_pos hΦ]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Complex.real_smul, smul_eq_mul, diracCoeffF1_apply, mul_zero, add_zero]
  rw [show ∀ a b c d : ℂ, -a + b + c - d = (-a - d) + (b + c) by intros; ring, hcomb]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Equivalence between `diracOp Φ x = 0` and the four coordinate Dirac PDEs. -/
theorem diracOp_eq_zero_iff_DE1
    {Φ : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) Φ x) :
    diracOp hr₀ hf_smooth hf_pos Φ x = 0 ↔
      let p := ehCoord hr₀ hf_smooth hf_pos x
      let D := fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos Φ) p
      ((f (p 0) : ℂ) * D (Pi.single 0 1) 0 -
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 0 +
          (diracCoeffF1 f (p 0) : ℂ) * Φ x 0 -
          (2 / (p 0 : ℂ)) * Complex.exp (Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 1 -
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 1 +
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 1) = 0) ∧
      ((f (p 0) : ℂ) * D (Pi.single 0 1) 1 +
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 1 +
          (diracCoeffF1 f (p 0) : ℂ) * Φ x 1 +
          (2 / (p 0 : ℂ)) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 0 +
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 0 -
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 0) = 0) ∧
      ((f (p 0) : ℂ) * D (Pi.single 0 1) 2 +
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 2 +
          (diracCoeffF2 f (p 0) : ℂ) * Φ x 2 +
          (2 / (p 0 : ℂ)) * Complex.exp (Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 3 -
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 3 +
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 3) = 0) ∧
      ((f (p 0) : ℂ) * D (Pi.single 0 1) 3 -
          (2 * Complex.I / ((p 0 : ℂ) * (f (p 0) : ℂ))) * D (Pi.single 3 1) 3 +
          (diracCoeffF2 f (p 0) : ℂ) * Φ x 3 -
          (2 / (p 0 : ℂ)) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
            (D (Pi.single 1 1) 2 +
              Complex.I * ((1 / Real.sin (p 1) : ℝ) : ℂ) * D (Pi.single 2 1) 2 -
              Complex.I * ((Real.cos (p 1) / Real.sin (p 1) : ℝ) : ℂ) *
                D (Pi.single 3 1) 2) = 0) := by
  have hfun : diracOp hr₀ hf_smooth hf_pos Φ x = 0 ↔
      diracOp hr₀ hf_smooth hf_pos Φ x 2 = 0 ∧ diracOp hr₀ hf_smooth hf_pos Φ x 3 = 0 ∧
      diracOp hr₀ hf_smooth hf_pos Φ x 0 = 0 ∧ diracOp hr₀ hf_smooth hf_pos Φ x 1 = 0 := by
    rw [funext_iff]
    refine ⟨fun h ↦ ⟨h 2, h 3, h 0, h 1⟩, fun ⟨h2, h3, h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hfun, diracOp_apply_0 hr₀ hf_smooth hf_pos hΦ, diracOp_apply_1 hr₀ hf_smooth hf_pos hΦ,
    diracOp_apply_2 hr₀ hf_smooth hf_pos hΦ, diracOp_apply_3 hr₀ hf_smooth hf_pos hΦ]
  simp only [neg_eq_zero]

end CoordinateDiracEquations

/-! ### 3. Separation of Variables -/

section SeparationOfVariables

/-- Separated-variable spinor ansatz in `(r, θ, φ, ψ)` with `(d, m, n)` Fourier phases. -/
def separatedSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) : Fin 4 → ℂ :=
  let p := ehCoord hr₀ hf_smooth hf_pos x
  Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ)) •
    ![Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
        h (p 0) (p 1) 0,
      Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
        h (p 0) (p 1) 1,
      Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
        h (p 0) (p 1) 2,
      Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
        h (p 0) (p 1) 3]

/-- Unapplied definitional unfolding of `separatedSpinor`. -/
theorem separatedSpinor_def
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) :
    separatedSpinor hr₀ hf_smooth hf_pos d m n h = fun x ↦
      let p := ehCoord hr₀ hf_smooth hf_pos x
      Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ)) •
        ![Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 0,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 1,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 2,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 3] := by
  rfl

/-- Evaluation of `separatedSpinor` at `x`. -/
@[simp, grind =]
theorem separatedSpinor_apply
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    separatedSpinor hr₀ hf_smooth hf_pos d m n h x =
      let p := ehCoord hr₀ hf_smooth hf_pos x
      Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ)) •
        ![Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 0,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 1,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 2,
          Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ)) *
            h (p 0) (p 1) 3] := by
  rfl

/-- Left-hand separation vector `\vec{L}(r, θ)` in the separated Dirac system. -/
def sepVecL (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) (r θ : ℝ) : Fin 4 → ℂ :=
  ![((r * f r / 2 : ℝ) : ℂ) *
      (deriv (fun t ↦ h t θ 0) r +
        ((((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2) + 1 / r +
            deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 0),
    deriv (fun t ↦ h r t 0) θ -
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
          (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) * h r θ 0,
    -((r * f r / 2 : ℝ) : ℂ) *
      (deriv (fun t ↦ h t θ 2) r +
        ((-((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2)) + 2 / r +
            deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 2),
    deriv (fun t ↦ h r t 2) θ -
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
          (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) * h r θ 2]

/-- Unapplied definitional unfolding of `sepVecL`. -/
theorem sepVecL_def (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) :
    sepVecL f d m n h = fun r θ ↦
      ![((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 0) r +
            ((((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2) + 1 / r +
                deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 0),
        deriv (fun t ↦ h r t 0) θ -
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 0,
        -((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 2) r +
            ((-((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2)) + 2 / r +
                deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 2),
        deriv (fun t ↦ h r t 2) θ -
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 2] := by
  rfl

/-- Evaluation of `sepVecL`. -/
@[simp, grind =]
theorem sepVecL_apply (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) (r θ : ℝ) :
    sepVecL f d m n h r θ =
      ![((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 0) r +
            ((((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2) + 1 / r +
                deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 0),
        deriv (fun t ↦ h r t 0) θ -
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 0,
        -((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 2) r +
            ((-((d : ℝ) * (2 * (m : ℝ) + 1) / (2 * r * f r ^ 2)) + 2 / r +
                deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 2),
        deriv (fun t ↦ h r t 2) θ -
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 2] := by
  rfl

/-- Right-hand separation vector `\vec{R}(r, θ)` in the separated Dirac system. -/
def sepVecR (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) (r θ : ℝ) : Fin 4 → ℂ :=
  ![deriv (fun t ↦ h r t 1) θ +
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
          (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) * h r θ 1,
    -((r * f r / 2 : ℝ) : ℂ) *
      (deriv (fun t ↦ h t θ 1) r +
        ((-((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2)) + 1 / r +
            deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 1),
    deriv (fun t ↦ h r t 3) θ +
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
          (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) * h r θ 3,
    ((r * f r / 2 : ℝ) : ℂ) *
      (deriv (fun t ↦ h t θ 3) r +
        ((((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2) + 2 / r +
            deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 3)]

/-- Unapplied definitional unfolding of `sepVecR`. -/
theorem sepVecR_def (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) :
    sepVecR f d m n h = fun r θ ↦
      ![deriv (fun t ↦ h r t 1) θ +
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 1,
        -((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 1) r +
            ((-((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2)) + 1 / r +
                deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 1),
        deriv (fun t ↦ h r t 3) θ +
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 3,
        ((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 3) r +
            ((((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2) + 2 / r +
                deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 3)] := by
  rfl

/-- Evaluation of `sepVecR`. -/
@[simp, grind =]
theorem sepVecR_apply (f : ℝ → ℝ) (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ) (r θ : ℝ) :
    sepVecR f d m n h r θ =
      ![deriv (fun t ↦ h r t 1) θ +
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 1,
        -((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 1) r +
            ((-((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2)) + 1 / r +
                deriv f r / (2 * f r) - 1 / (r * f r ^ 2) : ℝ) : ℂ) * h r θ 1),
        deriv (fun t ↦ h r t 3) θ +
          ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
              (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ) : ℝ) : ℂ) *
            h r θ 3,
        ((r * f r / 2 : ℝ) : ℂ) *
          (deriv (fun t ↦ h t θ 3) r +
            ((((d : ℝ) * (2 * (m : ℝ) - 1) / (2 * r * f r ^ 2) + 2 / r +
                deriv f r / (2 * f r) + 1 / (r * f r ^ 2) : ℝ) : ℂ)) * h r θ 3)] := by
  rfl

private def sepMode (cφ cψ : ℝ) (u : ℝ → ℝ → ℂ) (q : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((cφ * q 2 : ℝ) : ℂ)) *
    (Complex.exp (Complex.I * ((cψ * q 3 : ℝ) : ℂ)) * u (q 0) (q 1))

private lemma hasFDerivAt_sepMode (cφ cψ : ℝ) (u : ℝ → ℝ → ℂ) (p : Fin 4 → ℝ)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (p 0, p 1)) :
    let L2 : (Fin 4 → ℝ) →L[ℝ] ℂ :=
      (Complex.I * (cφ : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2))
    let L3 : (Fin 4 → ℝ) →L[ℝ] ℂ :=
      (Complex.I * (cψ : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 3))
    let L01 : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
    let Lu : (Fin 4 → ℝ) →L[ℝ] ℂ := (fderiv ℝ (Function.uncurry u) (p 0, p 1)).comp L01
    let eφ := Complex.exp (Complex.I * ((cφ * p 2 : ℝ) : ℂ))
    let eψ := Complex.exp (Complex.I * ((cψ * p 3 : ℝ) : ℂ))
    HasFDerivAt (sepMode cφ cψ u)
      (eφ • (eψ • Lu + u (p 0) (p 1) • (eψ • L3)) + (eψ * u (p 0) (p 1)) • (eφ • L2)) p := by
  intro L2 L3 L01 Lu eφ eψ
  have h2 : (fun q : Fin 4 → ℝ ↦ Complex.I * ((cφ * q 2 : ℝ) : ℂ)) = L2 := by
    ext q; simp [L2, mul_assoc]
  have h3 : (fun q : Fin 4 → ℝ ↦ Complex.I * ((cψ * q 3 : ℝ) : ℂ)) = L3 := by
    ext q; simp [L3, mul_assoc]
  have hf1 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((cφ * q 2 : ℝ) : ℂ)))
      (eφ • L2) p := by
    have heq : (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((cφ * q 2 : ℝ) : ℂ))) =
        fun q ↦ Complex.exp (L2 q) := by
      ext q; simp [L2, mul_assoc]
    have heφ : Complex.exp (L2 p) = eφ := by simp [L2, eφ, mul_assoc]
    rw [heq, ← heφ]; exact L2.hasFDerivAt.cexp
  have hf2 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((cψ * q 3 : ℝ) : ℂ)))
      (eψ • L3) p := by
    have heq : (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((cψ * q 3 : ℝ) : ℂ))) =
        fun q ↦ Complex.exp (L3 q) := by
      ext q; simp [L3, mul_assoc]
    have heψ : Complex.exp (L3 p) = eψ := by simp [L3, eψ, mul_assoc]
    rw [heq, ← heψ]; exact L3.hasFDerivAt.cexp
  have hf3 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ u (q 0) (q 1)) Lu p := by
    change HasFDerivAt (Function.uncurry u ∘ L01)
      ((fderiv ℝ (Function.uncurry u) (L01 p)).comp L01) p
    exact hu.hasFDerivAt.comp p L01.hasFDerivAt
  exact hf1.mul (hf2.mul hf3)

private lemma deriv_fst_eq_fderiv (u : ℝ → ℝ → ℂ) (r θ : ℝ)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, θ)) :
    fderiv ℝ (Function.uncurry u) (r, θ) (1, 0) = deriv (fun t ↦ u t θ) r := by
  have hγ : HasDerivAt (fun t : ℝ ↦ (t, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  exact (hu.hasFDerivAt.comp_hasDerivAt r hγ).deriv.symm

private lemma deriv_snd_eq_fderiv (u : ℝ → ℝ → ℂ) (r θ : ℝ)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, θ)) :
    fderiv ℝ (Function.uncurry u) (r, θ) (0, 1) = deriv (fun t ↦ u r t) θ := by
  have hγ : HasDerivAt (fun t : ℝ ↦ (r, t)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  exact (hu.hasFDerivAt.comp_hasDerivAt θ hγ).deriv.symm

private lemma fderiv_sepMode_single (cφ cψ : ℝ) (u : ℝ → ℝ → ℂ) (p : Fin 4 → ℝ)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (p 0, p 1)) :
    let eφ := Complex.exp (Complex.I * ((cφ * p 2 : ℝ) : ℂ))
    let eψ := Complex.exp (Complex.I * ((cψ * p 3 : ℝ) : ℂ))
    (fderiv ℝ (sepMode cφ cψ u) p (Pi.single 0 1) = eφ * eψ * deriv (fun t ↦ u t (p 1)) (p 0)) ∧
    (fderiv ℝ (sepMode cφ cψ u) p (Pi.single 1 1) = eφ * eψ * deriv (fun t ↦ u (p 0) t) (p 1)) ∧
    (fderiv ℝ (sepMode cφ cψ u) p (Pi.single 2 1) = (Complex.I * (cφ : ℂ)) * sepMode cφ cψ u p) ∧
    (fderiv ℝ (sepMode cφ cψ u) p (Pi.single 3 1) =
      (Complex.I * (cψ : ℂ)) * sepMode cφ cψ u p) := by
  rw [(hasFDerivAt_sepMode cφ cψ u p hu).fderiv]
  have h0 := deriv_fst_eq_fderiv u (p 0) (p 1) hu
  have h1 := deriv_snd_eq_fderiv u (p 0) (p 1) hu
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sepMode, h0, h1, ← Prod.zero_eq_mk, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc]

private def sepPsiCoeff (d : ℕ) (m : ℤ) (i : Fin 4) : ℝ :=
  match i with
  | 0 => (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)
  | 1 => (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)
  | 2 => (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)
  | 3 => (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)

private lemma coordSpinor_separatedSpinor_eventuallyEq
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    coordSpinor hr₀ hf_smooth hf_pos (separatedSpinor hr₀ hf_smooth hf_pos d m n h) =ᶠ[𝓝
      (ehCoord hr₀ hf_smooth hf_pos x)]
      fun q (i : Fin 4) ↦ sepMode ((n : ℝ) + 1 / 2) (sepPsiCoeff d m i) (fun r θ ↦ h r θ i) q := by
  filter_upwards [(coordDomain r₀).isOpen.mem_nhds (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)]
    with q hq
  classical
  rw [coordSpinor_def]
  split_ifs with hq'
  · rw [separatedSpinor_apply, ehCoord_toWithMetric]
    ext i
    fin_cases i <;> simp [sepMode, sepPsiCoeff, mul_assoc]
  · exact absurd hq hq'

private lemma differentiableAt_uncurry_proj {h : ℝ → ℝ → Fin 4 → ℂ} {r θ : ℝ}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (r, θ)) (i : Fin 4) :
    DifferentiableAt ℝ (Function.uncurry fun a b ↦ h a b i) (r, θ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i).differentiableAt.comp
    (r, θ) hh

/-- Differentiability of `separatedSpinor` at `x` from differentiability of `h` at `(r, θ)`. -/
theorem mdifferentiableAt_separatedSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {d : ℕ} {m n : ℤ} {h : ℝ → ℝ → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hh : DifferentiableAt ℝ (Function.uncurry h)
      (ehCoord hr₀ hf_smooth hf_pos x 0, ehCoord hr₀ hf_smooth hf_pos x 1)) :
    MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ)
      (separatedSpinor hr₀ hf_smooth hf_pos d m n h) x := by
  let p := ehCoord hr₀ hf_smooth hf_pos x
  have hdiff_modes : DifferentiableAt ℝ
      (fun q (i : Fin 4) ↦ sepMode ((n : ℝ) + 1 / 2) (sepPsiCoeff d m i)
        (fun r θ ↦ h r θ i) q) p := by
    rw [differentiableAt_pi]
    intro i
    exact (hasFDerivAt_sepMode _ _ _ p (differentiableAt_uncurry_proj hh i)).differentiableAt
  have hdiff_cs : DifferentiableAt ℝ
      (coordSpinor hr₀ hf_smooth hf_pos (separatedSpinor hr₀ hf_smooth hf_pos d m n h)) p :=
    hdiff_modes.congr_of_eventuallyEq
      (coordSpinor_separatedSpinor_eventuallyEq hr₀ hf_smooth hf_pos d m n h x)
  have hcomp : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ)
      (coordSpinor hr₀ hf_smooth hf_pos (separatedSpinor hr₀ hf_smooth hf_pos d m n h) ∘
        ehCoord hr₀ hf_smooth hf_pos) x :=
    hdiff_cs.mdifferentiableAt.comp x
      ((contMDiff_ehCoord hr₀ hf_smooth hf_pos).mdifferentiableAt (by simp))
  rwa [coordSpinor_comp_ehCoord] at hcomp

private lemma fderiv_coordSpinor_separatedSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) {h : ℝ → ℝ → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hh : DifferentiableAt ℝ (Function.uncurry h)
      (ehCoord hr₀ hf_smooth hf_pos x 0, ehCoord hr₀ hf_smooth hf_pos x 1))
    (k i : Fin 4) :
    let p := ehCoord hr₀ hf_smooth hf_pos x
    let eφ := Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ))
    let eψ := Complex.exp (Complex.I * ((sepPsiCoeff d m i * p 3 : ℝ) : ℂ))
    fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos
      (separatedSpinor hr₀ hf_smooth hf_pos d m n h)) p (Pi.single k 1) i =
      match k with
      | 0 => eφ * eψ * deriv (fun t ↦ h t (p 1) i) (p 0)
      | 1 => eφ * eψ * deriv (fun t ↦ h (p 0) t i) (p 1)
      | 2 => (Complex.I * (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) *
          separatedSpinor hr₀ hf_smooth hf_pos d m n h x i
      | 3 => (Complex.I * (sepPsiCoeff d m i : ℂ)) *
          separatedSpinor hr₀ hf_smooth hf_pos d m n h x i := by
  dsimp only
  let p := ehCoord hr₀ hf_smooth hf_pos x
  have hev : fderiv ℝ (coordSpinor hr₀ hf_smooth hf_pos
      (separatedSpinor hr₀ hf_smooth hf_pos d m n h)) p =
      fderiv ℝ (fun q (j : Fin 4) ↦ sepMode ((n : ℝ) + 1 / 2) (sepPsiCoeff d m j)
        (fun r θ ↦ h r θ j) q) p :=
    (coordSpinor_separatedSpinor_eventuallyEq hr₀ hf_smooth hf_pos d m n h x).fderiv_eq
  have hdiff_i : ∀ j : Fin 4, DifferentiableAt ℝ
      (fun q ↦ sepMode ((n : ℝ) + 1 / 2) (sepPsiCoeff d m j) (fun r θ ↦ h r θ j) q) p :=
    fun j ↦ (hasFDerivAt_sepMode _ _ _ p (differentiableAt_uncurry_proj hh j)).differentiableAt
  rw [hev, fderiv_pi hdiff_i, ContinuousLinearMap.pi_apply]
  have hsingle := fderiv_sepMode_single ((n : ℝ) + 1 / 2) (sepPsiCoeff d m i)
    (fun r θ ↦ h r θ i) p (differentiableAt_uncurry_proj hh i)
  have hval : sepMode ((n : ℝ) + 1 / 2) (sepPsiCoeff d m i) (fun r θ ↦ h r θ i) p =
      separatedSpinor hr₀ hf_smooth hf_pos d m n h x i := by
    rw [separatedSpinor_apply]
    fin_cases i <;> simp [sepMode, sepPsiCoeff, p, mul_assoc]
  fin_cases k
  · simpa using hsingle.1
  · simpa using hsingle.2.1
  · exact hsingle.2.2.1.trans (congrArg _ hval)
  · exact hsingle.2.2.2.trans (congrArg _ hval)

private lemma sep_iff_vec4 {A₁ A₂ A₃ A₄ : Prop} {u v : Fin 4 → ℂ} {c : ℂ}
    (h₀ : A₁ ↔ c * u 0 = v 0) (h₁ : A₂ ↔ c * u 1 = v 1)
    (h₂ : A₃ ↔ c * u 2 = v 2) (h₃ : A₄ ↔ c * u 3 = v 3) :
    (A₁ ∧ A₂ ∧ A₃ ∧ A₄) ↔ c • u = v := by
  rw [funext_iff]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨a, b, c', d⟩ i ↦ ?_, fun h ↦ ⟨h₀.2 (h 0), h₁.2 (h 1), h₂.2 (h 2), h₃.2 (h 3)⟩⟩
  fin_cases i
  · exact h₀.1 a
  · exact h₁.1 b
  · exact h₂.1 c'
  · exact h₃.1 d

private lemma eq_zero_iff_eq_of_mul_sub {a c l r : ℂ} (hc : c ≠ 0) (h : a = c * (l - r)) :
    a = 0 ↔ l = r := by
  rw [h, mul_eq_zero, or_iff_right hc, sub_eq_zero]

private lemma eq_zero_iff_eq_of_neg_mul_sub {a c l r : ℂ} (hc : c ≠ 0)
    (h : a = -(c * (l - r))) : a = 0 ↔ l = r := by
  rw [h, neg_eq_zero, mul_eq_zero, or_iff_right hc, sub_eq_zero]

/-- Separation-of-variables equivalence `e^{i (d/2 - 1) ψ} \vec{L}(r, θ) = \vec{R}(r, θ)`. -/
theorem diracOp_separatedSpinor_eq_zero_iff_SE
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) {h : ℝ → ℝ → Fin 4 → ℂ}
    {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hh : DifferentiableAt ℝ (Function.uncurry h)
      (ehCoord hr₀ hf_smooth hf_pos x 0, ehCoord hr₀ hf_smooth hf_pos x 1)) :
    diracOp hr₀ hf_smooth hf_pos (separatedSpinor hr₀ hf_smooth hf_pos d m n h) x = 0 ↔
      Complex.exp (Complex.I * ((((d : ℝ) / 2 - 1 : ℝ) *
        ehCoord hr₀ hf_smooth hf_pos x 3 : ℝ) : ℂ)) •
          sepVecL f d m n h (ehCoord hr₀ hf_smooth hf_pos x 0)
            (ehCoord hr₀ hf_smooth hf_pos x 1) =
        sepVecR f d m n h (ehCoord hr₀ hf_smooth hf_pos x 0)
          (ehCoord hr₀ hf_smooth hf_pos x 1) := by
  have hΦ := mdifferentiableAt_separatedSpinor hr₀ hf_smooth hf_pos (d := d) (m := m) (n := n) hh
  rw [diracOp_eq_zero_iff_DE1 hr₀ hf_smooth hf_pos hΦ]
  dsimp only
  set p := ehCoord hr₀ hf_smooth hf_pos x
  have hp := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hr_pos : 0 < p 0 := coordDomain_r_pos hr₀ hp
  have hf_p : 0 < f (p 0) := hf_pos (p 0) ((mem_coordDomain_iff r₀ p).1 hp).1
  have hr_ne : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hf_ne : (f (p 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_p.ne'
  have hd_i (k i : Fin 4) := fderiv_coordSpinor_separatedSpinor hr₀ hf_smooth hf_pos d m n hh k i
  dsimp only at hd_i
  set Eφ := Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ))
  set Ep := Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) * p 3 : ℝ) : ℂ))
  set Em := Complex.exp (Complex.I * ((((d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) * p 3 : ℝ) : ℂ))
  set Eψ := Complex.exp (Complex.I * (p 3 : ℂ))
  set Ed := Complex.exp (Complex.I * ((((d : ℝ) / 2 - 1 : ℝ) * p 3 : ℝ) : ℂ))
  have hrel1 : Ep = Eψ * Em * Ed := by
    simp only [Ep, Eψ, Em, Ed, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrel2 : Complex.exp (-Complex.I * (p 3 : ℂ)) * Ep = Em * Ed := by
    simp only [Ep, Em, Ed, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpull (X Y A B C D : ℂ) :
      2 / (p 0 : ℂ) * Complex.exp (-Complex.I * (p 3 : ℂ)) *
          (Eφ * Ep * X + A * (B * (Eφ * Ep * Y)) - C * (D * (Eφ * Ep * Y))) =
        2 / (p 0 : ℂ) * Eφ * Em * Ed * (X + A * (B * Y) - C * (D * Y)) := by
    calc _ = 2 / (p 0 : ℂ) * Eφ * (Complex.exp (-Complex.I * (p 3 : ℂ)) * Ep) *
          (X + A * (B * Y) - C * (D * Y)) := by ring
      _ = _ := by rw [hrel2]; ring
  have hΦ0 : separatedSpinor hr₀ hf_smooth hf_pos d m n h x 0 = Eφ * Ep * h (p 0) (p 1) 0 := by
    simp [separatedSpinor_apply, Eφ, Ep, p, mul_assoc]
  have hΦ1 : separatedSpinor hr₀ hf_smooth hf_pos d m n h x 1 = Eφ * Em * h (p 0) (p 1) 1 := by
    simp [separatedSpinor_apply, Eφ, Em, p, mul_assoc]
  have hΦ2 : separatedSpinor hr₀ hf_smooth hf_pos d m n h x 2 = Eφ * Ep * h (p 0) (p 1) 2 := by
    simp [separatedSpinor_apply, Eφ, Ep, p, mul_assoc]
  have hΦ3 : separatedSpinor hr₀ hf_smooth hf_pos d m n h x 3 = Eφ * Em * h (p 0) (p 1) 3 := by
    simp [separatedSpinor_apply, Eφ, Em, p, mul_assoc]
  have hc1_ne : (2 / (p 0 : ℂ)) * Eφ * Eψ * Em ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero hr_ne)
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hc2_ne : (2 / (p 0 : ℂ)) * Eφ * Em ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero hr_ne) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hd0 := hd_i 0 0; have hd1 := hd_i 1 0; have hd2 := hd_i 2 0; have hd3 := hd_i 3 0
  have he0 := hd_i 0 1; have he1 := hd_i 1 1; have he2 := hd_i 2 1; have he3 := hd_i 3 1
  have hf0 := hd_i 0 2; have hf1 := hd_i 1 2; have hf2 := hd_i 2 2; have hf3 := hd_i 3 2
  have hg0 := hd_i 0 3; have hg1 := hd_i 1 3; have hg2 := hd_i 2 3; have hg3 := hd_i 3 3
  dsimp only [sepPsiCoeff] at hd0 hd1 hd2 hd3 he0 he1 he2 he3 hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3
  change _ = Eφ * Ep * deriv (fun t ↦ h t (p 1) 0) (p 0) at hd0
  change _ = Eφ * Ep * deriv (fun t ↦ h (p 0) t 0) (p 1) at hd1
  change _ = Eφ * Em * deriv (fun t ↦ h t (p 1) 1) (p 0) at he0
  change _ = Eφ * Em * deriv (fun t ↦ h (p 0) t 1) (p 1) at he1
  change _ = Eφ * Ep * deriv (fun t ↦ h t (p 1) 2) (p 0) at hf0
  change _ = Eφ * Ep * deriv (fun t ↦ h (p 0) t 2) (p 1) at hf1
  change _ = Eφ * Em * deriv (fun t ↦ h t (p 1) 3) (p 0) at hg0
  change _ = Eφ * Em * deriv (fun t ↦ h (p 0) t 3) (p 1) at hg1
  rw [hΦ0] at hd2 hd3; rw [hΦ1] at he2 he3; rw [hΦ2] at hf2 hf3; rw [hΦ3] at hg2 hg3
  rw [hd0, hd1, hd2, hd3, he0, he1, he2, he3, hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3,
    hΦ0, hΦ1, hΦ2, hΦ3]
  refine sep_iff_vec4 ?_ ?_ ?_ ?_
  · refine eq_zero_iff_eq_of_mul_sub hc1_ne ?_
    rw [sepVecL_apply, sepVecR_apply, diracCoeffF1_apply, hrel1]
    simp only [Matrix.cons_val_zero]
    push_cast; field_simp [hr_ne, hf_ne]; ring_nf; simp only [hI]; ring
  · refine eq_zero_iff_eq_of_mul_sub hc2_ne ?_
    rw [sepVecL_apply, sepVecR_apply, diracCoeffF1_apply, hpull]
    simp only [Matrix.cons_val_one]
    push_cast; field_simp [hr_ne, hf_ne]; ring_nf; simp only [hI]; ring
  · refine eq_zero_iff_eq_of_neg_mul_sub hc1_ne ?_
    rw [sepVecL_apply, sepVecR_apply, diracCoeffF2_apply, hrel1]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; field_simp [hr_ne, hf_ne]; ring_nf; simp only [hI]; ring
  · refine eq_zero_iff_eq_of_neg_mul_sub hc2_ne ?_
    rw [sepVecL_apply, sepVecR_apply, diracCoeffF2_apply, hpull]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast; field_simp [hr_ne, hf_ne]; ring_nf; simp only [hI]; ring

/-- When `d > 2`, the `ψ`-dependent phase separation forces `\vec{L} = 0` and `\vec{R} = 0`. -/
theorem sepVecL_eq_zero_and_sepVecR_eq_zero_of_SE
    {d : ℕ} (hd : 2 < d) {L R : Fin 4 → ℂ}
    (hSE : ∀ ψ : ℝ,
      Complex.exp (Complex.I * ((((d : ℝ) / 2 - 1 : ℝ) * ψ : ℝ) : ℂ)) • L = R) :
    L = 0 ∧ R = 0 := by
  have hd_ne : (d : ℝ) / 2 - 1 ≠ 0 := by
    have hd2 : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  have h0 : L = R := by
    simpa using hSE 0
  have hpi : -L = R := by
    have h1 := hSE (Real.pi / ((d : ℝ) / 2 - 1))
    rw [mul_div_cancel₀ _ hd_ne, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      neg_one_smul] at h1
    exact h1
  have hL : L = 0 := by
    ext i
    have h0i := congrFun h0 i
    have hpii : -L i = R i := congrFun hpi i
    simp only [Pi.zero_apply]
    linear_combination (h0i - hpii) / 2
  refine ⟨hL, ?_⟩
  rw [← h0, hL]

/-- When `d > 2`, `diracOp (separatedSpinor ... h) = 0` globally iff `\vec{L} = 0 ∧ \vec{R} = 0`. -/
theorem diracOp_separatedSpinor_eq_zero_iff_LR0
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    {d : ℕ} (hd : 2 < d) (m n : ℤ) {h : ℝ → ℝ → Fin 4 → ℂ}
    (hh : ∀ r θ, r₀ < r → 0 < θ → θ < Real.pi →
      DifferentiableAt ℝ (Function.uncurry h) (r, θ)) :
    (∀ x, diracOp hr₀ hf_smooth hf_pos
        (separatedSpinor hr₀ hf_smooth hf_pos d m n h) x = 0) ↔
      (∀ r θ, r₀ < r → 0 < θ → θ < Real.pi →
        sepVecL f d m n h r θ = 0 ∧ sepVecR f d m n h r θ = 0) := by
  constructor
  · intro hdir r θ hr hθ0 hθpi
    refine sepVecL_eq_zero_and_sepVecR_eq_zero_of_SE hd fun ψ ↦ ?_
    let p : Fin 4 → ℝ := ![r, θ, 0, ψ]
    have hp : p ∈ coordDomain r₀ := (mem_coordDomain_iff r₀ p).2 ⟨hr, hθ0, hθpi⟩
    let x := TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) ⟨p, hp⟩
    have hx : ehCoord hr₀ hf_smooth hf_pos x = p := ehCoord_toWithMetric _ _ _ _
    have hhx : DifferentiableAt ℝ (Function.uncurry h)
        (ehCoord hr₀ hf_smooth hf_pos x 0, ehCoord hr₀ hf_smooth hf_pos x 1) := by
      simpa [hx, p] using hh r θ hr hθ0 hθpi
    have hSE := (diracOp_separatedSpinor_eq_zero_iff_SE hr₀ hf_smooth hf_pos d m n hhx).1
      (hdir x)
    simpa [hx, p] using hSE
  · intro hLR x
    have hp := (mem_coordDomain_iff r₀ _).1 (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)
    have hhx := hh _ _ hp.1 hp.2.1 hp.2.2
    rw [diracOp_separatedSpinor_eq_zero_iff_SE hr₀ hf_smooth hf_pos d m n hhx]
    obtain ⟨hL, hR⟩ := hLR _ _ hp.1 hp.2.1 hp.2.2
    rw [hL, hR, smul_zero]

end SeparationOfVariables

/-! ### 4. Explicit Harmonic Spinors on LeBrun--Zhang Metrics -/

section Theorem4_1

/-- Radial-angular profile `h(r, θ)` formed from `Cᵢ uᵢ(r) vᵢ(θ)` (`i = 0..3`). -/
def harmonicSpinorProfile (d : ℕ) (m n : ℤ) (r₀ : ℝ) (C : Fin 4 → ℂ) (r θ : ℝ) : Fin 4 → ℂ :=
  ![C 0 * (radU1 d m r₀ r : ℂ) * (angV1 d m n θ : ℂ),
    C 1 * (radU2 d m r₀ r : ℂ) * (angV2 d m n θ : ℂ),
    C 2 * (radU3 d m r₀ r : ℂ) * (angV3 d m n θ : ℂ),
    C 3 * (radU4 d m r₀ r : ℂ) * (angV4 d m n θ : ℂ)]

/-- Unapplied definitional unfolding of `harmonicSpinorProfile`. -/
theorem harmonicSpinorProfile_def (d : ℕ) (m n : ℤ) (r₀ : ℝ) (C : Fin 4 → ℂ) :
    harmonicSpinorProfile d m n r₀ C = fun r θ ↦
      ![C 0 * (radU1 d m r₀ r : ℂ) * (angV1 d m n θ : ℂ),
        C 1 * (radU2 d m r₀ r : ℂ) * (angV2 d m n θ : ℂ),
        C 2 * (radU3 d m r₀ r : ℂ) * (angV3 d m n θ : ℂ),
        C 3 * (radU4 d m r₀ r : ℂ) * (angV4 d m n θ : ℂ)] := by
  rfl

/-- Evaluation of `harmonicSpinorProfile`. -/
@[simp, grind =]
theorem harmonicSpinorProfile_apply (d : ℕ) (m n : ℤ) (r₀ : ℝ) (C : Fin 4 → ℂ) (r θ : ℝ) :
    harmonicSpinorProfile d m n r₀ C r θ =
      ![C 0 * (radU1 d m r₀ r : ℂ) * (angV1 d m n θ : ℂ),
        C 1 * (radU2 d m r₀ r : ℂ) * (angV2 d m n θ : ℂ),
        C 2 * (radU3 d m r₀ r : ℂ) * (angV3 d m n θ : ℂ),
        C 3 * (radU4 d m r₀ r : ℂ) * (angV4 d m n θ : ℂ)] := by
  rfl

private lemma contDiffOn_harmonicComp {r₀ : ℝ} {u v : ℝ → ℝ} {k : WithTop ℕ∞} (c : ℂ)
    (hu : ContDiffOn ℝ k u (Set.Ioi r₀)) (hv : ContDiffOn ℝ k v (Set.Ioo 0 Real.pi)) :
    ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ c * (u q.1 : ℂ) * (v q.2 : ℂ))
      (Set.Ioi r₀ ×ˢ Set.Ioo 0 Real.pi) :=
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hu.comp contDiff_fst.contDiffOn Set.mapsTo_fst_prod))).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hv.comp contDiff_snd.contDiffOn Set.mapsTo_snd_prod))

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `harmonicSpinorProfile` on
`(r₀, ∞) × (0, π)`. -/
theorem contDiffOn_harmonicSpinorProfile {d : ℕ} (hd : 2 < d) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (m n : ℤ) (C : Fin 4 → ℂ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (Function.uncurry (harmonicSpinorProfile d m n r₀ C))
      (Set.Ioi r₀ ×ˢ Set.Ioo 0 Real.pi) := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact contDiffOn_harmonicComp (C 0) (contDiffOn_radU1 m hd hr₀) (contDiffOn_angV1 d m n)
  · exact contDiffOn_harmonicComp (C 1) (contDiffOn_radU2 m hd hr₀) (contDiffOn_angV2 d m n)
  · exact contDiffOn_harmonicComp (C 2) (contDiffOn_radU3 m hd hr₀) (contDiffOn_angV3 d m n)
  · exact contDiffOn_harmonicComp (C 3) (contDiffOn_radU4 m hd hr₀) (contDiffOn_angV4 d m n)

private lemma contDiff_cexp_coord (c : ℝ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((c * q j : ℝ) : ℂ))) := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    (Complex.I * (c : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  have hL : (fun q : Fin 4 → ℝ ↦ Complex.exp (Complex.I * ((c * q j : ℝ) : ℂ))) =
      fun q ↦ Complex.exp (L q) := by
    ext q; simp [L, mul_assoc]
  rw [hL]
  exact Complex.contDiff_exp.comp L.contDiff

private lemma contMDiff_separatedSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) {h : ℝ → ℝ → Fin 4 → ℂ}
    (hh : ContDiffOn ℝ ∞ (Function.uncurry h) (Set.Ioi r₀ ×ˢ Set.Ioo 0 Real.pi)) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) ∞
      (separatedSpinor hr₀ hf_smooth hf_pos d m n h) := by
  let L01 : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let G : (Fin 4 → ℝ) → Fin 4 → ℂ := fun p ↦
    Complex.exp (Complex.I * ((((n : ℝ) + 1 / 2) * p 2 : ℝ) : ℂ)) •
      ![Complex.exp (Complex.I * ((sepPsiCoeff d m 0 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 0,
        Complex.exp (Complex.I * ((sepPsiCoeff d m 1 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 1,
        Complex.exp (Complex.I * ((sepPsiCoeff d m 2 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 2,
        Complex.exp (Complex.I * ((sepPsiCoeff d m 3 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 3]
  have hcomp (i : Fin 4) : ContDiffOn ℝ ∞ (fun q : Fin 4 → ℝ ↦ h (q 0) (q 1) i)
      (coordDomain r₀) :=
    (contDiffOn_pi.1 hh i).comp L01.contDiff.contDiffOn fun q hq ↦
      ⟨((mem_coordDomain_iff r₀ q).1 hq).1, ((mem_coordDomain_iff r₀ q).1 hq).2.1,
        ((mem_coordDomain_iff r₀ q).1 hq).2.2⟩
  have hvec : ContDiffOn ℝ ∞
      (fun p : Fin 4 → ℝ ↦
        ![Complex.exp (Complex.I * ((sepPsiCoeff d m 0 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 0,
          Complex.exp (Complex.I * ((sepPsiCoeff d m 1 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 1,
          Complex.exp (Complex.I * ((sepPsiCoeff d m 2 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 2,
          Complex.exp (Complex.I * ((sepPsiCoeff d m 3 * p 3 : ℝ) : ℂ)) * h (p 0) (p 1) 3])
      (coordDomain r₀) := by
    rw [contDiffOn_pi]; intro i
    fin_cases i <;> exact (contDiff_cexp_coord _ 3).contDiffOn.mul (hcomp _)
  have hG : ContDiffOn ℝ ∞ G (coordDomain r₀) :=
    (contDiff_cexp_coord ((n : ℝ) + 1 / 2) 2).contDiffOn.smul hvec
  have heq : separatedSpinor hr₀ hf_smooth hf_pos d m n h =
      G ∘ ehCoord hr₀ hf_smooth hf_pos := by
    ext x i; rw [Function.comp_apply, separatedSpinor_apply]
    fin_cases i <;> simp [G, sepPsiCoeff, mul_assoc]
  rw [heq]; intro x
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  have hGx : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) ∞ G (ehCoord hr₀ hf_smooth hf_pos x) :=
    ((hG _ hx).contDiffAt ((coordDomain r₀).isOpen.mem_nhds hx)).contMDiffAt
  exact hGx.comp x ((contMDiff_ehCoord hr₀ hf_smooth hf_pos) x)

/-- Explicit harmonic spinor ansatz on `TauCeti.WithMetric (lebrunZhangMetric hd hB)`. -/
def harmonicSpinorAnsatz {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) : Fin 4 → ℂ :=
  separatedSpinor (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
    d m n (harmonicSpinorProfile d m n (lebrunZhangThreshold d B) C) x

/-- Unapplied definitional unfolding of `harmonicSpinorAnsatz`. -/
theorem harmonicSpinorAnsatz_def {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) :
    harmonicSpinorAnsatz hd hB m n C =
      separatedSpinor (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
        d m n (harmonicSpinorProfile d m n (lebrunZhangThreshold d B) C) := by
  rfl

/-- Evaluation of `harmonicSpinorAnsatz` at a point `x`. -/
@[simp, grind =]
theorem harmonicSpinorAnsatz_apply {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    harmonicSpinorAnsatz hd hB m n C x =
      separatedSpinor (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
        d m n (harmonicSpinorProfile d m n (lebrunZhangThreshold d B) C) x := by
  rfl

/-- Smoothness (`C^∞`) of `harmonicSpinorAnsatz` on `lebrunZhangMetric hd hB`. -/
theorem contMDiff_harmonicSpinorAnsatz {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℂ) ∞ (harmonicSpinorAnsatz hd hB m n C) :=
  contMDiff_separatedSpinor (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) d m n
    (contDiffOn_harmonicSpinorProfile hd (lebrunZhangThreshold_pos (lt_trans one_lt_two hd) hB)
      m n C)

/-- Smooth section `Cₛ^∞` of the complex spinor bundle given by `harmonicSpinorAnsatz`. -/
def harmonicSpinorSection {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); (Fin 4 → ℂ),
      Bundle.Trivial (TauCeti.WithMetric (lebrunZhangMetric hd hB)) (Fin 4 → ℂ)⟯ where
  toFun := harmonicSpinorAnsatz hd hB m n C
  contMDiff_toFun x := by
    rw [contMDiffAt_section_iff]
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      contMDiff_harmonicSpinorAnsatz hd hB m n C x

/-- Evaluation of `harmonicSpinorSection` at `x`. -/
@[simp, grind =]
theorem harmonicSpinorSection_apply {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    harmonicSpinorSection hd hB m n C x = harmonicSpinorAnsatz hd hB m n C x := by
  rfl

private lemma spinorNormSq_separatedSpinor
    {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (d : ℕ) (m n : ℤ) (h : ℝ → ℝ → Fin 4 → ℂ)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    spinorNormSq (separatedSpinor hr₀ hf_smooth hf_pos d m n h x) =
      ∑ i : Fin 4, ‖h (ehCoord hr₀ hf_smooth hf_pos x 0)
        (ehCoord hr₀ hf_smooth hf_pos x 1) i‖ ^ 2 := by
  have hexp (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [separatedSpinor_apply, spinorNormSq_smul, hexp, one_pow, one_mul, spinorNormSq_def]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_mul, hexp, one_mul]

/-- Squared Hermitian norm `|Φ|² = ∑ i, |Cᵢ|² uᵢ(r)² vᵢ(θ)²` of `harmonicSpinorAnsatz`. -/
theorem spinorNormSq_harmonicSpinorAnsatz {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    let p := ehCoord (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) x
    let r₀ := lebrunZhangThreshold d B
    spinorNormSq (harmonicSpinorAnsatz hd hB m n C x) =
      ‖C 0‖ ^ 2 * radU1 d m r₀ (p 0) ^ 2 * angV1 d m n (p 1) ^ 2 +
      ‖C 1‖ ^ 2 * radU2 d m r₀ (p 0) ^ 2 * angV2 d m n (p 1) ^ 2 +
      ‖C 2‖ ^ 2 * radU3 d m r₀ (p 0) ^ 2 * angV3 d m n (p 1) ^ 2 +
      ‖C 3‖ ^ 2 * radU4 d m r₀ (p 0) ^ 2 * angV4 d m n (p 1) ^ 2 := by
  have h := spinorNormSq_separatedSpinor (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
    d m n (harmonicSpinorProfile d m n (lebrunZhangThreshold d B) C) x
  rw [Fin.sum_univ_four] at h
  simp only [harmonicSpinorProfile_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  refine h.trans ?_
  ring

/-- Hermitian norm `|Φ|` of `harmonicSpinorAnsatz` in `(r, θ)` coordinates. -/
theorem spinorNorm_harmonicSpinorAnsatz {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    let p := ehCoord (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) x
    let r₀ := lebrunZhangThreshold d B
    spinorNorm (harmonicSpinorAnsatz hd hB m n C x) =
      Real.sqrt (
        ‖C 0‖ ^ 2 * radU1 d m r₀ (p 0) ^ 2 * angV1 d m n (p 1) ^ 2 +
        ‖C 1‖ ^ 2 * radU2 d m r₀ (p 0) ^ 2 * angV2 d m n (p 1) ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m r₀ (p 0) ^ 2 * angV3 d m n (p 1) ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m r₀ (p 0) ^ 2 * angV4 d m n (p 1) ^ 2) := by
  rw [spinorNorm_def, spinorNormSq_harmonicSpinorAnsatz]

/-- Evaluation of `spinorNorm (harmonicSpinorAnsatz hd hB m n C x)` at coordinate point `p`. -/
theorem spinorNorm_harmonicSpinorAnsatz_toWithMetric {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain (lebrunZhangThreshold d B)) :
    let r₀ := lebrunZhangThreshold d B
    spinorNorm (harmonicSpinorAnsatz hd hB m n C
        (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB) ⟨p, hp⟩)) =
      Real.sqrt (
        ‖C 0‖ ^ 2 * radU1 d m r₀ (p 0) ^ 2 * angV1 d m n (p 1) ^ 2 +
        ‖C 1‖ ^ 2 * radU2 d m r₀ (p 0) ^ 2 * angV2 d m n (p 1) ^ 2 +
        ‖C 2‖ ^ 2 * radU3 d m r₀ (p 0) ^ 2 * angV3 d m n (p 1) ^ 2 +
        ‖C 3‖ ^ 2 * radU4 d m r₀ (p 0) ^ 2 * angV4 d m n (p 1) ^ 2) := by
  have h := spinorNorm_harmonicSpinorAnsatz hd hB m n C
    (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB) ⟨p, hp⟩)
  have hc : ehCoord (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
      (TauCeti.WithMetric.toWithMetric (lebrunZhangMetric hd hB) ⟨p, hp⟩) = p :=
    ehCoord_toWithMetric _ _ _ ⟨p, hp⟩
  dsimp only at h
  rwa [hc] at h

private lemma deriv_mul_ofReal_left {u : ℝ → ℝ} {r : ℝ} (c₁ c₂ : ℂ)
    (hu : DifferentiableAt ℝ u r) :
    deriv (fun t : ℝ ↦ c₁ * (u t : ℂ) * c₂) r = c₁ * ((deriv u r : ℝ) : ℂ) * c₂ := by
  have hu' : HasDerivAt (fun t : ℝ ↦ (u t : ℂ)) ((deriv u r : ℝ) : ℂ) r :=
    (Complex.ofRealCLM.hasFDerivAt (x := u r)).comp_hasDerivAt r hu.hasDerivAt
  exact ((hu'.const_mul c₁).mul_const c₂).deriv

private lemma deriv_mul_ofReal_right {v : ℝ → ℝ} {θ : ℝ} (c₁ c₂ : ℂ)
    (hv : DifferentiableAt ℝ v θ) :
    deriv (fun t : ℝ ↦ c₁ * c₂ * (v t : ℂ)) θ = c₁ * c₂ * ((deriv v θ : ℝ) : ℂ) := by
  have hv' : HasDerivAt (fun t : ℝ ↦ (v t : ℂ)) ((deriv v θ : ℝ) : ℂ) θ :=
    (Complex.ofRealCLM.hasFDerivAt (x := v θ)).comp_hasDerivAt θ hv.hasDerivAt
  exact (hv'.const_mul (c₁ * c₂)).deriv

private lemma lebrunZhang_reduced_odes {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m : ℤ)
    {r : ℝ} (hr : lebrunZhangThreshold d B < r) :
    let r₀ := lebrunZhangThreshold d B; let f := lebrunZhangProfile d B
    (deriv (radU1 d m r₀) r + ((d : ℝ) * (2 * m + 1) / (2 * r * f r ^ 2) + 1 / r +
        deriv f r / (2 * f r) - 1 / (r * f r ^ 2)) * radU1 d m r₀ r = 0) ∧
    (deriv (radU2 d m r₀) r + (-((d : ℝ) * (2 * m - 1) / (2 * r * f r ^ 2)) + 1 / r +
        deriv f r / (2 * f r) - 1 / (r * f r ^ 2)) * radU2 d m r₀ r = 0) ∧
    (deriv (radU3 d m r₀) r + (-((d : ℝ) * (2 * m + 1) / (2 * r * f r ^ 2)) + 2 / r +
        deriv f r / (2 * f r) + 1 / (r * f r ^ 2)) * radU3 d m r₀ r = 0) ∧
    (deriv (radU4 d m r₀) r + ((d : ℝ) * (2 * m - 1) / (2 * r * f r ^ 2) + 2 / r +
        deriv f r / (2 * f r) + 1 / (r * f r ^ 2)) * radU4 d m r₀ r = 0) := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have hr₀_pos := lebrunZhangThreshold_pos hd1 hB
  have hr_pos := hr₀_pos.trans hr
  have hf_ne := (lebrunZhangProfile_pos hd1 hB hr).ne'
  have hfsq := lebrunZhangProfile_sq hd1 hB hr
  have hA : lebrunZhangParamA d B = -((d : ℝ) - 2) / 2 * lebrunZhangThreshold d B ^ 2 := by
    rw [lebrunZhangParamA_eq_threshold_sq]; ring
  have hB' : B = ((d : ℝ) - 1) * lebrunZhangThreshold d B ^ 4 := by
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd1.ne')
    have h4 := lebrunZhangThreshold_pow_four hd1 hB.le
    field_simp [hd1_ne] at h4 ⊢; linarith
  have hff' : 2 * lebrunZhangProfile d B r * deriv (lebrunZhangProfile d B) r =
      4 * lebrunZhangParamA d B / r ^ 3 + 4 * B / r ^ 5 := by
    rw [deriv_lebrunZhangProfile hd1 hB hr]; field_simp [hr_pos.ne', hf_ne]; ring
  exact ⟨radU1_reduced_ode m hd hr₀_pos hr hA hB' hf_ne hfsq hff',
    radU2_reduced_ode m hd hr₀_pos hr hA hB' hf_ne hfsq hff',
    radU3_reduced_ode m hd hr₀_pos hr hA hB' hf_ne hfsq hff',
    radU4_reduced_ode m hd hr₀_pos hr hA hB' hf_ne hfsq hff'⟩

private lemma ofReal_eq_zero {a : ℝ} (h : a = 0) : (a : ℂ) = 0 := by rw [h, Complex.ofReal_zero]

private lemma vec4_eq_zero {v : Fin 4 → ℂ}
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) : v = 0 := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

/-- For `d > 2`, `B > 0`, `m n : ℤ`, and `C : Fin 4 → ℂ`, `harmonicSpinorAnsatz` satisfies
`𝒟 Φ = 0` everywhere on the scalar-flat metric `lebrunZhangMetric hd hB`. -/
theorem diracOp_harmonicSpinorAnsatz_eq_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    diracOp (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
      (harmonicSpinorAnsatz hd hB m n C) x = 0 := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have hr₀_pos : 0 < lebrunZhangThreshold d B := lebrunZhangThreshold_pos hd1 hB
  have hh : ∀ r θ, lebrunZhangThreshold d B < r → 0 < θ → θ < Real.pi → DifferentiableAt ℝ
      (Function.uncurry (harmonicSpinorProfile d m n (lebrunZhangThreshold d B) C)) (r, θ) :=
    fun r θ hr hθ0 hθpi ↦ ((contDiffOn_harmonicSpinorProfile hd hr₀_pos m n C
      (k := (∞ : WithTop ℕ∞)) (r, θ) ⟨hr, hθ0, hθpi⟩).contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hr, hθ0, hθpi⟩)).differentiableAt (by simp)
  change diracOp (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile hd1 hB)
    (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) (separatedSpinor _ _ _ d m n _) x = 0
  refine ((diracOp_separatedSpinor_eq_zero_iff_LR0 (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile hd1 hB)
    (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) hd m n hh).2 ?_) x
  intro r θ hr hθ0 hθpi
  have hθ : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ0, hθpi⟩
  obtain ⟨hR1, hR2, hR3, hR4⟩ := lebrunZhang_reduced_odes hd hB m hr
  have hdu1 := hasDerivAt_radU1 m hd hr₀_pos hr; have hdu2 := hasDerivAt_radU2 m hd hr₀_pos hr
  have hdu3 := hasDerivAt_radU3 m hd hr₀_pos hr; have hdu4 := hasDerivAt_radU4 m hd hr₀_pos hr
  have hdv1 := hasDerivAt_angV1 d m n hθ; have hdv2 := hasDerivAt_angV2 d m n hθ
  have hdv3 := hasDerivAt_angV3 d m n hθ; have hdv4 := hasDerivAt_angV4 d m n hθ
  constructor
  · refine vec4_eq_zero ?_ ?_ ?_ ?_
    · simp only [sepVecL_apply, Matrix.cons_val_zero, harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_left _ _ hdu1.differentiableAt]
      have hR := ofReal_eq_zero hR1; push_cast at hR ⊢
      linear_combination ((r : ℂ) * (lebrunZhangProfile d B r : ℂ) / 2) * C 0 *
        (angV1 d m n θ : ℂ) * hR
    · simp only [sepVecL_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_right _ _ hdv1.differentiableAt, hdv1.deriv]; push_cast; ring
    · simp only [sepVecL_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_left _ _ hdu3.differentiableAt]
      have hR := ofReal_eq_zero hR3; push_cast at hR ⊢
      linear_combination -((r : ℂ) * (lebrunZhangProfile d B r : ℂ) / 2) * C 2 *
        (angV3 d m n θ : ℂ) * hR
    · simp only [sepVecL_apply, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_right _ _ hdv3.differentiableAt, hdv3.deriv]; push_cast; ring
  · refine vec4_eq_zero ?_ ?_ ?_ ?_
    · simp only [sepVecR_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_right _ _ hdv2.differentiableAt, hdv2.deriv]; push_cast; ring
    · simp only [sepVecR_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_left _ _ hdu2.differentiableAt]
      have hR := ofReal_eq_zero hR2; push_cast at hR ⊢
      linear_combination -((r : ℂ) * (lebrunZhangProfile d B r : ℂ) / 2) * C 1 *
        (angV2 d m n θ : ℂ) * hR
    · simp only [sepVecR_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_right _ _ hdv4.differentiableAt, hdv4.deriv]; push_cast; ring
    · simp only [sepVecR_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        harmonicSpinorProfile_apply]
      rw [deriv_mul_ofReal_left _ _ hdu4.differentiableAt]
      have hR := ofReal_eq_zero hR4; push_cast at hR ⊢
      linear_combination ((r : ℂ) * (lebrunZhangProfile d B r : ℂ) / 2) * C 3 *
        (angV4 d m n θ : ℂ) * hR

/-- `harmonicSpinorAnsatz hd hB m n C` is harmonic on `lebrunZhangMetric hd hB`. -/
theorem isHarmonicSpinor_harmonicSpinorAnsatz {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) (C : Fin 4 → ℂ) :
    IsHarmonicSpinor (lebrunZhangThreshold_nonneg d B)
      (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
      (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)
      (harmonicSpinorAnsatz hd hB m n C) :=
  ⟨fun x ↦ (contMDiff_harmonicSpinorAnsatz hd hB m n C x).mdifferentiableAt (by simp),
    diracOp_harmonicSpinorAnsatz_eq_zero hd hB m n C⟩

/-- The smooth section `harmonicSpinorSection hd hB m n C` belongs to
`harmonicSpinorSectionSubmodule`. -/
theorem harmonicSpinorSection_mem_harmonicSpinorSectionSubmodule
    {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) (m n : ℤ) (C : Fin 4 → ℂ) :
    harmonicSpinorSection hd hB m n C ∈
      harmonicSpinorSectionSubmodule (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) :=
  diracOp_harmonicSpinorAnsatz_eq_zero hd hB m n C

private lemma eq_zero_of_sum4_nonneg {a₀ a₁ a₂ a₃ : ℝ}
    (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hsum : a₀ + a₁ + a₂ + a₃ = 0) : a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Whenever `C ≠ 0`, `harmonicSpinorAnsatz hd hB m n C` is nowhere vanishing on the LeBrun--Zhang
coordinate manifold. -/
theorem harmonicSpinorAnsatz_ne_zero {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (m n : ℤ) {C : Fin 4 → ℂ} (hC : C ≠ 0)
    (x : TauCeti.WithMetric (lebrunZhangMetric hd hB)) :
    harmonicSpinorAnsatz hd hB m n C x ≠ 0 := by
  have hd1 : 1 < d := lt_trans one_lt_two hd
  have hr₀_pos : 0 < lebrunZhangThreshold d B := lebrunZhangThreshold_pos hd1 hB
  have hp := (mem_coordDomain_iff _ _).1 (ehCoord_mem_coordDomain
    (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile hd1 hB)
    (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) x)
  have hθ : ehCoord (lebrunZhangThreshold_nonneg d B) (contDiffOn_lebrunZhangProfile hd1 hB)
      (fun _ hr ↦ lebrunZhangProfile_pos hd1 hB hr) x 1 ∈ Set.Ioo 0 Real.pi := ⟨hp.2.1, hp.2.2⟩
  intro hx0
  have hsq : spinorNormSq (harmonicSpinorAnsatz hd hB m n C x) = 0 := by rw [hx0, spinorNormSq_zero]
  rw [spinorNormSq_harmonicSpinorAnsatz] at hsq
  obtain ⟨hz0, hz1, hz2, hz3⟩ :=
    eq_zero_of_sum4_nonneg (by positivity) (by positivity) (by positivity) (by positivity) hsq
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hC
  have hCi : 0 < ‖C i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hi)
  fin_cases i <;> dsimp at hCi
  · exact (mul_pos (mul_pos hCi (sq_pos_of_pos (radU1_pos m hd hr₀_pos hp.1)))
      (sq_pos_of_pos (angV1_pos d m n hθ))).ne' hz0
  · exact (mul_pos (mul_pos hCi (sq_pos_of_pos (radU2_pos m hd hr₀_pos hp.1)))
      (sq_pos_of_pos (angV2_pos d m n hθ))).ne' hz1
  · exact (mul_pos (mul_pos hCi (sq_pos_of_pos (radU3_pos m hd hr₀_pos hp.1)))
      (sq_pos_of_pos (angV3_pos d m n hθ))).ne' hz2
  · exact (mul_pos (mul_pos hCi (sq_pos_of_pos (radU4_pos m hd hr₀_pos hp.1)))
      (sq_pos_of_pos (angV4_pos d m n hθ))).ne' hz3

/-- On every scalar-flat LeBrun--Zhang metric (`d > 2`, `B > 0`) — which admits no nontrivial
parallel spinors — there exists a smooth nowhere-vanishing harmonic spinor section. -/
theorem exists_nonzero_harmonicSpinor_lebrunZhang {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    ∃ Φ ∈ harmonicSpinorSectionSubmodule (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr),
      ∀ x, Φ x ≠ 0 := by
  have hC : (![1, 1, 1, 1] : Fin 4 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨harmonicSpinorSection hd hB 0 0 ![1, 1, 1, 1],
    harmonicSpinorSection_mem_harmonicSpinorSectionSubmodule hd hB 0 0 ![1, 1, 1, 1], fun x ↦ ?_⟩
  change harmonicSpinorAnsatz hd hB 0 0 ![1, 1, 1, 1] x ≠ 0
  exact harmonicSpinorAnsatz_ne_zero hd hB 0 0 hC x

end Theorem4_1

end
end Papers.arxiv_2305_18344
