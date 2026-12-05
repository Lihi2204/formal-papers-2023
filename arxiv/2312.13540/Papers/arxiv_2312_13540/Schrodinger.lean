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

public import Papers.arxiv_2312_13540.WavefunctionDerivatives

/-!
# Schrödinger Equation Invariance Under Frame Superpositions

This module formalizes the Euclidean-invariant potential factorization and Schrödinger equation
invariance theorems of Section IV of Elliott Tammaro, Hunter Angle, and
Edmund Mbadu, *"Considering a Superposition of Classical Reference Frames"*, `arXiv:2312.13540v1`
(*Journal of Mathematical Physics* 64(12), 2023), under standard Lean axioms.

Given a Euclidean-invariant $N$-particle potential $V$ and a solution $\psi$ to the
time-dependent Schrödinger equation (`SatisfiesSchrodingerOn`) in reference frame $O$, we
assemble the Laplacian and time-derivative commutation results from
`Papers.arxiv-2312.13540.WavefunctionDerivatives` into:

- `IsEuclideanInvariantPotential`, `isEuclideanInvariantPotential_of_pairwiseDistances`,
  `integral_potential_mul_eq_const`, and
  `integral_potential_mul_eq_mul_transformWavefunction`;
- `SatisfiesSchrodingerOn`, `halfTransformedSchrodinger_of_commutation`, and
  `halfTransformedSchrodinger_of_compactSupport`;
- `schrodinger_invariant_of_commutation`, `schrodinger_invariant_of_dominated`,
  `schrodinger_invariant_of_compactSupport`, and `schrodinger_invariant_of_so3` for arbitrary
  $SO(3)$ complex measures and compactly supported $E(3)$ wavefunctionals;
- One-particle specializations `SatisfiesSchrodinger1On`,
  `schrodinger1_invariant_of_compactSupport`, and `schrodinger1_invariant_of_so3`.

## Source correspondence (`SuperpositionofReferenceFrames.tex`)

- `\label{SE}` (line 207): `SatisfiesSchrodingerOn`, `SatisfiesSchrodinger1On`.
- `\label{halftransSE}` (line 212): `halfTransformedSchrodinger_of_commutation`,
  `halfTransformedSchrodinger_of_compactSupport`.
- Line 215 (potentials of pairwise Euclidean distances):
  `IsEuclideanInvariantPotential`, `isEuclideanInvariantPotential_of_pairwiseDistances`.
- `\label{Vconstant}` and `\label{VWtransform}` (lines 219–222):
  `integral_potential_mul_eq_const`, `integral_potential_mul_eq_mul_transformWavefunction`.
- Lines 224–225 (invariance of the Schrödinger equation): `schrodinger_invariant_of_commutation`,
  `schrodinger_invariant_of_dominated`, `schrodinger_invariant_of_compactSupport`,
  `schrodinger_invariant_of_so3`, `schrodinger1_invariant_of_compactSupport`,
  `schrodinger1_invariant_of_so3`.

## Formalization Notes

None for Section IV.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Laplacian MeasureTheory
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Euclidean-Invariant Potentials -/

/-- A potential energy $V : (\mathbb{R}^3)^N \to \mathbb{C}$ is Euclidean-invariant if
$V(g(x_1), \dots, g(x_N)) = V(x_1, \dots, x_N)$ for every $g \in E(3)$. -/
def IsEuclideanInvariantPotential {N : ℕ} (V : Config3 N → ℂ) : Prop :=
  ∀ (g : RigidEuclidean3) (x : Config3 N), V (diagEuclideanAction g x) = V x

theorem isEuclideanInvariantPotential_def {N : ℕ} (V : Config3 N → ℂ) :
    IsEuclideanInvariantPotential V ↔
      ∀ (g : RigidEuclidean3) (x : Config3 N), V (diagEuclideanAction g x) = V x := by
  rfl

/-- Any potential depending only on pairwise Euclidean distances $\lVert x_I - x_J \rVert$
is Euclidean-invariant (`SuperpositionofReferenceFrames.tex`, line 215). -/
theorem isEuclideanInvariantPotential_of_pairwiseDistances {N : ℕ}
    (W : (Fin N × Fin N → ℝ) → ℂ) :
    IsEuclideanInvariantPotential (fun x : Config3 N ↦ W (fun p ↦ ‖x p.1 - x p.2‖)) := by
  intro g x
  refine congrArg W (funext fun p ↦ ?_)
  rw [diagEuclideanAction_apply, diagEuclideanAction_apply, ← dist_eq_norm, ← dist_eq_norm,
    g.isometry.dist_eq]

/-- Factoring $V(g x') = V(x')$ inside the superposition integral. -/
theorem integral_potential_mul_eq_const {N : ℕ} (Ψ : ComplexMeasure RigidEuclidean3)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V)
    (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    ∫ᵛ g, V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      ∫ᵛ g, V x' * ψ (diagEuclideanAction g x') t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  congr 1 with g
  rw [hV g x']

/-- Pulling a Euclidean-invariant potential out of the superposition integral. -/
theorem integral_potential_mul_eq_mul_transformWavefunction {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {V : Config3 N → ℂ}
    (hV : IsEuclideanInvariantPotential V) (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (t : ℝ) :
    ∫ᵛ g, V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      V x' * transformWavefunction Ψ ψ x' t := by
  rw [integral_potential_mul_eq_const Ψ hV, VectorMeasure.integral_const_mul,
    transformWavefunction_def]

/-! ### 2. Schrödinger Equation and Superposition Invariance -/

/-- The $N$-particle time-dependent Schrödinger equation at $(x, t)$:
$-\sum_{I=1}^N \frac{\hbar^2}{2 m_I} \nabla_I^2 \psi(x, t) + V(x)\psi(x, t) =
i\hbar \frac{\partial \psi}{\partial t}(x, t)$, together with non-vanishing particle masses
$m_I \ne 0$. -/
def SatisfiesSchrodingerOn {N : ℕ} (ħ : ℝ) (m : Fin N → ℝ) (V : Config3 N → ℂ)
    (ψ : Config3 N → ℝ → ℂ) (x : Config3 N) (t : ℝ) : Prop :=
  (∀ I : Fin N, m I ≠ 0) ∧
    -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) * particleLaplacian ψ I x t) +
        V x * ψ x t =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ x τ) t

theorem satisfiesSchrodingerOn_def {N : ℕ} (ħ : ℝ) (m : Fin N → ℝ) (V : Config3 N → ℂ)
    (ψ : Config3 N → ℝ → ℂ) (x : Config3 N) (t : ℝ) :
    SatisfiesSchrodingerOn ħ m V ψ x t ↔
      (∀ I : Fin N, m I ≠ 0) ∧
        -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) * particleLaplacian ψ I x t) +
            V x * ψ x t =
          Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ x τ) t := by
  rfl

/-- Half-transformed Schrödinger equation assembly from Laplacian and time-derivative
commutation. -/
theorem halfTransformedSchrodinger_of_commutation {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ħ : ℝ} {m : Fin N → ℝ} {V : Config3 N → ℂ}
    {ψ : Config3 N → ℝ → ℂ} {x' : Config3 N} {t : ℝ}
    (hlap : ∀ I : Fin N,
      Ψ.Integrable (fun g ↦ particleLaplacian ψ I (diagEuclideanAction g x') t) ∧
      particleLaplacian (transformWavefunction Ψ ψ) I x' t =
        ∫ᵛ g, particleLaplacian ψ I (diagEuclideanAction g x') t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
    (hpot_int : Ψ.Integrable (fun g ↦ V (diagEuclideanAction g x') *
      ψ (diagEuclideanAction g x') t))
    (htime :
      Ψ.Integrable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t) ∧
      deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t =
        ∫ᵛ g, deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) *
        particleLaplacian (transformWavefunction Ψ ψ) I x' t) +
      ∫ᵛ g, V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t := by
  let f₁ : RigidEuclidean3 → ℂ := fun g ↦
    -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) *
      particleLaplacian ψ I (diagEuclideanAction g x') t)
  let f₂ : RigidEuclidean3 → ℂ := fun g ↦
    V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t
  have hkin_int : Ψ.Integrable f₁ :=
    (VectorMeasure.Integrable.fun_finsetSum Finset.univ
      fun I _ ↦ (hlap I).1.const_mul _).neg
  have hpt : ∀ g : RigidEuclidean3, f₁ g + f₂ g =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t := fun g ↦
    ((satisfiesSchrodingerOn_def ħ m V ψ (diagEuclideanAction g x') t).mp
      (hSE (diagEuclideanAction g x'))).2
  have hint_eq : ∫ᵛ g, f₁ g + f₂ g ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      ∫ᵛ g, Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    congr 1 with g; exact hpt g
  rw [VectorMeasure.integral_fun_add (B := ContinuousLinearMap.mul ℝ ℂ) hkin_int hpot_int]
    at hint_eq
  have hf1_eq : ∫ᵛ g, f₁ g ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) *
        particleLaplacian (transformWavefunction Ψ ψ) I x' t) := by
    change ∫ᵛ g, -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) *
        particleLaplacian ψ I (diagEuclideanAction g x') t)
      ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] = _
    rw [VectorMeasure.integral_fun_neg,
      VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) Finset.univ
        fun I _ ↦ (hlap I).1.const_mul _]
    congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [VectorMeasure.integral_const_mul, (hlap I).2]
  rw [hf1_eq, VectorMeasure.integral_const_mul, ← htime.2] at hint_eq
  exact hint_eq

/-- **Half-transformed Schrödinger equation** for compactly supported
`Ψ`. -/
theorem halfTransformedSchrodinger_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ħ : ℝ} {m : Fin N → ℝ}
    {V : Config3 N → ℂ} {ψ : Config3 N → ℝ → ℂ} (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont : Continuous (fun p : Config3 N × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    (hpot_int : Ψ.Integrable (fun g ↦ V (diagEuclideanAction g x') *
      ψ (diagEuclideanAction g x') t))
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    -(∑ I : Fin N, ((ħ ^ 2 / (2 * m I) : ℝ) : ℂ) *
        particleLaplacian (transformWavefunction Ψ ψ) I x' t) +
      ∫ᵛ g, V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t :=
  halfTransformedSchrodinger_of_commutation Ψ
    (fun I ↦ particleLaplacian_transformWavefunction_of_compactSupport hΨ I x' t (hψx t))
    hpot_int
    (timeDeriv_transformWavefunction_of_compactSupport hΨ x' t (fun τ ↦ (hψx τ).continuous)
      hψt_diff hψt_cont)
    hSE

/-- **General Schrödinger equation invariance** from Laplacian commutation, time-derivative
commutation, and potential integrability. -/
theorem schrodinger_invariant_of_commutation {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ħ : ℝ} {m : Fin N → ℝ} (hm : ∀ I, m I ≠ 0)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V)
    {ψ : Config3 N → ℝ → ℂ} {x' : Config3 N} {t : ℝ}
    (hlap : ∀ I : Fin N,
      Ψ.Integrable (fun g ↦ particleLaplacian ψ I (diagEuclideanAction g x') t) ∧
      particleLaplacian (transformWavefunction Ψ ψ) I x' t =
        ∫ᵛ g, particleLaplacian ψ I (diagEuclideanAction g x') t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
    (hpot_int : Ψ.Integrable (fun g ↦ V (diagEuclideanAction g x') *
      ψ (diagEuclideanAction g x') t))
    (htime :
      Ψ.Integrable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t) ∧
      deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t =
        ∫ᵛ g, deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    SatisfiesSchrodingerOn ħ m V (transformWavefunction Ψ ψ) x' t := by
  have hhalf := halfTransformedSchrodinger_of_commutation Ψ hlap hpot_int htime hSE
  rw [integral_potential_mul_eq_mul_transformWavefunction Ψ hV] at hhalf
  exact (satisfiesSchrodingerOn_def ħ m V (transformWavefunction Ψ ψ) x' t).mpr ⟨hm, hhalf⟩

/-- **Dominated Schrödinger equation invariance** for arbitrary `Ψ : ComplexMeasure RigidEuclidean3`
under dominated spatial and temporal derivative bounds. -/
theorem schrodinger_invariant_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ħ : ℝ} {m : Fin N → ℝ} (hm : ∀ I, m I ≠ 0)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V)
    {ψ : Config3 N → ℝ → ℂ} (x' : Config3 N) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint_ball : ∀ I : Fin N, ∀ y ∈ Metric.ball (x' I) 1,
      Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t))
    (hbound₁ : ∀ I : Fin N, ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 2,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁)
    (hbound₂ : ∀ I : Fin N, ∃ C₂ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂)
    (hψx : ∀ τ ∈ Metric.ball t 1, Continuous (fun z ↦ ψ z τ))
    (hint_t : Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (hψt_diff : ∀ z, ∀ τ ∈ Metric.ball t 1, DifferentiableAt ℝ (fun s ↦ ψ z s) τ)
    (hψt_meas :
      AEStronglyMeasurable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t)
        Ψ.variation)
    (hbound_t : ∃ Ct : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ τ ∈ Metric.ball t 1,
      ‖deriv (fun s ↦ ψ (diagEuclideanAction g x') s) τ‖ ≤ Ct)
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    SatisfiesSchrodingerOn ħ m V (transformWavefunction Ψ ψ) x' t := by
  have hpot_int : Ψ.Integrable
      (fun g ↦ V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t) := by
    simpa only [hV _ x'] using hint_t.const_mul (V x')
  exact schrodinger_invariant_of_commutation Ψ hm hV
    (fun I ↦ particleLaplacian_transformWavefunction_of_dominated Ψ I x' t hcd
      (hint_ball I) (hbound₁ I) (hbound₂ I))
    hpot_int
    (timeDeriv_transformWavefunction_of_dominated Ψ x' t hψx hint_t hψt_diff hψt_meas hbound_t)
    hSE

/-- **Schrödinger equation invariance (compactly supported $E(3)$ superposition)**:
if $\psi$ solves the $N$-particle Schrödinger equation everywhere at time $t$ with a
Euclidean-invariant potential $V$, then `transformWavefunction Ψ ψ` solves the same equation. -/
theorem schrodinger_invariant_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ħ : ℝ} {m : Fin N → ℝ} (hm : ∀ I, m I ≠ 0)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V) {ψ : Config3 N → ℝ → ℂ}
    (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont : Continuous (fun p : Config3 N × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    SatisfiesSchrodingerOn ħ m V (transformWavefunction Ψ ψ) x' t := by
  have hint_ψ := integrable_of_compactSupport_continuous hΨ (hψx t).continuous x'
  have hpot_int : Ψ.Integrable
      (fun g ↦ V (diagEuclideanAction g x') * ψ (diagEuclideanAction g x') t) := by
    simpa [hV _ x'] using hint_ψ.const_mul (V x')
  have hhalf := halfTransformedSchrodinger_of_compactSupport hΨ x' t
    hψx hψt_diff hψt_cont hpot_int hSE
  rw [integral_potential_mul_eq_mul_transformWavefunction Ψ hV] at hhalf
  exact (satisfiesSchrodingerOn_def ħ m V (transformWavefunction Ψ ψ) x' t).mpr ⟨hm, hhalf⟩

/-- **Schrödinger equation invariance (arbitrary $SO(3)$ superposition)**: any complex measure on
the compact rotation group $SO(3)$ pushed forward to $E(3)$ preserves the Schrödinger
equation. -/
theorem schrodinger_invariant_of_so3 {N : ℕ}
    (Ψ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    {ħ : ℝ} {m : Fin N → ℝ} (hm : ∀ I, m I ≠ 0)
    {V : Config3 N → ℂ} (hV : IsEuclideanInvariantPotential V) {ψ : Config3 N → ℝ → ℂ}
    (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont : Continuous (fun p : Config3 N × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    (hSE : ∀ x, SatisfiesSchrodingerOn ħ m V ψ x t) :
    SatisfiesSchrodingerOn ħ m V
      (transformWavefunction
        (Ψ.map (Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3))) ψ) x' t :=
  schrodinger_invariant_of_compactSupport (isCompactlySupportedMeasure_map_so3 Ψ) hm hV x' t
    hψx hψt_diff hψt_cont hSE

/-! ### 3. One-Particle Specialization -/

/-- The one-particle time-dependent Schrödinger equation (`\label{SE}`, $N = 1$) at $(x, t)$:
$-\frac{\hbar^2}{2 m} \Delta \psi(x, t) + V(x)\psi(x, t) =
i\hbar \frac{\partial \psi}{\partial t}(x, t)$, together with $m \ne 0$. -/
def SatisfiesSchrodinger1On (ħ m : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℂ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  m ≠ 0 ∧
    -(((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (fun y ↦ ψ y t) x) + V x * ψ x t =
      Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ x τ) t

theorem satisfiesSchrodinger1On_def (ħ m : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℂ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SatisfiesSchrodinger1On ħ m V ψ x t ↔
      m ≠ 0 ∧
        -(((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (fun y ↦ ψ y t) x) + V x * ψ x t =
          Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ x τ) t := by
  rfl

/-- **One-particle Schrödinger equation invariance (compactly supported $E(3)$ superposition)**
connecting `\label{wavefunctiontrans}` directly to the one-particle Schrödinger equation. -/
theorem schrodinger1_invariant_of_compactSupport
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ħ m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hV : ∀ (g : RigidEuclidean3) (x : EuclideanSpace ℝ (Fin 3)), V (g x) = V x)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ} (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    (hSE : ∀ x, SatisfiesSchrodinger1On ħ m V ψ x t) :
    SatisfiesSchrodinger1On ħ m V (transformWavefunction1 Ψ ψ) x' t := by
  obtain ⟨hlap_int, hlap_eq⟩ := laplacian_transformWavefunction1_of_compactSupport hΨ x' t (hψx t)
  obtain ⟨htime_int, htime_eq⟩ :=
    timeDeriv_transformWavefunction1_of_compactSupport hΨ x' t (fun τ ↦ (hψx τ).continuous)
      hψt_diff hψt_cont
  have hpot_int : Ψ.Integrable (fun g ↦ V (g x') * ψ (g x') t) := by
    have h1 := integrable_of_compactSupport_continuous hΨ (f := fun z : Config3 1 ↦ ψ (z 0) t)
      ((hψx t).continuous.comp (continuous_apply 0)) (fun _ : Fin 1 ↦ x')
    simpa only [diagEuclideanAction_apply, hV _ x'] using h1.const_mul (V x')
  have hkin_int : Ψ.Integrable
      (fun g ↦ -(((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (fun y ↦ ψ y t) (g x'))) :=
    (hlap_int.const_mul _).neg
  have hpt : ∀ g : RigidEuclidean3,
      -(((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (fun y ↦ ψ y t) (g x')) + V (g x') * ψ (g x') t =
        Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ (g x') τ) t := fun g ↦ (hSE (g x')).2
  have hint_eq : ∫ᵛ g, (-(((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (fun y ↦ ψ y t) (g x')) +
      V (g x') * ψ (g x') t) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      ∫ᵛ g, Complex.I * (ħ : ℂ) * deriv (fun τ ↦ ψ (g x') τ) t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    congr 1 with g; exact hpt g
  have hpot_pull : ∫ᵛ g, V (g x') * ψ (g x') t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      V x' * transformWavefunction1 Ψ ψ x' t := by
    simp_rw [hV _ x']
    rw [VectorMeasure.integral_const_mul, transformWavefunction1_eq_integral]
  rw [VectorMeasure.integral_fun_add (B := ContinuousLinearMap.mul ℝ ℂ) hkin_int hpot_int,
    VectorMeasure.integral_fun_neg, VectorMeasure.integral_const_mul, ← hlap_eq, hpot_pull,
    VectorMeasure.integral_const_mul, ← htime_eq] at hint_eq
  exact ⟨hm, hint_eq⟩

/-- **One-particle Schrödinger equation invariance (arbitrary $SO(3)$ superposition)**. -/
theorem schrodinger1_invariant_of_so3
    (Ψ : ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) {ħ m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hV : ∀ (g : RigidEuclidean3) (x : EuclideanSpace ℝ (Fin 3)), V (g x) = V x)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ} (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hψx : ∀ τ, ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2))
    (hSE : ∀ x, SatisfiesSchrodinger1On ħ m V ψ x t) :
    SatisfiesSchrodinger1On ħ m V
      (transformWavefunction1
        (Ψ.map (Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := 3))) ψ) x' t :=
  schrodinger1_invariant_of_compactSupport (isCompactlySupportedMeasure_map_so3 Ψ) hm hV x' t
    hψx hψt_diff hψt_cont hSE

end Papers.arxiv_2312_13540
