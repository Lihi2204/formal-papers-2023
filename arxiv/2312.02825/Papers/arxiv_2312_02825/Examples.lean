module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp L. Kinon, Peter Betsch,
   "Energy-consistent integration of mechanical systems based on Livens principle",
   arXiv:2312.02825 (v1), https://arxiv.org/abs/2312.02825v1, DOI:
   https://doi.org/10.1007/s11044-024-10001-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02825.ConstrainedLivens
public import Papers.arxiv_2312_02825.EnergyConsistentIntegrator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Benchmark Mechanical Systems: Redundant-Coordinate Mass-Spring and Spherical Spring Pendulum

Formalizes Section 6 of Philipp L. Kinon and Peter Betsch,
*Energy-consistent integration of mechanical systems based on Livens principle*
(`arXiv:2312.02825v1`):

1. **Mass-spring system with redundant coordinates** (`main.tex:445-539`,
   Fig. `\ref{fig:federmasse}`, Table `\ref{tab:tab1}`): configuration `q = (x₁, q₂, x₂) ∈ ℝ³`,
   interconnection constraint `g(q) = (1 / 2) * ((q₂ - x₁)^2 - (l₁₀ + w)^2) = 0`, constant
   rank-2 singular mass matrix `M`
   (`massSpringMassOp`), nonlinear quartic spring potential `V`, exact gradients, and
   simultaneous discrete conservation of generalized energy, total energy, and the constraint.
2. **Nonlinear spring pendulum in spherical coordinates** (`main.tex:540-627`,
   Fig. `\ref{fig:pendulum}`, Table `\ref{tab:tab2}`): configuration `q = (r, θ, φ) ∈ ℝ³`,
   spring strain `ε(r) = (r^2 - l₀^2) / (2 * l₀^2)`, nonlinear potential
   `V(q) = (1 / 2) * EA * ε(r)^2`, configuration-dependent diagonal mass matrix
   `M(q) = m * diag(1, r^2, r^2 * sin^2 θ)`, characterization of singularities at `θ = k * π`
   (`k ∈ ℤ`) and `r = 0`, exact discrete generalized energy conservation, and evaluation at the
   benchmark initial conditions.

## Main declarations

- `Papers.arxiv_2312_02825.massSpringConstraint`,
  `Papers.arxiv_2312_02825.massSpringMassOp`,
  `Papers.arxiv_2312_02825.isSelfAdjoint_massSpringMassOp`,
  `Papers.arxiv_2312_02825.massSpringMassOp_not_isInvertible`,
  `Papers.arxiv_2312_02825.massSpringPotential`,
  `Papers.arxiv_2312_02825.massSpring_discrete_conservation`.
- `Papers.arxiv_2312_02825.springPendulumStrain`,
  `Papers.arxiv_2312_02825.springPendulumPotential`,
  `Papers.arxiv_2312_02825.springPendulumMassOp`,
  `Papers.arxiv_2312_02825.isSelfAdjoint_springPendulumMassOp`,
  `Papers.arxiv_2312_02825.springPendulumMassOp_not_isInvertible_of_theta_eq_int_mul_pi`,
  `Papers.arxiv_2312_02825.springPendulumMassOp_isInvertible_iff`,
  `Papers.arxiv_2312_02825.springPendulum_discrete_energy_conservation`.

## Source correspondence

- `main.tex` (`arXiv:2312.02825v1`, Section 6):
  - Subsection 6.1 (`main.tex:445-539`):
    `massSpringConstraint`, `massSpringMassOp`, `massSpringMassOp_not_isInvertible`,
    `massSpringPotential`, `massSpring_discrete_conservation`.
  - Subsection 6.2 (`main.tex:540-627`): `springPendulumStrain`,
    `springPendulumPotential`, `springPendulumMassOp`,
    `springPendulumMassOp_not_isInvertible_of_theta_eq_int_mul_pi`,
    `springPendulumMassOp_isInvertible_iff`, `springPendulumInitPos`,
    `springPendulumInitVel`, `springPendulum_discrete_energy_conservation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2312_02825

local notation "rieszGrad" => gradient

private lemma hasFDerivAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E}
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E y) x) :
    gradient f x = y := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) = y
  rw [hf.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply y

section MassSpringSystem

/-- Interconnection constraint `g(q) = (1 / 2) * ((q₂ - x₁)^2 - (l₁₀ + w)^2)` for the
three-coordinate mass-spring system `q = (x₁, q₂, x₂)`. -/
noncomputable def massSpringConstraint (l₁₀ w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ((q.ofLp 1 - q.ofLp 0) ^ 2 - (l₁₀ + w) ^ 2)

lemma massSpringConstraint_def (l₁₀ w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    massSpringConstraint l₁₀ w q =
      (1 / 2 : ℝ) * ((q.ofLp 1 - q.ofLp 0) ^ 2 - (l₁₀ + w) ^ 2) :=
  rfl

/-- Single-component constraint family `Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ` for the mass-spring
system (`m = 1`). -/
noncomputable def massSpringConstraintFin (l₁₀ w : ℝ) : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ q ↦ massSpringConstraint l₁₀ w q

/-- Characterization of the constraint manifold `g(q) = 0` (`q₂ - x₁ = ±(l₁₀ + w)`). -/
theorem massSpringConstraint_eq_zero_iff (l₁₀ w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    massSpringConstraint l₁₀ w q = 0 ↔
      q.ofLp 1 - q.ofLp 0 = l₁₀ + w ∨ q.ofLp 1 - q.ofLp 0 = -(l₁₀ + w) := by
  rw [massSpringConstraint_def]
  constructor
  · intro h
    have hsq : (q.ofLp 1 - q.ofLp 0) ^ 2 = (l₁₀ + w) ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (h | h) <;> rw [h] <;> ring

/-- Riesz gradient of the mass-spring interconnection constraint:
`∇g(q) = (-(q₂ - x₁), q₂ - x₁, 0)`. -/
theorem rieszGrad_massSpringConstraint (l₁₀ w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    rieszGrad (massSpringConstraint l₁₀ w) q =
      WithLp.toLp 2 ![-(q.ofLp 1 - q.ofLp 0), q.ofLp 1 - q.ofLp 0, 0] := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  have hd : HasFDerivAt (massSpringConstraint l₁₀ w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![-(q.ofLp 1 - q.ofLp 0), q.ofLp 1 - q.ofLp 0, 0])) q := by
    have hdiff := (p₁.hasFDerivAt (x := q)).sub (p₀.hasFDerivAt (x := q))
    have hsq := hdiff.pow 2
    have hsub := hsq.sub_const ((l₁₀ + w) ^ 2)
    have hmul := hsub.const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext u
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.sub_apply, smul_apply, sub_apply, smul_eq_mul, p₀, p₁,
      PiLp.proj_apply]
    ring
  exact hasFDerivAt_gradient hd

/-- Singular `3 × 3` constant mass operator `M = diag(m₁, [[m₂, m₂], [m₂, m₂]])` of the
redundant-coordinate mass-spring system (`main.tex:479-486`). -/
noncomputable def massSpringMassOp (m₁ m₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![m₁ * v.ofLp 0, m₂ * (v.ofLp 1 + v.ofLp 2), m₂ * (v.ofLp 1 + v.ofLp 2)]
      map_add' := fun u w ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
lemma massSpringMassOp_apply (m₁ m₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    massSpringMassOp m₁ m₂ v =
      WithLp.toLp 2 ![m₁ * v.ofLp 0, m₂ * (v.ofLp 1 + v.ofLp 2), m₂ * (v.ofLp 1 + v.ofLp 2)] :=
  rfl

/-- `massSpringMassOp m₁ m₂` is self-adjoint for all `m₁, m₂ ∈ ℝ`. -/
theorem isSelfAdjoint_massSpringMassOp (m₁ m₂ : ℝ) :
    IsSelfAdjoint (massSpringMassOp m₁ m₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  simp [massSpringMassOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- Quadratic kinetic energy `(1 / 2) * ⟪v, M v⟫ = (1 / 2) * m₁ * v₁^2 + (1 / 2) * m₂ * (v₂ + v₃)^2`
(`main.tex:475-477`). -/
theorem kineticEnergy_massSpring (m₁ m₂ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    kineticEnergy (fun _ ↦ massSpringMassOp m₁ m₂) q v =
      (1 / 2 : ℝ) * m₁ * v.ofLp 0 ^ 2 + (1 / 2 : ℝ) * m₂ * (v.ofLp 1 + v.ofLp 2) ^ 2 := by
  rw [kineticEnergy_def]
  simp [massSpringMassOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- For nonnegative masses `m₁, m₂ ≥ 0`, `massSpringMassOp m₁ m₂` is positive semidefinite. -/
theorem inner_massSpringMassOp_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ⟪v, massSpringMassOp m₁ m₂ v⟫_ℝ := by
  have hkin := kineticEnergy_massSpring m₁ m₂ 0 v
  rw [kineticEnergy_def] at hkin
  have h1 : 0 ≤ (1 / 2 : ℝ) * m₁ * v.ofLp 0 ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * m₂ * (v.ofLp 1 + v.ofLp 2) ^ 2 := by positivity
  linarith

/-- Nonzero null vector `(0, 1, -1)` spanning the kernel of `massSpringMassOp m₁ m₂`. -/
def massSpringNullVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, -1]

lemma massSpringNullVec_ne_zero : massSpringNullVec ≠ 0 := by
  intro h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) h
  simp [massSpringNullVec] at h1

lemma massSpringMassOp_nullVec (m₁ m₂ : ℝ) :
    massSpringMassOp m₁ m₂ massSpringNullVec = 0 := by
  ext i
  fin_cases i <;> simp [massSpringMassOp_apply, massSpringNullVec]

/-- **Singularity of the mass-spring mass matrix (`main.tex:486`)**: for every `m₁, m₂ ∈ ℝ`,
`massSpringMassOp m₁ m₂` has nontrivial kernel and therefore admits no inverse. -/
theorem massSpringMassOp_not_isInvertible (m₁ m₂ : ℝ) :
    ¬(massSpringMassOp m₁ m₂).IsInvertible := by
  rintro ⟨e, he⟩
  have h0 : e massSpringNullVec = 0 := by
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L massSpringNullVec) he
    rw [massSpringMassOp_nullVec] at happ
    exact happ
  exact massSpringNullVec_ne_zero (e.injective (h0.trans (map_zero e).symm))

/-- Nonlinear quartic spring potential `V(q) = (1 / 4) * k₁ * (x₁^2 + x₁^4) +
(1 / 4) * k₂ * (x₂^2 + x₂^4)` (`main.tex:488-490`). -/
noncomputable def massSpringPotential (k₁ k₂ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) * k₁ * (q.ofLp 0 ^ 2 + q.ofLp 0 ^ 4) +
    (1 / 4 : ℝ) * k₂ * (q.ofLp 2 ^ 2 + q.ofLp 2 ^ 4)

lemma massSpringPotential_def (k₁ k₂ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    massSpringPotential k₁ k₂ q =
      (1 / 4 : ℝ) * k₁ * (q.ofLp 0 ^ 2 + q.ofLp 0 ^ 4) +
        (1 / 4 : ℝ) * k₂ * (q.ofLp 2 ^ 2 + q.ofLp 2 ^ 4) :=
  rfl

/-- Exact Riesz gradient of `massSpringPotential k₁ k₂`. -/
theorem rieszGrad_massSpringPotential (k₁ k₂ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    rieszGrad (massSpringPotential k₁ k₂) q =
      WithLp.toLp 2
        ![k₁ * ((1 / 2 : ℝ) * q.ofLp 0 + q.ofLp 0 ^ 3),
          0,
          k₂ * ((1 / 2 : ℝ) * q.ofLp 2 + q.ofLp 2 ^ 3)] := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hd : HasFDerivAt (massSpringPotential k₁ k₂)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2
          ![k₁ * ((1 / 2 : ℝ) * q.ofLp 0 + q.ofLp 0 ^ 3),
            0,
            k₂ * ((1 / 2 : ℝ) * q.ofLp 2 + q.ofLp 2 ^ 3)])) q := by
    have h0 := (((p₀.hasFDerivAt (x := q)).pow 2).add ((p₀.hasFDerivAt (x := q)).pow 4)).const_mul
      ((1 / 4 : ℝ) * k₁)
    have h2 := (((p₂.hasFDerivAt (x := q)).pow 2).add ((p₂.hasFDerivAt (x := q)).pow 4)).const_mul
      ((1 / 4 : ℝ) * k₂)
    refine (h0.add h2).congr_fderiv ?_
    ext u
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, add_apply, smul_apply, smul_eq_mul, p₀, p₂, PiLp.proj_apply]
    ring
  exact hasFDerivAt_gradient hd

/-- **Simultaneous discrete energy, total energy, and constraint conservation for the singular
mass-spring system (`main.tex:491, 510`)**: along any discrete Livens trajectory starting from a
consistent configuration `massSpringConstraint l₁₀ w (q 0) = 0` and fiber-consistent momentum
`p 0 = massSpringMassOp m₁ m₂ (v 0)` with `h ≠ 0`, the constraint holds identically,
`p n = M v n`, and `discreteGeneralizedEnergy = discreteTotalEnergy` is conserved at every step. -/
theorem massSpring_discrete_conservation {m₁ m₂ k₁ k₂ l₁₀ w h : ℝ} (hh : h ≠ 0)
    {q v p : ℕ → EuclideanSpace ℝ (Fin 3)} {lam : ℕ → Fin 1 → ℝ} {N : ℕ}
    (htraj : IsDiscreteMechanicalLivensTrajectory (fun _ ↦ massSpringMassOp m₁ m₂)
      (massSpringPotential k₁ k₂) (massSpringConstraintFin l₁₀ w) h q v p lam N)
    (hg₀ : massSpringConstraint l₁₀ w (q 0) = 0)
    (hp₀ : p 0 = massSpringMassOp m₁ m₂ (v 0)) {n : ℕ} (hn : n ≤ N) :
    massSpringConstraint l₁₀ w (q n) = 0 ∧
    p n = massSpringMassOp m₁ m₂ (v n) ∧
    discreteGeneralizedEnergy (fun _ ↦ massSpringMassOp m₁ m₂)
      (massSpringPotential k₁ k₂) (q n) (v n) (p n) =
      discreteTotalEnergy (fun _ ↦ massSpringMassOp m₁ m₂)
        (massSpringPotential k₁ k₂) (q 0) (v 0) := by
  have hsymm := isSelfAdjoint_massSpringMassOp m₁ m₂
  have hcons := discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensTrajectory
    (M := fun _ ↦ massSpringMassOp m₁ m₂) (V := massSpringPotential k₁ k₂)
    (g := massSpringConstraintFin l₁₀ w) htraj hh (fun _ ↦ hg₀) n hn
  have hfib := fiberDerivative_preserved_of_constMass_trajectory
    (M₀ := massSpringMassOp m₁ m₂) (V := massSpringPotential k₁ k₂)
    (g := massSpringConstraintFin l₁₀ w) hsymm htraj hp₀ n hn
  refine ⟨hcons.1 0, hfib, ?_⟩
  rw [hcons.2, discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber _ _ hp₀]

/-- Consistent initial configuration `(0, 1.1, 0)` for the Table 1 mass-spring parameters
(`l₁₀ = 1`, `w = 0.1`). -/
noncomputable def massSpringTable1InitPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (11 / 10 : ℝ), 0]

lemma massSpringTable1InitPos_constraint :
    massSpringConstraint 1 (1 / 10 : ℝ) massSpringTable1InitPos = 0 := by
  rw [massSpringConstraint_def]
  simp [massSpringTable1InitPos]
  norm_num

end MassSpringSystem

section NonlinearSpringPendulum

/-- Nonlinear Green-Lagrange strain `ε(r) = (r^2 - l₀^2) / (2 * l₀^2)` of the 3D spring pendulum
(`main.tex:562`). -/
noncomputable def springPendulumStrain (l₀ r : ℝ) : ℝ :=
  (r ^ 2 - l₀ ^ 2) / (2 * l₀ ^ 2)

lemma springPendulumStrain_def (l₀ r : ℝ) :
    springPendulumStrain l₀ r = (r ^ 2 - l₀ ^ 2) / (2 * l₀ ^ 2) :=
  rfl

/-- Nonlinear elastic potential `V(q) = (1 / 2) * EA * ε(r)^2` in spherical coordinates
`q = (r, θ, φ)` (`main.tex:558`). -/
noncomputable def springPendulumPotential (EA l₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * EA * springPendulumStrain l₀ (q.ofLp 0) ^ 2

lemma springPendulumPotential_def (EA l₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    springPendulumPotential EA l₀ q =
      (1 / 2 : ℝ) * EA * springPendulumStrain l₀ (q.ofLp 0) ^ 2 :=
  rfl

/-- Exact Riesz gradient of the nonlinear spring pendulum potential `V(r, θ, φ)` for `l₀ ≠ 0`. -/
theorem rieszGrad_springPendulumPotential {EA l₀ : ℝ} (hl₀ : l₀ ≠ 0)
    (q : EuclideanSpace ℝ (Fin 3)) :
    rieszGrad (springPendulumPotential EA l₀) q =
      WithLp.toLp 2
        ![EA * springPendulumStrain l₀ (q.ofLp 0) * (q.ofLp 0 / l₀ ^ 2), 0, 0] := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hd : HasFDerivAt (springPendulumPotential EA l₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2
          ![EA * springPendulumStrain l₀ (q.ofLp 0) * (q.ofLp 0 / l₀ ^ 2), 0, 0])) q := by
    have hstrain :
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ springPendulumStrain l₀ (u.ofLp 0))
          ((q.ofLp 0 / l₀ ^ 2) • p₀) q := by
      have hnum := (((p₀.hasFDerivAt (x := q)).pow 2).sub_const (l₀ ^ 2)).const_mul
        (1 / (2 * l₀ ^ 2))
      have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          1 / (2 * l₀ ^ 2) * (p₀ y ^ 2 - l₀ ^ 2)) =
          fun u : EuclideanSpace ℝ (Fin 3) ↦ springPendulumStrain l₀ (u.ofLp 0) := by
        ext y
        simp only [springPendulumStrain_def, p₀, PiLp.proj_apply]
        ring
      rw [hfn] at hnum
      refine hnum.congr_fderiv ?_
      ext u
      simp only [smul_apply, smul_eq_mul, p₀, PiLp.proj_apply]
      have hl2 : l₀ ^ 2 ≠ 0 := pow_ne_zero 2 hl₀
      field_simp
      ring
    have hpot := (hstrain.pow 2).const_mul ((1 / 2 : ℝ) * EA)
    refine hpot.congr_fderiv ?_
    ext u
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, smul_apply, smul_eq_mul, p₀, PiLp.proj_apply]
    ring
  exact hasFDerivAt_gradient hd

/-- Configuration-dependent diagonal mass operator `M(q) = m * diag(1, r^2, r^2 * sin^2 θ)`
for the 3D spring pendulum in spherical coordinates `q = (r, θ, φ)` (`main.tex:566`). -/
noncomputable def springPendulumMassOp (m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![m * v.ofLp 0,
          m * q.ofLp 0 ^ 2 * v.ofLp 1,
          m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2 * v.ofLp 2]
      map_add' := fun u w ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
lemma springPendulumMassOp_apply (m : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    springPendulumMassOp m q v =
      WithLp.toLp 2
        ![m * v.ofLp 0,
          m * q.ofLp 0 ^ 2 * v.ofLp 1,
          m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2 * v.ofLp 2] :=
  rfl

/-- `springPendulumMassOp m q` is self-adjoint for all `m ∈ ℝ` and configurations `q`. -/
theorem isSelfAdjoint_springPendulumMassOp (m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    IsSelfAdjoint (springPendulumMassOp m q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  simp [springPendulumMassOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- For `0 ≤ m`, `springPendulumMassOp m q` is positive semidefinite at every configuration `q`. -/
theorem inner_springPendulumMassOp_nonneg {m : ℝ} (hm : 0 ≤ m)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ⟪v, springPendulumMassOp m q v⟫_ℝ := by
  simp only [springPendulumMassOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  have h0 : 0 ≤ v.ofLp 0 * (m * v.ofLp 0) := by
    have : v.ofLp 0 * (m * v.ofLp 0) = m * v.ofLp 0 ^ 2 := by ring
    rw [this]
    positivity
  have h1 : 0 ≤ v.ofLp 1 * (m * q.ofLp 0 ^ 2 * v.ofLp 1) := by
    have : v.ofLp 1 * (m * q.ofLp 0 ^ 2 * v.ofLp 1) = m * q.ofLp 0 ^ 2 * v.ofLp 1 ^ 2 := by ring
    rw [this]
    positivity
  have h2 : 0 ≤ v.ofLp 2 * (m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2 * v.ofLp 2) := by
    have : v.ofLp 2 * (m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2 * v.ofLp 2) =
        m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2 * v.ofLp 2 ^ 2 := by ring
    rw [this]
    positivity
  linarith

/-- **Coordinate singularity at the poles `θ = k * π` (`main.tex:568`)**: for every `k : ℤ`, if
`q.ofLp 1 = k * Real.pi`, the azimuthal basis vector `(0, 0, 1)` lies in the kernel of
`springPendulumMassOp m q` and the mass operator is not invertible. -/
theorem springPendulumMassOp_not_isInvertible_of_theta_eq_int_mul_pi (m : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} {k : ℤ} (hθ : q.ofLp 1 = k * Real.pi) :
    ¬(springPendulumMassOp m q).IsInvertible := by
  rintro ⟨e, he⟩
  let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hsin : Real.sin (q.ofLp 1) = 0 := by
    rw [hθ]
    exact Real.sin_int_mul_pi k
  have hMe₃ : springPendulumMassOp m q e₃ = 0 := by
    ext i
    fin_cases i <;> simp [springPendulumMassOp_apply, e₃, hsin]
  have hee₃ : e e₃ = 0 := by
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L e₃) he
    simpa [hMe₃] using happ
  have he₃_zero : e₃ = 0 := e.injective (hee₃.trans (map_zero e).symm)
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) he₃_zero
  simp [e₃] at h2

/-- Exact invertibility characterization of `springPendulumMassOp m q`: invertible iff `m ≠ 0`,
`r ≠ 0`, and `sin θ ≠ 0`. -/
theorem springPendulumMassOp_isInvertible_iff (m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (springPendulumMassOp m q).IsInvertible ↔
      m ≠ 0 ∧ q.ofLp 0 ≠ 0 ∧ Real.sin (q.ofLp 1) ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      have hM : springPendulumMassOp m q e₀ = 0 := by
        ext i; fin_cases i <;> simp [springPendulumMassOp_apply, e₀, hm]
      have h0 : e e₀ = 0 := by
        have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
          L e₀) he
        simpa [hM] using happ
      have hzero : e₀ = 0 := e.injective (h0.trans (map_zero e).symm)
      have h0' := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) hzero
      simp [e₀] at h0'
    · intro hr
      let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
      have hM : springPendulumMassOp m q e₁ = 0 := by
        ext i; fin_cases i <;> simp [springPendulumMassOp_apply, e₁, hr]
      have h0 : e e₁ = 0 := by
        have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
          L e₁) he
        simpa [hM] using happ
      have hzero : e₁ = 0 := e.injective (h0.trans (map_zero e).symm)
      have h1' := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) hzero
      simp [e₁] at h1'
    · intro hsin
      let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
      have hM : springPendulumMassOp m q e₂ = 0 := by
        ext i; fin_cases i <;> simp [springPendulumMassOp_apply, e₂, hsin]
      have h0 : e e₂ = 0 := by
        have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
          L e₂) he
        simpa [hM] using happ
      have hzero : e₂ = 0 := e.injective (h0.trans (map_zero e).symm)
      have h2' := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) hzero
      simp [e₂] at h2'
  · rintro ⟨hm, hr, hsin⟩
    let d₀ : ℝ := m
    let d₁ : ℝ := m * q.ofLp 0 ^ 2
    let d₂ : ℝ := m * q.ofLp 0 ^ 2 * Real.sin (q.ofLp 1) ^ 2
    have hd₀ : d₀ ≠ 0 := hm
    have hd₁ : d₁ ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hr)
    have hd₂ : d₂ ≠ 0 := mul_ne_zero hd₁ (pow_ne_zero 2 hsin)
    let invOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0 / d₀, w.ofLp 1 / d₁, w.ofLp 2 / d₂]
          map_add' := fun u w ↦ by
            ext i; fin_cases i <;> simp [add_div]
          map_smul' := fun c u ↦ by
            ext i; fin_cases i <;> simp [mul_div_assoc] }
    refine ⟨
      { toLinearEquiv :=
          { toFun := springPendulumMassOp m q
            invFun := invOp
            map_add' := (springPendulumMassOp m q).map_add
            map_smul' := (springPendulumMassOp m q).map_smul
            left_inv := fun v ↦ by
              ext i
              fin_cases i <;>
                simp [springPendulumMassOp_apply, invOp, d₀, d₁, d₂, mul_div_cancel_left₀,
                  hd₀, hd₁, hd₂]
            right_inv := fun w ↦ by
              ext i
              fin_cases i <;>
                simp [springPendulumMassOp_apply, invOp, d₀, d₁, d₂, mul_div_cancel₀,
                  hd₀, hd₁, hd₂] }
        continuous_toFun := (springPendulumMassOp m q).continuous
        continuous_invFun := invOp.continuous },
      by ext v; rfl⟩

/-- Initial configuration `q⁰ = (1.05, π / 2, 0)` of the 3D spring pendulum (`main.tex:571-574`). -/
noncomputable def springPendulumInitPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(21 / 20 : ℝ), Real.pi / 2, 0]

/-- Initial velocity `v⁰ = (0, 1, 1)` of the 3D spring pendulum (`main.tex:574-577`). -/
def springPendulumInitVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 1]

/-- At the Table 2 initial configuration `q⁰ = (1.05, π / 2, 0)` with `m = 1`,
`springPendulumMassOp 1 q⁰` is invertible and the consistent initial energy evaluates to
`(21 / 20)^2 + 150 * (((21 / 20)^2 - 1) / 2)^2`. -/
theorem springPendulum_table2_init_properties :
    (springPendulumMassOp 1 springPendulumInitPos).IsInvertible ∧
    discreteGeneralizedEnergy (springPendulumMassOp 1) (springPendulumPotential 300 1)
      springPendulumInitPos springPendulumInitVel
      (springPendulumMassOp 1 springPendulumInitPos springPendulumInitVel) =
      (21 / 20 : ℝ) ^ 2 + 150 * (((21 / 20 : ℝ) ^ 2 - 1) / 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [springPendulumMassOp_isInvertible_iff]
    refine ⟨one_ne_zero, ?_, ?_⟩
    · simp [springPendulumInitPos]
    · have hθ : springPendulumInitPos.ofLp 1 = Real.pi / 2 := by simp [springPendulumInitPos]
      rw [hθ, Real.sin_pi_div_two]
      exact one_ne_zero
  · rw [discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber _ _ rfl, discreteTotalEnergy_def]
    simp [totalEnergy_def, kineticEnergy_def, springPendulumMassOp_apply,
      springPendulumPotential_def, springPendulumStrain_def, springPendulumInitPos,
      springPendulumInitVel, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, Real.sin_pi_div_two]
    norm_num

/-- **Exact discrete generalized energy conservation for the 3D nonlinear spring pendulum
(`main.tex:596`)**: along any discrete Livens trajectory with `h ≠ 0`,
`discreteGeneralizedEnergy (springPendulumMassOp m) (springPendulumPotential EA l₀)` is preserved
at every time step. -/
theorem springPendulum_discrete_energy_conservation {m EA l₀ h : ℝ} (hh : h ≠ 0)
    {q v p : ℕ → EuclideanSpace ℝ (Fin 3)} {lam : ℕ → Fin 0 → ℝ} {N : ℕ}
    (htraj : IsDiscreteMechanicalLivensTrajectory (springPendulumMassOp m)
      (springPendulumPotential EA l₀) (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 3) → ℝ)
      h q v p lam N)
    {n : ℕ} (hn : n ≤ N) :
    discreteGeneralizedEnergy (springPendulumMassOp m) (springPendulumPotential EA l₀)
      (q n) (v n) (p n) =
      discreteGeneralizedEnergy (springPendulumMassOp m) (springPendulumPotential EA l₀)
        (q 0) (v 0) (p 0) :=
  (discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensTrajectory
    (M := springPendulumMassOp m) (V := springPendulumPotential EA l₀)
    (g := (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 3) → ℝ))
    htraj hh (fun k ↦ Fin.elim0 k) n hn).2

end NonlinearSpringPendulum

end Papers.arxiv_2312_02825
