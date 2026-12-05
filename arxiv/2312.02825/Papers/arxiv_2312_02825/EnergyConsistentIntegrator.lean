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

public import Papers.arxiv_2312_02825.LivensPrinciple

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Energy-Consistent Structure-Preserving Discretization of Livens Principle

Formalizes Section 5 (`STRUCTURE-PRESERVING DISCRETIZATION`,
`main.tex:294-413`) of Philipp L. Kinon and Peter Betsch,
*Energy-consistent integration of mechanical systems based on Livens principle*
(`arXiv:2312.02825v1`), building on the Gonzalez discrete gradient and partitioned discrete
gradient infrastructure in `PaperLib.NumericalAnalysis.TimeIntegration.GonzalezDiscreteGradient`:

1. **Discrete Livens integrator (`\label{HP_EL_discrete}`, `main.tex:311-319`)**: one-step update
   `IsDiscreteLivensStep` and multi-step trajectory predicate `IsDiscreteLivensTrajectory`
   using midpoint averages `thetaWeight 0` and partitioned Gonzalez discrete gradients
   `partitionedGonzalezGrad₁`, `partitionedGonzalezGrad₂`, and `gonzalezDiscreteGrad`.
2. **Mechanical specialization (`\label{HP_EL_discrete_2}`, `main.tex:326-337`)**:
   `IsDiscreteMechanicalLivensStep`, `IsDiscreteMechanicalLivensTrajectory`, and the equivalence
   theorem `isDiscreteLivensStep_mechanical_iff` for `L(q, v) = T(q, v) - V(q)`.
3. **Discrete generalized energy conservation (`\label{discrete_energy_function}`,
   `main.tex:339-367`)**: `discreteGeneralizedEnergy`, the midpoint polarization identity
   `inner_sub_thetaWeight_add_thetaWeight_inner_sub`, one-step conservation
   `generalizedEnergy_eq_of_isDiscreteLivensStep` and
   `discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensStep`, and multi-step conservation
   `generalizedEnergy_eq_of_isDiscreteLivensTrajectory`.
4. **Discrete vs. continuous fiber derivative (`main.tex:377-382`)**:
   `discreteFiberDerivative_mechanical`, preservation of `p n = M₀ (v n)` for constant
   self-adjoint mass operators (`fiberDerivative_preserved_of_constMass`), and a concrete
   counterexample `exists_variableMass_fiberDerivative_ne` on `EuclideanSpace ℝ (Fin 2)` for
   configuration-dependent mass operators.
5. **Discrete total energy (`\label{discrete_total_energy}`, `main.tex:407-413`)**:
   `discreteTotalEnergy`, agreement with `discreteGeneralizedEnergy` along `p = M q v`
   (`discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber`), conservation of total energy
   for constant mass operators (`discreteTotalEnergy_eq_of_constMass_trajectory`), and a
   counterexample `exists_discreteGeneralizedEnergy_ne_discreteTotalEnergy` showing discrepancy
   when `p₁ ≠ M q₁ v₁`.

## Main declarations

- `Papers.arxiv_2312_02825.IsDiscreteLivensStep`,
  `Papers.arxiv_2312_02825.IsDiscreteLivensTrajectory`.
- `Papers.arxiv_2312_02825.IsDiscreteMechanicalLivensStep`,
  `Papers.arxiv_2312_02825.IsDiscreteMechanicalLivensTrajectory`,
  `Papers.arxiv_2312_02825.isDiscreteLivensStep_mechanical_iff`.
- `Papers.arxiv_2312_02825.discreteGeneralizedEnergy`,
  `Papers.arxiv_2312_02825.discreteGeneralizedEnergy_eq_generalizedEnergy`,
  `Papers.arxiv_2312_02825.inner_sub_thetaWeight_add_thetaWeight_inner_sub`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_of_isDiscreteLivensStep`,
  `Papers.arxiv_2312_02825.discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensStep`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_of_isDiscreteLivensTrajectory`.
- `Papers.arxiv_2312_02825.discreteFiberDerivative_mechanical`,
  `Papers.arxiv_2312_02825.fiberDerivative_preserved_of_constMass`,
  `Papers.arxiv_2312_02825.fiberDerivative_preserved_of_constMass_trajectory`,
  `Papers.arxiv_2312_02825.exists_variableMass_fiberDerivative_ne`.
- `Papers.arxiv_2312_02825.discreteTotalEnergy`,
  `Papers.arxiv_2312_02825.discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber`,
  `Papers.arxiv_2312_02825.discreteTotalEnergy_eq_of_constMass_trajectory`,
  `Papers.arxiv_2312_02825.exists_discreteGeneralizedEnergy_ne_discreteTotalEnergy`.

## Source correspondence

- `main.tex` (`arXiv:2312.02825v1`, Section 5):
  - `\label{eq:DD-Gonzalez}` & `\label{directionality}` (`main.tex:297-310`):
    `NumericalAnalysis.gonzalezDiscreteGrad`, `NumericalAnalysis.inner_gonzalezDiscreteGrad_sub`,
    `NumericalAnalysis.norm_gonzalezDiscreteGrad_sub_rieszGrad_le`.
  - `\label{HP_EL_discrete}` (`main.tex:311-325`): `IsDiscreteLivensStep`,
    `IsDiscreteLivensTrajectory`, `NumericalAnalysis.inner_partitionedGonzalezGrad_add`.
  - Remark / `\label{HP_EL_discrete_2}` (`main.tex:326-337`):
    `IsDiscreteMechanicalLivensStep`, `IsDiscreteMechanicalLivensTrajectory`,
    `isDiscreteLivensStep_mechanical_iff`.
  - `\label{discrete_energy_function}` (`main.tex:339-344`): `discreteGeneralizedEnergy`,
    `discreteGeneralizedEnergy_eq_generalizedEnergy`.
  - Proposition (`main.tex:347-367`): `inner_sub_thetaWeight_add_thetaWeight_inner_sub`,
    `generalizedEnergy_eq_of_isDiscreteLivensStep`,
    `discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensStep`,
    `generalizedEnergy_eq_of_isDiscreteLivensTrajectory`.
  - Proposition (`main.tex:377-382`): `discreteFiberDerivative_mechanical`,
    `fiberDerivative_preserved_of_constMass`,
    `fiberDerivative_preserved_of_constMass_trajectory`,
    `exists_variableMass_fiberDerivative_ne`.
  - Remark / `\label{discrete_total_energy}` (`main.tex:407-413`): `discreteTotalEnergy`,
    `discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber`,
    `discreteTotalEnergy_eq_of_constMass_trajectory`,
    `exists_discreteGeneralizedEnergy_ne_discreteTotalEnergy`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open NumericalAnalysis
open PaperLib.NumericalAnalysis

namespace Papers.arxiv_2312_02825

private lemma hasFDerivAt_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E}
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E y) x) :
    gradient f x = y := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) = y
  rw [hf.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply y

section DiscreteLivensIntegrator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step `(q₀, v₀, p₀) ↦ (q₁, v₁, p₁)` of the energy-consistent discrete Livens integrator
with step size `h` and Lagrange multipliers `lam`:
1. `q₁ - q₀ = h • v_{1/2}`,
2. `p₁ - p₀ = h • \overline{D}_1 L(q, v) - h • ∑ k, lam k • \overline{D} g_k(q)`,
3. `p_{1/2} = \overline{D}_2 L(q, v)`,
4. `g_k(q₁) = 0` for all `k`. -/
def IsDiscreteLivensStep {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ) (h : ℝ)
    (q₀ q₁ v₀ v₁ p₀ p₁ : E) (lam : Fin m → ℝ) : Prop :=
  q₁ - q₀ = h • thetaWeight (0 : ℝ) v₀ v₁ ∧
  p₁ - p₀ =
    h • partitionedGonzalezGrad₁ L q₀ q₁ v₀ v₁ -
      h • ∑ k : Fin m, lam k • gonzalezDiscreteGrad (g k) q₀ q₁ ∧
  thetaWeight (0 : ℝ) p₀ p₁ = partitionedGonzalezGrad₂ L q₀ q₁ v₀ v₁ ∧
  ∀ k : Fin m, g k q₁ = 0

/-- An `N`-step trajectory `(q, v, p, lam)` satisfying `IsDiscreteLivensStep` at every step
`n < N`. -/
def IsDiscreteLivensTrajectory {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ) (h : ℝ)
    (q v p : ℕ → E) (lam : ℕ → Fin m → ℝ) (N : ℕ) : Prop :=
  ∀ n < N,
    IsDiscreteLivensStep L g h (q n) (q (n + 1)) (v n) (v (n + 1)) (p n) (p (n + 1)) (lam n)

@[simp]
lemma isDiscreteLivensTrajectory_zero {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ) (h : ℝ)
    (q v p : ℕ → E) (lam : ℕ → Fin m → ℝ) :
    IsDiscreteLivensTrajectory L g h q v p lam 0 := by
  intro n hn
  exact absurd hn (Nat.not_lt_zero n)

/-- Mechanical specialization of one step of the discrete Livens integrator for
`L(q, v) = T(q, v) - V(q)`. -/
def IsDiscreteMechanicalLivensStep {m : ℕ} (M : E → E →L[ℝ] E) (V : E → ℝ)
    (g : Fin m → E → ℝ) (h : ℝ) (q₀ q₁ v₀ v₁ p₀ p₁ : E) (lam : Fin m → ℝ) : Prop :=
  q₁ - q₀ = h • thetaWeight (0 : ℝ) v₀ v₁ ∧
  p₁ - p₀ =
    h • partitionedGonzalezGrad₁ (kineticEnergy M) q₀ q₁ v₀ v₁ -
      h • gonzalezDiscreteGrad V q₀ q₁ -
      h • ∑ k : Fin m, lam k • gonzalezDiscreteGrad (g k) q₀ q₁ ∧
  thetaWeight (0 : ℝ) p₀ p₁ = partitionedGonzalezGrad₂ (kineticEnergy M) q₀ q₁ v₀ v₁ ∧
  ∀ k : Fin m, g k q₁ = 0

/-- An `N`-step trajectory `(q, v, p, lam)` satisfying `IsDiscreteMechanicalLivensStep` at every
step `n < N`. -/
def IsDiscreteMechanicalLivensTrajectory {m : ℕ} (M : E → E →L[ℝ] E) (V : E → ℝ)
    (g : Fin m → E → ℝ) (h : ℝ) (q v p : ℕ → E) (lam : ℕ → Fin m → ℝ) (N : ℕ) : Prop :=
  ∀ n < N,
    IsDiscreteMechanicalLivensStep M V g h
      (q n) (q (n + 1)) (v n) (v (n + 1)) (p n) (p (n + 1)) (lam n)

/-- **Mechanical specialization equivalence (Remark `main.tex:326-337`)**: for the mechanical
Lagrangian `L(q, v) = kineticEnergy M q v - V q`, the general discrete Livens equations
`\label{HP_EL_discrete}` are equivalent to `\label{HP_EL_discrete_2}` whenever `T(·, v₀)`,
`T(·, v₁)`, and `V` are differentiable at the configuration midpoint `thetaWeight 0 q₀ q₁`. -/
theorem isDiscreteLivensStep_mechanical_iff {m : ℕ} (M : E → E →L[ℝ] E) (V : E → ℝ)
    (g : Fin m → E → ℝ) (h : ℝ) (q₀ q₁ v₀ v₁ p₀ p₁ : E) (lam : Fin m → ℝ)
    (hT₀ : DifferentiableAt ℝ (fun q ↦ kineticEnergy M q v₀) (thetaWeight (0 : ℝ) q₀ q₁))
    (hT₁ : DifferentiableAt ℝ (fun q ↦ kineticEnergy M q v₁) (thetaWeight (0 : ℝ) q₀ q₁))
    (hV : DifferentiableAt ℝ V (thetaWeight (0 : ℝ) q₀ q₁)) :
    IsDiscreteLivensStep (mechanicalLagrangian M V) g h q₀ q₁ v₀ v₁ p₀ p₁ lam ↔
      IsDiscreteMechanicalLivensStep M V g h q₀ q₁ v₀ v₁ p₀ p₁ lam := by
  have h1 :
      partitionedGonzalezGrad₁ (mechanicalLagrangian M V) q₀ q₁ v₀ v₁ =
        partitionedGonzalezGrad₁ (kineticEnergy M) q₀ q₁ v₀ v₁ -
          gonzalezDiscreteGrad V q₀ q₁ :=
    partitionedGonzalezGrad₁_sub_potential hT₀ hT₁ hV
  have h2 :
      partitionedGonzalezGrad₂ (mechanicalLagrangian M V) q₀ q₁ v₀ v₁ =
        partitionedGonzalezGrad₂ (kineticEnergy M) q₀ q₁ v₀ v₁ :=
    partitionedGonzalezGrad₂_sub_potential (kineticEnergy M) V q₀ q₁ v₀ v₁
  simp only [IsDiscreteLivensStep, IsDiscreteMechanicalLivensStep, h1, h2, smul_sub]

end DiscreteLivensIntegrator

section DiscreteEnergyConservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Discrete generalized energy function
`E(q, v, p) = ⟪p, v⟫ - (1 / 2) * ⟪v, M q v⟫ + V q`. -/
noncomputable def discreteGeneralizedEnergy (M : E → E →L[ℝ] E) (V : E → ℝ) (q v p : E) : ℝ :=
  ⟪p, v⟫_ℝ - (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ + V q

omit [CompleteSpace E] in
lemma discreteGeneralizedEnergy_def (M : E → E →L[ℝ] E) (V : E → ℝ) (q v p : E) :
    discreteGeneralizedEnergy M V q v p = ⟪p, v⟫_ℝ - (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ + V q :=
  rfl

omit [CompleteSpace E] in
/-- The discrete generalized energy function coincides with `generalizedEnergy` evaluated on the
mechanical Lagrangian `mechanicalLagrangian M V`. -/
theorem discreteGeneralizedEnergy_eq_generalizedEnergy
    (M : E → E →L[ℝ] E) (V : E → ℝ) (q v p : E) :
    discreteGeneralizedEnergy M V q v p =
      generalizedEnergy (mechanicalLagrangian M V) q v p := by
  rw [discreteGeneralizedEnergy_def, generalizedEnergy_def, mechanicalLagrangian_def,
    kineticEnergy_def]
  ring

omit [CompleteSpace E] in
/-- Algebraic polarization identity for midpoint averages:
`⟪p₁ - p₀, thetaWeight 0 v₀ v₁⟫ + ⟪thetaWeight 0 p₀ p₁, v₁ - v₀⟫ = ⟪p₁, v₁⟫ - ⟪p₀, v₀⟫`. -/
theorem inner_sub_thetaWeight_add_thetaWeight_inner_sub (p₀ p₁ v₀ v₁ : E) :
    ⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ + ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ =
      ⟪p₁, v₁⟫_ℝ - ⟪p₀, v₀⟫_ℝ := by
  rw [thetaWeight_zero, thetaWeight_zero, inner_smul_right, inner_smul_left,
    inner_sub_left, inner_add_right, inner_add_right,
    inner_add_left, inner_sub_right, inner_sub_right]
  simp only [conj_trivial]
  ring

/-- **Discrete conservation of generalized energy (Proposition `main.tex:347-367`)**: for any
single step `(q₀, v₀, p₀) ↦ (q₁, v₁, p₁)` of the discrete Livens integrator
`\label{HP_EL_discrete}` with nonzero step size `h ≠ 0` and satisfied constraints
`g k q₀ = 0` at the step start, the generalized energy is conserved:
`generalizedEnergy L q₁ v₁ p₁ = generalizedEnergy L q₀ v₀ p₀`. -/
theorem generalizedEnergy_eq_of_isDiscreteLivensStep {m : ℕ} {L : E → E → ℝ}
    {g : Fin m → E → ℝ} {h : ℝ} {q₀ q₁ v₀ v₁ p₀ p₁ : E} {lam : Fin m → ℝ}
    (hstep : IsDiscreteLivensStep L g h q₀ q₁ v₀ v₁ p₀ p₁ lam)
    (hh : h ≠ 0) (hg₀ : ∀ k : Fin m, g k q₀ = 0) :
    generalizedEnergy L q₁ v₁ p₁ = generalizedEnergy L q₀ v₀ p₀ := by
  obtain ⟨hq, hp, hpv, hg₁⟩ := hstep
  have h1 :
      h * ⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ =
        h * ⟪partitionedGonzalezGrad₁ L q₀ q₁ v₀ v₁, q₁ - q₀⟫_ℝ := by
    rw [← real_inner_smul_right, ← hq, hp, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, sum_inner, inner_smul_left, inner_gonzalezDiscreteGrad_sub,
      hg₁, hg₀, sub_self, mul_zero, Finset.sum_const_zero, sub_zero]
  have h2 :
      h * ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ =
        h * ⟪partitionedGonzalezGrad₂ L q₀ q₁ v₀ v₁, v₁ - v₀⟫_ℝ := by
    rw [hpv]
  have hsum :
      h * (⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ + ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ) =
        h * (L q₁ v₁ - L q₀ v₀) := by
    rw [mul_add, h1, h2, ← mul_add, inner_partitionedGonzalezGrad_add]
  have hcancel := mul_left_cancel₀ hh hsum
  rw [inner_sub_thetaWeight_add_thetaWeight_inner_sub] at hcancel
  rw [generalizedEnergy_def, generalizedEnergy_def]
  linarith

/-- **Discrete conservation of generalized energy for mechanical systems (`main.tex:347-367`)**:
along a step of `\label{HP_EL_discrete_2}` with `h ≠ 0` and `g k q₀ = 0`, the discrete
generalized energy `discreteGeneralizedEnergy M V` is conserved. -/
theorem discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensStep {m : ℕ}
    {M : E → E →L[ℝ] E} {V : E → ℝ} {g : Fin m → E → ℝ} {h : ℝ}
    {q₀ q₁ v₀ v₁ p₀ p₁ : E} {lam : Fin m → ℝ}
    (hstep : IsDiscreteMechanicalLivensStep M V g h q₀ q₁ v₀ v₁ p₀ p₁ lam)
    (hh : h ≠ 0) (hg₀ : ∀ k : Fin m, g k q₀ = 0) :
    discreteGeneralizedEnergy M V q₁ v₁ p₁ = discreteGeneralizedEnergy M V q₀ v₀ p₀ := by
  obtain ⟨hq, hp, hpv, hg₁⟩ := hstep
  have h1 :
      h * ⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ =
        h * (⟪partitionedGonzalezGrad₁ (kineticEnergy M) q₀ q₁ v₀ v₁, q₁ - q₀⟫_ℝ -
          (V q₁ - V q₀)) := by
    rw [← real_inner_smul_right, ← hq, hp, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, sum_inner, inner_smul_left, inner_gonzalezDiscreteGrad_sub,
      hg₁, hg₀, sub_self, mul_zero, Finset.sum_const_zero, sub_zero]
    ring
  have h2 :
      h * ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ =
        h * ⟪partitionedGonzalezGrad₂ (kineticEnergy M) q₀ q₁ v₀ v₁, v₁ - v₀⟫_ℝ := by
    rw [hpv]
  have hsum :
      h * (⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ + ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ) =
        h * ((kineticEnergy M q₁ v₁ - kineticEnergy M q₀ v₀) - (V q₁ - V q₀)) := by
    calc
      h * (⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ + ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ)
          = h * ⟪p₁ - p₀, thetaWeight (0 : ℝ) v₀ v₁⟫_ℝ +
              h * ⟪thetaWeight (0 : ℝ) p₀ p₁, v₁ - v₀⟫_ℝ := by ring
      _ = h * (⟪partitionedGonzalezGrad₁ (kineticEnergy M) q₀ q₁ v₀ v₁, q₁ - q₀⟫_ℝ +
              ⟪partitionedGonzalezGrad₂ (kineticEnergy M) q₀ q₁ v₀ v₁, v₁ - v₀⟫_ℝ -
              (V q₁ - V q₀)) := by
            rw [h1, h2]
            ring
      _ = h * ((kineticEnergy M q₁ v₁ - kineticEnergy M q₀ v₀) - (V q₁ - V q₀)) := by
            rw [inner_partitionedGonzalezGrad_add]
  have hcancel := mul_left_cancel₀ hh hsum
  rw [inner_sub_thetaWeight_add_thetaWeight_inner_sub,
    kineticEnergy_def, kineticEnergy_def] at hcancel
  rw [discreteGeneralizedEnergy_def, discreteGeneralizedEnergy_def]
  linarith

/-- Multi-step conservation of holonomic constraints and generalized energy along any `N`-step
trajectory of `\label{HP_EL_discrete}` with `h ≠ 0` and consistent initial constraints
`g k (q 0) = 0`. -/
theorem generalizedEnergy_eq_of_isDiscreteLivensTrajectory {m : ℕ} {L : E → E → ℝ}
    {g : Fin m → E → ℝ} {h : ℝ} {q v p : ℕ → E} {lam : ℕ → Fin m → ℝ} {N : ℕ}
    (htraj : IsDiscreteLivensTrajectory L g h q v p lam N)
    (hh : h ≠ 0) (hg₀ : ∀ k : Fin m, g k (q 0) = 0) :
    ∀ n ≤ N,
      (∀ k : Fin m, g k (q n) = 0) ∧
      generalizedEnergy L (q n) (v n) (p n) = generalizedEnergy L (q 0) (v 0) (p 0) := by
  intro n hn
  induction n with
  | zero => exact ⟨hg₀, rfl⟩
  | succ n ih =>
    have hnlt : n < N := Nat.lt_of_succ_le hn
    obtain ⟨hgn, hEn⟩ := ih hnlt.le
    have hstep := htraj n hnlt
    refine ⟨hstep.2.2.2, ?_⟩
    rw [generalizedEnergy_eq_of_isDiscreteLivensStep hstep hh hgn, hEn]

/-- Multi-step conservation of holonomic constraints and discrete generalized energy along any
`N`-step trajectory of `\label{HP_EL_discrete_2}` with `h ≠ 0` and `g k (q 0) = 0`. -/
theorem discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensTrajectory {m : ℕ}
    {M : E → E →L[ℝ] E} {V : E → ℝ} {g : Fin m → E → ℝ} {h : ℝ}
    {q v p : ℕ → E} {lam : ℕ → Fin m → ℝ} {N : ℕ}
    (htraj : IsDiscreteMechanicalLivensTrajectory M V g h q v p lam N)
    (hh : h ≠ 0) (hg₀ : ∀ k : Fin m, g k (q 0) = 0) :
    ∀ n ≤ N,
      (∀ k : Fin m, g k (q n) = 0) ∧
      discreteGeneralizedEnergy M V (q n) (v n) (p n) =
        discreteGeneralizedEnergy M V (q 0) (v 0) (p 0) := by
  intro n hn
  induction n with
  | zero => exact ⟨hg₀, rfl⟩
  | succ n ih =>
    have hnlt : n < N := Nat.lt_of_succ_le hn
    obtain ⟨hgn, hEn⟩ := ih hnlt.le
    have hstep := htraj n hnlt
    refine ⟨hstep.2.2.2, ?_⟩
    rw [discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensStep hstep hh hgn, hEn]

end DiscreteEnergyConservation

section DiscreteFiberDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Discrete fiber derivative for mechanical systems (`main.tex:377-382`)**: for a
self-adjoint configuration-dependent mass operator `M`,
the discrete fiber relation `thetaWeight 0 p₀ p₁ = partitionedGonzalezGrad₂ (kineticEnergy M) ...`
evaluates to `(1 / 2) • (M q₀ v_{1/2} + M q₁ v_{1/2})`. -/
theorem discreteFiberDerivative_mechanical {M : E → E →L[ℝ] E}
    (hM : ∀ q, IsSelfAdjoint (M q)) {q₀ q₁ v₀ v₁ p₀ p₁ : E}
    (hpv : thetaWeight (0 : ℝ) p₀ p₁ =
      partitionedGonzalezGrad₂ (kineticEnergy M) q₀ q₁ v₀ v₁) :
    thetaWeight (0 : ℝ) p₀ p₁ =
      (1 / 2 : ℝ) • (M q₀ (thetaWeight (0 : ℝ) v₀ v₁) + M q₁ (thetaWeight (0 : ℝ) v₀ v₁)) := by
  rw [hpv]
  exact partitionedGonzalezGrad₂_kinetic M hM q₀ q₁ v₀ v₁

/-- **Preservation of the continuous fiber derivative for constant mass operators
(Proposition `main.tex:377-382`)**: when `M q ≡ M₀` is independent of configuration and
self-adjoint, `\label{HP_EL3_discrete_2}` yields `p_{1/2} = M₀ v_{1/2}`, so `p₀ = M₀ v₀`
implies `p₁ = M₀ v₁`. -/
theorem fiberDerivative_preserved_of_constMass {M₀ : E →L[ℝ] E} (hM₀ : IsSelfAdjoint M₀)
    {q₀ q₁ v₀ v₁ p₀ p₁ : E}
    (hpv : thetaWeight (0 : ℝ) p₀ p₁ =
      partitionedGonzalezGrad₂ (kineticEnergy (fun _ ↦ M₀)) q₀ q₁ v₀ v₁)
    (hp₀ : p₀ = M₀ v₀) :
    p₁ = M₀ v₁ := by
  change thetaWeight (0 : ℝ) p₀ p₁ =
    partitionedGonzalezGrad₂ (fun _ v ↦ (1 / 2 : ℝ) * ⟪v, M₀ v⟫_ℝ) q₀ q₁ v₀ v₁ at hpv
  rw [partitionedGonzalezGrad₂_constKinetic M₀ hM₀] at hpv
  have hmid : (1 / 2 : ℝ) • (p₀ + p₁) = (1 / 2 : ℝ) • (M₀ v₀ + M₀ v₁) := by
    simpa [thetaWeight_zero, map_add, map_smul] using hpv
  have hsum : p₀ + p₁ = M₀ v₀ + M₀ v₁ := by
    have h2 := congrArg (fun x : E ↦ (2 : ℝ) • x) hmid
    simpa [smul_smul] using h2
  rw [hp₀] at hsum
  exact add_left_cancel hsum

/-- Multi-step preservation of the continuous fiber derivative `p n = M₀ (v n)` along any
trajectory of `\label{HP_EL_discrete_2}` with a constant self-adjoint mass operator `M₀` and
consistent initial momentum `p 0 = M₀ (v 0)`. -/
theorem fiberDerivative_preserved_of_constMass_trajectory {m : ℕ} {M₀ : E →L[ℝ] E}
    (hM₀ : IsSelfAdjoint M₀) {V : E → ℝ} {g : Fin m → E → ℝ} {h : ℝ}
    {q v p : ℕ → E} {lam : ℕ → Fin m → ℝ} {N : ℕ}
    (htraj : IsDiscreteMechanicalLivensTrajectory (fun _ ↦ M₀) V g h q v p lam N)
    (hp₀ : p 0 = M₀ (v 0)) :
    ∀ n ≤ N, p n = M₀ (v n) := by
  intro n hn
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    have hnlt : n < N := Nat.lt_of_succ_le hn
    exact fiberDerivative_preserved_of_constMass hM₀ (htraj n hnlt).2.2.1 (ih hnlt.le)

private noncomputable def witnessMass :
    EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun q ↦
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + q.ofLp 0 ^ 2) * v.ofLp 0, v.ofLp 1]
      map_add' := fun u w ↦ by
        ext i
        fin_cases i
        · simp
          ring
        · simp
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i
        · simp
          ring
        · simp }

private noncomputable def witnessForce : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2, 0]

private noncomputable def witnessPot (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪witnessForce, q⟫_ℝ

private noncomputable def witnessQ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private noncomputable def witnessQ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def witnessV₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private noncomputable def witnessV₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
private noncomputable def witnessP₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private noncomputable def witnessP₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]

private lemma witnessMass_isSelfAdjoint (q : EuclideanSpace ℝ (Fin 2)) :
    IsSelfAdjoint (witnessMass q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  simp [witnessMass, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma witness_initial_fiber :
    witnessP₀ = witnessMass witnessQ₀ witnessV₀ := by
  ext i
  fin_cases i <;> simp [witnessMass, witnessQ₀, witnessV₀, witnessP₀]

private lemma witness_isDiscreteMechanicalLivensStep :
    IsDiscreteMechanicalLivensStep witnessMass witnessPot Fin.elim0 1
      witnessQ₀ witnessQ₁ witnessV₀ witnessV₁ witnessP₀ witnessP₁ Fin.elim0 := by
  have hG1 :
      partitionedGonzalezGrad₁ (kineticEnergy witnessMass)
        witnessQ₀ witnessQ₁ witnessV₀ witnessV₁ = WithLp.toLp 2 ![1, 0] := by
    have hG1_v0 :
        gonzalezDiscreteGrad (fun q ↦ kineticEnergy witnessMass q witnessV₀)
          witnessQ₀ witnessQ₁ = 0 := by
      have hv0 : witnessV₀ = 0 := by
        ext i
        fin_cases i <;> simp [witnessV₀]
      have hfn : (fun q ↦ kineticEnergy witnessMass q witnessV₀) = fun _ ↦ 0 := by
        ext q
        rw [hv0, kineticEnergy_zero_vel]
      rw [hfn]
      exact gonzalezDiscreteGrad_const 0 witnessQ₀ witnessQ₁
    have hG1_v1 :
        gonzalezDiscreteGrad (fun q ↦ kineticEnergy witnessMass q witnessV₁)
          witnessQ₀ witnessQ₁ = WithLp.toLp 2 ![2, 0] := by
      have hz : thetaWeight (0 : ℝ) witnessQ₀ witnessQ₁ = WithLp.toLp 2 ![1 / 2, 0] := by
        ext i
        fin_cases i <;> simp [thetaWeight_zero, witnessQ₀, witnessQ₁]
      let pr₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      have hfn :
          (fun q ↦ kineticEnergy witnessMass q witnessV₁) =
            fun q ↦ 2 * (1 + pr₀ q * pr₀ q) := by
        ext q
        simp [kineticEnergy_def, witnessMass, witnessV₁, pr₀,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        ring
      have hd :
          HasFDerivAt (fun q ↦ kineticEnergy witnessMass q witnessV₁)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![2, 0]))
            (thetaWeight (0 : ℝ) witnessQ₀ witnessQ₁) := by
        rw [hfn]
        have hpr : HasFDerivAt pr₀ pr₀ (thetaWeight (0 : ℝ) witnessQ₀ witnessQ₁) :=
          pr₀.hasFDerivAt
        have hsum :=
          ((hasFDerivAt_const (1 : ℝ) (thetaWeight (0 : ℝ) witnessQ₀ witnessQ₁)).add
            (hpr.mul hpr)).const_mul 2
        refine hsum.congr_fderiv ?_
        ext w
        simp [pr₀, hz, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        ring
      rw [gonzalezDiscreteGrad_def, hasFDerivAt_gradient hd]
      have hnum :
          kineticEnergy witnessMass witnessQ₁ witnessV₁ -
            kineticEnergy witnessMass witnessQ₀ witnessV₁ -
            ⟪(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)), witnessQ₁ - witnessQ₀⟫_ℝ = 0 := by
        simp [kineticEnergy_def, witnessMass, witnessQ₀, witnessQ₁, witnessV₁,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
          dotProduct, Fin.sum_univ_two]
        norm_num
      rw [hnum]
      simp
    rw [partitionedGonzalezGrad₁_def, hG1_v0, hG1_v1, zero_add]
    ext i
    fin_cases i <;> simp
  have hG2 :
      partitionedGonzalezGrad₂ (kineticEnergy witnessMass)
        witnessQ₀ witnessQ₁ witnessV₀ witnessV₁ = WithLp.toLp 2 ![3 / 2, 0] := by
    change
      partitionedGonzalezGrad₂ (fun q v ↦ (1 / 2 : ℝ) * ⟪v, witnessMass q v⟫_ℝ)
        witnessQ₀ witnessQ₁ witnessV₀ witnessV₁ = WithLp.toLp 2 ![3 / 2, 0]
    rw [partitionedGonzalezGrad₂_kinetic witnessMass witnessMass_isSelfAdjoint
      witnessQ₀ witnessQ₁ witnessV₀ witnessV₁]
    ext i
    fin_cases i <;>
      simp [witnessMass, thetaWeight_zero, witnessQ₀, witnessQ₁, witnessV₀, witnessV₁]
    norm_num
  refine ⟨?_, ?_, ?_, fun k ↦ Fin.elim0 k⟩
  · ext i
    fin_cases i <;>
      simp [thetaWeight_zero, witnessQ₀, witnessQ₁, witnessV₀, witnessV₁]
  · rw [hG1]
    have hVgrad : gonzalezDiscreteGrad witnessPot witnessQ₀ witnessQ₁ = witnessForce :=
      gonzalezDiscreteGrad_inner_left witnessForce witnessQ₀ witnessQ₁
    rw [hVgrad]
    ext i
    fin_cases i <;> simp [witnessP₀, witnessP₁, witnessForce]
    norm_num
  · rw [hG2]
    ext i
    fin_cases i <;> simp [thetaWeight_zero, witnessP₀, witnessP₁]
    norm_num

/-- **Counterexample for variable mass operators (Proposition `main.tex:377-382`)**: on
`EuclideanSpace ℝ (Fin 2)` with the self-adjoint configuration-dependent mass operator
`(M q v)₀ = (1 + q₀ ^ 2) * v₀`, `(M q v)₁ = v₁` and linear potential `V(q) = -2 * q₀`, a
single valid step of `\label{HP_EL_discrete_2}` with `h = 1` starting from consistent initial
data `p₀ = M q₀ v₀` produces `p₁ ≠ M q₁ v₁`. -/
theorem exists_variableMass_fiberDerivative_ne :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ q₁ v₀ v₁ p₀ p₁ : EuclideanSpace ℝ (Fin 2)),
      (∀ q, IsSelfAdjoint (M q)) ∧
      p₀ = M q₀ v₀ ∧
      IsDiscreteMechanicalLivensStep M V Fin.elim0 1 q₀ q₁ v₀ v₁ p₀ p₁ Fin.elim0 ∧
      p₁ ≠ M q₁ v₁ := by
  refine ⟨witnessMass, witnessPot, witnessQ₀, witnessQ₁, witnessV₀, witnessV₁,
    witnessP₀, witnessP₁, witnessMass_isSelfAdjoint, witness_initial_fiber,
    witness_isDiscreteMechanicalLivensStep, ?_⟩
  intro hEq
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hEq
  simp [witnessMass, witnessQ₁, witnessV₁, witnessP₁] at h0
  norm_num at h0

end DiscreteFiberDerivative

section DiscreteTotalEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Discrete total energy `E_tot(q, v) = (1 / 2) * ⟪v, M q v⟫ + V q`. -/
noncomputable def discreteTotalEnergy (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) : ℝ :=
  totalEnergy M V q v

omit [CompleteSpace E] in
lemma discreteTotalEnergy_def (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) :
    discreteTotalEnergy M V q v = totalEnergy M V q v :=
  rfl

omit [CompleteSpace E] in
/-- **Equality of discrete generalized energy and discrete total energy along `p = M(q) v`
(Remark `main.tex:407-413`)**. -/
theorem discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber
    (M : E → E →L[ℝ] E) (V : E → ℝ) {q v p : E} (hp : p = M q v) :
    discreteGeneralizedEnergy M V q v p = discreteTotalEnergy M V q v := by
  rw [discreteGeneralizedEnergy_eq_generalizedEnergy, discreteTotalEnergy_def]
  exact generalizedEnergy_eq_totalEnergy_of_fiber M V hp

/-- **Conservation of discrete total energy for constant mass operators
(Remark `main.tex:407-413`)**: along any `N`-step trajectory of `\label{HP_EL_discrete_2}` with
constant self-adjoint mass operator `M₀`, nonzero step size `h ≠ 0`, consistent initial
constraints `g k (q 0) = 0`, and consistent initial momentum `p 0 = M₀ (v 0)`, the discrete total
energy `discreteTotalEnergy (fun _ ↦ M₀) V (q n) (v n)` is conserved for all `n ≤ N`. -/
theorem discreteTotalEnergy_eq_of_constMass_trajectory {m : ℕ} {M₀ : E →L[ℝ] E}
    (hM₀ : IsSelfAdjoint M₀) {V : E → ℝ} {g : Fin m → E → ℝ} {h : ℝ}
    {q v p : ℕ → E} {lam : ℕ → Fin m → ℝ} {N : ℕ}
    (htraj : IsDiscreteMechanicalLivensTrajectory (fun _ ↦ M₀) V g h q v p lam N)
    (hh : h ≠ 0) (hg₀ : ∀ k : Fin m, g k (q 0) = 0) (hp₀ : p 0 = M₀ (v 0)) :
    ∀ n ≤ N,
      discreteTotalEnergy (fun _ ↦ M₀) V (q n) (v n) =
        discreteTotalEnergy (fun _ ↦ M₀) V (q 0) (v 0) := by
  intro n hn
  have hfibn : p n = M₀ (v n) :=
    fiberDerivative_preserved_of_constMass_trajectory hM₀ htraj hp₀ n hn
  have hEn :
      discreteGeneralizedEnergy (fun _ ↦ M₀) V (q n) (v n) (p n) =
        discreteGeneralizedEnergy (fun _ ↦ M₀) V (q 0) (v 0) (p 0) :=
    (discreteGeneralizedEnergy_eq_of_isDiscreteMechanicalLivensTrajectory htraj hh hg₀ n hn).2
  rw [← discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber (fun _ ↦ M₀) V hfibn,
    ← discreteGeneralizedEnergy_eq_discreteTotalEnergy_of_fiber (fun _ ↦ M₀) V hp₀]
  exact hEn

/-- **Non-equality of discrete generalized energy and discrete total energy for variable mass
operators (Remark `main.tex:407-413`)**: on `EuclideanSpace ℝ (Fin 2)`, after a single valid
step of `\label{HP_EL_discrete_2}` starting from consistent initial data `p₀ = M q₀ v₀`, the
conserved discrete generalized energy `discreteGeneralizedEnergy M V q₁ v₁ p₁` differs strictly
from the discrete total energy `discreteTotalEnergy M V q₁ v₁`. -/
theorem exists_discreteGeneralizedEnergy_ne_discreteTotalEnergy :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ q₁ v₀ v₁ p₀ p₁ : EuclideanSpace ℝ (Fin 2)),
      (∀ q, IsSelfAdjoint (M q)) ∧
      p₀ = M q₀ v₀ ∧
      IsDiscreteMechanicalLivensStep M V Fin.elim0 1 q₀ q₁ v₀ v₁ p₀ p₁ Fin.elim0 ∧
      discreteGeneralizedEnergy M V q₁ v₁ p₁ ≠ discreteTotalEnergy M V q₁ v₁ := by
  refine ⟨witnessMass, witnessPot, witnessQ₀, witnessQ₁, witnessV₀, witnessV₁,
    witnessP₀, witnessP₁, witnessMass_isSelfAdjoint, witness_initial_fiber,
    witness_isDiscreteMechanicalLivensStep, ?_⟩
  simp [discreteGeneralizedEnergy_def, discreteTotalEnergy_def, totalEnergy_def,
    kineticEnergy_def, witnessMass, witnessPot, witnessForce,
    witnessQ₁, witnessV₁, witnessP₁,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  norm_num

end DiscreteTotalEnergy

end Papers.arxiv_2312_02825
