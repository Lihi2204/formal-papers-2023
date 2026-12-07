module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.PoissonMap
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2308_15349.CoadjointReduction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Kirchhoff `SE(3)` Underwater Vehicle Lie–Poisson Dynamics, LPNets, and Frame Reconstruction

Formalization of Section 5.4 of Eldred, Gay-Balmaz, Huraka, and Putkaradze, *Lie-Poisson Neural
Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*
(`arXiv:2308.15349v1`), under standard Lean axioms: the `𝔰𝔢(3)*` semidirect Lie–Poisson operator
`se3PoissonField`, bracket formula, Jacobi identity (`isPoissonOperatorField_se3PoissonField`),
Kirchhoff Hamiltonian `kirchhoffHamiltonian`, Kirchhoff ODEs, and Casimirs `se3CasimirNormSq` and
`se3CasimirHelicity`; LPNets linear rotation/shear test flows and the `SE(3)` coadjoint Poisson
map bridge (`isPoissonMap_se3CoadjointMap`); moving-frame formulas, counterexamples for the three
compiled-source discrepancies (`se3Xi2Printed_not_orth_counterexample`,
`se3Xi2Printed_not_unit_counterexample`, `se3TildeBPrinted_counterexample`,
`se3PrintedAngle_counterexample`), and sharp repaired 4-parameter reconstruction and unconditional
Casimir conservation (`se3EvalStep_conserves_casimirs`, `se3FourParam_exact_reconstruction`).

## Main declarations

- `se3AngMom`, `se3LinMom`, `se3State`, `se3PoissonField`, `noncanonicalBracket_se3PoissonField`,
  `isPoissonOperatorField_se3PoissonField`, `kirchhoffHamiltonian`,
  `noncanonicalHamiltonianVec_se3PoissonField`, `noncanonicalHamiltonianVec_kirchhoffHamiltonian`,
  `se3CasimirNormSq`, `se3CasimirHelicity`, `isCasimirInvariant_se3CasimirNormSq`,
  `isCasimirInvariant_se3CasimirHelicity`, `kirchhoff_trajectory_conserves_energy_and_casimirs`.
- `se3LinRotHam`, `se3LinShearHam`, `se3RotFlow_solves_linRotHam`,
  `se3ShearFlow_solves_linShearHam`, `se3CoadjointMap`, `isPoissonMap_se3CoadjointMap`,
  `se3CoadjointMap_preserves_casimirs`.
- `vecNorm3`, `se3DataAxis`, `se3Xi1`, `se3Xi2Printed`, `se3Xi2`,
  `se3Xi2Printed_not_orth_counterexample`, `se3Xi2Printed_not_unit_counterexample`,
  `se3Xi_orthonormal_and_reconstruct`, `se3FrameE1`, `se3FrameE2`, `se3FrameE_orthonormal`,
  `se3TildeBPrinted`, `se3TildeBPrinted_counterexample`, `se3TildeB`, `se3ShearVec`,
  `se3ShearVec_cross_and_exact_update`, `se3PrintedAngle_counterexample`, `se3EvalStep`,
  `se3EvalStep_conserves_casimirs`, `se3EncodeFourParams`, `se3ReconstructFourParams`,
  `se3FourParam_exact_reconstruction`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 1322–1458):
  Section 5.4, Eqs. (60)–(69) (`Main_Elsarticle.tex:1328-1422`).

## Formalization Notes

- Eq. (65) (`Main_Elsarticle.tex:1376-1380`): $\boldsymbol{\xi}^2_j$ uses
  $\mathbf{p}^f_j \times \boldsymbol{\xi}_1 / \|\mathbf{p}^0_j \times \mathbf{e}_1\|$ instead of
  $\mathbf{p}^0_j \times \boldsymbol{\xi}^1_j / \|\mathbf{p}^0_j\|$
  (`se3Xi2Printed_not_orth_counterexample`, `se3Xi2Printed_not_unit_counterexample`,
  `se3Xi_orthonormal_and_reconstruct`).
- Eq. (68) (`Main_Elsarticle.tex:1398-1402`): $\widetilde{b}^{1,2}$ projects
  $\boldsymbol{\Pi}^f - \boldsymbol{\Pi}^0$ instead of $\boldsymbol{\Pi}^* - \boldsymbol{\Pi}^f$,
  with coadjoint shear vector $b = \|\mathbf{p}^f\|^{-1}(\widetilde{b}^2 \mathbf{E}_1 -
  \widetilde{b}^1 \mathbf{E}_2)$ (`se3TildeBPrinted_counterexample`,
  `se3ShearVec_cross_and_exact_update`).
- Evaluation Step 3 (`Main_Elsarticle.tex:1416`):
  $\arcsin(\|\mathbf{A}\| h / \|\mathbf{p}_0\|^2)$ divides a second time by $\|\mathbf{p}_0\|^2$
  after Eq. (64) (`Main_Elsarticle.tex:1371-1374`) already normalized by
  $\|\mathbf{p}_0\|\,\|\mathbf{p}_f\|$ (`se3PrintedAngle_counterexample`,
  `se3FourParam_exact_reconstruction`). `se3FourParam_exact_reconstruction` also makes explicit the
  non-collinearity (`p₀ ⨯₃ ![1, 0, 0] ≠ 0`, `p₀ ⨯₃ pf ≠ 0`) and acute-angle (`0 ≤ p₀ ⬝ᵥ pf`) guards.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Matrix TauCeti
open scoped Matrix Topology

/-! ### 1. `𝔰𝔢(3)*` State Coordinates, Lie–Poisson Bracket, Kirchhoff ODEs & Casimirs -/

private lemma sum_fin_six (f : Fin 6 → ℝ) :
    (∑ k : Fin 6, f k) = (∑ i : Fin 3, f (Fin.castAdd 3 i)) + ∑ i : Fin 3, f (i.addNat 3) := by
  rw [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]; dsimp; ring

private lemma partialDeriv_coord_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact partialDeriv_coord_self i x
  · exact partialDeriv_coord_of_ne hij x

/-- Angular momentum projection `Π : Fin 3 → ℝ` of `y : Fin 6 → ℝ`. -/
def se3AngMom (y : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ y (Fin.castAdd 3 i)
@[simp, grind =] theorem se3AngMom_apply (y : Fin 6 → ℝ) (i : Fin 3) :
    se3AngMom y i = y (Fin.castAdd 3 i) := by rfl

/-- Linear momentum projection `p : Fin 3 → ℝ` of `y : Fin 6 → ℝ`. -/
def se3LinMom (y : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ y (i.addNat 3)
@[simp, grind =] theorem se3LinMom_apply (y : Fin 6 → ℝ) (i : Fin 3) :
    se3LinMom y i = y (i.addNat 3) := by rfl

/-- Phase-space state `y = (m₁, m₂, m₃, p₁, p₂, p₃) : Fin 6 → ℝ` on `𝔰𝔢(3)* ≃ ℝ³ × ℝ³`. -/
def se3State (m p : Fin 3 → ℝ) : Fin 6 → ℝ :=
  fun k ↦ if hk : k.1 < 3 then m ⟨k.1, hk⟩ else p ⟨k.1 - 3, by omega⟩
@[simp, grind =] theorem se3State_castAdd (m p : Fin 3 → ℝ) (i : Fin 3) :
    se3State m p (Fin.castAdd 3 i) = m i := by simp [se3State, i.isLt]
@[simp, grind =] theorem se3State_addNat (m p : Fin 3 → ℝ) (i : Fin 3) :
    se3State m p (i.addNat 3) = p i := by simp [se3State]
@[simp, grind =] theorem se3AngMom_se3State (m p : Fin 3 → ℝ) :
    se3AngMom (se3State m p) = m := funext <| se3State_castAdd m p
@[simp, grind =] theorem se3LinMom_se3State (m p : Fin 3 → ℝ) :
    se3LinMom (se3State m p) = p := funext <| se3State_addNat m p
@[simp, grind =] theorem se3State_angMom_linMom (y : Fin 6 → ℝ) :
    se3State (se3AngMom y) (se3LinMom y) = y := by ext k; fin_cases k <;> rfl

/-- Dot product on `Fin 6 → ℝ` splits into angular plus linear `ℝ³` dot products. -/
theorem dotProduct_se3State (m₁ p₁ m₂ p₂ : Fin 3 → ℝ) :
    se3State m₁ p₁ ⬝ᵥ se3State m₂ p₂ = m₁ ⬝ᵥ m₂ + p₁ ⬝ᵥ p₂ := by simp [dotProduct, sum_fin_six]

/-- Partial gradient in angular momentum of `F (se3State m p)`. -/
theorem grad_comp_se3State_left {F : (Fin 6 → ℝ) → ℝ} {m p : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (se3State m p)) :
    grad (fun m' ↦ F (se3State m' p)) m = se3AngMom (grad F (se3State m p)) := by
  ext i; rw [grad_apply, se3AngMom_apply, grad_apply]
  change partialDeriv i (F ∘ fun m' ↦ se3State m' p) m = _
  rw [partialDeriv_comp_vec (φ := fun m' ↦ se3State m' p) hF (differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, se3State] <;>
        first | exact differentiableAt_apply _ m | exact differentiableAt_const _) i,
    sum_fin_six]
  simp only [se3State_castAdd, se3State_addNat, partialDeriv_coord_ite, partialDeriv_const,
    mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Partial gradient in linear momentum of `F (se3State m p)`. -/
theorem grad_comp_se3State_right {F : (Fin 6 → ℝ) → ℝ} {m p : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (se3State m p)) :
    grad (fun p' ↦ F (se3State m p')) p = se3LinMom (grad F (se3State m p)) := by
  ext i; rw [grad_apply, se3LinMom_apply, grad_apply]
  change partialDeriv i (F ∘ fun p' ↦ se3State m p') p = _
  rw [partialDeriv_comp_vec (φ := fun p' ↦ se3State m p') hF (differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, se3State] <;>
        first | exact differentiableAt_apply _ p | exact differentiableAt_const _) i,
    sum_fin_six]
  simp only [se3State_castAdd, se3State_addNat, partialDeriv_coord_ite, partialDeriv_const,
    mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Semidirect `6 × 6` Lie–Poisson operator `[[Π^, p^], [p^, 0]]` on `𝔰𝔢(3)*`. -/
def se3PoissonField (y : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then crossProductMatrix ℝ (se3AngMom y) ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else crossProductMatrix ℝ (se3LinMom y) ⟨i.1, hi⟩ ⟨j.1 - 3, by omega⟩
    else
      if hj : j.1 < 3 then crossProductMatrix ℝ (se3LinMom y) ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩ else 0

/-- Block action of `se3PoissonField y` on `se3State u v`. -/
@[simp] theorem se3PoissonField_mulVec_se3State (y : Fin 6 → ℝ) (u v : Fin 3 → ℝ) :
    (se3PoissonField y).mulVec (se3State u v) =
      se3State (se3AngMom y ⨯₃ u + se3LinMom y ⨯₃ v) (se3LinMom y ⨯₃ u) := by
  ext k; fin_cases k <;>
    simp [se3PoissonField, se3State, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      crossProductMatrix_apply] <;> ring

/-- Pointwise skew-symmetry `(se3PoissonField y)ᵀ = -se3PoissonField y`. -/
theorem isSkewSymmetricOperatorField_se3PoissonField :
    IsSkewSymmetricOperatorField se3PoissonField := fun y ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [se3PoissonField, crossProductMatrix_apply]

/-- Explicit semidirect Lie–Poisson bracket formula on `𝔰𝔢(3)*`:
`{F, H}(y) = -Π ⬝ᵥ (∇_Π F ⨯₃ ∇_Π H) - p ⬝ᵥ (∇_Π F ⨯₃ ∇_p H - ∇_Π H ⨯₃ ∇_p F)`. -/
theorem noncanonicalBracket_se3PoissonField (F H : (Fin 6 → ℝ) → ℝ) (y : Fin 6 → ℝ) :
    noncanonicalBracket se3PoissonField F H y =
      -(se3AngMom y ⬝ᵥ (se3AngMom (grad F y) ⨯₃ se3AngMom (grad H y))) -
        se3LinMom y ⬝ᵥ (se3AngMom (grad F y) ⨯₃ se3LinMom (grad H y) -
          se3AngMom (grad H y) ⨯₃ se3LinMom (grad F y)) := by
  rw [noncanonicalBracket_apply]
  conv_lhs => rw [← se3State_angMom_linMom (grad F y), ← se3State_angMom_linMom (grad H y)]
  rw [se3PoissonField_mulVec_se3State, dotProduct_se3State]
  simp only [dotProduct, Fin.sum_univ_three, crossProduct_apply_zero, crossProduct_apply_one,
    crossProduct_apply_two, Pi.add_apply, Pi.sub_apply]; ring

private lemma se3PoissonField_entry_deriv (i j k : Fin 6) (y : Fin 6 → ℝ) :
    DifferentiableAt ℝ (fun z ↦ se3PoissonField z i j) y ∧
      partialDeriv k (fun z ↦ se3PoissonField z i j) y =
        se3PoissonField (Pi.single k 1) i j := by
  let c : Fin 6 → ℝ := fun d ↦ se3PoissonField (Pi.single d 1) i j
  have hc : ∀ z : Fin 6 → ℝ, se3PoissonField z i j = ∑ d : Fin 6, c d * z d := fun z ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [c, Fin.sum_univ_six, se3PoissonField, se3AngMom, se3LinMom, crossProductMatrix_apply]
  rw [funext hc, hc (Pi.single k 1)]
  refine ⟨DifferentiableAt.fun_sum (u := Finset.univ) (A := fun d (z : Fin 6 → ℝ) ↦ c d * z d)
    fun d _ ↦ (differentiableAt_apply d y).const_mul (c d), ?_⟩
  rw [partialDeriv_finset_sum Finset.univ (f := fun d z ↦ c d * z d) k
    fun d _ ↦ (differentiableAt_apply d y).const_mul (c d)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [partialDeriv_const_mul, partialDeriv_coord_ite, Pi.single_apply]
  by_cases hdk : d = k
  · subst hdk; simp
  · simp [hdk, Ne.symm hdk]

/-- `se3PoissonField` is a genuine Poisson operator field (skew-symmetry + Jacobi identity on all
`C^2` observables). -/
theorem isPoissonOperatorField_se3PoissonField : IsPoissonOperatorField se3PoissonField := by
  refine ⟨isSkewSymmetricOperatorField_se3PoissonField, fun f g h hf hg hh y ↦ ?_⟩
  let A := se3PoissonField y
  have hgrad_split : ∀ (v w : (Fin 6 → ℝ) → ℝ), ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      grad (noncanonicalBracket se3PoissonField v w) y =
        se3State (-(se3AngMom (grad v y) ⨯₃ se3AngMom (grad w y)))
          (-(se3AngMom (grad v y) ⨯₃ se3LinMom (grad w y) -
              se3AngMom (grad w y) ⨯₃ se3LinMom (grad v y))) +
          grad (noncanonicalBracket (fun _ ↦ A) v w) y := fun v w hv hw ↦ by
    ext k; rw [grad_apply, Pi.add_apply, grad_apply]
    have hfn : ∀ B : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ, noncanonicalBracket B v w =
        fun z ↦ ∑ i, ∑ j, B z i j * (partialDeriv i v z * partialDeriv j w z) := fun B ↦
      funext fun z ↦ by
        simp only [noncanonicalBracket_apply, dotProduct, mulVec, grad_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hvw : ∀ i j, DifferentiableAt ℝ (fun z ↦ partialDeriv i v z * partialDeriv j w z) y :=
      fun i j ↦ (differentiableAt_partialDeriv hv.contDiffAt i).fun_mul
        (differentiableAt_partialDeriv hw.contDiffAt j)
    have hB : ∀ i j, DifferentiableAt ℝ (fun z ↦ se3PoissonField z i j) y :=
      fun i j ↦ (se3PoissonField_entry_deriv i j k y).1
    rw [hfn se3PoissonField, hfn (fun _ ↦ A),
      partialDeriv_finset_sum Finset.univ k
        (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hB i j).fun_mul (hvw i j)),
      partialDeriv_finset_sum Finset.univ k
        (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hvw i j).const_mul (A i j))]
    have hlin : (∑ i : Fin 6, ∑ j : Fin 6, se3PoissonField (Pi.single k 1) i j *
          (partialDeriv i v y * partialDeriv j w y)) =
        se3State (-(se3AngMom (grad v y) ⨯₃ se3AngMom (grad w y)))
          (-(se3AngMom (grad v y) ⨯₃ se3LinMom (grad w y) -
              se3AngMom (grad w y) ⨯₃ se3LinMom (grad v y))) k := by
      fin_cases k <;> simp [Fin.sum_univ_six, se3PoissonField, se3AngMom, se3LinMom, se3State,
        crossProductMatrix_apply, grad_apply] <;> ring
    rw [← hlin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_finset_sum Finset.univ k (fun j _ ↦ (hB i j).fun_mul (hvw i j)),
      partialDeriv_finset_sum Finset.univ k (fun j _ ↦ (hvw i j).const_mul (A i j)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [partialDeriv_mul k (hB i j) (hvw i j), (se3PoissonField_entry_deriv i j k y).2,
        partialDeriv_const_mul]
  have hexp : ∀ u v w : (Fin 6 → ℝ) → ℝ, ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      noncanonicalBracket se3PoissonField u (noncanonicalBracket se3PoissonField v w) y =
        (se3AngMom y ⬝ᵥ (se3AngMom (grad u y) ⨯₃ (se3AngMom (grad v y) ⨯₃ se3AngMom (grad w y))) +
          se3LinMom y ⬝ᵥ (se3AngMom (grad u y) ⨯₃
            (se3AngMom (grad v y) ⨯₃ se3LinMom (grad w y) -
              se3AngMom (grad w y) ⨯₃ se3LinMom (grad v y)) -
            (se3AngMom (grad v y) ⨯₃ se3AngMom (grad w y)) ⨯₃ se3LinMom (grad u y))) +
          noncanonicalBracket (fun _ ↦ A) u (noncanonicalBracket (fun _ ↦ A) v w) y :=
    fun u v w hv hw ↦ by
      rw [noncanonicalBracket_apply, hgrad_split v w hv hw, Matrix.mulVec_add, dotProduct_add,
        ← noncanonicalBracket_apply]; congr 1
      conv_lhs => rw [← se3State_angMom_linMom (grad u y)]
      rw [se3PoissonField_mulVec_se3State, dotProduct_se3State]
      simp only [dotProduct, Fin.sum_univ_three, crossProduct_apply_zero, crossProduct_apply_one,
        crossProduct_apply_two, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hconst := satisfiesJacobiIdentity_const_of_transpose_eq_neg
    (isSkewSymmetricOperatorField_se3PoissonField y) f g h hf hg hh y
  have hlie : ∀ m p u₁ v₁ u₂ v₂ u₃ v₃ : Fin 3 → ℝ,
      m ⬝ᵥ (u₁ ⨯₃ (u₂ ⨯₃ u₃) + u₂ ⨯₃ (u₃ ⨯₃ u₁) + u₃ ⨯₃ (u₁ ⨯₃ u₂)) +
        p ⬝ᵥ ((u₁ ⨯₃ (u₂ ⨯₃ v₃ - u₃ ⨯₃ v₂) - (u₂ ⨯₃ u₃) ⨯₃ v₁) +
          (u₂ ⨯₃ (u₃ ⨯₃ v₁ - u₁ ⨯₃ v₃) - (u₃ ⨯₃ u₁) ⨯₃ v₂) +
          (u₃ ⨯₃ (u₁ ⨯₃ v₂ - u₂ ⨯₃ v₁) - (u₁ ⨯₃ u₂) ⨯₃ v₃)) = 0 := fun m p u₁ v₁ u₂ v₂ u₃ v₃ ↦ by
    have h1 : u₁ ⨯₃ (u₂ ⨯₃ u₃) + u₂ ⨯₃ (u₃ ⨯₃ u₁) + u₃ ⨯₃ (u₁ ⨯₃ u₂) = 0 := by
      ext i; fin_cases i <;> simp <;> ring
    have h2 : (u₁ ⨯₃ (u₂ ⨯₃ v₃ - u₃ ⨯₃ v₂) - (u₂ ⨯₃ u₃) ⨯₃ v₁) +
        (u₂ ⨯₃ (u₃ ⨯₃ v₁ - u₁ ⨯₃ v₃) - (u₃ ⨯₃ u₁) ⨯₃ v₂) +
        (u₃ ⨯₃ (u₁ ⨯₃ v₂ - u₂ ⨯₃ v₁) - (u₁ ⨯₃ u₂) ⨯₃ v₃) = 0 := by
      ext i; fin_cases i <;> simp <;> ring
    rw [h1, h2, dotProduct_zero, dotProduct_zero, add_zero]
  have hj := hlie (se3AngMom y) (se3LinMom y) (se3AngMom (grad f y)) (se3LinMom (grad f y))
    (se3AngMom (grad g y)) (se3LinMom (grad g y)) (se3AngMom (grad h y)) (se3LinMom (grad h y))
  rw [jacobiator_apply, hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  rw [jacobiator_apply] at hconst
  simp only [dotProduct, Fin.sum_univ_three, crossProduct_apply_zero, crossProduct_apply_one,
    crossProduct_apply_two, Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith

/-- Kirchhoff underwater-vehicle kinetic Hamiltonian
`H(Π, p) = (1/2) Π ⬝ᵥ (I⁻¹ Π) + (1/2) p ⬝ᵥ (M⁻¹ p)`. -/
def kirchhoffHamiltonian (Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 6 → ℝ) : ℝ :=
  (1 / 2) * (se3AngMom y ⬝ᵥ (Iinv *ᵥ se3AngMom y)) +
    (1 / 2) * (se3LinMom y ⬝ᵥ (Minv *ᵥ se3LinMom y))

theorem kirchhoffHamiltonian_def (Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 6 → ℝ) :
    kirchhoffHamiltonian Iinv Minv y = (1 / 2) * (se3AngMom y ⬝ᵥ (Iinv *ᵥ se3AngMom y)) +
      (1 / 2) * (se3LinMom y ⬝ᵥ (Minv *ᵥ se3LinMom y)) := by rfl

@[simp] theorem kirchhoffHamiltonian_se3State (Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ)
    (m p : Fin 3 → ℝ) : kirchhoffHamiltonian Iinv Minv (se3State m p) =
      (1 / 2) * (m ⬝ᵥ (Iinv *ᵥ m)) + (1 / 2) * (p ⬝ᵥ (Minv *ᵥ p)) := by simp [kirchhoffHamiltonian]

/-- General Kirchhoff equations of motion on `𝔰𝔢(3)*`:
`(Π', p') = (-(∇_Π H ⨯₃ Π) - (∇_p H ⨯₃ p), -(∇_Π H ⨯₃ p))`. -/
theorem noncanonicalHamiltonianVec_se3PoissonField (H : (Fin 6 → ℝ) → ℝ) (y : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec se3PoissonField H y =
      se3State (-(se3AngMom (grad H y) ⨯₃ se3AngMom y) - se3LinMom (grad H y) ⨯₃ se3LinMom y)
        (-(se3AngMom (grad H y) ⨯₃ se3LinMom y)) := by
  rw [noncanonicalHamiltonianVec_def]
  conv_lhs => rw [← se3State_angMom_linMom (grad H y)]
  rw [se3PoissonField_mulVec_se3State]; congr 1 <;> (ext i; fin_cases i <;> simp <;> ring)

private lemma differentiableAt_quad_proj (Q : Matrix (Fin 3) (Fin 3) ℝ)
    {proj : (Fin 6 → ℝ) → Fin 3 → ℝ} (hp : ∀ i, Differentiable ℝ (fun z ↦ proj z i))
    (y : Fin 6 → ℝ) :
    DifferentiableAt ℝ (fun z : Fin 6 → ℝ ↦ (1 / 2) * (proj z ⬝ᵥ (Q *ᵥ proj z))) y :=
  (DifferentiableAt.fun_sum (u := Finset.univ)
    (A := fun i (z : Fin 6 → ℝ) ↦ proj z i * ∑ j : Fin 3, Q i j * proj z j) fun i _ ↦
    (hp i y).fun_mul (DifferentiableAt.fun_sum fun j _ ↦
      (hp j y).const_mul (Q i j))).const_mul (1 / 2)

private lemma grad_quad_proj {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ = Q)
    {proj : (Fin 6 → ℝ) → Fin 3 → ℝ} (hp : ∀ i, Differentiable ℝ (fun z ↦ proj z i))
    (y : Fin 6 → ℝ) (k : Fin 6) :
    partialDeriv k (fun z : Fin 6 → ℝ ↦ (1 / 2) * (proj z ⬝ᵥ (Q *ᵥ proj z))) y =
      ∑ i : Fin 3, partialDeriv k (fun z ↦ proj z i) y * (Q *ᵥ proj y) i := by
  have hsym : ∀ i j, Q j i = Q i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hQ i) j
  have hd_inner : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : Fin 6 → ℝ ↦ (Q *ᵥ proj z) i) y :=
    fun i ↦ DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun j (z : Fin 6 → ℝ) ↦ Q i j * proj z j) fun j _ ↦ (hp j y).const_mul (Q i j)
  rw [partialDeriv_const_mul, show (fun z : Fin 6 → ℝ ↦ proj z ⬝ᵥ (Q *ᵥ proj z)) =
      fun z ↦ ∑ i : Fin 3, proj z i * (Q *ᵥ proj z) i from rfl,
    partialDeriv_finset_sum Finset.univ (f := fun i z ↦ proj z i * (Q *ᵥ proj z) i) k
      (fun i _ ↦ (hp i y).fun_mul (hd_inner i))]
  rw [show (∑ i : Fin 3, partialDeriv k (fun z : Fin 6 → ℝ ↦ proj z i * (Q *ᵥ proj z) i) y) =
      ∑ i : Fin 3, (partialDeriv k (fun z ↦ proj z i) y * (Q *ᵥ proj y) i +
        proj y i * ∑ j : Fin 3, Q i j * partialDeriv k (fun z ↦ proj z j) y) from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [partialDeriv_mul k (hp i y) (hd_inner i),
        show (fun z : Fin 6 → ℝ ↦ (Q *ᵥ proj z) i) = fun z ↦ ∑ j : Fin 3, Q i j * proj z j from rfl,
        partialDeriv_finset_sum Finset.univ (f := fun j z ↦ Q i j * proj z j) k
          (fun j _ ↦ (hp j y).const_mul (Q i j))]
      simp only [partialDeriv_const_mul]]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hsym 0 1, hsym 0 2, hsym 1 2]; ring

/-- Differentiability of `kirchhoffHamiltonian Iinv Minv`. -/
theorem differentiable_kirchhoffHamiltonian (Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ) :
    Differentiable ℝ (kirchhoffHamiltonian Iinv Minv) := fun y ↦
  (differentiableAt_quad_proj Iinv (proj := se3AngMom) (fun _ ↦ differentiable_apply _) y).fun_add
    (differentiableAt_quad_proj Minv (proj := se3LinMom) (fun _ ↦ differentiable_apply _) y)

/-- Gradient of `kirchhoffHamiltonian Iinv Minv` for symmetric `Iinv, Minv`:
`∇H(y) = (I⁻¹ Π, M⁻¹ p)`. -/
theorem grad_kirchhoffHamiltonian {Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hI : Iinvᵀ = Iinv) (hM : Minvᵀ = Minv) (y : Fin 6 → ℝ) :
    grad (kirchhoffHamiltonian Iinv Minv) y =
      se3State (Iinv *ᵥ se3AngMom y) (Minv *ᵥ se3LinMom y) := by
  ext k; rw [grad_apply, funext (kirchhoffHamiltonian_def Iinv Minv),
    partialDeriv_add k
      (differentiableAt_quad_proj Iinv (proj := se3AngMom) (fun _ ↦ differentiable_apply _) y)
      (differentiableAt_quad_proj Minv (proj := se3LinMom) (fun _ ↦ differentiable_apply _) y),
    grad_quad_proj (proj := se3AngMom) hI (fun _ ↦ differentiable_apply _) y k,
    grad_quad_proj (proj := se3LinMom) hM (fun _ ↦ differentiable_apply _) y k]
  simp only [se3AngMom_apply, se3LinMom_apply, partialDeriv_coord_ite]
  fin_cases k <;> simp [Fin.sum_univ_three, se3State]

/-- Kirchhoff underwater-vehicle ODEs specialized to `kirchhoffHamiltonian Iinv Minv` with
symmetric `Iinv, Minv`: `Π' = -((I⁻¹ Π) ⨯₃ Π) - ((M⁻¹ p) ⨯₃ p)` and `p' = -((I⁻¹ Π) ⨯₃ p)`. -/
theorem noncanonicalHamiltonianVec_kirchhoffHamiltonian {Iinv Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hI : Iinvᵀ = Iinv) (hM : Minvᵀ = Minv) (y : Fin 6 → ℝ) :
    noncanonicalHamiltonianVec se3PoissonField (kirchhoffHamiltonian Iinv Minv) y =
      se3State (-((Iinv *ᵥ se3AngMom y) ⨯₃ se3AngMom y) - (Minv *ᵥ se3LinMom y) ⨯₃ se3LinMom y)
        (-((Iinv *ᵥ se3AngMom y) ⨯₃ se3LinMom y)) := by
  rw [noncanonicalHamiltonianVec_se3PoissonField, grad_kirchhoffHamiltonian hI hM,
    se3AngMom_se3State, se3LinMom_se3State]

/-- First `𝔰𝔢(3)*` Casimir invariant `C₁(Π, p) = ‖p‖² = p ⬝ᵥ p`. -/
def se3CasimirNormSq (y : Fin 6 → ℝ) : ℝ := se3LinMom y ⬝ᵥ se3LinMom y
theorem se3CasimirNormSq_def (y : Fin 6 → ℝ) : se3CasimirNormSq y = se3LinMom y ⬝ᵥ se3LinMom y :=
  by rfl
@[simp, grind =] theorem se3CasimirNormSq_se3State (m p : Fin 3 → ℝ) :
    se3CasimirNormSq (se3State m p) = p ⬝ᵥ p := by simp [se3CasimirNormSq]

/-- Second `𝔰𝔢(3)*` Casimir invariant (helicity) `C₂(Π, p) = Π ⬝ᵥ p`. -/
def se3CasimirHelicity (y : Fin 6 → ℝ) : ℝ := se3AngMom y ⬝ᵥ se3LinMom y
theorem se3CasimirHelicity_def (y : Fin 6 → ℝ) :
    se3CasimirHelicity y = se3AngMom y ⬝ᵥ se3LinMom y := by rfl
@[simp, grind =] theorem se3CasimirHelicity_se3State (m p : Fin 3 → ℝ) :
    se3CasimirHelicity (se3State m p) = m ⬝ᵥ p := by simp [se3CasimirHelicity]

/-- `se3CasimirNormSq` (`C₁ = ‖p‖²`) is a Casimir invariant of `se3PoissonField`. -/
theorem isCasimirInvariant_se3CasimirNormSq :
    IsCasimirInvariant se3PoissonField se3CasimirNormSq := by
  refine isSkewSymmetricOperatorField_se3PoissonField.isCasimirInvariant_of_grad_isKernelField
    fun y ↦ ?_
  have hgrad : grad se3CasimirNormSq y = se3State 0 ((2 : ℝ) • se3LinMom y) := by
    ext k; rw [grad_apply, show se3CasimirNormSq = fun z : Fin 6 → ℝ ↦
        (2 : ℝ) * ((1 / 2) * (se3LinMom z ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ se3LinMom z))) from
      funext fun z ↦ by rw [Matrix.one_mulVec, se3CasimirNormSq_def]; ring,
      partialDeriv_const_mul,
      grad_quad_proj (proj := se3LinMom) Matrix.transpose_one (fun _ ↦ differentiable_apply _) y k]
    simp only [se3LinMom_apply, partialDeriv_coord_ite, Matrix.one_mulVec]
    fin_cases k <;> simp [Fin.sum_univ_three, se3State]
  rw [hgrad, se3PoissonField_mulVec_se3State]
  simp only [map_zero, map_smul, cross_self, smul_zero, add_zero]; ext k; fin_cases k <;> rfl

/-- `se3CasimirHelicity` (`C₂ = Π ⬝ᵥ p`) is a Casimir invariant of `se3PoissonField`. -/
theorem isCasimirInvariant_se3CasimirHelicity :
    IsCasimirInvariant se3PoissonField se3CasimirHelicity := by
  refine isSkewSymmetricOperatorField_se3PoissonField.isCasimirInvariant_of_grad_isKernelField
    fun y ↦ ?_
  have hgrad : grad se3CasimirHelicity y = se3State (se3LinMom y) (se3AngMom y) := by
    ext k; rw [grad_apply, show se3CasimirHelicity = fun z : Fin 6 → ℝ ↦
        ∑ i : Fin 3, se3AngMom z i * se3LinMom z i from rfl,
      partialDeriv_finset_sum Finset.univ (f := fun i z ↦ se3AngMom z i * se3LinMom z i) k
        (fun i _ ↦ (differentiableAt_apply _ y).fun_mul (differentiableAt_apply _ y))]
    have hterm : ∀ i : Fin 3,
        partialDeriv k (fun z : Fin 6 → ℝ ↦ se3AngMom z i * se3LinMom z i) y =
          (if k = Fin.castAdd 3 i then 1 else 0) * se3LinMom y i +
            se3AngMom y i * (if k = i.addNat 3 then 1 else 0) := fun i ↦ by
      rw [partialDeriv_mul (f := fun z : Fin 6 → ℝ ↦ se3AngMom z i)
          (g := fun z : Fin 6 → ℝ ↦ se3LinMom z i) k (differentiableAt_apply _ y)
          (differentiableAt_apply _ y),
        show (fun z : Fin 6 → ℝ ↦ se3AngMom z i) = fun z ↦ z (Fin.castAdd 3 i) from rfl,
        show (fun z : Fin 6 → ℝ ↦ se3LinMom z i) = fun z ↦ z (i.addNat 3) from rfl,
        partialDeriv_coord_ite, partialDeriv_coord_ite]
    simp only [hterm]; fin_cases k <;> simp [Fin.sum_univ_three, se3State, se3AngMom, se3LinMom]
  rw [hgrad, se3PoissonField_mulVec_se3State, cross_self]
  have h0 : se3AngMom y ⨯₃ se3LinMom y + se3LinMom y ⨯₃ se3AngMom y = 0 := by
    ext i; fin_cases i <;> simp <;> ring
  rw [h0]; ext k; fin_cases k <;> rfl

/-- Exact conservation of energy `H`, `C₁ = ‖p‖²`, and `C₂ = Π ⬝ᵥ p` along every trajectory of
`se3PoissonField` (in particular every Kirchhoff underwater-vehicle trajectory). -/
theorem kirchhoff_trajectory_conserves_energy_and_casimirs {H : (Fin 6 → ℝ) → ℝ}
    (hH : Differentiable ℝ H) {γ : ℝ → Fin 6 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (noncanonicalHamiltonianVec se3PoissonField H (γ t)) t) (t : ℝ) :
    H (γ t) = H (γ 0) ∧ se3CasimirNormSq (γ t) = se3CasimirNormSq (γ 0) ∧
      se3CasimirHelicity (γ t) = se3CasimirHelicity (γ 0) := by
  have hC1 : Differentiable ℝ se3CasimirNormSq := fun y ↦ DifferentiableAt.fun_sum
    (u := Finset.univ) (A := fun i (z : Fin 6 → ℝ) ↦ se3LinMom z i * se3LinMom z i)
    fun _ _ ↦ (differentiableAt_apply _ y).fun_mul (differentiableAt_apply _ y)
  have hC2 : Differentiable ℝ se3CasimirHelicity := fun y ↦ DifferentiableAt.fun_sum
    (u := Finset.univ) (A := fun i (z : Fin 6 → ℝ) ↦ se3AngMom z i * se3LinMom z i)
    fun _ _ ↦ (differentiableAt_apply _ y).fun_mul (differentiableAt_apply _ y)
  exact ⟨isSkewSymmetricOperatorField_se3PoissonField.hamiltonian_eq_of_hasDerivAt hH hγ t,
    isCasimirInvariant_se3CasimirNormSq.eq_of_hasDerivAt hC1 hγ t,
    isCasimirInvariant_se3CasimirHelicity.eq_of_hasDerivAt hC2 hγ t⟩

/-! ### 2. LPNets Linear Test Flows & `SE(3)` Coadjoint Poisson Bridge -/

/-- Linear rotational test Hamiltonian `H₁(Π, p) = A ⬝ᵥ Π` on `𝔰𝔢(3)*`. -/
def se3LinRotHam (A : Fin 3 → ℝ) (y : Fin 6 → ℝ) : ℝ := A ⬝ᵥ se3AngMom y
@[simp] theorem se3LinRotHam_apply (A : Fin 3 → ℝ) (y : Fin 6 → ℝ) :
    se3LinRotHam A y = A ⬝ᵥ se3AngMom y := by rfl

/-- Linear translational (shear) test Hamiltonian `H₂(Π, p) = b ⬝ᵥ p` on `𝔰𝔢(3)*`. -/
def se3LinShearHam (b : Fin 3 → ℝ) (y : Fin 6 → ℝ) : ℝ := b ⬝ᵥ se3LinMom y
@[simp] theorem se3LinShearHam_apply (b : Fin 3 → ℝ) (y : Fin 6 → ℝ) :
    se3LinShearHam b y = b ⬝ᵥ se3LinMom y := by rfl

/-- Exact Hamiltonian vector field and simultaneous `SO(3)` rotation flow of `H₁ = A ⬝ᵥ Π`:
`Π' = -(A ⨯₃ Π)`, `p' = -(A ⨯₃ p)`, solved by
`t ↦ se3State (exp((-t) • A^) *ᵥ m) (exp((-t) • A^) *ᵥ p)`. -/
theorem se3RotFlow_solves_linRotHam (A m p : Fin 3 → ℝ) :
    (∀ y : Fin 6 → ℝ, noncanonicalHamiltonianVec se3PoissonField (se3LinRotHam A) y =
        se3State (-(A ⨯₃ se3AngMom y)) (-(A ⨯₃ se3LinMom y))) ∧
      (∀ t : ℝ, NormedSpace.exp ((-t) • crossProductMatrix ℝ A) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ se3State (NormedSpace.exp ((-s) • crossProductMatrix ℝ A) *ᵥ m)
          (NormedSpace.exp ((-s) • crossProductMatrix ℝ A) *ᵥ p))
        (noncanonicalHamiltonianVec se3PoissonField (se3LinRotHam A)
          (se3State (NormedSpace.exp ((-t) • crossProductMatrix ℝ A) *ᵥ m)
            (NormedSpace.exp ((-t) • crossProductMatrix ℝ A) *ᵥ p))) t := by
  have hvec : ∀ y : Fin 6 → ℝ, noncanonicalHamiltonianVec se3PoissonField (se3LinRotHam A) y =
      se3State (-(A ⨯₃ se3AngMom y)) (-(A ⨯₃ se3LinMom y)) := fun y ↦ by
    have hg : grad (se3LinRotHam A) y = se3State A 0 := by
      ext k; rw [grad_apply, show se3LinRotHam A = fun z : Fin 6 → ℝ ↦
          ∑ i : Fin 3, A i * se3AngMom z i from rfl,
        partialDeriv_finset_sum Finset.univ (f := fun i z ↦ A i * se3AngMom z i) k
          fun i _ ↦ (differentiableAt_apply _ y).const_mul (A i)]
      simp only [partialDeriv_const_mul, se3AngMom_apply, partialDeriv_coord_ite]
      fin_cases k <;> simp [Fin.sum_univ_three, se3State]
    rw [noncanonicalHamiltonianVec_se3PoissonField, hg]; simp
  refine ⟨hvec, fun t ↦ exp_crossProductMatrix_mem_specialOrthogonalGroup (-t) A, fun t ↦ ?_⟩
  rw [hvec, se3AngMom_se3State, se3LinMom_se3State]
  have hrot : ∀ v : Fin 3 → ℝ, HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • crossProductMatrix ℝ A) *ᵥ v)
      (-(A ⨯₃ (NormedSpace.exp ((-t) • crossProductMatrix ℝ A) *ᵥ v))) t := fun v ↦ by
    have hsmul : ∀ s : ℝ, s • crossProductMatrix ℝ (-A) = (-s) • crossProductMatrix ℝ A :=
      fun s ↦ by rw [map_neg, smul_neg, neg_smul]
    rw [show (fun s : ℝ ↦ NormedSpace.exp ((-s) • crossProductMatrix ℝ A) *ᵥ v) =
      fun s ↦ NormedSpace.exp (s • crossProductMatrix ℝ (-A)) *ᵥ v from
        funext fun s ↦ by rw [hsmul]]
    exact (hasDerivAt_exp_smul_crossProductMatrix_mulVec (-A) v t).congr_deriv
      (by rw [hsmul, map_neg, LinearMap.neg_apply])
  rw [hasDerivAt_pi]; intro k
  fin_cases k <;> first | exact hasDerivAt_pi.mp (hrot m) _ | exact hasDerivAt_pi.mp (hrot p) _

/-- Exact Hamiltonian vector field and shear flow of `H₂ = b ⬝ᵥ p`:
`Π' = -(b ⨯₃ p)`, `p' = 0`, solved by `t ↦ se3State (m - (t • b) ⨯₃ p) p`. -/
theorem se3ShearFlow_solves_linShearHam (b m p : Fin 3 → ℝ) :
    (∀ y : Fin 6 → ℝ, noncanonicalHamiltonianVec se3PoissonField (se3LinShearHam b) y =
        se3State (-(b ⨯₃ se3LinMom y)) 0) ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ se3State (m - (s • b) ⨯₃ p) p)
        (noncanonicalHamiltonianVec se3PoissonField (se3LinShearHam b)
          (se3State (m - (t • b) ⨯₃ p) p)) t := by
  have hvec : ∀ y : Fin 6 → ℝ, noncanonicalHamiltonianVec se3PoissonField (se3LinShearHam b) y =
      se3State (-(b ⨯₃ se3LinMom y)) 0 := fun y ↦ by
    have hg : grad (se3LinShearHam b) y = se3State 0 b := by
      ext k; rw [grad_apply, show se3LinShearHam b = fun z : Fin 6 → ℝ ↦
          ∑ i : Fin 3, b i * se3LinMom z i from rfl,
        partialDeriv_finset_sum Finset.univ (f := fun i z ↦ b i * se3LinMom z i) k
          fun i _ ↦ (differentiableAt_apply _ y).const_mul (b i)]
      simp only [partialDeriv_const_mul, se3LinMom_apply, partialDeriv_coord_ite]
      fin_cases k <;> simp [Fin.sum_univ_three, se3State]
    rw [noncanonicalHamiltonianVec_se3PoissonField, hg]; simp
  refine ⟨hvec, fun t ↦ ?_⟩
  rw [hvec, se3LinMom_se3State, hasDerivAt_pi]; intro k
  have hd : ∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ m i - ((s • b) ⨯₃ p) i) (-(b ⨯₃ p) i) t :=
    fun i ↦ by
      rw [show (fun s : ℝ ↦ m i - ((s • b) ⨯₃ p) i) = fun s ↦ m i - s * (b ⨯₃ p) i from
        funext fun s ↦ by simp [map_smul]]
      exact ((hasDerivAt_const t (m i)).fun_sub
        ((hasDerivAt_id t).mul_const ((b ⨯₃ p) i))).congr_deriv (by ring)
  fin_cases k <;> first | exact hd _ | exact hasDerivAt_const t _

/-- Coordinate `SE(3)` coadjoint map `y ↦ Ad*_{g⁻¹}(Π, p)` on `Fin 6 → ℝ`. -/
def se3CoadjointMap (g : SpecialEuclideanThree) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let z := se3RightCoadjoint g⁻¹ (se3AngMom y, se3LinMom y); se3State z.1 z.2

@[simp] theorem se3CoadjointMap_apply (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (y : Fin 6 → ℝ) : se3CoadjointMap ⟨Λ, b⟩ y =
      se3State (Λ.1 *ᵥ se3AngMom y + b ⨯₃ (Λ.1 *ᵥ se3LinMom y)) (Λ.1 *ᵥ se3LinMom y) := by
  simp [se3CoadjointMap]

/-- Simultaneous rotation `⟨Λ, 0⟩` and shear `⟨1, -b⟩` specializations of `se3CoadjointMap`. -/
theorem se3CoadjointMap_rot_and_shear (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b m p : Fin 3 → ℝ) :
    se3CoadjointMap ⟨Λ, 0⟩ (se3State m p) = se3State (Λ.1 *ᵥ m) (Λ.1 *ᵥ p) ∧
      se3CoadjointMap ⟨1, -b⟩ (se3State m p) = se3State (m - b ⨯₃ p) p := by
  refine ⟨by simp, ?_⟩
  rw [se3CoadjointMap_apply, se3AngMom_se3State, se3LinMom_se3State]
  change se3State ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m + (-b) ⨯₃
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ p)) ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ p) = _
  rw [Matrix.one_mulVec, Matrix.one_mulVec, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg]

private def se3CoadjointMatrix (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then Λ.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else (crossProductMatrix ℝ b * Λ.1) ⟨i.1, hi⟩ ⟨j.1 - 3, by omega⟩
    else if _ : j.1 < 3 then 0 else Λ.1 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩

private lemma se3CoadjointMap_eq_mulVec (Λ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (y : Fin 6 → ℝ) :
    se3CoadjointMap ⟨Λ, b⟩ y = (se3CoadjointMatrix Λ b).mulVec y := by
  rw [se3CoadjointMap_apply, ← crossProductMatrix_mulVec b (Λ.1 *ᵥ se3LinMom y),
    Matrix.mulVec_mulVec]
  ext k; fin_cases k <;> simp [se3CoadjointMatrix, se3State, se3AngMom, se3LinMom, Matrix.mulVec,
    dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

/-- For every `g : SpecialEuclideanThree`, `se3CoadjointMap g` is an exact coordinate Poisson map
for `se3PoissonField`. -/
theorem isPoissonMap_se3CoadjointMap (g : SpecialEuclideanThree) :
    IsPoissonMap se3PoissonField se3PoissonField (se3CoadjointMap g) := by
  obtain ⟨Λ, b⟩ := g
  have hd : Differentiable ℝ (se3CoadjointMap ⟨Λ, b⟩) := fun y ↦ by
    rw [funext (se3CoadjointMap_eq_mulVec Λ b)]
    exact differentiableAt_pi.mpr fun i ↦ DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun j (z : Fin 6 → ℝ) ↦ se3CoadjointMatrix Λ b i j * z j)
      fun j _ ↦ (differentiableAt_apply j y).const_mul _
  have hJ : ∀ y : Fin 6 → ℝ, coordJacobianMatrix (se3CoadjointMap ⟨Λ, b⟩) y =
      se3CoadjointMatrix Λ b := fun y ↦ by
    ext i j; rw [coordJacobianMatrix_apply, show (fun z ↦ se3CoadjointMap ⟨Λ, b⟩ z i) =
        fun z ↦ ∑ k : Fin 6, se3CoadjointMatrix Λ b i k * z k from
          funext fun z ↦ by rw [se3CoadjointMap_eq_mulVec]; rfl,
      partialDeriv_finset_sum Finset.univ (f := fun k z ↦ se3CoadjointMatrix Λ b i k * z k) j
        fun k _ ↦ (differentiableAt_apply k y).const_mul (se3CoadjointMatrix Λ b i k)]
    simp only [partialDeriv_const_mul, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine (isPoissonMap_iff_coordJacobianMatrix hd).mpr fun y ↦ ?_
  rw [hJ y]; refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  conv_lhs => rw [← se3State_angMom_linMom w]
  conv_rhs => rw [← se3State_angMom_linMom w]
  have hMt : ∀ u v : Fin 3 → ℝ, (se3CoadjointMatrix Λ b)ᵀ *ᵥ se3State u v =
      se3State (Λ.1ᵀ *ᵥ u) (Λ.1ᵀ *ᵥ (v - b ⨯₃ u)) := fun u v ↦ by
    ext k; fin_cases k <;> simp [se3CoadjointMatrix, se3State, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Fin.sum_univ_three, Matrix.mul_apply, crossProductMatrix_apply] <;> ring
  have hM : ∀ u v : Fin 3 → ℝ, (se3CoadjointMatrix Λ b) *ᵥ se3State u v =
      se3State (Λ.1 *ᵥ u + b ⨯₃ (Λ.1 *ᵥ v)) (Λ.1 *ᵥ v) := fun u v ↦ by
    rw [← se3CoadjointMap_eq_mulVec, se3CoadjointMap_apply, se3AngMom_se3State, se3LinMom_se3State]
  have hRRt : Λ.1 * Λ.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp Λ.2.1
  have hrot_cross : ∀ x z : Fin 3 → ℝ, Λ.1 *ᵥ (x ⨯₃ (Λ.1ᵀ *ᵥ z)) = (Λ.1 *ᵥ x) ⨯₃ z := fun x z ↦ by
    rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Λ.2 x (Λ.1ᵀ *ᵥ z),
      Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  simp only [Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hMt, se3PoissonField_mulVec_se3State, hM, se3CoadjointMap_apply,
    se3PoissonField_mulVec_se3State, se3AngMom_se3State, se3LinMom_se3State,
    Matrix.mulVec_add, hrot_cross, hrot_cross, hrot_cross]
  congr 1; ext i; fin_cases i <;> simp <;> ring

/-- For every `g : SpecialEuclideanThree`, `se3CoadjointMap g` preserves both `se3CasimirNormSq`
and `se3CasimirHelicity` identically. -/
theorem se3CoadjointMap_preserves_casimirs (g : SpecialEuclideanThree) (y : Fin 6 → ℝ) :
    se3CasimirNormSq (se3CoadjointMap g y) = se3CasimirNormSq y ∧
      se3CasimirHelicity (se3CoadjointMap g y) = se3CasimirHelicity y := by
  obtain ⟨Λ, b⟩ := g
  have horth : ∀ u v : Fin 3 → ℝ, (Λ.1 *ᵥ u) ⬝ᵥ (Λ.1 *ᵥ v) = u ⬝ᵥ v := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp Λ.2.1, Matrix.one_mulVec]
  rw [se3CoadjointMap_apply, se3CasimirNormSq_se3State, se3CasimirHelicity_se3State,
    add_dotProduct, horth, horth, dotProduct_comm _ (Λ.1 *ᵥ se3LinMom y), dot_cross_self, add_zero]
  exact ⟨rfl, rfl⟩

/-! ### 3. Moving Frames, Source Discrepancies, and Repaired 4-Parameter Reconstruction -/

/-- Euclidean norm `‖v‖ = √(v ⬝ᵥ v)` on `Fin 3 → ℝ`. -/
def vecNorm3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)
theorem vecNorm3_def (v : Fin 3 → ℝ) : vecNorm3 v = Real.sqrt (v ⬝ᵥ v) := by rfl

private lemma sq_vecNorm3 (v : Fin 3 → ℝ) : vecNorm3 v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Matrix.dotProduct_self_nonneg v)

private lemma vecNorm3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < vecNorm3 v :=
  Real.sqrt_pos.mpr ((Matrix.dotProduct_self_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hv))

private lemma unit_dotProduct_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((vecNorm3 v)⁻¹ • v) ⬝ᵥ ((vecNorm3 v)⁻¹ • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v :=
    (Matrix.dotProduct_self_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hv)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show (vecNorm3 v)⁻¹ * ((vecNorm3 v)⁻¹ * (v ⬝ᵥ v)) = (vecNorm3 v ^ 2)⁻¹ * (v ⬝ᵥ v) by ring,
    sq_vecNorm3, inv_mul_cancel₀ hpos.ne']

/-- Cross-product axis vector `(1 / (h ‖p₀‖ ‖pf‖)) • (p₀ ⨯₃ pf)`. -/
def se3DataAxis (h : ℝ) (p₀ pf : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / (h * vecNorm3 p₀ * vecNorm3 pf)) • (p₀ ⨯₃ pf)
theorem se3DataAxis_def (h : ℝ) (p₀ pf : Fin 3 → ℝ) :
    se3DataAxis h p₀ pf = (1 / (h * vecNorm3 p₀ * vecNorm3 pf)) • (p₀ ⨯₃ pf) := by rfl

/-- First moving-frame vector `ξ₁(p₀) = ‖p₀ ⨯₃ e₁‖⁻¹ • (p₀ ⨯₃ e₁)` normal to `p₀`. -/
def se3Xi1 (p₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (vecNorm3 (p₀ ⨯₃ ![1, 0, 0]))⁻¹ • (p₀ ⨯₃ ![1, 0, 0])

/-- Printed second moving-frame formula `‖p₀ ⨯₃ e₁‖⁻¹ • (pf ⨯₃ ξ₁)`. -/
def se3Xi2Printed (p₀ pf xi1 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (vecNorm3 (p₀ ⨯₃ ![1, 0, 0]))⁻¹ • (pf ⨯₃ xi1)

/-- Repaired second moving-frame vector `ξ₂(p₀) = ‖p₀‖⁻¹ • (p₀ ⨯₃ ξ₁(p₀))`. -/
def se3Xi2 (p₀ : Fin 3 → ℝ) : Fin 3 → ℝ := (vecNorm3 p₀)⁻¹ • (p₀ ⨯₃ se3Xi1 p₀)

/-- Concrete counterexample showing `se3Xi2Printed` fails orthogonality to `p₀`: for
`p₀ = ![0, 1, 0]` and `pf = ![1, 0, 0]`, `se3Xi2Printed p₀ pf (se3Xi1 p₀)` equals `p₀` and has
dot product `1 ≠ 0` with `p₀`. -/
theorem se3Xi2Printed_not_orth_counterexample :
    let p₀ : Fin 3 → ℝ := ![0, 1, 0]
    let pf : Fin 3 → ℝ := ![1, 0, 0]
    p₀ ⨯₃ ![1, 0, 0] ≠ 0 ∧ p₀ ⨯₃ pf ≠ 0 ∧ p₀ ⬝ᵥ p₀ = pf ⬝ᵥ pf ∧
      se3Xi2Printed p₀ pf (se3Xi1 p₀) = p₀ ∧ se3Xi2Printed p₀ pf (se3Xi1 p₀) ⬝ᵥ p₀ = 1 := by
  intro p₀ pf
  have hc1 : p₀ ⨯₃ (![1, 0, 0] : Fin 3 → ℝ) = ![0, 0, -1] := by ext i; fin_cases i <;> simp [p₀]
  have hn1 : vecNorm3 (p₀ ⨯₃ (![1, 0, 0] : Fin 3 → ℝ)) = 1 := by
    rw [hc1, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have hxi2 : se3Xi2Printed p₀ pf (se3Xi1 p₀) = p₀ := by
    rw [se3Xi2Printed, se3Xi1, hn1, inv_one, one_smul, one_smul, hc1]
    ext i; fin_cases i <;> simp [pf, p₀]
  refine ⟨?_, ?_, by simp [p₀, pf, dotProduct, Fin.sum_univ_three], hxi2,
    by rw [hxi2]; simp [p₀, dotProduct, Fin.sum_univ_three]⟩
  · rw [hc1]; intro h; have h2 := congrFun h 2; norm_num at h2
  · rw [show p₀ ⨯₃ pf = ![0, 0, -1] from hc1]; intro h; have h2 := congrFun h 2; norm_num at h2

/-- Concrete counterexample showing normalization by `‖p₀ ⨯₃ e₁‖` instead of `‖p₀‖` fails unit
length: for `p₀ = ![1, 1, 0]`, `se3Xi2Printed p₀ p₀ (se3Xi1 p₀)` has squared norm `2 ≠ 1`. -/
theorem se3Xi2Printed_not_unit_counterexample :
    let p₀ : Fin 3 → ℝ := ![1, 1, 0]
    p₀ ⨯₃ ![1, 0, 0] ≠ 0 ∧
      se3Xi2Printed p₀ p₀ (se3Xi1 p₀) ⬝ᵥ se3Xi2Printed p₀ p₀ (se3Xi1 p₀) = 2 := by
  intro p₀
  have hc : p₀ ⨯₃ (![1, 0, 0] : Fin 3 → ℝ) = ![0, 0, -1] := by ext i; fin_cases i <;> simp [p₀]
  have hn : vecNorm3 (p₀ ⨯₃ (![1, 0, 0] : Fin 3 → ℝ)) = 1 := by
    rw [hc, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have hxi2 : se3Xi2Printed p₀ p₀ (se3Xi1 p₀) = ![-1, 1, 0] := by
    rw [se3Xi2Printed, se3Xi1, hn, inv_one, one_smul, one_smul, hc]
    ext i; fin_cases i <;> simp [p₀]
  refine ⟨?_, by rw [hxi2]; simp [dotProduct, Fin.sum_univ_three]; norm_num⟩
  rw [hc]; intro h; have h2 := congrFun h 2; norm_num at h2

private lemma orthonormal_plane_basis_reconstruct {u e₁ e₂ A : Fin 3 → ℝ}
    (hu : 0 < u ⬝ᵥ u) (he₁ : e₁ ⬝ᵥ e₁ = 1) (he₂ : e₂ ⬝ᵥ e₂ = 1) (he₁₂ : e₁ ⬝ᵥ e₂ = 0)
    (hue₁ : e₁ ⬝ᵥ u = 0) (hue₂ : e₂ ⬝ᵥ u = 0) (hAu : A ⬝ᵥ u = 0) :
    A = (A ⬝ᵥ e₁) • e₁ + (A ⬝ᵥ e₂) • e₂ ∧
      ∀ c₁ c₂ : ℝ, A = c₁ • e₁ + c₂ • e₂ → c₁ = A ⬝ᵥ e₁ ∧ c₂ = A ⬝ᵥ e₂ := by
  set F := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame e₁ e₂
  have hFFt : F * Fᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨he₁, he₂, he₁₂⟩).1
  have hexpand : ∀ z : Fin 3 → ℝ, z = (z ⬝ᵥ e₁) • e₁ + (z ⬝ᵥ e₂) • e₂ +
      (z ⬝ᵥ (e₁ ⨯₃ e₂)) • (e₁ ⨯₃ e₂) := fun z ↦ by
    have hFt : Fᵀ *ᵥ z = ![z ⬝ᵥ e₁, z ⬝ᵥ e₂, z ⬝ᵥ (e₁ ⨯₃ e₂)] := by
      ext j; fin_cases j <;> simp [F, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, dotProduct,
        Fin.sum_univ_three, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, mul_comm]
    conv_lhs => rw [← Matrix.one_mulVec z, ← hFFt, ← Matrix.mulVec_mulVec, hFt]
    ext i; simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]; ring
  have hu3 : u = (u ⬝ᵥ (e₁ ⨯₃ e₂)) • (e₁ ⨯₃ e₂) := by
    have h := hexpand u
    rwa [dotProduct_comm u e₁, hue₁, dotProduct_comm u e₂, hue₂, zero_smul, zero_smul, add_zero,
      zero_add] at h
  have huc_ne : u ⬝ᵥ (e₁ ⨯₃ e₂) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hu3; rw [hu3, zero_dotProduct] at hu; exact lt_irrefl 0 hu
  have hAc : A ⬝ᵥ (e₁ ⨯₃ e₂) = 0 := by
    have h := hAu; rw [hu3, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left huc_ne
  refine ⟨by simpa [hAc] using hexpand A, fun c₁ c₂ hAeq ↦ ⟨?_, ?_⟩⟩
  · symm; rw [hAeq, add_dotProduct, smul_dotProduct, smul_dotProduct, he₁, dotProduct_comm e₂ e₁,
      he₁₂]; simp
  · symm; rw [hAeq, add_dotProduct, smul_dotProduct, smul_dotProduct, he₁₂, he₂]; simp

/-- Whenever `p₀ ⨯₃ ![1, 0, 0] ≠ 0`, `se3Xi1 p₀` and `se3Xi2 p₀` are unit-norm, mutually
orthogonal, orthogonal to `p₀`, and reconstruct every vector `A` orthogonal to `p₀` (in particular
`se3DataAxis h p₀ pf`) uniquely via
`A = (A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀`. -/
theorem se3Xi_orthonormal_and_reconstruct {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ⨯₃ ![1, 0, 0] ≠ 0) :
    se3Xi1 p₀ ⬝ᵥ se3Xi1 p₀ = 1 ∧ se3Xi2 p₀ ⬝ᵥ se3Xi2 p₀ = 1 ∧
      se3Xi1 p₀ ⬝ᵥ se3Xi2 p₀ = 0 ∧ se3Xi1 p₀ ⬝ᵥ p₀ = 0 ∧ se3Xi2 p₀ ⬝ᵥ p₀ = 0 ∧
      (∀ A : Fin 3 → ℝ, A ⬝ᵥ p₀ = 0 →
        A = (A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀ ∧
          ∀ a₁ a₂ : ℝ, A = a₁ • se3Xi1 p₀ + a₂ • se3Xi2 p₀ →
            a₁ = A ⬝ᵥ se3Xi1 p₀ ∧ a₂ = A ⬝ᵥ se3Xi2 p₀) ∧
      ∀ (h : ℝ) (pf : Fin 3 → ℝ), se3DataAxis h p₀ pf =
        (se3DataAxis h p₀ pf ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ +
          (se3DataAxis h p₀ pf ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀ := by
  have hp0_ne : p₀ ≠ 0 := fun h0 ↦ hp₀ (by simp [h0])
  have hp0_pos : 0 < p₀ ⬝ᵥ p₀ :=
    (Matrix.dotProduct_self_nonneg p₀).lt_of_ne' (mt dotProduct_self_eq_zero.mp hp0_ne)
  have h1 : se3Xi1 p₀ ⬝ᵥ se3Xi1 p₀ = 1 := unit_dotProduct_self hp₀
  have h1p : se3Xi1 p₀ ⬝ᵥ p₀ = 0 := by
    rw [se3Xi1, smul_dotProduct, dotProduct_comm _ p₀, dot_self_cross, smul_zero]
  have h2 : se3Xi2 p₀ ⬝ᵥ se3Xi2 p₀ = 1 := by
    rw [se3Xi2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_cross,
      h1, dotProduct_comm p₀ (se3Xi1 p₀), h1p,
      show (vecNorm3 p₀)⁻¹ * ((vecNorm3 p₀)⁻¹ * (p₀ ⬝ᵥ p₀ * 1 - 0 * 0)) =
        (vecNorm3 p₀ ^ 2)⁻¹ * (p₀ ⬝ᵥ p₀) by ring, sq_vecNorm3, inv_mul_cancel₀ hp0_pos.ne']
  have h12 : se3Xi1 p₀ ⬝ᵥ se3Xi2 p₀ = 0 := by
    rw [se3Xi2, dotProduct_smul, dot_cross_self, smul_zero]
  have h2p : se3Xi2 p₀ ⬝ᵥ p₀ = 0 := by
    rw [se3Xi2, smul_dotProduct, dotProduct_comm _ p₀, dot_self_cross, smul_zero]
  have hrec := fun A (hAp : A ⬝ᵥ p₀ = 0) ↦
    orthonormal_plane_basis_reconstruct hp0_pos h1 h2 h12 h1p h2p hAp
  refine ⟨h1, h2, h12, h1p, h2p, hrec, fun h pf ↦ (hrec (se3DataAxis h p₀ pf) ?_).1⟩
  rw [se3DataAxis_def, smul_dotProduct, dotProduct_comm _ p₀, dot_self_cross, smul_zero]

/-- First target-plane orthonormal frame vector `E₁(p₀, pf) = ‖p₀ ⨯₃ pf‖⁻¹ • (p₀ ⨯₃ pf)`. -/
def se3FrameE1 (p₀ pf : Fin 3 → ℝ) : Fin 3 → ℝ := (vecNorm3 (p₀ ⨯₃ pf))⁻¹ • (p₀ ⨯₃ pf)

/-- Second target-plane orthonormal frame vector `E₂(p₀, pf) = ‖E₁ ⨯₃ pf‖⁻¹ • (E₁ ⨯₃ pf)`. -/
def se3FrameE2 (p₀ pf : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let e1 := se3FrameE1 p₀ pf; (vecNorm3 (e1 ⨯₃ pf))⁻¹ • (e1 ⨯₃ pf)

/-- Whenever `p₀ ⨯₃ pf ≠ 0`, `se3FrameE1 p₀ pf` and `se3FrameE2 p₀ pf` are unit-norm, mutually
orthogonal, orthogonal to `pf`, satisfy `E₁ ⨯₃ pf = ‖pf‖ • E₂` and `E₂ ⨯₃ pf = -‖pf‖ • E₁`, and
`E₁` equals the unit normalization of `se3DataAxis h p₀ pf` for `0 < h`. -/
theorem se3FrameE_orthonormal {p₀ pf : Fin 3 → ℝ} (hcross : p₀ ⨯₃ pf ≠ 0) :
    se3FrameE1 p₀ pf ⬝ᵥ se3FrameE1 p₀ pf = 1 ∧ se3FrameE2 p₀ pf ⬝ᵥ se3FrameE2 p₀ pf = 1 ∧
      se3FrameE1 p₀ pf ⬝ᵥ se3FrameE2 p₀ pf = 0 ∧ se3FrameE1 p₀ pf ⬝ᵥ pf = 0 ∧
      se3FrameE2 p₀ pf ⬝ᵥ pf = 0 ∧
      se3FrameE1 p₀ pf ⨯₃ pf = vecNorm3 pf • se3FrameE2 p₀ pf ∧
      se3FrameE2 p₀ pf ⨯₃ pf = -(vecNorm3 pf • se3FrameE1 p₀ pf) ∧
      ∀ {h : ℝ}, 0 < h →
        (vecNorm3 (se3DataAxis h p₀ pf))⁻¹ • se3DataAxis h p₀ pf = se3FrameE1 p₀ pf := by
  have hp0_ne : p₀ ≠ 0 := fun h0 ↦ hcross (by simp [h0])
  have hpf_ne : pf ≠ 0 := fun h0 ↦ hcross (by simp [h0])
  have hpf_pos : 0 < vecNorm3 pf := vecNorm3_pos_of_ne_zero hpf_ne
  have he1 : se3FrameE1 p₀ pf ⬝ᵥ se3FrameE1 p₀ pf = 1 := unit_dotProduct_self hcross
  have he1_pf : se3FrameE1 p₀ pf ⬝ᵥ pf = 0 := by
    rw [se3FrameE1, smul_dotProduct, dotProduct_comm _ pf, dot_cross_self, smul_zero]
  have hnorm_e1pf : vecNorm3 (se3FrameE1 p₀ pf ⨯₃ pf) = vecNorm3 pf := by
    rw [vecNorm3_def, cross_dot_cross, he1, he1_pf]; simp [vecNorm3_def]
  have he1pf_ne : se3FrameE1 p₀ pf ⨯₃ pf ≠ 0 := fun h0 ↦ by
    have hn : vecNorm3 (se3FrameE1 p₀ pf ⨯₃ pf) = 0 := by
      rw [h0, vecNorm3_def, zero_dotProduct, Real.sqrt_zero]
    linarith [hnorm_e1pf]
  have hc1 : se3FrameE1 p₀ pf ⨯₃ pf = vecNorm3 pf • se3FrameE2 p₀ pf := by
    rw [se3FrameE2, hnorm_e1pf, smul_smul, mul_inv_cancel₀ hpf_pos.ne', one_smul]
  have hc2 : se3FrameE2 p₀ pf ⨯₃ pf = -(vecNorm3 pf • se3FrameE1 p₀ pf) := by
    rw [se3FrameE2, hnorm_e1pf, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
      he1_pf, zero_smul, zero_sub, smul_neg, ← sq_vecNorm3, sq, smul_smul,
      inv_mul_cancel_left₀ hpf_pos.ne']
  refine ⟨he1, unit_dotProduct_self he1pf_ne,
    by rw [se3FrameE2, dotProduct_smul, dot_self_cross, smul_zero], he1_pf,
    by rw [se3FrameE2, smul_dotProduct, dotProduct_comm _ pf, dot_cross_self, smul_zero],
    hc1, hc2, fun {h} hh ↦ ?_⟩
  set c := 1 / (h * vecNorm3 p₀ * vecNorm3 pf)
  have hc_pos : 0 < c := one_div_pos.mpr
    (mul_pos (mul_pos hh (vecNorm3_pos_of_ne_zero hp0_ne)) hpf_pos)
  have hnormA : vecNorm3 (se3DataAxis h p₀ pf) = c * vecNorm3 (p₀ ⨯₃ pf) := by
    rw [se3DataAxis_def, vecNorm3_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show c * (c * ((p₀ ⨯₃ pf) ⬝ᵥ (p₀ ⨯₃ pf))) = c ^ 2 * ((p₀ ⨯₃ pf) ⬝ᵥ (p₀ ⨯₃ pf)) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le, ← vecNorm3_def]
  rw [hnormA, se3DataAxis_def, show 1 / (h * vecNorm3 p₀ * vecNorm3 pf) = c from rfl, smul_smul,
    se3FrameE1]; congr 1; field_simp [hc_pos.ne']

/-- Printed shear coefficients `((Πf - Π₀) ⬝ᵥ E₁, (Πf - Π₀) ⬝ᵥ E₂)`. -/
def se3TildeBPrinted (m₀ mf e₁ e₂ : Fin 3 → ℝ) : ℝ × ℝ := ((mf - m₀) ⬝ᵥ e₁, (mf - m₀) ⬝ᵥ e₂)

/-- Repaired shear coefficients `((Π* - Πf) ⬝ᵥ E₁, (Π* - Πf) ⬝ᵥ E₂)` in the `(E₁, E₂)` plane. -/
def se3TildeB (mStar mf e₁ e₂ : Fin 3 → ℝ) : ℝ × ℝ := ((mStar - mf) ⬝ᵥ e₁, (mStar - mf) ⬝ᵥ e₂)

/-- Coadjoint shear vector `b = ‖pf‖⁻¹ • (b₂ E₁ - b₁ E₂)` normal to `pf`. -/
def se3ShearVec (pf e₁ e₂ : Fin 3 → ℝ) (b₁ b₂ : ℝ) : Fin 3 → ℝ :=
  (vecNorm3 pf)⁻¹ • (b₂ • e₁ - b₁ • e₂)

/-- Concrete counterexample showing `se3TildeBPrinted` fails under pure `90°` simultaneous
rotation about `e₃`: for `p₀ = ![1, 0, 0]`, `pf = ![0, 1, 0]`, `Π₀ = ![1, 0, 0]`,
`Πf = ![0, 1, 0]`, and `Π* = ![0, 1, 0]`, `Π* - b̃₁ E₁ - b̃₂ E₂ = ![1, 1, 0] ≠ Πf`. -/
theorem se3TildeBPrinted_counterexample :
    let p₀ : Fin 3 → ℝ := ![1, 0, 0]
    let pf : Fin 3 → ℝ := ![0, 1, 0]
    let m₀ : Fin 3 → ℝ := ![1, 0, 0]
    let mf : Fin 3 → ℝ := ![0, 1, 0]
    let mStar : Fin 3 → ℝ := ![0, 1, 0]
    let e₁ := se3FrameE1 p₀ pf; let e₂ := se3FrameE2 p₀ pf
    let tb := se3TildeBPrinted m₀ mf e₁ e₂
    p₀ ⨯₃ pf ≠ 0 ∧ p₀ ⬝ᵥ p₀ = pf ⬝ᵥ pf ∧ m₀ ⬝ᵥ p₀ = mf ⬝ᵥ pf ∧
      mStar - tb.1 • e₁ - tb.2 • e₂ = ![1, 1, 0] ∧ mStar - tb.1 • e₁ - tb.2 • e₂ ≠ mf := by
  intro p₀ pf m₀ mf mStar e₁ e₂ tb
  have hc : p₀ ⨯₃ pf = ![0, 0, 1] := by ext i; fin_cases i <;> simp [p₀, pf]
  have hn1 : vecNorm3 (p₀ ⨯₃ pf) = 1 := by
    rw [hc, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have he1 : e₁ = ![0, 0, 1] := by
    change se3FrameE1 p₀ pf = _; rw [se3FrameE1, hn1, inv_one, one_smul, hc]
  have hc2 : e₁ ⨯₃ pf = ![-1, 0, 0] := by rw [he1]; ext i; fin_cases i <;> simp [pf]
  have hn2 : vecNorm3 (e₁ ⨯₃ pf) = 1 := by
    rw [hc2, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have he2 : e₂ = ![-1, 0, 0] := by
    change (vecNorm3 (e₁ ⨯₃ pf))⁻¹ • (e₁ ⨯₃ pf) = _; rw [hn2, inv_one, one_smul, hc2]
  have htb : tb = (0, 1) := by
    change ((mf - m₀) ⬝ᵥ e₁, (mf - m₀) ⬝ᵥ e₂) = _
    rw [he1, he2]; ext <;> simp [m₀, mf, dotProduct, Fin.sum_univ_three]
  have hout : mStar - tb.1 • e₁ - tb.2 • e₂ = ![1, 1, 0] := by
    rw [htb, he1, he2]; ext i; fin_cases i <;> simp [mStar]
  refine ⟨?_, by simp [p₀, pf, dotProduct, Fin.sum_univ_three],
    by simp [m₀, mf, p₀, pf, dotProduct, Fin.sum_univ_three], hout, ?_⟩
  · rw [hc]; intro h; have h2 := congrFun h 2; norm_num at h2
  · rw [hout]; intro h; have h0 := congrFun h 0; simp [mf] at h0

/-- Whenever `p₀ ⨯₃ pf ≠ 0`, `se3ShearVec` is orthogonal to `pf`, realizes the angular-momentum
update `Π* - b₁ E₁ - b₂ E₂` as the exact `SE(3)` coadjoint shear `Π* - b ⨯₃ pf`, and for
`(b₁, b₂) = se3TildeB Π* Πf E₁ E₂` with `Π* ⬝ᵥ pf = Πf ⬝ᵥ pf` recovers `Πf` identically. -/
theorem se3ShearVec_cross_and_exact_update {p₀ pf : Fin 3 → ℝ} (hcross : p₀ ⨯₃ pf ≠ 0)
    (mStar mf : Fin 3 → ℝ) :
    let e₁ := se3FrameE1 p₀ pf; let e₂ := se3FrameE2 p₀ pf
    (∀ b₁ b₂ : ℝ, se3ShearVec pf e₁ e₂ b₁ b₂ ⬝ᵥ pf = 0 ∧
      mStar - se3ShearVec pf e₁ e₂ b₁ b₂ ⨯₃ pf = mStar - b₁ • e₁ - b₂ • e₂) ∧
      (mStar ⬝ᵥ pf = mf ⬝ᵥ pf →
        let tb := se3TildeB mStar mf e₁ e₂; mStar - tb.1 • e₁ - tb.2 • e₂ = mf) := by
  intro e₁ e₂
  have hE := se3FrameE_orthonormal hcross
  have hpf_ne : pf ≠ 0 := fun h0 ↦ hcross (by simp [h0])
  have hpf_pos : 0 < pf ⬝ᵥ pf :=
    (Matrix.dotProduct_self_nonneg pf).lt_of_ne' (mt dotProduct_self_eq_zero.mp hpf_ne)
  have hnpf : 0 < vecNorm3 pf := vecNorm3_pos_of_ne_zero hpf_ne
  refine ⟨fun b₁ b₂ ↦ ⟨?_, ?_⟩, fun hhel ↦ ?_⟩
  · rw [se3ShearVec, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      hE.2.2.2.1, hE.2.2.2.2.1]; simp
  · have hc1 : e₁ ⨯₃ pf = vecNorm3 pf • e₂ := hE.2.2.2.2.2.1
    have hc2 : e₂ ⨯₃ pf = -(vecNorm3 pf • e₁) := hE.2.2.2.2.2.2.1
    rw [se3ShearVec]; ext i
    simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, hc1, hc2,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hnpf.ne']; ring
  · intro tb
    have hdiff_pf : (mStar - mf) ⬝ᵥ pf = 0 := by rw [sub_dotProduct, hhel, sub_self]
    have hrec := (orthonormal_plane_basis_reconstruct hpf_pos hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hdiff_pf).1
    change mStar - ((mStar - mf) ⬝ᵥ e₁) • e₁ - ((mStar - mf) ⬝ᵥ e₂) • e₂ = mf
    ext i; have hi := congrFun hrec i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- Concrete counterexample showing the extra division by `‖p₀‖²` inside `arcsin` yields the
wrong rotation angle on spheres of radius `≠ 1`: for `p₀ = ![2, 0, 0]`, `pf = ![0, 2, 0]`, and
`h = 1`, `vecNorm3 (se3DataAxis 1 p₀ pf) = 1`, so `arcsin(‖A‖ h / ‖p₀‖²) = arcsin(1 / 4) ≠ π / 2`
whereas `arcsin(‖A‖ h) = π / 2`. -/
theorem se3PrintedAngle_counterexample :
    let p₀ : Fin 3 → ℝ := ![2, 0, 0]
    let pf : Fin 3 → ℝ := ![0, 2, 0]
    let A := se3DataAxis 1 p₀ pf
    vecNorm3 A = 1 ∧ Real.arcsin (vecNorm3 A * 1 / (p₀ ⬝ᵥ p₀)) = Real.arcsin (1 / 4) ∧
      Real.arcsin (vecNorm3 A * 1 / (p₀ ⬝ᵥ p₀)) ≠ Real.pi / 2 ∧
      Real.arcsin (vecNorm3 A * 1) = Real.pi / 2 := by
  intro p₀ pf A
  have hp0 : vecNorm3 p₀ = 2 := by
    rw [vecNorm3_def, show p₀ ⬝ᵥ p₀ = (2 : ℝ) ^ 2 by
      simp [p₀, dotProduct, Fin.sum_univ_three]; norm_num, Real.sqrt_sq (by norm_num)]
  have hpf : vecNorm3 pf = 2 := by
    rw [vecNorm3_def, show pf ⬝ᵥ pf = (2 : ℝ) ^ 2 by
      simp [pf, dotProduct, Fin.sum_univ_three]; norm_num, Real.sqrt_sq (by norm_num)]
  have hc : p₀ ⨯₃ pf = ![0, 0, 4] := by ext i; fin_cases i <;> simp [p₀, pf]; norm_num
  have hA : A = ![0, 0, 1] := by
    change se3DataAxis 1 p₀ pf = _; rw [se3DataAxis_def, hp0, hpf, hc]
    ext i; fin_cases i <;> simp; norm_num
  have hnA : vecNorm3 A = 1 := by rw [hA, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have hp0sq : p₀ ⬝ᵥ p₀ = 4 := by simp [p₀, dotProduct, Fin.sum_univ_three]; norm_num
  have hprt : Real.arcsin (vecNorm3 A * 1 / (p₀ ⬝ᵥ p₀)) = Real.arcsin (1 / 4) := by
    rw [hnA, hp0sq, mul_one]
  refine ⟨hnA, hprt, ?_, by rw [hnA, mul_one, Real.arcsin_one]⟩
  rw [hprt]; exact ne_of_lt (Real.arcsin_lt_pi_div_two.mpr (by norm_num))

/-- One evaluation step of the `SE(3)` LPNet given rotation `R ∈ SO(3)` and shear parameters
`(b₁, b₂)`: `pf = R *ᵥ p₀`, `Π* = R *ᵥ Π₀`, `Π_out = Π* - b₁ E₁(p₀, pf) - b₂ E₂(p₀, pf)`. -/
def se3EvalStep (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b₁ b₂ : ℝ) (y₀ : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  let m₀ := se3AngMom y₀; let p₀ := se3LinMom y₀; let pf := R.1 *ᵥ p₀; let mStar := R.1 *ᵥ m₀
  se3State (mStar - b₁ • se3FrameE1 p₀ pf - b₂ • se3FrameE2 p₀ pf) pf

/-- For every rotation `R ∈ SO(3)`, every pair of shear scalars `(b₁, b₂)`, and every initial
state `y₀` (including `p₀ ⨯₃ pf = 0`), `se3EvalStep R b₁ b₂ y₀` conserves both `se3CasimirNormSq`
and `se3CasimirHelicity`. -/
theorem se3EvalStep_conserves_casimirs (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (b₁ b₂ : ℝ) (y₀ : Fin 6 → ℝ) :
    se3CasimirNormSq (se3EvalStep R b₁ b₂ y₀) = se3CasimirNormSq y₀ ∧
      se3CasimirHelicity (se3EvalStep R b₁ b₂ y₀) = se3CasimirHelicity y₀ := by
  have horth : ∀ u v : Fin 3 → ℝ, (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1, Matrix.one_mulVec]
  have he1_pf : se3FrameE1 (se3LinMom y₀) (R.1 *ᵥ se3LinMom y₀) ⬝ᵥ (R.1 *ᵥ se3LinMom y₀) = 0 := by
    rw [se3FrameE1, smul_dotProduct, dotProduct_comm _ (R.1 *ᵥ se3LinMom y₀), dot_cross_self,
      smul_zero]
  have he2_pf : se3FrameE2 (se3LinMom y₀) (R.1 *ᵥ se3LinMom y₀) ⬝ᵥ (R.1 *ᵥ se3LinMom y₀) = 0 := by
    rw [se3FrameE2, smul_dotProduct, dotProduct_comm _ (R.1 *ᵥ se3LinMom y₀), dot_cross_self,
      smul_zero]
  simp only [se3EvalStep, se3CasimirNormSq_se3State, se3CasimirHelicity_se3State,
    sub_dotProduct, smul_dotProduct, he1_pf, he2_pf, smul_zero, sub_zero, horth]
  exact ⟨rfl, rfl⟩

private lemma rodrigues_closed_form_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) :
    NormedSpace.exp (φ • crossProductMatrix ℝ n) =
      1 + Real.sin φ • crossProductMatrix ℝ n +
        (1 - Real.cos φ) • (crossProductMatrix ℝ n * crossProductMatrix ℝ n) := by
  let K := crossProductMatrix ℝ n
  have hK3 : K * K * K = -K := Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
    simp only [K, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      crossProductMatrix_mulVec]
    rw [cross_cross_eq_smul_sub_smul' n n (n ⨯₃ v), dot_self_cross, zero_smul, hn, one_smul,
      zero_sub])
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ 1 + Real.sin s • K + (1 - Real.cos s) • (K * K)
  have hM_deriv : ∀ t ∈ (Set.univ : Set ℝ), ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ M s i j) ((M t * K) i j) t := fun t _ i j ↦ by
    have hc : HasDerivAt (fun s ↦ 1 - Real.cos s) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by simp)
    refine (((hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
      ((Real.hasDerivAt_sin t).mul_const (K i j))).fun_add
      (hc.mul_const ((K * K) i j))).congr_deriv ?_
    have hMK : M t * K = Real.cos t • K + Real.sin t • (K * K) := by
      calc (1 + Real.sin t • K + (1 - Real.cos t) • (K * K)) * K
          = K + Real.sin t • (K * K) + (1 - Real.cos t) • (K * K * K) := by
              rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
        _ = Real.cos t • K + Real.sin t • (K * K) := by
              rw [hK3, smul_neg, sub_smul, one_smul]; abel
    rw [hMK]; simp [Matrix.add_apply, Matrix.smul_apply]
  have heq := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hM_deriv φ (Set.mem_univ φ)
  rw [show M 0 = 1 by simp [M], sub_zero, Matrix.one_mul] at heq; exact heq.symm

/-- Repaired 4-parameter encoder `(a₁, a₂, b̃₁, b̃₂)` for a snapshot pair `(y₀, yf)`. -/
def se3EncodeFourParams (h : ℝ) (y₀ yf : Fin 6 → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let m₀ := se3AngMom y₀; let p₀ := se3LinMom y₀; let mf := se3AngMom yf; let pf := se3LinMom yf
  let A := se3DataAxis h p₀ pf; let φ := Real.arcsin (vecNorm3 A * h); let nA := (vecNorm3 A)⁻¹ • A
  let mStar := NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀
  let tb := se3TildeB mStar mf (se3FrameE1 p₀ pf) (se3FrameE2 p₀ pf)
  (A ⬝ᵥ se3Xi1 p₀, A ⬝ᵥ se3Xi2 p₀, tb.1, tb.2)

/-- Repaired 4-parameter evaluation map reconstructing `yf` from `y₀` and `(a₁, a₂, b₁, b₂)`. -/
def se3ReconstructFourParams (h : ℝ) (params : ℝ × ℝ × ℝ × ℝ) (y₀ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let (a₁, a₂, b₁, b₂) := params; let p₀ := se3LinMom y₀
  let A := a₁ • se3Xi1 p₀ + a₂ • se3Xi2 p₀
  let nA := (vecNorm3 A)⁻¹ • A; let φ := Real.arcsin (vecNorm3 A * h)
  se3EvalStep ⟨NormedSpace.exp (φ • crossProductMatrix ℝ nA),
    exp_crossProductMatrix_mem_specialOrthogonalGroup φ nA⟩ b₁ b₂ y₀

/-- For any Casimir-compatible pair `y₀ = (Π₀, p₀)` and `yf = (Πf, pf)` (`p₀ ⬝ᵥ p₀ = pf ⬝ᵥ pf`,
`0 < p₀ ⬝ᵥ p₀`, `Π₀ ⬝ᵥ p₀ = Πf ⬝ᵥ pf`, `p₀ ⨯₃ ![1, 0, 0] ≠ 0`, `p₀ ⨯₃ pf ≠ 0`, `0 ≤ p₀ ⬝ᵥ pf`,
`0 < h`), the 4 encoded scalars `se3EncodeFourParams h y₀ yf` reconstruct `yf` from `y₀` via
`se3ReconstructFourParams`. -/
theorem se3FourParam_exact_reconstruction {h : ℝ} {y₀ yf : Fin 6 → ℝ}
    (hh : 0 < h) (hC1 : se3CasimirNormSq y₀ = se3CasimirNormSq yf)
    (hp₀_pos : 0 < se3CasimirNormSq y₀) (hC2 : se3CasimirHelicity y₀ = se3CasimirHelicity yf)
    (hxi : se3LinMom y₀ ⨯₃ ![1, 0, 0] ≠ 0) (hcross : se3LinMom y₀ ⨯₃ se3LinMom yf ≠ 0)
    (hacute : 0 ≤ se3LinMom y₀ ⬝ᵥ se3LinMom yf) :
    se3ReconstructFourParams h (se3EncodeFourParams h y₀ yf) y₀ = yf := by
  let m₀ := se3AngMom y₀; let p₀ := se3LinMom y₀; let mf := se3AngMom yf; let pf := se3LinMom yf
  have hp_pos : 0 < p₀ ⬝ᵥ p₀ := hp₀_pos
  have hp_eq : p₀ ⬝ᵥ p₀ = pf ⬝ᵥ pf := hC1
  have hnorm_eq : vecNorm3 p₀ = vecNorm3 pf := congrArg Real.sqrt hp_eq
  have hnp_pos : 0 < vecNorm3 p₀ := Real.sqrt_pos.mpr hp_pos
  let A := se3DataAxis h p₀ pf
  have hA_rec : (A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀ = A :=
    ((se3Xi_orthonormal_and_reconstruct hxi).2.2.2.2.2.2 h pf).symm
  have hAh : vecNorm3 A * h = vecNorm3 (p₀ ⨯₃ pf) / (p₀ ⬝ᵥ p₀) := by
    let c := 1 / (h * vecNorm3 p₀ * vecNorm3 pf)
    have hc_pos : 0 < c := one_div_pos.mpr (mul_pos (mul_pos hh hnp_pos) (hnorm_eq ▸ hnp_pos))
    have hnA : vecNorm3 A = c * vecNorm3 (p₀ ⨯₃ pf) := by
      change vecNorm3 (c • (p₀ ⨯₃ pf)) = _
      rw [vecNorm3_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show c * (c * ((p₀ ⨯₃ pf) ⬝ᵥ (p₀ ⨯₃ pf))) = c ^ 2 * ((p₀ ⨯₃ pf) ⬝ᵥ (p₀ ⨯₃ pf)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le, ← vecNorm3_def]
    rw [hnA]
    change (1 / (h * vecNorm3 p₀ * vecNorm3 pf)) * vecNorm3 (p₀ ⨯₃ pf) * h = _
    rw [← hnorm_eq, show h * vecNorm3 p₀ * vecNorm3 p₀ = h * vecNorm3 p₀ ^ 2 by ring, sq_vecNorm3]
    field_simp [hh.ne', hp_pos.ne']
  have hlagrange : (p₀ ⨯₃ pf) ⬝ᵥ (p₀ ⨯₃ pf) + (p₀ ⬝ᵥ pf) ^ 2 = (p₀ ⬝ᵥ p₀) ^ 2 := by
    rw [cross_dot_cross, ← hp_eq, dotProduct_comm pf p₀]; ring
  have hs_le_one : vecNorm3 A * h ≤ 1 := by
    rw [hAh, div_le_one hp_pos, vecNorm3_def]
    exact Real.sqrt_le_iff.mpr ⟨hp_pos.le, by linarith [sq_nonneg (p₀ ⬝ᵥ pf), hlagrange]⟩
  have hs_pos : 0 < vecNorm3 A * h := by
    rw [hAh]; exact div_pos (vecNorm3_pos_of_ne_zero hcross) hp_pos
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h0' : vecNorm3 A * h = 0 := by
      rw [h0, vecNorm3_def, zero_dotProduct, Real.sqrt_zero, zero_mul]
    linarith [hs_pos]
  let nA := (vecNorm3 A)⁻¹ • A
  have hnA_eq : nA = se3FrameE1 p₀ pf := (se3FrameE_orthonormal hcross).2.2.2.2.2.2.2 hh
  have hnA_unit : nA ⬝ᵥ nA = 1 := unit_dotProduct_self hA_ne
  let φ := Real.arcsin (vecNorm3 A * h)
  have hsin : Real.sin φ = vecNorm3 (p₀ ⨯₃ pf) / (p₀ ⬝ᵥ p₀) := by
    rw [Real.sin_arcsin (by linarith) hs_le_one, hAh]
  have hcos : Real.cos φ = (p₀ ⬝ᵥ pf) / (p₀ ⬝ᵥ p₀) := by
    change Real.cos (Real.arcsin (vecNorm3 A * h)) = _
    rw [Real.cos_arcsin, hAh, show 1 - (vecNorm3 (p₀ ⨯₃ pf) / (p₀ ⬝ᵥ p₀)) ^ 2 =
        ((p₀ ⬝ᵥ pf) / (p₀ ⬝ᵥ p₀)) ^ 2 by
      rw [div_pow, sq_vecNorm3, div_pow]; field_simp [hp_pos.ne']; linarith [hlagrange],
      Real.sqrt_sq (div_nonneg hacute hp_pos.le)]
  have hrot_p0 : NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ p₀ = pf := by
    rw [rodrigues_closed_form_unit hnA_unit φ, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      crossProductMatrix_mulVec, crossProductMatrix_mulVec]
    have hnA_p0 : nA ⨯₃ p₀ = (vecNorm3 (p₀ ⨯₃ pf))⁻¹ • ((p₀ ⨯₃ pf) ⨯₃ p₀) := by
      rw [hnA_eq, se3FrameE1, map_smul, LinearMap.smul_apply]
    have hnA_nA_p0 : nA ⨯₃ (nA ⨯₃ p₀) = -p₀ := by
      rw [cross_cross_eq_smul_sub_smul' nA nA p₀, hnA_unit, one_smul, hnA_eq, se3FrameE1,
        smul_dotProduct, dotProduct_comm _ p₀, dot_self_cross, smul_zero, zero_smul, zero_sub]
    have hcp : (p₀ ⨯₃ pf) ⨯₃ p₀ = (p₀ ⬝ᵥ p₀) • pf - (p₀ ⬝ᵥ pf) • p₀ := by
      rw [cross_cross_eq_smul_sub_smul p₀ pf p₀, dotProduct_comm pf p₀]
    rw [hnA_nA_p0, hnA_p0, hcp, hsin, hcos, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ (vecNorm3_pos_of_ne_zero hcross).ne']
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hp_pos.ne']; ring
  change se3EvalStep ⟨NormedSpace.exp (Real.arcsin (vecNorm3
      ((A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀) * h) • crossProductMatrix ℝ
      ((vecNorm3 ((A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀))⁻¹ •
        ((A ⬝ᵥ se3Xi1 p₀) • se3Xi1 p₀ + (A ⬝ᵥ se3Xi2 p₀) • se3Xi2 p₀))), _⟩
    (se3TildeB (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) mf
      (se3FrameE1 p₀ pf) (se3FrameE2 p₀ pf)).1
    (se3TildeB (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) mf
      (se3FrameE1 p₀ pf) (se3FrameE2 p₀ pf)).2 y₀ = yf
  simp only [hA_rec]
  change se3State (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀ - _ •
      se3FrameE1 p₀ (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ p₀) - _ •
      se3FrameE2 p₀ (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ p₀))
    (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ p₀) = yf
  rw [hrot_p0]
  have horth : (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) ⬝ᵥ pf = mf ⬝ᵥ pf := by
    have hR := exp_crossProductMatrix_mem_specialOrthogonalGroup φ nA
    calc (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) ⬝ᵥ pf
        = (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) ⬝ᵥ
            (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ p₀) := by rw [hrot_p0]
      _ = m₀ ⬝ᵥ p₀ := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, Matrix.one_mulVec]
      _ = mf ⬝ᵥ pf := hC2
  rw [(se3ShearVec_cross_and_exact_update hcross
    (NormedSpace.exp (φ • crossProductMatrix ℝ nA) *ᵥ m₀) mf).2 horth]
  exact se3State_angMom_linMom yf

end Papers.arxiv_2308_15349
