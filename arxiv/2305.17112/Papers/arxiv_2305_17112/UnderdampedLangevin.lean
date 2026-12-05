module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17112.Defs

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Full Underdamped Langevin Dynamics and Hypoelliptic FEM (`arXiv:2305.17112v1`)

Formalization of full underdamped Langevin dynamics on phase space `ℝᵈ × ℝᵈ` (Corollary 3.1.2,
stationary current divergence, momentum-reflection time reversal, non-uniqueness in position
coordinates), the general-mass reactive current formula and unit-mass erratum
(`reactiveCurrent_langevin`, `erratum_rcur5_non_divergence_free`), and the 1D hypoelliptic Langevin
FEM symmetrization, weak integral formulation, and sign erratum (Appendix F) from Yuan, Shah,
Bentz, and Cameron (`arXiv:2305.17112v1`), under standard Lean axioms.

## Main declarations

* Full underdamped Langevin dynamics: `posPart`, `momPart`, `phaseVec`, `flipMom`,
  `langevinHamiltonian`, `langevinGibbsDensity`, `langevinDrift`, `langevinSigma`,
  `langevinOptimalControl`, `itoGenerator_langevin`, `stationaryCurrent_langevin`,
  `spatialDiv_stationaryCurrent_langevin_eq_zero`, `adjointGenerator_langevin_eq_zero`,
  `timeReversedDrift_langevin`, `timeReversedGenerator_langevin_flipMom`,
  `langevin_backwardCommittor_of_flipMom`, `langevin_optimalControl_eq_on_range`,
  `controlledDrift_langevin_optimal`, `reactiveCurrent_langevin`,
  `literalLangevinReactiveCurrent`, `erratum_rcur5_non_divergence_free`.
* Hypoelliptic Langevin FEM weak form and erratum: `langevin_fem_symmetrization`,
  `langevin_fem_decomposition_weak_form`, `literalFem6Lhs`, `erratum_fem6_sign_flip`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti
open PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory
open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

variable {d r : ℕ}

/-! ### Private coordinate, matrix, and calculus helpers -/

private lemma toEuclideanLin_apply_coord (A : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin d) :
    A.toEuclideanLin v i = ∑ j : Fin r, A i j * v j := by
  change (A.mulVec v.ofLp) i = ∑ j : Fin r, A i j * v j
  simp [Matrix.mulVec, dotProduct]

private lemma inner_eq_sum (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma gradient_apply_eq_partialDeriv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = partialDeriv i f x := by
  rw [← spatialGrad_eq_gradient, spatialGrad_apply]

private lemma partialDeriv_exp_comp {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ Real.exp (g y)) x = Real.exp (g x) * partialDeriv i g x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (g y)) (Real.exp (g x) • fderiv ℝ g x) x :=
    (Real.hasDerivAt_exp (g x)).comp_hasFDerivAt x hg.hasFDerivAt
  rw [partialDeriv_apply, partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]

private lemma gradient_exp_comp {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ Real.exp (g y)) x = Real.exp (g x) • gradient g x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv,
    gradient_apply_eq_partialDeriv, partialDeriv_exp_comp i hg]

private lemma partialDeriv_coord (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x = if j = i then 1 else 0 := by
  have h := partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) i x
  change partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x =
    (EuclideanSpace.single i (1 : ℝ)) j at h
  rw [h]
  change Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j = if j = i then 1 else 0
  exact Pi.single_apply i (1 : ℝ) j

private lemma differentiableAt_euclideanSpace_of_coord
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i : Fin r, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    DifferentiableAt ℝ u x := by
  have hpi : DifferentiableAt ℝ (fun y ↦ (EuclideanSpace.equiv (Fin r) ℝ) (u y)) x :=
    differentiableAt_pi.mpr hu
  have hcomp : DifferentiableAt ℝ
      (fun y ↦ (EuclideanSpace.equiv (Fin r) ℝ).symm
        ((EuclideanSpace.equiv (Fin r) ℝ) (u y))) x :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm.differentiableAt.comp x hpi
  simpa using hcomp

private lemma colDivMatrix_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    colDivMatrix (fun y ↦ φ y • A y) x =
      (A x)ᵀ.toEuclideanLin (gradient φ x) + φ x • colDivMatrix A x := by
  ext i
  rw [colDivMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply_coord, colDivMatrix_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, gradient_apply_eq_partialDeriv]
  rw [partialDeriv_fun_mul j hφ (hA j i)]
  ring


/-! ### Section 2: Full Underdamped Langevin Equations -/

/-- Position projection `(x, p) ↦ x` on phase space `ℝ^{d + d}`. -/
def posPart (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ z (Fin.castAdd d i)

theorem posPart_def :
    (posPart (d := d)) = fun z ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ z (Fin.castAdd d i) := by
  ext z i; rw [posPart]

@[simp, grind =]
theorem posPart_apply (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    posPart z i = z (Fin.castAdd d i) := by
  rw [posPart]; rfl

/-- Momentum projection `(x, p) ↦ p` on phase space `ℝ^{d + d}`. -/
def momPart (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ z (Fin.natAdd d i)

theorem momPart_def :
    (momPart (d := d)) = fun z ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ z (Fin.natAdd d i) := by
  ext z i; rw [momPart]

@[simp, grind =]
theorem momPart_apply (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    momPart z i = z (Fin.natAdd d i) := by
  rw [momPart]; rfl

/-- Pairing `(x, p) ∈ ℝ^d × ℝ^d ↦ (x, p) ∈ ℝ^{d + d}` into phase space. -/
def phaseVec (x p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + d)) :=
  (WithLp.equiv 2 (Fin (d + d) → ℝ)).symm (Fin.addCases (fun i ↦ x i) (fun j ↦ p j))

theorem phaseVec_def :
    (phaseVec (d := d)) = fun x p ↦
      (WithLp.equiv 2 (Fin (d + d) → ℝ)).symm (Fin.addCases (fun i ↦ x i) (fun j ↦ p j)) := by
  ext x p i; rw [phaseVec]

@[simp, grind =]
theorem phaseVec_castAdd (x p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phaseVec x p (Fin.castAdd d i) = x i := by
  rw [phaseVec]
  change Fin.addCases (fun i ↦ x i) (fun j ↦ p j) (Fin.castAdd d i) = x i
  exact Fin.addCases_left i

@[simp, grind =]
theorem phaseVec_natAdd (x p : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    phaseVec x p (Fin.natAdd d j) = p j := by
  rw [phaseVec]
  change Fin.addCases (fun i ↦ x i) (fun j ↦ p j) (Fin.natAdd d j) = p j
  exact Fin.addCases_right j

@[simp, grind =]
theorem posPart_phaseVec (x p : EuclideanSpace ℝ (Fin d)) : posPart (phaseVec x p) = x := by
  ext i; rw [posPart_apply, phaseVec_castAdd]

@[simp, grind =]
theorem momPart_phaseVec (x p : EuclideanSpace ℝ (Fin d)) : momPart (phaseVec x p) = p := by
  ext j; rw [momPart_apply, phaseVec_natAdd]

/-- Momentum-reversal involution `(x, p) ↦ (x, -p)` on phase space `ℝ^{d + d}`. -/
def flipMom (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  phaseVec (posPart z) (-momPart z)

theorem flipMom_def : (flipMom (d := d)) = fun z ↦ phaseVec (posPart z) (-momPart z) := by
  ext z i; rw [flipMom]

@[simp, grind =]
theorem flipMom_castAdd (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    flipMom z (Fin.castAdd d i) = z (Fin.castAdd d i) := by
  rw [flipMom, phaseVec_castAdd, posPart_apply]

@[simp, grind =]
theorem flipMom_natAdd (z : EuclideanSpace ℝ (Fin (d + d))) (j : Fin d) :
    flipMom z (Fin.natAdd d j) = -z (Fin.natAdd d j) := by
  rw [flipMom, phaseVec_natAdd, PiLp.neg_apply, momPart_apply]

@[simp, grind =]
theorem flipMom_flipMom (z : EuclideanSpace ℝ (Fin (d + d))) : flipMom (flipMom z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ by rw [flipMom_castAdd, flipMom_castAdd])
    (fun j ↦ by rw [flipMom_natAdd, flipMom_natAdd, neg_neg]) k

private def posPartCLM : EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := posPart
      map_add' := fun _ _ ↦ by ext i; simp [posPart_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [posPart_apply] }

private def momPartCLM : EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := momPart
      map_add' := fun _ _ ↦ by ext i; simp [momPart_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [momPart_apply] }

private def flipMomCLM : EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipMom
      map_add' := fun _ _ ↦ by
        ext k
        refine Fin.addCases
          (fun i ↦ by rw [PiLp.add_apply, flipMom_castAdd, flipMom_castAdd, flipMom_castAdd,
            PiLp.add_apply])
          (fun j ↦ by rw [PiLp.add_apply, flipMom_natAdd, flipMom_natAdd, flipMom_natAdd,
            PiLp.add_apply, neg_add]) k
      map_smul' := fun _ _ ↦ by
        ext k
        refine Fin.addCases
          (fun i ↦ by rw [RingHom.id_apply, PiLp.smul_apply, flipMom_castAdd, flipMom_castAdd,
            PiLp.smul_apply])
          (fun j ↦ by rw [RingHom.id_apply, PiLp.smul_apply, flipMom_natAdd, flipMom_natAdd,
            PiLp.smul_apply, smul_neg]) k }

private lemma inner_phaseVec (u v : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    ⟪phaseVec u v, w⟫_ℝ = ⟪u, posPart w⟫_ℝ + ⟪v, momPart w⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [phaseVec_castAdd, posPart_apply]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [phaseVec_natAdd, momPart_apply]

private lemma partialDeriv_comp_flipMom {f : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))} (hf : DifferentiableAt ℝ f (flipMom z)) :
    (∀ i : Fin d, partialDeriv (Fin.castAdd d i) (f ∘ flipMom) z =
        partialDeriv (Fin.castAdd d i) f (flipMom z)) ∧
      (∀ j : Fin d, partialDeriv (Fin.natAdd d j) (f ∘ flipMom) z =
        -partialDeriv (Fin.natAdd d j) f (flipMom z)) := by
  have hfd : fderiv ℝ (f ∘ flipMom) z = (fderiv ℝ f (flipMom z)).comp flipMomCLM :=
    (hf.hasFDerivAt.comp z (flipMomCLM (d := d)).hasFDerivAt).fderiv
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [partialDeriv_apply, partialDeriv_apply, hfd, ContinuousLinearMap.comp_apply]
    congr 1; ext k
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
    · change flipMom (EuclideanSpace.single (Fin.castAdd d i) (1 : ℝ)) (Fin.castAdd d l) =
        (EuclideanSpace.single (Fin.castAdd d i) (1 : ℝ)) (Fin.castAdd d l)
      rw [flipMom_castAdd]
    · change flipMom (EuclideanSpace.single (Fin.castAdd d i) (1 : ℝ)) (Fin.natAdd d l) =
        (EuclideanSpace.single (Fin.castAdd d i) (1 : ℝ)) (Fin.natAdd d l)
      have hne : Fin.natAdd d l ≠ Fin.castAdd d i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [flipMom_natAdd, PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_zero]
  · rw [partialDeriv_apply, partialDeriv_apply, hfd, ContinuousLinearMap.comp_apply, ← map_neg]
    congr 1; ext k
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
    · change flipMom (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.castAdd d l) =
        (-EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.castAdd d l)
      have hne : Fin.castAdd d l ≠ Fin.natAdd d j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [flipMom_castAdd, PiLp.neg_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_zero]
    · change flipMom (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.natAdd d l) =
        (-EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.natAdd d l)
      rw [flipMom_natAdd, PiLp.neg_apply]

/-- Classical Hamiltonian `H(x, p) = (1 / (2 m)) ‖p‖² + V(x)` for underdamped Langevin dynamics. -/
def langevinHamiltonian (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : ℝ :=
  (1 / (2 * m)) * ‖momPart z‖ ^ 2 + V (posPart z)

theorem langevinHamiltonian_def (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinHamiltonian m V = fun z ↦ (1 / (2 * m)) * ‖momPart z‖ ^ 2 + V (posPart z) := by
  ext z; rw [langevinHamiltonian]

@[simp, grind =]
theorem langevinHamiltonian_apply (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    langevinHamiltonian m V z = (1 / (2 * m)) * ‖momPart z‖ ^ 2 + V (posPart z) := by
  rw [langevinHamiltonian]

/-- Invariant Boltzmann–Gibbs density `μ(x, p) = Z⁻¹ exp(-H(x, p) / ε)` for Langevin dynamics. -/
def langevinGibbsDensity (m ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : ℝ :=
  Z⁻¹ * Real.exp (-langevinHamiltonian m V z / ε)

theorem langevinGibbsDensity_def (m ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinGibbsDensity m ε Z V = fun z ↦ Z⁻¹ * Real.exp (-langevinHamiltonian m V z / ε) := by
  ext z; rw [langevinGibbsDensity]

@[simp, grind =]
theorem langevinGibbsDensity_apply (m ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    langevinGibbsDensity m ε Z V z = Z⁻¹ * Real.exp (-langevinHamiltonian m V z / ε) := by
  rw [langevinGibbsDensity]

/-- Underdamped Langevin phase-space drift `(m⁻¹ p, -(∇V(x) + γ p))`. -/
def langevinDrift (m γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  phaseVec (m⁻¹ • momPart z) (-(gradient V (posPart z) + γ • momPart z))

theorem langevinDrift_def (m γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinDrift m γ V = fun z ↦
      phaseVec (m⁻¹ • momPart z) (-(gradient V (posPart z) + γ • momPart z)) := by
  ext z i; rw [langevinDrift]

@[simp, grind =]
theorem langevinDrift_apply (m γ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    langevinDrift m γ V z =
      phaseVec (m⁻¹ • momPart z) (-(gradient V (posPart z) + γ • momPart z)) := by
  rw [langevinDrift]

/-- Degenerate `2d × d` Langevin diffusion matrix `σ = √(2 γ ε m) [0; I]`. -/
def langevinSigma (m γ ε : ℝ) (_ : EuclideanSpace ℝ (Fin (d + d))) :
    Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases (fun _ ↦ (0 : ℝ)) (fun k ↦ if k = j then Real.sqrt (2 * γ * ε * m) else 0) i

theorem langevinSigma_def (m γ ε : ℝ) :
    (langevinSigma (d := d) m γ ε) = fun _ ↦
      Matrix.of fun i j ↦
        Fin.addCases (fun _ ↦ (0 : ℝ))
          (fun k ↦ if k = j then Real.sqrt (2 * γ * ε * m) else 0) i := by
  ext z i j; rw [langevinSigma]

@[simp, grind =]
theorem langevinSigma_castAdd (m γ ε : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) (i j : Fin d) :
    langevinSigma m γ ε z (Fin.castAdd d i) j = 0 := by
  rw [langevinSigma, Matrix.of_apply, Fin.addCases_left]

@[grind =]
theorem langevinSigma_natAdd (m γ ε : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) (i j : Fin d) :
    langevinSigma m γ ε z (Fin.natAdd d i) j = if i = j then Real.sqrt (2 * γ * ε * m) else 0 := by
  rw [langevinSigma, Matrix.of_apply, Fin.addCases_right]

/-- Momentum-slot optimal controller `v*(x, p) = (0, ∇_p log q⁺(x, p))` for Langevin dynamics. -/
def langevinOptimalControl (q : EuclideanSpace ℝ (Fin (d + d)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  phaseVec 0 (momPart (optimalControl q z))

theorem langevinOptimalControl_def (q : EuclideanSpace ℝ (Fin (d + d)) → ℝ) :
    langevinOptimalControl q = fun z ↦ phaseVec 0 (momPart (optimalControl q z)) := by
  ext z i; rw [langevinOptimalControl]

@[simp, grind =]
theorem langevinOptimalControl_apply (q : EuclideanSpace ℝ (Fin (d + d)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    langevinOptimalControl q z = phaseVec 0 (momPart (optimalControl q z)) := by
  rw [langevinOptimalControl]

/-- Action of the transposed Langevin diffusion matrix projects onto the momentum subspace:
`σᵀ v = √(2 γ ε m) p(v)`. -/
theorem langevinSigma_transpose_toEuclideanLin (m γ ε : ℝ)
    (z v : EuclideanSpace ℝ (Fin (d + d))) :
    (langevinSigma m γ ε z)ᵀ.toEuclideanLin v = Real.sqrt (2 * γ * ε * m) • momPart v := by
  ext j
  rw [toEuclideanLin_apply_coord, PiLp.smul_apply, smul_eq_mul, momPart_apply, Fin.sum_univ_add]
  have htop : ∑ i : Fin d, (langevinSigma m γ ε z)ᵀ j (Fin.castAdd d i) * v (Fin.castAdd d i) =
      0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.transpose_apply, langevinSigma_castAdd, zero_mul]
  rw [htop, zero_add, Finset.sum_eq_single j]
  · rw [Matrix.transpose_apply, langevinSigma_natAdd, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro i _ hij
    rw [Matrix.transpose_apply, langevinSigma_natAdd, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma diffTensor_langevinSigma_toEuclideanLin {m γ ε : ℝ} (hnonneg : 0 ≤ 2 * γ * ε * m)
    (z v : EuclideanSpace ℝ (Fin (d + d))) :
    (diffTensor (langevinSigma m γ ε) z).toEuclideanLin v =
      phaseVec 0 ((2 * γ * ε * m) • momPart v) := by
  have hcomp : (diffTensor (langevinSigma m γ ε) z).toEuclideanLin v =
      (langevinSigma m γ ε z).toEuclideanLin ((langevinSigma m γ ε z)ᵀ.toEuclideanLin v) := by
    rw [diffTensor_apply]
    change Matrix.toLpLin 2 2 _ v = Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ v)
    rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]; rfl
  rw [hcomp, langevinSigma_transpose_toEuclideanLin]
  ext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [toEuclideanLin_apply_coord, phaseVec_castAdd, PiLp.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [langevinSigma_castAdd, zero_mul]
  · intro j
    rw [toEuclideanLin_apply_coord, phaseVec_natAdd, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_eq_single j]
    · rw [langevinSigma_natAdd, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        PiLp.smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hnonneg]
    · intro l _ hlj
      rw [langevinSigma_natAdd, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlj, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma hasGradientAt_langevinHamiltonian {m : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))} (hV : DifferentiableAt ℝ V (posPart z)) :
    HasGradientAt (langevinHamiltonian m V)
      (phaseVec (gradient V (posPart z)) (m⁻¹ • momPart z)) z := by
  have hkin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + d)) ↦ (1 / (2 * m)) * ‖momPart y‖ ^ 2)
      ((toDual ℝ (EuclideanSpace ℝ (Fin d)) (m⁻¹ • momPart z)).comp momPartCLM) z := by
    have h1 := (TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d)) m⁻¹ 0
      (momPart z)).hasFDerivAt.comp z (momPartCLM (d := d)).hasFDerivAt
    have hfn : (fun y : EuclideanSpace ℝ (Fin (d + d)) ↦ (1 / (2 * m)) * ‖momPart y‖ ^ 2) =
        (fun p : EuclideanSpace ℝ (Fin d) ↦ m⁻¹ / 2 * ‖p‖ ^ 2 + 0) ∘ momPartCLM :=
      funext fun y ↦ by change (1 / (2 * m)) * ‖momPart y‖ ^ 2 = m⁻¹ / 2 * ‖momPart y‖ ^ 2 + 0; ring
    rwa [hfn]
  have hpot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + d)) ↦ V (posPart y))
      ((toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient V (posPart z))).comp posPartCLM) z :=
    hV.hasGradientAt.hasFDerivAt.comp z (posPartCLM (d := d)).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, langevinHamiltonian_def]
  refine (hkin.add hpot).congr_fderiv ?_
  ext w
  simp only [add_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply, inner_phaseVec]
  change ⟪m⁻¹ • momPart z, momPart w⟫_ℝ + ⟪gradient V (posPart z), posPart w⟫_ℝ =
    ⟪gradient V (posPart z), posPart w⟫_ℝ + ⟪m⁻¹ • momPart z, momPart w⟫_ℝ
  ring

private lemma gradient_langevinGibbs {m ε Z : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))} (hV : DifferentiableAt ℝ V (posPart z)) :
    DifferentiableAt ℝ (langevinGibbsDensity m ε Z V) z ∧
      gradient (langevinGibbsDensity m ε Z V) z =
        (-(ε⁻¹ * langevinGibbsDensity m ε Z V z)) •
          phaseVec (gradient V (posPart z)) (m⁻¹ • momPart z) := by
  have hH := hasGradientAt_langevinHamiltonian (m := m) hV
  have harg : (fun y ↦ -langevinHamiltonian m V y / ε) =
      (-ε⁻¹) • langevinHamiltonian m V := funext fun y ↦ by simp [Pi.smul_apply]; ring
  have hexp_eq : (fun y ↦ Real.exp (-langevinHamiltonian m V y / ε)) =
      fun y ↦ Real.exp ((-ε⁻¹ • langevinHamiltonian m V) y) :=
    funext fun y ↦ congrArg Real.exp (congrFun harg y)
  have hd : DifferentiableAt ℝ (langevinGibbsDensity m ε Z V) z := by
    have hfn : langevinGibbsDensity m ε Z V =
        fun y ↦ Z⁻¹ * Real.exp ((-ε⁻¹ • langevinHamiltonian m V) y) := by
      rw [langevinGibbsDensity_def]
      exact funext fun y ↦ congrArg (Z⁻¹ * ·) (congrFun hexp_eq y)
    rw [hfn]
    exact ((hH.differentiableAt.const_smul (-ε⁻¹)).exp).const_mul Z⁻¹
  refine ⟨hd, ?_⟩
  rw [langevinGibbsDensity_def, show (fun y ↦ Z⁻¹ * Real.exp (-langevinHamiltonian m V y / ε)) =
    Z⁻¹ • (fun y ↦ Real.exp (-langevinHamiltonian m V y / ε)) from rfl,
    TauCeti.gradient_const_smul, conj_trivial, hexp_eq,
    gradient_exp_comp (hH.differentiableAt.const_smul (-ε⁻¹)),
    TauCeti.gradient_const_smul, conj_trivial, hH.gradient, smul_smul, smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Explicit expansion of the underdamped Langevin infinitesimal generator. -/
theorem itoGenerator_langevin {m γ ε : ℝ} (hnonneg : 0 ≤ 2 * γ * ε * m)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))} (hf : ContDiffAt ℝ 2 f z) :
    itoGenerator (langevinDrift m γ V) (langevinSigma m γ ε) f z =
      ⟪m⁻¹ • momPart z, posPart (gradient f z)⟫_ℝ -
        ⟪gradient V (posPart z) + γ • momPart z, momPart (gradient f z)⟫_ℝ +
        γ * m * ε *
          ∑ j : Fin d, partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f) z := by
  rw [itoGenerator_apply, langevinDrift_apply, inner_phaseVec, inner_neg_left,
    hessianMatrix_eq_coordHessianMatrix hf, Matrix.trace, Fin.sum_univ_add]
  simp_rw [Matrix.diag_apply]
  have htr_entry : ∀ k : Fin (d + d),
      (diffTensor (langevinSigma m γ ε) z * coordHessianMatrix f z) k k =
        ((diffTensor (langevinSigma m γ ε) z).toEuclideanLin
          ((WithLp.equiv 2 (Fin (d + d) → ℝ)).symm fun l ↦ coordHessianMatrix f z l k)) k :=
    fun k ↦ by rw [toEuclideanLin_apply_coord, Matrix.mul_apply]; rfl
  simp_rw [htr_entry, diffTensor_langevinSigma_toEuclideanLin hnonneg]
  simp only [phaseVec_castAdd, PiLp.zero_apply, Finset.sum_const_zero, zero_add,
    phaseVec_natAdd, PiLp.smul_apply, smul_eq_mul, momPart_apply, ← Finset.mul_sum]
  have hcol : ∑ j : Fin d, ((WithLp.equiv 2 (Fin (d + d) → ℝ)).symm
      fun l ↦ coordHessianMatrix f z l (Fin.natAdd d j)) (Fin.natAdd d j) =
      ∑ j : Fin d, partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f) z :=
    Finset.sum_congr rfl fun j _ ↦ by
      change coordHessianMatrix f z (Fin.natAdd d j) (Fin.natAdd d j) = _
      rw [coordHessianMatrix_apply]
  rw [hcol]
  ring

/-- Stationary probability current of underdamped Langevin dynamics equals the purely Hamiltonian
current `μ(x, p) (m⁻¹ p, -∇V(x))`. -/
theorem stationaryCurrent_langevin {m γ ε Z : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin (d + d))}
    (hV : DifferentiableAt ℝ V (posPart z)) :
    stationaryCurrent (langevinDrift m γ V) (langevinSigma m γ ε)
        (langevinGibbsDensity m ε Z V) z =
      langevinGibbsDensity m ε Z V z • phaseVec (m⁻¹ • momPart z) (-gradient V (posPart z)) := by
  have hnonneg : 0 ≤ 2 * γ * ε * m := by positivity
  obtain ⟨hμd, hgradμ⟩ := gradient_langevinGibbs (m := m) (ε := ε) (Z := Z) hV
  have hconst_dt : ∀ i j, DifferentiableAt ℝ (fun y ↦ diffTensor (langevinSigma m γ ε) y i j) z :=
    fun i j ↦ by
      have hfn : (fun y ↦ diffTensor (langevinSigma m γ ε) y i j) =
          fun _ ↦ diffTensor (langevinSigma m γ ε) z i j :=
        funext fun y ↦ by rw [diffTensor_apply, diffTensor_apply, langevinSigma_def]
      rw [hfn]
      exact differentiableAt_const _
  have hcol0 : colDivMatrix (diffTensor (langevinSigma m γ ε)) z = 0 := by
    ext i; rw [colDivMatrix_apply, PiLp.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hfn : (fun y ↦ diffTensor (langevinSigma m γ ε) y j i) =
          fun _ ↦ diffTensor (langevinSigma m γ ε) z j i :=
        funext fun y ↦ by rw [diffTensor_apply, diffTensor_apply, langevinSigma_def]
      rw [hfn]
      exact partialDeriv_const j _ z
  rw [stationaryCurrent_apply,
    colDivMatrix_smul hμd hconst_dt, hcol0, smul_zero, add_zero,
    diffTensor_transpose, diffTensor_langevinSigma_toEuclideanLin hnonneg, hgradμ,
    show momPart ((-(ε⁻¹ * langevinGibbsDensity m ε Z V z)) •
      phaseVec (gradient V (posPart z)) (m⁻¹ • momPart z)) =
      (-(ε⁻¹ * langevinGibbsDensity m ε Z V z) * m⁻¹) • momPart z by
        ext j; rw [momPart_apply, PiLp.smul_apply, phaseVec_natAdd, PiLp.smul_apply,
          PiLp.smul_apply, momPart_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc],
    smul_smul, langevinDrift_apply]
  ext k
  refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd,
    PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply]
  field_simp [hm.ne', hε.ne']; ring

/-- The stationary Langevin probability current is divergence-free (`∇ · J = 0`) by Liouville
cancellation between position and momentum fluxes. -/
theorem spatialDiv_stationaryCurrent_langevin_eq_zero {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    spatialDiv (stationaryCurrent (langevinDrift m γ V) (langevinSigma m γ ε)
      (langevinGibbsDensity m ε Z V)) z = 0 := by
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  let Hvec : EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)) :=
    fun y ↦ phaseVec (m⁻¹ • momPart y) (-gradient V (posPart y))
  have hJ : stationaryCurrent (langevinDrift m γ V) (langevinSigma m γ ε)
      (langevinGibbsDensity m ε Z V) = fun y ↦ langevinGibbsDensity m ε Z V y • Hvec y :=
    funext fun y ↦ stationaryCurrent_langevin hm hγ hε (hVd (posPart y))
  obtain ⟨hμd, hgradμ⟩ := gradient_langevinGibbs (m := m) (ε := ε) (Z := Z) (hVd (posPart z))
  have hHvec_d : DifferentiableAt ℝ Hvec z := differentiableAt_euclideanSpace_of_coord fun k ↦ by
    refine Fin.addCases ?_ ?_ k
    · intro i
      have hfn : (fun y ↦ Hvec y (Fin.castAdd d i)) = fun y ↦ m⁻¹ * y (Fin.natAdd d i) :=
        funext fun y ↦ by simp [Hvec]
      rw [hfn]; exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd d i)).differentiableAt.const_mul _
    · intro j
      have hfn : (fun y ↦ Hvec y (Fin.natAdd d j)) = fun y ↦ -partialDeriv j V (posPart y) :=
        funext fun y ↦ by simp [Hvec, gradient_apply_eq_partialDeriv]
      rw [hfn]
      exact (((hV.partialDeriv (m := 1) (by norm_num) j).differentiable one_ne_zero
        (posPart z)).comp z (posPartCLM (d := d)).differentiableAt).neg
  have hdivH : spatialDiv Hvec z = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_add]
    have h1 : ∑ i : Fin d, partialDeriv (Fin.castAdd d i)
        (fun y ↦ Hvec y (Fin.castAdd d i)) z = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hfn : (fun y ↦ Hvec y (Fin.castAdd d i)) =
          fun y ↦ m⁻¹ • ((fun u : EuclideanSpace ℝ (Fin (d + d)) ↦ u (Fin.natAdd d i)) y) :=
        funext fun y ↦ by simp [Hvec]
      have hcoord_d : DifferentiableAt ℝ
          (fun u : EuclideanSpace ℝ (Fin (d + d)) ↦ u (Fin.natAdd d i)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd d i)).differentiableAt
      have hne : Fin.natAdd d i ≠ Fin.castAdd d i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [hfn, partialDeriv_const_smul (Fin.castAdd d i) m⁻¹ hcoord_d,
        partialDeriv_coord, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    have h2 : ∑ j : Fin d, partialDeriv (Fin.natAdd d j)
        (fun y ↦ Hvec y (Fin.natAdd d j)) z = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hfn : (fun y ↦ Hvec y (Fin.natAdd d j)) = fun y ↦ -partialDeriv j V (posPart y) :=
        funext fun y ↦ by simp [Hvec, gradient_apply_eq_partialDeriv]
      rw [hfn, partialDeriv_neg, partialDeriv_apply]
      have hcomp : HasFDerivAt (fun y ↦ partialDeriv j V (posPart y))
          ((fderiv ℝ (partialDeriv j V) (posPart z)).comp posPartCLM) z :=
        ((hV.partialDeriv (m := 1) (by norm_num) j).differentiable one_ne_zero
          (posPart z)).hasFDerivAt.comp z (posPartCLM (d := d)).hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have h0 : posPartCLM (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) = 0 := by
        ext l; change (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.castAdd d l) = 0
        have hne : Fin.castAdd d l ≠ Fin.natAdd d j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [h0, map_zero, neg_zero]
    rw [h1, h2, add_zero]
  rw [hJ, spatialDiv_smul hμd hHvec_d, spatialGrad_eq_gradient, hgradμ, hdivH, mul_zero, add_zero,
    real_inner_smul_left, inner_phaseVec]
  simp only [Hvec, posPart_phaseVec, momPart_phaseVec, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm]
  ring

/-- The Boltzmann–Gibbs density solves the stationary Langevin Fokker–Planck equation
`ℒ* μ = 0`. -/
theorem adjointGenerator_langevin_eq_zero {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    adjointGenerator (langevinDrift m γ V) (langevinSigma m γ ε)
      (langevinGibbsDensity m ε Z V) z = 0 := by
  rw [adjointGenerator_apply, spatialDiv_stationaryCurrent_langevin_eq_zero hm hγ hε hV z,
    neg_zero]

/-- Time-reversed drift field of underdamped Langevin dynamics. -/
theorem timeReversedDrift_langevin {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε) (hZ : Z ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin (d + d))}
    (hV : DifferentiableAt ℝ V (posPart z)) :
    timeReversedDrift (langevinDrift m γ V) (langevinSigma m γ ε)
        (langevinGibbsDensity m ε Z V) z =
      phaseVec (-(m⁻¹ • momPart z)) (gradient V (posPart z) - γ • momPart z) := by
  have hJ := stationaryCurrent_langevin (Z := Z) hm hγ hε hV
  rw [stationaryCurrent_apply, langevinDrift_apply] at hJ
  have hμ : langevinGibbsDensity m ε Z V z ≠ 0 := by
    rw [langevinGibbsDensity_apply]; exact mul_ne_zero (inv_ne_zero hZ) (Real.exp_ne_zero _)
  have hcol : colDivMatrix
      (fun y ↦ langevinGibbsDensity m ε Z V y • diffTensor (langevinSigma m γ ε) y) z =
      (2 * langevinGibbsDensity m ε Z V z) • phaseVec 0 (-(γ • momPart z)) := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (d + d)) ↦ v (Fin.castAdd d i)) hJ
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseVec_castAdd,
        PiLp.zero_apply] at hk ⊢
      linarith
    · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (d + d)) ↦ v (Fin.natAdd d j)) hJ
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul,
        PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply] at hk
      rw [PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]
      linarith
  rw [timeReversedDrift_apply, langevinDrift_apply, hcol, smul_smul,
    show (langevinGibbsDensity m ε Z V z)⁻¹ * (2 * langevinGibbsDensity m ε Z V z) = 2 by
      field_simp [hμ]]
  ext k
  refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
  rw [PiLp.add_apply, PiLp.neg_apply, phaseVec_natAdd, PiLp.neg_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Momentum-reversal symmetry of the time-reversed Langevin generator:
`ℒ† f(x, p) = ℒ (f ∘ flipMom) (x, -p)`. -/
theorem timeReversedGenerator_langevin_flipMom {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε) (hZ : Z ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))}
    (hV : DifferentiableAt ℝ V (posPart z)) (hf : ContDiffAt ℝ 2 f z) :
    timeReversedGenerator (langevinDrift m γ V) (langevinSigma m γ ε)
        (langevinGibbsDensity m ε Z V) f z =
      itoGenerator (langevinDrift m γ V) (langevinSigma m γ ε) (f ∘ flipMom) (flipMom z) := by
  have hnonneg : 0 ≤ 2 * γ * ε * m := by positivity
  have hf_fm : ContDiffAt ℝ 2 f (flipMomCLM (flipMom z)) := by
    change ContDiffAt ℝ 2 f (flipMom (flipMom z))
    rwa [flipMom_flipMom]
  have hf_comp : ContDiffAt ℝ 2 (f ∘ flipMom) (flipMom z) :=
    hf_fm.comp (flipMom z) (flipMomCLM (d := d)).contDiff.contDiffAt
  have hpd := partialDeriv_comp_flipMom (z := flipMom z)
    (by simpa [flipMom_flipMom] using hf.differentiableAt (by norm_num))
  have h2nd : ∀ j : Fin d,
      partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) (f ∘ flipMom)) (flipMom z) =
        partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f) z := fun j ↦ by
    have hnhds0 : ∀ᶠ u in 𝓝 (flipMomCLM (flipMom z)), DifferentiableAt ℝ f u := by
      change ∀ᶠ u in 𝓝 (flipMom (flipMom z)), DifferentiableAt ℝ f u
      rw [flipMom_flipMom]
      exact (hf.eventually (by norm_num)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
    have hnhds : ∀ᶠ y in 𝓝 (flipMom z), DifferentiableAt ℝ f (flipMom y) :=
      (flipMomCLM (d := d)).continuous.continuousAt.eventually hnhds0
    have hpd2 : partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f ∘ flipMom)
        (flipMom z) =
        -partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f) (flipMom (flipMom z)) := by
      have hd1 : DifferentiableAt ℝ (partialDeriv (Fin.natAdd d j) f) (flipMom (flipMom z)) := by
        rw [flipMom_flipMom]
        exact (hf.partialDeriv (m := 1) (by norm_num) (Fin.natAdd d j)).differentiableAt one_ne_zero
      exact (partialDeriv_comp_flipMom hd1).2 j
    rw [partialDeriv_congr_nhds _ (hnhds.mono fun y hy ↦ (partialDeriv_comp_flipMom hy).2 j),
      partialDeriv_neg, show (fun y ↦ partialDeriv (Fin.natAdd d j) f (flipMom y)) =
        partialDeriv (Fin.natAdd d j) f ∘ flipMom from rfl,
      hpd2, flipMom_flipMom, neg_neg]
  have htr : (1 / 2 : ℝ) * (diffTensor (langevinSigma m γ ε) z * hessianMatrix f z).trace =
      γ * m * ε *
        ∑ j : Fin d, partialDeriv (Fin.natAdd d j) (partialDeriv (Fin.natAdd d j) f) z := by
    have hgen := itoGenerator_langevin (m := m) (γ := γ) (ε := ε) (V := V) hnonneg hf
    rw [itoGenerator_apply, langevinDrift_apply, inner_phaseVec, inner_neg_left] at hgen
    linarith
  rw [timeReversedGenerator_def, itoGenerator_apply, timeReversedDrift_langevin hm hγ hε hZ hV,
    inner_phaseVec, inner_neg_left, htr, itoGenerator_langevin hnonneg hf_comp]
  have hp : posPart (flipMom z) = posPart z := by
    ext i; rw [posPart_apply, flipMom_castAdd, posPart_apply]
  have hm' : momPart (flipMom z) = -momPart z := by
    ext j; rw [momPart_apply, flipMom_natAdd, PiLp.neg_apply, momPart_apply]
  have hgp : posPart (gradient (f ∘ flipMom) (flipMom z)) = posPart (gradient f z) := by
    ext i
    rw [posPart_apply, posPart_apply, gradient_apply_eq_partialDeriv,
      gradient_apply_eq_partialDeriv, hpd.1 i, flipMom_flipMom]
  have hgm : momPart (gradient (f ∘ flipMom) (flipMom z)) = -momPart (gradient f z) := by
    ext j
    rw [momPart_apply, PiLp.neg_apply, momPart_apply, gradient_apply_eq_partialDeriv,
      gradient_apply_eq_partialDeriv, hpd.2 j, flipMom_flipMom]
  rw [hp, hm', hgp, hgm]
  simp_rw [h2nd]
  simp only [smul_neg, inner_neg_left, inner_neg_right, inner_add_left, inner_sub_left]
  ring

/-- Backward committor symmetry for Langevin dynamics:
`ℒ† (1 - q⁺ ∘ flipMom) = -(ℒ q⁺) ∘ flipMom`. -/
theorem langevin_backwardCommittor_of_flipMom {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε) (hZ : Z ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))}
    (hV : DifferentiableAt ℝ V (posPart z)) (hq : ContDiffAt ℝ 2 q (flipMom z)) :
    timeReversedGenerator (langevinDrift m γ V) (langevinSigma m γ ε)
        (langevinGibbsDensity m ε Z V) (fun y ↦ 1 - q (flipMom y)) z =
      -itoGenerator (langevinDrift m γ V) (langevinSigma m γ ε) q (flipMom z) := by
  have hcd : ContDiffAt ℝ 2 (fun y ↦ 1 - q (flipMom y)) z :=
    contDiffAt_const.sub (hq.comp z (flipMomCLM (d := d)).contDiff.contDiffAt)
  rw [timeReversedGenerator_langevin_flipMom hm hγ hε hZ hV hcd,
    show (fun y ↦ 1 - q (flipMom y)) ∘ flipMom = (fun _ ↦ (1 : ℝ)) - q from
      funext fun y ↦ by simp [Function.comp_apply],
    itoGenerator_sub _ _ contDiffAt_const hq, itoGenerator_const, zero_sub]

/-- The momentum-only controller `v*(x, p) = (0, ∇_p log q⁺(x, p))` satisfies the optimal control
range condition `σᵀ v* = σᵀ ∇ log q⁺`. -/
theorem langevin_optimalControl_eq_on_range (m γ ε : ℝ)
    (q : EuclideanSpace ℝ (Fin (d + d)) → ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) :
    (langevinSigma m γ ε z)ᵀ.toEuclideanLin (langevinOptimalControl q z) =
      (langevinSigma m γ ε z)ᵀ.toEuclideanLin (optimalControl q z) := by
  rw [langevinSigma_transpose_toEuclideanLin, langevinSigma_transpose_toEuclideanLin,
    langevinOptimalControl_apply, momPart_phaseVec]

/-- Any controller `v` matching `∇_p log q⁺` in the momentum slots produces the exact controlled
Langevin drift, eliminating arbitrary position-slot components. -/
theorem controlledDrift_langevin_optimal {m γ ε : ℝ} (hnonneg : 0 ≤ 2 * γ * ε * m)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {v : EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d))}
    {z : EuclideanSpace ℝ (Fin (d + d))}
    (hv : momPart (v z) = momPart (optimalControl q z)) :
    controlledDrift (langevinDrift m γ V) (langevinSigma m γ ε) v z =
      phaseVec (m⁻¹ • momPart z)
        (-gradient V (posPart z) - γ • momPart z +
          (2 * γ * ε * m) • momPart (optimalControl q z)) := by
  rw [controlledDrift_apply, langevinDrift_apply,
    diffTensor_langevinSigma_toEuclideanLin hnonneg, hv]
  ext k
  refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
  rw [PiLp.add_apply, phaseVec_natAdd, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, phaseVec_natAdd, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.add_apply,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Repaired general-mass reactive current formula for full underdamped Langevin dynamics. -/
theorem reactiveCurrent_langevin {m γ ε Z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {qPlus qMinus : EuclideanSpace ℝ (Fin (d + d)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + d))}
    (hV : DifferentiableAt ℝ V (posPart z)) :
    reactiveCurrent (langevinDrift m γ V) (langevinSigma m γ ε)
        (langevinGibbsDensity m ε Z V) qPlus qMinus z =
      (langevinGibbsDensity m ε Z V z * qPlus z * qMinus z) •
          phaseVec (m⁻¹ • momPart z) (-gradient V (posPart z)) +
        (ε * γ * m * langevinGibbsDensity m ε Z V z) •
          phaseVec 0
            (qMinus z • momPart (gradient qPlus z) - qPlus z • momPart (gradient qMinus z)) := by
  have hnonneg : 0 ≤ 2 * γ * ε * m := by positivity
  rw [reactiveCurrent_apply, stationaryCurrent_langevin hm hγ hε hV,
    diffTensor_langevinSigma_toEuclideanLin hnonneg]
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, phaseVec_castAdd, PiLp.zero_apply]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, phaseVec_natAdd, PiLp.neg_apply,
      PiLp.sub_apply, momPart_apply]
    ring

/-- Literal unit-mass Langevin reactive current vector field with `p` in place of `m⁻¹ p`. -/
def literalLangevinReactiveCurrent (m γ ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (qPlus qMinus : EuclideanSpace ℝ (Fin (d + d)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  (langevinGibbsDensity m ε Z V z * qPlus z * qMinus z) •
      phaseVec (momPart z) (-gradient V (posPart z)) +
    (ε * γ * langevinGibbsDensity m ε Z V z) •
      phaseVec 0 (qMinus z • momPart (gradient qPlus z) - qPlus z • momPart (gradient qMinus z))

theorem literalLangevinReactiveCurrent_def (m γ ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (qPlus qMinus : EuclideanSpace ℝ (Fin (d + d)) → ℝ) :
    literalLangevinReactiveCurrent m γ ε Z V qPlus qMinus = fun z ↦
      (langevinGibbsDensity m ε Z V z * qPlus z * qMinus z) •
          phaseVec (momPart z) (-gradient V (posPart z)) +
        (ε * γ * langevinGibbsDensity m ε Z V z) •
          phaseVec 0
            (qMinus z • momPart (gradient qPlus z) - qPlus z • momPart (gradient qMinus z)) := by
  ext z i; rw [literalLangevinReactiveCurrent]

@[simp, grind =]
theorem literalLangevinReactiveCurrent_apply (m γ ε Z : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (qPlus qMinus : EuclideanSpace ℝ (Fin (d + d)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + d))) :
    literalLangevinReactiveCurrent m γ ε Z V qPlus qMinus z =
      (langevinGibbsDensity m ε Z V z * qPlus z * qMinus z) •
          phaseVec (momPart z) (-gradient V (posPart z)) +
        (ε * γ * langevinGibbsDensity m ε Z V z) •
          phaseVec 0
            (qMinus z • momPart (gradient qPlus z) - qPlus z • momPart (gradient qMinus z)) := by
  rw [literalLangevinReactiveCurrent]

/-- Counterexample showing that the literal unit-mass Langevin reactive current field has nonzero
divergence when `m ≠ 1`: for `d = 1`, `m = 2`, `γ = 1`, `ε = 1`, `Z = 1`, `V(x) = x²/2`, and
`q⁺ = q⁻ = 1`, its divergence at `(1, 1)` is `-(1/2) e^{-3/4} ≠ 0`. -/
theorem erratum_rcur5_non_divergence_free :
    spatialDiv (literalLangevinReactiveCurrent (d := 1) 2 1 1 1
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 1) (fun _ ↦ 1))
      (phaseVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) ≠ 0 := by
  let z0 : EuclideanSpace ℝ (Fin (1 + 1)) :=
    phaseVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hgradV : ∀ x : EuclideanSpace ℝ (Fin 1), gradient V x = x := fun x ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) (1 : ℝ) 0 x
  have hVd : Differentiable ℝ V := fun x ↦ by
    simpa [V] using (TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1))
      (1 : ℝ) 0 x).differentiableAt
  let u : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin (1 + 1)) :=
    fun y ↦ phaseVec (momPart y) (-posPart y)
  have hgrad1 : gradient (fun _ : EuclideanSpace ℝ (Fin (1 + 1)) ↦ (1 : ℝ)) = 0 := by
    ext y k
    rw [gradient_apply_eq_partialDeriv, partialDeriv_const, Pi.zero_apply, PiLp.zero_apply]
  have hp00 : phaseVec (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
    ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by rw [phaseVec_natAdd]; rfl) k
  have hfield : literalLangevinReactiveCurrent (d := 1) 2 1 1 1 V (fun _ ↦ 1) (fun _ ↦ 1) =
      fun y ↦ langevinGibbsDensity 2 1 1 V y • u y := by
    ext y k
    have hm0 : momPart (0 : EuclideanSpace ℝ (Fin (1 + 1))) = 0 := by
      ext j; rw [momPart_apply, PiLp.zero_apply, PiLp.zero_apply]
    simp [literalLangevinReactiveCurrent_apply, hgradV, hgrad1, hm0, hp00, u]
  obtain ⟨hμd, hgradμ⟩ := gradient_langevinGibbs (m := 2) (ε := 1) (Z := 1) (hVd (posPart z0))
  have hud : DifferentiableAt ℝ u z0 := differentiableAt_euclideanSpace_of_coord fun k ↦
    Fin.addCases
      (fun i ↦ by
        have hfn : (fun y ↦ u y (Fin.castAdd 1 i)) = fun y ↦ y (Fin.natAdd 1 i) :=
          funext fun y ↦ by rw [phaseVec_castAdd, momPart_apply]
        rw [hfn]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 1 i)).differentiableAt)
      (fun j ↦ by
        have hfn : (fun y ↦ u y (Fin.natAdd 1 j)) = fun y ↦ -y (Fin.castAdd 1 j) :=
          funext fun y ↦ by rw [phaseVec_natAdd, PiLp.neg_apply, posPart_apply]
        rw [hfn]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 1 j)).differentiableAt.neg) k
  have hdivu : spatialDiv u z0 = 0 := by
    rw [spatialDiv_apply, Fin.sum_univ_add]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : (fun y ↦ u y (Fin.castAdd 1 0)) = fun y ↦ y (Fin.natAdd 1 0) :=
      funext fun y ↦ by rw [phaseVec_castAdd, momPart_apply]
    have h2 : (fun y ↦ u y (Fin.natAdd 1 0)) = fun y ↦ -y (Fin.castAdd 1 0) :=
      funext fun y ↦ by rw [phaseVec_natAdd, PiLp.neg_apply, posPart_apply]
    have hne1 : Fin.natAdd 1 (0 : Fin 1) ≠ Fin.castAdd 1 (0 : Fin 1) := by decide
    have hne2 : Fin.castAdd 1 (0 : Fin 1) ≠ Fin.natAdd 1 (0 : Fin 1) := by decide
    rw [h1, h2, partialDeriv_neg, partialDeriv_coord, partialDeriv_coord,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne2, neg_zero, add_zero]
  have hdiv : spatialDiv (literalLangevinReactiveCurrent (d := 1) 2 1 1 1 V
      (fun _ ↦ 1) (fun _ ↦ 1)) z0 = -(1 / 2 : ℝ) * langevinGibbsDensity 2 1 1 V z0 := by
    rw [hfield, spatialDiv_smul hμd hud, spatialGrad_eq_gradient, hgradμ, hdivu, mul_zero,
      add_zero, real_inner_smul_left, inner_phaseVec]
    simp only [u, posPart_phaseVec, momPart_phaseVec, hgradV, z0, inner_neg_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
    ring
  rw [hdiv]
  refine mul_ne_zero (by norm_num) ?_
  rw [langevinGibbsDensity_apply]
  exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)


/-- Exact one-dimensional hypoelliptic symmetrization identity for the Langevin FEM formulation
(with mass `m` in the Gaussian weight and `-V'(x)` in the advection term). -/
theorem langevin_fem_symmetrization {m γ ε : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {V : ℝ → ℝ} {q0 : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hV : DifferentiableAt ℝ V (z 0)) (hq0 : ContDiffAt ℝ 2 q0 z) :
    ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
        itoGenerator (langevinDrift m γ (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)))
          (langevinSigma m γ ε) q0 z =
      γ * partialDeriv 1
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 q0 y) z +
        ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
          ((z 1 / m) * partialDeriv 0 q0 z - deriv V (z 0) * partialDeriv 1 q0 z) := by
  have hgen := itoGenerator_langevin (d := 1) (m := m) (γ := γ) (ε := ε)
    (V := fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)) (by positivity) hq0
  have hgradV : partialDeriv (0 : Fin 1)
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)) (posPart z) = deriv V (z 0) := by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)) =
        V ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
    rw [partialDeriv_apply, hcomp,
      (hV.hasDerivAt.comp_hasFDerivAt (posPart z)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).fderiv]
    simp [EuclideanSpace.single]
  have hgen_eval :
      itoGenerator (langevinDrift m γ (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)))
          (langevinSigma m γ ε) q0 z =
        (z 1 / m) * partialDeriv 0 q0 z - (deriv V (z 0) + γ * z 1) * partialDeriv 1 q0 z +
          γ * m * ε * partialDeriv 1 (partialDeriv 1 q0) z := by
    rw [hgen]
    simp only [inner_eq_sum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, posPart_apply, momPart_apply,
      gradient_apply_eq_partialDeriv, hgradV]
    have h0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    have h1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
    rw [h0, h1]
    ring
  have hp1d : ∀ y : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) y :=
    fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hmuld : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 * u 1) z :=
    (hp1d z).mul (hp1d z)
  have hsq_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1) ^ 2 / (2 * m * ε)) =
      fun y ↦ (-(2 * m * ε)⁻¹) • ((fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 * u 1) y) :=
    funext fun _ ↦ by simp; ring
  have hargd : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1) ^ 2 / (2 * m * ε)) z := by
    rw [hsq_eq]
    exact hmuld.const_smul (-(2 * m * ε)⁻¹)
  have hpd_exp : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(y 1) ^ 2 / (2 * m * ε))) z =
      -(z 1 / (m * ε)) * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) := by
    rw [partialDeriv_exp_comp 1 hargd, hsq_eq,
      partialDeriv_const_smul 1 (-(2 * m * ε)⁻¹) hmuld, smul_eq_mul,
      partialDeriv_fun_mul (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
        (g := fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) 1 (hp1d z) (hp1d z),
      partialDeriv_coord, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    field_simp [hm.ne', hε.ne']; ring
  have hq1d : DifferentiableAt ℝ (partialDeriv 1 q0) z :=
    (hq0.partialDeriv (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  have hm_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 q0 y) =
      fun y ↦ m • ((fun u : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(u 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 q0 u) y) :=
    funext fun _ ↦ by simp; ring
  have hexpq_d : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(u 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 q0 u) z :=
    hargd.exp.mul hq1d
  rw [hgen_eval, hm_eq, partialDeriv_const_smul 1 m hexpq_d, smul_eq_mul,
    partialDeriv_fun_mul
      (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(u 1) ^ 2 / (2 * m * ε)))
      (g := partialDeriv 1 q0) 1 hargd.exp hq1d, hpd_exp]
  field_simp [hm.ne', hε.ne']; ring

/-- Gauss–Green weak integral formulation for the one-dimensional hypoelliptic Langevin FEM
decomposition `q = q₀ + q₁` with mass-consistent Gaussian weight and `-V'(x)` advection. -/
theorem langevin_fem_decomposition_weak_form {m γ ε : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {s U : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {V : ℝ → ℝ} {q0 q1 w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ V (z 0)) U)
    (hq0 : ContDiffOn ℝ 2 q0 U) (hq1 : ContDiffOn ℝ 2 q1 U) (hw : ContDiffOn ℝ 1 w U)
    (hpde : ∀ z ∈ s,
      itoGenerator (langevinDrift m γ (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)))
        (langevinSigma m γ ε) (q0 + q1) z = 0)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ s,
      w y = 0 ∨ partialDeriv 1 (q0 + q1) y * outerNormal volume ⊤ s y 1 = 0) :
    (γ * ∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
        (m * partialDeriv 1 w z * partialDeriv 1 q0 z)) -
      (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
        ((z 1 / m) * partialDeriv 0 q0 z - deriv V (z 0) * partialDeriv 1 q0 z)) =
    -(γ * ∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
        (m * partialDeriv 1 w z * partialDeriv 1 q1 z)) +
      (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
        ((z 1 / m) * partialDeriv 0 q1 z - deriv V (z 0) * partialDeriv 1 q1 z)) := by
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hq : ContDiffOn ℝ 2 (q0 + q1) U := hq0.add hq1
  have hV_diff : ∀ z ∈ U, DifferentiableAt ℝ V (z 0) := fun z hz ↦ by
    let l : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ z + (t - z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hl0 : l (z 0) = z := by simp [l]
    have hld : DifferentiableAt ℝ l (z 0) :=
      (differentiableAt_const z).add
        ((differentiableAt_id.sub (differentiableAt_const (z 0))).smul_const _)
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ V (y 0)) ∘ l = V := funext fun t ↦ by
      simp [l, EuclideanSpace.single]
    have hcd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ V (y 0)) (l (z 0)) := by
      rw [hl0]
      exact (hV.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    simpa only [hcomp] using hcd.comp (z 0) hld
  have hV'_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ deriv V (z 0)) U := by
    refine ((hV.partialDeriv (m := 0) hU le_rfl (0 : Fin 2)).continuousOn).congr fun z hz ↦ ?_
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ V (y 0)) =
        V ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := rfl
    rw [partialDeriv_apply, hcomp,
      ((hV_diff z hz).hasDerivAt.comp_hasFDerivAt z
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).fderiv]
    simp [EuclideanSpace.single]
  have hexp_cd : ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(y 1) ^ 2 / (2 * m * ε))) U :=
    (((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2).neg).div_const
      (2 * m * ε)).exp).contDiffOn
  have hflux_cd : ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) U :=
    (contDiffOn_const.mul hexp_cd).mul (hq.partialDeriv (m := 1) hU (by norm_num) 1)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    (w y * (m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hF_cd : ContDiffOn ℝ 1 F U := (hw.mul hflux_cd).smul contDiffOn_const
  have hGG : ∫ z in s, spatialDiv F z = 0 := by
    rw [integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hF_cd]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hinner : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), outerNormal volume ⊤ s y⟫_ℝ =
        outerNormal volume ⊤ s y 1 := by
      rw [inner_eq_sum, Fin.sum_univ_two]
      simp [EuclideanSpace.single]
    rw [real_inner_smul_left, hinner]
    rcases hbdy y hy with h | h
    · simp [h]
    · calc
        w y * (m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) *
            outerNormal volume ⊤ s y 1
          = w y * (m * Real.exp (-(y 1) ^ 2 / (2 * m * ε))) *
              (partialDeriv 1 (q0 + q1) y * outerNormal volume ⊤ s y 1) := by ring
        _ = 0 := by rw [h, mul_zero]
  have hintA : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ 2 u U →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
          (m * partialDeriv 1 w z * partialDeriv 1 u z)) s volume := fun {u} hu ↦
    (((hexp_cd.continuousOn.mono hsub).mul
      ((continuousOn_const.mul
        ((hw.partialDeriv (m := 0) hU le_rfl 1).continuousOn.mono hsub)).mul
        ((hu.partialDeriv (m := 1) hU (by norm_num) 1).continuousOn.mono
          hsub))).integrableOn_compact hK).mono_set subset_closure
  have hintB : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ 2 u U →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
          ((z 1 / m) * partialDeriv 0 u z - deriv V (z 0) * partialDeriv 1 u z)) s volume :=
    fun {u} hu ↦
      ((((continuousOn_const.mul (hexp_cd.continuousOn.mono hsub)).mul
        (hw.continuousOn.mono hsub)).mul
        (((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn.mono
          hsub).div_const m).mul
          ((hu.partialDeriv (m := 1) hU (by norm_num) 0).continuousOn.mono hsub)).sub
          ((hV'_cont.mono hsub).mul
            ((hu.partialDeriv (m := 1) hU (by norm_num) 1).continuousOn.mono
              hsub)))).integrableOn_compact hK).mono_set subset_closure
  have hpt : ∀ z ∈ s,
      γ * spatialDiv F z =
        γ * (Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
            (m * partialDeriv 1 w z * partialDeriv 1 (q0 + q1) z)) -
          ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
            ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
              deriv V (z 0) * partialDeriv 1 (q0 + q1) z) := fun z hz ↦ by
    have hzU : z ∈ U := hsub (subset_closure hz)
    have hF0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 0) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [F, EuclideanSpace.single]
    have hF1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 1) =
        fun y ↦ w y * (m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) :=
      funext fun y ↦ by simp [F, EuclideanSpace.single]
    have hdivF : spatialDiv F z =
        partialDeriv 1 w z *
            (m * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) z) +
          w z * partialDeriv 1
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) z := by
      rw [spatialDiv_apply, Fin.sum_univ_two, hF0, hF1, partialDeriv_const, zero_add,
        partialDeriv_fun_mul 1
          ((hw.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)
          ((hflux_cd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)]
    have hsym := langevin_fem_symmetrization hm hγ hε (hV_diff z hzU)
      (hq.contDiffAt (hU.mem_nhds hzU))
    rw [hpde z hz, mul_zero] at hsym
    rw [hdivF]
    calc
      γ * (partialDeriv 1 w z *
            (m * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) z) +
          w z * partialDeriv 1
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) z)
        = γ * (Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
              (m * partialDeriv 1 w z * partialDeriv 1 (q0 + q1) z)) +
            w z * (γ * partialDeriv 1
                (fun y : EuclideanSpace ℝ (Fin 2) ↦
                  m * Real.exp (-(y 1) ^ 2 / (2 * m * ε)) * partialDeriv 1 (q0 + q1) y) z +
              ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
                ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
                  deriv V (z 0) * partialDeriv 1 (q0 + q1) z)) -
            ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
              ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
                deriv V (z 0) * partialDeriv 1 (q0 + q1) z) := by ring
      _ = γ * (Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
              (m * partialDeriv 1 w z * partialDeriv 1 (q0 + q1) z)) -
            ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
              ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
                deriv V (z 0) * partialDeriv 1 (q0 + q1) z) := by
          rw [← hsym]; ring
  have htot :
      (γ * ∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
          (m * partialDeriv 1 w z * partialDeriv 1 (q0 + q1) z)) -
        (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
          ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
            deriv V (z 0) * partialDeriv 1 (q0 + q1) z)) = 0 := by
    rw [← integral_const_mul, ← integral_sub ((hintA hq).const_mul γ) (hintB hq)]
    refine (setIntegral_congr_ae₀ hsm
      (Filter.Eventually.of_forall fun z hz ↦ (hpt z hz).symm)).trans ?_
    rw [integral_const_mul, hGG, mul_zero]
  have hsplitA :
      (∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
          (m * partialDeriv 1 w z * partialDeriv 1 (q0 + q1) z)) =
        (∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
            (m * partialDeriv 1 w z * partialDeriv 1 q0 z)) +
          (∫ z in s, Real.exp (-(z 1) ^ 2 / (2 * m * ε)) *
            (m * partialDeriv 1 w z * partialDeriv 1 q1 z)) := by
    rw [← integral_add (hintA hq0) (hintA hq1)]
    refine setIntegral_congr_ae₀ hsm (Filter.Eventually.of_forall fun z hz ↦ ?_)
    have hzU : z ∈ U := hsub (subset_closure hz)
    have hpd1 : partialDeriv 1 (q0 + q1) z = partialDeriv 1 q0 z + partialDeriv 1 q1 z :=
      partialDeriv_add 1
        ((hq0.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
        ((hq1.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
    rw [hpd1]; ring
  have hsplitB :
      (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
          ((z 1 / m) * partialDeriv 0 (q0 + q1) z -
            deriv V (z 0) * partialDeriv 1 (q0 + q1) z)) =
        (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
            ((z 1 / m) * partialDeriv 0 q0 z - deriv V (z 0) * partialDeriv 1 q0 z)) +
          (∫ z in s, ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * m * ε)) * w z *
            ((z 1 / m) * partialDeriv 0 q1 z - deriv V (z 0) * partialDeriv 1 q1 z)) := by
    rw [← integral_add (hintB hq0) (hintB hq1)]
    refine setIntegral_congr_ae₀ hsm (Filter.Eventually.of_forall fun z hz ↦ ?_)
    have hzU : z ∈ U := hsub (subset_closure hz)
    have hpd0 : partialDeriv 0 (q0 + q1) z = partialDeriv 0 q0 z + partialDeriv 0 q1 z :=
      partialDeriv_add 0
        ((hq0.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
        ((hq1.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
    have hpd1 : partialDeriv 1 (q0 + q1) z = partialDeriv 1 q0 z + partialDeriv 1 q1 z :=
      partialDeriv_add 1
        ((hq0.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
        ((hq1.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
    rw [hpd0, hpd1]; ring
  rw [hsplitA, hsplitB] at htot
  linarith

/-- Literal matrix-form left-hand side of the symmetrized 1D Langevin FEM equation with `+ V'(x)`
in the advection vector instead of `- V'(x)`. -/
def literalFem6Lhs (m γ ε : ℝ) (V : ℝ → ℝ) (q0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  γ * partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      m * Real.exp (-(y 1) ^ 2 / (2 * ε)) * partialDeriv 1 q0 y) z +
    ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * ε)) *
      ((z 1 / m) * partialDeriv 0 q0 z + deriv V (z 0) * partialDeriv 1 q0 z)

theorem literalFem6Lhs_def (m γ ε : ℝ) (V : ℝ → ℝ) (q0 : EuclideanSpace ℝ (Fin 2) → ℝ) :
    literalFem6Lhs m γ ε V q0 = fun z ↦
      γ * partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          m * Real.exp (-(y 1) ^ 2 / (2 * ε)) * partialDeriv 1 q0 y) z +
        ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * ε)) *
          ((z 1 / m) * partialDeriv 0 q0 z + deriv V (z 0) * partialDeriv 1 q0 z) := by
  ext z; rw [literalFem6Lhs]

@[simp, grind =]
theorem literalFem6Lhs_apply (m γ ε : ℝ) (V : ℝ → ℝ) (q0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    literalFem6Lhs m γ ε V q0 z =
      γ * partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          m * Real.exp (-(y 1) ^ 2 / (2 * ε)) * partialDeriv 1 q0 y) z +
        ε⁻¹ * Real.exp (-(z 1) ^ 2 / (2 * ε)) *
          ((z 1 / m) * partialDeriv 0 q0 z + deriv V (z 0) * partialDeriv 1 q0 z) := by
  rw [literalFem6Lhs]

/-- Counterexample to the `+ V'(x)` sign in the literal matrix form of the 1D Langevin FEM
equation: even at unit mass `m = 1`, with `γ = 1`, `ε = 1`, `V(x) = x²/2`, `q₀(x, p) = p`, and
`z = (1, 0)`, the true weighted generator evaluates to `-1` while the literal formula gives `+1`. -/
theorem erratum_fem6_sign_flip :
    (1 : ℝ)⁻¹ * Real.exp (-((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) ^ 2 / (2 * 1 * 1)) *
        itoGenerator
          (langevinDrift 1 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (u 0) ^ 2))
          (langevinSigma 1 1 1) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
          (EuclideanSpace.single 0 1) ≠
      literalFem6Lhs 1 1 1 (fun x ↦ (1 / 2 : ℝ) * x ^ 2) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.single 0 1) := by
  let z0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let q0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
  have hz0_0 : z0 0 = 1 := by simp [z0, EuclideanSpace.single]
  have hz0_1 : z0 1 = 0 := by simp [z0, EuclideanSpace.single]
  have hVd : deriv V 1 = 1 := by
    have h : HasDerivAt V 1 1 := by
      simpa [V] using (hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)
    exact h.deriv
  have hq0_0 : partialDeriv 0 q0 z0 = 0 := by
    simpa [q0] using partialDeriv_coord (d := 2) 0 1 z0
  have hq0_1 : partialDeriv 1 q0 = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
    simpa [q0] using partialDeriv_coord (d := 2) 1 1 y
  have hsym := langevin_fem_symmetrization (m := 1) (γ := 1) (ε := 1) (V := V) (q0 := q0)
    (z := z0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hz0_0]; exact ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)).differentiableAt)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hflux0 : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ) * Real.exp (-(y 1) ^ 2 / (2 * 1 * 1)) * partialDeriv 1 q0 y) z0 = 0 := by
    have hp1d : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) z0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have harg_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1) ^ 2 / 2) =
        fun y ↦ (-(1 / 2 : ℝ)) • ((fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 * u 1) y) :=
      funext fun _ ↦ by simp; ring
    have hmuld : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 * u 1) z0 :=
      hp1d.mul hp1d
    have hargd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1) ^ 2 / 2) z0 := by
      rw [harg_eq]
      exact hmuld.const_smul (-(1 / 2 : ℝ))
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 : ℝ) * Real.exp (-(y 1) ^ 2 / (2 * 1 * 1)) * partialDeriv 1 q0 y) =
        fun y ↦ Real.exp (-(y 1) ^ 2 / 2) from funext fun y ↦ by rw [hq0_1]; norm_num,
      partialDeriv_exp_comp 1 hargd0,
      harg_eq, partialDeriv_const_smul 1 (-(1 / 2 : ℝ)) hmuld, smul_eq_mul,
      partialDeriv_fun_mul (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
        (g := fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) 1 hp1d hp1d, hz0_1]
    ring
  have hlhs : (1 : ℝ)⁻¹ * Real.exp (-(z0 1) ^ 2 / (2 * 1 * 1)) *
      itoGenerator (langevinDrift 1 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)))
        (langevinSigma 1 1 1) q0 z0 = -1 := by
    rw [hsym, hflux0, hq0_0, hq0_1, hz0_0, hz0_1, hVd]; norm_num
  have hrhs : literalFem6Lhs 1 1 1 V q0 z0 = 1 := by
    have hflux0' : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℝ) * Real.exp (-(y 1) ^ 2 / (2 * 1)) * partialDeriv 1 q0 y) z0 = 0 := by
      simpa using hflux0
    rw [literalFem6Lhs_apply, hflux0', hq0_0, hq0_1, hz0_0, hz0_1, hVd]
    norm_num
  change (1 : ℝ)⁻¹ * Real.exp (-(z0 1) ^ 2 / (2 * 1 * 1)) *
      itoGenerator (langevinDrift 1 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ V (u 0)))
        (langevinSigma 1 1 1) q0 z0 ≠ literalFem6Lhs 1 1 1 V q0 z0
  rw [hlhs, hrhs]; norm_num

end Papers.arxiv_2305_17112

end
end
