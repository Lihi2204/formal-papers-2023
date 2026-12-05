module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Kinetic Energy, Quadratic Expansion, and Momentum Projection

Formalizes the first half of Section 3.1 of Talamucci's paper `arXiv:2305.17136v1`: ambient and
Lagrangian kinetic energy, restricted
kinetic energy `T^*`, and the Lagrangian projection identity
`\dot{Q} \cdot \partial_{q_j} X = \mathcal{D}_j T` along with `\label{qxr}`.

## Main declarations

- `Papers.arxiv_2305_17136.ambientKineticEnergy`,
  `Papers.arxiv_2305_17136.lagrangianKineticEnergy`,
  `Papers.arxiv_2305_17136.metricCoeff`, `Papers.arxiv_2305_17136.gyroCoeff`,
  `Papers.arxiv_2305_17136.scalarKineticCoeff`:
  kinetic energy `T` and metric/gyroscopic/scalar coefficients.
- `Papers.arxiv_2305_17136.restrictedFn`,
  `Papers.arxiv_2305_17136.restrictedKineticEnergy`,
  `Papers.arxiv_2305_17136.restrictedKineticEnergy_eq_quadratic`:
  restricted kinetic energy `T^*` and quadratic expansion.
- `Papers.arxiv_2305_17136.dotProduct_deriv_momentum_posParamPartial_eq_lagrangianDeriv`,
  `Papers.arxiv_2305_17136.dotProduct_deriv_momentum_nncTangentVec_eq`:
  Lagrangian projection identity and `\label{qxr}`.

## Source correspondence

`nonolesempi.tex`, Section 3.1 (lines 1129–1199).

## Formalization Notes

- `nonolesempi.tex:1132`: prose formula `T = \sum_{i=1}^N m_i \dot{\mathbf{x}}_i^2` omits the
  factor `1/2` (present in `\label{encindef}` at line 1135 and `\label{tquadr}` at line 1476).
- `nonolesempi.tex:1166-1167`: `\alpha_1, \dots, \alpha_k` take `(\dot{q}_1, \dots, \dot{q}_m)`
  (not `\dot{q}_n`).
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section KineticEnergyAndProjection

variable {D n m κ : ℕ}

/-- Ambient kinetic energy `T = \frac{1}{2} Q \cdot \dot{X} = \frac{1}{2} \sum_a m_a v_a^2`. -/
noncomputable def ambientKineticEnergy (m v : Fin D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (linearMomentum m v) v

theorem ambientKineticEnergy_def (m v : Fin D → ℝ) :
    ambientKineticEnergy m v = (1 / 2 : ℝ) * dotProduct (linearMomentum m v) v := by rfl

@[simp] theorem ambientKineticEnergy_apply (m v : Fin D → ℝ) :
    ambientKineticEnergy m v = (1 / 2 : ℝ) * ∑ a : Fin D, m a * v a ^ 2 := by
  simp only [ambientKineticEnergy_def, dotProduct, linearMomentum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ by ring)

/-- Lagrangian kinetic energy `T(q, \dot{q}, t) = \frac{1}{2} Q \cdot \dot{X}(q, \dot{q}, t)`. -/
noncomputable def lagrangianKineticEnergy (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ambientKineticEnergy m (lagrangianVel X q v t)

theorem lagrangianKineticEnergy_def (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianKineticEnergy m X q v t = ambientKineticEnergy m (lagrangianVel X q v t) := by rfl

@[simp] theorem lagrangianKineticEnergy_apply (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianKineticEnergy m X q v t =
      (1 / 2 : ℝ) * ∑ a : Fin D, m a * (lagrangianVel X q v t a) ^ 2 := by
  rw [lagrangianKineticEnergy_def, ambientKineticEnergy_apply]

/-- Riemannian mass-metric coefficients
`g_{i,j}(q, t) = \partial_{q_i} X^{(M)} \cdot \partial_{q_j} X`. -/
noncomputable def metricCoeff (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i j : Fin n) : ℝ :=
  dotProduct (linearMomentum m (posParamPartial X q t i)) (posParamPartial X q t j)

@[simp] theorem metricCoeff_apply (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    metricCoeff m X q t i j =
      dotProduct (linearMomentum m (posParamPartial X q t i)) (posParamPartial X q t j) := by rfl

/-- Symmetry of the mass-metric matrix `g_{i,j} = g_{j,i}`. -/
theorem metricCoeff_symm (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    metricCoeff m X q t i j = metricCoeff m X q t j i := by
  simp only [metricCoeff_apply, dotProduct, linearMomentum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Linear velocity-time coupling coefficients
`b_i(q, t) = \partial_{q_i} X^{(M)} \cdot \partial_t X`. -/
noncomputable def gyroCoeff (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  dotProduct (linearMomentum m (posParamPartial X q t i)) (timeParamPartial X q t)

@[simp] theorem gyroCoeff_apply (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    gyroCoeff m X q t i =
      dotProduct (linearMomentum m (posParamPartial X q t i)) (timeParamPartial X q t) := by rfl

/-- Purely configuration-time kinetic energy coefficient
`c(q, t) = \frac{1}{2} \partial_t X^{(M)} \cdot \partial_t X`. -/
noncomputable def scalarKineticCoeff (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (linearMomentum m (timeParamPartial X q t)) (timeParamPartial X q t)

@[simp] theorem scalarKineticCoeff_apply (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) :
    scalarKineticCoeff m X q t =
      (1 / 2 : ℝ) *
        dotProduct (linearMomentum m (timeParamPartial X q t)) (timeParamPartial X q t) := by rfl

/-- Quadratic expansion of kinetic energy
`T = \frac{1}{2}\sum_{i,j} g_{i,j} v_i v_j + \sum_i b_i v_i + c`. -/
theorem lagrangianKineticEnergy_eq_quadratic
    (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianKineticEnergy m X q v t =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, metricCoeff m X q t i j * v i * v j +
        ∑ i : Fin n, gyroCoeff m X q t i * v i + scalarKineticCoeff m X q t := by
  simp only [lagrangianKineticEnergy_apply, lagrangianVel_apply, metricCoeff_apply,
    gyroCoeff_apply, scalarKineticCoeff_apply, dotProduct, linearMomentum_apply]
  have hsq : ∀ a : Fin D,
      m a * (∑ i : Fin n, posParamPartial X q t i a * v i + timeParamPartial X q t a) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n,
        m a * posParamPartial X q t i a * posParamPartial X q t j a * v i * v j) +
      2 * (∑ i : Fin n, m a * posParamPartial X q t i a * timeParamPartial X q t a * v i) +
      m a * timeParamPartial X q t a * timeParamPartial X q t a := fun a ↦ by
    have hsum : (∑ i : Fin n, posParamPartial X q t i a * v i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          posParamPartial X q t i a * v i * (posParamPartial X q t j a * v j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [add_sq, hsum]
    simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · ring
  simp only [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a i ↦ ∑ j : Fin n,
      m a * posParamPartial X q t i a * posParamPartial X q t j a * v i * v j)]
  have hswap1 :
      (∑ i : Fin n, ∑ a : Fin D, ∑ j : Fin n,
        m a * posParamPartial X q t i a * posParamPartial X q t j a * v i * v j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ a : Fin D, m a * posParamPartial X q t i a * posParamPartial X q t j a) * v i * v j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_mul]
  have hswap2 :
      (∑ a : Fin D, ∑ i : Fin n,
        m a * posParamPartial X q t i a * timeParamPartial X q t a * v i) =
      ∑ i : Fin n,
        (∑ a : Fin D, m a * posParamPartial X q t i a * timeParamPartial X q t a) * v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap1, hswap2]
  simp only [Finset.sum_mul]
  ring

/-- Generic constraint-restricted Lagrangian/function
`T^*(q, v_m, t) = T(q, (v_m, \alpha(q, v_m, t)), t)`. -/
def restrictedFn (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) : ℝ :=
  T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t

theorem restrictedFn_def (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedFn T α q v_m t = T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by rfl

@[simp] theorem restrictedFn_apply (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedFn T α q v_m t = T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by rfl

/-- Restricted kinetic energy
`T^*(q, v_m, t) = ambientKineticEnergy mMass (explicitVel X \alpha q v_m t)`. -/
noncomputable def restrictedKineticEnergy (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) : ℝ :=
  ambientKineticEnergy mMass (explicitVel X α q v_m t)

theorem restrictedKineticEnergy_def (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedKineticEnergy mMass X α q v_m t =
      ambientKineticEnergy mMass (explicitVel X α q v_m t) := by rfl

@[simp] theorem restrictedKineticEnergy_eq_restrictedFn (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedKineticEnergy mMass X α q v_m t =
      restrictedFn (lagrangianKineticEnergy mMass X) α q v_m t := by
  rw [restrictedKineticEnergy_def, restrictedFn_apply, lagrangianKineticEnergy_def,
    explicitVel_def]

/-- Explicit expansion of `T^*` in metric, gyroscopic, and scalar coefficients. -/
theorem restrictedKineticEnergy_eq_quadratic (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedKineticEnergy mMass X α q v_m t =
      (1 / 2 : ℝ) *
        (∑ r : Fin m, ∑ s : Fin m,
          metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.castAdd κ s) * v_m r * v_m s +
          ∑ ν : Fin κ, ∑ μ : Fin κ,
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
              α ν q v_m t * α μ q v_m t) +
        ∑ r : Fin m, ∑ ν : Fin κ,
          metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) *
            v_m r * α ν q v_m t +
        ∑ r : Fin m, gyroCoeff mMass X q t (Fin.castAdd κ r) * v_m r +
        ∑ ν : Fin κ, gyroCoeff mMass X q t (Fin.natAdd m ν) * α ν q v_m t +
        scalarKineticCoeff mMass X q t := by
  rw [restrictedKineticEnergy_eq_restrictedFn, restrictedFn_apply,
    lagrangianKineticEnergy_eq_quadratic]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib]
  have hcross :
      (∑ ν : Fin κ, ∑ r : Fin m,
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) * α ν q v_m t * v_m r) =
      ∑ r : Fin m, ∑ ν : Fin κ,
        metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) * v_m r * α ν q v_m t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [metricCoeff_symm]
    ring
  rw [hcross]
  ring

/-- Velocity partial derivative of `lagrangianKineticEnergy m X`:
`\partial_{\dot{q}_j} T = m \dot{X} \cdot \partial_{q_j} X = Q \cdot \partial_{q_j} X`. -/
theorem velPartial_lagrangianKineticEnergy
    (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    velPartial j (lagrangianKineticEnergy m X) q v t =
      dotProduct (linearMomentum m (lagrangianVel X q v t)) (posParamPartial X q t j) := by
  rw [velPartial_apply]
  have hfun : (fun v' ↦ lagrangianKineticEnergy m X q v' t) =
      fun v' ↦ (1 / 2 : ℝ) * ∑ a : Fin D,
        m a * (lagrangianVel X q v' t a * lagrangianVel X q v' t a) := by
    ext v'; rw [lagrangianKineticEnergy_apply]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [sq])
  rw [hfun, partialDeriv_const_mul]
  have hLv : ∀ a : Fin D, DifferentiableAt ℝ (fun v' ↦ lagrangianVel X q v' t a) v := fun a ↦ by
    have hL : (fun v' ↦ lagrangianVel X q v' t a) =
        fun v' ↦ ∑ i : Fin n, posParamPartial X q t i a * v' i + timeParamPartial X q t a := by
      ext v'; exact lagrangianVel_apply X q v' t a
    rw [hL]
    exact (DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.const_mul
        (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id v) i) _).add
      (differentiableAt_const _)
  have hterm : ∀ a : Fin D,
      DifferentiableAt ℝ
        (fun v' ↦ m a * (lagrangianVel X q v' t a * lagrangianVel X q v' t a)) v :=
    fun a ↦ ((hLv a).fun_mul (hLv a)).const_mul _
  rw [partialDeriv_finset_sum Finset.univ j (fun a _ ↦ hterm a), dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialDeriv_const_mul,
    partialDeriv_mul j (hLv a) (hLv a)]
  have hpdL : partialDeriv j (fun v' ↦ lagrangianVel X q v' t a) v = posParamPartial X q t j a := by
    have hL : (fun v' ↦ lagrangianVel X q v' t a) =
        fun v' ↦ ∑ i : Fin n, posParamPartial X q t i a * v' i + timeParamPartial X q t a := by
      ext v'; exact lagrangianVel_apply X q v' t a
    have ht : ∀ i : Fin n,
        DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ posParamPartial X q t i a * v' i) v :=
      fun i ↦ DifferentiableAt.const_mul
        (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id v) i) _
    rw [hL,
      partialDeriv_add (f := fun v' ↦ ∑ i : Fin n, posParamPartial X q t i a * v' i)
        (g := fun _ ↦ timeParamPartial X q t a)
        j (DifferentiableAt.fun_sum fun i _ ↦ ht i) (differentiableAt_const _),
      partialDeriv_const, add_zero, partialDeriv_finset_sum Finset.univ j (fun i _ ↦ ht i),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ by
        rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hij.symm, mul_zero],
      partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  rw [hpdL, linearMomentum_apply]
  ring

private lemma totalTimeJet_param_eq_lagrangianVel
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (a : Fin D) (q v : Fin n → ℝ) (t : ℝ) :
    totalTimeJet (fun q' s ↦ X q' s a) q v t = lagrangianVel X q v t a := by
  rw [totalTimeJet_apply, lagrangianVel_apply]
  simp only [posParamPartial_apply, timeParamPartial_apply]

private lemma deriv_posParamPartial_eq_posPartial_lagrangianVel
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : DifferentiableAt ℝ q t) (j : Fin n) (a : Fin D) :
    deriv (fun s ↦ posParamPartial X (q s) s j a) t =
      partialDeriv j (fun q' ↦ lagrangianVel X q' (deriv q t) t a) (q t) := by
  have hjet := deriv_posPartial_eq_posPartial_totalTimeJet (f := fun q' s ↦ X q' s a) j (hX a) hq
  have h1 : (fun s ↦ partialDeriv j (fun q' ↦ X q' s a) (q s)) =
      fun s ↦ posParamPartial X (q s) s j a := by
    ext s; exact (posParamPartial_apply X (q s) s j a).symm
  have h2 : posPartial j (totalTimeJet (fun q' s ↦ X q' s a)) (q t) (deriv q t) t =
      partialDeriv j (fun q' ↦ lagrangianVel X q' (deriv q t) t a) (q t) := by
    rw [posPartial_apply]
    congr 1
    ext q'
    exact totalTimeJet_param_eq_lagrangianVel X a q' (deriv q t) t
  rwa [h1, h2] at hjet

private lemma differentiableAt_lagrangianVel_pos
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : Fin n → ℝ} (v : Fin n → ℝ) {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q, t))
    (a : Fin D) :
    DifferentiableAt ℝ (fun q' ↦ lagrangianVel X q' v t a) q := by
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ X p.1 p.2 a
  have hgev : ∀ᶠ p in 𝓝 (q, t), DifferentiableAt ℝ g p :=
    ((hX a).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hslice_diff : ∀ e : (Fin n → ℝ) × ℝ,
      DifferentiableAt ℝ (fun q' ↦ fderiv ℝ g (q', t) e) q := fun e ↦ by
    rw [show (fun q' ↦ fderiv ℝ g (q', t) e) =
      (fun p ↦ fderiv ℝ g p e) ∘ (fun q' ↦ (q', t)) from rfl]
    exact DifferentiableAt.comp (f := fun q' : Fin n → ℝ ↦ (q', t)) q
      (((hX a).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
        (differentiableAt_const _))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t).differentiableAt
  have hpos_ev : ∀ i : Fin n,
      (fun q' ↦ posParamPartial X q' t i a) =ᶠ[𝓝 q]
        fun q' ↦ fderiv ℝ g (q', t) (Pi.single i 1, 0) := fun i ↦
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hgev).mono fun q' hq' ↦ by
      dsimp only
      rw [posParamPartial_apply, partialDeriv_apply]
      simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single i 1))
        (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, t)) q' hq'.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) q' t)).fderiv
  have htime_ev :
      (fun q' ↦ timeParamPartial X q' t a) =ᶠ[𝓝 q]
        fun q' ↦ fderiv ℝ g (q', t) (0, 1) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hgev).mono fun q' hq' ↦ by
      dsimp only
      rw [timeParamPartial_apply]
      simpa [Function.comp_def] using (HasFDerivAt.comp (f := fun s : ℝ ↦ (q', s)) t
        hq'.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) q' t)).hasDerivAt.deriv
  have hsum : DifferentiableAt ℝ
      (fun q' ↦ ∑ i : Fin n, posParamPartial X q' t i a * v i) q :=
    DifferentiableAt.fun_sum fun i _ ↦
      ((hslice_diff (Pi.single i 1, 0)).congr_of_eventuallyEq (hpos_ev i)).mul_const (v i)
  have htm : DifferentiableAt ℝ (fun q' ↦ timeParamPartial X q' t a) q :=
    (hslice_diff (0, 1)).congr_of_eventuallyEq htime_ev
  have hfun : (fun q' ↦ lagrangianVel X q' v t a) =
      fun q' ↦ (∑ i : Fin n, posParamPartial X q' t i a * v i) + timeParamPartial X q' t a := by
    ext q'; exact lagrangianVel_apply X q' v t a
  rw [hfun]
  exact hsum.fun_add htm

private lemma differentiableAt_posParamPartial_curve
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : DifferentiableAt ℝ q t) (j : Fin n) :
    DifferentiableAt ℝ (fun s ↦ posParamPartial X (q s) s j) t := by
  rw [differentiableAt_pi]
  intro a
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ X p.1 p.2 a
  have hgev : ∀ᶠ p in 𝓝 (q t, t), DifferentiableAt ℝ g p :=
    ((hX a).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hcurve_ev : (fun s ↦ posParamPartial X (q s) s j a) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (q s, s) (Pi.single j 1, 0) :=
    ((hq.continuousAt.prodMk continuousAt_id).tendsto.eventually hgev).mono fun s hs ↦ by
      dsimp only
      rw [posParamPartial_apply, partialDeriv_apply]
      simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single j 1))
        (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, s)) (q s) hs.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q s) s)).fderiv
  have hfd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g (q s, s) (Pi.single j 1, 0)) t :=
    DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, s)) t
      ((((hX a).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
      (hq.prodMk differentiableAt_id)
  exact hfd.congr_of_eventuallyEq hcurve_ev

private lemma differentiableAt_lagrangianVel_curve
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    DifferentiableAt ℝ (fun s ↦ lagrangianVel X (q s) (deriv q s) s) t := by
  rw [differentiableAt_pi]
  intro a
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ X p.1 p.2 a
  have hgev : ∀ᶠ p in 𝓝 (q t, t), DifferentiableAt ℝ g p :=
    ((hX a).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have htime_ev : (fun s ↦ timeParamPartial X (q s) s a) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (q s, s) (0, 1) :=
    ((hq.continuousAt.prodMk continuousAt_id).tendsto.eventually hgev).mono fun s hs ↦ by
      dsimp only; rw [timeParamPartial_apply]
      simpa [Function.comp_def] using (HasFDerivAt.comp (f := fun τ : ℝ ↦ (q s, τ)) s
        hs.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q s) s)).hasDerivAt.deriv
  have hfd_time : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g (q s, s) (0, 1)) t :=
    DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, s)) t
      ((((hX a).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
      (hq.prodMk differentiableAt_id)
  have htime : DifferentiableAt ℝ (fun s ↦ timeParamPartial X (q s) s a) t :=
    hfd_time.congr_of_eventuallyEq htime_ev
  have hpos : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ posParamPartial X (q s) s i a) t :=
    fun i ↦ differentiableAt_pi.mp (differentiableAt_posParamPartial_curve X hX hq i) a
  have hfun : (fun s ↦ lagrangianVel X (q s) (deriv q s) s a) =
      fun s ↦ (∑ i : Fin n, posParamPartial X (q s) s i a * deriv q s i) +
        timeParamPartial X (q s) s a := by
    ext s; exact lagrangianVel_apply X (q s) (deriv q s) s a
  rw [hfun]
  exact (DifferentiableAt.fun_sum fun i _ ↦
    (hpos i).fun_mul (differentiableAt_pi.mp hdq i)).fun_add htime

/-- Configuration partial derivative of `lagrangianKineticEnergy` equals the pairing of
momentum with `\frac{d}{dt} \partial_{q_j} X`. -/
theorem posPartial_lagrangianKineticEnergy
    (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : DifferentiableAt ℝ q t) (j : Fin n) :
    posPartial j (lagrangianKineticEnergy m X) (q t) (deriv q t) t =
      dotProduct (linearMomentum m (lagrangianVel X (q t) (deriv q t) t))
        (deriv (fun s ↦ posParamPartial X (q s) s j) t) := by
  rw [posPartial_apply]
  have hfun : (fun q' ↦ lagrangianKineticEnergy m X q' (deriv q t) t) =
      fun q' ↦ (1 / 2 : ℝ) * ∑ a : Fin D,
        m a * (lagrangianVel X q' (deriv q t) t a * lagrangianVel X q' (deriv q t) t a) := by
    ext q'; rw [lagrangianKineticEnergy_apply]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [sq])
  rw [hfun, partialDeriv_const_mul]
  have hLq : ∀ a : Fin D, DifferentiableAt ℝ (fun q' ↦ lagrangianVel X q' (deriv q t) t a) (q t) :=
    fun a ↦ differentiableAt_lagrangianVel_pos X (deriv q t) hX a
  have hterm : ∀ a : Fin D,
      DifferentiableAt ℝ
        (fun q' ↦ m a * (lagrangianVel X q' (deriv q t) t a * lagrangianVel X q' (deriv q t) t a))
        (q t) :=
    fun a ↦ ((hLq a).fun_mul (hLq a)).const_mul _
  rw [partialDeriv_finset_sum Finset.univ j (fun a _ ↦ hterm a), dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialDeriv_const_mul, partialDeriv_mul j (hLq a) (hLq a),
    ← deriv_posParamPartial_eq_posPartial_lagrangianVel X hX hq j a,
    deriv_coord_apply (differentiableAt_posParamPartial_curve X hX hq j) a,
    linearMomentum_apply]
  ring

/-- Fundamental Lagrangian kinetic-energy projection identity:
`\dot{Q} \cdot \partial_{q_j} X = \frac{d}{dt}\frac{\partial T}{\partial \dot{q}_j} -
\frac{\partial T}{\partial q_j}`. -/
theorem dotProduct_deriv_momentum_posParamPartial_eq_lagrangianDeriv
    (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : DifferentiableAt ℝ (deriv q) t) (j : Fin n) :
    dotProduct (deriv (fun s ↦ linearMomentum m (deriv (fun τ ↦ X (q τ) τ) s)) t)
        (posParamPartial X (q t) t j) =
      lagrangianDeriv j (lagrangianKineticEnergy m X) q t := by
  have hev_vel :
      (fun s ↦ deriv (fun τ ↦ X (q τ) τ) s) =ᶠ[𝓝 t]
        fun s ↦ lagrangianVel X (q s) (deriv q s) s := by
    have hXev : ∀ᶠ s in 𝓝 t, ∀ a : Fin D,
        DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q s, s) := by
      rw [Filter.eventually_all]
      intro a
      exact (hq.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto.eventually
        (((hX a).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num))
    exact (hXev.and hq).mono fun s ⟨hXs, hqs⟩ ↦ deriv_param_eq_lagrangianVel X hXs hqs
  have hev_mom :
      (fun s ↦ linearMomentum m (deriv (fun τ ↦ X (q τ) τ) s)) =ᶠ[𝓝 t]
        fun s ↦ linearMomentum m (lagrangianVel X (q s) (deriv q s) s) :=
    hev_vel.mono fun s hs ↦ congrArg (linearMomentum m) hs
  rw [hev_mom.deriv_eq, lagrangianDeriv_apply, posPartial_lagrangianKineticEnergy m X hX
    hq.self_of_nhds j]
  have hvel_curve :
      (fun s ↦ velPartial j (lagrangianKineticEnergy m X) (q s) (deriv q s) s) =
        fun s ↦ dotProduct (linearMomentum m (lagrangianVel X (q s) (deriv q s) s))
          (posParamPartial X (q s) s j) :=
    funext fun s ↦ velPartial_lagrangianKineticEnergy m X (q s) (deriv q s) s j
  have hmom_diff :
      DifferentiableAt ℝ (fun s ↦ linearMomentum m (lagrangianVel X (q s) (deriv q s) s)) t := by
    rw [differentiableAt_pi]
    intro a
    have hfun : (fun s ↦ linearMomentum m (lagrangianVel X (q s) (deriv q s) s) a) =
        fun s ↦ m a * lagrangianVel X (q s) (deriv q s) s a := by
      ext s; exact linearMomentum_apply m (lagrangianVel X (q s) (deriv q s) s) a
    rw [hfun]
    exact (differentiableAt_pi.mp (differentiableAt_lagrangianVel_curve X hX
      hq.self_of_nhds hdq) a).const_mul _
  have hpos_diff : DifferentiableAt ℝ (fun s ↦ posParamPartial X (q s) s j) t :=
    differentiableAt_posParamPartial_curve X hX hq.self_of_nhds j
  rw [hvel_curve, deriv_dotProduct hmom_diff hpos_diff]
  ring

/-- Projection of `\dot{Q}` along `nncTangentVec X \alpha` in terms of Lagrangian derivatives of
`T`. -/
theorem dotProduct_deriv_momentum_nncTangentVec_eq
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : DifferentiableAt ℝ (deriv q) t) (r : Fin m) :
    dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t)
        (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) =
      lagrangianDeriv (Fin.castAdd κ r) (lagrangianKineticEnergy mMass X) q t +
        ∑ ν : Fin κ,
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            lagrangianDeriv (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X) q t := by
  simp only [dotProduct, nncTangentVec_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact dotProduct_deriv_momentum_posParamPartial_eq_lagrangianDeriv mMass X hX hq hdq
      (Fin.castAdd κ r)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← dotProduct_deriv_momentum_posParamPartial_eq_lagrangianDeriv mMass X hX hq hdq
      (Fin.natAdd m ν), dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring

/-- Smoothness (`C^2`) of `lagrangianKineticEnergy` when `X` is `C^3`. -/
theorem contDiffAt_lagrangianKineticEnergy
    (m : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t)) :
    ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      lagrangianKineticEnergy m X p.1 p.2.1 p.2.2) (q t, deriv q t, t) := by
  have hvel_cd : ∀ a : Fin D, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ lagrangianVel X p.1 p.2.1 p.2.2 a)
      (q t, deriv q t, t) := fun a ↦ by
    let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ X p.1 p.2 a
    have hqt : ContDiff ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ (p.1, p.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hpos : ∀ i : Fin n, ContDiffAt ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ posParamPartial X p.1 p.2.2 i a)
        (q t, deriv q t, t) := fun i ↦ by
      have hev : (fun p : (Fin n → ℝ) × ℝ ↦ posParamPartial X p.1 p.2 i a) =ᶠ[𝓝 (q t, t)]
          fun p ↦ fderiv ℝ g p (Pi.single i 1, 0) :=
        (((hX a).eventually (by norm_num)).mono fun _ hp ↦
          hp.differentiableAt (by norm_num)).mono fun ⟨q', s'⟩ hp ↦ by
            dsimp only
            rw [posParamPartial_apply, partialDeriv_apply]
            simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single i 1))
              (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, s')) q' hp.hasFDerivAt
                (hasFDerivAt_prodMk_left (𝕜 := ℝ) q' s')).fderiv
      have hfd : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p (Pi.single i 1, 0))
          (q t, t) :=
        ((hX a).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      exact (hfd.congr_of_eventuallyEq hev).comp (q t, deriv q t, t) hqt.contDiffAt
    have htime : ContDiffAt ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ timeParamPartial X p.1 p.2.2 a)
        (q t, deriv q t, t) := by
      have hev : (fun p : (Fin n → ℝ) × ℝ ↦ timeParamPartial X p.1 p.2 a) =ᶠ[𝓝 (q t, t)]
          fun p ↦ fderiv ℝ g p (0, 1) :=
        (((hX a).eventually (by norm_num)).mono fun _ hp ↦
          hp.differentiableAt (by norm_num)).mono fun ⟨q', s'⟩ hp ↦ by
            dsimp only
            rw [timeParamPartial_apply]
            simpa [Function.comp_def] using (HasFDerivAt.comp (f := fun s : ℝ ↦ (q', s)) s'
              hp.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) q' s')).hasDerivAt.deriv
      have hfd : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p (0, 1)) (q t, t) :=
        ((hX a).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      exact (hfd.congr_of_eventuallyEq hev).comp (q t, deriv q t, t) hqt.contDiffAt
    have hsum : ContDiffAt ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
          ∑ i : Fin n, posParamPartial X p.1 p.2.2 i a * p.2.1 i)
        (q t, deriv q t, t) :=
      ContDiffAt.sum fun i _ ↦ (hpos i).mul
        (((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp
          (contDiff_fst.comp contDiff_snd)).contDiffAt)
    have hvel_eq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
        lagrangianVel X p.1 p.2.1 p.2.2 a) =
        fun p ↦ (∑ i : Fin n, posParamPartial X p.1 p.2.2 i a * p.2.1 i) +
          timeParamPartial X p.1 p.2.2 a := by
      ext p; exact lagrangianVel_apply X p.1 p.2.1 p.2.2 a
    rw [hvel_eq]
    exact hsum.add htime
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      lagrangianKineticEnergy m X p.1 p.2.1 p.2.2) =
      fun p ↦ (1 / 2 : ℝ) * ∑ a : Fin D, m a * (lagrangianVel X p.1 p.2.1 p.2.2 a) ^ 2 := by
    ext p; exact lagrangianKineticEnergy_apply m X p.1 p.2.1 p.2.2
  rw [hfun]
  exact contDiffAt_const.mul (ContDiffAt.sum fun a _ ↦ contDiffAt_const.mul ((hvel_cd a).pow 2))

end KineticEnergyAndProjection

end Papers.arxiv_2305_17136
