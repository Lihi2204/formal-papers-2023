module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.KeplerModel
public import Papers.arxiv_2311_15746.NonholonomicHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Almost Poisson Bracket and Heisenberg Constraint Bridges

Formalization of the nonholonomic almost Poisson operator field and bracket on
$\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$, trajectory evolution and conservation laws, and the
Cartesian and cylindrical Heisenberg constraint coefficients together with their geometric bridges
to `Heisenberg.vecX`, `Heisenberg.vecY`, `HeisenbergKepler.tauForm`, and
`TauCeti.Nil.horizontalDistribution`.

## Main declarations

- **Almost Poisson bracket & conservation** (`Papers.arxiv_2311_15746.Nonholonomic`):
  `frameDeriv_comp_joinQP`, `nonholonomicOperatorField`,
  `mulVec_nonholonomicOperatorField_castAdd_castAdd`,
  `mulVec_nonholonomicOperatorField_castAdd_natAdd`, `mulVec_nonholonomicOperatorField_natAdd`,
  `almostPoissonBracket`, `almostPoissonBracket_eq_sum`,
  `isSkewSymmetricOperatorField_nonholonomicOperatorField`, `almostPoissonBracket_swap`,
  `almostPoissonBracket_self`, `almostPoissonBracket_add_left`, `almostPoissonBracket_add_right`,
  `almostPoissonBracket_const_mul_left`, `almostPoissonBracket_const_mul_right`,
  `almostPoissonBracket_mul_left`, `almostPoissonBracket_mul_right`,
  `isNonholonomicHamiltonAutoOn_iff_hasDerivAt_noncanonicalHamiltonianVec`,
  `hasDerivAt_comp_almostPoissonBracket`,
  `comp_eq_of_isNonholonomicHamiltonAutoOn_of_almostPoissonBracket_eq_zero`,
  `almostPoissonBracket_eq_zero_of_isNonholonomicHamiltonAutoOn_of_const`,
  `almostPoissonBracket_eq_zero_iff_const_of_isNonholonomicHamiltonAutoOn`.
- **Heisenberg constraints & geometric bridges** (`Papers.arxiv_2311_15746.HeisenbergKepler`):
  `heisenbergCartConstraint`, `heisenbergCylConstraint`, `frameVector_3_eval`,
  `frameVector_heisenbergCartConstraint_zero`, `frameVector_heisenbergCartConstraint_one`,
  `constraintForm_heisenbergCartConstraint`, `frameDeriv_heisenbergCartConstraint_zero`,
  `frameDeriv_heisenbergCartConstraint_one`,
  `mem_nonholonomicDist_heisenbergCartConstraint_iff_tauForm`,
  `mem_nonholonomicDist_heisenbergCartConstraint_iff_horizontalDistribution`,
  `isConstrainedVelocity_heisenbergCartConstraint_iff_horizontalDistribution`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`):
- Section 2: `nonholonomicOperatorField`, `almostPoissonBracket`,
  `almostPoissonBracket_eq_sum`, `isSkewSymmetricOperatorField_nonholonomicOperatorField`,
  `isNonholonomicHamiltonAutoOn_iff_hasDerivAt_noncanonicalHamiltonianVec`,
  `hasDerivAt_comp_almostPoissonBracket`,
  `almostPoissonBracket_eq_zero_iff_const_of_isNonholonomicHamiltonAutoOn`.
- Section 3: `heisenbergCartConstraint`, `heisenbergCylConstraint`,
  `frameVector_heisenbergCartConstraint_zero`, `frameVector_heisenbergCartConstraint_one`,
  `constraintForm_heisenbergCartConstraint`, `frameDeriv_heisenbergCartConstraint_zero`,
  `frameDeriv_heisenbergCartConstraint_one`,
  `mem_nonholonomicDist_heisenbergCartConstraint_iff_tauForm`,
  `mem_nonholonomicDist_heisenbergCartConstraint_iff_horizontalDistribution`,
  `isConstrainedVelocity_heisenbergCartConstraint_iff_horizontalDistribution`.

## Formalization Notes

None (see `NonholonomicCounterexamples` for Section 2 counterexamples).
-/

public section

namespace Papers.arxiv_2311_15746

open PaperLib

namespace Nonholonomic

open scoped Matrix Topology

private lemma castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma diffCoord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) x := differentiableAt_apply i x

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ))) d 0) :
    Dynamics.partialDeriv i f x = d := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ); rw [Dynamics.partialDeriv_apply]
  exact ((by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
    (x + (0 : ℝ) • e)).comp_hasDerivAt 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)).unique hd

private lemma partialDeriv_comp_joinQP {m k : ℕ} {F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : Fin (m + k + m) → ℝ} (hF : DifferentiableAt ℝ F qp) (r : Fin (m + k)) :
    Dynamics.partialDeriv r (fun x ↦ F (joinQP x (pPart qp))) (qPart qp) =
      Dynamics.partialDeriv (Fin.castAdd m r) F qp := by
  have hφd : DifferentiableAt ℝ (fun x ↦ joinQP x (pPart qp)) (qPart qp) :=
    differentiableAt_pi.mpr fun s ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) s
      · simpa only [joinQP_apply, Fin.addCases_left] using diffCoord (qPart qp) i
      · simpa only [joinQP_apply, Fin.addCases_right] using differentiableAt_const (pPart qp j)
  have hcomp : DifferentiableAt ℝ (fun x ↦ F (joinQP x (pPart qp))) (qPart qp) :=
    (by simpa [joinQP_qPart_pPart] using hF : DifferentiableAt ℝ F
      (joinQP (qPart qp) (pPart qp))).comp (qPart qp) hφd
  have heq : ∀ τ : ℝ, joinQP (qPart qp + τ • Pi.single r (1 : ℝ)) (pPart qp) =
      qp + τ • Pi.single (Fin.castAdd m r) (1 : ℝ) := fun τ ↦ by
    ext s; refine Fin.addCases (fun i ↦ by simp [joinQP_apply, qPart_apply, Pi.single_apply,
      Fin.castAdd_inj]) (fun j ↦ by rw [joinQP_apply, Fin.addCases_right, pPart_apply]; simp
      [(castAdd_ne_natAdd _ _).symm]) s
  refine partialDeriv_eq_of_hasDerivAt hcomp ?_; simp_rw [heq]
  let e : Fin (m + k + m) → ℝ := Pi.single (Fin.castAdd m r) (1 : ℝ)
  exact (by simpa using hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F qp) (qp + (0 : ℝ) • e))
    |>.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add qp)

private lemma partialDeriv_comp_joinQP_right {m k : ℕ} {H : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : Fin (m + k + m) → ℝ} (hH : DifferentiableAt ℝ H qp) (i : Fin m) :
    Dynamics.partialDeriv i (fun u ↦ H (joinQP (qPart qp) u)) (pPart qp) =
      Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp := by
  have hφd : DifferentiableAt ℝ (fun u ↦ joinQP (qPart qp) u) (pPart qp) :=
    differentiableAt_pi.mpr fun s ↦ by
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) s
      · simpa only [joinQP_apply, Fin.addCases_left] using differentiableAt_const (qPart qp r)
      · simpa only [joinQP_apply, Fin.addCases_right] using diffCoord (pPart qp) j
  have hcomp : DifferentiableAt ℝ (fun u ↦ H (joinQP (qPart qp) u)) (pPart qp) :=
    (by simpa [joinQP_qPart_pPart] using hH : DifferentiableAt ℝ H
      (joinQP (qPart qp) (pPart qp))).comp (pPart qp) hφd
  have heq : ∀ τ : ℝ, joinQP (qPart qp) (pPart qp + τ • Pi.single i (1 : ℝ)) =
      qp + τ • Pi.single (Fin.natAdd (m + k) i) (1 : ℝ) := fun τ ↦ by
    ext s; refine Fin.addCases (fun r ↦ by rw [joinQP_apply, Fin.addCases_left, qPart_apply]; simp
      [(castAdd_ne_natAdd r i).symm]) (fun j ↦ by simp [joinQP_apply, pPart_apply, Pi.single_apply,
        Fin.natAdd_inj]) s
  refine partialDeriv_eq_of_hasDerivAt hcomp ?_; simp_rw [heq]
  let e : Fin (m + k + m) → ℝ := Pi.single (Fin.natAdd (m + k) i) (1 : ℝ)
  exact (by simpa using hH.hasFDerivAt : HasFDerivAt H (fderiv ℝ H qp) (qp + (0 : ℝ) • e))
    |>.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add qp)

/-- Frame derivative of `x ↦ F (joinQP x (pPart qp))` at `qPart qp` expressed in terms of
partial derivatives of `F` at `qp`. -/
lemma frameDeriv_comp_joinQP {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) {F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : Fin (m + k + m) → ℝ} (hF : DifferentiableAt ℝ F qp) (i : Fin m) :
    frameDeriv f (fun x ↦ F (joinQP x (pPart qp))) (qPart qp) i =
      Dynamics.partialDeriv (Fin.castAdd m (Fin.castAdd k i)) F qp +
        ∑ j : Fin k, f (qPart qp) j i *
          Dynamics.partialDeriv (Fin.castAdd m (Fin.natAdd m j)) F qp := by
  rw [frameDeriv_eq_partialDeriv_add_sum, partialDeriv_comp_joinQP hF]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [partialDeriv_comp_joinQP hF]

/-! ### Almost Poisson bracket on $\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$ -/

section AlmostPoisson

/-- Skew-symmetric nonholonomic operator matrix field $J_{\mathrm{nh}}(q, p)$ on
$\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$ with block form
$\begin{pmatrix} 0 & 0 & I_m \\ 0 & 0 & F(q) \\ -I_m & -F(q)^\top & 0 \end{pmatrix}$. -/
def nonholonomicOperatorField {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (qp : Fin (m + k + m) → ℝ) : Matrix (Fin (m + k + m)) (Fin (m + k + m)) ℝ :=
  Matrix.of fun r s ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun rq ↦ Fin.addCases
    (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun sp ↦ Fin.addCases (motive := fun _ ↦ ℝ)
      (fun i ↦ if i = sp then 1 else 0) (fun j ↦ f (qPart qp) j sp) rq) s) (fun rp ↦
    Fin.addCases (motive := fun _ ↦ ℝ) (fun sq ↦ Fin.addCases (motive := fun _ ↦ ℝ)
      (fun i ↦ if rp = i then -1 else 0) (fun j ↦ -f (qPart qp) j rp) sq) (fun _ ↦ 0) s) r

theorem nonholonomicOperatorField_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (qp : Fin (m + k + m) → ℝ) : nonholonomicOperatorField f qp = Matrix.of fun r s ↦
      Fin.addCases (motive := fun _ ↦ ℝ) (fun rq ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0)
        (fun sp ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ if i = sp then 1 else 0)
          (fun j ↦ f (qPart qp) j sp) rq) s) (fun rp ↦ Fin.addCases (motive := fun _ ↦ ℝ)
        (fun sq ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ if rp = i then -1 else 0)
          (fun j ↦ -f (qPart qp) j rp) sq) (fun _ ↦ 0) s) r := by rfl

@[simp, grind =] theorem nonholonomicOperatorField_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (qp : Fin (m + k + m) → ℝ)
    (r s : Fin (m + k + m)) : nonholonomicOperatorField f qp r s =
      Fin.addCases (motive := fun _ ↦ ℝ) (fun rq ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0)
        (fun sp ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ if i = sp then 1 else 0)
          (fun j ↦ f (qPart qp) j sp) rq) s) (fun rp ↦ Fin.addCases (motive := fun _ ↦ ℝ)
        (fun sq ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ if rp = i then -1 else 0)
          (fun j ↦ -f (qPart qp) j rp) sq) (fun _ ↦ 0) s) r := by rfl

/-- Independent configuration components of `(nonholonomicOperatorField f qp).mulVec v`. -/
lemma mulVec_nonholonomicOperatorField_castAdd_castAdd {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (qp v : Fin (m + k + m) → ℝ) (i : Fin m) :
    ((nonholonomicOperatorField f qp).mulVec v) (Fin.castAdd m (Fin.castAdd k i)) =
      v (Fin.natAdd (m + k) i) := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, eq_comm]

/-- Dependent configuration components of `(nonholonomicOperatorField f qp).mulVec v`. -/
lemma mulVec_nonholonomicOperatorField_castAdd_natAdd {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (qp v : Fin (m + k + m) → ℝ) (j : Fin k) :
    ((nonholonomicOperatorField f qp).mulVec v) (Fin.castAdd m (Fin.natAdd m j)) =
      ∑ i : Fin m, f (qPart qp) j i * v (Fin.natAdd (m + k) i) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Momentum components of `(nonholonomicOperatorField f qp).mulVec v`. -/
lemma mulVec_nonholonomicOperatorField_natAdd {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (qp v : Fin (m + k + m) → ℝ) (i : Fin m) :
    ((nonholonomicOperatorField f qp).mulVec v) (Fin.natAdd (m + k) i) =
      -(v (Fin.castAdd m (Fin.castAdd k i)) +
        ∑ j : Fin k, f (qPart qp) j i * v (Fin.castAdd m (Fin.natAdd m j))) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, nonholonomicOperatorField_apply,
    Fin.addCases_right, Fin.addCases_left, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
    neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_neg_distrib]; ring

/-- Almost Poisson bracket on $\mathcal{D}^* \cong \mathbb{R}^{m + k + m}$ defined via
`nonholonomicOperatorField f`: $\{F, H\} = \nabla F \cdot (J_{\mathrm{nh}} \nabla H)$. -/
noncomputable def almostPoissonBracket {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (F H : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) : ℝ :=
  Dynamics.noncanonicalBracket (nonholonomicOperatorField f) F H qp

theorem almostPoissonBracket_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (F H : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) : almostPoissonBracket f F H qp =
      Dynamics.noncanonicalBracket (nonholonomicOperatorField f) F H qp := by rfl

@[simp, grind =] theorem almostPoissonBracket_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (F H : (Fin (m + k + m) → ℝ) → ℝ)
    (qp : Fin (m + k + m) → ℝ) : almostPoissonBracket f F H qp =
      Dynamics.noncanonicalBracket (nonholonomicOperatorField f) F H qp := by rfl

/-- Coordinate sum formula for `almostPoissonBracket` on differentiable observables `F, H` at
`qp`: $\{F, H\} = \sum_{i=1}^m \left( \frac{\partial H}{\partial p_i} X_i F -
\frac{\partial F}{\partial p_i} X_i H \right)$. -/
theorem almostPoissonBracket_eq_sum {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    {F H : (Fin (m + k + m) → ℝ) → ℝ} {qp : Fin (m + k + m) → ℝ}
    (hF : DifferentiableAt ℝ F qp) (hH : DifferentiableAt ℝ H qp) :
    almostPoissonBracket f F H qp = ∑ i : Fin m,
      (Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp *
          frameDeriv f (fun x ↦ F (joinQP x (pPart qp))) (qPart qp) i -
        Dynamics.partialDeriv (Fin.natAdd (m + k) i) F qp *
          frameDeriv f (fun x ↦ H (joinQP x (pPart qp))) (qPart qp) i) := by
  rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, dotProduct,
    Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Dynamics.grad_apply, mulVec_nonholonomicOperatorField_castAdd_castAdd,
    mulVec_nonholonomicOperatorField_castAdd_natAdd, mulVec_nonholonomicOperatorField_natAdd,
    frameDeriv_comp_joinQP f hF, frameDeriv_comp_joinQP f hH]
  rw [show (∑ j : Fin k, Dynamics.partialDeriv (Fin.castAdd m (Fin.natAdd m j)) F qp *
        ∑ i : Fin m, f (qPart qp) j i * Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp) =
      ∑ i : Fin m, Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp * ∑ j : Fin k, f (qPart qp)
        j i * Dynamics.partialDeriv (Fin.castAdd m (Fin.natAdd m j)) F qp from by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [show (∑ i : Fin m, Dynamics.partialDeriv (Fin.castAdd m (Fin.castAdd k i)) F qp *
      Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp) = ∑ i : Fin m,
      Dynamics.partialDeriv (Fin.natAdd (m + k) i) H qp *
        Dynamics.partialDeriv (Fin.castAdd m (Fin.castAdd k i)) F qp from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

/-- `nonholonomicOperatorField f` is pointwise skew-symmetric on $\mathbb{R}^{m + k + m}$. -/
theorem isSkewSymmetricOperatorField_nonholonomicOperatorField {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) :
    Dynamics.IsSkewSymmetricOperatorField (nonholonomicOperatorField f) := by
  rw [Dynamics.isSkewSymmetricOperatorField_iff]; intro qp; ext r s
  rw [Matrix.transpose_apply, Matrix.neg_apply, nonholonomicOperatorField_apply,
    nonholonomicOperatorField_apply]
  refine Fin.addCases (fun rq ↦ ?_) (fun rp ↦ ?_) r <;>
    refine Fin.addCases (fun sq ↦ ?_) (fun sp ↦ ?_) s
  · simp
  · refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ by simp) rq
    by_cases h : i = sp <;> [subst h; skip] <;> simp [*, Ne.symm]
  · refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ by simp) sq
    by_cases h : rp = i <;> [subst h; skip] <;> simp [*, Ne.symm]
  · simp

/-- Antisymmetry of `almostPoissonBracket`: $\{F, H\} = -\{H, F\}$. -/
theorem almostPoissonBracket_swap {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (F H : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) :
    almostPoissonBracket f F H qp = -almostPoissonBracket f H F qp :=
  (isSkewSymmetricOperatorField_nonholonomicOperatorField f).noncanonicalBracket_swap F H qp

/-- Alternating property of `almostPoissonBracket`: $\{F, F\} = 0$. -/
theorem almostPoissonBracket_self {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (F : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) :
    almostPoissonBracket f F F qp = 0 :=
  (isSkewSymmetricOperatorField_nonholonomicOperatorField f).noncanonicalBracket_self F qp

/-- Left additivity of `almostPoissonBracket` for differentiable observables at `qp`. -/
theorem almostPoissonBracket_add_left {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    {F₁ F₂ H : (Fin (m + k + m) → ℝ) → ℝ} {qp : Fin (m + k + m) → ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ qp) (hF₂ : DifferentiableAt ℝ F₂ qp) :
    almostPoissonBracket f (fun z ↦ F₁ z + F₂ z) H qp = almostPoissonBracket f F₁ H qp +
      almostPoissonBracket f F₂ H qp := by
  rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, Dynamics.grad_add hF₁ hF₂,
    add_dotProduct]; rfl

/-- Right additivity of `almostPoissonBracket` for differentiable observables at `qp`. -/
theorem almostPoissonBracket_add_right {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    {F H₁ H₂ : (Fin (m + k + m) → ℝ) → ℝ} {qp : Fin (m + k + m) → ℝ}
    (hH₁ : DifferentiableAt ℝ H₁ qp) (hH₂ : DifferentiableAt ℝ H₂ qp) :
    almostPoissonBracket f F (fun z ↦ H₁ z + H₂ z) qp = almostPoissonBracket f F H₁ qp +
      almostPoissonBracket f F H₂ qp := by
  rw [almostPoissonBracket_swap, almostPoissonBracket_add_left f hH₁ hH₂,
    almostPoissonBracket_swap f F H₁ qp, almostPoissonBracket_swap f F H₂ qp]; ring

/-- Left scalar homogeneity of `almostPoissonBracket`. -/
theorem almostPoissonBracket_const_mul_left {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (c : ℝ) (F H : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) :
    almostPoissonBracket f (fun z ↦ c * F z) H qp = c * almostPoissonBracket f F H qp := by
  rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, Dynamics.grad_const_smul,
    smul_dotProduct, smul_eq_mul]; rfl

/-- Right scalar homogeneity of `almostPoissonBracket`. -/
theorem almostPoissonBracket_const_mul_right {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (c : ℝ) (F H : (Fin (m + k + m) → ℝ) → ℝ) (qp : Fin (m + k + m) → ℝ) :
    almostPoissonBracket f F (fun z ↦ c * H z) qp = c * almostPoissonBracket f F H qp := by
  rw [almostPoissonBracket_swap, almostPoissonBracket_const_mul_left,
    almostPoissonBracket_swap f F H qp]; ring

/-- Left Leibniz derivation rule for `almostPoissonBracket` on differentiable factors at `qp`. -/
theorem almostPoissonBracket_mul_left {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    {F₁ F₂ H : (Fin (m + k + m) → ℝ) → ℝ} {qp : Fin (m + k + m) → ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ qp) (hF₂ : DifferentiableAt ℝ F₂ qp) :
    almostPoissonBracket f (fun z ↦ F₁ z * F₂ z) H qp = almostPoissonBracket f F₁ H qp * F₂ qp +
      F₁ qp * almostPoissonBracket f F₂ H qp :=
  Dynamics.noncanonicalBracket_mul_left (nonholonomicOperatorField f) hF₁ hF₂

/-- Right Leibniz derivation rule for `almostPoissonBracket` on differentiable factors at `qp`. -/
theorem almostPoissonBracket_mul_right {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    {F H₁ H₂ : (Fin (m + k + m) → ℝ) → ℝ} {qp : Fin (m + k + m) → ℝ}
    (hH₁ : DifferentiableAt ℝ H₁ qp) (hH₂ : DifferentiableAt ℝ H₂ qp) :
    almostPoissonBracket f F (fun z ↦ H₁ z * H₂ z) qp = almostPoissonBracket f F H₁ qp * H₂ qp +
      H₁ qp * almostPoissonBracket f F H₂ qp :=
  Dynamics.noncanonicalBracket_mul_right (nonholonomicOperatorField f) hH₁ hH₂

private lemma hasDerivAt_iff_hasDerivAt_noncanonicalHamiltonianVec_at {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ}
    {H : (Fin (m + k + m) → ℝ) → ℝ} {qp : ℝ → Fin (m + k + m) → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (qp t)) :
    ((∀ i : Fin m, HasDerivAt (fun τ ↦ qPart (qp τ) (Fin.castAdd k i))
          (Dynamics.partialDeriv i (fun u ↦ H (joinQP (qPart (qp t)) u)) (pPart (qp t))) t) ∧
        (∀ i : Fin m, HasDerivAt (fun τ ↦ pPart (qp τ) i)
          (-frameDeriv f (fun x ↦ H (joinQP x (pPart (qp t)))) (qPart (qp t)) i) t) ∧
        (∀ j : Fin k, HasDerivAt (fun τ ↦ qPart (qp τ) (Fin.natAdd m j))
          (∑ i : Fin m, f (qPart (qp t)) j i *
            Dynamics.partialDeriv i (fun u ↦ H (joinQP (qPart (qp t)) u)) (pPart (qp t))) t)) ↔
      HasDerivAt qp
        (Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H (qp t)) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_add, Fin.forall_fin_add]; simp only [qPart_apply, pPart_apply]
  simp_rw [show ∀ j : Fin k, (∑ i : Fin m, f (qPart (qp t)) j i * Dynamics.partialDeriv i
        (fun u ↦ H (joinQP (qPart (qp t)) u)) (pPart (qp t))) =
      Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H (qp t)
        (Fin.castAdd m (Fin.natAdd m j)) from fun j ↦ by
    rw [Dynamics.noncanonicalHamiltonianVec_apply, mulVec_nonholonomicOperatorField_castAdd_natAdd]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Dynamics.grad_apply, partialDeriv_comp_joinQP_right hH]]
  simp_rw [show ∀ i : Fin m, Dynamics.partialDeriv i (fun u ↦ H (joinQP (qPart (qp t)) u))
        (pPart (qp t)) = Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H
        (qp t) (Fin.castAdd m (Fin.castAdd k i)) from fun i ↦ by
      rw [Dynamics.noncanonicalHamiltonianVec_apply,
        mulVec_nonholonomicOperatorField_castAdd_castAdd, Dynamics.grad_apply,
        partialDeriv_comp_joinQP_right hH],
    show ∀ i : Fin m, -frameDeriv f (fun x ↦ H (joinQP x (pPart (qp t)))) (qPart (qp t)) i =
        Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H (qp t)
          (Fin.natAdd (m + k) i) from fun i ↦ by
      rw [Dynamics.noncanonicalHamiltonianVec_apply, mulVec_nonholonomicOperatorField_natAdd,
        frameDeriv_comp_joinQP f hH]; rfl]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨a, b, c⟩⟩

/-- Equivalence between `IsNonholonomicHamiltonAutoOn f H qp s` and the non-canonical
Hamiltonian ODE `qp' = J_nh ∇H` for Hamiltonians differentiable along `qp` on `s`. -/
theorem isNonholonomicHamiltonAutoOn_iff_hasDerivAt_noncanonicalHamiltonianVec {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {H : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : ℝ → Fin (m + k + m) → ℝ} {s : Set ℝ} (hH : ∀ t ∈ s, DifferentiableAt ℝ H (qp t)) :
    IsNonholonomicHamiltonAutoOn f H qp s ↔ ∀ t ∈ s, HasDerivAt qp
      (Dynamics.noncanonicalHamiltonianVec (nonholonomicOperatorField f) H (qp t)) t := by
  rw [isNonholonomicHamiltonAutoOn_iff, isNonholonomicHamiltonOn_iff]
  exact forall₂_congr fun t ht ↦ hasDerivAt_iff_hasDerivAt_noncanonicalHamiltonianVec_at (hH t ht)

/-- Evolution identity $\dot{F} = \{F, H\}$ along any solution `qp` of
`IsNonholonomicHamiltonAutoOn f H qp s` when `H` and `F` are differentiable at `qp t`. -/
theorem hasDerivAt_comp_almostPoissonBracket {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {H F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : ℝ → Fin (m + k + m) → ℝ} {s : Set ℝ} {t : ℝ} (hqp : IsNonholonomicHamiltonAutoOn f H qp s)
    (ht : t ∈ s) (hH : DifferentiableAt ℝ H (qp t)) (hF : DifferentiableAt ℝ F (qp t)) :
    HasDerivAt (F ∘ qp) (almostPoissonBracket f F H (qp t)) t := by
  rw [isNonholonomicHamiltonAutoOn_iff, isNonholonomicHamiltonOn_iff] at hqp
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_iff_hasDerivAt_noncanonicalHamiltonianVec_at hH).mp (hqp t ht))
  rwa [Dynamics.fderiv_apply_eq_dotProduct_grad, Dynamics.noncanonicalHamiltonianVec_def,
    ← Dynamics.noncanonicalBracket_apply, ← almostPoissonBracket_apply] at hcomp

/-- First-integral conservation along a preconnected solution set: if `{F, H} = 0` along `qp`
on a preconnected set `s`, then `F ∘ qp` is constant on `s`. -/
theorem comp_eq_of_isNonholonomicHamiltonAutoOn_of_almostPoissonBracket_eq_zero {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {H F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : ℝ → Fin (m + k + m) → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hqp : IsNonholonomicHamiltonAutoOn f H qp s) (hH : ∀ t ∈ s, DifferentiableAt ℝ H (qp t))
    (hF : ∀ t ∈ s, DifferentiableAt ℝ F (qp t))
    (hbr : ∀ t ∈ s, almostPoissonBracket f F H (qp t) = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s)
    (ht₂ : t₂ ∈ s) : F (qp t₁) = F (qp t₂) := by
  have hg : ∀ t ∈ s, HasDerivAt (F ∘ qp) 0 t := fun t ht ↦ by
    simpa only [hbr t ht] using hasDerivAt_comp_almostPoissonBracket hqp ht (hH t ht) (hF t ht)
  have hcont : ContinuousOn (F ∘ qp) s := fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hseg : ∀ a b, a ∈ s → b ∈ s → a < b → (F ∘ qp) b = (F ∘ qp) a := fun a b ha hb hab ↦
    let hsub := (isPreconnected_iff_ordConnected.mp hs).out ha hb
    constant_of_has_deriv_right_zero (hcont.mono hsub) (fun x hx ↦ ((hg x (hsub
      (Set.mem_Icc_of_Ico hx))).hasDerivWithinAt.mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) b (Set.right_mem_Icc.mpr hab.le)
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt <;>
    [exact (hseg t₁ t₂ ht₁ ht₂ hlt).symm; rfl; exact hseg t₂ t₁ ht₂ ht₁ hgt]

/-- Converse conservation on an open time set: if `F ∘ qp` is constant on an open set `s` along
a solution `qp`, then `{F, H} = 0` at every `t ∈ s`. -/
theorem almostPoissonBracket_eq_zero_of_isNonholonomicHamiltonAutoOn_of_const {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {H F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : ℝ → Fin (m + k + m) → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hqp : IsNonholonomicHamiltonAutoOn f H qp s) (hH : ∀ t ∈ s, DifferentiableAt ℝ H (qp t))
    (hF : ∀ t ∈ s, DifferentiableAt ℝ F (qp t)) (hconst : ∀ t₁ ∈ s, ∀ t₂ ∈ s, F (qp t₁) =
    F (qp t₂)) : ∀ t ∈ s, almostPoissonBracket f F H (qp t) = 0 := fun t ht ↦
  (hasDerivAt_comp_almostPoissonBracket hqp ht (hH t ht) (hF t ht)).unique ((hasDerivAt_const t
    (F (qp t))).congr_of_eventuallyEq (Filter.mem_of_superset (hs.mem_nhds ht) fun τ hτ ↦
      hconst τ hτ t ht))

/-- Conservation equivalence on an open preconnected set (open interval) `s`: `F` is constant
along a solution `qp` iff `{F, H} = 0` along `qp` on `s`. -/
theorem almostPoissonBracket_eq_zero_iff_const_of_isNonholonomicHamiltonAutoOn {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {H F : (Fin (m + k + m) → ℝ) → ℝ}
    {qp : ℝ → Fin (m + k + m) → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hqp : IsNonholonomicHamiltonAutoOn f H qp s) (hH : ∀ t ∈ s, DifferentiableAt ℝ H (qp t))
    (hF : ∀ t ∈ s, DifferentiableAt ℝ F (qp t)) :
    (∀ t ∈ s, almostPoissonBracket f F H (qp t) = 0) ↔
      ∀ t₁ ∈ s, ∀ t₂ ∈ s, F (qp t₁) = F (qp t₂) :=
  ⟨fun hbr _ ht₁ _ ht₂ ↦ comp_eq_of_isNonholonomicHamiltonAutoOn_of_almostPoissonBracket_eq_zero
      hs_conn hqp hH hF hbr ht₁ ht₂,
   fun hconst ↦ almostPoissonBracket_eq_zero_of_isNonholonomicHamiltonAutoOn_of_const
      hs_open hqp hH hF hconst⟩

end AlmostPoisson

end Nonholonomic

/-! ### Heisenberg Constraints and Geometric Bridges -/

namespace HeisenbergKepler

open Nonholonomic
open scoped Manifold

/-- Cartesian Heisenberg horizontal constraint coefficients `f^0_0(q) = -y/2`, `f^0_1(q) = x/2`
on $\mathbb{R}^3$ (`Fin (2 + 1) → ℝ`). -/
noncomputable def heisenbergCartConstraint (q : Fin (2 + 1) → ℝ) (_j : Fin 1) (i : Fin 2) : ℝ :=
  if i = 0 then -q 1 / 2 else q 0 / 2

theorem heisenbergCartConstraint_def (q : Fin (2 + 1) → ℝ) (j : Fin 1) (i : Fin 2) :
    heisenbergCartConstraint q j i = if i = 0 then -q 1 / 2 else q 0 / 2 := by rfl

@[simp, grind =] theorem heisenbergCartConstraint_zero (q : Fin (2 + 1) → ℝ) (j : Fin 1) :
    heisenbergCartConstraint q j 0 = -q 1 / 2 := by rfl

@[simp, grind =] theorem heisenbergCartConstraint_one (q : Fin (2 + 1) → ℝ) (j : Fin 1) :
    heisenbergCartConstraint q j 1 = q 0 / 2 := by rfl

/-- Cylindrical Heisenberg horizontal constraint coefficients `f^0_0(r, θ, z) = 0`,
`f^0_1(r, θ, z) = r^2 / 2` on $\mathbb{R}^3$ (`Fin (2 + 1) → ℝ`). -/
noncomputable def heisenbergCylConstraint (q : Fin (2 + 1) → ℝ) (_j : Fin 1) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else (q 0) ^ 2 / 2

theorem heisenbergCylConstraint_def (q : Fin (2 + 1) → ℝ) (j : Fin 1) (i : Fin 2) :
    heisenbergCylConstraint q j i = if i = 0 then 0 else (q 0) ^ 2 / 2 := by rfl

@[simp, grind =] theorem heisenbergCylConstraint_zero (q : Fin (2 + 1) → ℝ) (j : Fin 1) :
    heisenbergCylConstraint q j 0 = 0 := by rfl

@[simp, grind =] theorem heisenbergCylConstraint_one (q : Fin (2 + 1) → ℝ) (j : Fin 1) :
    heisenbergCylConstraint q j 1 = (q 0) ^ 2 / 2 := by rfl

/-- Coordinate evaluation of `frameVector f i q` on $\mathbb{R}^3$ (`Fin (2 + 1) → ℝ`). -/
lemma frameVector_3_eval (f : (Fin (2 + 1) → ℝ) → Fin 1 → Fin 2 → ℝ)
    (i : Fin 2) (q : Fin (2 + 1) → ℝ) :
    frameVector f i q 0 = (if i = 0 then 1 else 0) ∧
      frameVector f i q 1 = (if i = 1 then 1 else 0) ∧ frameVector f i q 2 = f q 0 i :=
  ⟨frameVector_castAdd f i 0 q, frameVector_castAdd f i 1 q, frameVector_natAdd f i 0 q⟩

/-- The first frame vector field of `heisenbergCartConstraint` matches `Heisenberg.vecX`. -/
theorem frameVector_heisenbergCartConstraint_zero (q : Fin (2 + 1) → ℝ) :
    (fun v : Fin (2 + 1) → ℝ ↦ (v 0, v 1, v 2)) (frameVector heisenbergCartConstraint 0 q) =
      Heisenberg.vecX (q 0, q 1, q 2) := by
  obtain ⟨h0, h1, h2⟩ := frameVector_3_eval heisenbergCartConstraint 0 q; dsimp only
  rw [Heisenberg.vecX_def, h0, h1, h2]; simp

/-- The second frame vector field of `heisenbergCartConstraint` matches `Heisenberg.vecY`. -/
theorem frameVector_heisenbergCartConstraint_one (q : Fin (2 + 1) → ℝ) :
    (fun v : Fin (2 + 1) → ℝ ↦ (v 0, v 1, v 2)) (frameVector heisenbergCartConstraint 1 q) =
      Heisenberg.vecY (q 0, q 1, q 2) := by
  obtain ⟨h0, h1, h2⟩ := frameVector_3_eval heisenbergCartConstraint 1 q; dsimp only
  rw [Heisenberg.vecY_def, h0, h1, h2]; simp

/-- The constraint 1-form of `heisenbergCartConstraint` agrees with `HeisenbergKepler.tauForm`. -/
theorem constraintForm_heisenbergCartConstraint (q v : Fin (2 + 1) → ℝ) :
    constraintForm heisenbergCartConstraint 0 q v = tauForm (q 0, q 1, q 2) (v 0, v 1, v 2) := by
  rw [constraintForm_apply, tauForm_apply, Fin.sum_univ_two]
  simp only [heisenbergCartConstraint_zero, heisenbergCartConstraint_one]
  change v 2 - ((-q 1 / 2) * v 0 + (q 0 / 2) * v 1) = _; ring

private lemma fderiv_comp_fin3_prod3 (g : (ℝ × ℝ × ℝ) → ℝ) (q v : Fin (2 + 1) → ℝ) :
    fderiv ℝ (fun x : Fin (2 + 1) → ℝ ↦ g (x 0, x 1, x 2)) q v =
      fderiv ℝ g (q 0, q 1, q 2) (v 0, v 1, v 2) := by
  let L : (Fin (2 + 1) → ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun x ↦ (x 0, x 1, x 2), invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_apply 0).prodMk ((continuous_apply 1).prodMk
        (continuous_apply 2))
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_fst.comp continuous_snd;
          exact continuous_snd.comp continuous_snd] }
  change fderiv ℝ (g ∘ L) q v = fderiv ℝ g (L q) (L v)
  by_cases hg : DifferentiableAt ℝ g (L q)
  · rw [(hg.hasFDerivAt.comp q L.hasFDerivAt).fderiv]; rfl
  · have hnot : ¬ DifferentiableAt ℝ (g ∘ L) q := fun h ↦ hg <| by
      have h' : DifferentiableAt ℝ (g ∘ L) (L.symm (L q)) := by simpa using h
      simpa [Function.comp_def] using h'.comp (L q) L.symm.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hg]; simp

/-- Frame derivative along the first vector field of `heisenbergCartConstraint` equals
`Heisenberg.derivX`. -/
theorem frameDeriv_heisenbergCartConstraint_zero (g : (ℝ × ℝ × ℝ) → ℝ) (q : Fin (2 + 1) → ℝ) :
    frameDeriv heisenbergCartConstraint (fun x ↦ g (x 0, x 1, x 2)) q 0 =
      Heisenberg.derivX g (q 0, q 1, q 2) := by
  rw [frameDeriv_apply, fderiv_comp_fin3_prod3]
  change fderiv ℝ g (q 0, q 1, q 2) ((fun v : Fin (2 + 1) → ℝ ↦ (v 0, v 1, v 2))
    (frameVector heisenbergCartConstraint 0 q)) = _
  rw [frameVector_heisenbergCartConstraint_zero, Heisenberg.derivX_def]

/-- Frame derivative along the second vector field of `heisenbergCartConstraint` equals
`Heisenberg.derivY`. -/
theorem frameDeriv_heisenbergCartConstraint_one (g : (ℝ × ℝ × ℝ) → ℝ) (q : Fin (2 + 1) → ℝ) :
    frameDeriv heisenbergCartConstraint (fun x ↦ g (x 0, x 1, x 2)) q 1 =
      Heisenberg.derivY g (q 0, q 1, q 2) := by
  rw [frameDeriv_apply, fderiv_comp_fin3_prod3]
  change fderiv ℝ g (q 0, q 1, q 2) ((fun v : Fin (2 + 1) → ℝ ↦ (v 0, v 1, v 2))
    (frameVector heisenbergCartConstraint 1 q)) = _
  rw [frameVector_heisenbergCartConstraint_one, Heisenberg.derivY_def]

/-- Membership in `nonholonomicDist heisenbergCartConstraint q` is equivalent to annihilation by
`HeisenbergKepler.tauForm`. -/
theorem mem_nonholonomicDist_heisenbergCartConstraint_iff_tauForm (q v : Fin (2 + 1) → ℝ) :
    v ∈ nonholonomicDist heisenbergCartConstraint q ↔
      tauForm (q 0, q 1, q 2) (v 0, v 1, v 2) = 0 := by
  rw [← isConstrainedVelocity_iff_mem_nonholonomicDist,
    isConstrainedVelocity_iff_forall_constraintForm_eq_zero]
  exact ⟨fun h ↦ by rw [← constraintForm_heisenbergCartConstraint]; exact h 0, fun h j ↦ by
    fin_cases j; change constraintForm _ 0 q v = 0; rwa [constraintForm_heisenbergCartConstraint]⟩

/-- Membership in `nonholonomicDist heisenbergCartConstraint q` corresponds under
`Heisenberg.symmToNil` to membership in `TauCeti.Nil.horizontalDistribution`. -/
theorem mem_nonholonomicDist_heisenbergCartConstraint_iff_horizontalDistribution
    (q v : Fin (2 + 1) → ℝ) : v ∈ nonholonomicDist heisenbergCartConstraint q ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg.symmToNil (q 0, q 1, q 2)
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (q 0, q 1, q 2)).symm (v 0, v 1, v 2)) ∈
        TauCeti.Nil.horizontalDistribution (Heisenberg.symmToNil (q 0, q 1, q 2)) := by
  rw [mem_nonholonomicDist_heisenbergCartConstraint_iff_tauForm,
    mfderiv_symmToNil_mem_horizontalDistribution_iff, ContinuousLinearEquiv.apply_symm_apply]

/-- Constrained velocities for `heisenbergCartConstraint` correspond under `Heisenberg.symmToNil`
to horizontal tangent vectors in `TauCeti.Nil.horizontalDistribution`. -/
theorem isConstrainedVelocity_heisenbergCartConstraint_iff_horizontalDistribution
    (q v : Fin (2 + 1) → ℝ) : IsConstrainedVelocity heisenbergCartConstraint q v ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg.symmToNil (q 0, q 1, q 2)
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (q 0, q 1, q 2)).symm (v 0, v 1, v 2)) ∈
        TauCeti.Nil.horizontalDistribution (Heisenberg.symmToNil (q 0, q 1, q 2)) := by
  rw [isConstrainedVelocity_iff_mem_nonholonomicDist,
    mem_nonholonomicDist_heisenbergCartConstraint_iff_horizontalDistribution]

end HeisenbergKepler

end Papers.arxiv_2311_15746
