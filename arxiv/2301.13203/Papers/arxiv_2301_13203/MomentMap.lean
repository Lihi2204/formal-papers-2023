module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Papers.arxiv_2301_13203.InnerProducts
public import TauCeti.Topology.Algebra.Projectivization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Operator $\mathrm{M}_\mu$, the Moment Map $m$, and Derivation Identities

Formalization of the operator $\mathrm{M}_\mu \in \mathrm{i}\mathfrak{u}(n)$, the moment map
$m : \mathbb{P}V_n \to \mathrm{i}\mathfrak{u}(n)$, Lemma 3.4, and Corollary 3.5 from Section 3 of
Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v3`), proved in Lean with standard axioms.

## Main declarations

- `momentOp`, `momentOp_def`, `momentOp_eq_sum_orthonormalBasis`, `inner_momentOp_apply`,
  `momentOpHerm`, `momentOp_gl_smul_of_mem_unitarySubgroup`, `trace_momentOp`:
  the operator $\mathrm{M}_\mu$, its matrix-element formula,
  $\mathrm{U}(n)$-equivariance, and trace identity $\mathrm{tr}(\mathrm{M}_\mu) = -2\|\mu\|^2$.
- `rhoNormSq`, `expGL`, `hasDerivAt_rhoNormSq_expGL`, `momentMap`, `momentNormSq`:
  the moment map $m([\mu])$ and its squared-norm functional $F_n = \|m\|^2$.
- `trace_momentOp_mul_hermitian`, `inner_momentOpHerm`, `momentMap_mk`,
  `momentMap_smul_of_mem_unitarySubgroup`, `momentNormSq_smul_of_mem_unitarySubgroup`:
  Lemma 3.4 and $\mathrm{U}(n)$-invariance of $F_n$.
- `trace_momentOp_mul_eq_zero_of_derivation`, `trace_momentOp_commutator_adjoint_eq`,
  `trace_momentOp_commutator_adjoint_nonneg`, `trace_momentOp_commutator_adjoint_eq_zero_iff`:
  Corollary 3.5.

## Source correspondence

- `main.tex` (`\label{section3}`, lines 290--327):
  - `\label{moment}`: `rhoNormSq`, `momentMap`, `momentNormSq`.
  - `\label{M}` and `\label{Mformula}`: `momentOp`, `momentOp_eq_sum_orthonormalBasis`,
    `inner_momentOp_apply`, `trace_momentOp`.
  - `\label{Mm}` (Lemma 3.4): `momentMap_mk`, `trace_momentOp_mul_hermitian`,
    `inner_momentOpHerm`.
  - `\label{MD}` (Corollary 3.5): `trace_momentOp_mul_eq_zero_of_derivation`,
    `trace_momentOp_commutator_adjoint_eq`, `trace_momentOp_commutator_adjoint_nonneg`,
    `trace_momentOp_commutator_adjoint_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section MomentMapSection

variable {n : ℕ}

private def momentOpWithBasis (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (μ : AlgSpace n) :
    Module.End ℂ (Cn n) :=
  (2 : ℂ) • ∑ i : Fin n, leftMulOp μ (b i) * LinearMap.adjoint (leftMulOp μ (b i)) -
    (2 : ℂ) • ∑ i : Fin n, LinearMap.adjoint (leftMulOp μ (b i)) * leftMulOp μ (b i) -
    (2 : ℂ) • ∑ i : Fin n, LinearMap.adjoint (rightMulOp μ (b i)) * rightMulOp μ (b i)

private theorem inner_momentOpWithBasis (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) (x y : Cn n) :
    ⟪momentOpWithBasis b μ x, y⟫_ℂ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b i) (b j), x⟫_ℂ * ⟪μ (b i) (b j), y⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ := by
  have h1 :
      ⟪(2 : ℂ) • ∑ i : Fin n,
          (leftMulOp μ (b i) * LinearMap.adjoint (leftMulOp μ (b i))) x, y⟫_ℂ =
        2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b i) (b j), x⟫_ℂ * ⟪μ (b i) (b j), y⟫_ℂ := by
    simp only [inner_smul_left, Complex.conj_ofNat, sum_inner, mul_apply_eq_comp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL :
        ⟪leftMulOp μ (b i) (LinearMap.adjoint (leftMulOp μ (b i)) x), y⟫_ℂ =
          ⟪LinearMap.adjoint (leftMulOp μ (b i)) x,
            LinearMap.adjoint (leftMulOp μ (b i)) y⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right]
    rw [hL, ← b.sum_inner_mul_inner (LinearMap.adjoint (leftMulOp μ (b i)) x)
      (LinearMap.adjoint (leftMulOp μ (b i)) y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left, ← inner_conj_symm x]
    simp [leftMulOp_apply]
  have h2 :
      ⟪(2 : ℂ) • ∑ i : Fin n,
          (LinearMap.adjoint (leftMulOp μ (b i)) * leftMulOp μ (b i)) x, y⟫_ℂ =
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ := by
    simp only [inner_smul_left, Complex.conj_ofNat, sum_inner, mul_apply_eq_comp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.adjoint_inner_left, ← b.sum_inner_mul_inner (leftMulOp μ (b i) x)
      (leftMulOp μ (b i) y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_conj_symm (b j) (leftMulOp μ (b i) y)]
    simp [leftMulOp_apply]
  have h3 :
      ⟪(2 : ℂ) • ∑ i : Fin n,
          (LinearMap.adjoint (rightMulOp μ (b i)) * rightMulOp μ (b i)) x, y⟫_ℂ =
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ := by
    simp only [inner_smul_left, Complex.conj_ofNat, sum_inner, mul_apply_eq_comp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.adjoint_inner_left, ← b.sum_inner_mul_inner (rightMulOp μ (b i) x)
      (rightMulOp μ (b i) y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_conj_symm (b j) (rightMulOp μ (b i) y)]
    simp [rightMulOp_apply]
  rw [momentOpWithBasis]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_sub_left]
  rw [h1, h2, h3]

private theorem momentOpWithBasis_eq (b₁ b₂ : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) : momentOpWithBasis b₁ μ = momentOpWithBasis b₂ μ := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [inner_momentOpWithBasis b₁, inner_momentOpWithBasis b₂]
  have t1_col (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (u : Cn n) :
      ∑ j : Fin n, starRingEnd ℂ ⟪μ u (b j), x⟫_ℂ * ⟪μ u (b j), y⟫_ℂ =
        ⟪(leftMulOp μ u).adjoint x, (leftMulOp μ u).adjoint y⟫_ℂ := by
    calc
      ∑ j : Fin n, starRingEnd ℂ ⟪μ u (b j), x⟫_ℂ * ⟪μ u (b j), y⟫_ℂ
          = ∑ j : Fin n, ⟪(leftMulOp μ u).adjoint x, b j⟫_ℂ *
              ⟪b j, (leftMulOp μ u).adjoint y⟫_ℂ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, inner_conj_symm x]
            simp only [leftMulOp_apply]
      _ = ⟪(leftMulOp μ u).adjoint x, (leftMulOp μ u).adjoint y⟫_ℂ :=
            b.sum_inner_mul_inner _ _
  have t1_row (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (v : Cn n) :
      ∑ i : Fin n, starRingEnd ℂ ⟪μ (b i) v, x⟫_ℂ * ⟪μ (b i) v, y⟫_ℂ =
        ⟪(rightMulOp μ v).adjoint x, (rightMulOp μ v).adjoint y⟫_ℂ := by
    calc
      ∑ i : Fin n, starRingEnd ℂ ⟪μ (b i) v, x⟫_ℂ * ⟪μ (b i) v, y⟫_ℂ
          = ∑ i : Fin n, ⟪(rightMulOp μ v).adjoint x, b i⟫_ℂ *
              ⟪b i, (rightMulOp μ v).adjoint y⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, inner_conj_symm x]
            simp only [rightMulOp_apply]
      _ = ⟪(rightMulOp μ v).adjoint x, (rightMulOp μ v).adjoint y⟫_ℂ :=
            b.sum_inner_mul_inner _ _
  have h1 :
      ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b₁ i) (b₁ j), x⟫_ℂ * ⟪μ (b₁ i) (b₁ j), y⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b₂ i) (b₂ j), x⟫_ℂ * ⟪μ (b₂ i) (b₂ j), y⟫_ℂ := by
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b₁ i) (b₁ j), x⟫_ℂ * ⟪μ (b₁ i) (b₁ j), y⟫_ℂ
          = ∑ i : Fin n, ∑ j : Fin n,
              starRingEnd ℂ ⟪μ (b₁ i) (b₂ j), x⟫_ℂ * ⟪μ (b₁ i) (b₂ j), y⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [t1_col b₁ (b₁ i), t1_col b₂ (b₁ i)]
      _ = ∑ j : Fin n, ∑ i : Fin n,
            starRingEnd ℂ ⟪μ (b₁ i) (b₂ j), x⟫_ℂ * ⟪μ (b₁ i) (b₂ j), y⟫_ℂ :=
            Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n,
            starRingEnd ℂ ⟪μ (b₂ i) (b₂ j), x⟫_ℂ * ⟪μ (b₂ i) (b₂ j), y⟫_ℂ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [t1_row b₁ (b₂ j), t1_row b₂ (b₂ j)]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ ⟪μ (b₂ i) (b₂ j), x⟫_ℂ * ⟪μ (b₂ i) (b₂ j), y⟫_ℂ :=
            Finset.sum_comm
  have t2_sum (b : OrthonormalBasis (Fin n) ℂ (Cn n)) :
      ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ =
        LinearMap.trace ℂ (Cn n) ((rightMulOp μ x).adjoint * rightMulOp μ y) := by
    have hcol (i : Fin n) :
        ∑ j : Fin n, ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ =
          ⟪b i, ((rightMulOp μ x).adjoint * rightMulOp μ y) (b i)⟫_ℂ := by
      calc
        ∑ j : Fin n, ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ
            = ∑ j : Fin n, ⟪μ (b i) x, b j⟫_ℂ * ⟪b j, μ (b i) y⟫_ℂ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_conj_symm]
        _ = ⟪μ (b i) x, μ (b i) y⟫_ℂ := b.sum_inner_mul_inner _ _
        _ = ⟪b i, ((rightMulOp μ x).adjoint * rightMulOp μ y) (b i)⟫_ℂ := by
              rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, rightMulOp_apply,
                rightMulOp_apply]
    simp_rw [hcol]
    exact (LinearMap.trace_eq_sum_inner _ b).symm
  have t3_sum (b : OrthonormalBasis (Fin n) ℂ (Cn n)) :
      ∑ i : Fin n, ∑ j : Fin n, ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ =
        LinearMap.trace ℂ (Cn n) ((leftMulOp μ x).adjoint * leftMulOp μ y) := by
    have hcol (i : Fin n) :
        ∑ j : Fin n, ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ =
          ⟪b i, ((leftMulOp μ x).adjoint * leftMulOp μ y) (b i)⟫_ℂ := by
      calc
        ∑ j : Fin n, ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ
            = ∑ j : Fin n, ⟪μ x (b i), b j⟫_ℂ * ⟪b j, μ y (b i)⟫_ℂ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_conj_symm]
        _ = ⟪μ x (b i), μ y (b i)⟫_ℂ := b.sum_inner_mul_inner _ _
        _ = ⟪b i, ((leftMulOp μ x).adjoint * leftMulOp μ y) (b i)⟫_ℂ := by
              rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, leftMulOp_apply,
                leftMulOp_apply]
    simp_rw [hcol]
    exact (LinearMap.trace_eq_sum_inner _ b).symm
  rw [h1, t2_sum b₁, t2_sum b₂, t3_sum b₁, t3_sum b₂]

/-- The operator $\mathrm{M}_\mu \in \mathfrak{gl}(n, \mathbb{C})$ attached to $\mu \in V_n$:
$\mathrm{M}_\mu = 2\sum_i L_{X_i}^\mu (L_{X_i}^\mu)^* - 2\sum_i (L_{X_i}^\mu)^* L_{X_i}^\mu
- 2\sum_i (R_{X_i}^\mu)^* R_{X_i}^\mu$. -/
def momentOp (μ : AlgSpace n) : Module.End ℂ (Cn n) :=
  momentOpWithBasis (stdBasis n) μ

/-- Definitional formula for `momentOp μ` in the standard orthonormal basis. -/
theorem momentOp_def (μ : AlgSpace n) :
    momentOp μ =
      (2 : ℂ) • ∑ i : Fin n,
          leftMulOp μ (stdBasis n i) * LinearMap.adjoint (leftMulOp μ (stdBasis n i)) -
        (2 : ℂ) • ∑ i : Fin n,
          LinearMap.adjoint (leftMulOp μ (stdBasis n i)) * leftMulOp μ (stdBasis n i) -
        (2 : ℂ) • ∑ i : Fin n,
          LinearMap.adjoint (rightMulOp μ (stdBasis n i)) * rightMulOp μ (stdBasis n i) :=
  (rfl)

/-- Independence of orthonormal basis for `momentOp`: replacing `stdBasis n` in `\label{M}` with
any orthonormal basis `b` yields the same operator. -/
theorem momentOp_eq_sum_orthonormalBasis (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) :
    momentOp μ =
      (2 : ℂ) • ∑ i : Fin n, leftMulOp μ (b i) * LinearMap.adjoint (leftMulOp μ (b i)) -
        (2 : ℂ) • ∑ i : Fin n, LinearMap.adjoint (leftMulOp μ (b i)) * leftMulOp μ (b i) -
        (2 : ℂ) • ∑ i : Fin n, LinearMap.adjoint (rightMulOp μ (b i)) * rightMulOp μ (b i) :=
  momentOpWithBasis_eq (stdBasis n) b μ

/-- Matrix-element identity `\label{Mformula}` for `momentOp` in any orthonormal basis $b$:
$\langle \mathrm{M}_\mu X, Y \rangle = 2 \sum_{i,j} \overline{\langle \mu(b_i, b_j), X \rangle}
\langle \mu(b_i, b_j), Y \rangle - 2 \sum_{i,j} \langle \mu(b_i, X), b_j \rangle
\overline{\langle \mu(b_i, Y), b_j \rangle} - 2 \sum_{i,j} \langle \mu(X, b_i), b_j \rangle
\overline{\langle \mu(Y, b_i), b_j \rangle}$. -/
theorem inner_momentOp_apply (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (μ : AlgSpace n)
    (x y : Cn n) :
    ⟪momentOp μ x, y⟫_ℂ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b i) (b j), x⟫_ℂ * ⟪μ (b i) (b j), y⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ (b i) x, b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) y, b j⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ x (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ y (b i), b j⟫_ℂ := by
  rw [momentOp, momentOpWithBasis_eq (stdBasis n) b μ]
  exact inner_momentOpWithBasis b μ x y

/-- `momentOp μ` is self-adjoint ($\mathrm{M}_\mu \in \mathrm{i}\mathfrak{u}(n)$). -/
theorem adjoint_momentOp (μ : AlgSpace n) : LinearMap.adjoint (momentOp μ) = momentOp μ := by
  rw [momentOp_def]
  simp only [map_sub, map_smulₛₗ, starRingEnd_apply, star_ofNat, map_sum]
  simp_rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

/-- `momentOp μ` bundled as a Hermitian endomorphism in `HermitianEnd n`. -/
def momentOpHerm (μ : AlgSpace n) : HermitianEnd n where
  val := momentOp μ
  adjoint_eq := adjoint_momentOp μ

@[simp, grind =]
theorem momentOpHerm_val (μ : AlgSpace n) : (momentOpHerm μ).1 = momentOp μ := (rfl)

@[simp, grind =]
theorem momentOp_zero : momentOp (0 : AlgSpace n) = 0 := by
  simp [momentOp_def]

@[simp, grind =]
theorem momentOp_smul (c : ℂ) (μ : AlgSpace n) :
    momentOp (c • μ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • momentOp μ := by
  have hc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hc]
  rw [momentOp_def]
  simp only [leftMulOp_smul_left, rightMulOp_smul_left, map_smulₛₗ]
  have s1 (i : Fin n) :
      (c • leftMulOp μ (stdBasis n i)) *
          (starRingEnd ℂ c • LinearMap.adjoint (leftMulOp μ (stdBasis n i))) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) •
          (leftMulOp μ (stdBasis n i) * LinearMap.adjoint (leftMulOp μ (stdBasis n i))) := by
    refine LinearMap.ext fun x ↦ ?_
    change (c • leftMulOp μ (stdBasis n i))
        ((starRingEnd ℂ c • LinearMap.adjoint (leftMulOp μ (stdBasis n i))) x) = _
    simp only [LinearMap.smul_apply]
    rw [map_smul, smul_smul, hc]
    rfl
  have s2 (i : Fin n) :
      (starRingEnd ℂ c • LinearMap.adjoint (leftMulOp μ (stdBasis n i))) *
          (c • leftMulOp μ (stdBasis n i)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) •
          (LinearMap.adjoint (leftMulOp μ (stdBasis n i)) * leftMulOp μ (stdBasis n i)) := by
    refine LinearMap.ext fun x ↦ ?_
    change (starRingEnd ℂ c • LinearMap.adjoint (leftMulOp μ (stdBasis n i)))
        ((c • leftMulOp μ (stdBasis n i)) x) = _
    simp only [LinearMap.smul_apply]
    rw [map_smul, smul_smul, hcc]
    rfl
  have s3 (i : Fin n) :
      (starRingEnd ℂ c • LinearMap.adjoint (rightMulOp μ (stdBasis n i))) *
          (c • rightMulOp μ (stdBasis n i)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) •
          (LinearMap.adjoint (rightMulOp μ (stdBasis n i)) * rightMulOp μ (stdBasis n i)) := by
    refine LinearMap.ext fun x ↦ ?_
    change (starRingEnd ℂ c • LinearMap.adjoint (rightMulOp μ (stdBasis n i)))
        ((c • rightMulOp μ (stdBasis n i)) x) = _
    simp only [LinearMap.smul_apply]
    rw [map_smul, smul_smul, hcc]
    rfl
  simp_rw [s1, s2, s3, ← Finset.smul_sum, smul_comm (2 : ℂ) ((‖c‖ ^ 2 : ℝ) : ℂ)]
  rw [← smul_sub, ← smul_sub, ← momentOp_def]

/-- $\mathrm{U}(n)$-equivariance of $\mathrm{M}_\mu$:
$\mathrm{M}_{k \cdot \mu} = k \mathrm{M}_\mu k^{-1}$ for $k \in \mathrm{U}(n)$. -/
theorem momentOp_gl_smul_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) (μ : AlgSpace n) :
    momentOp (k • μ) = k.1 * momentOp μ * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
  let U : Cn n ≃ₗᵢ[ℂ] Cn n :=
    { k.toLinearEquiv with
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (inner_apply_of_mem_unitarySubgroup hk x x) }
  let b := (stdBasis n).map U
  have hb (i : Fin n) : b i = k.1 (stdBasis n i) := rfl
  have hk1 : LinearMap.adjoint k.1 = (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 :=
    adjoint_eq_inv_of_mem_unitarySubgroup hk
  have hk2 : LinearMap.adjoint (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 = k.1 := by
    rw [← hk1, LinearMap.adjoint_adjoint]
  have hk_inv : (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 * k.1 = 1 := k.inv_val
  have hadj (T : Module.End ℂ (Cn n)) :
      LinearMap.adjoint (k.1 * T * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) =
        k.1 * LinearMap.adjoint T * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.adjoint_comp,
      LinearMap.adjoint_comp, hk2, hk1, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      mul_assoc]
  have hL (i : Fin n) :
      leftMulOp (k • μ) (b i) =
        k.1 * leftMulOp μ (stdBasis n i) *
          (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
    refine LinearMap.ext fun y ↦ ?_
    rw [leftMulOp_apply, hb, gl_smul_algSpace_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    change k.toLinearEquiv (μ (k.toLinearEquiv.symm (k.toLinearEquiv (stdBasis n i)))
      (k.toLinearEquiv.symm y)) = _
    rw [gl_inv_apply_apply]
    rfl
  have hR (i : Fin n) :
      rightMulOp (k • μ) (b i) =
        k.1 * rightMulOp μ (stdBasis n i) *
          (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
    refine LinearMap.ext fun y ↦ ?_
    rw [rightMulOp_apply, hb, gl_smul_algSpace_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    change k.toLinearEquiv (μ (k.toLinearEquiv.symm y)
      (k.toLinearEquiv.symm (k.toLinearEquiv (stdBasis n i)))) = _
    rw [gl_inv_apply_apply]
    rfl
  have hconj (A B : Module.End ℂ (Cn n)) :
      (k.1 * A * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) *
          (k.1 * B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) =
        k.1 * (A * B) * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
    calc
      (k.1 * A * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) *
          (k.1 * B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1)
          = k.1 * (A * ((k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 * k.1) * B) *
              (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by noncomm_ring
      _ = k.1 * (A * B) * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
            rw [hk_inv, mul_one]
  rw [momentOp_eq_sum_orthonormalBasis b (k • μ)]
  simp_rw [hL, hR, hadj, hconj]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [momentOp_def]
  noncomm_ring

/-- Trace identity $\mathrm{tr}(\mathrm{M}_\mu) = -2 \|\mu\|^2$. -/
theorem trace_momentOp (μ : AlgSpace n) :
    LinearMap.trace ℂ (Cn n) (momentOp μ) = ((-2 * ‖μ‖ ^ 2 : ℝ) : ℂ) := by
  have hL (i : Fin n) :
      LinearMap.trace ℂ (Cn n)
          (leftMulOp μ (stdBasis n i) * LinearMap.adjoint (leftMulOp μ (stdBasis n i))) =
        LinearMap.trace ℂ (Cn n)
          (LinearMap.adjoint (leftMulOp μ (stdBasis n i)) * leftMulOp μ (stdBasis n i)) :=
    LinearMap.trace_mul_comm (R := ℂ) _ _
  have hR (i : Fin n) :
      LinearMap.trace ℂ (Cn n)
          (LinearMap.adjoint (rightMulOp μ (stdBasis n i)) * rightMulOp μ (stdBasis n i)) =
        ∑ j : Fin n, ⟪μ (stdBasis n j) (stdBasis n i), μ (stdBasis n j) (stdBasis n i)⟫_ℂ := by
    rw [LinearMap.trace_mul_comm, ← endInner_def,
      endInner_eq_sum_orthonormalBasis (stdBasis n)]
    simp [rightMulOp_apply]
  rw [momentOp_def]
  simp only [map_sub, map_smul, map_sum, hL, sub_self, zero_sub, hR]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ (stdBasis n j) (stdBasis n i), μ (stdBasis n j) (stdBasis n i)⟫_ℂ =
        ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm, ← inner_algSpace_eq_sum_inner (stdBasis n) μ μ]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) μ).trans (by norm_cast)
  rw [hsum, smul_eq_mul]
  push_cast
  ring

/-- Smooth norm-squared orbit map $\rho_\mu(g) = \|g \cdot \mu\|^2$ on $\mathrm{GL}(n, \mathbb{C})$.
-/
def rhoNormSq (μ : AlgSpace n) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : ℝ :=
  ‖g • μ‖ ^ 2

theorem rhoNormSq_def (μ : AlgSpace n) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    rhoNormSq μ g = ‖g • μ‖ ^ 2 := (rfl)

/-- Matrix exponential $\exp(A) \in \mathrm{GL}(n, \mathbb{C})$ for $A \in \mathfrak{gl}(n,
\mathbb{C}) = \mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$. -/
def expGL (A : Module.End ℂ (Cn n)) : LinearMap.GeneralLinearGroup ℂ (Cn n) :=
  let A_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap A
  let expA : Module.End ℂ (Cn n) := (NormedSpace.exp A_c).toLinearMap
  let expNegA : Module.End ℂ (Cn n) := (NormedSpace.exp (-A_c)).toLinearMap
  { val := expA
    inv := expNegA
    val_inv := by
      have h : NormedSpace.exp A_c * NormedSpace.exp (-A_c) = 1 := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl _).neg_right
            ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _)
            ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _),
          add_neg_cancel, NormedSpace.exp_zero]
      exact congrArg ContinuousLinearMap.toLinearMap h
    inv_val := by
      have h : NormedSpace.exp (-A_c) * NormedSpace.exp A_c = 1 := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl _).neg_left
            ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _)
            ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _),
          neg_add_cancel, NormedSpace.exp_zero]
      exact congrArg ContinuousLinearMap.toLinearMap h }

@[simp, grind =]
theorem expGL_coe (A : Module.End ℂ (Cn n)) :
    (expGL A : Module.End ℂ (Cn n)) =
      (NormedSpace.exp (LinearMap.toContinuousLinearMap A)).toLinearMap := (rfl)

@[grind =]
theorem expGL_inv_coe (A : Module.End ℂ (Cn n)) :
    (expGL A).inv =
      (NormedSpace.exp (-LinearMap.toContinuousLinearMap A)).toLinearMap := (rfl)

@[simp, grind =]
theorem expGL_zero : expGL (0 : Module.End ℂ (Cn n)) = 1 :=
  Units.ext <| LinearMap.ext fun x ↦ by simp [expGL_coe]

@[simp, grind =]
theorem expGL_neg (A : Module.End ℂ (Cn n)) : expGL (-A) = (expGL A)⁻¹ :=
  Units.ext <| LinearMap.ext fun x ↦ by
    rw [expGL_coe]
    change (NormedSpace.exp (LinearMap.toContinuousLinearMap (-A))) x = (expGL A).inv x
    rw [expGL_inv_coe, map_neg]
    rfl

/-- Directional derivative of $t \mapsto \rho_\mu(\exp(t A)) = \|\exp(t A) \cdot \mu\|^2$ at
$t = 0$: $(\mathrm{d}\rho_\mu)_e(A) = 2\,\mathrm{Re}\,\langle A \cdot \mu, \mu \rangle$. -/
theorem hasDerivAt_rhoNormSq_expGL (μ : AlgSpace n) (A : Module.End ℂ (Cn n)) :
    HasDerivAt (fun t : ℝ ↦ rhoNormSq μ (expGL (t • A)))
      (2 * (⟪lieAct A μ, μ⟫_ℂ).re) 0 := by
  let A_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap A
  let res : (Cn n →L[ℂ] Cn n) →L[ℝ] (Cn n →L[ℝ] Cn n) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Cn n) (Cn n) ℝ ℝ).toContinuousLinearMap
  have hres (T : Cn n →L[ℂ] Cn n) (v : Cn n) : res T v = T v := rfl
  let E : ℝ → (Cn n →L[ℂ] Cn n) := fun t ↦ NormedSpace.exp (t • A_c)
  let Einv : ℝ → (Cn n →L[ℂ] Cn n) := fun t ↦ NormedSpace.exp (t • (-A_c))
  have hE : HasDerivAt E A_c 0 := by
    simpa [E] using hasDerivAt_exp_smul_const (𝕂 := ℝ) A_c 0
  have hEinv : HasDerivAt Einv (-A_c) 0 := by
    simpa [Einv] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A_c) 0
  have hE_r : HasDerivAt (fun t : ℝ ↦ res (E t)) (res A_c) 0 :=
    res.hasFDerivAt.comp_hasDerivAt 0 hE
  have hEinv_r : HasDerivAt (fun t : ℝ ↦ res (Einv t)) (res (-A_c)) 0 :=
    res.hasFDerivAt.comp_hasDerivAt 0 hEinv
  let μ_op : Cn n →ₗ[ℝ] (Cn n →L[ℝ] Cn n) :=
    { toFun := fun u ↦ (LinearMap.toContinuousLinearMap (μ.toBilin u)).restrictScalars ℝ
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        change μ ((r : ℂ) • u) v = r • μ u v
        rw [AlgSpace.map_smul_left]
        rfl }
  let μ_clm : Cn n →L[ℝ] (Cn n →L[ℝ] Cn n) := LinearMap.toContinuousLinearMap μ_op
  have hμ_clm (u v : Cn n) : μ_clm u v = μ u v := rfl
  have hpt (x y : Cn n) :
      HasDerivAt (fun t : ℝ ↦ (expGL (t • A) • μ) x y) (lieAct A μ x y) 0 := by
    have heq : (fun t : ℝ ↦ (expGL (t • A) • μ) x y) =
        fun t : ℝ ↦ res (E t) (μ_clm (res (Einv t) x) (res (Einv t) y)) := by
      funext t
      have ht1 : LinearMap.toContinuousLinearMap (t • A) = t • A_c := by
        apply ContinuousLinearMap.ext; intro v
        change ((t : ℂ) • A) v = (t : ℂ) • A_c v
        rfl
      have ht2 : -LinearMap.toContinuousLinearMap (t • A) = t • (-A_c) := by
        rw [ht1, smul_neg]
      change (expGL (t • A) : Module.End ℂ (Cn n))
          (μ ((expGL (t • A)).inv x) ((expGL (t • A)).inv y)) =
        res (E t) (μ_clm (res (Einv t) x) (res (Einv t) y))
      rw [expGL_coe, expGL_inv_coe, ht2, ht1]
      rfl
    rw [heq]
    have hx' : HasDerivAt (fun t : ℝ ↦ res (Einv t) x) (-A x) 0 := by
      simpa [hres, A_c] using hEinv_r.clm_apply (hasDerivAt_const 0 x)
    have hy' : HasDerivAt (fun t : ℝ ↦ res (Einv t) y) (-A y) 0 := by
      simpa [hres, A_c] using hEinv_r.clm_apply (hasDerivAt_const 0 y)
    have hμx : HasDerivAt (fun t : ℝ ↦ μ_clm (res (Einv t) x)) (μ_clm (-A x)) 0 :=
      μ_clm.hasFDerivAt.comp_hasDerivAt 0 hx'
    have hμxy :
        HasDerivAt (fun t : ℝ ↦ μ_clm (res (Einv t) x) (res (Einv t) y))
          (μ (-A x) y + μ x (-A y)) 0 := by
      have htmp := hμx.clm_apply hy'
      simpa [Einv, hres, hμ_clm] using htmp
    have hfull := hE_r.clm_apply hμxy
    refine hfull.congr_deriv ?_
    simp only [E, Einv, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hres, hμ_clm,
      A_c, LinearMap.coe_toContinuousLinearMap', lieAct_apply, AlgSpace.coe_apply, map_neg,
      LinearMap.neg_apply]
    abel
  have hnorm (ν : AlgSpace n) :
      ‖ν‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖ν (stdBasis n i) (stdBasis n j)‖ ^ 2 := by
    have h1 : (‖ν‖ ^ 2 : ℝ) = (⟪ν, ν⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) ν).symm
    rw [h1, inner_algSpace_eq_sum_inner (stdBasis n) ν ν, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (ν (stdBasis n i) (stdBasis n j))
  have hfun : (fun t : ℝ ↦ rhoNormSq μ (expGL (t • A))) =
      fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        ‖(expGL (t • A) • μ) (stdBasis n i) (stdBasis n j)‖ ^ 2 := by
    funext t; rw [rhoNormSq_def, hnorm]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          ‖(expGL (t • A) • μ) (stdBasis n i) (stdBasis n j)‖ ^ 2)
        (∑ i : Fin n, ∑ j : Fin n,
          2 * ⟪μ (stdBasis n i) (stdBasis n j),
            lieAct A μ (stdBasis n i) (stdBasis n j)⟫_ℝ) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa using (hpt (stdBasis n i) (stdBasis n j)).norm_sq
  have hval :
      (∑ i : Fin n, ∑ j : Fin n,
          2 * ⟪μ (stdBasis n i) (stdBasis n j),
            lieAct A μ (stdBasis n i) (stdBasis n j)⟫_ℝ) =
        2 * (⟪lieAct A μ, μ⟫_ℂ).re := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← Complex.conj_re ⟪lieAct A μ, μ⟫_ℂ, inner_conj_symm,
      inner_algSpace_eq_sum_inner (stdBasis n) μ (lieAct A μ), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.inner_apply, RCLike.inner_apply]
  exact hval ▸ hsum

/-- The moment map $m : \mathbb{P}V_n \to \mathrm{i}\mathfrak{u}(n)$ defined
directly from $(m([\mu]), A) = (\mathrm{d}\rho_\mu)_e(A) / \|\mu\|^2$ via the Riesz representation
on the finite-dimensional real Hilbert space `HermitianEnd n`. -/
def momentMap (n : ℕ) : ℙ ℂ (AlgSpace n) → HermitianEnd n :=
  Projectivization.lift
    (fun μ : { v : AlgSpace n // v ≠ 0 } ↦
      let f : HermitianEnd n →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦
            deriv (fun t : ℝ ↦ rhoNormSq μ.1 (expGL (t • A.1))) 0 / ‖μ.1‖ ^ 2
          map_add' := by
            intro A B
            have hA := (hasDerivAt_rhoNormSq_expGL μ.1 A.1).deriv
            have hB := (hasDerivAt_rhoNormSq_expGL μ.1 B.1).deriv
            have hAB := (hasDerivAt_rhoNormSq_expGL μ.1 (A + B).1).deriv
            rw [hA, hB, hAB, HermitianEnd.add_val, lieAct_add_left, inner_add_left, Complex.add_re]
            ring
          map_smul' := by
            intro r A
            have hA := (hasDerivAt_rhoNormSq_expGL μ.1 A.1).deriv
            have hrA := (hasDerivAt_rhoNormSq_expGL μ.1 (r • A).1).deriv
            rw [hA, hrA, HermitianEnd.smul_val, lieAct_smul_complex_left, inner_smul_left,
              starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
            simp only [RingHom.id_apply, smul_eq_mul]
            ring }
      (InnerProductSpace.toDual ℝ (HermitianEnd n)).symm (LinearMap.toContinuousLinearMap f))
    (by
      intro μ₁ μ₂ c hc
      apply ext_inner_right ℝ
      intro A
      simp only [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [(hasDerivAt_rhoNormSq_expGL μ₁.1 A.1).deriv,
        (hasDerivAt_rhoNormSq_expGL μ₂.1 A.1).deriv, hc]
      have hc0 : c ≠ 0 := by
        intro hc0
        apply μ₁.2
        rw [hc, hc0, zero_smul]
      have hnorm : ‖c • μ₂.1‖ ^ 2 = ‖c‖ ^ 2 * ‖μ₂.1‖ ^ 2 := by
        rw [norm_smul, mul_pow]
      have hre : (⟪lieAct A.1 (c • μ₂.1), c • μ₂.1⟫_ℂ).re =
          ‖c‖ ^ 2 * (⟪lieAct A.1 μ₂.1, μ₂.1⟫_ℂ).re := by
        rw [lieAct_smul_right, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc0)
      rw [hnorm, hre]
      field_simp [hc2])

/-- Evaluation of the moment map on a projective class $[\mu]$ against
$A \in \mathrm{i}\mathfrak{u}(n)$ gives $(\mathrm{d}\rho_\mu)_e(A) / \|\mu\|^2$.
-/
theorem inner_momentMap_mk {μ : AlgSpace n} (hμ : μ ≠ 0) (A : HermitianEnd n) :
    ⟪momentMap n (Projectivization.mk ℂ μ hμ), A⟫_ℝ =
      deriv (fun t : ℝ ↦ rhoNormSq μ (expGL (t • A.1))) 0 / ‖μ‖ ^ 2 := by
  simp [momentMap]

/-- The squared-norm functional $F_n = \|m\|^2 : \mathbb{P}V_n \to \mathbb{R}$.
-/
def momentNormSq (n : ℕ) (p : ℙ ℂ (AlgSpace n)) : ℝ :=
  ‖momentMap n p‖ ^ 2

theorem momentNormSq_def (n : ℕ) (p : ℙ ℂ (AlgSpace n)) :
    momentNormSq n p = ‖momentMap n p‖ ^ 2 := (rfl)

/-- Complex trace pairing in Lemma 3.4:
$\mathrm{tr}(\mathrm{M}_\mu A) = 2\langle A \cdot \mu, \mu \rangle$ for $A \in
\mathrm{i}\mathfrak{u}(n)$. -/
theorem trace_momentOp_mul_hermitian (μ : AlgSpace n) (A : HermitianEnd n) :
    LinearMap.trace ℂ (Cn n) (momentOp μ * A.1) = 2 * ⟪lieAct A.1 μ, μ⟫_ℂ := by
  let b := stdBasis n
  have htr : LinearMap.trace ℂ (Cn n) (momentOp μ * A.1) =
      ∑ k : Fin n, ⟪A.1 (b k), momentOp μ (b k)⟫_ℂ := by
    calc
      LinearMap.trace ℂ (Cn n) (momentOp μ * A.1)
          = LinearMap.trace ℂ (Cn n) (momentOp μ * LinearMap.adjoint A.1) := by rw [A.2]
      _ = endInner (momentOp μ) A.1 := rfl
      _ = ∑ k : Fin n, ⟪A.1 (b k), momentOp μ (b k)⟫_ℂ :=
            endInner_eq_sum_orthonormalBasis b _ _
  have hconj :
      ∑ k : Fin n, ⟪momentOp μ (b k), A.1 (b k)⟫_ℂ = 2 * ⟪μ, lieAct A.1 μ⟫_ℂ := by
    have hterm1 :
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ ⟪μ (b i) (b j), b k⟫_ℂ * ⟪μ (b i) (b j), A.1 (b k)⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b i) (b j), A.1 (μ (b i) (b j))⟫_ℂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        ∑ k : Fin n, starRingEnd ℂ ⟪μ (b i) (b j), b k⟫_ℂ * ⟪μ (b i) (b j), A.1 (b k)⟫_ℂ
            = ∑ k : Fin n, ⟪A.1 (μ (b i) (b j)), b k⟫_ℂ * ⟪b k, μ (b i) (b j)⟫_ℂ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_comm, inner_conj_symm (b k) (μ (b i) (b j)),
                (LinearMap.adjoint_inner_left A.1 (b k) (μ (b i) (b j))).symm, A.2]
        _ = ⟪A.1 (μ (b i) (b j)), μ (b i) (b j)⟫_ℂ := b.sum_inner_mul_inner _ _
        _ = ⟪μ (b i) (b j), A.1 (μ (b i) (b j))⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right, A.2]
    have hterm2 :
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ⟪μ (b i) (b k), b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) (A.1 (b k)), b j⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b i) (b j), μ (b i) (A.1 (b j))⟫_ℂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        ∑ j : Fin n, ⟪μ (b i) (b k), b j⟫_ℂ * starRingEnd ℂ ⟪μ (b i) (A.1 (b k)), b j⟫_ℂ
            = ∑ j : Fin n, ⟪μ (b i) (b k), b j⟫_ℂ * ⟪b j, μ (b i) (A.1 (b k))⟫_ℂ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_conj_symm]
        _ = ⟪μ (b i) (b k), μ (b i) (A.1 (b k))⟫_ℂ := b.sum_inner_mul_inner _ _
    have hterm3 :
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ⟪μ (b k) (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ (A.1 (b k)) (b i), b j⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b i) (b j), μ (A.1 (b i)) (b j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ j : Fin n, ⟪μ (b k) (b i), b j⟫_ℂ * starRingEnd ℂ ⟪μ (A.1 (b k)) (b i), b j⟫_ℂ
            = ∑ j : Fin n, ⟪μ (b k) (b i), b j⟫_ℂ * ⟪b j, μ (A.1 (b k)) (b i)⟫_ℂ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_conj_symm]
        _ = ⟪μ (b k) (b i), μ (A.1 (b k)) (b i)⟫_ℂ := b.sum_inner_mul_inner _ _
    simp_rw [inner_momentOp_apply b μ]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hterm1, hterm2, hterm3, inner_algSpace_eq_sum_inner b]
    simp only [lieAct_apply, inner_sub_right, Finset.sum_sub_distrib]
    ring
  calc
    LinearMap.trace ℂ (Cn n) (momentOp μ * A.1)
        = ∑ k : Fin n, ⟪A.1 (b k), momentOp μ (b k)⟫_ℂ := htr
    _ = starRingEnd ℂ (∑ k : Fin n, ⟪momentOp μ (b k), A.1 (b k)⟫_ℂ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (2 * ⟪μ, lieAct A.1 μ⟫_ℂ) := by rw [hconj]
    _ = 2 * ⟪lieAct A.1 μ, μ⟫_ℂ := by
          rw [map_mul, Complex.conj_ofNat, inner_conj_symm]

/-- Pairing identity in Lemma 3.4:
$(\mathrm{M}_\mu, A) = 2\,\mathrm{Re}\,\langle A \cdot \mu, \mu \rangle$ for $A \in
\mathrm{i}\mathfrak{u}(n)$. -/
theorem inner_momentOpHerm (μ : AlgSpace n) (A : HermitianEnd n) :
    ⟪momentOpHerm μ, A⟫_ℝ = 2 * (⟪lieAct A.1 μ, μ⟫_ℂ).re := by
  have h := congrArg Complex.re (trace_momentOp_mul_hermitian μ A)
  rw [hermitianEnd_inner_def, momentOpHerm_val]
  simpa using h

/-- Explicit formula for the moment map (Lemma 3.4 `\label{Mm}`):
$m([\mu]) = \frac{\mathrm{M}_\mu}{\|\mu\|^2}$ for all $\mu \neq 0$. -/
theorem momentMap_mk {μ : AlgSpace n} (hμ : μ ≠ 0) :
    momentMap n (Projectivization.mk ℂ μ hμ) = (‖μ‖ ^ 2)⁻¹ • momentOpHerm μ := by
  apply ext_inner_right ℝ
  intro A
  rw [inner_momentMap_mk hμ A, (hasDerivAt_rhoNormSq_expGL μ A.1).deriv, inner_smul_left,
    inner_momentOpHerm, starRingEnd_apply, star_trivial]
  ring

/-- $\mathrm{U}(n)$-equivariance of the moment map $m(k \cdot [\mu]) = k\, m([\mu])\, k^{-1}$. -/
theorem momentMap_smul_of_mem_unitarySubgroup (k : UnitarySubgroup n) (p : ℙ ℂ (AlgSpace n)) :
    momentMap n (k.1 • p) = adUnitaryHerm k (momentMap n p) := by
  induction p using Projectivization.ind with
  | _ μ hμ =>
    have hsmul : k.1 • Projectivization.mk ℂ μ hμ =
        Projectivization.mk ℂ (k.1 • μ) ((smul_ne_zero_iff_ne k.1).mpr hμ) := rfl
    rw [hsmul, momentMap_mk, momentMap_mk]
    apply HermitianEnd.ext
    simp only [adUnitaryHerm_val, momentOpHerm_val, HermitianEnd.smul_val,
      norm_gl_smul_of_mem_unitarySubgroup k.2, momentOp_gl_smul_of_mem_unitarySubgroup k.2]
    rw [mul_smul_comm, smul_mul_assoc]

/-- $\mathrm{U}(n)$-invariance of $F_n = \|m\|^2$: $F_n(k \cdot [\mu]) = F_n([\mu])$ for
$k \in \mathrm{U}(n)$. -/
theorem momentNormSq_smul_of_mem_unitarySubgroup (k : UnitarySubgroup n) (p : ℙ ℂ (AlgSpace n)) :
    momentNormSq n (k.1 • p) = momentNormSq n p := by
  rw [momentNormSq_def, momentNormSq_def, momentMap_smul_of_mem_unitarySubgroup,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_adUnitaryHerm]

/-- Corollary 3.5 (i): $\mathrm{tr}(\mathrm{M}_\mu D) = 0$ for any Hermitian
derivation $D \in \mathrm{Der}(\mu) \cap \mathrm{i}\mathfrak{u}(n)$. -/
theorem trace_momentOp_mul_eq_zero_of_derivation {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) (hD_herm : LinearMap.adjoint D = D) :
    LinearMap.trace ℂ (Cn n) (momentOp μ * D) = 0 := by
  let Dherm : HermitianEnd n := ⟨D, hD_herm⟩
  change LinearMap.trace ℂ (Cn n) (momentOp μ * Dherm.1) = 0
  rw [trace_momentOp_mul_hermitian, (lieAct_eq_zero_iff D μ).mpr hD, inner_zero_left, mul_zero]

/-- Corollary 3.5 (ii) identity:
$\mathrm{tr}(\mathrm{M}_\mu [A, A^*]) = 2 \|A^* \cdot \mu\|^2$ for any $A \in \mathrm{Der}(\mu)$.
-/
theorem trace_momentOp_commutator_adjoint_eq {μ : AlgSpace n} {A : Module.End ℂ (Cn n)}
    (hA : A ∈ derivationSubalgebra μ) :
    LinearMap.trace ℂ (Cn n) (momentOp μ * (A * LinearMap.adjoint A - LinearMap.adjoint A * A)) =
      ((2 * ‖lieAct (LinearMap.adjoint A) μ‖ ^ 2 : ℝ) : ℂ) := by
  let B : HermitianEnd n :=
    { val := A * LinearMap.adjoint A - LinearMap.adjoint A * A
      adjoint_eq := by
        simp only [map_sub, Module.End.mul_eq_comp, LinearMap.adjoint_comp,
          LinearMap.adjoint_adjoint] }
  have htr := trace_momentOp_mul_hermitian μ B
  have hB : B.1 = ⁅A, LinearMap.adjoint A⁆ := rfl
  have hlie : lieAct B.1 μ = lieAct A (lieAct (LinearMap.adjoint A) μ) := by
    rw [hB, lieAct_lie, (lieAct_eq_zero_iff A μ).mpr hA, lieAct_zero_right, sub_zero]
  have hself :
      ⟪lieAct (LinearMap.adjoint A) μ, lieAct (LinearMap.adjoint A) μ⟫_ℂ =
        ((‖lieAct (LinearMap.adjoint A) μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [show A * LinearMap.adjoint A - LinearMap.adjoint A * A = B.1 from rfl, htr, hlie,
    inner_lieAct_left, hself]
  push_cast
  ring

/-- Corollary 3.5 (ii) nonnegativity:
$\mathrm{Re}\,\mathrm{tr}(\mathrm{M}_\mu [A, A^*]) \ge 0$ and
$\mathrm{Im}\,\mathrm{tr}(\mathrm{M}_\mu [A, A^*]) = 0$ for any $A \in \mathrm{Der}(\mu)$. -/
theorem trace_momentOp_commutator_adjoint_nonneg {μ : AlgSpace n} {A : Module.End ℂ (Cn n)}
    (hA : A ∈ derivationSubalgebra μ) :
    0 ≤ (LinearMap.trace ℂ (Cn n)
        (momentOp μ * (A * LinearMap.adjoint A - LinearMap.adjoint A * A))).re ∧
      (LinearMap.trace ℂ (Cn n)
        (momentOp μ * (A * LinearMap.adjoint A - LinearMap.adjoint A * A))).im = 0 := by
  rw [trace_momentOp_commutator_adjoint_eq hA, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity, rfl⟩

/-- Corollary 3.5 (ii) equality characterization: for $A \in \mathrm{Der}(\mu)$,
$\mathrm{tr}(\mathrm{M}_\mu [A, A^*]) = 0$ if and only if $A^* \in \mathrm{Der}(\mu)$. -/
theorem trace_momentOp_commutator_adjoint_eq_zero_iff {μ : AlgSpace n} {A : Module.End ℂ (Cn n)}
    (hA : A ∈ derivationSubalgebra μ) :
    LinearMap.trace ℂ (Cn n)
        (momentOp μ * (A * LinearMap.adjoint A - LinearMap.adjoint A * A)) = 0 ↔
      LinearMap.adjoint A ∈ derivationSubalgebra μ := by
  rw [trace_momentOp_commutator_adjoint_eq hA, Complex.ofReal_eq_zero, mul_eq_zero,
    or_iff_right two_ne_zero, sq_eq_zero_iff, norm_eq_zero]
  exact lieAct_eq_zero_iff (LinearMap.adjoint A) μ

end MomentMapSection

end

end Papers.arxiv_2301_13203
