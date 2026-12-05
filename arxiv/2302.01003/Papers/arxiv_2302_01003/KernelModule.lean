module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v1),
https://arxiv.org/abs/2302.01003v1. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalKernel
public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalQuotient
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.PolySemiring

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Computability.Primrec.Bitwise

/-!
# Computing the Kernel Polynomial Module $\mathcal{M}$

This module formalizes the polynomial submodule
$$\mathcal{M} = \left\{(f_1, \dots, f_n) \in \mathbb{A}^n \;\middle|\;
  \sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i = 0\right\}$$
and its explicit finite basis construction — algebraically over arbitrary fields and computably
over $\mathbb{Q}$ via list encodings — from Section 3 (Equation (3), Proposition 3) and Section 5
of Ruiwen Dong, *Termination of linear loops under commutative updates* (`arXiv:2302.01003v1`).

## Main declarations (all in `namespace Papers.arxiv_2302_01003`)

* `stdBasisPolyTuple`, `phiEval`, `phiLinearMap`, `kernelSubmodule`: standard basis tuples
  $\boldsymbol{e}_i$, evaluation map $\varphi : \mathbb{A}^n \to R^d$, and $\mathcal{M} =
  \ker\varphi$.
* `charpolyMv`, `charpolyGenerators`: $F_j(X_j) = \chi_{A_j^\top}(X_j)$ and
  $\mathcal{F} = \{F_j \boldsymbol{e}_i\}$.
* `BoundedMonomialIdx`, `boundedMonomialTuple`, `boundedMonomialSet`, `embedBoundedMonomials`,
  `lambdaMap`, `kerLambdaGenerators`: bounded-degree monomials $S$, $\lambda : R^S \to R^d$, and
  basis generators $\mathcal{R}$ of $\ker\lambda$.
* `exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators`,
  `span_kerLambdaGenerators_union_charpolyGenerators_eq_kernelSubmodule`: Euclidean division
  decomposition and Proposition 3 ($\mathcal{R} \cup \mathcal{F}$ spans $\mathcal{M}$).
* `rationalKernelBasis`, `span_rationalKernelBasis_eq_kernelSubmodule_rat`,
  `span_ratToRealPolyTuple_rationalKernelBasis_eq_kernelSubmodule_real`: finite rational basis
  spanning both the rational and real kernel modules.
* `computeKernelBasisLists`, `computable_computeKernelBasisLists`,
  `polySpanOfList_computeKernelBasisLists_eq_kernelSubmodule`,
  `polySpanRealOfLists_computeKernelBasisLists_eq_kernelSubmodule`, `computeKernelBasis`,
  `span_computeKernelBasis_eq_kernelSubmodule_rat`,
  `span_ratToRealPolyTuple_computeKernelBasis_eq_kernelSubmodule_real`: genuine `Computable`
  generator computation via `Matrix.computeRatKernelBasis` and `Matrix.computeCharpolyRat`.

## Source correspondence

Read against `main.tex` (`arXiv:2302.01003v1`):
* Section 3 (, lines 312–317) & Section 5 (, lines 460–474):
  `stdBasisPolyTuple`, `phiEval`, `phiLinearMap`, `kernelSubmodule`.
* Section 3, Proposition 3 (, lines 320–322) & Section 5 (lines 475–553):
  `charpolyMv`, `charpolyGenerators`, `boundedMonomialTuple`, `boundedMonomialSet`,
  `embedBoundedMonomials`, `lambdaMap`, `kerLambdaGenerators`,
  `exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators`,
  `span_kerLambdaGenerators_union_charpolyGenerators_eq_kernelSubmodule`, `rationalKernelBasis`,
  `span_rationalKernelBasis_eq_kernelSubmodule_rat`,
  `span_ratToRealPolyTuple_rationalKernelBasis_eq_kernelSubmodule_real`, `computeKernelBasisLists`,
  `computable_computeKernelBasisLists`, `computeKernelBasis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01003

open Matrix BigOperators

/-! ### Section 1: Standard Basis of $\mathbb{A}^n$, Evaluation Map $\varphi$, and Kernel Module -/

/-- The $i$-th standard basis tuple $\boldsymbol{e}_i = (0, \dots, 0, 1, 0, \dots, 0)$ of the free
polynomial module $\mathbb{A}^n = (R[X_1, \dots, X_k])^n$. -/
noncomputable def stdBasisPolyTuple {k n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    Fin n → MvPolynomial (Fin k) R := by classical exact Pi.single i 1

theorem stdBasisPolyTuple_def {k n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    (stdBasisPolyTuple i : Fin n → MvPolynomial (Fin k) R) =
      by classical exact Pi.single i 1 := by rfl

@[simp] theorem stdBasisPolyTuple_apply_self {k n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    (stdBasisPolyTuple i : Fin n → MvPolynomial (Fin k) R) i = 1 := by simp [stdBasisPolyTuple]

@[simp] theorem stdBasisPolyTuple_apply_ne {k n : ℕ} {R : Type*} [CommSemiring R] {i j : Fin n}
    (hij : j ≠ i) : (stdBasisPolyTuple i : Fin n → MvPolynomial (Fin k) R) j = 0 := by
  simp [stdBasisPolyTuple, hij]

/-- Every polynomial tuple $f \in \mathbb{A}^n$ expands as $\sum_{i=1}^n f_i \boldsymbol{e}_i$. -/
theorem sum_smul_stdBasisPolyTuple {k n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → MvPolynomial (Fin k) R) : ∑ i : Fin n, f i • stdBasisPolyTuple i = f := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j] <;>
    first | exact fun i _ hij ↦ by simp [hij.symm] | simp

@[simp] theorem ratToRealPolyTuple_stdBasisPolyTuple {k n : ℕ} (i : Fin n) :
    ratToRealPolyTuple (stdBasisPolyTuple i : Fin n → MvPolynomial (Fin k) ℚ) =
      stdBasisPolyTuple i := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- The evaluation map $\varphi : \mathbb{A}^n \to R^d$ defined by
$\varphi(f_1, \dots, f_n) = \sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i$. -/
noncomputable def phiEval {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f : Fin n → MvPolynomial (Fin k) R) : Fin d → R :=
  ∑ i : Fin n, (evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i)

theorem phiEval_def {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c f = ∑ i : Fin n, (evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i) := by rfl

@[simp] theorem phiEval_zero {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R) :
    phiEval A c 0 = 0 := by simp [phiEval]

@[simp] theorem phiEval_add {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f g : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (f + g) = phiEval A c f + phiEval A c g := by
  simp [phiEval, Matrix.add_mulVec, Finset.sum_add_distrib]

@[simp] theorem phiEval_neg {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (-f) = -phiEval A c f := by simp [phiEval, Matrix.neg_mulVec]

@[simp] theorem phiEval_sub {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f g : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (f - g) = phiEval A c f - phiEval A c g := by
  rw [sub_eq_add_neg, phiEval_add, phiEval_neg, ← sub_eq_add_neg]

@[simp] theorem phiEval_smul_scalar {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (r : R) (f : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (r • f) = r • phiEval A c f := by
  simp [phiEval, Matrix.smul_mulVec, Finset.smul_sum]

@[simp] theorem phiEval_sum {d k n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (s : Finset ι) (f : ι → Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (∑ a ∈ s, f a) = ∑ a ∈ s, phiEval A c (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, phiEval_add, ih, Finset.sum_insert ha]

@[simp] theorem phiEval_stdBasisPolyTuple {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R) (i : Fin n) :
    phiEval A c (stdBasisPolyTuple i) = c i := by
  rw [phiEval_def, Finset.sum_eq_single i] <;>
    first | exact fun j _ hji ↦ by simp [hji] | simp

@[simp] theorem phiEval_smul_stdBasisPolyTuple {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (p : MvPolynomial (Fin k) R) (i : Fin n) :
    phiEval A c (p • stdBasisPolyTuple i) =
      (evalMatrix (fun j ↦ (A j).transpose) p).mulVec (c i) := by
  rw [phiEval_def, Finset.sum_eq_single i] <;>
    first | exact fun j _ hji ↦ by simp [hji] | simp

/-- Under mutual commutativity of $A_1, \dots, A_k$, the evaluation map $\varphi$ is compatible with
the $\mathbb{A}$-module action $p \cdot v = p(A_1^\top, \dots, A_k^\top) v$. -/
theorem AreCommuting.phiEval_smul_poly {d k n : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (c : Fin n → Fin d → R)
    (p : MvPolynomial (Fin k) R) (f : Fin n → MvPolynomial (Fin k) R) :
    phiEval A c (p • f) = (evalMatrix (fun j ↦ (A j).transpose) p).mulVec (phiEval A c f) := by
  rw [phiEval_def, phiEval_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, hA.transpose.evalMatrix_mul, Matrix.mulVec_mulVec]

/-- The evaluation map $\varphi : \mathbb{A}^n \to R^d$ bundled as an $R$-linear map. -/
noncomputable def phiLinearMap {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R) :
    (Fin n → MvPolynomial (Fin k) R) →ₗ[R] (Fin d → R) where
  toFun := phiEval A c
  map_add' := phiEval_add A c
  map_smul' := phiEval_smul_scalar A c

@[simp, grind =] theorem phiLinearMap_apply {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (f : Fin n → MvPolynomial (Fin k) R) : phiLinearMap A c f = phiEval A c f := by rfl

@[simp] theorem phiEval_ratToRealPolyTuple {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (g : Fin n → MvPolynomial (Fin k) ℚ) :
    phiEval (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i)) (ratToRealPolyTuple g) =
      ratToRealVec (phiEval A c g) := by
  rw [phiEval_def, phiEval_def, show (fun j ↦ (ratToRealMat (A j)).transpose) =
    (fun j ↦ ratToRealMat (A j).transpose) from funext fun j ↦ (ratToRealMat_transpose (A j)).symm]
  ext l; simp only [Finset.sum_apply, ratToRealPolyTuple_apply, evalMatrix_ratToRealPoly,
    ratToRealMat_mulVec, ratToRealVec_apply, Rat.cast_sum]

/-- The $\mathbb{A}$-submodule
$\mathcal{M} = \ker(\varphi) = \{(f_1, \dots, f_n) \in \mathbb{A}^n \mid
  \sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i = 0\}$
of $\mathbb{A}^n = (R[X_1, \dots, X_k])^n$. -/
noncomputable def kernelSubmodule {d k n : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (c : Fin n → Fin d → R) :
    Submodule (MvPolynomial (Fin k) R) (Fin n → MvPolynomial (Fin k) R) where
  carrier := {f | phiEval A c f = 0}
  add_mem' {f g} hf hg := by change phiEval A c (f + g) = 0; rw [phiEval_add, hf, hg, add_zero]
  zero_mem' := phiEval_zero A c
  smul_mem' p {f} hf := by
    change phiEval A c (p • f) = 0; rw [hA.phiEval_smul_poly, hf, Matrix.mulVec_zero]

theorem kernelSubmodule_def {d k n : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (c : Fin n → Fin d → R) :
    (kernelSubmodule hA c : Set (Fin n → MvPolynomial (Fin k) R)) =
      {f | phiEval A c f = 0} := by rfl

@[simp, grind =] theorem mem_kernelSubmodule {d k n : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (c : Fin n → Fin d → R)
    {f : Fin n → MvPolynomial (Fin k) R} : f ∈ kernelSubmodule hA c ↔ phiEval A c f = 0 := Iff.rfl

/-- A rational polynomial tuple `g` belongs to `kernelSubmodule hA c` if and only if its real cast
`ratToRealPolyTuple g` belongs to the real kernel submodule. -/
theorem ratToRealPolyTuple_mem_kernelSubmodule_iff {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (c : Fin n → Fin d → ℚ)
    {g : Fin n → MvPolynomial (Fin k) ℚ} :
    ratToRealPolyTuple g ∈ kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)) ↔
      g ∈ kernelSubmodule hA c := by
  rw [mem_kernelSubmodule, mem_kernelSubmodule, phiEval_ratToRealPolyTuple, ratToRealVec_eq_zero]

/-! ### Section 2: Characteristic Polynomials $F_1, \dots, F_k$ and Generator Set $\mathcal{F}$ -/

/-- The characteristic polynomial $F_j(X_j) = \chi_{A_j^\top}(X_j) \in R[X_1, \dots, X_k]$ of
$A_j^\top$ embedded in the $j$-th variable $X_j$. -/
noncomputable def charpolyMv {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) : MvPolynomial (Fin k) R :=
  Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R) ((A j).transpose.charpoly)

theorem charpolyMv_def {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) :
    charpolyMv A j =
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R)
        ((A j).transpose.charpoly) := by rfl

/-- By the Cayley–Hamilton theorem, evaluating $F_j(X_j)$ on the commuting transposed matrices
$(A_1^\top, \dots, A_k^\top)$ yields $F_j(A_j^\top) = 0$. -/
theorem AreCommuting.evalMatrix_transpose_charpolyMv {d k : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (j : Fin k) :
    evalMatrix (fun l ↦ (A l).transpose) (charpolyMv A j) = 0 := by
  rw [charpolyMv_def, evalMatrix_aeval_X hA.transpose j, Matrix.aeval_self_charpoly]

/-- For every $j \in \{1, \dots, k\}$ and $i \in \{1, \dots, n\}$, the tuple
$F_j \boldsymbol{e}_i$ belongs to the kernel module $\mathcal{M}$. -/
theorem AreCommuting.charpolyMv_smul_stdBasis_mem_kernelSubmodule {d k n : ℕ} {R : Type*}
    [CommRing R] {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A)
    (c : Fin n → Fin d → R) (j : Fin k) (i : Fin n) :
    charpolyMv A j • stdBasisPolyTuple i ∈ kernelSubmodule hA c := by
  rw [mem_kernelSubmodule, phiEval_smul_stdBasisPolyTuple, hA.evalMatrix_transpose_charpolyMv,
    Matrix.zero_mulVec]

/-- The finite set $\mathcal{F} = \{F_j \boldsymbol{e}_i \mid 1 \le j \le k, 1 \le i \le n\}$ of
characteristic-polynomial generators of $\mathcal{M}$. -/
noncomputable def charpolyGenerators {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) : Finset (Fin n → MvPolynomial (Fin k) R) := by
  classical
  exact Finset.univ.biUnion
    (fun j : Fin k ↦ Finset.univ.image (fun i : Fin n ↦ charpolyMv A j • stdBasisPolyTuple i))

theorem charpolyGenerators_def {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) :
    (charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) = by
      classical
      exact Finset.univ.biUnion (fun j : Fin k ↦
        Finset.univ.image (fun i : Fin n ↦ charpolyMv A j • stdBasisPolyTuple i)) := by rfl

@[simp] theorem mem_charpolyGenerators_iff {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) {f : Fin n → MvPolynomial (Fin k) R} :
    f ∈ charpolyGenerators A ↔
      ∃ j : Fin k, ∃ i : Fin n, charpolyMv A j • stdBasisPolyTuple i = f := by
  classical simp [charpolyGenerators_def]

/-- Every generator $F_j \boldsymbol{e}_i$ belongs to $\mathcal{F}$. -/
theorem charpolyMv_smul_stdBasis_mem_charpolyGenerators {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (i : Fin n) :
    charpolyMv A j • stdBasisPolyTuple i ∈
      (charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) :=
  (mem_charpolyGenerators_iff A).mpr ⟨j, i, rfl⟩

/-- The set $\mathcal{F}$ of characteristic-polynomial generators is contained in the kernel
module $\mathcal{M}$. -/
theorem charpolyGenerators_subset_kernelSubmodule {d k n : ℕ} {R : Type*} [CommRing R]
    {A : Fin k → Matrix (Fin d) (Fin d) R} (hA : AreCommuting A) (c : Fin n → Fin d → R) :
    ((charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) :
      Set (Fin n → MvPolynomial (Fin k) R)) ⊆ kernelSubmodule hA c := by
  rintro f hf; obtain ⟨j, i, rfl⟩ := (mem_charpolyGenerators_iff A).mp (Finset.mem_coe.mp hf)
  exact hA.charpolyMv_smul_stdBasis_mem_kernelSubmodule c j i

@[simp] theorem ratToRealPoly_charpolyMv {d k : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (j : Fin k) :
    ratToRealPoly (charpolyMv A j) = charpolyMv (fun l ↦ ratToRealMat (A l)) j := by
  rw [charpolyMv_def, charpolyMv_def, ← ratToRealMat_transpose, ratToRealMat_def,
    Matrix.charpoly_map]
  induction (A j).transpose.charpoly using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial m q =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
      ratToRealPoly_X, MvPolynomial.algebraMap_eq, ratToRealPoly_C]; rfl

@[simp] theorem image_ratToRealPolyTuple_charpolyGenerators {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    ratToRealPolyTuple '' ((charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) ℚ)) :
        Set (Fin n → MvPolynomial (Fin k) ℚ)) =
      ((charpolyGenerators (fun l ↦ ratToRealMat (A l)) :
        Finset (Fin n → MvPolynomial (Fin k) ℝ)) : Set (Fin n → MvPolynomial (Fin k) ℝ)) := by
  ext f; simp only [Set.mem_image, Finset.mem_coe, mem_charpolyGenerators_iff]
  refine ⟨fun ⟨g, ⟨j, i, hj⟩, hg⟩ ↦ ⟨j, i, ?_⟩,
    fun ⟨j, i, hf⟩ ↦ ⟨charpolyMv A j • stdBasisPolyTuple i, ⟨j, i, rfl⟩, ?_⟩⟩
  · rw [← hg, ← hj, ratToRealPolyTuple_smul, ratToRealPoly_charpolyMv,
      ratToRealPolyTuple_stdBasisPolyTuple]
  · rw [← hf, ratToRealPolyTuple_smul, ratToRealPoly_charpolyMv,
      ratToRealPolyTuple_stdBasisPolyTuple]

/-! ### Section 3: Bounded-Degree Monomials $S$, Linear Map $\lambda$, and Basis $\mathcal{R}$ -/

/-- The index type `(Fin k → Fin d) × Fin n` parameterizing the finite set
$S = \{X_1^{n_1} \cdots X_k^{n_k} \boldsymbol{e}_i \mid n_1 < d, \dots, n_k < d, 1 \le i \le n\}$
of bounded-degree monomial tuples. -/
abbrev BoundedMonomialIdx (d k n : ℕ) : Type := (Fin k → Fin d) × Fin n

/-- The bounded-degree monomial tuple $X_1^{n_1} \cdots X_k^{n_k} \boldsymbol{e}_i \in \mathbb{A}^n$
associated to an index `idx : (Fin k → Fin d) × Fin n`. -/
noncomputable def boundedMonomialTuple {d k n : ℕ} {R : Type*} [CommSemiring R]
    (idx : (Fin k → Fin d) × Fin n) : Fin n → MvPolynomial (Fin k) R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ (idx.1 j : ℕ))) (1 : R) •
    stdBasisPolyTuple idx.2

theorem boundedMonomialTuple_def {d k n : ℕ} {R : Type*} [CommSemiring R]
    (idx : (Fin k → Fin d) × Fin n) :
    (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) R) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ (idx.1 j : ℕ))) (1 : R) •
        stdBasisPolyTuple idx.2 := by rfl

@[simp] theorem ratToRealPolyTuple_boundedMonomialTuple {d k n : ℕ}
    (idx : (Fin k → Fin d) × Fin n) :
    ratToRealPolyTuple (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) ℚ) =
      boundedMonomialTuple idx := by
  rw [boundedMonomialTuple_def, boundedMonomialTuple_def, ratToRealPolyTuple_smul,
    ratToRealPoly_monomial, Rat.cast_one, ratToRealPolyTuple_stdBasisPolyTuple]

/-- The finite set $S \subseteq \mathbb{A}^n$ of bounded-degree monomial tuples
$X_1^{n_1} \cdots X_k^{n_k} \boldsymbol{e}_i$ with $n_j < d$ for all $j$. -/
noncomputable def boundedMonomialSet (d k n : ℕ) (R : Type*) [CommSemiring R] :
    Finset (Fin n → MvPolynomial (Fin k) R) := by
  classical exact (Finset.univ : Finset ((Fin k → Fin d) × Fin n)).image boundedMonomialTuple

theorem boundedMonomialSet_def (d k n : ℕ) (R : Type*) [CommSemiring R] :
    boundedMonomialSet d k n R = by
      classical
      exact (Finset.univ : Finset ((Fin k → Fin d) × Fin n)).image boundedMonomialTuple := by rfl

/-- The $R$-linear embedding $R^S \to \mathbb{A}^n$ sending a family of coefficients
$r : ((Fin k → Fin d) × Fin n) → R$ to $\sum_{s \in S} r_s s$. -/
noncomputable def embedBoundedMonomials (d k n : ℕ) (R : Type*) [CommRing R] :
    (((Fin k → Fin d) × Fin n) → R) →ₗ[R] (Fin n → MvPolynomial (Fin k) R) where
  toFun r := ∑ idx : (Fin k → Fin d) × Fin n,
    r idx • (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) R)
  map_add' r₁ r₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem embedBoundedMonomials_def (d k n : ℕ) (R : Type*) [CommRing R]
    (r : ((Fin k → Fin d) × Fin n) → R) :
    embedBoundedMonomials d k n R r = ∑ idx : (Fin k → Fin d) × Fin n,
      r idx • (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) R) := by rfl

@[simp] theorem ratToRealPolyTuple_sum {k n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Fin n → MvPolynomial (Fin k) ℚ) :
    ratToRealPolyTuple (∑ a ∈ s, g a) = ∑ a ∈ s, ratToRealPolyTuple (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, ratToRealPolyTuple_add, ih, Finset.sum_insert ha]

@[simp] theorem ratToRealPolyTuple_embedBoundedMonomials {d k n : ℕ}
    (r : ((Fin k → Fin d) × Fin n) → ℚ) :
    ratToRealPolyTuple (embedBoundedMonomials d k n ℚ r) =
      embedBoundedMonomials d k n ℝ (fun idx ↦ (r idx : ℝ)) := by
  rw [embedBoundedMonomials_def, embedBoundedMonomials_def, ratToRealPolyTuple_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [show r idx • (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) ℚ) =
      (MvPolynomial.C (r idx) : MvPolynomial (Fin k) ℚ) • boundedMonomialTuple idx from by
      ext i; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    show (r idx : ℝ) • (boundedMonomialTuple idx : Fin n → MvPolynomial (Fin k) ℝ) =
      (MvPolynomial.C (r idx : ℝ) : MvPolynomial (Fin k) ℝ) • boundedMonomialTuple idx from by
      ext i; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    ratToRealPolyTuple_smul, ratToRealPoly_C, ratToRealPolyTuple_boundedMonomialTuple]

/-- The $R$-linear map $\lambda : R^S \to R^d$ sending $(r_s)_{s \in S}$ to
$\sum_{s \in S} r_s \varphi(s)$. -/
noncomputable def lambdaMap {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R) :
    (((Fin k → Fin d) × Fin n) → R) →ₗ[R] (Fin d → R) :=
  (phiLinearMap A c).comp (embedBoundedMonomials d k n R)

theorem lambdaMap_def {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R) :
    lambdaMap A c = (phiLinearMap A c).comp (embedBoundedMonomials d k n R) := by rfl

@[simp, grind =] theorem phiEval_embedBoundedMonomials {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (r : ((Fin k → Fin d) × Fin n) → R) :
    phiEval A c (embedBoundedMonomials d k n R r) = lambdaMap A c r := by rfl

theorem lambdaMap_apply {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (c : Fin n → Fin d → R)
    (r : ((Fin k → Fin d) × Fin n) → R) :
    lambdaMap A c r =
      ∑ idx : (Fin k → Fin d) × Fin n,
        r idx • phiEval A c (boundedMonomialTuple idx) := by
  rw [← phiEval_embedBoundedMonomials, embedBoundedMonomials_def, phiEval_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ phiEval_smul_scalar A c (r idx) _

/-- The finite set $\mathcal{R} \subseteq \mathbb{A}^n$ of polynomial tuples obtained by embedding
a $K$-basis of $\ker(\lambda)$ into $\mathbb{A}^n$ via `embedBoundedMonomials`. -/
noncomputable def kerLambdaGenerators {d k n : ℕ} {K : Type*} [Field K]
    (A : Fin k → Matrix (Fin d) (Fin d) K) (c : Fin n → Fin d → K) :
    Finset (Fin n → MvPolynomial (Fin k) K) := by
  classical
  exact Finset.univ.image fun b : Fin (Module.finrank K (LinearMap.ker (lambdaMap A c))) ↦
    embedBoundedMonomials d k n K ((Module.finBasis K (LinearMap.ker (lambdaMap A c)) b :
      LinearMap.ker (lambdaMap A c)) : ((Fin k → Fin d) × Fin n) → K)

theorem kerLambdaGenerators_def {d k n : ℕ} {K : Type*} [Field K]
    (A : Fin k → Matrix (Fin d) (Fin d) K) (c : Fin n → Fin d → K) :
    kerLambdaGenerators A c = by
      classical
      exact Finset.univ.image fun b : Fin (Module.finrank K (LinearMap.ker (lambdaMap A c))) ↦
        embedBoundedMonomials d k n K ((Module.finBasis K (LinearMap.ker (lambdaMap A c)) b :
          LinearMap.ker (lambdaMap A c)) : ((Fin k → Fin d) × Fin n) → K) := by rfl

@[simp]
theorem mem_kerLambdaGenerators_iff {d k n : ℕ} {K : Type*} [Field K]
    (A : Fin k → Matrix (Fin d) (Fin d) K) (c : Fin n → Fin d → K)
    {f : Fin n → MvPolynomial (Fin k) K} :
    f ∈ kerLambdaGenerators A c ↔
      ∃ b : Fin (Module.finrank K (LinearMap.ker (lambdaMap A c))),
        embedBoundedMonomials d k n K
          ((Module.finBasis K (LinearMap.ker (lambdaMap A c)) b :
            LinearMap.ker (lambdaMap A c)) : ((Fin k → Fin d) × Fin n) → K) = f := by
  classical simp [kerLambdaGenerators_def]

/-- The generator set $\mathcal{R}$ is contained in the kernel module $\mathcal{M}$. -/
theorem kerLambdaGenerators_subset_kernelSubmodule {d k n : ℕ} {K : Type*} [Field K]
    {A : Fin k → Matrix (Fin d) (Fin d) K} (hA : AreCommuting A) (c : Fin n → Fin d → K) :
    (kerLambdaGenerators A c : Set (Fin n → MvPolynomial (Fin k) K)) ⊆ kernelSubmodule hA c := by
  rintro f hf; obtain ⟨b, rfl⟩ := (mem_kerLambdaGenerators_iff A c).mp (Finset.mem_coe.mp hf)
  rw [SetLike.mem_coe, mem_kernelSubmodule, phiEval_embedBoundedMonomials]
  exact (Module.finBasis K (LinearMap.ker (lambdaMap A c)) b).2

/-- For every $r \in \ker(\lambda)$, its polynomial-tuple embedding
$\sum_{s \in S} r_s s$ lies in the $\mathbb{A}$-submodule spanned by $\mathcal{R}$. -/
theorem embedBoundedMonomials_mem_span_kerLambdaGenerators {d k n : ℕ} {K : Type*} [Field K]
    (A : Fin k → Matrix (Fin d) (Fin d) K) (c : Fin n → Fin d → K)
    {r : ((Fin k → Fin d) × Fin n) → K} (hr : r ∈ LinearMap.ker (lambdaMap A c)) :
    embedBoundedMonomials d k n K r ∈
      Submodule.span (MvPolynomial (Fin k) K)
        (kerLambdaGenerators A c : Set (Fin n → MvPolynomial (Fin k) K)) := by
  let B := Module.finBasis K (LinearMap.ker (lambdaMap A c))
  let v := fun b ↦ ((B b : LinearMap.ker (lambdaMap A c)) : ((Fin k → Fin d) × Fin n) → K)
  have hr_eq : (⟨r, hr⟩ : LinearMap.ker (lambdaMap A c)) =
      ∑ b, (B.repr ⟨r, hr⟩ b) • B b := (B.sum_repr ⟨r, hr⟩).symm
  have hr_val : r = (LinearMap.ker (lambdaMap A c)).subtype ⟨r, hr⟩ := rfl
  rw [hr_val, hr_eq, map_sum, map_sum]; refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, Submodule.subtype_apply,
    show (B.repr ⟨r, hr⟩ b) • embedBoundedMonomials d k n K (v b) =
      (MvPolynomial.C (B.repr ⟨r, hr⟩ b) : MvPolynomial (Fin k) K) •
        embedBoundedMonomials d k n K (v b) from by
        ext i; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Finset.mem_coe.mpr ((mem_kerLambdaGenerators_iff A c).mpr ⟨b, rfl⟩)))

/-! ### Section 4: Euclidean Division by $F_1, \dots, F_k$ and Proposition 3 -/

private noncomputable def charpolyRem {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) : Polynomial R :=
  Polynomial.X ^ e %ₘ (A j).transpose.charpoly

private noncomputable def charpolyQuot {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) : Polynomial R :=
  Polynomial.X ^ e /ₘ (A j).transpose.charpoly

private theorem charpolyRem_add_charpoly_mul_charpolyQuot {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) :
    charpolyRem A j e + (A j).transpose.charpoly * charpolyQuot A j e = Polynomial.X ^ e :=
  Polynomial.modByMonic_add_div (Polynomial.X ^ e) (A j).transpose.charpoly

private theorem lt_of_mem_support_charpolyRem {d k : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ)
    {a : ℕ} (ha : a ∈ (charpolyRem A j e).support) : a < d := by
  by_cases hd : d = 0
  · subst hd; simp [charpolyRem] at ha
  · have hdeg_lt : (charpolyRem A j e).degree < (A j).transpose.charpoly.degree :=
      Polynomial.degree_modByMonic_lt (Polynomial.X ^ e) (Matrix.charpoly_monic (A j).transpose)
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at hdeg_lt
    exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt
      (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp ha)) hdeg_lt)

private noncomputable def charpolyRemMv {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) : MvPolynomial (Fin k) R :=
  Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R) (charpolyRem A j e)

private noncomputable def charpolyIdeal {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) : Ideal (MvPolynomial (Fin k) R) :=
  Ideal.span (Set.range (charpolyMv A))

private theorem X_pow_sub_charpolyRemMv_mem_charpolyIdeal {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) :
    (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ e - charpolyRemMv A j e ∈ charpolyIdeal A := by
  have hdiv := congrArg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R))
    (charpolyRem_add_charpoly_mul_charpolyQuot A j e)
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at hdiv
  rw [show (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ e - charpolyRemMv A j e = charpolyMv A j *
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) R) (charpolyQuot A j e) from by
        rw [← hdiv, charpolyRemMv, charpolyMv_def]; ring]
  exact Ideal.mul_mem_right _ (charpolyIdeal A) (Ideal.subset_span ⟨j, rfl⟩)

private theorem prod_X_pow_sub_prod_charpolyRemMv_mem_charpolyIdeal {d k : ℕ} {R : Type*}
    [CommRing R] (A : Fin k → Matrix (Fin d) (Fin d) R) (s : Finset (Fin k)) (m : Fin k →₀ ℕ) :
    (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ m j) -
      (∏ j ∈ s, charpolyRemMv A j (m j)) ∈ charpolyIdeal A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s hj₀ ih =>
    rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀, show _ * _ - _ * _ =
      ((MvPolynomial.X j₀ : MvPolynomial (Fin k) R) ^ m j₀ - charpolyRemMv A j₀ (m j₀)) *
        (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ m j) +
      charpolyRemMv A j₀ (m j₀) * ((∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ m j) -
        (∏ j ∈ s, charpolyRemMv A j (m j))) from by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _
      (X_pow_sub_charpolyRemMv_mem_charpolyIdeal _ _ _)) (Ideal.mul_mem_left _ _ ih)

private noncomputable def boundedOnSubmodule (d k : ℕ) (s : Finset (Fin k))
    (R : Type*) [CommRing R] : Submodule R (MvPolynomial (Fin k) R) :=
  Submodule.span R {p : MvPolynomial (Fin k) R |
    ∃ m : Fin k →₀ ℕ, (∀ j ∈ s, m j < d) ∧ (∀ j ∉ s, m j = 0) ∧
      p = MvPolynomial.monomial m 1}

private theorem one_mem_boundedOnSubmodule_empty (d k : ℕ) (R : Type*) [CommRing R] :
    (1 : MvPolynomial (Fin k) R) ∈ boundedOnSubmodule d k ∅ R :=
  Submodule.subset_span ⟨0, fun j hj ↦ (Finset.notMem_empty j hj).elim, fun _ _ ↦ rfl,
    by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩

private theorem monomial_single_mul_mem_boundedOnSubmodule_insert {d k : ℕ} {R : Type*}
    [CommRing R] {s : Finset (Fin k)} {j₀ : Fin k} (hj₀ : j₀ ∉ s) {a : ℕ} (ha : a < d)
    (c : R) {p : MvPolynomial (Fin k) R} (hp : p ∈ boundedOnSubmodule d k s R) :
    MvPolynomial.monomial (Finsupp.single j₀ a) c * p ∈
      boundedOnSubmodule d k (insert j₀ s) R := by
  change p ∈ (boundedOnSubmodule d k (insert j₀ s) R).comap
    (LinearMap.mulLeft R (MvPolynomial.monomial (Finsupp.single j₀ a) c))
  refine Submodule.span_le.mpr ?_ hp; rintro _ ⟨m, hm_lt, hm_zero, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]; dsimp only [LinearMap.mulLeft_apply]
  rw [MvPolynomial.monomial_mul_monomial, mul_one, show MvPolynomial.monomial
    (Finsupp.single j₀ a + m) c = c • MvPolynomial.monomial (Finsupp.single j₀ a + m) (1 : R)
    from by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ c (Submodule.subset_span ⟨Finsupp.single j₀ a + m, ?_, ?_, rfl⟩)
  · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [hm_zero j hj₀, ha]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h : j = j₀ ↦ hj₀ (h ▸ hj)), zero_add]
      exact hm_lt j hj
  · intro j hj; rw [Finset.mem_insert, not_or] at hj
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, zero_add]; exact hm_zero j hj.2

private theorem charpolyRemMv_eq_sum_monomial {d k : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (j : Fin k) (e : ℕ) :
    charpolyRemMv A j e = ∑ a ∈ (charpolyRem A j e).support,
      MvPolynomial.monomial (Finsupp.single j a) ((charpolyRem A j e).coeff a) := by
  rw [charpolyRemMv]; conv_lhs => rw [Polynomial.as_sum_support (charpolyRem A j e)]
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one]

private theorem prod_charpolyRemMv_mem_boundedOnSubmodule {d k : ℕ} {R : Type*} [CommRing R]
    [Nontrivial R] (A : Fin k → Matrix (Fin d) (Fin d) R) (s : Finset (Fin k))
    (m : Fin k →₀ ℕ) : ∏ j ∈ s, charpolyRemMv A j (m j) ∈ boundedOnSubmodule d k s R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_boundedOnSubmodule_empty d k R
  | @insert j₀ s hj₀ ih =>
    rw [Finset.prod_insert hj₀, charpolyRemMv_eq_sum_monomial, Finset.sum_mul]
    exact Submodule.sum_mem _ fun a ha ↦ monomial_single_mul_mem_boundedOnSubmodule_insert hj₀
      (lt_of_mem_support_charpolyRem A j₀ (m j₀) ha) _ ih

private theorem monomial_one_eq_prod_X_pow {k : ℕ} {R : Type*} [CommSemiring R] (m : Fin k →₀ ℕ) :
    MvPolynomial.monomial m (1 : R) =
      ∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) R) ^ m j := by
  rw [MvPolynomial.monomial_eq, map_one,
    one_mul]; exact Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _)

private theorem exists_boundedOn_univ_add_mem_charpolyIdeal {d k : ℕ} {R : Type*} [CommRing R]
    [Nontrivial R] (A : Fin k → Matrix (Fin d) (Fin d) R) (p : MvPolynomial (Fin k) R) :
    ∃ p₁ ∈ boundedOnSubmodule d k Finset.univ R, ∃ p₂ ∈ charpolyIdeal A, p = p₁ + p₂ := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    let q := ∏ j : Fin k, charpolyRemMv A j (m j)
    refine ⟨r • q, Submodule.smul_mem _ r (prod_charpolyRemMv_mem_boundedOnSubmodule A
      Finset.univ m), MvPolynomial.C r * (MvPolynomial.monomial m 1 - q), ?_, ?_⟩
    · rw [monomial_one_eq_prod_X_pow]; exact Ideal.mul_mem_left (charpolyIdeal A) (MvPolynomial.C r)
        (prod_X_pow_sub_prod_charpolyRemMv_mem_charpolyIdeal A Finset.univ m)
    · rw [show MvPolynomial.monomial m r = MvPolynomial.C r * MvPolynomial.monomial m 1 from by
          rw [MvPolynomial.C_mul_monomial, mul_one], show r • q = MvPolynomial.C r * q from by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]]; ring
  | add p q hp hq =>
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp; obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
    exact ⟨p₁ + q₁, Submodule.add_mem _ hp₁ hq₁, p₂ + q₂, Ideal.add_mem _ hp₂ hq₂, by abel⟩

private theorem smul_stdBasis_mem_range_embedBoundedMonomials_of_mem_boundedOnSubmodule
    {d k n : ℕ} {R : Type*} [CommRing R] {p : MvPolynomial (Fin k) R}
    (hp : p ∈ boundedOnSubmodule d k Finset.univ R) (i : Fin n) :
    p • stdBasisPolyTuple i ∈ LinearMap.range (embedBoundedMonomials d k n R) := by
  change p ∈ (LinearMap.range (embedBoundedMonomials d k n R)).comap
    ((LinearMap.lsmul (MvPolynomial (Fin k) R)
      (Fin n → MvPolynomial (Fin k) R)).flip (stdBasisPolyTuple i) |>.restrictScalars R)
  refine Submodule.span_le.mpr ?_ hp; rintro _ ⟨m, hm_lt, _, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_range]
  let idx : (Fin k → Fin d) × Fin n := (fun j ↦ ⟨m j, hm_lt j (Finset.mem_univ j)⟩, i)
  classical
  refine ⟨Pi.single idx 1, ?_⟩
  change embedBoundedMonomials d k n R (Pi.single idx 1) =
    (MvPolynomial.monomial m (1 : R) • stdBasisPolyTuple i : Fin n → MvPolynomial (Fin k) R)
  rw [embedBoundedMonomials_def, Finset.sum_eq_single idx]
  · simp only [Pi.single_eq_same, one_smul, boundedMonomialTuple_def]; congr 2; ext j; simp [idx]
  · intro idx' _ hne; simp [hne]
  · simp

private theorem smul_stdBasis_mem_span_charpolyGenerators_of_mem_charpolyIdeal
    {d k n : ℕ} {R : Type*} [CommRing R] (A : Fin k → Matrix (Fin d) (Fin d) R)
    {p : MvPolynomial (Fin k) R} (hp : p ∈ charpolyIdeal A) (i : Fin n) :
    p • stdBasisPolyTuple i ∈ Submodule.span (MvPolynomial (Fin k) R)
      ((charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) :
        Set (Fin n → MvPolynomial (Fin k) R)) := by
  change p ∈ (Submodule.span (MvPolynomial (Fin k) R)
    ((charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) :
      Set (Fin n → MvPolynomial (Fin k) R))).comap
    ((LinearMap.lsmul (MvPolynomial (Fin k) R)
      (Fin n → MvPolynomial (Fin k) R)).flip (stdBasisPolyTuple i))
  refine Ideal.span_le.mpr ?_ hp; rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap]
  exact Submodule.subset_span (charpolyMv_smul_stdBasis_mem_charpolyGenerators A j i)

/-- **Euclidean Division Decomposition**: every polynomial tuple
$f \in \mathbb{A}^n = (R[X_1, \dots, X_k])^n$ decomposes as $f = f' + f''$ where $f'$ is an
$R$-linear combination of bounded-degree monomial tuples in $S$ and $f''$ lies in the
$\mathbb{A}$-submodule generated by $\mathcal{F} = \{F_j \boldsymbol{e}_i\}$. -/
theorem exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators
    {d k n : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (f : Fin n → MvPolynomial (Fin k) R) :
    ∃ r : ((Fin k → Fin d) × Fin n) → R,
      ∃ f'' ∈ Submodule.span (MvPolynomial (Fin k) R)
        ((charpolyGenerators A : Finset (Fin n → MvPolynomial (Fin k) R)) :
          Set (Fin n → MvPolynomial (Fin k) R)),
        f = embedBoundedMonomials d k n R r + f'' := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact ⟨0, 0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  · have hdecomp : ∀ i : Fin n,
        ∃ p₁ ∈ boundedOnSubmodule d k Finset.univ R, ∃ p₂ ∈ charpolyIdeal A, f i = p₁ + p₂ :=
      fun i ↦ exists_boundedOn_univ_add_mem_charpolyIdeal A (f i)
    choose p₁ hp₁ p₂ hp₂ hfp using hdecomp
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp (Submodule.sum_mem _ (t := Finset.univ) fun i _ ↦
      smul_stdBasis_mem_range_embedBoundedMonomials_of_mem_boundedOnSubmodule (hp₁ i) i)
    refine ⟨r, ∑ i : Fin n, p₂ i • stdBasisPolyTuple i, Submodule.sum_mem _ fun i _ ↦
      smul_stdBasis_mem_span_charpolyGenerators_of_mem_charpolyIdeal A (hp₂ i) i, ?_⟩
    rw [hr, ← Finset.sum_add_distrib]; conv_lhs => rw [← sum_smul_stdBasisPolyTuple f]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hfp i, add_smul]

/-- **Proposition 3**: over any field $K$, the finite union $\mathcal{R} \cup \mathcal{F}$ of
`kerLambdaGenerators A c` and `charpolyGenerators A` generates the kernel module
$\mathcal{M} = \ker(\varphi)$ as a $K[X_1, \dots, X_k]$-module. -/
theorem span_kerLambdaGenerators_union_charpolyGenerators_eq_kernelSubmodule
    {d k n : ℕ} {K : Type*} [Field K]
    {A : Fin k → Matrix (Fin d) (Fin d) K} (hA : AreCommuting A) (c : Fin n → Fin d → K) :
    Submodule.span (MvPolynomial (Fin k) K)
      (((by classical exact kerLambdaGenerators A c ∪ charpolyGenerators A :
          Finset (Fin n → MvPolynomial (Fin k) K)) :
        Set (Fin n → MvPolynomial (Fin k) K))) =
      kernelSubmodule hA c := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le, Finset.coe_union, Set.union_subset_iff]
    exact ⟨kerLambdaGenerators_subset_kernelSubmodule hA c,
      charpolyGenerators_subset_kernelSubmodule hA c⟩
  · intro f hf
    obtain ⟨r, f'', hf'', hf_eq⟩ :=
      exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators A f
    have hf''_ker : f'' ∈ kernelSubmodule hA c :=
      (Submodule.span_le.mpr (charpolyGenerators_subset_kernelSubmodule hA c)) hf''
    have hr_ker : r ∈ LinearMap.ker (lambdaMap A c) := by
      rw [LinearMap.mem_ker, ← phiEval_embedBoundedMonomials, eq_sub_of_add_eq hf_eq.symm,
        phiEval_sub, (mem_kernelSubmodule hA c).mp hf, (mem_kernelSubmodule hA c).mp hf''_ker,
        sub_self]
    rw [hf_eq]; refine Submodule.add_mem _ (Submodule.span_mono ?_
      (embedBoundedMonomials_mem_span_kerLambdaGenerators A c hr_ker)) (Submodule.span_mono ?_ hf'')
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right

/-! ### Section 5: Rational Basis Construction for Rational Input Matrices and Vectors -/

/-- The finite rational generator set
$\mathcal{R}_{\mathbb{Q}} \cup \mathcal{F}_{\mathbb{Q}} \subseteq (\mathbb{Q}[X_1, \dots, X_k])^n$
of the kernel module for rational input matrices $A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$ and
rational constraint vectors $c_1, \dots, c_n \in \mathbb{Q}^d$. -/
noncomputable def rationalKernelBasis {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ) :
    Finset (Fin n → MvPolynomial (Fin k) ℚ) :=
  by classical exact kerLambdaGenerators A c ∪ charpolyGenerators A

theorem rationalKernelBasis_def {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ) :
    rationalKernelBasis A c =
      by classical exact kerLambdaGenerators A c ∪ charpolyGenerators A := by rfl

/-- Over $\mathbb{Q}[X_1, \dots, X_k]$, `rationalKernelBasis A c` generates the rational kernel
submodule `kernelSubmodule hA c`. -/
theorem span_rationalKernelBasis_eq_kernelSubmodule_rat {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (c : Fin n → Fin d → ℚ) :
    Submodule.span (MvPolynomial (Fin k) ℚ)
      (rationalKernelBasis A c : Set (Fin n → MvPolynomial (Fin k) ℚ)) =
      kernelSubmodule hA c := by
  have h := span_kerLambdaGenerators_union_charpolyGenerators_eq_kernelSubmodule hA c
  simp only [rationalKernelBasis_def, Finset.coe_union] at h ⊢; exact h

private theorem ratToRealPolyTuple_mem_span_image {k n : ℕ}
    (s : Set (Fin n → MvPolynomial (Fin k) ℚ)) {g : Fin n → MvPolynomial (Fin k) ℚ}
    (hg : g ∈ Submodule.span (MvPolynomial (Fin k) ℚ) s) :
    ratToRealPolyTuple g ∈
      Submodule.span (MvPolynomial (Fin k) ℝ) (ratToRealPolyTuple '' s) := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [ratToRealPolyTuple_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [ratToRealPolyTuple_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [ratToRealPolyTuple_smul]; exact Submodule.smul_mem _ (ratToRealPoly a) hx

private theorem embedBoundedMonomials_real_mem_span_ratToRealPolyTuple_rationalKernelBasis
    {d k n : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    {r : ((Fin k → Fin d) × Fin n) → ℝ}
    (hr : r ∈ LinearMap.ker (lambdaMap (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i)))) :
    embedBoundedMonomials d k n ℝ r ∈ Submodule.span (MvPolynomial (Fin k) ℝ)
      (ratToRealPolyTuple '' (rationalKernelBasis A c : Set (Fin n → MvPolynomial (Fin k) ℚ))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ) :=
    (Finset.univ : Finset ((Fin k → Fin d) × Fin n)).biUnion (fun idx ↦ (B.repr (r idx)).support)
  let π : Module.Basis.ofVectorSpaceIndex ℚ ℝ → (ℝ →ₗ[ℚ] ℚ) :=
    fun b ↦ (Finsupp.lapply b).comp B.repr.toLinearMap
  let q : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ((Fin k → Fin d) × Fin n) → ℚ :=
    fun b idx ↦ π b (r idx)
  have hq_ker : ∀ b : Module.Basis.ofVectorSpaceIndex ℚ ℝ,
      q b ∈ LinearMap.ker (lambdaMap A c) := by
    intro b; rw [LinearMap.mem_ker]; ext l
    rw [Pi.zero_apply, lambdaMap_apply, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    have hr0 : (lambdaMap (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i)) r) l = 0 :=
      congrFun (LinearMap.mem_ker.mp hr) l
    have hr_sum : (lambdaMap (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i)) r) l =
        ∑ idx : (Fin k → Fin d) × Fin n, phiEval A c (boundedMonomialTuple idx) l • r idx := by
      rw [lambdaMap_apply, Finset.sum_apply]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Pi.smul_apply, ← ratToRealPolyTuple_boundedMonomialTuple, phiEval_ratToRealPolyTuple,
        ratToRealVec_apply, smul_eq_mul, Rat.smul_def, mul_comm]
    have hrepr0 : π b (∑ idx : (Fin k → Fin d) × Fin n,
        phiEval A c (boundedMonomialTuple idx) l • r idx) = 0 := by rw [← hr_sum, hr0, map_zero]
    rw [map_sum] at hrepr0; rw [← hrepr0]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hr_decomp : r = ∑ b ∈ S, B b • (fun idx : (Fin k → Fin d) × Fin n ↦ (q b idx : ℝ)) := by
    ext idx; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, q, π,
      LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
    have htot := (B.linearCombination_repr (r idx)).symm
    rw [Finsupp.linearCombination_apply] at htot; conv_lhs => rw [htot]
    rw [Finsupp.sum_of_support_subset (B.repr (r idx))
      (Finset.subset_biUnion_of_mem (fun idx ↦ (B.repr (r idx)).support) (Finset.mem_univ idx))]
    · exact Finset.sum_congr rfl fun b _ ↦ by rw [Rat.smul_def, mul_comm]
    · intro b _; exact zero_smul ℚ (B b)
  rw [hr_decomp, map_sum]; refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [LinearMap.map_smul, ← ratToRealPolyTuple_embedBoundedMonomials,
    show B b • ratToRealPolyTuple (embedBoundedMonomials d k n ℚ (q b)) =
      (MvPolynomial.C (B b) : MvPolynomial (Fin k) ℝ) •
        ratToRealPolyTuple (embedBoundedMonomials d k n ℚ (q b)) from by
      ext i; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
  refine Submodule.smul_mem _ _ (ratToRealPolyTuple_mem_span_image _ (Submodule.span_mono ?_
    (embedBoundedMonomials_mem_span_kerLambdaGenerators A c (hq_ker b))))
  rw [rationalKernelBasis_def, Finset.coe_union]; exact Set.subset_union_left

/-- When $A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$ and $c_1, \dots, c_n \in \mathbb{Q}^d$ have
rational entries, casting the finite rational basis `rationalKernelBasis A c` to
$(\mathbb{R}[X_1, \dots, X_k])^n$ generates the real kernel module
`kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i))` over
$\mathbb{R}[X_1, \dots, X_k]$. -/
theorem span_ratToRealPolyTuple_rationalKernelBasis_eq_kernelSubmodule_real {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (c : Fin n → Fin d → ℚ) :
    Submodule.span (MvPolynomial (Fin k) ℝ)
      (ratToRealPolyTuple ''
        (rationalKernelBasis A c : Set (Fin n → MvPolynomial (Fin k) ℚ))) =
      kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ratToRealPolyTuple_mem_kernelSubmodule_iff hA, ← SetLike.mem_coe,
      ← span_rationalKernelBasis_eq_kernelSubmodule_rat hA c]; exact Submodule.subset_span hg
  · intro f hf
    obtain ⟨r, f'', hf'', hf_eq⟩ :=
      exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators
        (fun j ↦ ratToRealMat (A j)) f
    have hf''_ker : f'' ∈ kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)) :=
      (Submodule.span_le.mpr (charpolyGenerators_subset_kernelSubmodule hA.ratToRealMat _)) hf''
    have hr_ker : r ∈ LinearMap.ker
        (lambdaMap (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))) := by
      rw [LinearMap.mem_ker, ← phiEval_embedBoundedMonomials, eq_sub_of_add_eq hf_eq.symm,
        phiEval_sub, (mem_kernelSubmodule _ _).mp hf, (mem_kernelSubmodule _ _).mp hf''_ker,
        sub_self]
    rw [hf_eq]; refine Submodule.add_mem _
      (embedBoundedMonomials_real_mem_span_ratToRealPolyTuple_rationalKernelBasis A c hr_ker)
      (Submodule.span_mono ?_ hf'')
    rw [← image_ratToRealPolyTuple_charpolyGenerators A, rationalKernelBasis_def, Finset.coe_union]
    exact Set.image_mono Set.subset_union_right

/-! ### Section 6: Computable Basis Computation for Rational Inputs -/

private theorem list_sum_map_range {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

private def encodeExp {d k : ℕ} (e : Fin k → Fin d) : ℕ := ∑ j : Fin k, (e j).1 * d ^ j.1

private theorem encodeExp_succ {d k : ℕ} (e : Fin (k + 1) → Fin d) :
    encodeExp e = (e 0).1 + d * encodeExp (fun j ↦ e j.succ) := by
  simp only [encodeExp, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ', Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem encodeExp_lt {d k : ℕ} (e : Fin k → Fin d) : encodeExp e < d ^ k := by
  induction k with
  | zero => simp [encodeExp]
  | succ k ih =>
    rw [encodeExp_succ, pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (e 0).2 _)
      (by rw [show d + d * encodeExp (fun j ↦ e j.succ) =
        d * (encodeExp (fun j ↦ e j.succ) + 1) from by ring]; exact Nat.mul_le_mul_left d (ih _))

private theorem decode_encodeExp {d k : ℕ} (e : Fin k → Fin d) (j : Fin k) :
    (encodeExp e / d ^ j.1) % d = (e j).1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (e 0).2
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeExp_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (e 0).2]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, encodeExp_succ,
        Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (e 0).2, zero_add]; exact ih _ j'

private theorem encodeExp_decode {d k rem : ℕ} (hrem : rem < d ^ k) :
    (∑ j : Fin k, ((rem / d ^ j.1) % d) * d ^ j.1) = rem := by
  induction k generalizing rem with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact (Nat.lt_one_iff.mp hrem).symm
  | succ k ih =>
    have hdiv : rem / d < d ^ k := Nat.div_lt_of_lt_mul (pow_succ' d k ▸ hrem)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have htail : ∑ j : Fin k, (rem / (d * d ^ j.1) % d) * (d * d ^ j.1) =
        d * ∑ j : Fin k, (((rem / d) / d ^ j.1) % d) * d ^ j.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih hdiv, Nat.mod_add_div]

private def expEquiv (d k : ℕ) : (Fin k → Fin d) ≃ Fin (d ^ k) where
  toFun e := ⟨encodeExp e, encodeExp_lt e⟩
  invFun rem j := ⟨(rem.1 / d ^ j.1) % d, Nat.mod_lt _ <| Nat.pos_of_ne_zero fun h ↦ by
    have hk0 : k ≠ 0 := fun hk ↦ by subst hk; exact Fin.elim0 j
    subst h; rw [zero_pow hk0] at rem; exact Nat.not_lt_zero _ rem.2⟩
  left_inv e := by ext j; exact decode_encodeExp e j
  right_inv rem := Fin.ext (encodeExp_decode rem.2)

private def boundedIdxEquiv (d k n : ℕ) : BoundedMonomialIdx d k n ≃ Fin (n * d ^ k) where
  toFun p := ⟨p.2.1 * d ^ k + encodeExp p.1, Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (encodeExp_lt p.1) _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (d ^ k) p.2.2)⟩
  invFun idx :=
    (fun j ↦ (expEquiv d k).symm ⟨idx.1 % d ^ k, Nat.mod_lt _ <| Nat.pos_of_ne_zero fun h ↦ by
        rw [h, mul_zero] at idx; exact Nat.not_lt_zero _ idx.2⟩ j,
     ⟨idx.1 / d ^ k, Nat.div_lt_of_lt_mul (mul_comm n (d ^ k) ▸ idx.2)⟩)
  left_inv p := by
    have hdk : 0 < d ^ k := lt_of_le_of_lt (Nat.zero_le _) (encodeExp_lt p.1)
    refine Prod.ext (funext fun j ↦ Fin.ext ?_) (Fin.ext ?_)
    · simp only [expEquiv, Equiv.coe_fn_symm_mk, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (encodeExp_lt p.1)]; exact decode_encodeExp p.1 j
    · dsimp only; rw [mul_comm p.2.1, Nat.mul_add_div hdk, Nat.div_eq_of_lt (encodeExp_lt p.1),
        add_zero]
  right_inv idx := by
    have hdk : 0 < d ^ k := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at idx; exact Nat.not_lt_zero _ idx.2
    have hrem := congrArg Fin.val ((expEquiv d k).right_inv ⟨idx.1 % d ^ k, Nat.mod_lt _ hdk⟩)
    apply Fin.ext; simp only [expEquiv, Equiv.coe_fn_symm_mk] at hrem ⊢
    rw [hrem, mul_comm (idx.1 / d ^ k), Nat.div_add_mod]

private abbrev KernelInput := (ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)
private def listMatTransposeMulVec (d : ℕ) (M : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (List.range d).map fun r ↦ ((List.range d).map fun l ↦ (M.getD l []).getD r 0 * v.getD l 0).sum
private def listMatTransposePowMulVec (d : ℕ) (M : List (List ℚ)) (v : List ℚ) : ℕ → List ℚ
  | 0 => (List.range d).map fun r ↦ v.getD r 0
  | e + 1 => listMatTransposeMulVec d M (listMatTransposePowMulVec d M v e)
private def evalMonomialProdVec (d k : ℕ) (As : List (List (List ℚ))) (v : List ℚ) (rem : ℕ) :
    ℕ → List ℚ
  | 0 => (List.range d).map fun r ↦ v.getD r 0
  | m + 1 => listMatTransposePowMulVec d (As.getD (k - 1 - m) [])
      (evalMonomialProdVec d k As v rem m) ((rem / d ^ (k - 1 - m)) % d)
private def lambdaMatrixLists (d k n : ℕ) (As : List (List (List ℚ))) (cs : List (List ℚ)) :
    List (List ℚ) :=
  (List.range d).map fun r ↦ (List.range (n * d ^ k)).map fun idx ↦
    (evalMonomialProdVec d k As (cs.getD (idx / d ^ k) []) (idx % d ^ k) k).getD r 0
private def decodeExpList (d k rem : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ (rem / d ^ j) % d
private def embedVecToPolyTuple (d k n : ℕ) (v : List ℚ) : List (List (List ℕ × ℚ)) :=
  (List.range n).map fun i ↦ (List.range (d ^ k)).map fun rem ↦
    (decodeExpList d k rem, v.getD (i * d ^ k + rem) 0)
private def charpolyMonomialList (d k j : ℕ) (M : List (List ℚ)) : List (List ℕ × ℚ) :=
  (List.range (d + 1)).map fun a ↦
    ((List.range k).map fun l ↦ if l = j then a else 0,
     (Matrix.computeCharpolyRat (d, M)).getD a 0)
private def singleCoordPolyTuple (n i : ℕ) (p : List (List ℕ × ℚ)) : List (List (List ℕ × ℚ)) :=
  (List.range n).map fun r ↦ if r = i then p else []
private def computeCharpolyGenLists (d k n : ℕ) (As : List (List (List ℚ))) :
    List (List (List (List ℕ × ℚ))) :=
  (List.range (k * n)).map fun idx ↦
    singleCoordPolyTuple n (idx % n) (charpolyMonomialList d k (idx / n) (As.getD (idx / n) []))

/-- Computably produce list-encoded rational polynomial tuples generating $\mathcal{M}$ for input
`((d, k, n), As, cs)` via `Matrix.computeRatKernelBasis` and `Matrix.computeCharpolyRat`. -/
noncomputable def computeKernelBasisLists
    (p : (ℕ × ℕ × ℕ) × List (List (List ℚ)) × List (List ℚ)) :
    List (List (List (List ℕ × ℚ))) :=
  let d := p.1.1; let k := p.1.2.1; let n := p.1.2.2; let As := p.2.1; let cs := p.2.2
  (Matrix.computeRatKernelBasis ((d, n * d ^ k), lambdaMatrixLists d k n As cs)).map
    (embedVecToPolyTuple d k n) ++ computeCharpolyGenLists d k n As

private theorem computeKernelBasisLists_eq (p : KernelInput) :
    computeKernelBasisLists p =
      (Matrix.computeRatKernelBasis ((p.1.1, p.1.2.2 * p.1.1 ^ p.1.2.1),
        lambdaMatrixLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)).map
        (embedVecToPolyTuple p.1.1 p.1.2.1 p.1.2.2) ++
      computeCharpolyGenLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 := rfl

private theorem comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d := (Primrec.list_getD d).to_comp.comp hl hi
private theorem comp_range_map {α β : Type*} [Primcodable α] [Primcodable β]
    {m : α → ℕ} {f : α → ℕ → β} (hm : Computable m) (hf : Computable₂ f) :
    Computable fun a ↦ (List.range (m a)).map (f a) :=
  Computable.list_map (Primrec.list_range.to_comp.comp hm) hf
private theorem comp_d {α : Type*} [Primcodable α] :
    Computable fun q : (ℕ × ℕ × ℕ) × α ↦ q.1.1 := Computable.fst.comp Computable.fst
private theorem comp_k {α : Type*} [Primcodable α] :
    Computable fun q : (ℕ × ℕ × ℕ) × α ↦ q.1.2.1 :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_n {α : Type*} [Primcodable α] :
    Computable fun q : (ℕ × ℕ × ℕ) × α ↦ q.1.2.2 :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)

private theorem computable_listMatTransposeMulVec_aux :
    Computable fun q : ℕ × List (List ℚ) × List ℚ ↦ listMatTransposeMulVec q.1 q.2.1 q.2.2 := by
  have hterm : Computable₂ fun (s : (ℕ × List (List ℚ) × List ℚ) × ℕ) (l : ℕ) ↦
      (s.1.2.1.getD l []).getD s.2 0 * s.1.2.2.getD l 0 := by
    have hs : Computable fun x : ((ℕ × List (List ℚ) × List ℚ) × ℕ) × ℕ ↦ x.1 := Computable.fst
    have hM := Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hs))
    have hv := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp hs))
    exact Computable₂.mk <| ((comp_getD (0 : ℚ) (comp_getD ([] : List ℚ) hM Computable.snd)
      (Computable.snd.comp hs)).mul (comp_getD (0 : ℚ) hv Computable.snd)).of_eq fun _ ↦ rfl
  have hrow : Computable₂ fun (q : ℕ × List (List ℚ) × List ℚ) (r : ℕ) ↦
      ((List.range q.1).map fun l ↦ (q.2.1.getD l []).getD r 0 * q.2.2.getD l 0).sum :=
    Computable₂.mk <| (Computable.list_sum <|
      comp_range_map (Computable.fst.comp Computable.fst) hterm).of_eq fun _ ↦ rfl
  exact (comp_range_map Computable.fst hrow).of_eq fun _ ↦ rfl

private theorem computable_listMatTransposePowMulVec_aux :
    Computable fun q : (ℕ × List (List ℚ) × List ℚ) × ℕ ↦
      listMatTransposePowMulVec q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let Q := (ℕ × List (List ℚ) × List ℚ) × ℕ
  have hinit : Computable fun q : Q ↦ (List.range q.1.1).map fun r ↦ q.1.2.2.getD r 0 :=
    comp_range_map (Computable.fst.comp Computable.fst) (Computable₂.mk <| comp_getD (0 : ℚ)
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      Computable.snd)
  let step (q : Q) (ih : ℕ × List ℚ) : List ℚ := listMatTransposeMulVec q.1.1 q.1.2.1 ih.2
  have hstep : Computable₂ step := Computable₂.mk <| (computable_listMatTransposeMulVec_aux.comp
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
        (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ rfl
  refine (Computable.nat_rec Computable.snd hinit hstep).of_eq fun ⟨⟨d, M, v⟩, e⟩ ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => dsimp only [listMatTransposePowMulVec, step]; rw [ih]

private theorem computable_evalMonomialProdVec_aux :
    Computable fun q : ((ℕ × ℕ) × List (List (List ℚ)) × List ℚ × ℕ) × ℕ ↦
      evalMonomialProdVec q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := ((ℕ × ℕ) × List (List (List ℚ)) × List ℚ × ℕ) × ℕ
  have hinit : Computable fun q : Q ↦ (List.range q.1.1.1).map fun r ↦ q.1.2.2.1.getD r 0 :=
    comp_range_map (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable₂.mk <| comp_getD (0 : ℚ) (Computable.fst.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))) Computable.snd)
  let step (q : Q) (ih : ℕ × List ℚ) : List ℚ :=
    listMatTransposePowMulVec q.1.1.1 (q.1.2.1.getD (q.1.1.2 - 1 - ih.1) []) ih.2
      ((q.1.2.2.2 / q.1.1.1 ^ (q.1.1.2 - 1 - ih.1)) % q.1.1.1)
  have hstep : Computable₂ step := by
    have hp : Computable fun x : Q × (ℕ × List ℚ) ↦ x.1.1 := Computable.fst.comp Computable.fst
    have hd := Computable.fst.comp (Computable.fst.comp hp)
    have hj := Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp
      (Computable.snd.comp (Computable.fst.comp hp)) (Computable.const 1))
      (Computable.fst.comp Computable.snd)
    have hM := comp_getD ([] : List (List ℚ)) (Computable.fst.comp (Computable.snd.comp hp)) hj
    have hexp := Primrec.nat_mod.to_comp.comp (Primrec.nat_div.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hp)))
      (Primrec.nat_pow.to_comp.comp hd hj)) hd
    exact Computable₂.mk <| (computable_listMatTransposePowMulVec_aux.comp
      ((hd.pair (hM.pair (Computable.snd.comp Computable.snd))).pair hexp)).of_eq fun _ ↦ rfl
  refine (Computable.nat_rec Computable.snd hinit hstep).of_eq fun ⟨⟨⟨d, k⟩, As, v, rem⟩, m⟩ ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [evalMonomialProdVec, step]; rw [ih]

private theorem computable_lambdaMatrixLists_aux :
    Computable fun p : KernelInput ↦ lambdaMatrixLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  have hdk : Computable fun p : KernelInput ↦ p.1.1 ^ p.1.2.1 :=
    Primrec.nat_pow.to_comp.comp comp_d comp_k
  have hentry : Computable₂ fun (s : KernelInput × ℕ) (idx : ℕ) ↦
      (evalMonomialProdVec s.1.1.1 s.1.1.2.1 s.1.2.1
        (s.1.2.2.getD (idx / s.1.1.1 ^ s.1.1.2.1) [])
        (idx % s.1.1.1 ^ s.1.1.2.1) s.1.1.2.1).getD s.2 0 := by
    have hp : Computable fun x : (KernelInput × ℕ) × ℕ ↦ x.1.1 := Computable.fst.comp Computable.fst
    have hv := comp_getD ([] : List ℚ) (Computable.snd.comp (Computable.snd.comp hp))
      (Primrec.nat_div.to_comp.comp Computable.snd (hdk.comp hp))
    have hrem := Primrec.nat_mod.to_comp.comp Computable.snd (hdk.comp hp)
    have hargs := ((comp_d.comp hp).pair (comp_k.comp hp)).pair
      ((Computable.fst.comp (Computable.snd.comp hp)).pair (hv.pair hrem))
    have heval : Computable fun x : (KernelInput × ℕ) × ℕ ↦
        evalMonomialProdVec x.1.1.1.1 x.1.1.1.2.1 x.1.1.2.1
          (x.1.1.2.2.getD (x.2 / (x.1.1.1.1 ^ x.1.1.1.2.1)) [])
          (x.2 % (x.1.1.1.1 ^ x.1.1.1.2.1)) x.1.1.1.2.1 :=
      (computable_evalMonomialProdVec_aux.comp (hargs.pair (comp_k.comp hp))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (comp_getD (0 : ℚ) heval (Computable.snd.comp Computable.fst)).of_eq
      fun _ ↦ rfl
  have hlen := (Primrec.nat_mul.to_comp.comp comp_n hdk).comp
    (Computable.fst : Computable fun s : KernelInput × ℕ ↦ s.1)
  have hrow : Computable₂ fun (p : KernelInput) (r : ℕ) ↦
      (List.range (p.1.2.2 * p.1.1 ^ p.1.2.1)).map fun idx ↦
        (evalMonomialProdVec p.1.1 p.1.2.1 p.2.1 (p.2.2.getD (idx / p.1.1 ^ p.1.2.1) [])
          (idx % p.1.1 ^ p.1.2.1) p.1.2.1).getD r 0 :=
    Computable₂.mk <| (comp_range_map hlen hentry).of_eq fun _ ↦ rfl
  exact (comp_range_map comp_d hrow).of_eq fun _ ↦ rfl

private theorem computable_decodeExpList :
    Computable fun q : ℕ × ℕ × ℕ ↦ decodeExpList q.1 q.2.1 q.2.2 :=
  (comp_range_map (Computable.fst.comp Computable.snd) <| Computable₂.mk <|
    Primrec.nat_mod.to_comp.comp (Primrec.nat_div.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Primrec.nat_pow.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.fst.comp Computable.fst)).of_eq fun _ ↦ rfl

private theorem computable_embedVecToPolyTuple_aux :
    Computable fun q : (ℕ × ℕ × ℕ) × List ℚ ↦ embedVecToPolyTuple q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hdk : Computable fun q : (ℕ × ℕ × ℕ) × List ℚ ↦ q.1.1 ^ q.1.2.1 :=
    Primrec.nat_pow.to_comp.comp comp_d comp_k
  have hexp : Computable₂ fun (s : ((ℕ × ℕ × ℕ) × List ℚ) × ℕ) (rem : ℕ) ↦
      (decodeExpList s.1.1.1 s.1.1.2.1 rem, s.1.2.getD (s.2 * s.1.1.1 ^ s.1.1.2.1 + rem) 0) := by
    have hq : Computable fun x : (((ℕ × ℕ × ℕ) × List ℚ) × ℕ) × ℕ ↦ x.1.1 :=
      Computable.fst.comp Computable.fst
    have hlist : Computable fun x : (((ℕ × ℕ × ℕ) × List ℚ) × ℕ) × ℕ ↦
        decodeExpList x.1.1.1.1 x.1.1.1.2.1 x.2 :=
      (computable_decodeExpList.comp ((comp_d.comp hq).pair
        ((comp_k.comp hq).pair Computable.snd))).of_eq fun _ ↦ rfl
    have hcoeff := comp_getD (0 : ℚ) (Computable.snd.comp hq) (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.fst) (hdk.comp hq))
      Computable.snd)
    exact Computable₂.mk <| (hlist.pair hcoeff).of_eq fun _ ↦ rfl
  have hrow : Computable₂ fun (q : (ℕ × ℕ × ℕ) × List ℚ) (i : ℕ) ↦
      (List.range (q.1.1 ^ q.1.2.1)).map fun rem ↦
        (decodeExpList q.1.1 q.1.2.1 rem, q.2.getD (i * q.1.1 ^ q.1.2.1 + rem) 0) :=
    Computable₂.mk <| (comp_range_map (hdk.comp Computable.fst) hexp).of_eq fun _ ↦ rfl
  exact (comp_range_map comp_n hrow).of_eq fun _ ↦ rfl

private theorem computable_charpolyMonomialList :
    Computable fun q : (ℕ × ℕ × ℕ) × List (List ℚ) ↦
      charpolyMonomialList q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let Q := (ℕ × ℕ × ℕ) × List (List ℚ)
  have hterm : Computable₂ fun (q : Q) (a : ℕ) ↦
      ((List.range q.1.2.1).map fun l ↦ if l = q.1.2.2 then a else 0,
       (Matrix.computeCharpolyRat (q.1.1, q.2)).getD a 0) := by
    have hq : Computable fun x : Q × ℕ ↦ x.1 := Computable.fst
    have hexp : Computable₂ fun (x : Q × ℕ) (l : ℕ) ↦ if l = x.1.1.2.2 then x.2 else 0 :=
      Computable₂.mk <| (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd
        (comp_n.comp (Computable.fst.comp Computable.fst))) (Computable.snd.comp Computable.fst)
        (Computable.const 0)).of_eq fun ⟨⟨⟨⟨_, _, j⟩, _⟩, a⟩, l⟩ ↦ by by_cases h : l = j <;>
          simp [h]
    have hcp := Matrix.computable_computeCharpolyRat.comp
      ((comp_d.comp hq).pair (Computable.snd.comp hq))
    exact Computable₂.mk <|
      (comp_range_map (comp_k.comp hq) hexp).pair (comp_getD (0 : ℚ) hcp Computable.snd)
  exact (comp_range_map (Computable.succ.comp comp_d) hterm).of_eq fun _ ↦ rfl

private theorem computable_singleCoordPolyTuple :
    Computable fun q : (ℕ × ℕ) × List (List ℕ × ℚ) ↦ singleCoordPolyTuple q.1.1 q.1.2 q.2 := by
  have hcoord : Computable₂ fun (q : (ℕ × ℕ) × List (List ℕ × ℚ)) (r : ℕ) ↦
      if r = q.1.2 then q.2 else [] :=
    Computable₂.mk <| (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd
      (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst) (Computable.const ([] : List (List ℕ × ℚ)))).of_eq
      fun ⟨⟨⟨_, i⟩, _⟩, r⟩ ↦ by by_cases h : r = i <;> simp [h]
  exact (comp_range_map (Computable.fst.comp Computable.fst) hcoord).of_eq fun _ ↦ rfl

private theorem computable_computeCharpolyGenLists_aux :
    Computable fun q : (ℕ × ℕ × ℕ) × List (List (List ℚ)) ↦
      computeCharpolyGenLists q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let Q := (ℕ × ℕ × ℕ) × List (List (List ℚ))
  have hitem : Computable₂ fun (q : Q) (idx : ℕ) ↦
      singleCoordPolyTuple q.1.2.2 (idx % q.1.2.2)
        (charpolyMonomialList q.1.1 q.1.2.1 (idx / q.1.2.2) (q.2.getD (idx / q.1.2.2) [])) := by
    have hq : Computable fun x : Q × ℕ ↦ x.1 := Computable.fst
    have hj := Primrec.nat_div.to_comp.comp Computable.snd (comp_n.comp hq)
    have hi := Primrec.nat_mod.to_comp.comp Computable.snd (comp_n.comp hq)
    have hpoly := computable_charpolyMonomialList.comp (((comp_d.comp hq).pair
      ((comp_k.comp hq).pair hj)).pair (comp_getD ([] : List (List ℚ))
        (Computable.snd.comp hq) hj))
    exact Computable₂.mk <| (computable_singleCoordPolyTuple.comp
      (((comp_n.comp hq).pair hi).pair hpoly)).of_eq fun _ ↦ rfl
  exact (comp_range_map (Primrec.nat_mul.to_comp.comp comp_k comp_n) hitem).of_eq fun _ ↦ rfl

/-- `computeKernelBasisLists` is a total computable function. -/
theorem computable_computeKernelBasisLists : Computable computeKernelBasisLists := by
  have hker : Computable fun p : KernelInput ↦
      Matrix.computeRatKernelBasis ((p.1.1, p.1.2.2 * p.1.1 ^ p.1.2.1),
        lambdaMatrixLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
    (Matrix.computable_computeRatKernelBasis.comp ((comp_d.pair (Primrec.nat_mul.to_comp.comp comp_n
      (Primrec.nat_pow.to_comp.comp comp_d comp_k))).pair computable_lambdaMatrixLists_aux)).of_eq
      fun _ ↦ rfl
  have hmap : Computable₂ fun (p : KernelInput) (v : List ℚ) ↦
      embedVecToPolyTuple p.1.1 p.1.2.1 p.1.2.2 v :=
    Computable₂.mk <| (computable_embedVecToPolyTuple_aux.comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl
  have hkerGens : Computable fun p : KernelInput ↦
      (Matrix.computeRatKernelBasis ((p.1.1, p.1.2.2 * p.1.1 ^ p.1.2.1),
        lambdaMatrixLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)).map
        (embedVecToPolyTuple p.1.1 p.1.2.1 p.1.2.2) :=
    (Computable.list_map hker hmap).of_eq fun _ ↦ rfl
  have hcharGens : Computable fun p : KernelInput ↦
      computeCharpolyGenLists p.1.1 p.1.2.1 p.1.2.2 p.2.1 :=
    (computable_computeCharpolyGenLists_aux.comp
      (Computable.fst.pair (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ rfl
  exact (Computable.list_append.comp hkerGens hcharGens).of_eq
    fun p ↦ (computeKernelBasisLists_eq p).symm

private theorem vecOfList_listMatTransposeMulVec (d : ℕ) (M : List (List ℚ)) (v : List ℚ) :
    Matrix.vecOfList d (listMatTransposeMulVec d M v) =
      (Matrix.matOfLists d d M)ᵀ.mulVec (Matrix.vecOfList d v) := by
  ext r; simp [Matrix.vecOfList_apply, Matrix.matOfLists_apply, listMatTransposeMulVec,
    List.getD_eq_getElem?_getD, list_sum_map_range, Matrix.mulVec, dotProduct]

private theorem vecOfList_listMatTransposePowMulVec (d : ℕ) (M : List (List ℚ)) (v : List ℚ)
    (e : ℕ) : Matrix.vecOfList d (listMatTransposePowMulVec d M v e) =
      ((Matrix.matOfLists d d M)ᵀ ^ e).mulVec (Matrix.vecOfList d v) := by
  induction e with
  | zero => ext r; simp [listMatTransposePowMulVec, Matrix.vecOfList_apply,
    List.getD_eq_getElem?_getD]
  | succ e ih =>
    rw [listMatTransposePowMulVec, vecOfList_listMatTransposeMulVec, ih, pow_succ',
      Matrix.mulVec_mulVec]

private theorem vecOfList_evalMonomialProdVec (d k : ℕ) (As : List (List (List ℚ))) (v : List ℚ)
    (rem m : ℕ) (hm : m ≤ k) : Matrix.vecOfList d (evalMonomialProdVec d k As v rem m) =
      (((List.range m).map fun t ↦ (Matrix.matOfLists d d (As.getD (k - m + t) []))ᵀ ^
        ((rem / d ^ (k - m + t)) % d)).prod).mulVec (Matrix.vecOfList d v) := by
  induction m with
  | zero => ext r; simp [evalMonomialProdVec, Matrix.vecOfList_apply, List.getD_eq_getElem?_getD]
  | succ m ih =>
    rw [evalMonomialProdVec, vecOfList_listMatTransposePowMulVec, ih (Nat.le_of_succ_le hm),
      List.range_succ_eq_map, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]
    congr 2
    · rw [show k - (m + 1) + 0 = k - 1 - m by omega]
    · rw [List.map_map]; refine congrArg List.prod (List.map_congr_left fun t _ ↦ ?_)
      simp only [Function.comp_apply, show k - (m + 1) + (t + 1) = k - m + t by omega]

private theorem equivFunOnFinite_symm_apply {k : ℕ} (f : Fin k → ℕ) (j : Fin k) :
    (Finsupp.equivFunOnFinite.symm f) j = f j :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) j

private theorem mulVec_matOfLists_lambdaMatrixLists (d k n : ℕ) (As : List (List (List ℚ)))
    (cs : List (List ℚ)) (w : Fin (n * d ^ k) → ℚ) :
    (Matrix.matOfLists d (n * d ^ k) (lambdaMatrixLists d k n As cs)).mulVec w =
      lambdaMap (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))
        (fun i : Fin n ↦ Matrix.vecOfList d (cs.getD i.1 [])) (w ∘ boundedIdxEquiv d k n) := by
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  have hcol : ∀ idx : Fin (n * d ^ k), Matrix.vecOfList d (evalMonomialProdVec d k As
      (cs.getD (idx.1 / d ^ k) []) (idx.1 % d ^ k) k) =
      phiEval A c (boundedMonomialTuple ((boundedIdxEquiv d k n).symm idx)) := by
    intro idx
    rw [vecOfList_evalMonomialProdVec d k As _ _ k le_rfl, boundedMonomialTuple_def,
      phiEval_smul_stdBasisPolyTuple, evalMatrix_monomial, one_smul, matrixProd_def]
    congr 2; refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at ht1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Nat.sub_self,
      zero_add, equivFunOnFinite_symm_apply]; rfl
  ext r; rw [lambdaMap_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (boundedIdxEquiv d k n).symm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hrow : (lambdaMatrixLists d k n As cs).getD r.1 [] = (List.range (n * d ^ k)).map fun j ↦
      (evalMonomialProdVec d k As (cs.getD (j / d ^ k) []) (j % d ^ k) k).getD r.1 0 := by
    rw [lambdaMatrixLists, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range r.2]; rfl
  have hentry : Matrix.matOfLists d (n * d ^ k) (lambdaMatrixLists d k n As cs) r idx =
      (evalMonomialProdVec d k As (cs.getD (idx.1 / d ^ k) []) (idx.1 % d ^ k) k).getD r.1 0 := by
    rw [Matrix.matOfLists_apply, hrow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range idx.2]; rfl
  have hval := congrFun (hcol idx) r; rw [Matrix.vecOfList_apply] at hval
  rw [hentry, hval, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.apply_symm_apply,
    mul_comm]

private theorem tupleOfMonomialLists_embedVecToPolyTuple (d k n : ℕ) (v : List ℚ) :
    MvPolynomial.tupleOfMonomialLists k n (embedVecToPolyTuple d k n v) =
      embedBoundedMonomials d k n ℚ (Matrix.vecOfList (n * d ^ k) v ∘ boundedIdxEquiv d k n) := by
  funext i; rw [MvPolynomial.tupleOfMonomialLists_apply, embedBoundedMonomials_def,
    Finset.sum_apply, Fintype.sum_prod_type]
  have h1 : (embedVecToPolyTuple d k n v).getD i.1 [] = (List.range (d ^ k)).map
      fun rem ↦ (decodeExpList d k rem, v.getD (i.1 * d ^ k + rem) 0) := by
    rw [embedVecToPolyTuple, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.2]; rfl
  rw [h1, MvPolynomial.ofMonomialList_def, List.map_map,
    list_sum_map_range (A := MvPolynomial (Fin k) ℚ), ← Equiv.sum_comp (expEquiv d k)]
  symm; refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp only [Function.comp_apply, Pi.smul_apply, boundedMonomialTuple_def,
      stdBasisPolyTuple_apply_self, smul_eq_mul, mul_one, Matrix.vecOfList_apply,
      MvPolynomial.smul_monomial, expEquiv, Equiv.coe_fn_mk, boundedIdxEquiv]
    congr 2; ext j; simp only [equivFunOnFinite_symm_apply, decodeExpList,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
      Option.getD_some]; exact (decode_encodeExp e j).symm
  · intro i' _ hne; simp [boundedMonomialTuple_def, stdBasisPolyTuple_apply_ne hne.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem tupleOfMonomialLists_singleCoordPolyTuple (k n : ℕ) (i : Fin n)
    (p : List (List ℕ × ℚ)) :
    MvPolynomial.tupleOfMonomialLists k n (singleCoordPolyTuple n i.1 p) =
      MvPolynomial.ofMonomialList k p • stdBasisPolyTuple i := by
  ext r; rw [MvPolynomial.tupleOfMonomialLists_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hri : r = i
  · subst hri; simp [singleCoordPolyTuple, List.getD_eq_getElem?_getD, r.2]
  · have hne : r.1 ≠ i.1 := fun h ↦ hri (Fin.ext h)
    simp [singleCoordPolyTuple, stdBasisPolyTuple_apply_ne hri, List.getD_eq_getElem?_getD, hne]

private theorem ofMonomialList_charpolyMonomialList (d k : ℕ) (As : List (List (List ℚ)))
    (j : Fin k) : MvPolynomial.ofMonomialList k (charpolyMonomialList d k j.1 (As.getD j.1 [])) =
      charpolyMv (fun l : Fin k ↦ Matrix.matOfLists d d (As.getD l.1 [])) j := by
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun l ↦ Matrix.matOfLists d d (As.getD l.1 [])
  rw [charpolyMonomialList, MvPolynomial.ofMonomialList_def, List.map_map,
    list_sum_map_range (A := MvPolynomial (Fin k) ℚ), charpolyMv_def]
  have hdeg : (A j)ᵀ.charpoly.natDegree < d + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  conv_rhs => rw [Polynomial.as_sum_range' _ (d + 1) hdeg, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, Matrix.getD_computeCharpolyRat_eq_coeff,
    Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one]
  rw [Matrix.charpoly_transpose]; congr 2; ext l
  simp only [equivFunOnFinite_symm_apply, Finsupp.single_apply, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range l.2, Option.map_some, Option.getD_some, Fin.ext_iff,
    eq_comm]

private theorem tupleOfMonomialLists_computeCharpolyGenLists (d k n : ℕ)
    (As : List (List (List ℚ))) :
    MvPolynomial.tupleOfMonomialLists k n '' {t | t ∈ computeCharpolyGenLists d k n As} =
      ((charpolyGenerators (n := n) (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))) :
        Set (Fin n → MvPolynomial (Fin k) ℚ)) := by
  ext f; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_charpolyGenerators_iff,
    computeCharpolyGenLists, List.mem_map, List.mem_range]; constructor
  · rintro ⟨t, ⟨idx, hidx, rfl⟩, rfl⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hidx
    have hj : idx / n < k := Nat.div_lt_of_lt_mul (mul_comm k n ▸ hidx)
    have hi : idx % n < n := Nat.mod_lt _ hn
    refine ⟨⟨idx / n, hj⟩, ⟨idx % n, hi⟩, ?_⟩
    rw [tupleOfMonomialLists_singleCoordPolyTuple k n ⟨idx % n, hi⟩,
      ofMonomialList_charpolyMonomialList d k As ⟨idx / n, hj⟩]
  · rintro ⟨j, i, rfl⟩
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hidx : j.1 * n + i.1 < k * n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n j.2)
    refine ⟨singleCoordPolyTuple n i.1 (charpolyMonomialList d k j.1 (As.getD j.1 [])),
      ⟨j.1 * n + i.1, hidx, by rw [mul_comm j.1, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2,
        add_zero, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.2]⟩, ?_⟩
    rw [tupleOfMonomialLists_singleCoordPolyTuple, ofMonomialList_charpolyMonomialList]

/-- For list-encoded commuting rational matrices `As` and vectors `cs`, the polynomial-tuple image
of `computeKernelBasisLists ((d, k, n), As, cs)` spans `kernelSubmodule hA c`. -/
theorem polySpanOfList_computeKernelBasisLists_eq_kernelSubmodule (d k n : ℕ)
    (As : List (List (List ℚ))) (cs : List (List ℚ))
    (hA : AreCommuting (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))) :
    MvPolynomial.polySpanOfList ((computeKernelBasisLists ((d, k, n), As, cs)).map
        (MvPolynomial.tupleOfMonomialLists k n)) =
      kernelSubmodule hA (fun i : Fin n ↦ Matrix.vecOfList d (cs.getD i.1 [])) := by
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  let M := lambdaMatrixLists d k n As cs
  let G := computeKernelBasisLists ((d, k, n), As, cs)
  have hchar_sub : ((charpolyGenerators (n := n) A) : Set (Fin n → MvPolynomial (Fin k) ℚ)) ⊆
      {g | g ∈ G.map (MvPolynomial.tupleOfMonomialLists k n)} := by
    rw [← tupleOfMonomialLists_computeCharpolyGenLists d k n As]
    rintro _ ⟨t, ht, rfl⟩; exact List.mem_map.mpr ⟨t, List.mem_append_right _ ht, rfl⟩
  rw [MvPolynomial.polySpanOfList_def]; apply le_antisymm
  · rw [Submodule.span_le]; rintro g hg; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    rw [computeKernelBasisLists_eq, List.mem_append] at ht; rcases ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      rw [SetLike.mem_coe, mem_kernelSubmodule, tupleOfMonomialLists_embedVecToPolyTuple,
        phiEval_embedBoundedMonomials, ← mulVec_matOfLists_lambdaMatrixLists]
      exact Matrix.mulVec_computeRatKernelBasis d (n * d ^ k) M hv
    · refine charpolyGenerators_subset_kernelSubmodule hA c ?_
      rw [← tupleOfMonomialLists_computeCharpolyGenLists d k n As]; exact ⟨t, ht, rfl⟩
  · intro f hf
    obtain ⟨r, f'', hf'', hf_eq⟩ :=
      exists_mem_range_embedBoundedMonomials_add_mem_span_charpolyGenerators A f
    have hf''_ker : f'' ∈ kernelSubmodule hA c :=
      (Submodule.span_le.mpr (charpolyGenerators_subset_kernelSubmodule hA c)) hf''
    have hw_ker : (r ∘ (boundedIdxEquiv d k n).symm) ∈
        LinearMap.ker (Matrix.matOfLists d (n * d ^ k) M).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_matOfLists_lambdaMatrixLists,
        show (r ∘ (boundedIdxEquiv d k n).symm) ∘ boundedIdxEquiv d k n = r from by ext p; simp,
        ← phiEval_embedBoundedMonomials, eq_sub_of_add_eq hf_eq.symm, phiEval_sub,
        (mem_kernelSubmodule hA c).mp hf, (mem_kernelSubmodule hA c).mp hf''_ker, sub_self]
    rw [← Matrix.span_image_computeRatKernelBasis d (n * d ^ k) M] at hw_ker
    have hall : ∀ w ∈ Submodule.span ℚ (Matrix.vecOfList (n * d ^ k) ''
        {v | v ∈ Matrix.computeRatKernelBasis ((d, n * d ^ k), M)}),
        embedBoundedMonomials d k n ℚ (w ∘ boundedIdxEquiv d k n) ∈ Submodule.span
          (MvPolynomial (Fin k) ℚ) {g | g ∈ G.map (MvPolynomial.tupleOfMonomialLists k n)} := by
      intro w hw; induction hw using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨v, hv, rfl⟩ := hx; rw [← tupleOfMonomialLists_embedVecToPolyTuple]
        exact Submodule.subset_span (List.mem_map.mpr ⟨embedVecToPolyTuple d k n v,
          List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), rfl⟩)
      | zero =>
        change embedBoundedMonomials d k n ℚ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        change embedBoundedMonomials d k n ℚ (x ∘ boundedIdxEquiv d k n +
          y ∘ boundedIdxEquiv d k n) ∈ _; rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul q x _ hx =>
        change embedBoundedMonomials d k n ℚ (q • (x ∘ boundedIdxEquiv d k n)) ∈ _
        rw [LinearMap.map_smul, show q • embedBoundedMonomials d k n ℚ (x ∘ boundedIdxEquiv d k n) =
          (MvPolynomial.C q : MvPolynomial (Fin k) ℚ) •
            embedBoundedMonomials d k n ℚ (x ∘ boundedIdxEquiv d k n) from by
            ext i; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]]
        exact Submodule.smul_mem _ _ hx
    have hr_sub := hall _ hw_ker
    rw [show (r ∘ (boundedIdxEquiv d k n).symm) ∘ boundedIdxEquiv d k n = r from by ext p; simp]
      at hr_sub
    rw [hf_eq]; exact Submodule.add_mem _ hr_sub (Submodule.span_mono hchar_sub hf'')

private theorem polySpanRealOfLists_eq_span_ratToRealPolyTuple (k n : ℕ)
    (G : List (List (List (List ℕ × ℚ)))) :
    MvPolynomial.polySpanRealOfLists k n G = Submodule.span (MvPolynomial (Fin k) ℝ)
      (ratToRealPolyTuple '' {g | g ∈ G.map (MvPolynomial.tupleOfMonomialLists k n)}) := by
  have hmap (g : Fin n → MvPolynomial (Fin k) ℚ) :
      ratToRealPolyTuple g = fun i ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g i) :=
    funext fun i ↦ by rw [ratToRealPolyTuple_apply, ratToRealPoly_def]
  rw [MvPolynomial.polySpanRealOfLists_def, MvPolynomial.polySpanOfList_def]
  congr 1; ext f; simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
  exact ⟨fun ⟨t, ht, hf⟩ ↦ ⟨MvPolynomial.tupleOfMonomialLists k n t, ⟨t, ht, rfl⟩,
    hf ▸ hmap _⟩, fun ⟨_, ⟨t, ht, rfl⟩, hf⟩ ↦ ⟨t, ht, hf ▸ (hmap _).symm⟩⟩

/-- For list-encoded commuting rational matrices `As` and vectors `cs`, the real cast
`MvPolynomial.polySpanRealOfLists` of `computeKernelBasisLists` equals the real kernel submodule. -/
theorem polySpanRealOfLists_computeKernelBasisLists_eq_kernelSubmodule (d k n : ℕ)
    (As : List (List (List ℚ))) (cs : List (List ℚ))
    (hA : AreCommuting (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))) :
    MvPolynomial.polySpanRealOfLists k n (computeKernelBasisLists ((d, k, n), As, cs)) =
      kernelSubmodule hA.ratToRealMat
        (fun i : Fin n ↦ ratToRealVec (Matrix.vecOfList d (cs.getD i.1 []))) := by
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  let S : Set (Fin n → MvPolynomial (Fin k) ℚ) := {g | g ∈ (computeKernelBasisLists
    ((d, k, n), As, cs)).map (MvPolynomial.tupleOfMonomialLists k n)}
  have hS_rat : Submodule.span (MvPolynomial (Fin k) ℚ) S = kernelSubmodule hA c := by
    simpa only [MvPolynomial.polySpanOfList_def] using
      polySpanOfList_computeKernelBasisLists_eq_kernelSubmodule d k n As cs hA
  rw [polySpanRealOfLists_eq_span_ratToRealPolyTuple]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ratToRealPolyTuple_mem_kernelSubmodule_iff hA, ← SetLike.mem_coe,
      ← hS_rat]; exact Submodule.subset_span hg
  · rw [← span_ratToRealPolyTuple_rationalKernelBasis_eq_kernelSubmodule_real hA c,
      Submodule.span_le]; rintro _ ⟨g, hg, rfl⟩; refine ratToRealPolyTuple_mem_span_image S ?_
    rw [hS_rat, ← span_rationalKernelBasis_eq_kernelSubmodule_rat hA c]
    exact Submodule.subset_span hg

/-- Rational polynomial tuples computed from `(A, c)` via `computeKernelBasisLists`. -/
noncomputable def computeKernelBasis {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ) :
    List (Fin n → MvPolynomial (Fin k) ℚ) :=
  (computeKernelBasisLists ((d, k, n), List.ofFn (fun j ↦ Matrix.listsOfMat (A j)),
    List.ofFn (fun i ↦ Matrix.listOfVec (c i)))).map (MvPolynomial.tupleOfMonomialLists k n)

theorem computeKernelBasis_def {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ) :
    computeKernelBasis A c = (computeKernelBasisLists ((d, k, n),
      List.ofFn (fun j ↦ Matrix.listsOfMat (A j)), List.ofFn (fun i ↦
        Matrix.listOfVec (c i)))).map (MvPolynomial.tupleOfMonomialLists k n) := by rfl

private theorem matOfLists_ofFn_listsOfMat {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    (fun j : Fin k ↦ Matrix.matOfLists d d ((List.ofFn fun l ↦
      Matrix.listsOfMat (A l)).getD j.1 [])) = A :=
  funext fun j ↦ by simp [List.getD_eq_getElem?_getD]

private theorem vecOfList_ofFn_listOfVec {d n : ℕ} (c : Fin n → Fin d → ℚ) :
    (fun i : Fin n ↦ Matrix.vecOfList d ((List.ofFn fun l ↦
      Matrix.listOfVec (c l)).getD i.1 [])) = c :=
  funext fun i ↦ by simp [List.getD_eq_getElem?_getD]

/-- Over $\mathbb{Q}[X_1, \dots, X_k]$, `computeKernelBasis A c` generates
`kernelSubmodule hA c`. -/
theorem span_computeKernelBasis_eq_kernelSubmodule_rat {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (c : Fin n → Fin d → ℚ) :
    Submodule.span (MvPolynomial (Fin k) ℚ) {g | g ∈ computeKernelBasis A c} =
      kernelSubmodule hA c := by
  let As := List.ofFn fun j : Fin k ↦ Matrix.listsOfMat (A j)
  let cs := List.ofFn fun i : Fin n ↦ Matrix.listOfVec (c i)
  have hAs := matOfLists_ofFn_listsOfMat A; have hcs := vecOfList_ofFn_listOfVec c
  have h := polySpanOfList_computeKernelBasisLists_eq_kernelSubmodule d k n As cs (hAs ▸ hA)
  rw [MvPolynomial.polySpanOfList_def] at h; rw [computeKernelBasis_def]
  change _ = kernelSubmodule hA c; rw [h]; ext f; simp only [mem_kernelSubmodule, As, cs, hAs, hcs]

/-- Over $\mathbb{R}[X_1, \dots, X_k]$, the real cast of `computeKernelBasis A c` generates the
real kernel submodule `kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i))`. -/
theorem span_ratToRealPolyTuple_computeKernelBasis_eq_kernelSubmodule_real {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hA : AreCommuting A) (c : Fin n → Fin d → ℚ) :
    Submodule.span (MvPolynomial (Fin k) ℝ)
        (ratToRealPolyTuple '' {g | g ∈ computeKernelBasis A c}) =
      kernelSubmodule hA.ratToRealMat (fun i ↦ ratToRealVec (c i)) := by
  let As := List.ofFn fun j : Fin k ↦ Matrix.listsOfMat (A j)
  let cs := List.ofFn fun i : Fin n ↦ Matrix.listOfVec (c i)
  have hAs := matOfLists_ofFn_listsOfMat A; have hcs := vecOfList_ofFn_listOfVec c
  have hAs' : (fun j : Fin k ↦ ratToRealMat (matOfLists d d (As.getD j.1 []))) =
      fun j ↦ ratToRealMat (A j) := funext fun j ↦ congrArg ratToRealMat (congrFun hAs j)
  have hcs' : (fun i : Fin n ↦ ratToRealVec (vecOfList d (cs.getD i.1 []))) =
      fun i ↦ ratToRealVec (c i) := funext fun i ↦ congrArg ratToRealVec (congrFun hcs i)
  have h := polySpanRealOfLists_computeKernelBasisLists_eq_kernelSubmodule d k n As cs (hAs ▸ hA)
  rw [polySpanRealOfLists_eq_span_ratToRealPolyTuple] at h; rw [computeKernelBasis_def]
  change _ = kernelSubmodule hA.ratToRealMat _; rw [h]; ext f; simp only [mem_kernelSubmodule]
  rw [hAs', hcs']

end Papers.arxiv_2302_01003
