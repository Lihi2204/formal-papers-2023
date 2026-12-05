module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import Papers.arxiv_2309_13804.Dimension
public import Papers.arxiv_2309_13804.GaussAlgorithm

/-!
# Symmetric Functions over Finite Fields: Deduction Procedure and $\mathbb{F}_p$-Basis Theorem

This module formalizes Section 4 ("Deduction procedure", Steps 1 & 4 and Remarks 4.1–4.2) and
Section 5 ("Coefficients in $\mathbb{F}_p$", Claim 1 and Theorem 5.1) of Mihai Prunescu,
*Symmetric Functions over Finite Fields* (`arXiv:2309.13804v1`):

## Main declarations

- `Papers.arxiv_2309_13804.SatisfiesSystemSigma`, `Papers.arxiv_2309_13804.polyFromCoeffs`,
  `Papers.arxiv_2309_13804.polyFromCoeffs_mem_algebraicRelationSubmodule_iff`,
  `Papers.arxiv_2309_13804.mem_algebraicRelationSubmodule_iff_satisfiesSystemSigma`:
  the homogeneous linear system $\Sigma$ and its equivalence with membership in $\mathcal{I}(q, n)$
  (Section 4, Step 1).
- `Papers.arxiv_2309_13804.sigmaKernel`,
  `Papers.arxiv_2309_13804.sigmaKernelEquivAlgebraicRelation`,
  `Papers.arxiv_2309_13804.paramToAlgebraicRelation`,
  `Papers.arxiv_2309_13804.algebraicRelationBasisOfParam`:
  parametric solutions of $\Sigma$ and the resulting basis $\{P_i\}$ of $\mathcal{I}(q, n)$
  (Section 4, Steps 1–4).
- `Papers.arxiv_2309_13804.wmZero`, `Papers.arxiv_2309_13804.satisfiesSystemSigma_iff_reduced`,
  `Papers.arxiv_2309_13804.reducedEvaluationMatrix`,
  `Papers.arxiv_2309_13804.sigmaKernelEquivReducedKernel`,
  `Papers.arxiv_2309_13804.rank_reducedEvaluationMatrix_eq`:
  skipping the zero tuple row $(0, \dots, 0)$ and constant monomial column $1$, yielding an
  equivalent $(e - 1) \times (u - 1)$ system of rank $\mathrm{wm}(q, n) - 1$ (Remark 4.1).
- `Papers.arxiv_2309_13804.evaluationMatrix_one_eq_vandermonde`,
  `Papers.arxiv_2309_13804.evaluationMatrix_one_submatrix_eq_vandermonde`,
  `Papers.arxiv_2309_13804.evaluationMatrix_one_det_ne_zero`,
  `Papers.arxiv_2309_13804.algebraicRelationSubmodule_one_eq_bot`,
  `Papers.arxiv_2309_13804.algebraicRelationIdeal_one_eq_bot`:
  for $n = 1$, $M(q, 1)$ is the Vandermonde matrix over $\mathbb{F}_q$ with nonzero determinant
  and $\mathcal{I}(q, 1) = 0$ (Remark 4.2).
- `Papers.arxiv_2309_13804.wmAutPerm`, `Papers.arxiv_2309_13804.claim1_evaluationMatrix_map`,
  `Papers.arxiv_2309_13804.gaussAlgebraicRelationBasis`,
  `Papers.arxiv_2309_13804.theorem_5_1_gauss_basis_coeffs_mem_primeField`,
  `Papers.arxiv_2309_13804.exists_primeField_basis_algebraicRelationSubmodule`,
  `Papers.arxiv_2309_13804.exists_primeField_basis_algebraicRelationIdeal`:
  Claim 1, unconditional execution of the deterministic Gauss Algorithm on $M(q, n)$, and
  Theorem 5.1 establishing that the Gauss-algorithm basis of $\mathcal{I}(q, n)$ has all
  coefficients in the prime field $\mathbb{F}_p$.
-/

public section

namespace Papers.arxiv_2309_13804

open Finset MvPolynomial Matrix
open scoped Papers.arxiv_2309_13804

noncomputable section

variable {Fq : Type*} {n : ℕ}

/-- Algebra structure over $\mathbb{Z}/p\mathbb{Z}$ for a ring of characteristic $p$. -/
local instance instAlgebraZMod (p : ℕ) [Ring Fq] [CharP Fq p] : Algebra (ZMod p) Fq :=
  ZMod.algebra Fq p

/-! ### Section 4, Steps 1–4: The homogeneous linear system $\Sigma$ and basis construction -/

/-- A coefficient tuple $y : \mathrm{Mon}(q, n) \to \mathbb{F}_q$ satisfies $\Sigma$ if
$\sum_{m \in \mathrm{Mon}(q, n)} [\Phi(m)](\vec \iota) Y_m = 0$ for all $\vec \iota$ (Step 1). -/
def SatisfiesSystemSigma [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (y : Mon Fq n → Fq) : Prop :=
  ∀ ι : WM Fq n, ∑ m : Mon Fq n, evaluationMatrix Fq n ι m * y m = 0

theorem satisfiesSystemSigma_iff_mulVec_eq_zero [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (y : Mon Fq n → Fq) : SatisfiesSystemSigma y ↔ (evaluationMatrix Fq n).mulVec y = 0 :=
  ⟨fun h ↦ funext h, fun h ι ↦ congr_fun h ι⟩

/-- The polynomial $P = \sum_{m \in \mathrm{Mon}(q, n)} y_m m \in \mathbb{F}_q\{E_1, \dots, E_n\}$
associated to $y : \mathrm{Mon}(q, n) \to \mathbb{F}_q$ (Section 4, Step 1, lines 359–360). -/
def polyFromCoeffs [CommRing Fq] [Fintype Fq] (y : Mon Fq n → Fq) : RestrictedMvPolynomial Fq n :=
  ∑ m : Mon Fq n, y m • monRestricted m

theorem polyFromCoeffs_eq_equivFun_symm [CommRing Fq] [Fintype Fq] (y : Mon Fq n → Fq) :
    polyFromCoeffs y = (monBasis Fq n).equivFun.symm y := by
  rw [polyFromCoeffs, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [monBasis_apply]

theorem monBasis_repr_polyFromCoeffs [CommRing Fq] [Fintype Fq]
    (y : Mon Fq n → Fq) (m : Mon Fq n) : (monBasis Fq n).repr (polyFromCoeffs y) m = y m := by
  rw [polyFromCoeffs_eq_equivFun_symm]
  exact congr_fun ((monBasis Fq n).equivFun.apply_symm_apply y) m

@[simp]
theorem polyFromCoeffs_monBasis_repr [CommRing Fq] [Fintype Fq]
    (P : RestrictedMvPolynomial Fq n) : polyFromCoeffs ((monBasis Fq n).repr P) = P := by
  rw [polyFromCoeffs_eq_equivFun_symm]
  exact (monBasis Fq n).equivFun.symm_apply_apply P

theorem phiRestricted_polyFromCoeffs_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (y : Mon Fq n → Fq) (ι : WM Fq n) :
    (phiRestricted Fq n (polyFromCoeffs y)).1 ι.1 =
      ∑ m : Mon Fq n, evaluationMatrix Fq n ι m * y m := by
  change symmetricFunEquivWMFun Fq n (phiRestricted Fq n (polyFromCoeffs y)) ι = _
  rw [polyFromCoeffs, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Step 1 equivalence (Section 4, lines 359–360): $P = \sum_m y_m m \in \mathcal{I}(q, n)$ if and
only if $(y_m)$ satisfies the homogeneous linear system $\Sigma$. -/
theorem polyFromCoeffs_mem_algebraicRelationSubmodule_iff
    [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (y : Mon Fq n → Fq) :
    polyFromCoeffs y ∈ algebraicRelationSubmodule Fq n ↔ SatisfiesSystemSigma y := by
  rw [mem_algebraicRelationSubmodule, ← (symmetricFunEquivWMFun Fq n).map_eq_zero_iff, funext_iff]
  refine forall_congr' fun ι ↦ ?_
  change (phiRestricted Fq n (polyFromCoeffs y)).1 ι.1 = 0 ↔ _
  rw [phiRestricted_polyFromCoeffs_apply]

/-- For any $P \in \mathbb{F}_q\{E_1, \dots, E_n\}$, $P \in \mathcal{I}(q, n)$ if and only if its
monomial coefficient tuple satisfies $\Sigma$ (Section 4, Step 1, lines 359–360). -/
theorem mem_algebraicRelationSubmodule_iff_satisfiesSystemSigma
    [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (P : RestrictedMvPolynomial Fq n) :
    P ∈ algebraicRelationSubmodule Fq n ↔ SatisfiesSystemSigma ((monBasis Fq n).repr P) := by
  conv_lhs => rw [← polyFromCoeffs_monBasis_repr P]
  exact polyFromCoeffs_mem_algebraicRelationSubmodule_iff ((monBasis Fq n).repr P)

/-- The solution space $\ker M(q, n) \subset \mathbb{F}_q^{\mathrm{Mon}(q, n)}$ of $\Sigma$. -/
def sigmaKernel (Fq : Type*) [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Submodule Fq (Mon Fq n → Fq) :=
  LinearMap.ker (Matrix.mulVecLin (evaluationMatrix Fq n))

@[simp]
theorem mem_sigmaKernel_iff [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (y : Mon Fq n → Fq) :
    y ∈ sigmaKernel Fq n ↔ SatisfiesSystemSigma y := by
  rw [sigmaKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    satisfiesSystemSigma_iff_mulVec_eq_zero]

/-- The linear isomorphism $\ker M(q, n) \simeq_{\mathbb{F}_q} \mathcal{I}(q, n)$ induced by
$y \mapsto \sum_m y_m m$ (Section 4, Steps 1 & 4). -/
@[expose] def sigmaKernelEquivAlgebraicRelation (Fq : Type*) [CommRing Fq] [Fintype Fq]
    [LinearOrder Fq] (n : ℕ) : sigmaKernel Fq n ≃ₗ[Fq] algebraicRelationSubmodule Fq n where
  toFun y := ⟨polyFromCoeffs y.1,
    (polyFromCoeffs_mem_algebraicRelationSubmodule_iff y.1).mpr ((mem_sigmaKernel_iff y.1).mp y.2)⟩
  invFun P := ⟨(monBasis Fq n).repr P.1,
    (mem_sigmaKernel_iff _).mpr
      ((mem_algebraicRelationSubmodule_iff_satisfiesSystemSigma P.1).mp P.2)⟩
  left_inv y := Subtype.ext <| funext fun m ↦ monBasis_repr_polyFromCoeffs y.1 m
  right_inv P := Subtype.ext <| polyFromCoeffs_monBasis_repr P.1
  map_add' _ _ := Subtype.ext <| by
    simp only [polyFromCoeffs_eq_equivFun_symm, Submodule.coe_add, map_add]
  map_smul' _ _ := Subtype.ext <| by
    simp only [polyFromCoeffs_eq_equivFun_symm, Submodule.coe_smul_of_tower, map_smul,
      RingHom.id_apply]

/-- Step 4 linear isomorphism $\vec t \mapsto P_{\vec t} = \sum_m Y_m(\vec t)\, m$ from parameter
tuples $\vec t \in \mathbb{F}_q^k$ to $\mathcal{I}(q, n)$ (Section 4, Step 4, lines 371–378). -/
@[expose] def paramToAlgebraicRelation [CommRing Fq] [Fintype Fq] [LinearOrder Fq] {k : ℕ}
    (Y : (Fin k → Fq) ≃ₗ[Fq] sigmaKernel Fq n) :
    (Fin k → Fq) ≃ₗ[Fq] algebraicRelationSubmodule Fq n :=
  Y.trans (sigmaKernelEquivAlgebraicRelation Fq n)

@[simp]
theorem paramToAlgebraicRelation_coe_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq] {k : ℕ}
    (Y : (Fin k → Fq) ≃ₗ[Fq] sigmaKernel Fq n) (t : Fin k → Fq) :
    (paramToAlgebraicRelation Y t).1 = polyFromCoeffs (Y t).1 := rfl

/-- Step 4 parametric description of $\mathcal{I}(q, n)$ (Section 4, lines 371–373):
$\mathcal{I}(q, n) = \{\sum_m Y_m(\vec t)\, m \mid \vec t \in \mathbb{F}_q^k\}$. -/
theorem algebraicRelationSubmodule_eq_range_paramToAlgebraicRelation
    [CommRing Fq] [Fintype Fq] [LinearOrder Fq] {k : ℕ}
    (Y : (Fin k → Fq) ≃ₗ[Fq] sigmaKernel Fq n) :
    (algebraicRelationSubmodule Fq n : Set (RestrictedMvPolynomial Fq n)) =
      Set.range fun t : Fin k → Fq ↦ polyFromCoeffs (Y t).1 := by
  ext P
  constructor
  · intro hP
    refine ⟨(paramToAlgebraicRelation Y).symm ⟨P, hP⟩, ?_⟩
    change (paramToAlgebraicRelation Y ((paramToAlgebraicRelation Y).symm ⟨P, hP⟩)).1 = P
    rw [LinearEquiv.apply_symm_apply]
  · rintro ⟨t, rfl⟩
    exact (paramToAlgebraicRelation Y t).2

/-- Step 4 basis $\{P_i = P_{\vec t_i}\}$ of $\mathcal{I}(q, n)$ obtained by substituting the unit
parameter tuples $\vec t_i = (0, \dots, 1, \dots, 0)$ into $P_{\vec t}$ (lines 374–380). -/
@[expose] def algebraicRelationBasisOfParam [CommRing Fq] [Fintype Fq] [LinearOrder Fq] {k : ℕ}
    (Y : (Fin k → Fq) ≃ₗ[Fq] sigmaKernel Fq n) :
    Module.Basis (Fin k) Fq (algebraicRelationSubmodule Fq n) :=
  (Pi.basisFun Fq (Fin k)).map (paramToAlgebraicRelation Y)

@[simp]
theorem algebraicRelationBasisOfParam_coe_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq] {k : ℕ}
    (Y : (Fin k → Fq) ≃ₗ[Fq] sigmaKernel Fq n) (i : Fin k) :
    (algebraicRelationBasisOfParam Y i).1 = polyFromCoeffs (Y (Pi.single i 1)).1 := by
  simp [algebraicRelationBasisOfParam, Pi.basisFun_apply]

/-! ### Section 4, Remark 4.1: Skipping the zero tuple and the constant monomial $1$ -/

/-- The zero tuple $(0, 0, \dots, 0) \in \mathrm{WM}(q, n)$ (Remark 4.1, line 445). -/
@[expose] def wmZero (Fq : Type*) [Zero Fq] [LinearOrder Fq] (n : ℕ) : WM Fq n :=
  ⟨0, fun _ _ _ ↦ le_rfl⟩

@[simp]
theorem wmZero_coe [Zero Fq] [LinearOrder Fq] : (wmZero Fq n).1 = 0 := rfl

theorem evaluationMatrix_wmZero_monZero [CommRing Fq] [Fintype Fq] [LinearOrder Fq] [Nonempty Fq] :
    evaluationMatrix Fq n (wmZero Fq n) (monZero Fq n) = 1 := by
  simp [evaluationMatrix_apply]

theorem evaluationMatrix_wmZero_of_ne_monZero [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    [Nonempty Fq] {m : Mon Fq n} (hm : m ≠ monZero Fq n) :
    evaluationMatrix Fq n (wmZero Fq n) m = 0 := by
  rw [evaluationMatrix_apply, wmZero_coe, esymmTuple_zero]
  have hex : ∃ i : Fin n, m.1 i ≠ 0 := by
    by_contra! h
    apply hm
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

theorem sum_evaluationMatrix_wmZero_mul [CommRing Fq] [Fintype Fq] [LinearOrder Fq] [Nonempty Fq]
    (y : Mon Fq n → Fq) :
    ∑ m : Mon Fq n, evaluationMatrix Fq n (wmZero Fq n) m * y m = y (monZero Fq n) := by
  rw [Finset.sum_eq_single (monZero Fq n)]
  · rw [evaluationMatrix_wmZero_monZero, one_mul]
  · intro m _ hm
    rw [evaluationMatrix_wmZero_of_ne_monZero hm, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Remark 4.1 (Section 4, lines 445–446): in $\Sigma$, the row corresponding to $(0, \dots, 0)$
forces $Y_1 = 0$, so skipping row `wmZero` and column `monZero` yields an equivalent system. -/
theorem satisfiesSystemSigma_iff_reduced [CommRing Fq] [Fintype Fq] [LinearOrder Fq] [Nonempty Fq]
    (y : Mon Fq n → Fq) :
    SatisfiesSystemSigma y ↔
      y (monZero Fq n) = 0 ∧
        ∀ ι : WM Fq n, ι ≠ wmZero Fq n →
          ∑ m ∈ Finset.univ.erase (monZero Fq n), evaluationMatrix Fq n ι m * y m = 0 := by
  constructor
  · intro hy
    have hy0 : y (monZero Fq n) = 0 := by
      rw [← sum_evaluationMatrix_wmZero_mul y]
      exact hy (wmZero Fq n)
    refine ⟨hy0, fun ι _ ↦ ?_⟩
    have hrow := hy ι
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (monZero Fq n)), hy0, mul_zero,
      zero_add] at hrow
    exact hrow
  · rintro ⟨hy0, hred⟩ ι
    by_cases hι : ι = wmZero Fq n
    · subst hι
      rw [sum_evaluationMatrix_wmZero_mul, hy0]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (monZero Fq n)), hy0, mul_zero, zero_add]
      exact hred ι hι

/-- The remaining $(e - 1)$ nonzero weakly monotone tuples $\mathrm{WM}(q, n) \setminus \{0\}$
(Remark 4.1, lines 445–446). -/
@[expose] def reducedWM (Fq : Type*) [Zero Fq] [LinearOrder Fq] (n : ℕ) : Type _ :=
  {ι : WM Fq n // ι ≠ wmZero Fq n}

/-- The remaining $(u - 1)$ nonconstant monomials $\mathrm{Mon}(q, n) \setminus \{1\}$
(Remark 4.1, lines 445–446). -/
@[expose] def reducedMon (Fq : Type*) [Fintype Fq] [Nonempty Fq] (n : ℕ) : Type _ :=
  {m : Mon Fq n // m ≠ monZero Fq n}

/-- Finite-type structure on the reduced row index set $\mathrm{WM}(q, n) \setminus \{0\}$. -/
scoped instance instFintypeReducedWM [Fintype Fq] [Zero Fq] [LinearOrder Fq] :
    Fintype (reducedWM Fq n) := by
  classical exact Subtype.fintype fun ι : WM Fq n ↦ ι ≠ wmZero Fq n

/-- Finite-type structure on the reduced monomial index set $\mathrm{Mon}(q, n) \setminus \{1\}$. -/
scoped instance instFintypeReducedMon [Fintype Fq] [Nonempty Fq] : Fintype (reducedMon Fq n) := by
  classical exact Subtype.fintype fun m : Mon Fq n ↦ m ≠ monZero Fq n

/-- The $(e - 1) \times (u - 1)$ reduced evaluation matrix obtained by deleting row
$(0, \dots, 0)$ and column $1$ from $M(q, n)$ (Remark 4.1, lines 445–446). -/
def reducedEvaluationMatrix (Fq : Type*) [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    [Nonempty Fq] (n : ℕ) : Matrix (reducedWM Fq n) (reducedMon Fq n) Fq :=
  fun ι m ↦ evaluationMatrix Fq n ι.1 m.1

/-- Remark 4.1 linear isomorphism between the kernel of $M(q, n)$ and the kernel of the
$(e - 1) \times (u - 1)$ reduced matrix `reducedEvaluationMatrix Fq n` (lines 445–446). -/
def sigmaKernelEquivReducedKernel (Fq : Type*) [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    [Nonempty Fq] (n : ℕ) :
    sigmaKernel Fq n ≃ₗ[Fq] LinearMap.ker (Matrix.mulVecLin (reducedEvaluationMatrix Fq n)) := by
  classical
  refine
    { toFun := fun y ↦ ⟨fun m ↦ y.1 m.1, ?_⟩
      invFun := fun z ↦ ⟨fun m ↦ if hm : m = monZero Fq n then 0 else z.1 ⟨m, hm⟩, ?_⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun m ↦ ?_
      right_inv := fun z ↦ Subtype.ext <| funext fun m ↦ ?_
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · ext ι
    have hy := (satisfiesSystemSigma_iff_reduced y.1).mp ((mem_sigmaKernel_iff y.1).mp y.2)
    have hrow := hy.2 ι.1 ι.2
    rw [Finset.sum_subtype (F := instFintypeReducedMon) (Finset.univ.erase (monZero Fq n))
      (fun m ↦ by rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)])
      (fun m ↦ evaluationMatrix Fq n ι.1 m * y.1 m)] at hrow
    exact hrow
  · rw [mem_sigmaKernel_iff, satisfiesSystemSigma_iff_reduced]
    refine ⟨dite_eq_left rfl, fun ι hι ↦ ?_⟩
    have hz := congr_fun z.2 ⟨ι, hι⟩
    change ∑ m : {m : Mon Fq n // m ≠ monZero Fq n},
      evaluationMatrix Fq n ι m.1 * z.1 m = 0 at hz
    have hsum :
        ∑ m ∈ Finset.univ.erase (monZero Fq n),
          evaluationMatrix Fq n ι m * (if hm : m = monZero Fq n then 0 else z.1 ⟨m, hm⟩) =
        ∑ m : {m : Mon Fq n // m ≠ monZero Fq n}, evaluationMatrix Fq n ι m.1 * z.1 m := by
      rw [Finset.sum_subtype (F := instFintypeReducedMon) (Finset.univ.erase (monZero Fq n))
        (fun m ↦ by rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)])]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [dite_eq_right m.2]
    exact hsum.trans hz
  · dsimp only
    have hy0 := ((satisfiesSystemSigma_iff_reduced y.1).mp ((mem_sigmaKernel_iff y.1).mp y.2)).1
    by_cases hm : m = monZero Fq n
    · subst hm; simp [hy0]
    · rw [dite_eq_right hm]
  · dsimp only
    rw [dite_eq_right m.2]
    rfl

/-- Remark 4.1 dimension identity: the reduced $(e - 1) \times (u - 1)$ system has solution space
dimension $q^n - \mathrm{wm}(q, n)$ and matrix rank $\mathrm{wm}(q, n) - 1$. -/
theorem rank_reducedEvaluationMatrix_eq (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq]
    (n : ℕ) : (reducedEvaluationMatrix Fq n).rank = wm Fq n - 1 := by
  classical
  have hker_eq :
      Module.finrank Fq (LinearMap.ker (Matrix.mulVecLin (reducedEvaluationMatrix Fq n))) =
        (Fintype.card Fq) ^ n - wm Fq n := by
    rw [← (sigmaKernelEquivReducedKernel Fq n).finrank_eq,
      (sigmaKernelEquivAlgebraicRelation Fq n).finrank_eq,
      finrank_algebraicRelationSubmodule_eq_sub_wm]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (reducedEvaluationMatrix Fq n))
  have hrange :
      Module.finrank Fq (LinearMap.range (Matrix.mulVecLin (reducedEvaluationMatrix Fq n))) =
        (reducedEvaluationMatrix Fq n).rank := rfl
  have hcard_mon : Fintype.card (reducedMon Fq n) = (Fintype.card Fq) ^ n - 1 := by
    have hsub := Fintype.card_subtype_compl (fun m : Mon Fq n ↦ m = monZero Fq n)
    change Fintype.card (reducedMon Fq n) =
      Fintype.card (Mon Fq n) - Fintype.card {m : Mon Fq n // m = monZero Fq n} at hsub
    rw [hsub, card_mon, Fintype.card_subtype_eq (monZero Fq n)]
  have hwm_pos : 1 ≤ wm Fq n := by
    rw [wm_def, Nat.succ_le_iff, Fintype.card_pos_iff]
    exact ⟨wmZero Fq n⟩
  have hcf : Fintype.card (Fin n → Fq) = (Fintype.card Fq) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hwm_le : wm Fq n ≤ (Fintype.card Fq) ^ n := by
    rw [wm_def, ← hcf]
    exact Fintype.card_subtype_le _
  rw [hrange, hker_eq, Module.finrank_pi, hcard_mon] at hrn
  omega

/-! ### Section 4, Remark 4.2: The case $n = 1$ and the Vandermonde matrix -/

/-- For $n = 1$, $\mathrm{WM}(q, 1)$ is canonically equivalent to $\mathbb{F}_q$ (Remark 4.2). -/
def wmOneEquiv (Fq : Type*) [LinearOrder Fq] : WM Fq 1 ≃ Fq where
  toFun ι := ι.1 0
  invFun x := ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩
  left_inv ι := Subtype.ext <| funext fun _ ↦ congr_arg ι.1 (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- For $n = 1$, $\mathrm{Mon}(q, 1)$ is canonically equivalent to $\mathrm{Fin}\, q$
(Remark 4.2). -/
def monOneEquiv (Fq : Type*) [Fintype Fq] : Mon Fq 1 ≃ Fin (Fintype.card Fq) :=
  (monEquivFun Fq 1).trans (Equiv.funUnique (Fin 1) (Fin (Fintype.card Fq)))

@[simp]
theorem esymmTuple_one [CommSemiring Fq] (a : Fin 1 → Fq) : esymmTuple a = a := by
  ext i
  rw [Subsingleton.elim i 0, esymmTuple_apply]
  change eval a (esymmPoly Fq 1 1) = a 0
  have hcard : powersetCard 1 (univ : Finset (Fin 1)) = {univ} :=
    Finset.powersetCard_self (univ : Finset (Fin 1))
  rw [esymmPoly_eq_sum_powersetCard, hcard, Finset.sum_singleton, Fin.prod_univ_one, eval_X]

/-- For $n = 1$, the entry of $M(q, 1)$ at row $\iota$ and column $m$ is $\iota_0^{m_0}$
(Remark 4.2, lines 448–449). -/
theorem evaluationMatrix_one_eq_vandermonde [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (ι : WM Fq 1) (m : Mon Fq 1) : evaluationMatrix Fq 1 ι m = (ι.1 0) ^ (m.1 0) := by
  rw [evaluationMatrix_apply, Fin.prod_univ_one, esymmTuple_one]

/-- Reindexing $M(q, 1)$ by an enumeration $e : \mathrm{Fin}\, q \simeq \mathbb{F}_q$ of rows and
$\mathrm{monOneEquiv}$ of columns yields $\mathrm{vandermonde}(e)$ (Remark 4.2). -/
theorem evaluationMatrix_one_submatrix_eq_vandermonde [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (e : Fin (Fintype.card Fq) ≃ Fq) :
    (evaluationMatrix Fq 1).submatrix ((wmOneEquiv Fq).symm ∘ e) (monOneEquiv Fq).symm =
      Matrix.vandermonde e := by
  ext i j
  rw [Matrix.submatrix_apply, evaluationMatrix_one_eq_vandermonde, Matrix.vandermonde_apply]
  rfl

/-- Remark 4.2 (lines 448–449): the reindexed $q \times q$ evaluation matrix $M(q, 1)$ is an
invertible Vandermonde matrix with nonzero determinant. -/
theorem evaluationMatrix_one_det_ne_zero [CommRing Fq] [Fintype Fq] [LinearOrder Fq] [IsDomain Fq]
    (e : Fin (Fintype.card Fq) ≃ Fq) :
    ((evaluationMatrix Fq 1).submatrix ((wmOneEquiv Fq).symm ∘ e)
      (monOneEquiv Fq).symm).det ≠ 0 := by
  rw [evaluationMatrix_one_submatrix_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  exact e.injective

/-- For $n = 1$, the subspace $\mathcal{I}(q, 1)$ of algebraic relations is always $0$
(Remark 4.2, line 449). -/
theorem algebraicRelationSubmodule_one_eq_bot (Fq : Type*) [Field Fq] [Fintype Fq] :
    algebraicRelationSubmodule Fq 1 = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [mem_algebraicRelationSubmodule_iff_forall_eval] at hP
  apply LinearMap.ker_eq_bot.mp (ker_restrictedEvalLinearMap Fq 1)
  ext a
  simpa [esymmTuple_one] using hP a

/-- For $n = 1$, the ideal $\mathcal{I}(q, 1)$ of algebraic relations is always $0$ (Remark 4.2). -/
theorem algebraicRelationIdeal_one_eq_bot (Fq : Type*) [Field Fq] [Fintype Fq] :
    algebraicRelationIdeal Fq 1 = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  let e := algebraicRelationSubmoduleEquivIdeal Fq 1
  have hmem : (e.symm ⟨P, hP⟩).1 ∈ (⊥ : Submodule Fq (RestrictedMvPolynomial Fq 1)) := by
    rw [← algebraicRelationSubmodule_one_eq_bot Fq]
    exact (e.symm ⟨P, hP⟩).2
  have h0 : e.symm ⟨P, hP⟩ = 0 := Subtype.ext ((Submodule.mem_bot Fq).mp hmem)
  have hP0 : (⟨P, hP⟩ : algebraicRelationIdeal Fq 1) = 0 := by
    rw [← e.apply_symm_apply ⟨P, hP⟩, h0, map_zero]
  exact congr_arg Subtype.val hP0

/-! ### Section 5, Claim 1 and Theorem 5.1: Coefficients in $\mathbb{F}_p$ -/

/-- Any ring automorphism $\varphi : \mathbb{F}_q \simeq+* \mathbb{F}_q$ commutes with evaluation of
the elementary symmetric polynomials $e_k$ (Section 5, Claim 1, lines 523–525). -/
theorem map_eval_esymmPoly [CommSemiring Fq] (φ : Fq ≃+* Fq) (a : Fin n → Fq) (k : ℕ) :
    φ (eval a (esymmPoly Fq n k)) = eval (φ ∘ a) (esymmPoly Fq n k) := by
  rw [esymmPoly_eq_sum_powersetCard, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_prod, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

@[simp]
theorem map_esymmTuple [CommSemiring Fq] (φ : Fq ≃+* Fq) (a : Fin n → Fq) :
    φ ∘ esymmTuple a = esymmTuple (φ ∘ a) := by
  ext i
  exact map_eval_esymmPoly φ a (i.1 + 1)

theorem map_evaluationMatrix_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (φ : Fq ≃+* Fq) (ι : WM Fq n) (m : Mon Fq n) :
    φ (evaluationMatrix Fq n ι m) = evaluationMatrix Fq n (wmSort (φ ∘ ι.1)) m := by
  rw [evaluationMatrix_apply, evaluationMatrix_apply, map_prod, wmSort_coe, esymmTuple_comp_perm,
    ← map_esymmTuple]
  exact Finset.prod_congr rfl fun i _ ↦ map_pow φ (esymmTuple ι.1 i) (m.1 i)

/-- The permutation of weakly monotone tuples $\mathrm{WM}(q, n)$ induced by a ring automorphism
$\varphi : \mathbb{F}_q \simeq+* \mathbb{F}_q$ followed by `wmSort` (Claim 1, lines 525–527). -/
def wmAutPerm [CommSemiring Fq] [LinearOrder Fq] (φ : Fq ≃+* Fq) : Equiv.Perm (WM Fq n) where
  toFun ι := wmSort (φ ∘ ι.1)
  invFun ι := wmSort (φ.symm ∘ ι.1)
  left_inv ι :=
    (congr_arg wmSort (by ext i; simp :
      φ.symm ∘ (wmSort (φ ∘ ι.1)).1 = ι.1 ∘ Tuple.sort (φ ∘ ι.1))).trans
      ((wmSort_comp_perm ι.1 _).trans (wmSort_eq_self ι))
  right_inv ι :=
    (congr_arg wmSort (by ext i; simp :
      φ ∘ (wmSort (φ.symm ∘ ι.1)).1 = ι.1 ∘ Tuple.sort (φ.symm ∘ ι.1))).trans
      ((wmSort_comp_perm ι.1 _).trans (wmSort_eq_self ι))

/-- **Claim 1** (Section 5, lines 523–528): for any $\varphi \in \mathrm{Gal}(\mathbb{F}_q /
\mathbb{F}_p)$, $\varphi(M(q, n))$ is obtained from $M(q, n)$ by permuting rows via `wmAutPerm`. -/
theorem claim1_evaluationMatrix_map [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (φ : Fq ≃+* Fq) :
    (evaluationMatrix Fq n).map φ = (evaluationMatrix Fq n).submatrix (wmAutPerm φ) id := by
  ext ι m
  exact map_evaluationMatrix_apply φ ι m

/-- Applying a field automorphism $\varphi : K \simeq+* K$ to $M$ maps each coefficient vector
$\vec d_{j_s}$ to $\varphi \circ \vec d_{j_s}$ (Section 5, lines 537–540). -/
theorem pivotCoeffVec_map {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (φ : K ≃+* K) (s : Fin k) :
    pivotCoeffVec (M.map φ) split s = φ ∘ pivotCoeffVec M split s := by
  have hA_map : IsUnit (pivotMinor (M.map φ) split).det := by
    have hmat : pivotMinor (M.map φ) split = (φ : K →+* K).mapMatrix (pivotMinor M split) := by
      ext r i; rfl
    rw [hmat, ← RingHom.map_det]
    exact hA.map φ
  symm
  rw [eq_pivotCoeffVec_iff (M.map φ) split hA_map s]
  ext r
  have hd := congr_fun ((eq_pivotCoeffVec_iff M split hA s (pivotCoeffVec M split s)).mp rfl) r
  change (∑ i : Fin e, M r (split (Sum.inl i)) * pivotCoeffVec M split s i) =
    - M r (split (Sum.inr s)) at hd
  change (∑ i : Fin e, φ (M r (split (Sum.inl i))) * φ (pivotCoeffVec M split s i)) =
    - φ (M r (split (Sum.inr s)))
  have hd' := congr_arg φ hd
  simpa only [map_sum, map_mul, map_neg] using hd'

/-- Applying $\varphi : K \simeq+* K$ to $M$ and to the parameter vector $\vec t$ applies $\varphi$
coordinatewise to the parametric solution $Y(\vec t)$ (Section 5, lines 537–540). -/
theorem gaussParamSolution_map {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (φ : K ≃+* K) (t : Fin k → K) :
    gaussParamSolution (M.map φ) split (φ ∘ t) = φ ∘ gaussParamSolution M split t := by
  ext c
  obtain ⟨x, rfl⟩ := split.surjective c
  cases x with
  | inl i =>
    simp only [Function.comp_apply, gaussParamSolution_split_inl, map_sum, map_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [pivotCoeffVec_map M split hA φ s, Function.comp_apply]
  | inr s =>
    simp [gaussParamSolution_split_inr]

/-- Given row and column enumerations of $M(q, n)$, the indexed evaluation matrix over
$\mathbb{F}_q$ on which the deterministic Gauss Algorithm runs. -/
def indexedEvaluationMatrix [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    {e u : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) :
    Matrix (Fin e) (Fin u) Fq :=
  (evaluationMatrix Fq n).submatrix rowEquiv colEquiv

@[simp]
theorem indexedEvaluationMatrix_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    {e u : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n)
    (r : Fin e) (c : Fin u) :
    indexedEvaluationMatrix rowEquiv colEquiv r c =
      evaluationMatrix Fq n (rowEquiv r) (colEquiv c) := by rfl

theorem rank_indexedEvaluationMatrix_eq [Field Fq] [Fintype Fq] [LinearOrder Fq]
    {e u : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) :
    (indexedEvaluationMatrix rowEquiv colEquiv).rank = e := by
  have he : e = wm Fq n := by
    rw [← Fintype.card_fin e, Fintype.card_congr rowEquiv, wm_def]
  rw [indexedEvaluationMatrix, Matrix.rank_submatrix, rank_evaluationMatrix_eq_wm, ← he]

/-- Combining Claim 1, Claim 2, Lemma 5.2, and Gauss pivot-minor invertibility (Section 5,
lines 537–541): for every automorphism $\varphi \in \mathrm{Gal}(\mathbb{F}_q / \mathbb{F}_p)$
and every unit parameter tuple $\vec t_s = \mathrm{Pi.single}\, s\, 1$, the $s$-th basis solution
vector produced by the deterministic Gauss Algorithm on $M(q, n)$ is fixed by $\varphi$:
$\varphi(Y_c(\vec t_s)) = Y_c(\vec t_s)$. -/
theorem gaussBasisVec_map_eq_self [Field Fq] [Fintype Fq] [LinearOrder Fq]
    {e u k : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) (hu : e + k = u)
    (φ : Fq ≃+* Fq) (s : Fin k) (c : Fin u) :
    φ (gaussParamSolution (indexedEvaluationMatrix rowEquiv colEquiv)
        (gaussColSplit (indexedEvaluationMatrix rowEquiv colEquiv) hu) (Pi.single s 1) c) =
      gaussParamSolution (indexedEvaluationMatrix rowEquiv colEquiv)
        (gaussColSplit (indexedEvaluationMatrix rowEquiv colEquiv) hu) (Pi.single s 1) c := by
  let M := indexedEvaluationMatrix rowEquiv colEquiv
  have hrank : M.rank = e := rank_indexedEvaluationMatrix_eq rowEquiv colEquiv
  have hA : IsUnit (pivotMinor M (gaussColSplit M hu)).det :=
    isUnit_det_pivotMinor_of_rank_eq M hu hrank
  let σ : Equiv.Perm (Fin e) := rowEquiv.trans ((wmAutPerm φ).trans rowEquiv.symm)
  have hM_map : M.map φ = M.submatrix σ id := by
    ext r j
    change φ (evaluationMatrix Fq n (rowEquiv r) (colEquiv j)) =
      evaluationMatrix Fq n (rowEquiv (σ r)) (colEquiv j)
    have hσ : rowEquiv (σ r) = wmAutPerm φ (rowEquiv r) := by dsimp [σ]; simp
    rw [hσ]
    exact congr_fun (congr_fun (claim1_evaluationMatrix_map φ) (rowEquiv r)) (colEquiv j)
  have hpar : GaussWorksInParallel M (M.submatrix σ id) := by
    rw [← hM_map]
    exact claim2_gaussWorksInParallel_map M φ
  have hsingle : φ ∘ (Pi.single s 1 : Fin k → Fq) = Pi.single s 1 := by
    ext j
    by_cases hjs : j = s <;> simp [hjs]
  have hmap := congr_fun (gaussParamSolution_map M (gaussColSplit M hu) hA φ (Pi.single s 1)) c
  rw [hsingle] at hmap
  dsimp [Function.comp] at hmap
  calc φ (gaussParamSolution M (gaussColSplit M hu) (Pi.single s 1) c)
    _ = gaussParamSolution (M.map φ) (gaussColSplit M hu) (Pi.single s 1) c := hmap.symm
    _ = gaussParamSolution (M.map φ) (gaussColSplit (M.map φ) hu) (Pi.single s 1) c := by
      rw [gaussColSplit_eq_of_gaussWorksInParallel hu (claim2_gaussWorksInParallel_map M φ)]
    _ = gaussParamSolution (M.submatrix σ id) (gaussColSplit (M.submatrix σ id) hu)
          (Pi.single s 1) c := by rw [hM_map]
    _ = gaussParamSolution M (gaussColSplit M hu) (Pi.single s 1) c :=
      lemma_5_2_permutsys M σ hu hrank hpar (Pi.single s 1) c

/-- An element $x \in \mathbb{F}_q$ of prime characteristic $p$ satisfies $x^p = x$ if and only if
$x \in \mathbb{F}_p = \mathrm{range}(\mathrm{algebraMap}\, (\mathrm{ZMod}\, p)\, \mathbb{F}_q)$. -/
theorem mem_range_algebraMap_zmod_iff_pow_eq_self [Field Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (x : Fq) :
    x ∈ Set.range (algebraMap (ZMod p) Fq) ↔ x ^ p = x := by
  simpa [ZMod.card p] using
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := ZMod p) (L := Fq) x).symm

/-- Any element $x \in \mathbb{F}_q$ fixed by all automorphisms $\varphi : \mathbb{F}_q \simeq+*
\mathbb{F}_q$ lies in $\mathbb{F}_p$ (Section 5, lines 540–543). -/
theorem mem_range_algebraMap_zmod_of_forall_ringEquiv [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] {x : Fq} (hx : ∀ φ : Fq ≃+* Fq, φ x = x) :
    x ∈ Set.range (algebraMap (ZMod p) Fq) := by
  have : ExpChar Fq p := ExpChar.prime (Fact.out : p.Prime)
  rw [mem_range_algebraMap_zmod_iff_pow_eq_self p x]
  exact hx (frobeniusEquiv Fq p)

/-- The basis $\{P_s\}$ of $\mathcal{I}(q, n)$ produced unconditionally by Step 4 of the deduction
procedure and the deterministic Gauss Algorithm on $M(q, n)$ (Section 4, Step 4 & Section 5). -/
@[expose] def gaussAlgebraicRelationBasis [Field Fq] [Fintype Fq] [LinearOrder Fq]
    {e u k : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) (hu : e + k = u) :
    Module.Basis (Fin k) Fq (algebraicRelationSubmodule Fq n) :=
  let M := indexedEvaluationMatrix rowEquiv colEquiv
  let hrank : M.rank = e := rank_indexedEvaluationMatrix_eq rowEquiv colEquiv
  let hA : IsUnit (pivotMinor M (gaussColSplit M hu)).det :=
    isUnit_det_pivotMinor_of_rank_eq M hu hrank
  let kerEquiv : LinearMap.ker (Matrix.mulVecLin M) ≃ₗ[Fq] sigmaKernel Fq n :=
    { toFun := fun y ↦ ⟨y.1 ∘ colEquiv.symm, by
        rw [mem_sigmaKernel_iff, satisfiesSystemSigma_iff_mulVec_eq_zero]
        ext ι
        have hr := congr_fun y.2 (rowEquiv.symm ι)
        change ∑ j : Fin u, evaluationMatrix Fq n (rowEquiv (rowEquiv.symm ι)) (colEquiv j) *
          y.1 j = 0 at hr
        rw [rowEquiv.apply_symm_apply] at hr
        rw [Pi.zero_apply, ← hr]
        dsimp [Matrix.mulVec, dotProduct]
        rw [← colEquiv.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ by simp⟩
      invFun := fun y ↦ ⟨y.1 ∘ colEquiv, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hy := (satisfiesSystemSigma_iff_mulVec_eq_zero y.1).mp
          ((mem_sigmaKernel_iff y.1).mp y.2)
        ext r
        have hr := congr_fun hy (rowEquiv r)
        dsimp [Matrix.mulVec, dotProduct, M, indexedEvaluationMatrix] at hr ⊢
        rw [← colEquiv.sum_comp] at hr
        exact hr⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by simp
      right_inv := fun y ↦ Subtype.ext <| funext fun m ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  algebraicRelationBasisOfParam
    ((gaussParamEquivKer M (gaussColSplit M hu) hA).trans kerEquiv)

@[simp]
theorem gaussAlgebraicRelationBasis_coe_apply [Field Fq] [Fintype Fq] [LinearOrder Fq]
    {e u k : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) (hu : e + k = u)
    (s : Fin k) :
    (gaussAlgebraicRelationBasis rowEquiv colEquiv hu s).1 =
      polyFromCoeffs (gaussParamSolution (indexedEvaluationMatrix rowEquiv colEquiv)
        (gaussColSplit (indexedEvaluationMatrix rowEquiv colEquiv) hu)
        (Pi.single s 1) ∘ colEquiv.symm) := by
  dsimp [gaussAlgebraicRelationBasis]
  rw [algebraicRelationBasisOfParam_coe_apply]
  rfl

/-- **Theorem 5.1(a)** (`\label{coeffp}`, Section 5, lines 457–461 & 537–543):
every coefficient of every basis polynomial $P_s \in \mathcal{I}(q, n)$ found by the deduction
algorithm using the deterministic Gauss Algorithm on $M(q, n)$ belongs to the prime field
$\mathbb{F}_p = \mathrm{range}(\mathrm{algebraMap}\, (\mathrm{ZMod}\, p)\, \mathbb{F}_q)$. -/
theorem theorem_5_1_gauss_basis_coeffs_mem_primeField
    [Field Fq] [Fintype Fq] [LinearOrder Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]
    {e u k : ℕ} (rowEquiv : Fin e ≃ WM Fq n) (colEquiv : Fin u ≃ Mon Fq n) (hu : e + k = u)
    (s : Fin k) (m : Mon Fq n) :
    (monBasis Fq n).repr ((gaussAlgebraicRelationBasis rowEquiv colEquiv hu s).1) m ∈
      Set.range (algebraMap (ZMod p) Fq) := by
  have hcoeff :
      (monBasis Fq n).repr ((gaussAlgebraicRelationBasis rowEquiv colEquiv hu s).1) m =
        gaussParamSolution (indexedEvaluationMatrix rowEquiv colEquiv)
          (gaussColSplit (indexedEvaluationMatrix rowEquiv colEquiv) hu)
          (Pi.single s 1) (colEquiv.symm m) := by
    rw [gaussAlgebraicRelationBasis_coe_apply, monBasis_repr_polyFromCoeffs]
    rfl
  rw [hcoeff]
  exact mem_range_algebraMap_zmod_of_forall_ringEquiv p fun φ ↦
    gaussBasisVec_map_eq_self rowEquiv colEquiv hu φ s (colEquiv.symm m)

/-- **Theorem 5.1(b)** (`\label{coeffp}`, Section 5, lines 457–461):
For any finite field $\mathbb{F}_q$ of characteristic $p$ and any $n$, $\mathcal{I}(q, n)$ admits a
basis over $\mathbb{F}_q$ constructed by the deterministic Gauss Algorithm whose coefficients in
$\mathrm{Mon}(q, n)$ all lie in the prime field $\mathbb{F}_p = \mathrm{range}(\mathrm{algebraMap}\,
(\mathrm{ZMod}\, p)\, \mathbb{F}_q)$. -/
theorem exists_primeField_basis_algebraicRelationSubmodule
    (Fq : Type*) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) :
    ∃ (k : ℕ) (B : Module.Basis (Fin k) Fq (algebraicRelationSubmodule Fq n)),
      ∀ (s : Fin k) (m : Mon Fq n),
        (monBasis Fq n).repr (B s).1 m ∈ Set.range (algebraMap (ZMod p) Fq) := by
  let : LinearOrder Fq := LinearOrder.lift' (Fintype.equivFin Fq) (Fintype.equivFin Fq).injective
  let e : ℕ := wm Fq n
  let u : ℕ := Fintype.card (Mon Fq n)
  let k : ℕ := u - e
  have heu : e ≤ u := by
    dsimp [e, u]
    have hcf : Fintype.card (Fin n → Fq) = (Fintype.card Fq) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [wm_def, card_mon, ← hcf]
    exact Fintype.card_subtype_le (fun a : Fin n → Fq ↦ Monotone a)
  have hu : e + k = u := Nat.add_sub_of_le heu
  let rowEquiv : Fin e ≃ WM Fq n :=
    (finCongr (wm_def Fq n)).symm.trans (Fintype.equivFin (WM Fq n)).symm
  let colEquiv : Fin u ≃ Mon Fq n := (Fintype.equivFin (Mon Fq n)).symm
  exact ⟨k, gaussAlgebraicRelationBasis rowEquiv colEquiv hu,
    theorem_5_1_gauss_basis_coeffs_mem_primeField p rowEquiv colEquiv hu⟩

/-- **Theorem 5.1 (Ideal version)** (`\label{coeffp}`, Section 5, lines 457–461):
the ideal $\mathcal{I}(q, n) \subset \mathbb{F}_q\{X_1, \dots, X_n\}$ admits an $\mathbb{F}_q$-basis
represented by bounded-degree polynomials with all coefficients in $\mathbb{F}_p$. -/
theorem exists_primeField_basis_algebraicRelationIdeal
    (Fq : Type*) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) :
    ∃ (k : ℕ) (B : Module.Basis (Fin k) Fq (algebraicRelationIdeal Fq n))
      (P : Fin k → RestrictedMvPolynomial Fq n),
      (∀ s : Fin k, (B s).1 = quotientHom Fq n (P s).1) ∧
      (∀ (s : Fin k) (m : Mon Fq n),
        (monBasis Fq n).repr (P s) m ∈ Set.range (algebraMap (ZMod p) Fq)) := by
  obtain ⟨k, B₀, hB₀⟩ := exists_primeField_basis_algebraicRelationSubmodule Fq p n
  refine ⟨k, B₀.map (algebraicRelationSubmoduleEquivIdeal Fq n),
    fun s ↦ (B₀ s).1, fun s ↦ rfl, hB₀⟩

end

end Papers.arxiv_2309_13804
