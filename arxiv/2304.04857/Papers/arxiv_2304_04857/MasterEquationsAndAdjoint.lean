module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.UniversalMatrix

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-!
# Domain-Restricted Master Equations and Adjoint Equivariance

This module formalizes domain-restricted master equations (`FirstMasterEquationOn`,
`SecondMasterEquationOn`, `MasterEquationsOn`) on open convergence domains $U \subseteq
\mathbb{R}^d$, termwise partial derivatives of matrix powers $(\mathrm{i}\hat{A})^n$, and the
adjoint derivation / equivariance identity `IsAdjointEquivariantMatrixOn` /
`IsAdjointEquivariantMatrix` (Proposition 4.25 of [29]), proving it for `universalGamma` on
`universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$) and for `universalRho` globally.

## Main declarations

* `Papers.«arxiv-2304.04857».FirstMasterEquationOn`,
  `Papers.«arxiv-2304.04857».SecondMasterEquationOn`, and
  `Papers.«arxiv-2304.04857».MasterEquationsOn`: Domain-restricted formulations of Eq.
  (1.12) on an arbitrary set $U \subseteq \mathbb{R}^d$.
* `Papers.«arxiv-2304.04857».IsAdjointEquivariantMatrixOn` and
  `Papers.«arxiv-2304.04857».IsAdjointEquivariantMatrix`: Adjoint derivation property
  $f^{ad}_j A_a \partial_A^j S^e_q(A) = S^e_j(A) f^{jd}_q + S^j_q(A) f^{de}_j$.
* `Papers.«arxiv-2304.04857».isAdjointEquivariantMatrixOn_universalGamma` and
  `Papers.«arxiv-2304.04857».isAdjointEquivariantMatrix_universalRho`: Adjoint equivariance of
  the universal matrices $\gamma(A)$ on `universalDomain sc` and $\rho(A)$ on $\mathbb{R}^d$.
* `Papers.«arxiv-2304.04857».partialDeriv_adjMatrix_pow_entry`: Explicit derivative formula
  $\partial_A^k ((\mathrm{i}\hat{A})^n)_{ij} = \sum_{p=0}^{n-1}
  ((\mathrm{i}\hat{A})^p F_k (\mathrm{i}\hat{A})^{n-1-p})_{ij}$.

## Source correspondence

* Section 1, Eq. (1.12) (lines 203–210): `FirstMasterEquationOn`,
  `SecondMasterEquationOn`, `MasterEquationsOn`
* Appendices A & B, Proposition 4.25 of [29] (`Kupriyanov:2022ohu`, lines 845–848 and
  917–922): `IsAdjointEquivariantMatrixOn`, `IsAdjointEquivariantMatrix`,
  `isAdjointEquivariantMatrixOn_universalGamma`, `isAdjointEquivariantMatrix_universalRho`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix Nat

section MasterEquationsOnAndAdjointEquiv

variable {d : ℕ}

/-- Domain-restricted version of the first master equation (Eq. (1.12), lines
205–206) holding for all $A \in U$. -/
def FirstMasterEquationOn (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ A ∈ U, ∀ (j k l : Fin d),
    ∑ i : Fin d,
      (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
        γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
    ∑ i : Fin d, γ A i l * sc.f j k i

lemma firstMasterEquationOn_def (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    FirstMasterEquationOn sc U γ =
      (∀ A ∈ U, ∀ (j k l : Fin d),
        ∑ i : Fin d,
          (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
            γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
        ∑ i : Fin d, γ A i l * sc.f j k i) := by
  rw [FirstMasterEquationOn]

@[simp]
lemma firstMasterEquationOn_iff (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    FirstMasterEquationOn sc U γ ↔
      ∀ A ∈ U, ∀ (j k l : Fin d),
        ∑ i : Fin d,
          (γ A j i * partialDeriv i (fun A' ↦ γ A' k l) A -
            γ A k i * partialDeriv i (fun A' ↦ γ A' j l) A) =
        ∑ i : Fin d, γ A i l * sc.f j k i := by
  rw [firstMasterEquationOn_def]

lemma FirstMasterEquation.on {sc : LieStructureConstants d}
    {γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (h : FirstMasterEquation sc γ)
    (U : Set (Fin d → ℝ)) : FirstMasterEquationOn sc U γ := by
  rw [firstMasterEquationOn_iff]
  rw [firstMasterEquation_iff] at h
  exact fun A _ ↦ h A

lemma firstMasterEquationOn_univ_iff (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    FirstMasterEquationOn sc Set.univ γ ↔ FirstMasterEquation sc γ := by
  rw [firstMasterEquationOn_iff, firstMasterEquation_iff]
  exact ⟨fun h A ↦ h A trivial, fun h A _ ↦ h A⟩

/-- Domain-restricted version of the second master equation (Eq. (1.12), line 207)
holding for all $A \in U$. -/
def SecondMasterEquationOn (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ A ∈ U, ∀ (a i j : Fin d),
    ∑ l : Fin d,
      (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
        ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0

lemma secondMasterEquationOn_def (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquationOn U γ ρ =
      (∀ A ∈ U, ∀ (a i j : Fin d),
        ∑ l : Fin d,
          (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
            ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0) := by
  rw [SecondMasterEquationOn]

@[simp]
lemma secondMasterEquationOn_iff (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquationOn U γ ρ ↔
      ∀ A ∈ U, ∀ (a i j : Fin d),
        ∑ l : Fin d,
          (γ A j l * partialDeriv l (fun A' ↦ ρ A' i a) A +
            ρ A l a * partialDeriv i (fun A' ↦ γ A' j l) A) = 0 := by
  rw [secondMasterEquationOn_def]

lemma SecondMasterEquation.on {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h : SecondMasterEquation γ ρ) (U : Set (Fin d → ℝ)) :
    SecondMasterEquationOn U γ ρ := by
  rw [secondMasterEquationOn_iff]
  rw [secondMasterEquation_iff] at h
  exact fun A _ ↦ h A

lemma secondMasterEquationOn_univ_iff (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    SecondMasterEquationOn Set.univ γ ρ ↔ SecondMasterEquation γ ρ := by
  rw [secondMasterEquationOn_iff, secondMasterEquation_iff]
  exact ⟨fun h A ↦ h A trivial, fun h A _ ↦ h A⟩

/-- Combined domain-restricted master equations on $U \subseteq \mathbb{R}^d$
(Eq. (1.12)). -/
def MasterEquationsOn (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  FirstMasterEquationOn sc U γ ∧ SecondMasterEquationOn U γ ρ

lemma masterEquationsOn_def (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    MasterEquationsOn sc U γ ρ =
      (FirstMasterEquationOn sc U γ ∧ SecondMasterEquationOn U γ ρ) := by
  rw [MasterEquationsOn]

@[simp]
lemma masterEquationsOn_iff (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    MasterEquationsOn sc U γ ρ ↔
      FirstMasterEquationOn sc U γ ∧ SecondMasterEquationOn U γ ρ := by
  rw [masterEquationsOn_def]

lemma MasterEquationsOn.first {sc : LieStructureConstants d} {U : Set (Fin d → ℝ)}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (h : MasterEquationsOn sc U γ ρ) :
    FirstMasterEquationOn sc U γ := by
  rw [masterEquationsOn_iff] at h
  exact h.1

lemma MasterEquationsOn.second {sc : LieStructureConstants d} {U : Set (Fin d → ℝ)}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (h : MasterEquationsOn sc U γ ρ) :
    SecondMasterEquationOn U γ ρ := by
  rw [masterEquationsOn_iff] at h
  exact h.2

lemma MasterEquations.on {sc : LieStructureConstants d}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (h : MasterEquations sc γ ρ)
    (U : Set (Fin d → ℝ)) : MasterEquationsOn sc U γ ρ :=
  ⟨h.first.on U, h.second.on U⟩

lemma masterEquationsOn_univ_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    MasterEquationsOn sc Set.univ γ ρ ↔ MasterEquations sc γ ρ := by
  rw [masterEquationsOn_iff, masterEquations_iff, firstMasterEquationOn_univ_iff,
    secondMasterEquationOn_univ_iff]

/-- Domain-restricted adjoint derivation / equivariance identity for $S(A)$ (Proposition 4.25 of
[29]): $\mathrm{i}\hat{A}^d_j \partial_A^j S^e_q(A) = S^e_j(A) f^{jd}_q + S^j_q(A) f^{de}_j$
for all $A \in U$. -/
def IsAdjointEquivariantMatrixOn (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ A ∈ U, ∀ (d' e q : Fin d),
    ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
      ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j)

lemma isAdjointEquivariantMatrixOn_def (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsAdjointEquivariantMatrixOn sc U S =
      (∀ A ∈ U, ∀ (d' e q : Fin d),
        ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
          ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j)) := by
  rw [IsAdjointEquivariantMatrixOn]

@[simp]
lemma isAdjointEquivariantMatrixOn_iff (sc : LieStructureConstants d) (U : Set (Fin d → ℝ))
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsAdjointEquivariantMatrixOn sc U S ↔
      ∀ A ∈ U, ∀ (d' e q : Fin d),
        ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
          ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j) := by
  rw [isAdjointEquivariantMatrixOn_def]

/-- Global adjoint derivation / equivariance identity for $S(A)$ (Proposition 4.25 of [29],
used in Appendix A line 848 and Appendix B line 920). -/
def IsAdjointEquivariantMatrix (sc : LieStructureConstants d)
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (A : Fin d → ℝ) (d' e q : Fin d),
    ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
      ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j)

lemma isAdjointEquivariantMatrix_def (sc : LieStructureConstants d)
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsAdjointEquivariantMatrix sc S =
      (∀ (A : Fin d → ℝ) (d' e q : Fin d),
        ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
          ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j)) := by
  rw [IsAdjointEquivariantMatrix]

@[simp]
lemma isAdjointEquivariantMatrix_iff (sc : LieStructureConstants d)
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsAdjointEquivariantMatrix sc S ↔
      ∀ (A : Fin d → ℝ) (d' e q : Fin d),
        ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
          ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j) := by
  rw [isAdjointEquivariantMatrix_def]

lemma IsAdjointEquivariantMatrix.on {sc : LieStructureConstants d}
    {S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (h : IsAdjointEquivariantMatrix sc S)
    (U : Set (Fin d → ℝ)) : IsAdjointEquivariantMatrixOn sc U S := by
  rw [isAdjointEquivariantMatrixOn_iff]
  rw [isAdjointEquivariantMatrix_iff] at h
  exact fun A _ ↦ h A

lemma isAdjointEquivariantMatrixOn_univ_iff (sc : LieStructureConstants d)
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsAdjointEquivariantMatrixOn sc Set.univ S ↔ IsAdjointEquivariantMatrix sc S := by
  rw [isAdjointEquivariantMatrixOn_iff, isAdjointEquivariantMatrix_iff]
  exact ⟨fun h A ↦ h A trivial, fun h A _ ↦ h A⟩

/-- The constant identity matrix $\mathbb{1}$ satisfies `IsAdjointEquivariantMatrix`. -/
theorem isAdjointEquivariantMatrix_one (sc : LieStructureConstants d) :
    IsAdjointEquivariantMatrix sc (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isAdjointEquivariantMatrix_iff]
  intro A d' e q
  simp only [Dynamics.partialDeriv_const, mul_zero, Finset.sum_const_zero, Matrix.one_apply]
  have h1 :
      (∑ j : Fin d, ((if e = j then (1 : ℝ) else 0) * sc.f j d' q +
        (if j = q then (1 : ℝ) else 0) * sc.f d' e j)) =
      sc.f e d' q + sc.f d' e q := by
    rw [Finset.sum_add_distrib]
    simp
  rw [h1, sc.skew e d' q]
  ring

/-- The linear adjoint matrix $\mathrm{i}\hat{A}$ satisfies `IsAdjointEquivariantMatrix` by the
Jacobi identity (1.11). -/
theorem isAdjointEquivariantMatrix_adjMatrix (sc : LieStructureConstants d) :
    IsAdjointEquivariantMatrix sc (adjMatrix sc) := by
  rw [isAdjointEquivariantMatrix_iff]
  intro A d' e q
  have hpd : ∀ x : Fin d, partialDeriv x (fun A' ↦ adjMatrix sc A' e q) A = sc.f x e q :=
    fun x ↦ partialDeriv_adjMatrix sc A x e q
  simp_rw [hpd, adjMatrix_apply]
  calc
    ∑ j : Fin d, (∑ a : Fin d, sc.f a d' j * A a) * sc.f j e q
      = ∑ a : Fin d, A a * ∑ j : Fin d, sc.f a d' j * sc.f j e q := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ a : Fin d, A a * ∑ j : Fin d, (sc.f a e j * sc.f j d' q + sc.f a j q * sc.f d' e j) :=
        by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hjac := sc.jacobi d' e a q
        have hrew :
            (∑ j : Fin d, sc.f a d' j * sc.f j e q) -
              (∑ j : Fin d, (sc.f a e j * sc.f j d' q + sc.f a j q * sc.f d' e j)) =
            ∑ l : Fin d,
              (sc.f e l q * sc.f d' a l + sc.f d' l q * sc.f a e l +
                sc.f a l q * sc.f e d' l) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sc.skew a d' l, sc.skew l e q, sc.skew l d' q, sc.skew d' e l]
          ring
        linarith
    _ = ∑ j : Fin d,
          ((∑ a : Fin d, sc.f a e j * A a) * sc.f j d' q +
            (∑ a : Fin d, sc.f a j q * A a) * sc.f d' e j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- `IsAdjointEquivariantMatrixOn` is closed under matrix multiplication on `U`. -/
theorem isAdjointEquivariantMatrixOn_mul {sc : LieStructureConstants d} {U : Set (Fin d → ℝ)}
    {S T : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hS : IsAdjointEquivariantMatrixOn sc U S) (hT : IsAdjointEquivariantMatrixOn sc U T)
    (hS_diff : ∀ A ∈ U, ∀ e q, DifferentiableAt ℝ (fun A' ↦ S A' e q) A)
    (hT_diff : ∀ A ∈ U, ∀ e q, DifferentiableAt ℝ (fun A' ↦ T A' e q) A) :
    IsAdjointEquivariantMatrixOn sc U (fun A ↦ S A * T A) := by
  rw [isAdjointEquivariantMatrixOn_iff] at hS hT ⊢
  intro A hA d' e q
  simp only [Matrix.mul_apply]
  have hderiv :
      ∀ j : Fin d,
        partialDeriv j (fun A' ↦ ∑ k : Fin d, S A' e k * T A' k q) A =
          ∑ k : Fin d,
            (partialDeriv j (fun A' ↦ S A' e k) A * T A k q +
              S A e k * partialDeriv j (fun A' ↦ T A' k q) A) := by
    intro j
    rw [Dynamics.partialDeriv_finset_sum Finset.univ j
      (fun k _ ↦ DifferentiableAt.fun_mul (hS_diff A hA e k) (hT_diff A hA k q))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Dynamics.partialDeriv_mul j (hS_diff A hA e k) (hT_diff A hA k q)
  simp_rw [hderiv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum :
      (∑ k : Fin d, ∑ j : Fin d,
        adjMatrix sc A d' j *
          (partialDeriv j (fun A' ↦ S A' e k) A * T A k q +
            S A e k * partialDeriv j (fun A' ↦ T A' k q) A)) =
      ∑ k : Fin d,
        ((∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e k) A) * T A k q +
          S A e k *
            (∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ T A' k q) A)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp_rw [hS A hA d' e _, hT A hA d' _ q]
  simp_rw [Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  have hmid :
      (∑ x : Fin d, ∑ i : Fin d, S A e i * sc.f i d' x * T A x q) +
        (∑ x : Fin d, ∑ i : Fin d, S A e x * (T A i q * sc.f d' x i)) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i ↦ S A e x * (T A i q * sc.f d' x i))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [sc.skew j d' k]
    ring
  have houter1 :
      (∑ x : Fin d, ∑ i : Fin d, S A i x * sc.f d' e i * T A x q) =
        ∑ x : Fin d, ∑ i : Fin d, S A x i * T A i q * sc.f d' e x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have houter2 :
      (∑ x : Fin d, ∑ i : Fin d, S A e x * (T A x i * sc.f i d' q)) =
        ∑ x : Fin d, ∑ i : Fin d, S A e i * T A i x * sc.f x d' q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Global product closure of `IsAdjointEquivariantMatrix`. -/
theorem isAdjointEquivariantMatrix_mul {sc : LieStructureConstants d}
    {S T : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hS : IsAdjointEquivariantMatrix sc S) (hT : IsAdjointEquivariantMatrix sc T)
    (hS_diff : ∀ A e q, DifferentiableAt ℝ (fun A' ↦ S A' e q) A)
    (hT_diff : ∀ A e q, DifferentiableAt ℝ (fun A' ↦ T A' e q) A) :
    IsAdjointEquivariantMatrix sc (fun A ↦ S A * T A) := by
  rw [← isAdjointEquivariantMatrixOn_univ_iff]
  exact isAdjointEquivariantMatrixOn_mul (hS.on Set.univ) (hT.on Set.univ)
    (fun A _ ↦ hS_diff A) (fun A _ ↦ hT_diff A)

private lemma differentiableAt_adjMatrix_pow (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (e q : Fin d) :
    DifferentiableAt ℝ (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A :=
  (hasFDerivAt_adjMatrix_pow_entry sc n A e q).differentiableAt

/-- Every power $(\mathrm{i}\hat{A})^n$ satisfies `IsAdjointEquivariantMatrix`. -/
theorem isAdjointEquivariantMatrix_adjMatrix_pow (sc : LieStructureConstants d) (n : ℕ) :
    IsAdjointEquivariantMatrix sc (fun A ↦ (adjMatrix sc A) ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using isAdjointEquivariantMatrix_one sc
  | succ n ih =>
    simpa only [pow_succ] using
      isAdjointEquivariantMatrix_mul ih (isAdjointEquivariantMatrix_adjMatrix sc)
        (differentiableAt_adjMatrix_pow sc n)
        (fun A e q ↦ differentiableAt_adjMatrix sc A e q)

/-- Explicit formula for the directional derivative of matrix powers:
$\partial_A^k ((\mathrm{i}\hat{A})^n)_{ij} = \sum_{p=0}^{n-1}
((\mathrm{i}\hat{A})^p F_k (\mathrm{i}\hat{A})^{n-1-p})_{ij}$. -/
lemma partialDeriv_adjMatrix_pow_entry (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (k i j : Fin d) :
    partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A =
      match n with
      | 0 => 0
      | m + 1 =>
        ∑ p ∈ Finset.range (m + 1),
          ((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (m - p)) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Dynamics.partialDeriv_const]
  | succ m ih =>
    have hpow :
        (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ (m + 1)) i j) =
          fun A' ↦ ∑ r : Fin d, ((adjMatrix sc A') ^ m) i r * adjMatrix sc A' r j := by
      ext A'
      rw [pow_succ, Matrix.mul_apply]
    rw [hpow, Dynamics.partialDeriv_finset_sum Finset.univ k
      (fun r _ ↦ (differentiableAt_adjMatrix_pow sc m A i r).fun_mul
        (differentiableAt_adjMatrix sc A r j))]
    have hterm :
        ∀ r : Fin d,
          partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ m) i r * adjMatrix sc A' r j) A =
            partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ m) i r) A * adjMatrix sc A r j +
              ((adjMatrix sc A) ^ m) i r * adjBasisMatrix sc k r j := by
      intro r
      rw [Dynamics.partialDeriv_mul k (differentiableAt_adjMatrix_pow sc m A i r)
        (differentiableAt_adjMatrix sc A r j), partialDeriv_adjMatrix, adjBasisMatrix_apply]
    simp_rw [hterm, ih]
    rcases m with _ | m'
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · rw [Finset.sum_add_distrib, Finset.sum_range_succ]
      congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_le : p ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub : m' + 1 - p = (m' - p) + 1 := by omega
        rw [hsub, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      · simp [Matrix.mul_apply, Matrix.one_apply]

private lemma matInfNorm_one_le' (d : ℕ) :
    matInfNorm (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
  rw [matInfNorm_def]
  norm_cast
  refine Finset.sup_le fun x _ ↦ le_of_eq ?_
  calc
    ∑ y : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℝ) x y‖₊
      = ‖(1 : Matrix (Fin d) (Fin d) ℝ) x x‖₊ :=
        Finset.sum_eq_single x (fun y _ hy ↦ by simp [Matrix.one_apply_ne (Ne.symm hy)])
          (fun hx ↦ (hx (Finset.mem_univ x)).elim)
    _ = 1 := by simp

private lemma matInfNorm_pow_le_any (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    matInfNorm (M ^ r) ≤ (matInfNorm M) ^ r := by
  rcases r with _ | r
  · simpa only [pow_zero] using matInfNorm_one_le' d
  · exact matInfNorm_pow_le M (by omega)

lemma abs_partialDeriv_adjMatrix_pow_entry_le (sc : LieStructureConstants d) (n : ℕ)
    (A : Fin d → ℝ) (k i j : Fin d) :
    |partialDeriv k (fun A' : Fin d → ℝ ↦ ((adjMatrix sc A') ^ n) i j) A| ≤
      matInfNorm (adjBasisMatrix sc k) * (n : ℝ) * (matInfNorm (adjMatrix sc A)) ^ (n - 1) := by
  rw [partialDeriv_adjMatrix_pow_entry]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    calc
      |∑ p ∈ Finset.range (m + 1),
          ((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (m - p)) i j|
        ≤ ∑ p ∈ Finset.range (m + 1),
            |((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (m - p)) i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range (m + 1),
            matInfNorm (adjBasisMatrix sc k) * (matInfNorm (adjMatrix sc A)) ^ m := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          have h1 := abs_apply_le_matInfNorm
            ((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (m - p)) i j
          have h2 :
              matInfNorm ((adjMatrix sc A) ^ p * adjBasisMatrix sc k *
                  (adjMatrix sc A) ^ (m - p)) ≤
                matInfNorm ((adjMatrix sc A) ^ p) * matInfNorm (adjBasisMatrix sc k) *
                  matInfNorm ((adjMatrix sc A) ^ (m - p)) :=
            (matInfNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (matInfNorm_mul_le _ _) (matInfNorm_nonneg _))
          calc
            |((adjMatrix sc A) ^ p * adjBasisMatrix sc k * (adjMatrix sc A) ^ (m - p)) i j|
              ≤ matInfNorm ((adjMatrix sc A) ^ p) * matInfNorm (adjBasisMatrix sc k) *
                  matInfNorm ((adjMatrix sc A) ^ (m - p)) := h1.trans h2
            _ ≤ (matInfNorm (adjMatrix sc A)) ^ p * matInfNorm (adjBasisMatrix sc k) *
                  (matInfNorm (adjMatrix sc A)) ^ (m - p) := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_right (matInfNorm_pow_le_any _ p) (matInfNorm_nonneg _))
                  (matInfNorm_pow_le_any _ (m - p)) (matInfNorm_nonneg _)
                  (mul_nonneg (pow_nonneg (matInfNorm_nonneg _) _) (matInfNorm_nonneg _))
            _ = matInfNorm (adjBasisMatrix sc k) *
                  ((matInfNorm (adjMatrix sc A)) ^ p *
                    (matInfNorm (adjMatrix sc A)) ^ (m - p)) := by ring
            _ = matInfNorm (adjBasisMatrix sc k) * (matInfNorm (adjMatrix sc A)) ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hp_le]
      _ = matInfNorm (adjBasisMatrix sc k) * ((m + 1 : ℕ) : ℝ) *
            (matInfNorm (adjMatrix sc A)) ^ m := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

lemma summable_norm_partialDeriv_universalGamma_entry (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (k i j : Fin d) :
    Summable fun n : ℕ ↦
      ‖universalSeriesCoeff n * partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ n) i j) A‖ := by
  rw [mem_universalDomain_iff] at hA
  have hpi : 0 < 2 * Real.pi := by positivity
  have hr_nn : 0 ≤ matInfNorm (adjMatrix sc A) / (2 * Real.pi) :=
    div_nonneg (matInfNorm_nonneg _) hpi.le
  have hr_lt : matInfNorm (adjMatrix sc A) / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hA
  have hr_norm : ‖matInfNorm (adjMatrix sc A) / (2 * Real.pi)‖ < 1 := by
    rwa [Real.norm_of_nonneg hr_nn]
  have hs_n : Summable fun n : ℕ ↦ (n : ℝ) * (matInfNorm (adjMatrix sc A) / (2 * Real.pi)) ^ n :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).congr fun n ↦ by simp
  have hs_shift :
      Summable fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (matInfNorm (adjMatrix sc A) / (2 * Real.pi)) ^ n := by
    have hadd := hs_n.add (summable_geometric_of_lt_one hr_nn hr_lt)
    refine hadd.congr fun n ↦ ?_
    push_cast
    ring
  have hs_dom :
      Summable fun n : ℕ ↦
        (matInfNorm (adjBasisMatrix sc k) * (4 / (2 * Real.pi))) *
          (((n + 1 : ℕ) : ℝ) * (matInfNorm (adjMatrix sc A) / (2 * Real.pi)) ^ n) :=
    hs_shift.mul_left _
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_dom
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |universalSeriesCoeff (n + 1)| *
        |partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ (n + 1)) i j) A|
      ≤ (4 / (2 * Real.pi) ^ (n + 1)) *
          (matInfNorm (adjBasisMatrix sc k) * ((n + 1 : ℕ) : ℝ) *
            (matInfNorm (adjMatrix sc A)) ^ n) := by
        refine mul_le_mul (abs_universalSeriesCoeff_le (n + 1)) ?_ (abs_nonneg _) (by positivity)
        simpa only [Nat.add_sub_cancel] using
          abs_partialDeriv_adjMatrix_pow_entry_le sc (n + 1) A k i j
    _ = (matInfNorm (adjBasisMatrix sc k) * (4 / (2 * Real.pi))) *
          (((n + 1 : ℕ) : ℝ) * (matInfNorm (adjMatrix sc A) / (2 * Real.pi)) ^ n) := by
        rw [pow_succ, div_pow]
        ring

private lemma summable_partialDeriv_universalGamma_entry (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (k i j : Fin d) :
    Summable fun n : ℕ ↦
      universalSeriesCoeff n * partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ n) i j) A :=
  (summable_norm_partialDeriv_universalGamma_entry sc hA k i j).of_norm

lemma summable_norm_partialDeriv_universalRho_entry (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (k i j : Fin d) :
    Summable fun n : ℕ ↦
      ‖universalRhoCoeff n * partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ n) i j) A‖ := by
  have hexp :
      Summable fun n : ℕ ↦
        matInfNorm (adjBasisMatrix sc k) * ((matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ)) := by
    have hs : Summable fun n : ℕ ↦ (matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using
        (NormedSpace.expSeries_div_hasSum_exp (x := matInfNorm (adjMatrix sc A))).summable
    exact hs.mul_left _
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp
  rw [Real.norm_eq_abs, abs_mul, universalRhoCoeff_def, abs_of_nonneg (by positivity)]
  have hfac :
      (((n + 1 + 1)! : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hle : ((n + 1 : ℕ) : ℝ) / (((n + 1 + 1)! : ℕ) : ℝ) ≤ 1 / (n ! : ℝ) := by
    rw [hfac]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have h3 : (0 : ℝ) < (n ! : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) h3]
    nlinarith
  calc
    1 / (((n + 1 + 1)! : ℕ) : ℝ) *
        |partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ (n + 1)) i j) A|
      ≤ 1 / (((n + 1 + 1)! : ℕ) : ℝ) *
          (matInfNorm (adjBasisMatrix sc k) * ((n + 1 : ℕ) : ℝ) *
            (matInfNorm (adjMatrix sc A)) ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [Nat.add_sub_cancel] using
          abs_partialDeriv_adjMatrix_pow_entry_le sc (n + 1) A k i j
    _ = matInfNorm (adjBasisMatrix sc k) * ((matInfNorm (adjMatrix sc A)) ^ n *
          (((n + 1 : ℕ) : ℝ) / (((n + 1 + 1)! : ℕ) : ℝ))) := by ring
    _ ≤ matInfNorm (adjBasisMatrix sc k) *
          ((matInfNorm (adjMatrix sc A)) ^ n * (1 / (n ! : ℝ))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (pow_nonneg (matInfNorm_nonneg _) n))
          (matInfNorm_nonneg _)
    _ = matInfNorm (adjBasisMatrix sc k) * ((matInfNorm (adjMatrix sc A)) ^ n / (n ! : ℝ)) := by
        ring

private lemma summable_partialDeriv_universalRho_entry (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (k i j : Fin d) :
    Summable fun n : ℕ ↦
      universalRhoCoeff n * partialDeriv k (fun A' ↦ ((adjMatrix sc A') ^ n) i j) A :=
  (summable_norm_partialDeriv_universalRho_entry sc A k i j).of_norm

private lemma isAdjointEquivariant_series_at (sc : LieStructureConstants d) (c : ℕ → ℝ)
    (A : Fin d → ℝ) (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hS_val : ∀ r s : Fin d, S A r s = ∑' n : ℕ, c n * ((adjMatrix sc A) ^ n) r s)
    (hS_deriv : ∀ j e q : Fin d,
      partialDeriv j (fun A' ↦ S A' e q) A =
        ∑' n : ℕ, c n * partialDeriv j (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A)
    (hs_val : ∀ r s : Fin d, Summable fun n : ℕ ↦ c n * ((adjMatrix sc A) ^ n) r s)
    (hs_deriv : ∀ j e q : Fin d,
      Summable fun n : ℕ ↦ c n * partialDeriv j (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A)
    (d' e q : Fin d) :
    ∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ S A' e q) A =
      ∑ j : Fin d, (S A e j * sc.f j d' q + S A j q * sc.f d' e j) := by
  simp_rw [hS_deriv, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ (hs_deriv j e q).mul_left (adjMatrix sc A d' j)]
  have hterm :
      (fun n : ℕ ↦ ∑ j : Fin d,
        adjMatrix sc A d' j *
          (c n * partialDeriv j (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A)) =
      fun n : ℕ ↦ ∑ j : Fin d,
        ((c n * ((adjMatrix sc A) ^ n) e j) * sc.f j d' q +
          (c n * ((adjMatrix sc A) ^ n) j q) * sc.f d' e j) := by
    ext n
    have heq := (isAdjointEquivariantMatrix_iff sc _).mp
      (isAdjointEquivariantMatrix_adjMatrix_pow sc n) A d' e q
    have hmul :
        (∑ j : Fin d, adjMatrix sc A d' j *
          (c n * partialDeriv j (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A)) =
        c n * ∑ j : Fin d,
          adjMatrix sc A d' j * partialDeriv j (fun A' ↦ ((adjMatrix sc A') ^ n) e q) A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm]
  have hs_rhs :
      ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Summable fun n : ℕ ↦
          (c n * ((adjMatrix sc A) ^ n) e j) * sc.f j d' q +
            (c n * ((adjMatrix sc A) ^ n) j q) * sc.f d' e j :=
    fun j _ ↦ ((hs_val e j).mul_right _).add ((hs_val j q).mul_right _)
  rw [Summable.tsum_finsetSum hs_rhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Summable.tsum_add ((hs_val e j).mul_right _) ((hs_val j q).mul_right _),
    tsum_mul_right, tsum_mul_right, hS_val e j, hS_val j q]

/-- The universal matrix function `universalGamma sc` satisfies `IsAdjointEquivariantMatrixOn`
on `universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$, Proposition 4.25 of [29]). -/
theorem isAdjointEquivariantMatrixOn_universalGamma (sc : LieStructureConstants d) :
    IsAdjointEquivariantMatrixOn sc (universalDomain sc) (universalGamma sc) := by
  rw [isAdjointEquivariantMatrixOn_iff]
  intro A hA d' e q
  exact isAdjointEquivariant_series_at sc universalSeriesCoeff A (universalGamma sc)
    (fun r s ↦ by simp [universalGamma_apply, universalGammaTerm_apply])
    (fun j e' q' ↦ partialDeriv_universalGamma sc hA j e' q')
    (fun r s ↦ by simpa [universalGammaTerm_apply] using summable_universalGammaTerm hA r s)
    (fun j e' q' ↦ summable_partialDeriv_universalGamma_entry sc hA j e' q') d' e q

/-- The universal matrix function `universalRho sc` satisfies `IsAdjointEquivariantMatrix`
globally on $\mathbb{R}^d$ (Proposition 4.25 of [29]). -/
theorem isAdjointEquivariantMatrix_universalRho (sc : LieStructureConstants d) :
    IsAdjointEquivariantMatrix sc (universalRho sc) := by
  rw [isAdjointEquivariantMatrix_iff]
  intro A d' e q
  exact isAdjointEquivariant_series_at sc universalRhoCoeff A (universalRho sc)
    (fun r s ↦ by simp [universalRho_apply, universalRhoTerm_apply])
    (fun j e' q' ↦ partialDeriv_universalRho sc A j e' q')
    (fun r s ↦ by simpa [universalRhoTerm_apply] using summable_universalRhoTerm sc A r s)
    (fun j e' q' ↦ summable_partialDeriv_universalRho_entry sc A j e' q') d' e q

end MasterEquationsOnAndAdjointEquiv

end Papers.arxiv_2304_04857
