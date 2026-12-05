module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. F. Adans, Jose F. Gomes, G. V. Lobo, A.
   H. Zimerman, "Comments on the negative grade KdV hierarchy", arXiv:2312.14349 (v1),
   https://arxiv.org/abs/2312.14349, DOI: https://doi.org/10.21468/SciPostPhysProc.14.014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14349.AffineSl2

/-!
# Negative Grade KdV Hierarchy and Vacuum Coalescence

This module formalizes Section 3 (lines 290–372) of Y. F. Adans, J. F. Gomes, G. V. Lobo, and
A. H. Zimerman, *"Comments on the negative grade KdV hierarchy"* (`arXiv:2312.14349v1`):

1. **Spatial Lax operator $A_x^{\mathrm{KdV}}(J)$**:
   $A_x^{\mathrm{KdV}}(J) = E^{(1)} + A^{(-1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)} +
   J E_{-\alpha}^{(0)}$ (eq. (24)) and its $2 \times 2$ spectral evaluation
   $\begin{pmatrix} 0 & 1 \\ \lambda + J & 0 \end{pmatrix}$.
2. **Temporal Lax operator $A_{\tau_{-N}}^{\mathrm{KdV}}(J)$ and graded zero-curvature system**:
   $A_{\tau_{-N}}^{\mathrm{KdV}}(J) = \sum_{i=-N-2}^{-1} \mathcal{D}^{(i)}$ with
   $\mathcal{D}^{(i)} \in \mathcal{G}_i$ (eq. (25)) and the equivalence between the
   full loop-algebra zero-curvature equation and the grade-by-grade system at grades $-N-3$
   through $0$ for all $N \ge 1$ (eqs. (26)–(30)).
3. **Odd-flow selection theorem for negative KdV**:
   For $J \neq 0$ and non-zero $\mathcal{D}^{(-N-2)} \in \mathcal{G}_{-N-2}$, the lowest-grade
   commutator $\left[A^{(-1)}, \mathcal{D}^{(-N-2)}\right] = 0$ (eq. (26))
   holds if and only if $N = 2m - 1$ is odd (`N % 2 = 1`) and $\mathcal{D}^{(-N-2)}$ is a
   non-zero scalar multiple of $E_{-\alpha}^{(-m)}$ (lines 312–315).
4. **First negative KdV flow ($N = 1$, $\tau_{-1}$)**:
   The graded components $\mathcal{D}^{(-1)}, \mathcal{D}^{(-2)}, \mathcal{D}^{(-3)}$ and
   temporal Lax operator $A_{\tau_{-1}}^{\mathrm{KdV}}$ in terms of the non-local potential
   $J = \eta_x$ (eq. (31)), its $2 \times 2$ spectral matrix, the $N = 1$ negative
   KdV equation of motion $4 \eta_x \eta_{x,\tau_{-1}} + 2 \eta_{2x} \eta_{\tau_{-1}} -
   \eta_{3x,\tau_{-1}} = 0$ (eq. (32)), the graded zero-curvature equivalence,
   and the $2 \times 2$ spectral `Matrix.IsZeroCurvatureAt` equivalence.
5. **Second negative KdV flow ($N = 3$, $\tau_{-3}$) and Erratum 2**:
   The non-local auxiliary density $\mathcal{B}_x = 4 \eta_x \eta_{x,\tau_{-3}} +
   2 \eta_{2x} \eta_{\tau_{-3}} - \eta_{3x,\tau_{-3}}$ (eq. (34)), the repaired graded components
   $\mathcal{D}^{(-1)}, \dots, \mathcal{D}^{(-5)}$ of $A_{\tau_{-3}}^{\mathrm{KdV}}$ and repaired
   equation of motion (eqs. (33), (35)), together with the printed expressions
   and compiling counterexample theorems demonstrating that printed eq. (33) fails grade $-2$ when
   $2 \eta_{\tau_{-3}} \eta_x - \eta_{2x,\tau_{-3}} \neq 0$ and fails grade $-4$ when
   $\mathcal{B}_{2x} \neq 0$.
6. **Vacuum coalescence in the negative KdV hierarchy**:
   Constant vacuum configurations $\eta_x = \eta_0$ (both $\eta_0 = 0$ and $\eta_0 \neq 0$)
   satisfy the $N = 1$ and $N = 3$ negative KdV equations of motion, the lowest-grade vacuum
   commutator $\left[\eta_0 E_{-\alpha}^{(0)}, a_{-N-2} E_{-\alpha}^{(-n)}\right] = 0$ holds
   unconditionally for all $\eta_0$ (eq. (37)), and explicit non-trivial graded vacuum temporal
   Lax operators satisfy the full vacuum zero-curvature equation (eq. (36)) for every odd flow
   $N = 2n - 1$ and every $\eta_0$.

## Main declarations

- `Papers.arxiv_2312_14349.kdvLaxAm1`, `kdvSpatialLax`, `evalSpectral_kdvSpatialLax`:
  Spatial Lax operator $A_x^{\mathrm{KdV}}(J)$ and its spectral evaluation (eq. (24)).
- `Papers.arxiv_2312_14349.kdvTemporalLax`, `kdvZeroCurvature_iff_graded`:
  Temporal Lax operator $A_{\tau_{-N}}^{\mathrm{KdV}}(J)$ (eq. (25)) and the
  grade-by-grade zero-curvature equivalence (eqs. (26)–(30)).
- `Papers.arxiv_2312_14349.kdvLowestGrade_eq_zero_iff_odd`:
  Odd-flow selection theorem for the negative KdV hierarchy (lines 312–315).
- `Papers.arxiv_2312_14349.kdvNegOneD1`, `kdvNegOneD2`, `kdvNegOneD3`,
  `kdvNegOneTemporalLax`, `evalSpectral_kdvNegOneTemporalLax`, `KdVNegOneEq`,
  `kdvNegOne_zeroCurvature_iff`, `isZeroCurvatureAt_evalSpectral_kdvNegOne_iff`:
  The $N = 1$ negative KdV flow (eqs. (31)–(32)).
- `Papers.arxiv_2312_14349.kdvNegThreeBDeriv`, `kdvNegThreeD1`, `kdvNegThreeD2`,
  `kdvNegThreeD3`, `kdvNegThreeD4`, `kdvNegThreeD5`, `kdvNegThreeTemporalLax`,
  `evalSpectral_kdvNegThreeTemporalLax`, `KdVNegThreeEq`, `kdvNegThree_zeroCurvature_iff`:
  The $N = 3$ negative KdV flow (eqs. (33)–(35)).
- `Papers.arxiv_2312_14349.kdvNegThreeD3Printed`, `kdvNegThreeD5Printed`,
  `KdVNegThreeEqPrinted`, `kdvNegThreePrinted_grade_neg_two_ne_zero`,
  `kdvNegThreePrinted_grade_neg_four_ne_zero`:
  Erratum 2 printed declarations and counterexamples for eqs. (33) and (35).
- `Papers.arxiv_2312_14349.kdvNegOneEq_vacuum`, `kdvNegThreeEq_vacuum`,
  `kdvNegThreeEqPrinted_vacuum`, `kdvVacuum_lowestGrade_lie_eq_zero`,
  `exists_kdvVacuum_temporalLax_zeroCurvature`:
  Vacuum coalescence theorems (eqs. (36)–(37), lines 358–372).

## Source correspondence

- `group34-JFG-2bis.tex`, Section 3, lines 290–372,
  equations (24)–(37).

## Formalization Notes

- In eq. (33) (lines 337–345), the printed coefficients
  $\frac{2\eta_{\tau_{-3}}\eta_x - \eta_{2x,\tau_{-3}}}{8} E_{-\alpha}^{(-1)}$ in
  $\mathcal{D}^{(-3)}$ and $\frac{\mathcal{B}_{2x} - \eta_x \mathcal{B}}{8} E_{-\alpha}^{(-2)}$
  in $\mathcal{D}^{(-5)}$ fail the grade $-2$ and grade $-4$ zero-curvature projections; the
  zero-curvature recursion uniquely gives
  $\frac{2\eta_{\tau_{-3}}\eta_x - \eta_{2x,\tau_{-3}}}{4} E_{-\alpha}^{(-1)}$ and
  $\frac{\mathcal{B}_{2x} - 2\eta_x \mathcal{B}}{16} E_{-\alpha}^{(-2)}$, and in eq. (35) the
  last term is $-\eta_{2x}\mathcal{B}$ rather than
  $+\eta_{2x}\mathcal{B}$. See `README.md#formalization-notes` (Erratum 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_14349

open Matrix
open scoped LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### 1. Spatial Lax Operator $A_x^{\mathrm{KdV}}(J)$ (eq. (24)) -/

variable (R) in
/-- The grade $-1$ potential component $A^{(-1)} = J E_{-\alpha}^{(0)} \in \mathcal{G}_{-1}$ of the
KdV spatial Lax operator (eq. (24)). -/
def kdvLaxAm1 (J : R) : LoopMat R :=
  J • eNegGen R 0

variable (R) in
theorem kdvLaxAm1_def (J : R) :
    kdvLaxAm1 R J = J • eNegGen R 0 := by rfl

@[simp]
theorem kdvLaxAm1_mem_principalGradeSubmodule_neg_one (J : R) :
    kdvLaxAm1 R J ∈ principalGradeSubmodule R (-1) := by
  have h1 : (-1 : ℤ) = 2 * 0 - 1 := by ring
  rw [kdvLaxAm1_def, h1]
  exact Submodule.smul_mem _ J (eNegGen_mem_principalGradeSubmodule (R := R) 0)

@[simp]
theorem evalSpectral_kdvLaxAm1 (u : Rˣ) (J : R) :
    evalSpectral u (kdvLaxAm1 R J) = matrixTwo 0 0 J 0 := by
  simp [kdvLaxAm1_def, matrixTwo_smul]

variable (R) in
/-- The spatial Lax operator
$A_x^{\mathrm{KdV}}(J) = E^{(1)} + A^{(-1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)} +
J E_{-\alpha}^{(0)}$ of the KdV hierarchy (eq. (24)). -/
def kdvSpatialLax (J : R) : LoopMat R :=
  eOne R + kdvLaxAm1 R J

variable (R) in
theorem kdvSpatialLax_def (J : R) :
    kdvSpatialLax R J = eOne R + kdvLaxAm1 R J := by rfl

/-- Generator expansion
$A_x^{\mathrm{KdV}}(J) = E_\alpha^{(0)} + E_{-\alpha}^{(1)} + J E_{-\alpha}^{(0)}$
(eq. (24)). -/
theorem kdvSpatialLax_eq_gens (J : R) :
    kdvSpatialLax R J = ePosGen R 0 + eNegGen R 1 + J • eNegGen R 0 := by
  rw [kdvSpatialLax_def, eOne_def, kdvLaxAm1_def]

/-- Spectral evaluation of $A_x^{\mathrm{KdV}}(J)$ at $\lambda = u \in R^\times$ yields the
$2 \times 2$ matrix $\begin{pmatrix} 0 & 1 \\ u + J & 0 \end{pmatrix}$
(eq. (24)). -/
@[simp]
theorem evalSpectral_kdvSpatialLax (u : Rˣ) (J : R) :
    evalSpectral u (kdvSpatialLax R J) = matrixTwo 0 1 ((u : R) + J) 0 := by
  simp [kdvSpatialLax_def, matrixTwo_add]

/-! ### 2. Temporal Lax Operator $A_{\tau_{-N}}^{\mathrm{KdV}}(J)$ and Graded Zero Curvature -/

variable (R) in
/-- The negative-flow temporal Lax operator
$A_{\tau_{-N}}^{\mathrm{KdV}}(J) = \mathcal{D}^{(-N-2)} + \mathcal{D}^{(-N-1)} + \cdots +
\mathcal{D}^{(-1)} = \sum_{i=-N-2}^{-1} \mathcal{D}^{(i)}$ (eq. (25)). -/
def kdvTemporalLax (N : ℕ) (D : ℤ → LoopMat R) : LoopMat R :=
  ∑ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), D i

variable (R) in
theorem kdvTemporalLax_def (N : ℕ) (D : ℤ → LoopMat R) :
    kdvTemporalLax R N D = ∑ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), D i := by rfl

private lemma gradeProj_sum_shift {s : Finset ℤ} {F : ℤ → LoopMat R} {δ : ℤ}
    (hF : ∀ i ∈ s, F i ∈ principalGradeSubmodule R (i + δ)) (j : ℤ) :
    gradeProj R j (∑ i ∈ s, F i) = if j - δ ∈ s then F (j - δ) else 0 := by
  rw [map_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single (j - δ)]
    · have hmem := hF (j - δ) hj
      rw [sub_add_cancel] at hmem
      exact gradeProj_eq_self_of_mem hmem
    · intro i hi hij
      exact gradeProj_eq_zero_of_mem_of_ne (hF i hi) (by omega)
    · intro hnot
      exact (hnot hj).elim
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    refine gradeProj_eq_zero_of_mem_of_ne (hF i hi) (fun hji ↦ hj ?_)
    have hEq : j - δ = i := by omega
    exact hEq ▸ hi

private lemma sum_gradeProj_eq_self_of_mem {t : Finset ℤ} {k : ℤ} {Y : LoopMat R}
    (hk : k ∈ t) (hY : Y ∈ principalGradeSubmodule R k) :
    ∑ j ∈ t, gradeProj R j Y = Y := by
  rw [Finset.sum_eq_single k]
  · exact gradeProj_eq_self_of_mem hY
  · intro j _ hjk
    exact gradeProj_eq_zero_of_mem_of_ne hY hjk
  · intro hnot
    exact (hnot hk).elim

private lemma gradeProj_kdvZeroCurvature {N : ℕ} {J Jt : R} {D Dx : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), D i ∈ principalGradeSubmodule R i)
    (hDx : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), Dx i ∈ principalGradeSubmodule R i)
    (j : ℤ) :
    gradeProj R j
      (∑ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), Dx i - Jt • eNegGen R 0 +
        ⁅kdvSpatialLax R J, kdvTemporalLax R N D⁆) =
      (if j ∈ Finset.Icc (-(N : ℤ) - 2) (-1) then Dx j else 0) -
        (if j = -1 then Jt • eNegGen R 0 else 0) +
        ((if j - 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) then ⁅eOne R, D (j - 1)⁆ else 0) +
          (if j + 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) then
            ⁅kdvLaxAm1 R J, D (j + 1)⁆ else 0)) := by
  have heOne : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1),
      ⁅eOne R, D i⁆ ∈ principalGradeSubmodule R (i + 1) := by
    intro i hi
    rw [add_comm]
    exact lie_mem_principalGradeSubmodule (eOne_mem_principalGradeSubmodule_one (R := R))
      (hD i hi)
  have hAm1 : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1),
      ⁅kdvLaxAm1 R J, D i⁆ ∈ principalGradeSubmodule R (i + (-1)) := by
    intro i hi
    rw [add_comm]
    exact lie_mem_principalGradeSubmodule
      (kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) J) (hD i hi)
  have hJt : Jt • eNegGen R 0 ∈ principalGradeSubmodule R (-1) :=
    kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) Jt
  have hJt_proj : gradeProj R j (Jt • eNegGen R 0) =
      if j = -1 then Jt • eNegGen R 0 else 0 := by
    split_ifs with hj
    · subst hj
      exact gradeProj_eq_self_of_mem hJt
    · exact gradeProj_eq_zero_of_mem_of_ne hJt hj
  rw [kdvSpatialLax_def, kdvTemporalLax_def, add_lie, lie_sum, lie_sum,
    LinearMap.map_add, LinearMap.map_sub, LinearMap.map_add,
    gradeProj_sum_of_mem hDx j, hJt_proj,
    gradeProj_sum_shift heOne j, gradeProj_sum_shift hAm1 j, sub_neg_eq_add]

/-- Graded decomposition of the negative KdV zero-curvature equation (eqs. (26)–(30)): for $N
\ge 1$ and homogeneous
components $\mathcal{D}^{(i)}, \partial_x \mathcal{D}^{(i)} \in \mathcal{G}_i$
($-N - 2 \le i \le -1$), the zero-curvature equation
$\partial_x A_{\tau_{-N}}^{\mathrm{KdV}} - \partial_{\tau_{-N}} A_x^{\mathrm{KdV}} +
\left[A_x^{\mathrm{KdV}}, A_{\tau_{-N}}^{\mathrm{KdV}}\right] = 0$ holds if and only if all
grades from $-N - 3$ to $0$ vanish simultaneously. -/
theorem kdvZeroCurvature_iff_graded {N : ℕ} (hN : 1 ≤ N) (J Jt : R)
    {D Dx : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), D i ∈ principalGradeSubmodule R i)
    (hDx : ∀ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), Dx i ∈ principalGradeSubmodule R i) :
    ∑ i ∈ Finset.Icc (-(N : ℤ) - 2) (-1), Dx i - Jt • eNegGen R 0 +
        ⁅kdvSpatialLax R J, kdvTemporalLax R N D⁆ = 0 ↔
      ⁅kdvLaxAm1 R J, D (-(N : ℤ) - 2)⁆ = 0 ∧
      Dx (-(N : ℤ) - 2) + ⁅kdvLaxAm1 R J, D (-(N : ℤ) - 1)⁆ = 0 ∧
      (∀ i ∈ Finset.Icc (-(N : ℤ) - 1) (-2),
        Dx i + ⁅eOne R, D (i - 1)⁆ + ⁅kdvLaxAm1 R J, D (i + 1)⁆ = 0) ∧
      Dx (-1) + ⁅eOne R, D (-2)⁆ - Jt • eNegGen R 0 = 0 ∧
      ⁅eOne R, D (-1)⁆ = 0 := by
  let s := Finset.Icc (-(N : ℤ) - 2) (-1)
  let t := Finset.Icc (-(N : ℤ) - 3) 0
  let Z := ∑ i ∈ s, Dx i - Jt • eNegGen R 0 + ⁅kdvSpatialLax R J, kdvTemporalLax R N D⁆
  have hsum_Z : ∑ j ∈ t, gradeProj R j Z = Z := by
    have hZ_expand : Z = ∑ i ∈ s, Dx i - Jt • eNegGen R 0 +
        (∑ i ∈ s, ⁅eOne R, D i⁆ + ∑ i ∈ s, ⁅kdvLaxAm1 R J, D i⁆) := by
      simp only [Z, kdvSpatialLax_def, kdvTemporalLax_def, s, add_lie, lie_sum,
        Finset.sum_add_distrib]
    rw [hZ_expand]
    simp only [LinearMap.map_add, LinearMap.map_sub, map_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := t) (t := s)]
    rw [Finset.sum_comm (s := t) (t := s) (f := fun j i ↦ gradeProj R j ⁅eOne R, D i⁆)]
    rw [Finset.sum_comm (s := t) (t := s) (f := fun j i ↦ gradeProj R j ⁅kdvLaxAm1 R J, D i⁆)]
    have h1 : ∑ i ∈ s, ∑ j ∈ t, gradeProj R j (Dx i) = ∑ i ∈ s, Dx i := by
      refine Finset.sum_congr rfl fun i hi ↦ sum_gradeProj_eq_self_of_mem ?_ (hDx i hi)
      simp only [s, t, Finset.mem_Icc] at hi ⊢
      omega
    have h2 : ∑ j ∈ t, gradeProj R j (Jt • eNegGen R 0) = Jt • eNegGen R 0 := by
      refine sum_gradeProj_eq_self_of_mem ?_
        (kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) Jt)
      simp only [t, Finset.mem_Icc]
      omega
    have h3 : ∑ i ∈ s, ∑ j ∈ t, gradeProj R j ⁅eOne R, D i⁆ = ∑ i ∈ s, ⁅eOne R, D i⁆ := by
      refine Finset.sum_congr rfl fun i hi ↦
        sum_gradeProj_eq_self_of_mem (k := 1 + i) ?_
          (lie_mem_principalGradeSubmodule (eOne_mem_principalGradeSubmodule_one (R := R))
            (hD i hi))
      simp only [s, t, Finset.mem_Icc] at hi ⊢
      omega
    have h4 : ∑ i ∈ s, ∑ j ∈ t, gradeProj R j ⁅kdvLaxAm1 R J, D i⁆ =
        ∑ i ∈ s, ⁅kdvLaxAm1 R J, D i⁆ := by
      refine Finset.sum_congr rfl fun i hi ↦
        sum_gradeProj_eq_self_of_mem (k := -1 + i) ?_
          (lie_mem_principalGradeSubmodule
            (kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) J) (hD i hi))
      simp only [s, t, Finset.mem_Icc] at hi ⊢
      omega
    rw [h1, h2, h3, h4]
  have hZ_iff : Z = 0 ↔ ∀ j ∈ t, gradeProj R j Z = 0 := by
    constructor
    · intro hZ j _
      rw [hZ, map_zero]
    · intro hproj
      rw [← hsum_Z]
      exact Finset.sum_eq_zero hproj
  rw [hZ_iff]
  have hp_low : gradeProj R (-(N : ℤ) - 3) Z = ⁅kdvLaxAm1 R J, D (-(N : ℤ) - 2)⁆ := by
    rw [gradeProj_kdvZeroCurvature hD hDx (-(N : ℤ) - 3)]
    have h1 : ¬ (-(N : ℤ) - 3 ∈ Finset.Icc (-(N : ℤ) - 2) (-1)) := by
      simp only [Finset.mem_Icc]; omega
    have h2 : (-(N : ℤ) - 3 : ℤ) ≠ -1 := by omega
    have h3 : ¬ (-(N : ℤ) - 3 - 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1)) := by
      simp only [Finset.mem_Icc]; omega
    have h4 : -(N : ℤ) - 3 + 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h5 : -(N : ℤ) - 3 + 1 = -(N : ℤ) - 2 := by ring
    simp [h1, h2, h3, h5]
  have hp_second : gradeProj R (-(N : ℤ) - 2) Z =
      Dx (-(N : ℤ) - 2) + ⁅kdvLaxAm1 R J, D (-(N : ℤ) - 1)⁆ := by
    rw [gradeProj_kdvZeroCurvature hD hDx (-(N : ℤ) - 2)]
    have h1 : -(N : ℤ) - 2 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h2 : (-(N : ℤ) - 2 : ℤ) ≠ -1 := by omega
    have h3 : ¬ (-(N : ℤ) - 2 - 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1)) := by
      simp only [Finset.mem_Icc]; omega
    have h4 : -(N : ℤ) - 2 + 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h5 : -(N : ℤ) - 2 + 1 = -(N : ℤ) - 1 := by ring
    simp [h1, h2, h3, h5]
  have hp_mid : ∀ i ∈ Finset.Icc (-(N : ℤ) - 1) (-2),
      gradeProj R i Z = Dx i + ⁅eOne R, D (i - 1)⁆ + ⁅kdvLaxAm1 R J, D (i + 1)⁆ := by
    intro i hi
    rw [gradeProj_kdvZeroCurvature hD hDx i]
    simp only [Finset.mem_Icc] at hi
    have h1 : i ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h2 : i ≠ -1 := by omega
    have h3 : i - 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h4 : i + 1 ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    simp [h1, h2, h3, h4, add_assoc]
  have hp_m1 : gradeProj R (-1) Z =
      Dx (-1) + ⁅eOne R, D (-2)⁆ - Jt • eNegGen R 0 := by
    rw [gradeProj_kdvZeroCurvature hD hDx (-1)]
    have h1 : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h3 : (-1 - 1 : ℤ) ∈ Finset.Icc (-(N : ℤ) - 2) (-1) := by
      simp only [Finset.mem_Icc]; omega
    have h4 : ¬ ((-1 + 1 : ℤ) ∈ Finset.Icc (-(N : ℤ) - 2) (-1)) := by
      simp only [Finset.mem_Icc]; omega
    simp only [h1, ↓reduceIte, h3, h4, add_zero]
    abel
  have hp_zero : gradeProj R 0 Z = ⁅eOne R, D (-1)⁆ := by
    rw [gradeProj_kdvZeroCurvature hD hDx 0]
    have h1 : ¬ ((0 : ℤ) ∈ Finset.Icc (-(N : ℤ) - 2) (-1)) := by
      simp only [Finset.mem_Icc]; omega
    have h2 : (0 : ℤ) ≠ -1 := by omega
    simp [h1, h2]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hp_low]
      exact hall (-(N : ℤ) - 3) (by simp only [t, Finset.mem_Icc]; omega)
    · rw [← hp_second]
      exact hall (-(N : ℤ) - 2) (by simp only [t, Finset.mem_Icc]; omega)
    · intro i hi
      rw [← hp_mid i hi]
      simp only [Finset.mem_Icc] at hi
      exact hall i (by simp only [t, Finset.mem_Icc]; omega)
    · rw [← hp_m1]
      exact hall (-1) (by simp only [t, Finset.mem_Icc]; omega)
    · rw [← hp_zero]
      exact hall 0 (by simp only [t, Finset.mem_Icc]; omega)
  · rintro ⟨h_low, h_sec, h_mid, h_m1, h_zero⟩ j hj
    simp only [t, Finset.mem_Icc] at hj
    have hcases : j = -(N : ℤ) - 3 ∨ j = -(N : ℤ) - 2 ∨
        (↑N * (-1) - 1 ≤ j ∧ j ≤ -2) ∨ j = -1 ∨ j = 0 := by omega
    rcases hcases with rfl | rfl | hmid_j | rfl | rfl
    · rw [hp_low, h_low]
    · rw [hp_second, h_sec]
    · have hj_mem : j ∈ Finset.Icc (-(N : ℤ) - 1) (-2) := by
        simp only [Finset.mem_Icc]; omega
      rw [hp_mid j hj_mem, h_mid j hj_mem]
    · rw [hp_m1, h_m1]
    · rw [hp_zero, h_zero]

/-! ### 3. Odd-Flow Selection Theorem for Negative KdV (lines 312–315) -/

/-- **Odd-flow selection theorem for the negative KdV hierarchy** (Section 3, eq. (26), lines
312–315): over a torsion-free ring (`NoZeroDivisors R`,
`NeZero (2 : R)`), for $J \neq 0$ and a non-zero lowest-grade component
$\mathcal{D}^{(-N-2)} \in \mathcal{G}_{-N-2}$, the lowest-grade zero-curvature condition
$\left[A^{(-1)}, \mathcal{D}^{(-N-2)}\right] = 0$ holds if and only if $N$ is odd (`N % 2 = 1`)
and $\mathcal{D}^{(-N-2)}$ is a non-zero scalar multiple of $E_{-\alpha}^{(-(N+1)/2)}$. -/
theorem kdvLowestGrade_eq_zero_iff_odd [NoZeroDivisors R] [NeZero (2 : R)]
    {J : R} (hJ : J ≠ 0) {N : ℕ} {D_low : LoopMat R}
    (hD : D_low ∈ principalGradeSubmodule R (-(N : ℤ) - 2)) (hDne : D_low ≠ 0) :
    ⁅kdvLaxAm1 R J, D_low⁆ = 0 ↔
      N % 2 = 1 ∧ ∃ b : R, b ≠ 0 ∧ D_low = b • eNegGen R (-(((N : ℤ) + 1) / 2)) := by
  rw [kdvLaxAm1_def, lie_smul_eNegGen_zero_eq_zero_iff hJ hD hDne]
  have hparity : (-(N : ℤ) - 2) % 2 ≠ 0 ↔ N % 2 = 1 := by omega
  rw [hparity]
  refine and_congr_right fun hodd ↦ ?_
  have hidx : (-(N : ℤ) - 2 - 1) / 2 + 1 = -(((N : ℤ) + 1) / 2) := by omega
  simp [hidx]

/-- Odd-index parameterization $N = 2m - 1$ of `kdvLowestGrade_eq_zero_iff_odd`: for $m \ge 1$,
$J \neq 0$, and non-zero $\mathcal{D}^{(-(2m-1)-2)} \in \mathcal{G}_{-2m-1}$,
$\left[A^{(-1)}, \mathcal{D}^{(-(2m-1)-2)}\right] = 0$ holds if and only if
$\mathcal{D}^{(-(2m-1)-2)}$ is a non-zero scalar multiple of $E_{-\alpha}^{(-m)}$
(lines 312–315). -/
theorem kdvLowestGrade_oddFlow_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {J : R} (hJ : J ≠ 0) {m : ℕ} (hm : 1 ≤ m) {D_low : LoopMat R}
    (hD : D_low ∈ principalGradeSubmodule R (-((2 * m - 1 : ℕ) : ℤ) - 2)) (hDne : D_low ≠ 0) :
    ⁅kdvLaxAm1 R J, D_low⁆ = 0 ↔
      ∃ b : R, b ≠ 0 ∧ D_low = b • eNegGen R (-(m : ℤ)) := by
  rw [kdvLowestGrade_eq_zero_iff_odd hJ hD hDne]
  have hodd : (2 * m - 1) % 2 = 1 := by omega
  have hidx : -((((2 * m - 1 : ℕ) : ℤ) + 1) / 2) = -(m : ℤ) := by omega
  simp [hodd, hidx]

/-! ### 4. First Negative KdV Flow ($N = 1$, $\tau_{-1}$) (eqs. (31)–(32)) -/

/-- Grade $-1$ component
$\mathcal{D}^{(-1)} = \frac{\eta_{\tau_{-1}}}{2} \left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right)
\in \mathcal{G}_{-1}$ of $A_{\tau_{-1}}^{\mathrm{KdV}}$ (eq. (31)). -/
def kdvNegOneD1 (η_t : ℝ) : LoopMat ℝ :=
  (η_t / 2) • (ePosGen ℝ (-1) + eNegGen ℝ 0)

theorem kdvNegOneD1_def (η_t : ℝ) :
    kdvNegOneD1 η_t = (η_t / 2) • (ePosGen ℝ (-1) + eNegGen ℝ 0) := by rfl

@[simp]
theorem kdvNegOneD1_mem_principalGradeSubmodule (η_t : ℝ) :
    kdvNegOneD1 η_t ∈ principalGradeSubmodule ℝ (-1) := by
  have h1 : (-1 : ℤ) = 2 * (-1) + 1 := by ring
  rw [h1, mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨η_t / 2, η_t / 2, by simp [kdvNegOneD1_def, smul_add]⟩

/-- Grade $-2$ component
$\mathcal{D}^{(-2)} = \frac{\eta_{x,\tau_{-1}}}{4} h^{(-1)} \in \mathcal{G}_{-2}$ of
$A_{\tau_{-1}}^{\mathrm{KdV}}$ (eq. (31)). -/
def kdvNegOneD2 (η_xt : ℝ) : LoopMat ℝ :=
  (η_xt / 4) • hGen ℝ (-1)

theorem kdvNegOneD2_def (η_xt : ℝ) :
    kdvNegOneD2 η_xt = (η_xt / 4) • hGen ℝ (-1) := by rfl

@[simp]
theorem kdvNegOneD2_mem_principalGradeSubmodule (η_xt : ℝ) :
    kdvNegOneD2 η_xt ∈ principalGradeSubmodule ℝ (-2) := by
  have h2 : (-2 : ℤ) = 2 * (-1) := by ring
  rw [h2, mem_principalGradeSubmodule_two_mul_iff]
  exact ⟨η_xt / 4, rfl⟩

/-- Grade $-3$ component
$\mathcal{D}^{(-3)} = \frac{2 \eta_x \eta_{\tau_{-1}} - \eta_{2x,\tau_{-1}}}{4}
E_{-\alpha}^{(-1)} \in \mathcal{G}_{-3}$ of $A_{\tau_{-1}}^{\mathrm{KdV}}$
(eq. (31)). -/
def kdvNegOneD3 (η_x η_t η_2xt : ℝ) : LoopMat ℝ :=
  ((2 * η_x * η_t - η_2xt) / 4) • eNegGen ℝ (-1)

theorem kdvNegOneD3_def (η_x η_t η_2xt : ℝ) :
    kdvNegOneD3 η_x η_t η_2xt = ((2 * η_x * η_t - η_2xt) / 4) • eNegGen ℝ (-1) := by rfl

@[simp]
theorem kdvNegOneD3_mem_principalGradeSubmodule (η_x η_t η_2xt : ℝ) :
    kdvNegOneD3 η_x η_t η_2xt ∈ principalGradeSubmodule ℝ (-3) := by
  have h3 : (-3 : ℤ) = 2 * (-1) - 1 := by ring
  rw [kdvNegOneD3_def, h3]
  exact Submodule.smul_mem _ _ (eNegGen_mem_principalGradeSubmodule (R := ℝ) (-1))

/-- The $N = 1$ temporal Lax operator
$A_{\tau_{-1}}^{\mathrm{KdV}} = \mathcal{D}^{(-1)} + \mathcal{D}^{(-2)} + \mathcal{D}^{(-3)}$
(eq. (31)). -/
def kdvNegOneTemporalLax (η_x η_t η_xt η_2xt : ℝ) : LoopMat ℝ :=
  kdvNegOneD1 η_t + kdvNegOneD2 η_xt + kdvNegOneD3 η_x η_t η_2xt

theorem kdvNegOneTemporalLax_def (η_x η_t η_xt η_2xt : ℝ) :
    kdvNegOneTemporalLax η_x η_t η_xt η_2xt =
      kdvNegOneD1 η_t + kdvNegOneD2 η_xt + kdvNegOneD3 η_x η_t η_2xt := by rfl

/-- Spectral evaluation of $A_{\tau_{-1}}^{\mathrm{KdV}}$ at $\lambda = u \in \mathbb{R}^\times$,
matching the $2 \times 2$ matrix in eq. (31). -/
theorem evalSpectral_kdvNegOneTemporalLax (u : ℝˣ) (η_x η_t η_xt η_2xt : ℝ) :
    evalSpectral u (kdvNegOneTemporalLax η_x η_t η_xt η_2xt) =
      matrixTwo
        (η_xt / (4 * (u : ℝ)))
        (η_t / (2 * (u : ℝ)))
        ((2 * η_x * η_t - η_2xt) / (4 * (u : ℝ)) + η_t / 2)
        (-(η_xt / (4 * (u : ℝ)))) := by
  have hu1 : ((u ^ (-1 : ℤ) : ℝˣ) : ℝ) = (u : ℝ)⁻¹ := by simp
  rw [kdvNegOneTemporalLax_def, kdvNegOneD1_def, kdvNegOneD2_def, kdvNegOneD3_def]
  simp only [evalSpectral_add, evalSpectral_smul, evalSpectral_ePosGen, evalSpectral_eNegGen,
    evalSpectral_hGen, hu1, zpow_zero, Units.val_one, matrixTwo_add, matrixTwo_smul,
    matrixTwo_inj, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The $N = 1$ negative KdV equation of motion
$4 \eta_x \eta_{x,\tau_{-1}} + 2 \eta_{2x} \eta_{\tau_{-1}} - \eta_{3x,\tau_{-1}} = 0$
(eq. (32)). -/
def KdVNegOneEq (η_x η_2x η_t η_xt η_3xt : ℝ) : Prop :=
  4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt = 0

theorem kdvNegOneEq_def (η_x η_2x η_t η_xt η_3xt : ℝ) :
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt =
      (4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt = 0) := by rfl

@[simp]
theorem kdvNegOneEq_iff {η_x η_2x η_t η_xt η_3xt : ℝ} :
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt ↔
      4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt = 0 := Iff.rfl

/-- Grade $0$ of the $N = 1$ zero-curvature system vanishes identically:
$\left[E^{(1)}, \mathcal{D}^{(-1)}\right] = 0$. -/
@[simp]
theorem kdvNegOne_grade_zero (η_t : ℝ) :
    ⁅eOne ℝ, kdvNegOneD1 η_t⁆ = 0 := by
  have h : kdvNegOneD1 η_t = (η_t / 2) • eOddKernelGen ℝ (-1) := by
    simp [kdvNegOneD1_def, eOddKernelGen_def]
  rw [h, lie_smul, lie_eOne_eOddKernelGen, smul_zero]

/-- Grade $-1$ of the $N = 1$ zero-curvature system vanishes identically:
$\partial_x \mathcal{D}^{(-1)} + \left[E^{(1)}, \mathcal{D}^{(-2)}\right] -
\partial_{\tau_{-1}} A^{(-1)} = 0$. -/
@[simp]
theorem kdvNegOne_grade_neg_one (η_xt : ℝ) :
    kdvNegOneD1 η_xt + ⁅eOne ℝ, kdvNegOneD2 η_xt⁆ - η_xt • eNegGen ℝ 0 = 0 := by
  rw [kdvNegOneD1_def, kdvNegOneD2_def, lie_eOne_evenGrade, eOddComplGen_def]
  have h0 : (-1 : ℤ) + 1 = 0 := by ring
  rw [h0, smul_sub, neg_sub]
  have h1 :
      (η_xt / 2) • (ePosGen ℝ (-1) + eNegGen ℝ 0) +
        ((2 * (η_xt / 4)) • eNegGen ℝ 0 - (2 * (η_xt / 4)) • ePosGen ℝ (-1)) -
        η_xt • eNegGen ℝ 0 =
      (η_xt / 2 - 2 * (η_xt / 4)) • ePosGen ℝ (-1) +
        (η_xt / 2 + 2 * (η_xt / 4) - η_xt) • eNegGen ℝ 0 := by
    simp only [smul_add, sub_smul, add_smul]
    abel
  rw [h1, smul_ePosGen_add_smul_eNegGen_eq_zero_iff]
  exact ⟨by ring, by ring⟩

/-- Grade $-2$ of the $N = 1$ zero-curvature system vanishes identically:
$\partial_x \mathcal{D}^{(-2)} + \left[E^{(1)}, \mathcal{D}^{(-3)}\right] +
\left[A^{(-1)}, \mathcal{D}^{(-1)}\right] = 0$. -/
@[simp]
theorem kdvNegOne_grade_neg_two (η_x η_t η_2xt : ℝ) :
    kdvNegOneD2 η_2xt + ⁅eOne ℝ, kdvNegOneD3 η_x η_t η_2xt⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD1 η_t⁆ = 0 := by
  rw [kdvNegOneD2_def, kdvNegOneD3_def, kdvLaxAm1_def, kdvNegOneD1_def, eOne_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_ePosGen_eNegGen, lie_eNegGen_eNegGen,
    lie_eNegGen_ePosGen, zero_add, add_zero, smul_zero, smul_neg, ← neg_smul, smul_smul]
  rw [← add_smul, ← add_smul, smul_hGen_eq_zero_iff]
  ring

/-- Grade $-3$ of the $N = 1$ zero-curvature system equals
$\frac{4 \eta_x \eta_{x,\tau_{-1}} + 2 \eta_{2x} \eta_{\tau_{-1}} - \eta_{3x,\tau_{-1}}}{4}
E_{-\alpha}^{(-1)}$ and therefore vanishes if and only if `KdVNegOneEq` holds
(eq. (32)). -/
theorem kdvNegOne_grade_neg_three_eq (η_x η_2x η_t η_xt η_3xt : ℝ) :
    ((2 * η_2x * η_t + 2 * η_x * η_xt - η_3xt) / 4) • eNegGen ℝ (-1) +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD2 η_xt⁆ =
      ((4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt) / 4) • eNegGen ℝ (-1) := by
  rw [kdvLaxAm1_def, kdvNegOneD2_def]
  simp only [smul_lie, lie_smul, lie_eNegGen_hGen, add_zero, smul_smul]
  rw [← add_smul]
  congr 1
  ring

theorem kdvNegOne_grade_neg_three_eq_zero_iff (η_x η_2x η_t η_xt η_3xt : ℝ) :
    ((2 * η_2x * η_t + 2 * η_x * η_xt - η_3xt) / 4) • eNegGen ℝ (-1) +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD2 η_xt⁆ = 0 ↔
      KdVNegOneEq η_x η_2x η_t η_xt η_3xt := by
  rw [kdvNegOne_grade_neg_three_eq, smul_eNegGen_eq_zero_iff, kdvNegOneEq_iff]
  constructor <;> intro h <;> linarith

/-- Grade $-4$ of the $N = 1$ zero-curvature system vanishes identically:
$\left[A^{(-1)}, \mathcal{D}^{(-3)}\right] = 0$. -/
@[simp]
theorem kdvNegOne_grade_neg_four (η_x η_t η_2xt : ℝ) :
    ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD3 η_x η_t η_2xt⁆ = 0 := by
  rw [kdvLaxAm1_def, kdvNegOneD3_def, smul_lie, lie_smul, lie_eNegGen_eNegGen,
    smul_zero, smul_zero]

/-- Full loop-algebra zero-curvature equivalence for the $N = 1$ negative KdV flow
(eqs. (31)–(32)). -/
theorem kdvNegOne_zeroCurvature_iff (η_x η_2x η_t η_xt η_2xt η_3xt : ℝ) :
    (kdvNegOneD1 η_xt + kdvNegOneD2 η_2xt +
        ((2 * η_2x * η_t + 2 * η_x * η_xt - η_3xt) / 4) • eNegGen ℝ (-1)) -
      η_xt • eNegGen ℝ 0 +
      ⁅kdvSpatialLax ℝ η_x, kdvNegOneTemporalLax η_x η_t η_xt η_2xt⁆ = 0 ↔
      KdVNegOneEq η_x η_2x η_t η_xt η_3xt := by
  have h1 :
      (kdvNegOneD1 η_xt + kdvNegOneD2 η_2xt +
          ((2 * η_2x * η_t + 2 * η_x * η_xt - η_3xt) / 4) • eNegGen ℝ (-1)) -
        η_xt • eNegGen ℝ 0 +
        ⁅kdvSpatialLax ℝ η_x, kdvNegOneTemporalLax η_x η_t η_xt η_2xt⁆ =
      (kdvNegOneD1 η_xt + ⁅eOne ℝ, kdvNegOneD2 η_xt⁆ - η_xt • eNegGen ℝ 0) +
        (kdvNegOneD2 η_2xt + ⁅eOne ℝ, kdvNegOneD3 η_x η_t η_2xt⁆ +
          ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD1 η_t⁆) +
        (((2 * η_2x * η_t + 2 * η_x * η_xt - η_3xt) / 4) • eNegGen ℝ (-1) +
          ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD2 η_xt⁆) +
        ⁅eOne ℝ, kdvNegOneD1 η_t⁆ +
        ⁅kdvLaxAm1 ℝ η_x, kdvNegOneD3 η_x η_t η_2xt⁆ := by
    rw [kdvSpatialLax_def, kdvNegOneTemporalLax_def]
    simp only [add_lie, lie_add]
    abel
  rw [h1, kdvNegOne_grade_neg_one, kdvNegOne_grade_neg_two, kdvNegOne_grade_zero,
    kdvNegOne_grade_neg_four, zero_add, zero_add, add_zero, add_zero,
    kdvNegOne_grade_neg_three_eq_zero_iff]

/-- Pointwise $2 \times 2$ spectral `Matrix.IsZeroCurvatureAt` characterization of the $N = 1$
negative KdV flow (eqs. (24), (31), (32)): under the paper's zero-curvature sign convention
$\left[\partial_x + A_x, \partial_t + A_t\right] = 0$, the pair $(-A_x, -A_t)$ (equivalently
$(A_t, A_x)$ with roles of $(x, t)$ transposed) satisfies `Matrix.IsZeroCurvatureAt` at $(x, t)$
if and only if `KdVNegOneEq` holds. -/
theorem isZeroCurvatureAt_evalSpectral_kdvNegOne_iff (u : ℝˣ)
    {η_x η_t η_xt η_2xt : ℝ → ℝ → ℝ} {x t η_2x η_3xt : ℝ}
    (hη_xt : HasDerivAt (fun s ↦ η_x x s) (η_xt x t) t)
    (hη_2x : HasDerivAt (fun y ↦ η_x y t) η_2x x)
    (hη_tx : HasDerivAt (fun y ↦ η_t y t) (η_xt x t) x)
    (hη_2xt : HasDerivAt (fun y ↦ η_xt y t) (η_2xt x t) x)
    (hη_3xt : HasDerivAt (fun y ↦ η_2xt y t) η_3xt x) :
    Matrix.IsZeroCurvatureAt
      (fun y s ↦ -evalSpectral u (kdvSpatialLax ℝ (η_x y s)))
      (fun y s ↦ -evalSpectral u
        (kdvNegOneTemporalLax (η_x y s) (η_t y s) (η_xt y s) (η_2xt y s))) x t ↔
      KdVNegOneEq (η_x x t) η_2x (η_t x t) (η_xt x t) η_3xt := by
  have hu : (u : ℝ) ≠ 0 := Units.ne_zero u
  have hM : HasEntryDerivAt
      (fun s ↦ -evalSpectral u (kdvSpatialLax ℝ (η_x x s)))
      (matrixTwo 0 0 (-η_xt x t) 0) t := by
    simp only [evalSpectral_kdvSpatialLax, matrixTwo_neg]
    rw [hasEntryDerivAt_matrixTwo_iff]
    refine ⟨hasDerivAt_const t (-0), hasDerivAt_const t (-1), ?_, hasDerivAt_const t (-0)⟩
    have hadd := (hasDerivAt_const t (u : ℝ)).add hη_xt
    rw [zero_add] at hadd
    exact hadd.neg
  have hN : HasEntryDerivAt
      (fun y ↦ -evalSpectral u
        (kdvNegOneTemporalLax (η_x y t) (η_t y t) (η_xt y t) (η_2xt y t)))
      (matrixTwo
        (-(η_2xt x t / (4 * (u : ℝ))))
        (-(η_xt x t / (2 * (u : ℝ))))
        (-((2 * η_2x * η_t x t + 2 * η_x x t * η_xt x t - η_3xt) / (4 * (u : ℝ)) +
          η_xt x t / 2))
        (-(-(η_2xt x t / (4 * (u : ℝ)))))) x := by
    simp only [evalSpectral_kdvNegOneTemporalLax, matrixTwo_neg]
    rw [hasEntryDerivAt_matrixTwo_iff]
    refine ⟨(hη_2xt.div_const (4 * (u : ℝ))).neg, (hη_tx.div_const (2 * (u : ℝ))).neg, ?_,
      (hη_2xt.div_const (4 * (u : ℝ))).neg.neg⟩
    have h2x : HasDerivAt (fun y ↦ 2 * η_x y t) (2 * η_2x) x := by
      simpa using hη_2x.const_mul 2
    have hmul : HasDerivAt (fun y ↦ 2 * η_x y t * η_t y t)
        (2 * η_2x * η_t x t + 2 * η_x x t * η_xt x t) x :=
      h2x.mul hη_tx
    exact (((hmul.sub hη_3xt).div_const (4 * (u : ℝ))).add (hη_tx.div_const 2)).neg
  rw [isZeroCurvatureAt_iff]
  have hdiffM : ∀ i j, DifferentiableAt ℝ
      (fun s ↦ (-evalSpectral u (kdvSpatialLax ℝ (η_x x s))) i j) t :=
    fun i j ↦ (hM.apply i j).differentiableAt
  have hdiffN : ∀ i j, DifferentiableAt ℝ
      (fun y ↦ (-evalSpectral u
        (kdvNegOneTemporalLax (η_x y t) (η_t y t) (η_xt y t) (η_2xt y t))) i j) x :=
    fun i j ↦ (hN.apply i j).differentiableAt
  rw [hM.entrywiseDeriv_eq, hN.entrywiseDeriv_eq, evalSpectral_kdvSpatialLax,
    evalSpectral_kdvNegOneTemporalLax, matrixTwo_neg, matrixTwo_neg,
    adCommutator_matrixTwo, matrixTwo_add, matrixTwo_inj, kdvNegOneEq_iff]
  simp only [hdiffM, hdiffN, implies_true, true_and]
  have h00 :
      0 + (-1 * -((2 * η_x x t * η_t x t - η_2xt x t) / (4 * (u : ℝ)) + η_t x t / 2) -
          -((u : ℝ) + η_x x t) * -(η_t x t / (2 * (u : ℝ)))) =
        -(η_2xt x t / (4 * (u : ℝ))) := by
    field_simp [hu]
    ring
  have h01 :
      0 + ((-0 - -0) * -(η_t x t / (2 * (u : ℝ))) -
          -1 * (-(η_xt x t / (4 * (u : ℝ))) - -(-(η_xt x t / (4 * (u : ℝ)))))) =
        -(η_xt x t / (2 * (u : ℝ))) := by
    ring
  have h11 :
      0 + (-((u : ℝ) + η_x x t) * -(η_t x t / (2 * (u : ℝ))) -
          -1 * -((2 * η_x x t * η_t x t - η_2xt x t) / (4 * (u : ℝ)) + η_t x t / 2)) =
        -(-(η_2xt x t / (4 * (u : ℝ)))) := by
    field_simp [hu]
    ring
  have h10_sub :
      (-η_xt x t +
          (-((u : ℝ) + η_x x t) *
              (-(η_xt x t / (4 * (u : ℝ))) - -(-(η_xt x t / (4 * (u : ℝ))))) -
            (-0 - -0) *
              -((2 * η_x x t * η_t x t - η_2xt x t) / (4 * (u : ℝ)) + η_t x t / 2))) -
        (-((2 * η_2x * η_t x t + 2 * η_x x t * η_xt x t - η_3xt) / (4 * (u : ℝ)) +
          η_xt x t / 2)) =
        (4 * η_x x t * η_xt x t + 2 * η_2x * η_t x t - η_3xt) / (4 * (u : ℝ)) := by
    field_simp [hu]
    ring
  constructor
  · rintro ⟨_, _, h10, _⟩
    have hkey : (4 * η_x x t * η_xt x t + 2 * η_2x * η_t x t - η_3xt) / (4 * (u : ℝ)) = 0 := by
      rw [← h10_sub, sub_eq_zero]
      exact h10
    exact (div_eq_zero_iff.mp hkey).resolve_right (mul_ne_zero (by norm_num) hu)
  · intro heq
    refine ⟨h00, h01, ?_, h11⟩
    rw [← sub_eq_zero, h10_sub, heq, zero_div]

/-! ### 5. Second Negative KdV Flow ($N = 3$, $\tau_{-3}$) and Erratum 2 (eqs. (33)–(35)) -/

/-- The spatial derivative
$\mathcal{B}_x = 4 \eta_x \eta_{x,\tau_{-3}} + 2 \eta_{2x} \eta_{\tau_{-3}} -
\eta_{3x,\tau_{-3}}$ of the non-local auxiliary quantity $\mathcal{B}$ in eq. (34). -/
def kdvNegThreeBDeriv (η_x η_2x η_t η_xt η_3xt : ℝ) : ℝ :=
  4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt

theorem kdvNegThreeBDeriv_def (η_x η_2x η_t η_xt η_3xt : ℝ) :
    kdvNegThreeBDeriv η_x η_2x η_t η_xt η_3xt =
      4 * η_x * η_xt + 2 * η_2x * η_t - η_3xt := by rfl

/-- Grade $-1$ component
$\mathcal{D}^{(-1)} = \frac{\eta_{\tau_{-3}}}{2} \left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right)
\in \mathcal{G}_{-1}$ of $A_{\tau_{-3}}^{\mathrm{KdV}}$ (eq. (33)). -/
def kdvNegThreeD1 (η_t : ℝ) : LoopMat ℝ :=
  (η_t / 2) • (ePosGen ℝ (-1) + eNegGen ℝ 0)

theorem kdvNegThreeD1_def (η_t : ℝ) :
    kdvNegThreeD1 η_t = (η_t / 2) • (ePosGen ℝ (-1) + eNegGen ℝ 0) := by rfl

@[simp]
theorem kdvNegThreeD1_mem_principalGradeSubmodule (η_t : ℝ) :
    kdvNegThreeD1 η_t ∈ principalGradeSubmodule ℝ (-1) :=
  kdvNegOneD1_mem_principalGradeSubmodule η_t

/-- Grade $-2$ component
$\mathcal{D}^{(-2)} = \frac{\eta_{x,\tau_{-3}}}{4} h^{(-1)} \in \mathcal{G}_{-2}$ of
$A_{\tau_{-3}}^{\mathrm{KdV}}$ (eq. (33)). -/
def kdvNegThreeD2 (η_xt : ℝ) : LoopMat ℝ :=
  (η_xt / 4) • hGen ℝ (-1)

theorem kdvNegThreeD2_def (η_xt : ℝ) :
    kdvNegThreeD2 η_xt = (η_xt / 4) • hGen ℝ (-1) := by rfl

@[simp]
theorem kdvNegThreeD2_mem_principalGradeSubmodule (η_xt : ℝ) :
    kdvNegThreeD2 η_xt ∈ principalGradeSubmodule ℝ (-2) :=
  kdvNegOneD2_mem_principalGradeSubmodule η_xt

/-- Repaired grade $-3$ component
$\mathcal{D}^{(-3)} = -\frac{\mathcal{B}}{8} \left(E_\alpha^{(-2)} + E_{-\alpha}^{(-1)}\right) +
\frac{2 \eta_{\tau_{-3}} \eta_x - \eta_{2x,\tau_{-3}}}{4} E_{-\alpha}^{(-1)} \in \mathcal{G}_{-3}$
of $A_{\tau_{-3}}^{\mathrm{KdV}}$ (eq. (33), Erratum 2). -/
def kdvNegThreeD3 (η_x η_t η_2xt B : ℝ) : LoopMat ℝ :=
  -(B / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
    ((2 * η_t * η_x - η_2xt) / 4) • eNegGen ℝ (-1)

theorem kdvNegThreeD3_def (η_x η_t η_2xt B : ℝ) :
    kdvNegThreeD3 η_x η_t η_2xt B =
      -(B / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
        ((2 * η_t * η_x - η_2xt) / 4) • eNegGen ℝ (-1) := by rfl

@[simp]
theorem kdvNegThreeD3_mem_principalGradeSubmodule (η_x η_t η_2xt B : ℝ) :
    kdvNegThreeD3 η_x η_t η_2xt B ∈ principalGradeSubmodule ℝ (-3) := by
  have h3 : (-3 : ℤ) = 2 * (-2) + 1 := by ring
  rw [h3, mem_principalGradeSubmodule_two_mul_add_one_iff]
  refine ⟨-(B / 8), -(B / 8) + (2 * η_t * η_x - η_2xt) / 4, ?_⟩
  have hidx : (-2 : ℤ) + 1 = -1 := by ring
  rw [hidx, kdvNegThreeD3_def, smul_add, add_smul, add_assoc]

/-- Grade $-4$ component
$\mathcal{D}^{(-4)} = -\frac{\mathcal{B}_x}{16} h^{(-2)} \in \mathcal{G}_{-4}$ of
$A_{\tau_{-3}}^{\mathrm{KdV}}$ (eq. (33)). -/
def kdvNegThreeD4 (B_x : ℝ) : LoopMat ℝ :=
  -(B_x / 16) • hGen ℝ (-2)

theorem kdvNegThreeD4_def (B_x : ℝ) :
    kdvNegThreeD4 B_x = -(B_x / 16) • hGen ℝ (-2) := by rfl

@[simp]
theorem kdvNegThreeD4_mem_principalGradeSubmodule (B_x : ℝ) :
    kdvNegThreeD4 B_x ∈ principalGradeSubmodule ℝ (-4) := by
  have h4 : (-4 : ℤ) = 2 * (-2) := by ring
  rw [h4, mem_principalGradeSubmodule_two_mul_iff]
  exact ⟨-(B_x / 16), rfl⟩

/-- Repaired grade $-5$ component
$\mathcal{D}^{(-5)} = \frac{\mathcal{B}_{2x} - 2 \eta_x \mathcal{B}}{16} E_{-\alpha}^{(-2)}
\in \mathcal{G}_{-5}$ of $A_{\tau_{-3}}^{\mathrm{KdV}}$ (eq. (33), Erratum 2). -/
def kdvNegThreeD5 (η_x B B_2x : ℝ) : LoopMat ℝ :=
  ((B_2x - 2 * η_x * B) / 16) • eNegGen ℝ (-2)

theorem kdvNegThreeD5_def (η_x B B_2x : ℝ) :
    kdvNegThreeD5 η_x B B_2x = ((B_2x - 2 * η_x * B) / 16) • eNegGen ℝ (-2) := by rfl

@[simp]
theorem kdvNegThreeD5_mem_principalGradeSubmodule (η_x B B_2x : ℝ) :
    kdvNegThreeD5 η_x B B_2x ∈ principalGradeSubmodule ℝ (-5) := by
  have h5 : (-5 : ℤ) = 2 * (-2) - 1 := by ring
  rw [kdvNegThreeD5_def, h5]
  exact Submodule.smul_mem _ _ (eNegGen_mem_principalGradeSubmodule (R := ℝ) (-2))

/-- The repaired $N = 3$ temporal Lax operator
$A_{\tau_{-3}}^{\mathrm{KdV}} = \mathcal{D}^{(-1)} + \mathcal{D}^{(-2)} + \mathcal{D}^{(-3)} +
\mathcal{D}^{(-4)} + \mathcal{D}^{(-5)}$ (eq. (33), Erratum 2). -/
def kdvNegThreeTemporalLax (η_x η_t η_xt η_2xt B B_x B_2x : ℝ) : LoopMat ℝ :=
  kdvNegThreeD1 η_t + kdvNegThreeD2 η_xt + kdvNegThreeD3 η_x η_t η_2xt B +
    kdvNegThreeD4 B_x + kdvNegThreeD5 η_x B B_2x

theorem kdvNegThreeTemporalLax_def (η_x η_t η_xt η_2xt B B_x B_2x : ℝ) :
    kdvNegThreeTemporalLax η_x η_t η_xt η_2xt B B_x B_2x =
      kdvNegThreeD1 η_t + kdvNegThreeD2 η_xt + kdvNegThreeD3 η_x η_t η_2xt B +
        kdvNegThreeD4 B_x + kdvNegThreeD5 η_x B B_2x := by rfl

/-- Spectral evaluation of $A_{\tau_{-3}}^{\mathrm{KdV}}$ at $\lambda = u \in \mathbb{R}^\times$
(eq. (33)). -/
theorem evalSpectral_kdvNegThreeTemporalLax (u : ℝˣ)
    (η_x η_t η_xt η_2xt B B_x B_2x : ℝ) :
    evalSpectral u (kdvNegThreeTemporalLax η_x η_t η_xt η_2xt B B_x B_2x) =
      matrixTwo
        (η_xt / (4 * (u : ℝ)) - B_x / (16 * (u : ℝ) ^ 2))
        (η_t / (2 * (u : ℝ)) - B / (8 * (u : ℝ) ^ 2))
        (η_t / 2 + (2 * η_t * η_x - η_2xt) / (4 * (u : ℝ)) - B / (8 * (u : ℝ)) +
          (B_2x - 2 * η_x * B) / (16 * (u : ℝ) ^ 2))
        (-(η_xt / (4 * (u : ℝ))) + B_x / (16 * (u : ℝ) ^ 2)) := by
  have hu1 : ((u ^ (-1 : ℤ) : ℝˣ) : ℝ) = (u : ℝ)⁻¹ := by simp
  have hu2 : ((u ^ (-2 : ℤ) : ℝˣ) : ℝ) = ((u : ℝ) ^ 2)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, _root_.zpow_neg, zpow_two, ← sq]
  rw [kdvNegThreeTemporalLax_def, kdvNegThreeD1_def, kdvNegThreeD2_def, kdvNegThreeD3_def,
    kdvNegThreeD4_def, kdvNegThreeD5_def]
  simp only [evalSpectral_add, evalSpectral_smul, evalSpectral_ePosGen,
    evalSpectral_eNegGen, evalSpectral_hGen, hu1, hu2, zpow_zero, Units.val_one,
    matrixTwo_add, matrixTwo_smul, matrixTwo_inj, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The repaired $N = 3$ negative KdV equation of motion (eq. (35),
Erratum 2):
$-\frac{1}{2} \eta_{5x,\tau_{-3}} + 4 \eta_x (-2 \eta_{x,\tau_{-3}} \eta_x +
\eta_{3x,\tau_{-3}} - \eta_{2x} \eta_{\tau_{-3}}) + 5 \eta_{2x} \eta_{2x,\tau_{-3}} +
4 \eta_{x,\tau_{-3}} \eta_{3x} + \eta_{4x} \eta_{\tau_{-3}} - \eta_{2x} \mathcal{B} = 0$. -/
def KdVNegThreeEq (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B : ℝ) : Prop :=
  -(1 / 2) * η_5xt + 4 * η_x * (-2 * η_xt * η_x + η_3xt - η_2x * η_t) +
    5 * η_2x * η_2xt + 4 * η_xt * η_3x + η_4x * η_t - η_2x * B = 0

theorem kdvNegThreeEq_def (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B : ℝ) :
    KdVNegThreeEq η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B =
      (-(1 / 2) * η_5xt + 4 * η_x * (-2 * η_xt * η_x + η_3xt - η_2x * η_t) +
        5 * η_2x * η_2xt + 4 * η_xt * η_3x + η_4x * η_t - η_2x * B = 0) := by rfl

@[simp]
theorem kdvNegThreeEq_iff {η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B : ℝ} :
    KdVNegThreeEq η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B ↔
      -(1 / 2) * η_5xt + 4 * η_x * (-2 * η_xt * η_x + η_3xt - η_2x * η_t) +
        5 * η_2x * η_2xt + 4 * η_xt * η_3x + η_4x * η_t - η_2x * B = 0 := Iff.rfl

/-- Compact form $\frac{1}{2} \mathcal{B}_{3x} - 2 \eta_x \mathcal{B}_x - \eta_{2x} \mathcal{B} = 0$
of the $N = 3$ negative KdV equation of motion `KdVNegThreeEq` under eq. (34). -/
theorem kdvNegThreeEq_iff_bDeriv
    (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B B_x B_3x : ℝ)
    (hBx : B_x = kdvNegThreeBDeriv η_x η_2x η_t η_xt η_3xt)
    (hB3x : B_3x = 8 * η_3x * η_xt + 10 * η_2x * η_2xt + 4 * η_x * η_3xt +
      2 * η_4x * η_t - η_5xt) :
    KdVNegThreeEq η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B ↔
      (1 / 2 : ℝ) * B_3x - 2 * η_x * B_x - η_2x * B = 0 := by
  rw [kdvNegThreeEq_iff, hBx, kdvNegThreeBDeriv_def, hB3x]
  constructor <;> intro h <;> linarith

/-- Grade $0$ of the $N = 3$ zero-curvature system vanishes identically. -/
@[simp]
theorem kdvNegThree_grade_zero (η_t : ℝ) :
    ⁅eOne ℝ, kdvNegThreeD1 η_t⁆ = 0 :=
  kdvNegOne_grade_zero η_t

/-- Grade $-1$ of the $N = 3$ zero-curvature system vanishes identically. -/
@[simp]
theorem kdvNegThree_grade_neg_one (η_xt : ℝ) :
    kdvNegThreeD1 η_xt + ⁅eOne ℝ, kdvNegThreeD2 η_xt⁆ - η_xt • eNegGen ℝ 0 = 0 :=
  kdvNegOne_grade_neg_one η_xt

/-- Grade $-2$ of the repaired $N = 3$ zero-curvature system vanishes identically. -/
@[simp]
theorem kdvNegThree_grade_neg_two (η_x η_t η_2xt B : ℝ) :
    kdvNegThreeD2 η_2xt + ⁅eOne ℝ, kdvNegThreeD3 η_x η_t η_2xt B⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD1 η_t⁆ = 0 := by
  have hD3 : kdvNegThreeD3 η_x η_t η_2xt B =
      -(B / 8) • eOddKernelGen ℝ (-2) + kdvNegOneD3 η_x η_t η_2xt := by
    rw [kdvNegThreeD3_def, eOddKernelGen_def, kdvNegOneD3_def]
    ring_nf
  rw [hD3, lie_add, lie_smul, lie_eOne_eOddKernelGen, smul_zero, zero_add]
  exact kdvNegOne_grade_neg_two η_x η_t η_2xt

/-- Grade $-3$ of the repaired $N = 3$ zero-curvature system vanishes whenever
$\mathcal{B}_x = 4 \eta_x \eta_{x,\tau_{-3}} + 2 \eta_{2x} \eta_{\tau_{-3}} -
\eta_{3x,\tau_{-3}}$ (eq. (34)). -/
theorem kdvNegThree_grade_neg_three (η_x η_2x η_t η_xt η_3xt B_x : ℝ)
    (hBx : B_x = kdvNegThreeBDeriv η_x η_2x η_t η_xt η_3xt) :
    (-(B_x / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
        ((2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4) • eNegGen ℝ (-1)) +
      ⁅eOne ℝ, kdvNegThreeD4 B_x⁆ + ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD2 η_xt⁆ = 0 := by
  rw [kdvNegThreeD4_def, lie_eOne_evenGrade, eOddComplGen_def, kdvLaxAm1_def, kdvNegThreeD2_def,
    smul_lie, lie_smul, lie_eNegGen_hGen]
  have hidx1 : (-2 : ℤ) + 1 = -1 := by ring
  have hidx2 : (-1 : ℤ) + 0 = -1 := by ring
  rw [hidx1, hidx2]
  have hcomb :
      (-(B_x / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
          ((2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4) • eNegGen ℝ (-1)) +
        -((2 * -(B_x / 16)) • (ePosGen ℝ (-2) - eNegGen ℝ (-1))) +
        η_x • ((η_xt / 4) • (2 : ℝ) • eNegGen ℝ (-1)) =
      (-(B_x / 8) - 2 * -(B_x / 16)) • ePosGen ℝ (-2) +
        (-(B_x / 8) + (2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4 +
          2 * -(B_x / 16) + η_x * ((η_xt / 4) * 2)) • eNegGen ℝ (-1) := by
    simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul, neg_sub]
    abel
  rw [hcomb, smul_ePosGen_add_smul_eNegGen_eq_zero_iff, hBx, kdvNegThreeBDeriv_def]
  exact ⟨by ring, by ring⟩

/-- Grade $-4$ of the repaired $N = 3$ zero-curvature system vanishes identically. -/
@[simp]
theorem kdvNegThree_grade_neg_four (η_x η_t η_2xt B B_2x : ℝ) :
    kdvNegThreeD4 B_2x + ⁅eOne ℝ, kdvNegThreeD5 η_x B B_2x⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD3 η_x η_t η_2xt B⁆ = 0 := by
  rw [kdvNegThreeD4_def, kdvNegThreeD5_def, kdvLaxAm1_def, kdvNegThreeD3_def, eOne_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_ePosGen_eNegGen,
    lie_eNegGen_eNegGen, lie_eNegGen_ePosGen, zero_add, add_zero, smul_zero, smul_neg,
    smul_smul, ← neg_smul]
  rw [← add_smul, ← add_smul, smul_hGen_eq_zero_iff]
  ring

/-- Grade $-5$ of the repaired $N = 3$ zero-curvature system equals
$\frac{1}{8} \left(\frac{1}{2} \mathcal{B}_{3x} - 2 \eta_x \mathcal{B}_x -
\eta_{2x} \mathcal{B}\right) E_{-\alpha}^{(-2)}$. -/
theorem kdvNegThree_grade_neg_five_eq (η_x η_2x B B_x B_3x : ℝ) :
    ((B_3x - 2 * η_2x * B - 2 * η_x * B_x) / 16) • eNegGen ℝ (-2) +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD4 B_x⁆ =
      (((1 / 2 : ℝ) * B_3x - 2 * η_x * B_x - η_2x * B) / 8) • eNegGen ℝ (-2) := by
  rw [kdvLaxAm1_def, kdvNegThreeD4_def]
  simp only [smul_lie, lie_smul, lie_eNegGen_hGen, add_zero, smul_smul]
  rw [← add_smul]
  congr 1
  ring

/-- Grade $-6$ of the repaired $N = 3$ zero-curvature system vanishes identically. -/
@[simp]
theorem kdvNegThree_grade_neg_six (η_x B B_2x : ℝ) :
    ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD5 η_x B B_2x⁆ = 0 := by
  rw [kdvLaxAm1_def, kdvNegThreeD5_def, smul_lie, lie_smul, lie_eNegGen_eNegGen,
    smul_zero, smul_zero]

/-- Full loop-algebra zero-curvature equivalence for the repaired $N = 3$ negative KdV flow
(eqs. (33)–(35)). -/
theorem kdvNegThree_zeroCurvature_iff
    (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B B_x B_2x B_3x : ℝ)
    (hBx : B_x = kdvNegThreeBDeriv η_x η_2x η_t η_xt η_3xt)
    (hB3x : B_3x = 8 * η_3x * η_xt + 10 * η_2x * η_2xt + 4 * η_x * η_3xt +
      2 * η_4x * η_t - η_5xt) :
    (kdvNegThreeD1 η_xt + kdvNegThreeD2 η_2xt +
        (-(B_x / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
          ((2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4) • eNegGen ℝ (-1)) +
        kdvNegThreeD4 B_2x +
        ((B_3x - 2 * η_2x * B - 2 * η_x * B_x) / 16) • eNegGen ℝ (-2)) -
      η_xt • eNegGen ℝ 0 +
      ⁅kdvSpatialLax ℝ η_x, kdvNegThreeTemporalLax η_x η_t η_xt η_2xt B B_x B_2x⁆ = 0 ↔
      KdVNegThreeEq η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B := by
  have hdecomp :
      (kdvNegThreeD1 η_xt + kdvNegThreeD2 η_2xt +
          (-(B_x / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
            ((2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4) • eNegGen ℝ (-1)) +
          kdvNegThreeD4 B_2x +
          ((B_3x - 2 * η_2x * B - 2 * η_x * B_x) / 16) • eNegGen ℝ (-2)) -
        η_xt • eNegGen ℝ 0 +
        ⁅kdvSpatialLax ℝ η_x, kdvNegThreeTemporalLax η_x η_t η_xt η_2xt B B_x B_2x⁆ =
      (kdvNegThreeD1 η_xt + ⁅eOne ℝ, kdvNegThreeD2 η_xt⁆ - η_xt • eNegGen ℝ 0) +
        (kdvNegThreeD2 η_2xt + ⁅eOne ℝ, kdvNegThreeD3 η_x η_t η_2xt B⁆ +
          ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD1 η_t⁆) +
        ((-(B_x / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
            ((2 * η_xt * η_x + 2 * η_t * η_2x - η_3xt) / 4) • eNegGen ℝ (-1)) +
          ⁅eOne ℝ, kdvNegThreeD4 B_x⁆ + ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD2 η_xt⁆) +
        (kdvNegThreeD4 B_2x + ⁅eOne ℝ, kdvNegThreeD5 η_x B B_2x⁆ +
          ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD3 η_x η_t η_2xt B⁆) +
        (((B_3x - 2 * η_2x * B - 2 * η_x * B_x) / 16) • eNegGen ℝ (-2) +
          ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD4 B_x⁆) +
        ⁅eOne ℝ, kdvNegThreeD1 η_t⁆ +
        ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD5 η_x B B_2x⁆ := by
    rw [kdvSpatialLax_def, kdvNegThreeTemporalLax_def]
    simp only [add_lie, lie_add]
    abel
  rw [hdecomp, kdvNegThree_grade_neg_one, kdvNegThree_grade_neg_two,
    kdvNegThree_grade_neg_three η_x η_2x η_t η_xt η_3xt B_x hBx,
    kdvNegThree_grade_neg_four, kdvNegThree_grade_zero, kdvNegThree_grade_neg_six,
    zero_add, zero_add, zero_add, zero_add, add_zero, add_zero,
    kdvNegThree_grade_neg_five_eq, smul_eNegGen_eq_zero_iff,
    kdvNegThreeEq_iff_bDeriv η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B B_x B_3x hBx hB3x]
  constructor <;> intro h <;> linarith

/-- Printed grade $-3$ component of $A_{\tau_{-3}}^{\mathrm{KdV}}$ in eq. (33) with denominator $8$
on $\frac{2 \eta_{\tau_{-3}} \eta_x - \eta_{2x,\tau_{-3}}}{8} E_{-\alpha}^{(-1)}$ (Erratum 2). -/
def kdvNegThreeD3Printed (η_x η_t η_2xt B : ℝ) : LoopMat ℝ :=
  -(B / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
    ((2 * η_t * η_x - η_2xt) / 8) • eNegGen ℝ (-1)

theorem kdvNegThreeD3Printed_def (η_x η_t η_2xt B : ℝ) :
    kdvNegThreeD3Printed η_x η_t η_2xt B =
      -(B / 8) • (ePosGen ℝ (-2) + eNegGen ℝ (-1)) +
        ((2 * η_t * η_x - η_2xt) / 8) • eNegGen ℝ (-1) := by rfl

/-- Printed grade $-5$ component of $A_{\tau_{-3}}^{\mathrm{KdV}}$ in eq. (33) with coefficient
$\frac{\mathcal{B}_{2x} - \eta_x \mathcal{B}}{8} E_{-\alpha}^{(-2)}$ (Erratum 2). -/
def kdvNegThreeD5Printed (η_x B B_2x : ℝ) : LoopMat ℝ :=
  ((B_2x - η_x * B) / 8) • eNegGen ℝ (-2)

theorem kdvNegThreeD5Printed_def (η_x B B_2x : ℝ) :
    kdvNegThreeD5Printed η_x B B_2x = ((B_2x - η_x * B) / 8) • eNegGen ℝ (-2) := by rfl

/-- Printed $N = 3$ negative KdV equation of motion in eq. (35) with
$+\eta_{2x} \mathcal{B}$ (Erratum 2). -/
def KdVNegThreeEqPrinted (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B : ℝ) : Prop :=
  -(1 / 2) * η_5xt + 4 * η_x * (-2 * η_xt * η_x + η_3xt - η_2x * η_t) +
    5 * η_2x * η_2xt + 4 * η_xt * η_3x + η_4x * η_t + η_2x * B = 0

theorem kdvNegThreeEqPrinted_def (η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B : ℝ) :
    KdVNegThreeEqPrinted η_x η_2x η_3x η_4x η_t η_xt η_2xt η_3xt η_5xt B =
      (-(1 / 2) * η_5xt + 4 * η_x * (-2 * η_xt * η_x + η_3xt - η_2x * η_t) +
        5 * η_2x * η_2xt + 4 * η_xt * η_3x + η_4x * η_t + η_2x * B = 0) := by rfl

/-- **Erratum 2 counterexample (grade $-2$)**: the printed component `kdvNegThreeD3Printed` in
eq. (33) leaves a non-zero residual $-\frac{2\eta_{\tau_{-3}}\eta_x - \eta_{2x,\tau_{-3}}}{8}
h^{(-1)}$ at grade $-2$ whenever $2 \eta_{\tau_{-3}} \eta_x - \eta_{2x,\tau_{-3}} \neq 0$. -/
theorem kdvNegThreePrinted_grade_neg_two_eq (η_x η_t η_2xt B : ℝ) :
    kdvNegThreeD2 η_2xt + ⁅eOne ℝ, kdvNegThreeD3Printed η_x η_t η_2xt B⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD1 η_t⁆ =
      (-(2 * η_t * η_x - η_2xt) / 8) • hGen ℝ (-1) := by
  have hD3p : kdvNegThreeD3Printed η_x η_t η_2xt B =
      -(B / 8) • eOddKernelGen ℝ (-2) + ((2 * η_t * η_x - η_2xt) / 8) • eNegGen ℝ (-1) := by
    rw [kdvNegThreeD3Printed_def, eOddKernelGen_def]
    ring_nf
  rw [hD3p, lie_add, lie_smul, lie_eOne_eOddKernelGen, smul_zero, zero_add,
    kdvNegThreeD2_def, kdvLaxAm1_def, kdvNegThreeD1_def, eOne_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_ePosGen_eNegGen,
    lie_eNegGen_eNegGen, lie_eNegGen_ePosGen, zero_add, add_zero, smul_zero, smul_neg,
    smul_smul, ← neg_smul]
  rw [← add_smul, ← add_smul]
  congr 1
  ring

theorem kdvNegThreePrinted_grade_neg_two_ne_zero {η_x η_t η_2xt B : ℝ}
    (hne : 2 * η_t * η_x - η_2xt ≠ 0) :
    kdvNegThreeD2 η_2xt + ⁅eOne ℝ, kdvNegThreeD3Printed η_x η_t η_2xt B⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD1 η_t⁆ ≠ 0 := by
  rw [kdvNegThreePrinted_grade_neg_two_eq, ne_eq, smul_hGen_eq_zero_iff]
  intro h
  apply hne
  linarith

/-- **Erratum 2 counterexample (grade $-4$)**: the printed component `kdvNegThreeD5Printed` in
eq. (33) leaves a non-zero residual $\frac{\mathcal{B}_{2x}}{16} h^{(-2)}$ at grade $-4$
whenever $\mathcal{B}_{2x} \neq 0$. -/
theorem kdvNegThreePrinted_grade_neg_four_eq (η_x η_t η_2xt B B_2x : ℝ) :
    kdvNegThreeD4 B_2x + ⁅eOne ℝ, kdvNegThreeD5Printed η_x B B_2x⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD3Printed η_x η_t η_2xt B⁆ =
      (B_2x / 16) • hGen ℝ (-2) := by
  rw [kdvNegThreeD4_def, kdvNegThreeD5Printed_def, kdvLaxAm1_def, kdvNegThreeD3Printed_def,
    eOne_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_ePosGen_eNegGen,
    lie_eNegGen_eNegGen, lie_eNegGen_ePosGen, zero_add, add_zero, smul_zero, smul_neg,
    smul_smul, ← neg_smul]
  rw [← add_smul, ← add_smul]
  congr 1
  ring

theorem kdvNegThreePrinted_grade_neg_four_ne_zero {η_x η_t η_2xt B B_2x : ℝ}
    (hB2x : B_2x ≠ 0) :
    kdvNegThreeD4 B_2x + ⁅eOne ℝ, kdvNegThreeD5Printed η_x B B_2x⁆ +
      ⁅kdvLaxAm1 ℝ η_x, kdvNegThreeD3Printed η_x η_t η_2xt B⁆ ≠ 0 := by
  rw [kdvNegThreePrinted_grade_neg_four_eq, ne_eq, smul_hGen_eq_zero_iff]
  intro h
  apply hB2x
  linarith

/-! ### 6. Vacuum Coalescence in the Negative KdV Hierarchy (eqs. (36)–(37), lines 358–372) -/

/-- Every constant vacuum configuration $\eta_x = \eta_0$ (with all higher spatial/mixed
derivatives $0$), whether $\eta_0 = 0$ or $\eta_0 \neq 0$, satisfies the $N = 1$ negative KdV
equation of motion (eq. (32), line 358). -/
theorem kdvNegOneEq_vacuum (η₀ η_t : ℝ) :
    KdVNegOneEq η₀ 0 η_t 0 0 := by
  rw [kdvNegOneEq_iff]
  ring

/-- Every constant vacuum configuration $\eta_x = \eta_0$ (with all higher spatial/mixed
derivatives $0$ and $\mathcal{B} = 0$), whether $\eta_0 = 0$ or $\eta_0 \neq 0$, satisfies the
repaired $N = 3$ negative KdV equation of motion (eq. (35), line 358). -/
theorem kdvNegThreeEq_vacuum (η₀ η_t : ℝ) :
    KdVNegThreeEq η₀ 0 0 0 η_t 0 0 0 0 0 := by
  rw [kdvNegThreeEq_iff]
  ring

/-- Every constant vacuum configuration $\eta_x = \eta_0$ also satisfies the printed $N = 3$
negative KdV equation of motion (eq. (35), line 358). -/
theorem kdvNegThreeEqPrinted_vacuum (η₀ η_t : ℝ) :
    KdVNegThreeEqPrinted η₀ 0 0 0 η_t 0 0 0 0 0 := by
  rw [kdvNegThreeEqPrinted_def]
  ring

/-- Lowest-grade vacuum zero-curvature commutator (eq. (37), lines 366–371): for any odd flow
$N = 2n - 1$ and lowest-grade vacuum component
$\mathcal{D}_{\mathrm{vac}}^{(-N-2)} = a_{-N-2} E_{-\alpha}^{(-n)}$, the commutator
$\left[\eta_0 E_{-\alpha}^{(0)}, a_{-N-2} E_{-\alpha}^{(-n)}\right] = 0$ holds unconditionally
for every vacuum value $\eta_0 \in R$ (both $\eta_0 = 0$ and $\eta_0 \neq 0$). -/
theorem kdvVacuum_lowestGrade_lie_eq_zero (η₀ a : R) (n : ℤ) :
    ⁅kdvLaxAm1 R η₀, a • eNegGen R (-n)⁆ = 0 := by
  rw [kdvLaxAm1_def, smul_lie, lie_smul, lie_eNegGen_eNegGen, smul_zero, smul_zero]

/-- Explicit graded vacuum temporal Lax component for the odd flow $N = 2n - 1$ ($n \ge 1$) around
an arbitrary vacuum $\eta_0 \in R$:
$\mathcal{D}_{\mathrm{vac}}^{(-2n-1)} = \eta_0 E_{-\alpha}^{(-n)} \in \mathcal{G}_{-2n-1}$ and
$\mathcal{D}_{\mathrm{vac}}^{(-2n+1)} = E_\alpha^{(-n)} + E_{-\alpha}^{(-n+1)} \in
\mathcal{G}_{-2n+1}$. -/
def kdvVacuumTemporalComponent (n : ℕ) (η₀ : R) (i : ℤ) : LoopMat R :=
  if i = 2 * (-(n : ℤ)) - 1 then
    η₀ • eNegGen R (-(n : ℤ))
  else if i = 2 * (-(n : ℤ)) + 1 then
    eOddKernelGen R (-(n : ℤ))
  else
    0

theorem kdvVacuumTemporalComponent_mem_principalGradeSubmodule (n : ℕ) (η₀ : R) (i : ℤ) :
    kdvVacuumTemporalComponent n η₀ i ∈ principalGradeSubmodule R i := by
  dsimp [kdvVacuumTemporalComponent]
  split_ifs with h1 h2
  · subst h1
    exact Submodule.smul_mem _ η₀ (eNegGen_mem_principalGradeSubmodule (R := R) (-(n : ℤ)))
  · subst h2
    exact eOddKernelGen_mem_principalGradeSubmodule (R := R) (-(n : ℤ))
  · exact Submodule.zero_mem _

/-- For every $n \ge 1$ ($N = 2n - 1$) and every vacuum value $\eta_0 \in R$, the vacuum temporal
Lax operator $A_{\tau_{-(2n-1)}}^{\mathrm{KdV}}|_{\mathrm{vac}}$ evaluates to
$E^{(-2n+1)} + \eta_0 E_{-\alpha}^{(-n)}$ and satisfies the full vacuum zero-curvature equation
$\left[A_x^{\mathrm{KdV}}|_{\mathrm{vac}}, A_{\tau_{-(2n-1)}}^{\mathrm{KdV}}|_{\mathrm{vac}}\right]
= 0$ (eq. (36), lines 361–372). -/
theorem kdvVacuum_temporalLax_eq {n : ℕ} (hn : 1 ≤ n) (η₀ : R) :
    kdvTemporalLax R (2 * n - 1) (kdvVacuumTemporalComponent n η₀) =
      eOddKernelGen R (-(n : ℤ)) + η₀ • eNegGen R (-(n : ℤ)) := by
  rw [kdvTemporalLax_def]
  let s := Finset.Icc (-((2 * n - 1 : ℕ) : ℤ) - 2) (-1)
  let i₁ : ℤ := 2 * (-(n : ℤ)) - 1
  let i₂ : ℤ := 2 * (-(n : ℤ)) + 1
  have hm1_mem : i₁ ∈ s := by
    simp only [s, i₁, Finset.mem_Icc]; omega
  have hm2_mem : i₂ ∈ s := by
    simp only [s, i₂, Finset.mem_Icc]; omega
  have hne : i₁ ≠ i₂ := by
    simp only [i₁, i₂]; omega
  rw [← Finset.add_sum_erase s _ hm1_mem]
  have hm2_erase : i₂ ∈ s.erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, hm2_mem⟩
  rw [← Finset.add_sum_erase (s.erase i₁) _ hm2_erase]
  have hrest : ∑ i ∈ (s.erase i₁).erase i₂,
      kdvVacuumTemporalComponent n η₀ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    dsimp [kdvVacuumTemporalComponent, i₁, i₂] at hi1 hi2 ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ (hi1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hi2 h).elim]
  rw [hrest, add_zero]
  have hv1 : kdvVacuumTemporalComponent n η₀ i₁ = η₀ • eNegGen R (-(n : ℤ)) := by
    dsimp [kdvVacuumTemporalComponent, i₁]
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hv2 : kdvVacuumTemporalComponent n η₀ i₂ = eOddKernelGen R (-(n : ℤ)) := by
    dsimp [kdvVacuumTemporalComponent, i₂]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rw [hv1, hv2, add_comm]

theorem kdvVacuum_zeroCurvature {n : ℕ} (hn : 1 ≤ n) (η₀ : R) :
    ⁅kdvSpatialLax R η₀,
      kdvTemporalLax R (2 * n - 1) (kdvVacuumTemporalComponent n η₀)⁆ = 0 := by
  rw [kdvVacuum_temporalLax_eq hn η₀, kdvSpatialLax_def, kdvLaxAm1_def,
    add_lie, lie_add, lie_add, lie_eOne_eOddKernelGen, zero_add]
  rw [eOne_def, eOddKernelGen_def]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_ePosGen_eNegGen, lie_eNegGen_eNegGen,
    lie_eNegGen_ePosGen, zero_add, add_zero, smul_zero, smul_neg]
  abel

/-- Existence of a non-trivial graded vacuum temporal Lax operator solving the full vacuum
zero-curvature equation (eq. (36)) for every odd flow $N = 2n - 1$ ($n \ge 1$) and every vacuum
parameter $\eta_0 \in R$ (both $\eta_0 = 0$ and $\eta_0 \neq 0$, lines 358–372). -/
theorem exists_kdvVacuum_temporalLax_zeroCurvature [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) (η₀ : R) :
    ∃ D_vac : ℤ → LoopMat R,
      (∀ i ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ) - 2) (-1),
        D_vac i ∈ principalGradeSubmodule R i) ∧
      kdvTemporalLax R (2 * n - 1) D_vac ≠ 0 ∧
      ⁅kdvSpatialLax R η₀, kdvTemporalLax R (2 * n - 1) D_vac⁆ = 0 := by
  refine ⟨kdvVacuumTemporalComponent n η₀,
    fun i _ ↦ kdvVacuumTemporalComponent_mem_principalGradeSubmodule n η₀ i, ?_,
    kdvVacuum_zeroCurvature hn η₀⟩
  intro hzero
  have hproj := congrArg (gradeProj R (2 * (-(n : ℤ)) + 1)) hzero
  rw [map_zero, kdvTemporalLax_def,
    gradeProj_sum_of_mem (fun i _ ↦ kdvVacuumTemporalComponent_mem_principalGradeSubmodule n η₀ i)]
    at hproj
  have hmem : 2 * (-(n : ℤ)) + 1 ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ) - 2) (-1) := by
    simp only [Finset.mem_Icc]; omega
  have hne : 2 * (-(n : ℤ)) + 1 ≠ 2 * (-(n : ℤ)) - 1 := by omega
  simp only [hmem, ↓reduceIte, kdvVacuumTemporalComponent, hne, eOddKernelGen_def] at hproj
  have h1 : (1 : R) • ePosGen R (-(n : ℤ)) + (1 : R) • eNegGen R (-(n : ℤ) + 1) = 0 := by
    simpa using hproj
  rw [smul_ePosGen_add_smul_eNegGen_eq_zero_iff] at h1
  exact one_ne_zero h1.1

end Papers.arxiv_2312_14349

end
