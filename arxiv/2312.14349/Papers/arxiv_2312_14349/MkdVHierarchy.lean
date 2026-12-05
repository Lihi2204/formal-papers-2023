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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Negative Grade mKdV Hierarchy, Vacuum Parity Selection, and Soliton Solutions

This module formalizes the negative grade modified KdV (mKdV) hierarchy in Section 2
(lines 201–281) of Y. F. Adans, J. F. Gomes, G. V. Lobo, and A. H. Zimerman,
*"Comments on the negative grade KdV hierarchy"* (`arXiv:2312.14349v1`):

1. **Spatial Lax operator $A_x^{\mathrm{mKdV}}(\phi)$** (eq. (8)):
   $A_x^{\mathrm{mKdV}}(\phi) = E^{(1)} + A^{(0)}(\phi)
   = E_\alpha^{(0)} + E_{-\alpha}^{(1)} + \partial_x\phi \, h^{(0)}$.
2. **Temporal Lax operator $A_{t_{-N}}^{\mathrm{mKdV}}$ and graded zero-curvature decomposition**
   (eqs. (9)–(13)): $A_{t_{-N}}^{\mathrm{mKdV}} = \sum_{i=-N}^{-1} D^{(i)}$
   ($D^{(i)} \in \mathcal{G}_i$) and the exact equivalence between the zero-curvature equation and
   the grade-by-grade system from grade $-N$ to grade $0$.
3. **$N = 1$ flow (sinh-Gordon equation) and zero-vacuum selection**
   (eqs. (14)–(15), lines 224–234): graded loop-algebra and $2 \times 2$ spectral
   `Matrix.IsZeroCurvatureAt` equivalences for $\phi_{x,t_{-1}} = e^{2\phi} - e^{-2\phi}$, and the
   zero-vacuum theorem that $\phi = v_0 x$ satisfies sinh-Gordon if and only if $v_0 = 0$.
4. **$N = 2$ flow, nonlocal equation of motion, and non-zero vacuum identity**
   (eqs. (16)–(18), lines 235–256): graded zero-curvature
   equivalence for $\phi_{x,t_{-2}} = -2(e^{-2\phi} d^{-1}(e^{2\phi}) +
   e^{2\phi} d^{-1}(e^{-2\phi}))$, the non-zero vacuum identity (eq. (18)) with canonical
   exponential antiderivatives $d^{-1}(e^{\pm 2 v_0 x}) = \frac{e^{\pm 2 v_0 x}}{\pm 2 v_0}$, and
   the Erratum 1 counterexample for the definite integral $\int_0^x e^{\pm 2 v_0 x'} dx'$.
5. **General vacuum parity theorem** (eqs. (19)–(21), lines 257–270):
   for $D_{\mathrm{vac}}^{(-N)} \in \mathcal{G}_{-N} \setminus \{0\}$, the non-zero vacuum
   ($v_0 \neq 0$) lowest-grade commutator $[v_0 h^{(0)}, D_{\mathrm{vac}}^{(-N)}] = 0$ holds iff
   $N$ is even, while the zero-vacuum ($v_0 = 0$) lowest-grade commutator
   $[E^{(1)}, D_{\mathrm{vac}}^{(-N)}] = 0$ holds iff $N$ is odd and
   $D_{\mathrm{vac}}^{(-N)} \in \mathcal{K}_E$.
6. **Odd and even 1-soliton solutions** (eqs. (22)–(23),
   lines 271–280), with explicit proofs that for $n = 1$ the odd 1-soliton satisfies
   `SinhGordonEq` and the even 1-soliton satisfies `MkdVNegTwoEq`.

## Source correspondence

- `group34-JFG-2bis.tex`, Section 2, lines 201–281,
  equations (8)–(23).

## Formalization Notes

- **Erratum 1 (Section 2, line 246 vs. eq. (18) on line 252)**: Line 246 defines
  $d^{-1} f = \int_0^x f \, dx'$ with lower limit $0$. For $\phi_0(x) = v_0 x$ ($v_0 \neq 0$), this
  definite integral gives $\frac{e^{2 v_0 x} - e^{-2 v_0 x}}{2 v_0} \neq 0$ for $x \neq 0$
  (`mkdvVacuum_definiteIntegral_sum`, `not_mkdvNegTwoEq_vacuum_definiteIntegral_one_one`). Equation
  (18) holds for the canonical antiderivative $d^{-1}(e^{\pm 2 v_0 x}) =
  \frac{e^{\pm 2 v_0 x}}{\pm 2 v_0}$ (`mkdvVacuum_nonlocal_cancel`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_14349

open Matrix
open scoped LaurentPolynomial Topology
open LaurentPolynomial (T C T_zero T_add T_apply C_eq_algebraMap)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### 1. Spatial Lax Operator $A_x^{\mathrm{mKdV}}(\phi)$ (Equation (8)) -/

variable (R) in
/-- The grade-zero potential component $A^{(0)}(\phi) = v h^{(0)} \in \mathcal{G}_0$ of the mKdV
spatial Lax operator, where $v = \partial_x \phi$ (eq. (8)). -/
def mkdvLaxA0 (v : R) : LoopMat R :=
  v • hGen R 0

variable (R) in
theorem mkdvLaxA0_def (v : R) : mkdvLaxA0 R v = v • hGen R 0 := by rfl

@[simp]
theorem mkdvLaxA0_mem_principalGradeSubmodule_zero (v : R) :
    mkdvLaxA0 R v ∈ principalGradeSubmodule R 0 := by
  have h0 : (0 : ℤ) = 2 * 0 := by ring
  rw [h0, mem_principalGradeSubmodule_two_mul_iff]
  exact ⟨v, rfl⟩

variable (R) in
/-- The universal mKdV spatial Lax operator
$A_x^{\mathrm{mKdV}}(\phi) = E^{(1)} + A^{(0)}(\phi) = E_\alpha^{(0)} + E_{-\alpha}^{(1)} +
v h^{(0)}$ with $v = \partial_x \phi$ (eq. (8)). -/
def mkdvSpatialLax (v : R) : LoopMat R :=
  eOne R + mkdvLaxA0 R v

variable (R) in
theorem mkdvSpatialLax_def (v : R) : mkdvSpatialLax R v = eOne R + mkdvLaxA0 R v := by rfl

theorem mkdvSpatialLax_eq_generators (v : R) :
    mkdvSpatialLax R v = ePosGen R 0 + eNegGen R 1 + v • hGen R 0 := by
  rw [mkdvSpatialLax_def, eOne_def, mkdvLaxA0_def]

theorem mkdvSpatialLax_eq_matrixTwo (v : R) :
    mkdvSpatialLax R v = matrixTwo (C v) 1 (T 1) (-C v) := by
  rw [mkdvSpatialLax_def, eOne_eq_matrixTwo, mkdvLaxA0_def, hGen_def, matrixTwo_smul,
    matrixTwo_add, matrixTwo_inj]
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [ zero_add, Algebra.smul_def, ← C_eq_algebraMap, T_zero, mul_one ]
  · rw [ zero_add, Algebra.smul_def, ← C_eq_algebraMap, T_zero, mul_neg, mul_one ]

/-- Spectral evaluation of $A_x^{\mathrm{mKdV}}(\phi)$ at $\lambda = u \in R^\times$ produces
$\begin{pmatrix} v & 1 \\ u & -v \end{pmatrix}$ (eq. (8)). -/
@[simp]
theorem evalSpectral_mkdvSpatialLax (u : Rˣ) (v : R) :
    evalSpectral u (mkdvSpatialLax R v) = matrixTwo v 1 (u : R) (-v) := by
  rw [mkdvSpatialLax_def, evalSpectral_add, evalSpectral_eOne, mkdvLaxA0_def, evalSpectral_smul,
    evalSpectral_hGen]
  simp [matrixTwo_smul, matrixTwo_add]

/-! ### 2. Temporal Lax Operator $A_{t_{-N}}^{\mathrm{mKdV}}$ and Graded Zero-Curvature System -/

variable (R) in
/-- The negative-grade temporal Lax operator
$A_{t_{-N}}^{\mathrm{mKdV}} = \sum_{i=-N}^{-1} D^{(i)}$ (eq. (9)). -/
def mkdvTemporalLax (N : ℕ) (D : ℤ → LoopMat R) : LoopMat R :=
  ∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), D i

variable (R) in
theorem mkdvTemporalLax_def (N : ℕ) (D : ℤ → LoopMat R) :
    mkdvTemporalLax R N D = ∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), D i := by rfl

@[simp]
theorem mkdvTemporalLax_one (D : ℤ → LoopMat R) :
    mkdvTemporalLax R 1 D = D (-1) := by
  simp [mkdvTemporalLax_def]

theorem mkdvTemporalLax_two (D : ℤ → LoopMat R) :
    mkdvTemporalLax R 2 D = D (-2) + D (-1) := by
  rw [mkdvTemporalLax_def]
  have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) (-1) = {-2, -1} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]

variable (R) in
/-- The graded component of the mKdV zero-curvature equation (eqs. (10)–(13))
at principal grade $j \in [-N, 0]$. -/
def mkdvZeroCurvatureGradePiece (N : ℕ) (v vt : R) (D Dx : ℤ → LoopMat R) (j : ℤ) : LoopMat R :=
  if j = -(N : ℤ) then
    ⁅mkdvLaxA0 R v, D (-(N : ℤ))⁆ + Dx (-(N : ℤ))
  else if j = 0 then
    ⁅eOne R, D (-1)⁆ - vt • hGen R 0
  else
    ⁅mkdvLaxA0 R v, D j⁆ + ⁅eOne R, D (j - 1)⁆ + Dx j

theorem mkdvZeroCurvatureGradePiece_mem_principalGradeSubmodule {N : ℕ} (hN : 1 ≤ N)
    (v vt : R) {D Dx : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), D i ∈ principalGradeSubmodule R i)
    (hDx : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), Dx i ∈ principalGradeSubmodule R i)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(N : ℤ)) 0) :
    mkdvZeroCurvatureGradePiece R N v vt D Dx j ∈ principalGradeSubmodule R j := by
  rw [Finset.mem_Icc] at hj
  unfold mkdvZeroCurvatureGradePiece
  split_ifs with hjN hj0
  · subst hjN
    have hmem : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
    have hlie := lie_mem_principalGradeSubmodule
      (mkdvLaxA0_mem_principalGradeSubmodule_zero (R := R) v) (hD _ hmem)
    rw [zero_add] at hlie
    exact Submodule.add_mem _ hlie (hDx _ hmem)
  · subst hj0
    have hmem : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
    have hlie := lie_mem_principalGradeSubmodule
      (eOne_mem_principalGradeSubmodule_one (R := R)) (hD _ hmem)
    have h1 : (1 : ℤ) + -1 = 0 := by ring
    rw [h1] at hlie
    exact Submodule.sub_mem _ hlie (mkdvLaxA0_mem_principalGradeSubmodule_zero (R := R) vt)
  · have hj_mem : j ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
    have hj1_mem : j - 1 ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
    have hlie0 := lie_mem_principalGradeSubmodule
      (mkdvLaxA0_mem_principalGradeSubmodule_zero (R := R) v) (hD j hj_mem)
    rw [zero_add] at hlie0
    have hlie1 := lie_mem_principalGradeSubmodule
      (eOne_mem_principalGradeSubmodule_one (R := R)) (hD (j - 1) hj1_mem)
    have h1 : (1 : ℤ) + (j - 1) = j := by ring
    rw [h1] at hlie1
    exact Submodule.add_mem _ (Submodule.add_mem _ hlie0 hlie1) (hDx j hj_mem)

private lemma Icc_erase_top {a b : ℤ} :
    (Finset.Icc a b).erase b = Finset.Icc a (b - 1) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma Icc_erase_bot {a b : ℤ} :
    (Finset.Icc a b).erase a = Finset.Icc (a + 1) b := by
  ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

/-- Algebraic decomposition of the full mKdV zero-curvature operator equation (eq. (10)) into the
sum of its homogeneous grade components from grade $-N$ to grade $0$ (eqs. (11)–(13)). -/
theorem mkdvZeroCurvature_eq_sum_gradePieces {N : ℕ} (hN : 1 ≤ N)
    (v vt : R) (D Dx : ℤ → LoopMat R) :
    (∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), Dx i) - vt • hGen R 0 +
      ⁅mkdvSpatialLax R v, mkdvTemporalLax R N D⁆ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) 0, mkdvZeroCurvatureGradePiece R N v vt D Dx j := by
  rw [mkdvSpatialLax_def, mkdvTemporalLax_def, add_lie, lie_sum, lie_sum]
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) 0 := by rw [Finset.mem_Icc]; omega
  have hmemN : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
  have hmem1 : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (-1) := by rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_erase_add _ _ hmem0, Icc_erase_top]
  have h01 : (0 : ℤ) - 1 = -1 := by ring
  have hsplit_bot :
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), mkdvZeroCurvatureGradePiece R N v vt D Dx j =
        mkdvZeroCurvatureGradePiece R N v vt D Dx (-(N : ℤ)) +
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1), mkdvZeroCurvatureGradePiece R N v vt D Dx j := by
    rw [← Finset.add_sum_erase _ _ hmemN, Icc_erase_bot]
  have hpiece0 :
      mkdvZeroCurvatureGradePiece R N v vt D Dx 0 = ⁅eOne R, D (-1)⁆ - vt • hGen R 0 := by
    unfold mkdvZeroCurvatureGradePiece
    have h0N : (0 : ℤ) ≠ -(N : ℤ) := by omega
    simp [h0N]
  have hpieceN :
      mkdvZeroCurvatureGradePiece R N v vt D Dx (-(N : ℤ)) =
        ⁅mkdvLaxA0 R v, D (-(N : ℤ))⁆ + Dx (-(N : ℤ)) := by
    unfold mkdvZeroCurvatureGradePiece; simp
  have hinter :
      ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1), mkdvZeroCurvatureGradePiece R N v vt D Dx j =
        ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1),
          (⁅mkdvLaxA0 R v, D j⁆ + ⁅eOne R, D (j - 1)⁆ + Dx j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    unfold mkdvZeroCurvatureGradePiece
    have hjN : j ≠ -(N : ℤ) := by omega
    have hj0 : j ≠ 0 := by omega
    simp [hjN, hj0]
  rw [h01, hsplit_bot, hpiece0, hpieceN, hinter]
  have hsum_A0 :
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), ⁅mkdvLaxA0 R v, D i⁆ =
        ⁅mkdvLaxA0 R v, D (-(N : ℤ))⁆ +
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1), ⁅mkdvLaxA0 R v, D j⁆ := by
    rw [← Finset.add_sum_erase _ _ hmemN, Icc_erase_bot]
  have hsum_Dx :
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), Dx i =
        Dx (-(N : ℤ)) + ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1), Dx j := by
    rw [← Finset.add_sum_erase _ _ hmemN, Icc_erase_bot]
  have hsum_eOne :
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), ⁅eOne R, D i⁆ =
        (∑ j ∈ Finset.Icc (-(N : ℤ) + 1) (-1), ⁅eOne R, D (j - 1)⁆) + ⁅eOne R, D (-1)⁆ := by
    rw [← Finset.sum_erase_add _ _ hmem1, Icc_erase_top]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, by rw [Finset.mem_Icc]; omega, by ring⟩
    · intro i _; rw [add_sub_cancel_right]
  rw [hsum_A0, hsum_Dx, hsum_eOne, Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-- **Grade-by-grade zero-curvature theorem for the negative mKdV hierarchy** (eqs. (10)–(13)):
for any $N \ge 1$ and homogeneous components $D^{(i)}, \partial_x D^{(i)} \in
\mathcal{G}_i$ ($i \in [-N, -1]$), the zero-curvature equation holds if and only if the grade-$-N$
equation (11), the intermediate-grade equations (12), and the grade-$0$ evolution equation (13)
all hold simultaneously. -/
theorem mkdvZeroCurvature_eq_zero_iff_graded {N : ℕ} (hN : 1 ≤ N)
    (v vt : R) {D Dx : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), D i ∈ principalGradeSubmodule R i)
    (hDx : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), Dx i ∈ principalGradeSubmodule R i) :
    (∑ i ∈ Finset.Icc (-(N : ℤ)) (-1), Dx i) - vt • hGen R 0 +
      ⁅mkdvSpatialLax R v, mkdvTemporalLax R N D⁆ = 0 ↔
      (⁅mkdvLaxA0 R v, D (-(N : ℤ))⁆ + Dx (-(N : ℤ)) = 0) ∧
      (∀ i ∈ Finset.Icc (-(N : ℤ) + 1) (-1),
        ⁅mkdvLaxA0 R v, D i⁆ + ⁅eOne R, D (i - 1)⁆ + Dx i = 0) ∧
      (⁅eOne R, D (-1)⁆ - vt • hGen R 0 = 0) := by
  rw [mkdvZeroCurvature_eq_sum_gradePieces hN v vt D Dx,
    sum_eq_zero_iff_of_mem_principalGradeSubmodule
      (fun j hj ↦ mkdvZeroCurvatureGradePiece_mem_principalGradeSubmodule hN v vt hD hDx hj)]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hpiece := h (-(N : ℤ)) (by rw [Finset.mem_Icc]; omega)
      unfold mkdvZeroCurvatureGradePiece at hpiece
      simpa using hpiece
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hpiece := h i (by rw [Finset.mem_Icc]; omega)
      unfold mkdvZeroCurvatureGradePiece at hpiece
      have hiN : i ≠ -(N : ℤ) := by omega
      have hi0 : i ≠ 0 := by omega
      simpa [hiN, hi0] using hpiece
    · have hpiece := h 0 (by rw [Finset.mem_Icc]; omega)
      unfold mkdvZeroCurvatureGradePiece at hpiece
      have h0N : (0 : ℤ) ≠ -(N : ℤ) := by omega
      simpa [h0N] using hpiece
  · rintro ⟨hbot, hinter, htop⟩ j hj
    rw [Finset.mem_Icc] at hj
    unfold mkdvZeroCurvatureGradePiece
    split_ifs with hjN hj0
    · exact hbot
    · exact htop
    · exact hinter j (by rw [Finset.mem_Icc]; omega)

/-! ### 3. $N = 1$ Negative mKdV Flow: Sinh-Gordon Equation and Zero-Vacuum Theorem -/

/-- The temporal Lax operator $A_{t_{-1}}^{\mathrm{mKdV}}(\phi) = D^{(-1)} =
e^{-2\phi} E_\alpha^{(-1)} + e^{2\phi} E_{-\alpha}^{(0)} \in \mathcal{G}_{-1}$ (eq. (14)). -/
def mkdvNegOneTemporalLax (φ : ℝ) : LoopMat ℝ :=
  Real.exp (-2 * φ) • ePosGen ℝ (-1) + Real.exp (2 * φ) • eNegGen ℝ 0

theorem mkdvNegOneTemporalLax_def (φ : ℝ) :
    mkdvNegOneTemporalLax φ =
      Real.exp (-2 * φ) • ePosGen ℝ (-1) + Real.exp (2 * φ) • eNegGen ℝ 0 := by rfl

@[simp]
theorem mkdvNegOneTemporalLax_mem_principalGradeSubmodule (φ : ℝ) :
    mkdvNegOneTemporalLax φ ∈ principalGradeSubmodule ℝ (-1) := by
  have h1 : (-1 : ℤ) = 2 * (-1) + 1 := by ring
  rw [h1, mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨Real.exp (-2 * φ), Real.exp (2 * φ), by rfl⟩

/-- Spectral evaluation of $A_{t_{-1}}^{\mathrm{mKdV}}(\phi)$ at $\lambda = u \in \mathbb{R}^\times$
produces $\begin{pmatrix} 0 & u^{-1} e^{-2\phi} \\ e^{2\phi} & 0 \end{pmatrix}$ (eq. (14)). -/
@[simp]
theorem evalSpectral_mkdvNegOneTemporalLax (u : ℝˣ) (φ : ℝ) :
    evalSpectral u (mkdvNegOneTemporalLax φ) =
      matrixTwo 0 (((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ)) (Real.exp (2 * φ)) 0 := by
  rw [mkdvNegOneTemporalLax_def, evalSpectral_add, evalSpectral_smul, evalSpectral_smul,
    evalSpectral_ePosGen, evalSpectral_eNegGen]
  simp [matrixTwo_smul, matrixTwo_add, mul_comm]

/-- The formal spatial derivative $\partial_x A_{t_{-1}}^{\mathrm{mKdV}}(\phi) =
-2 \phi_x e^{-2\phi} E_\alpha^{(-1)} + 2 \phi_x e^{2\phi} E_{-\alpha}^{(0)} \in \mathcal{G}_{-1}$.
-/
def mkdvNegOneTemporalLaxDeriv (φ φ_x : ℝ) : LoopMat ℝ :=
  (-2 * φ_x * Real.exp (-2 * φ)) • ePosGen ℝ (-1) +
    (2 * φ_x * Real.exp (2 * φ)) • eNegGen ℝ 0

theorem mkdvNegOneTemporalLaxDeriv_def (φ φ_x : ℝ) :
    mkdvNegOneTemporalLaxDeriv φ φ_x =
      (-2 * φ_x * Real.exp (-2 * φ)) • ePosGen ℝ (-1) +
        (2 * φ_x * Real.exp (2 * φ)) • eNegGen ℝ 0 := by rfl

@[simp]
theorem mkdvNegOneTemporalLaxDeriv_mem_principalGradeSubmodule (φ φ_x : ℝ) :
    mkdvNegOneTemporalLaxDeriv φ φ_x ∈ principalGradeSubmodule ℝ (-1) := by
  have h1 : (-1 : ℤ) = 2 * (-1) + 1 := by ring
  rw [h1, mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨-2 * φ_x * Real.exp (-2 * φ), 2 * φ_x * Real.exp (2 * φ), by rfl⟩

/-- The sinh-Gordon equation $\phi_{x,t_{-1}} = e^{2\phi} - e^{-2\phi}$ (eq. (15)). -/
def SinhGordonEq (φ_xt φ : ℝ) : Prop :=
  φ_xt = Real.exp (2 * φ) - Real.exp (-2 * φ)

@[simp]
theorem sinhGordonEq_iff {φ_xt φ : ℝ} :
    SinhGordonEq φ_xt φ ↔ φ_xt = Real.exp (2 * φ) - Real.exp (-2 * φ) := Iff.rfl

/-- Grade $-1$ zero-curvature identity (eq. (11) for $N = 1$):
$\left[A^{(0)}(\phi), A_{t_{-1}}^{\mathrm{mKdV}}(\phi)\right] +
\partial_x A_{t_{-1}}^{\mathrm{mKdV}}(\phi) = 0$. -/
theorem mkdvNegOne_grade_neg_one_eq_zero (φ φ_x : ℝ) :
    ⁅mkdvLaxA0 ℝ φ_x, mkdvNegOneTemporalLax φ⁆ + mkdvNegOneTemporalLaxDeriv φ φ_x = 0 := by
  rw [mkdvLaxA0_def, mkdvNegOneTemporalLax_def, mkdvNegOneTemporalLaxDeriv_def,
    lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_hGen_ePosGen, lie_hGen_eNegGen,
    zero_add, zero_add, smul_neg, smul_neg, ← neg_smul,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have hpos :
      (φ_x * Real.exp (-2 * φ) * 2) • ePosGen ℝ (-1) +
        (-2 * φ_x * Real.exp (-2 * φ)) • ePosGen ℝ (-1) = 0 := by
    rw [← add_smul]
    have hc : φ_x * Real.exp (-2 * φ) * 2 + -2 * φ_x * Real.exp (-2 * φ) = 0 := by ring
    rw [hc, zero_smul]
  have hneg :
      (-φ_x * Real.exp (2 * φ) * 2) • eNegGen ℝ 0 +
        (2 * φ_x * Real.exp (2 * φ)) • eNegGen ℝ 0 = 0 := by
    rw [← add_smul]
    have hc : -φ_x * Real.exp (2 * φ) * 2 + 2 * φ_x * Real.exp (2 * φ) = 0 := by ring
    rw [hc, zero_smul]
  calc
    (φ_x * Real.exp (-2 * φ) * 2) • ePosGen ℝ (-1) +
        (-φ_x * Real.exp (2 * φ) * 2) • eNegGen ℝ 0 +
        ((-2 * φ_x * Real.exp (-2 * φ)) • ePosGen ℝ (-1) +
          (2 * φ_x * Real.exp (2 * φ)) • eNegGen ℝ 0)
      = ((φ_x * Real.exp (-2 * φ) * 2) • ePosGen ℝ (-1) +
          (-2 * φ_x * Real.exp (-2 * φ)) • ePosGen ℝ (-1)) +
        ((-φ_x * Real.exp (2 * φ) * 2) • eNegGen ℝ 0 +
          (2 * φ_x * Real.exp (2 * φ)) • eNegGen ℝ 0) := by abel
    _ = 0 := by rw [hpos, hneg, add_zero]

/-- Grade $0$ zero-curvature equivalence (eq. (13) for $N = 1$):
$\left[E^{(1)}, A_{t_{-1}}^{\mathrm{mKdV}}(\phi)\right] - \phi_{x,t_{-1}} h^{(0)} = 0$ holds iff
$\phi$ satisfies `SinhGordonEq` (eq. (15)). -/
theorem mkdvNegOne_grade_zero_eq_zero_iff (φ φ_xt : ℝ) :
    ⁅eOne ℝ, mkdvNegOneTemporalLax φ⁆ - φ_xt • hGen ℝ 0 = 0 ↔ SinhGordonEq φ_xt φ := by
  rw [mkdvNegOneTemporalLax_def]
  have h0 : (0 : ℤ) = -1 + 1 := by ring
  conv_lhs => rw [h0]
  rw [lie_eOne_oddGrade, ← h0, ← sub_smul, smul_hGen_eq_zero_iff, sub_eq_zero, sinhGordonEq_iff,
    eq_comm]

/-- Full loop-algebra zero-curvature equivalence for the $N = 1$ negative mKdV flow (eqs.
(14)–(15)). -/
theorem mkdvNegOne_zeroCurvature_eq_zero_iff (φ φ_x φ_xt : ℝ) :
    mkdvNegOneTemporalLaxDeriv φ φ_x - φ_xt • hGen ℝ 0 +
      ⁅mkdvSpatialLax ℝ φ_x, mkdvNegOneTemporalLax φ⁆ = 0 ↔ SinhGordonEq φ_xt φ := by
  rw [mkdvSpatialLax_def, add_lie]
  have rearrange :
      mkdvNegOneTemporalLaxDeriv φ φ_x - φ_xt • hGen ℝ 0 +
        (⁅eOne ℝ, mkdvNegOneTemporalLax φ⁆ + ⁅mkdvLaxA0 ℝ φ_x, mkdvNegOneTemporalLax φ⁆) =
      (⁅mkdvLaxA0 ℝ φ_x, mkdvNegOneTemporalLax φ⁆ + mkdvNegOneTemporalLaxDeriv φ φ_x) +
        (⁅eOne ℝ, mkdvNegOneTemporalLax φ⁆ - φ_xt • hGen ℝ 0) := by abel
  rw [rearrange, mkdvNegOne_grade_neg_one_eq_zero, zero_add, mkdvNegOne_grade_zero_eq_zero_iff]

/-- Pointwise $2 \times 2$ spectral `Matrix.IsZeroCurvatureAt` equivalence for the $N = 1$
negative mKdV Lax pair (eqs. (8), (14), (15)). -/
theorem isZeroCurvatureAt_evalSpectral_mkdvNegOne_iff (u : ℝˣ)
    {φ φ_x : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ_x : HasDerivAt (fun y ↦ φ y t) (φ_x x t) x)
    (hφ_xt : DifferentiableAt ℝ (fun s ↦ φ_x x s) t) :
    Matrix.IsZeroCurvatureAt
      (fun y s ↦ -evalSpectral u (mkdvSpatialLax ℝ (φ_x y s)))
      (fun y s ↦ -evalSpectral u (mkdvNegOneTemporalLax (φ y s))) x t ↔
      SinhGordonEq (deriv (fun s ↦ φ_x x s) t) (φ x t) := by
  simp only [evalSpectral_mkdvSpatialLax, evalSpectral_mkdvNegOneTemporalLax,
    matrixTwo_neg, neg_zero, neg_neg]
  rw [isZeroCurvatureAt_matrixTwo_iff]
  have hd_neg_pos :
      HasDerivAt (fun y ↦ -(((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ y t)))
        (2 * φ_x x t * ((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ x t)) x := by
    have h1 : HasDerivAt (fun y ↦ -2 * φ y t) (-2 * φ_x x t) x := by
      simpa using hφ_x.const_mul (-2 : ℝ)
    convert (h1.exp.const_mul ((u ^ (-1 : ℤ) : ℝˣ) : ℝ)).neg using 1
    ring
  have hd_neg_neg :
      HasDerivAt (fun y ↦ -Real.exp (2 * φ y t))
        (-2 * φ_x x t * Real.exp (2 * φ x t)) x := by
    have h1 : HasDerivAt (fun y ↦ 2 * φ y t) (2 * φ_x x t) x := by
      simpa using hφ_x.const_mul (2 : ℝ)
    convert h1.exp.neg using 1
    ring
  have hdiff_M :
      DifferentiableAt ℝ (fun s ↦ -φ_x x s) t ∧
      DifferentiableAt ℝ (fun _ : ℝ ↦ (-1 : ℝ)) t ∧
      DifferentiableAt ℝ (fun _ : ℝ ↦ -(u : ℝ)) t ∧
      DifferentiableAt ℝ (fun s ↦ φ_x x s) t :=
    ⟨hφ_xt.neg, differentiableAt_const _, differentiableAt_const _, hφ_xt⟩
  have hdiff_N :
      DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) x ∧
      DifferentiableAt ℝ (fun y ↦ -(((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ y t))) x ∧
      DifferentiableAt ℝ (fun y ↦ -Real.exp (2 * φ y t)) x ∧
      DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) x :=
    ⟨differentiableAt_const _, hd_neg_pos.differentiableAt,
      hd_neg_neg.differentiableAt, differentiableAt_const _⟩
  have hu_inv : (u : ℝ) * ((u ^ (-1 : ℤ) : ℝˣ) : ℝ) = 1 := by
    rw [_root_.zpow_neg_one]
    exact Units.mul_inv u
  rw [and_iff_right hdiff_M, and_iff_right hdiff_N,
    hd_neg_pos.deriv, hd_neg_neg.deriv, sinhGordonEq_iff]
  simp only [deriv_const, deriv.fun_neg]
  constructor
  · rintro ⟨h00, _, _, _⟩
    have h00' :
        -deriv (fun s ↦ φ_x x s) t +
          (Real.exp (2 * φ x t) -
            ((u : ℝ) * ((u ^ (-1 : ℤ) : ℝˣ) : ℝ)) * Real.exp (-2 * φ x t)) = 0 := by
      linarith
    rw [hu_inv, one_mul] at h00'
    linarith
  · intro hsg
    refine ⟨?_, by ring, by ring, ?_⟩
    · calc
        -deriv (fun s ↦ φ_x x s) t +
            (-1 * -Real.exp (2 * φ x t) -
              -(u : ℝ) * -(((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ x t)))
          = -deriv (fun s ↦ φ_x x s) t + Real.exp (2 * φ x t) -
              ((u : ℝ) * ((u ^ (-1 : ℤ) : ℝˣ) : ℝ)) * Real.exp (-2 * φ x t) := by ring
        _ = 0 := by rw [hu_inv, one_mul, hsg]; ring
    · calc
        deriv (fun s ↦ φ_x x s) t +
            (-(u : ℝ) * -(((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * Real.exp (-2 * φ x t)) -
              -1 * -Real.exp (2 * φ x t))
          = deriv (fun s ↦ φ_x x s) t +
              ((u : ℝ) * ((u ^ (-1 : ℤ) : ℝˣ) : ℝ)) * Real.exp (-2 * φ x t) -
              Real.exp (2 * φ x t) := by ring
        _ = 0 := by rw [hu_inv, one_mul, hsg]; ring

/-- **Zero-vacuum theorem for the sinh-Gordon equation** (Section 2, lines 232–233):
at any non-zero spatial point $x \neq 0$, the linear vacuum profile $\phi(x) = v_0 x$
($v = \partial_x \phi = v_0 = \text{const}$, $\phi_{x,t_{-1}} = 0$) satisfies `SinhGordonEq` iff
$v_0 = 0$. -/
theorem sinhGordonEq_vacuum_iff_of_ne_zero {v₀ x : ℝ} (hx : x ≠ 0) :
    SinhGordonEq 0 (v₀ * x) ↔ v₀ = 0 := by
  rw [sinhGordonEq_iff, eq_comm, sub_eq_zero, Real.exp_eq_exp]
  constructor
  · intro h
    have h4 : 4 * v₀ * x = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h4v | hx0
    · linarith
    · exact (hx hx0).elim
  · rintro rfl; ring

theorem sinhGordonEq_vacuum_forall_iff {v₀ : ℝ} :
    (∀ x : ℝ, SinhGordonEq 0 (v₀ * x)) ↔ v₀ = 0 :=
  ⟨fun h ↦ (sinhGordonEq_vacuum_iff_of_ne_zero one_ne_zero).mp (h 1),
    by rintro rfl x; simp [SinhGordonEq]⟩

/-! ### 4. $N = 2$ Negative mKdV Flow, Nonlocal Equation of Motion, and Non-Zero Vacuum -/

/-- The grade $-2$ component $D^{(-2)} = h^{(-1)} \in \mathcal{G}_{-2}$ of the $N = 2$ negative
mKdV temporal Lax operator (eq. (16)). -/
def mkdvNegTwoD2 : LoopMat ℝ :=
  hGen ℝ (-1)

theorem mkdvNegTwoD2_def : mkdvNegTwoD2 = hGen ℝ (-1) := by rfl

@[simp]
theorem mkdvNegTwoD2_mem_principalGradeSubmodule :
    mkdvNegTwoD2 ∈ principalGradeSubmodule ℝ (-2) := by
  have h2 : (-2 : ℤ) = 2 * (-1) := by ring
  rw [h2, mkdvNegTwoD2_def]
  exact hGen_mem_principalGradeSubmodule (-1)

/-- The grade $-1$ component
$D^{(-1)} = 2 e^{-2\phi} I_+ E_\alpha^{(-1)} - 2 e^{2\phi} I_- E_{-\alpha}^{(0)} \in
\mathcal{G}_{-1}$ of the $N = 2$ negative mKdV temporal Lax operator (eq. (16)). -/
def mkdvNegTwoD1 (φ Ipos Ineg : ℝ) : LoopMat ℝ :=
  (2 * Real.exp (-2 * φ) * Ipos) • ePosGen ℝ (-1) -
    (2 * Real.exp (2 * φ) * Ineg) • eNegGen ℝ 0

theorem mkdvNegTwoD1_def (φ Ipos Ineg : ℝ) :
    mkdvNegTwoD1 φ Ipos Ineg =
      (2 * Real.exp (-2 * φ) * Ipos) • ePosGen ℝ (-1) -
        (2 * Real.exp (2 * φ) * Ineg) • eNegGen ℝ 0 := by rfl

@[simp]
theorem mkdvNegTwoD1_mem_principalGradeSubmodule (φ Ipos Ineg : ℝ) :
    mkdvNegTwoD1 φ Ipos Ineg ∈ principalGradeSubmodule ℝ (-1) := by
  have h1 : (-1 : ℤ) = 2 * (-1) + 1 := by ring
  rw [h1, mem_principalGradeSubmodule_two_mul_add_one_iff]
  exact ⟨2 * Real.exp (-2 * φ) * Ipos, -(2 * Real.exp (2 * φ) * Ineg),
    by simp [mkdvNegTwoD1_def, sub_eq_add_neg]⟩

/-- The full $N = 2$ negative mKdV temporal Lax operator
$A_{t_{-2}}^{\mathrm{mKdV}} = D^{(-2)} + D^{(-1)}$ (eq. (16)). -/
def mkdvNegTwoTemporalLax (φ Ipos Ineg : ℝ) : LoopMat ℝ :=
  mkdvNegTwoD2 + mkdvNegTwoD1 φ Ipos Ineg

theorem mkdvNegTwoTemporalLax_def (φ Ipos Ineg : ℝ) :
    mkdvNegTwoTemporalLax φ Ipos Ineg = mkdvNegTwoD2 + mkdvNegTwoD1 φ Ipos Ineg := by rfl

/-- Spectral evaluation of $A_{t_{-2}}^{\mathrm{mKdV}}$ at $\lambda = u \in \mathbb{R}^\times$
produces the $2 \times 2$ matrix in eq. (16). -/
@[simp]
theorem evalSpectral_mkdvNegTwoTemporalLax (u : ℝˣ) (φ Ipos Ineg : ℝ) :
    evalSpectral u (mkdvNegTwoTemporalLax φ Ipos Ineg) =
      matrixTwo
        ((u ^ (-1 : ℤ) : ℝˣ) : ℝ)
        (((u ^ (-1 : ℤ) : ℝˣ) : ℝ) * (2 * Real.exp (-2 * φ) * Ipos))
        (-(2 * Real.exp (2 * φ) * Ineg))
        (-((u ^ (-1 : ℤ) : ℝˣ) : ℝ)) := by
  rw [mkdvNegTwoTemporalLax_def, mkdvNegTwoD2_def, mkdvNegTwoD1_def,
    evalSpectral_add, evalSpectral_sub, evalSpectral_smul, evalSpectral_smul,
    evalSpectral_hGen, evalSpectral_ePosGen, evalSpectral_eNegGen]
  simp [matrixTwo_smul, matrixTwo_sub, matrixTwo_add, mul_comm, mul_left_comm]

/-- The formal spatial derivative $\partial_x D^{(-1)} \in \mathcal{G}_{-1}$ of `mkdvNegTwoD1`
when $\partial_x I_+ = e^{2\phi}$ and $\partial_x I_- = e^{-2\phi}$. -/
def mkdvNegTwoD1Deriv (φ φ_x Ipos Ineg : ℝ) : LoopMat ℝ :=
  (-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) • ePosGen ℝ (-1) +
    (-4 * φ_x * Real.exp (2 * φ) * Ineg - 2) • eNegGen ℝ 0

theorem mkdvNegTwoD1Deriv_def (φ φ_x Ipos Ineg : ℝ) :
    mkdvNegTwoD1Deriv φ φ_x Ipos Ineg =
      (-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) • ePosGen ℝ (-1) +
        (-4 * φ_x * Real.exp (2 * φ) * Ineg - 2) • eNegGen ℝ 0 := by rfl

theorem hasDerivAt_mkdvNegTwoD1_posCoeff {φ Ipos : ℝ → ℝ} {φ_x x : ℝ}
    (hφ : HasDerivAt φ φ_x x) (hIpos : HasDerivAt Ipos (Real.exp (2 * φ x)) x) :
    HasDerivAt (fun y ↦ 2 * Real.exp (-2 * φ y) * Ipos y)
      (-4 * φ_x * Real.exp (-2 * φ x) * Ipos x + 2) x := by
  have hexp : HasDerivAt (fun y ↦ 2 * Real.exp (-2 * φ y))
      (-4 * φ_x * Real.exp (-2 * φ x)) x := by
    have h1 : HasDerivAt (fun y ↦ -2 * φ y) (-2 * φ_x) x := by
      simpa using hφ.const_mul (-2 : ℝ)
    convert h1.exp.const_mul (2 : ℝ) using 1; ring
  convert hexp.mul hIpos using 1
  have hcancel : Real.exp (-2 * φ x) * Real.exp (2 * φ x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination 2 * hcancel.symm

theorem hasDerivAt_mkdvNegTwoD1_negCoeff {φ Ineg : ℝ → ℝ} {φ_x x : ℝ}
    (hφ : HasDerivAt φ φ_x x) (hIneg : HasDerivAt Ineg (Real.exp (-2 * φ x)) x) :
    HasDerivAt (fun y ↦ -(2 * Real.exp (2 * φ y) * Ineg y))
      (-4 * φ_x * Real.exp (2 * φ x) * Ineg x - 2) x := by
  have hexp : HasDerivAt (fun y ↦ 2 * Real.exp (2 * φ y))
      (4 * φ_x * Real.exp (2 * φ x)) x := by
    have h1 : HasDerivAt (fun y ↦ 2 * φ y) (2 * φ_x) x := by
      simpa using hφ.const_mul (2 : ℝ)
    convert h1.exp.const_mul (2 : ℝ) using 1; ring
  convert (hexp.mul hIneg).neg using 1
  have hcancel : Real.exp (2 * φ x) * Real.exp (-2 * φ x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination -2 * hcancel.symm

/-- The nonlocal equation of motion
$\phi_{x,t_{-2}} = -2\left(e^{-2\phi} d^{-1}(e^{2\phi}) + e^{2\phi} d^{-1}(e^{-2\phi})\right)$
governing the $N = 2$ negative mKdV flow (eq. (17)). -/
def MkdVNegTwoEq (φ_xt φ Ipos Ineg : ℝ) : Prop :=
  φ_xt = -2 * (Real.exp (-2 * φ) * Ipos + Real.exp (2 * φ) * Ineg)

@[simp]
theorem mkdVNegTwoEq_iff {φ_xt φ Ipos Ineg : ℝ} :
    MkdVNegTwoEq φ_xt φ Ipos Ineg ↔
      φ_xt = -2 * (Real.exp (-2 * φ) * Ipos + Real.exp (2 * φ) * Ineg) := Iff.rfl

@[simp]
theorem mkdvNegTwo_grade_neg_two_eq_zero (φ_x : ℝ) :
    ⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD2⁆ = 0 := by
  rw [mkdvLaxA0_def, mkdvNegTwoD2_def, smul_lie, lie_hGen_hGen, smul_zero]

/-- Grade $-1$ zero-curvature identity for $N = 2$:
$\left[A^{(0)}(\phi), D^{(-1)}\right] + \left[E^{(1)}, D^{(-2)}\right] + \partial_x D^{(-1)} = 0$
when $\partial_x I_+ = e^{2\phi}$ and $\partial_x I_- = e^{-2\phi}$. -/
theorem mkdvNegTwo_grade_neg_one_eq_zero (φ φ_x Ipos Ineg : ℝ) :
    ⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD1 φ Ipos Ineg⁆ + ⁅eOne ℝ, mkdvNegTwoD2⁆ +
      mkdvNegTwoD1Deriv φ φ_x Ipos Ineg = 0 := by
  rw [mkdvLaxA0_def, mkdvNegTwoD1_def, mkdvNegTwoD2_def, eOne_def, mkdvNegTwoD1Deriv_def]
  simp only [sub_eq_add_neg, lie_add, add_lie, smul_lie, lie_smul,
    lie_hGen_ePosGen, lie_hGen_eNegGen, lie_ePosGen_hGen, lie_eNegGen_hGen,
    zero_add, add_zero, neg_add_cancel, ← neg_smul, smul_smul]
  have hpos :
      (2 * Real.exp (-2 * φ) * Ipos * (φ_x * 2)) • ePosGen ℝ (-1) +
        (-(2 : ℝ)) • ePosGen ℝ (-1) +
        (-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) • ePosGen ℝ (-1) = 0 := by
    rw [← add_smul, ← add_smul]
    have hc :
        2 * Real.exp (-2 * φ) * Ipos * (φ_x * 2) + -2 +
          (-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) = 0 := by ring
    rw [hc, zero_smul]
  have hneg :
      (-(2 * Real.exp (2 * φ) * Ineg) * (φ_x * -2)) • eNegGen ℝ 0 +
        (2 : ℝ) • eNegGen ℝ 0 +
        (-4 * φ_x * Real.exp (2 * φ) * Ineg + -2) • eNegGen ℝ 0 = 0 := by
    rw [← add_smul, ← add_smul]
    have hc :
        -(2 * Real.exp (2 * φ) * Ineg) * (φ_x * -2) + 2 +
          (-4 * φ_x * Real.exp (2 * φ) * Ineg + -2) = 0 := by ring
    rw [hc, zero_smul]
  calc
    (2 * Real.exp (-2 * φ) * Ipos * (φ_x * 2)) • ePosGen ℝ (-1) +
        (-(2 * Real.exp (2 * φ) * Ineg) * (φ_x * -2)) • eNegGen ℝ 0 +
        ((-(2 : ℝ)) • ePosGen ℝ (-1) + (2 : ℝ) • eNegGen ℝ 0) +
        ((-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) • ePosGen ℝ (-1) +
          (-4 * φ_x * Real.exp (2 * φ) * Ineg + -2) • eNegGen ℝ 0)
      = ((2 * Real.exp (-2 * φ) * Ipos * (φ_x * 2)) • ePosGen ℝ (-1) +
          (-(2 : ℝ)) • ePosGen ℝ (-1) +
          (-4 * φ_x * Real.exp (-2 * φ) * Ipos + 2) • ePosGen ℝ (-1)) +
        ((-(2 * Real.exp (2 * φ) * Ineg) * (φ_x * -2)) • eNegGen ℝ 0 +
          (2 : ℝ) • eNegGen ℝ 0 +
          (-4 * φ_x * Real.exp (2 * φ) * Ineg + -2) • eNegGen ℝ 0) := by abel
    _ = 0 := by rw [hpos, hneg, add_zero]

/-- Grade $0$ zero-curvature equivalence for $N = 2$:
$\left[E^{(1)}, D^{(-1)}\right] - \phi_{x,t_{-2}} h^{(0)} = 0$ holds iff
`MkdVNegTwoEq φ_xt φ Ipos Ineg` holds (eq. (17)). -/
theorem mkdvNegTwo_grade_zero_eq_zero_iff (φ φ_xt Ipos Ineg : ℝ) :
    ⁅eOne ℝ, mkdvNegTwoD1 φ Ipos Ineg⁆ - φ_xt • hGen ℝ 0 = 0 ↔
      MkdVNegTwoEq φ_xt φ Ipos Ineg := by
  have hD1 :
      mkdvNegTwoD1 φ Ipos Ineg =
        (2 * Real.exp (-2 * φ) * Ipos) • ePosGen ℝ (-1) +
          (-(2 * Real.exp (2 * φ) * Ineg)) • eNegGen ℝ (-1 + 1) := by
    simp [mkdvNegTwoD1_def, sub_eq_add_neg]
  rw [hD1, lie_eOne_oddGrade]
  have h0 : (-1 : ℤ) + 1 = 0 := by ring
  rw [h0, ← sub_smul, smul_hGen_eq_zero_iff, sub_eq_zero, mkdVNegTwoEq_iff]
  constructor <;> intro h <;> linarith

/-- Full loop-algebra zero-curvature equivalence for the $N = 2$ negative mKdV flow (eqs.
(16)–(17)). -/
theorem mkdvNegTwo_zeroCurvature_eq_zero_iff (φ φ_x φ_xt Ipos Ineg : ℝ) :
    mkdvNegTwoD1Deriv φ φ_x Ipos Ineg - φ_xt • hGen ℝ 0 +
      ⁅mkdvSpatialLax ℝ φ_x, mkdvNegTwoTemporalLax φ Ipos Ineg⁆ = 0 ↔
      MkdVNegTwoEq φ_xt φ Ipos Ineg := by
  rw [mkdvSpatialLax_def, mkdvNegTwoTemporalLax_def, add_lie, lie_add, lie_add]
  have rearrange :
      mkdvNegTwoD1Deriv φ φ_x Ipos Ineg - φ_xt • hGen ℝ 0 +
        (⁅eOne ℝ, mkdvNegTwoD2⁆ + ⁅eOne ℝ, mkdvNegTwoD1 φ Ipos Ineg⁆ +
          (⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD2⁆ + ⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD1 φ Ipos Ineg⁆)) =
      ⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD2⁆ +
        (⁅mkdvLaxA0 ℝ φ_x, mkdvNegTwoD1 φ Ipos Ineg⁆ + ⁅eOne ℝ, mkdvNegTwoD2⁆ +
          mkdvNegTwoD1Deriv φ φ_x Ipos Ineg) +
        (⁅eOne ℝ, mkdvNegTwoD1 φ Ipos Ineg⁆ - φ_xt • hGen ℝ 0) := by abel
  rw [rearrange, mkdvNegTwo_grade_neg_two_eq_zero, mkdvNegTwo_grade_neg_one_eq_zero,
    add_zero, zero_add, mkdvNegTwo_grade_zero_eq_zero_iff]

/-- The canonical exponential antiderivative
$I_+(x) = d^{-1}(e^{2 v_0 x}) = \frac{e^{2 v_0 x}}{2 v_0}$ for the non-zero vacuum profile
$\phi_0(x) = v_0 x$ ($v_0 \neq 0$, eq. (18)). -/
def mkdvVacuumIpos (v₀ x : ℝ) : ℝ :=
  Real.exp (2 * v₀ * x) / (2 * v₀)

/-- The canonical exponential antiderivative
$I_-(x) = d^{-1}(e^{-2 v_0 x}) = -\frac{e^{-2 v_0 x}}{2 v_0}$ for the non-zero vacuum profile
$\phi_0(x) = v_0 x$ ($v_0 \neq 0$, eq. (18)). -/
def mkdvVacuumIneg (v₀ x : ℝ) : ℝ :=
  -Real.exp (-2 * v₀ * x) / (2 * v₀)

theorem hasDerivAt_mkdvVacuumIpos {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    HasDerivAt (mkdvVacuumIpos v₀) (Real.exp (2 * (v₀ * x))) x := by
  unfold mkdvVacuumIpos
  have hlin : HasDerivAt (fun y ↦ 2 * v₀ * y) (2 * v₀) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * v₀)
  convert hlin.exp.div_const (2 * v₀) using 1
  have h2v : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  rw [mul_div_cancel_right₀ _ h2v]; ring_nf

theorem hasDerivAt_mkdvVacuumIneg {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    HasDerivAt (mkdvVacuumIneg v₀) (Real.exp (-2 * (v₀ * x))) x := by
  unfold mkdvVacuumIneg
  have hlin : HasDerivAt (fun y ↦ -2 * v₀ * y) (-2 * v₀) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * v₀)
  convert hlin.exp.neg.div_const (2 * v₀) using 1
  have h2v : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  have hnum : -(Real.exp (-2 * v₀ * x) * (-2 * v₀)) = Real.exp (-2 * (v₀ * x)) * (2 * v₀) := by
    ring_nf
  rw [hnum, mul_div_cancel_right₀ _ h2v]

/-- **Non-zero vacuum cancellation identity** (eq. (18), lines 250–255): for $\phi_0(x) = v_0 x$,
the canonical antiderivative expressions `mkdvVacuumIpos` and `mkdvVacuumIneg` satisfy
$e^{-2 v_0 x} d^{-1}(e^{2 v_0 x}) + e^{2 v_0 x} d^{-1}(e^{-2 v_0 x}) = 0$. -/
theorem mkdvVacuum_nonlocal_cancel (v₀ x : ℝ) :
    Real.exp (-2 * (v₀ * x)) * mkdvVacuumIpos v₀ x +
      Real.exp (2 * (v₀ * x)) * mkdvVacuumIneg v₀ x = 0 := by
  unfold mkdvVacuumIpos mkdvVacuumIneg
  have h1 : Real.exp (-2 * (v₀ * x)) * Real.exp (2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (2 * (v₀ * x)) * Real.exp (-2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    Real.exp (-2 * (v₀ * x)) * (Real.exp (2 * v₀ * x) / (2 * v₀)) +
        Real.exp (2 * (v₀ * x)) * (-Real.exp (-2 * v₀ * x) / (2 * v₀))
      = (Real.exp (-2 * (v₀ * x)) * Real.exp (2 * v₀ * x) -
          Real.exp (2 * (v₀ * x)) * Real.exp (-2 * v₀ * x)) / (2 * v₀) := by ring
    _ = 0 := by rw [h1, h2, sub_self, zero_div]

/-- For $v_0 \neq 0$, the canonical antiderivatives `mkdvVacuumIpos v₀` and `mkdvVacuumIneg v₀`
have spatial derivatives $e^{2 v_0 x}$ and $e^{-2 v_0 x}$ and satisfy the $N = 2$ negative mKdV
equation of motion `MkdVNegTwoEq` on the vacuum profile $\phi_0(x) = v_0 x$ (eqs. (17)–(18)). -/
theorem mkdvNegTwoEq_vacuum {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    HasDerivAt (mkdvVacuumIpos v₀) (Real.exp (2 * (v₀ * x))) x ∧
      HasDerivAt (mkdvVacuumIneg v₀) (Real.exp (-2 * (v₀ * x))) x ∧
      MkdVNegTwoEq 0 (v₀ * x) (mkdvVacuumIpos v₀ x) (mkdvVacuumIneg v₀ x) := by
  refine ⟨hasDerivAt_mkdvVacuumIpos hv₀ x, hasDerivAt_mkdvVacuumIneg hv₀ x, ?_⟩
  rw [mkdVNegTwoEq_iff, mkdvVacuum_nonlocal_cancel v₀ x, mul_zero]

/-- **Non-zero vacuum characterization for the $N = 2$ negative mKdV flow** (eqs. (17)–(18),
lines 250–255): there exist antiderivatives $I_+, I_-$ with $\partial_x I_\pm(x) = e^{\pm 2 v_0 x}$
such that $\phi_0(x) = v_0 x$ satisfies the $N = 2$ negative mKdV equation of motion (17) for all
$x \in \mathbb{R}$ if and only if $v_0 \neq 0$. -/
theorem exists_mkdvNegTwoEq_vacuum_iff {v₀ : ℝ} :
    (∃ Ipos Ineg : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt Ipos (Real.exp (2 * (v₀ * x))) x) ∧
      (∀ x : ℝ, HasDerivAt Ineg (Real.exp (-2 * (v₀ * x))) x) ∧
      (∀ x : ℝ, MkdVNegTwoEq 0 (v₀ * x) (Ipos x) (Ineg x))) ↔
      v₀ ≠ 0 := by
  constructor
  · rintro ⟨Ipos, Ineg, hIpos, hIneg, hEq⟩ hv₀
    subst hv₀
    have hsum_zero : (fun x : ℝ ↦ Ipos x + Ineg x) = fun _ : ℝ ↦ 0 := by
      ext x
      have hx := hEq x
      rw [mkdVNegTwoEq_iff] at hx
      simp only [zero_mul, mul_zero, Real.exp_zero, one_mul] at hx
      linarith
    have hd_two : HasDerivAt (fun x : ℝ ↦ Ipos x + Ineg x) 2 0 := by
      have hp := hIpos 0
      have hn := hIneg 0
      simp only [mul_zero, Real.exp_zero] at hp hn
      convert hp.add hn using 1
      norm_num
    have hd_zero : HasDerivAt (fun x : ℝ ↦ Ipos x + Ineg x) 0 0 := by
      rw [hsum_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have h20 : (2 : ℝ) = 0 := hd_two.unique hd_zero
    norm_num at h20
  · intro hv₀
    exact ⟨mkdvVacuumIpos v₀, mkdvVacuumIneg v₀,
      fun x ↦ (mkdvNegTwoEq_vacuum hv₀ x).1,
      fun x ↦ (mkdvNegTwoEq_vacuum hv₀ x).2.1,
      fun x ↦ (mkdvNegTwoEq_vacuum hv₀ x).2.2⟩

/-- Definite integral formula $\int_0^x e^{2 v_0 x'} dx' = \frac{e^{2 v_0 x} - 1}{2 v_0}$ for the
literal lower-limit-$0$ operator $d^{-1} f = \int_0^x f \, dx'$ on line 246 (Erratum 1). -/
theorem integral_zero_to_exp_two_mul {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    ∫ x' in (0 : ℝ)..x, Real.exp (2 * (v₀ * x')) = (Real.exp (2 * v₀ * x) - 1) / (2 * v₀) := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (mkdvVacuumIpos v₀) (Real.exp (2 * (v₀ * y))) y :=
    fun y _ ↦ hasDerivAt_mkdvVacuumIpos hv₀ y
  have hint : IntervalIntegrable (fun y ↦ Real.exp (2 * (v₀ * y))) MeasureTheory.volume 0 x :=
    (Continuous.comp Real.continuous_exp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold mkdvVacuumIpos
  simp [sub_div]

/-- Definite integral formula $\int_0^x e^{-2 v_0 x'} dx' = \frac{1 - e^{-2 v_0 x}}{2 v_0}$ for the
literal lower-limit-$0$ operator $d^{-1} f = \int_0^x f \, dx'$ on line 246 (Erratum 1). -/
theorem integral_zero_to_exp_neg_two_mul {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    ∫ x' in (0 : ℝ)..x, Real.exp (-2 * (v₀ * x')) =
      (1 - Real.exp (-2 * v₀ * x)) / (2 * v₀) := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (mkdvVacuumIneg v₀) (Real.exp (-2 * (v₀ * y))) y :=
    fun y _ ↦ hasDerivAt_mkdvVacuumIneg hv₀ y
  have hint : IntervalIntegrable (fun y ↦ Real.exp (-2 * (v₀ * y))) MeasureTheory.volume 0 x :=
    (Continuous.comp Real.continuous_exp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold mkdvVacuumIneg
  simp; ring

/-- **Erratum 1 analysis (Section 2, line 246 vs. eq. (18) on line 252)**: if $d^{-1}$ is defined
as the definite integral $\int_0^x f(x') dx'$ with lower limit $0$, the expression in eq. (18)
evaluates to $\frac{e^{2 v_0 x} - e^{-2 v_0 x}}{2 v_0}$ rather than $0$. -/
theorem mkdvVacuum_definiteIntegral_sum {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (x : ℝ) :
    Real.exp (-2 * (v₀ * x)) * (∫ x' in (0 : ℝ)..x, Real.exp (2 * (v₀ * x'))) +
      Real.exp (2 * (v₀ * x)) * (∫ x' in (0 : ℝ)..x, Real.exp (-2 * (v₀ * x'))) =
      (Real.exp (2 * v₀ * x) - Real.exp (-2 * v₀ * x)) / (2 * v₀) := by
  rw [integral_zero_to_exp_two_mul hv₀ x, integral_zero_to_exp_neg_two_mul hv₀ x]
  have h1 : Real.exp (-2 * (v₀ * x)) * Real.exp (2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (2 * (v₀ * x)) * Real.exp (-2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    Real.exp (-2 * (v₀ * x)) * ((Real.exp (2 * v₀ * x) - 1) / (2 * v₀)) +
        Real.exp (2 * (v₀ * x)) * ((1 - Real.exp (-2 * v₀ * x)) / (2 * v₀))
      = ((Real.exp (-2 * (v₀ * x)) * Real.exp (2 * v₀ * x) -
            Real.exp (2 * (v₀ * x)) * Real.exp (-2 * v₀ * x)) +
          (Real.exp (2 * (v₀ * x)) - Real.exp (-2 * (v₀ * x)))) / (2 * v₀) := by ring
    _ = (Real.exp (2 * v₀ * x) - Real.exp (-2 * v₀ * x)) / (2 * v₀) := by
      rw [h1, h2, sub_self, zero_add]; ring_nf

theorem mkdvVacuum_definiteIntegral_sum_ne_zero {v₀ x : ℝ} (hv₀ : v₀ ≠ 0) (hx : x ≠ 0) :
    Real.exp (-2 * (v₀ * x)) * (∫ x' in (0 : ℝ)..x, Real.exp (2 * (v₀ * x'))) +
      Real.exp (2 * (v₀ * x)) * (∫ x' in (0 : ℝ)..x, Real.exp (-2 * (v₀ * x'))) ≠ 0 := by
  rw [mkdvVacuum_definiteIntegral_sum hv₀ x, div_ne_zero_iff]
  refine ⟨?_, mul_ne_zero two_ne_zero hv₀⟩
  rw [sub_ne_zero, ne_eq, Real.exp_eq_exp]
  intro h
  have h4 : 4 * v₀ * x = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h4v | hx0
  · apply hv₀; linarith
  · exact hx hx0

/-- Concrete counterexample for Erratum 1 at $v_0 = 1, x = 1$: the definite integral from $0$ to $x$
fails to satisfy `MkdVNegTwoEq` for the linear vacuum $\phi_0(x) = v_0 x$. -/
theorem not_mkdvNegTwoEq_vacuum_definiteIntegral_one_one :
    ¬ MkdVNegTwoEq 0 (1 * 1)
        (∫ x' in (0 : ℝ)..1, Real.exp (2 * (1 * x')))
        (∫ x' in (0 : ℝ)..1, Real.exp (-2 * (1 * x'))) := by
  rw [mkdVNegTwoEq_iff]
  intro h
  have hsum :
      Real.exp (-2 * (1 * 1 : ℝ)) * (∫ x' in (0 : ℝ)..1, Real.exp (2 * (1 * x'))) +
        Real.exp (2 * (1 * 1 : ℝ)) * (∫ x' in (0 : ℝ)..1, Real.exp (-2 * (1 * x'))) = 0 := by
    linarith
  exact mkdvVacuum_definiteIntegral_sum_ne_zero one_ne_zero one_ne_zero hsum

/-! ### 5. General Vacuum Parity Theorem for Negative mKdV Flows (Equations (19)–(21)) -/

variable (R) in
/-- The spatial Lax operator in the vacuum regime
$A_x^{\mathrm{vac}} = E^{(1)} + v_0 h^{(0)}$ (eq. (19)). -/
def mkdvVacuumSpatialLax (v₀ : R) : LoopMat R :=
  eOne R + v₀ • hGen R 0

variable (R) in
theorem mkdvVacuumSpatialLax_def (v₀ : R) :
    mkdvVacuumSpatialLax R v₀ = eOne R + v₀ • hGen R 0 := by rfl

@[simp]
theorem mkdvVacuumSpatialLax_eq_mkdvSpatialLax (v₀ : R) :
    mkdvVacuumSpatialLax R v₀ = mkdvSpatialLax R v₀ := by rfl

/-- The lowest-grade (grade $-N$) projection of the vacuum zero-curvature commutator
$\left[A_x^{\mathrm{vac}}, A_{t_{-N}}^{\mathrm{vac}}\right]$ (eq. (19)) is
$\left[v_0 h^{(0)}, D_{\mathrm{vac}}^{(-N)}\right]$ (eq. (20)). -/
theorem gradeProj_neg_N_lie_mkdvVacuumSpatialLax {N : ℕ} (hN : 1 ≤ N) (v₀ : R)
    {D : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), D i ∈ principalGradeSubmodule R i) :
    gradeProj R (-(N : ℤ)) ⁅mkdvVacuumSpatialLax R v₀, mkdvTemporalLax R N D⁆ =
      ⁅v₀ • hGen R 0, D (-(N : ℤ))⁆ := by
  have hzc := mkdvZeroCurvature_eq_sum_gradePieces (R := R) hN v₀ 0 D (fun _ ↦ 0)
  simp only [Finset.sum_const_zero, zero_smul, sub_zero, zero_add] at hzc
  rw [mkdvVacuumSpatialLax_eq_mkdvSpatialLax, hzc]
  have hDx : ∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), (0 : LoopMat R) ∈ principalGradeSubmodule R i :=
    fun _ _ ↦ Submodule.zero_mem _
  rw [gradeProj_sum_of_mem
    (fun j hj ↦ mkdvZeroCurvatureGradePiece_mem_principalGradeSubmodule hN v₀ 0 hD hDx hj)]
  have hmem : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) 0 := by rw [Finset.mem_Icc]; omega
  simp only [hmem, ↓reduceIte]
  unfold mkdvZeroCurvatureGradePiece
  simp [mkdvLaxA0_def]

/-- **Non-zero vacuum parity selection theorem** (Section 2, eq. (20), lines 261–265):
if $v_0 \neq 0$ and $D_{\mathrm{vac}}^{(-N)} \in \mathcal{G}_{-N}$ is non-zero, then
$\left[v_0 h^{(0)}, D_{\mathrm{vac}}^{(-N)}\right] = 0$ holds if and only if $N$ is even. -/
theorem mkdv_nonzero_vacuum_lowest_grade_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {v₀ : R} (hv₀ : v₀ ≠ 0) {N : ℕ} {D : LoopMat R}
    (hD : D ∈ principalGradeSubmodule R (-(N : ℤ))) (hDne : D ≠ 0) :
    ⁅v₀ • hGen R 0, D⁆ = 0 ↔ Even N := by
  rw [lie_smul_hGen_zero_eq_zero_iff hv₀ hD hDne, Nat.even_iff]
  omega

/-- **Zero-vacuum parity selection theorem** (Section 2, eq. (21), lines 265–270):
if $v_0 = 0$ ($A_x^{\mathrm{vac}} = E^{(1)}$) and $D_{\mathrm{vac}}^{(-N)} \in \mathcal{G}_{-N}$ is
non-zero, then $\left[E^{(1)}, D_{\mathrm{vac}}^{(-N)}\right] = 0$ holds if and only if $N$ is odd
and $D_{\mathrm{vac}}^{(-N)} \in \mathcal{K}_E$ is a non-zero multiple of
$E^{(-N)} = E_\alpha^{((-N-1)/2)} + E_{-\alpha}^{((-N-1)/2 + 1)}$. -/
theorem mkdv_zero_vacuum_lowest_grade_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {N : ℕ} {D : LoopMat R}
    (hD : D ∈ principalGradeSubmodule R (-(N : ℤ))) (hDne : D ≠ 0) :
    ⁅eOne R, D⁆ = 0 ↔
      Odd N ∧ ∃ c : R, c ≠ 0 ∧ D = c • eOddKernelGen R ((-(N : ℤ) - 1) / 2) := by
  rw [lie_eOne_eq_zero_of_mem_principalGradeSubmodule_iff hD hDne]
  have hodd : (-(N : ℤ)) % 2 ≠ 0 ↔ Odd N := by
    rw [Nat.odd_iff]; omega
  rw [hodd]

/-! ### 6. Odd and Even 1-Soliton Solutions of the Negative mKdV Hierarchy (Equations (22)–(23)) -/

/-- Dispersion relation $\omega_{-2n+1} = 2 k^{-2n+1}$ for the odd negative mKdV sub-hierarchy
(eq. (22)). -/
def mkdvOddDispersion (n : ℕ) (k : ℝ) : ℝ :=
  2 * k ^ (-(2 * (n : ℤ)) + 1)

@[simp]
theorem mkdvOddDispersion_one (k : ℝ) : mkdvOddDispersion 1 k = 2 * k⁻¹ := by
  simp [mkdvOddDispersion]

/-- Exponential phase factor $E(x, t) = \beta e^{2 k x + \omega_{-2n+1} t_{-2n+1}}$ of the odd
negative mKdV 1-soliton (eq. (22)). -/
def mkdvOddSolitonExp (n : ℕ) (k β x t : ℝ) : ℝ :=
  β * Real.exp (2 * k * x + mkdvOddDispersion n k * t)

/-- Logarithmic potential
$\phi(x, t_{-2n+1}) = \ln\left(\frac{1 - E(x, t_{-2n+1})}{1 + E(x, t_{-2n+1})}\right)$ of the odd
negative mKdV 1-soliton (eq. (22)). -/
def mkdvOddSolitonPhi (n : ℕ) (k β x t : ℝ) : ℝ :=
  Real.log ((1 - mkdvOddSolitonExp n k β x t) / (1 + mkdvOddSolitonExp n k β x t))

/-- The 1-soliton field $v(x, t_{-2n+1}) = \partial_x \phi(x, t_{-2n+1})$ for the odd negative
mKdV sub-hierarchy (eq. (22)). -/
def mkdvOddSolitonV (n : ℕ) (k β x t : ℝ) : ℝ :=
  deriv (fun y ↦ mkdvOddSolitonPhi n k β y t) x

/-- Closed-form expression $\frac{-4 k E}{1 - E^2}$ for the odd 1-soliton field (eq. (22)). -/
def mkdvOddSolitonVFormula (n : ℕ) (k β x t : ℝ) : ℝ :=
  -4 * k * mkdvOddSolitonExp n k β x t / (1 - mkdvOddSolitonExp n k β x t ^ 2)

theorem hasDerivAt_mkdvOddSolitonExp_x (n : ℕ) (k β x t : ℝ) :
    HasDerivAt (fun y ↦ mkdvOddSolitonExp n k β y t)
      (2 * k * mkdvOddSolitonExp n k β x t) x := by
  unfold mkdvOddSolitonExp
  have hlin : HasDerivAt (fun y ↦ 2 * k * y + mkdvOddDispersion n k * t) (2 * k) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * k)).add_const (mkdvOddDispersion n k * t)
  convert hlin.exp.const_mul β using 1; ring

theorem hasDerivAt_mkdvOddSolitonExp_t (n : ℕ) (k β x t : ℝ) :
    HasDerivAt (fun s ↦ mkdvOddSolitonExp n k β x s)
      (mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t) t := by
  unfold mkdvOddSolitonExp
  have hlin : HasDerivAt (fun s ↦ 2 * k * x + mkdvOddDispersion n k * s)
      (mkdvOddDispersion n k) t := by
    simpa using ((hasDerivAt_id t).const_mul (mkdvOddDispersion n k)).const_add (2 * k * x)
  convert hlin.exp.const_mul β using 1; ring

private lemma exp_two_mul_log {r : ℝ} (hr : 0 < r) :
    Real.exp (2 * Real.log r) = r ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log hr, sq]

private lemma exp_neg_two_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(2 * Real.log (a / b))) = (b / a) ^ 2 := by
  rw [Real.exp_neg, exp_two_mul_log (div_pos ha hb), ← inv_pow, inv_div]

theorem hasDerivAt_mkdvOddSolitonPhi {n : ℕ} {k β x t : ℝ}
    (hE : |mkdvOddSolitonExp n k β x t| < 1) :
    HasDerivAt (fun y ↦ mkdvOddSolitonPhi n k β y t)
      (mkdvOddSolitonVFormula n k β x t) x := by
  unfold mkdvOddSolitonPhi mkdvOddSolitonVFormula
  have hdE := hasDerivAt_mkdvOddSolitonExp_x n k β x t
  rcases abs_lt.mp hE with ⟨hE_gt, hE_lt⟩
  have h1mE : 0 < 1 - mkdvOddSolitonExp n k β x t := by linarith
  have h1pE : 0 < 1 + mkdvOddSolitonExp n k β x t := by linarith
  have hnum : HasDerivAt (fun y ↦ 1 - mkdvOddSolitonExp n k β y t)
      (-2 * k * mkdvOddSolitonExp n k β x t) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub hdE using 1; ring
  have hden : HasDerivAt (fun y ↦ 1 + mkdvOddSolitonExp n k β y t)
      (2 * k * mkdvOddSolitonExp n k β x t) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add hdE using 1; ring
  have hdiv : HasDerivAt
      (fun y ↦ (1 - mkdvOddSolitonExp n k β y t) / (1 + mkdvOddSolitonExp n k β y t))
      ((-2 * k * mkdvOddSolitonExp n k β x t * (1 + mkdvOddSolitonExp n k β x t) -
        (1 - mkdvOddSolitonExp n k β x t) * (2 * k * mkdvOddSolitonExp n k β x t)) /
        (1 + mkdvOddSolitonExp n k β x t) ^ 2) x :=
    hnum.div hden (ne_of_gt h1pE)
  convert hdiv.log (ne_of_gt (div_pos h1mE h1pE)) using 1
  set E := mkdvOddSolitonExp n k β x t
  have h1mE_ne : 1 - E ≠ 0 := ne_of_gt h1mE
  have h1pE_ne : 1 + E ≠ 0 := ne_of_gt h1pE
  have hfac : 1 - E ^ 2 = (1 - E) * (1 + E) := by ring
  rw [hfac]
  field_simp [h1mE_ne, h1pE_ne]
  ring

theorem mkdvOddSolitonV_eq_formula {n : ℕ} {k β x t : ℝ}
    (hE : |mkdvOddSolitonExp n k β x t| < 1) :
    mkdvOddSolitonV n k β x t = mkdvOddSolitonVFormula n k β x t :=
  (hasDerivAt_mkdvOddSolitonPhi hE).deriv

theorem hasDerivAt_mkdvOddSolitonV_t {n : ℕ} {k β x t : ℝ}
    (hE : |mkdvOddSolitonExp n k β x t| < 1) :
    HasDerivAt (fun s ↦ mkdvOddSolitonV n k β x s)
      (-4 * k * mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t *
        (1 + mkdvOddSolitonExp n k β x t ^ 2) /
        (1 - mkdvOddSolitonExp n k β x t ^ 2) ^ 2) t := by
  have hdE := hasDerivAt_mkdvOddSolitonExp_t n k β x t
  rcases abs_lt.mp hE with ⟨hE_gt, hE_lt⟩
  have h1mE2 : 1 - mkdvOddSolitonExp n k β x t ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun s ↦ -4 * k * mkdvOddSolitonExp n k β x s)
      (-4 * k * (mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t)) t :=
    hdE.const_mul (-4 * k)
  have hden : HasDerivAt (fun s ↦ 1 - mkdvOddSolitonExp n k β x s ^ 2)
      (-(2 * mkdvOddSolitonExp n k β x t *
        (mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t))) t := by
    have hsq : HasDerivAt (fun s ↦ mkdvOddSolitonExp n k β x s ^ 2)
        (2 * mkdvOddSolitonExp n k β x t *
          (mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t)) t := by
      convert hdE.mul hdE using 1
      · ext s; exact sq _
      · ring
    convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1; ring
  have hdiv : HasDerivAt (fun s ↦ mkdvOddSolitonVFormula n k β x s)
      (-4 * k * mkdvOddDispersion n k * mkdvOddSolitonExp n k β x t *
        (1 + mkdvOddSolitonExp n k β x t ^ 2) /
        (1 - mkdvOddSolitonExp n k β x t ^ 2) ^ 2) t := by
    unfold mkdvOddSolitonVFormula
    convert hnum.div hden h1mE2 using 1
    congr 1; ring
  have hev_lt : ∀ᶠ s in 𝓝 t, |mkdvOddSolitonExp n k β x s| < 1 :=
    hdE.continuousAt.abs.eventually (gt_mem_nhds hE)
  exact hdiv.congr_of_eventuallyEq (hev_lt.mono fun _ hs ↦ mkdvOddSolitonV_eq_formula hs)

/-- **Verification of the $n = 1$ odd 1-soliton solution** (Section 2, eqs. (15) and (22)): for
$n = 1$ and $k \neq 0$, the odd 1-soliton satisfies
`SinhGordonEq` on the domain $|E(x, t)| < 1$. -/
theorem sinhGordonEq_mkdvOddSoliton_one {k β x t : ℝ} (hk : k ≠ 0)
    (hE : |mkdvOddSolitonExp 1 k β x t| < 1) :
    SinhGordonEq (deriv (fun s ↦ mkdvOddSolitonV 1 k β x s) t)
      (mkdvOddSolitonPhi 1 k β x t) := by
  rw [sinhGordonEq_iff, (hasDerivAt_mkdvOddSolitonV_t hE).deriv, mkdvOddDispersion_one]
  unfold mkdvOddSolitonPhi
  set E := mkdvOddSolitonExp 1 k β x t
  rcases abs_lt.mp hE with ⟨hE_gt, hE_lt⟩
  have h1mE : 0 < 1 - E := by linarith
  have h1pE : 0 < 1 + E := by linarith
  have hneg : -2 * Real.log ((1 - E) / (1 + E)) = -(2 * Real.log ((1 - E) / (1 + E))) := by ring
  rw [exp_two_mul_log (div_pos h1mE h1pE), hneg, exp_neg_two_mul_log h1mE h1pE, div_pow, div_pow]
  have h1mE_ne : 1 - E ≠ 0 := ne_of_gt h1mE
  have h1pE_ne : 1 + E ≠ 0 := ne_of_gt h1pE
  have hfac : 1 - E ^ 2 = (1 - E) * (1 + E) := by ring
  rw [hfac]
  field_simp [hk, h1mE_ne, h1pE_ne]
  ring

/-- Dispersion relation $\omega_{-2n} = \frac{2k}{v_0 (k^2 - v_0^2)^n}$ for the even negative mKdV
sub-hierarchy with non-zero vacuum $v_0 \neq 0$ (eq. (23)). -/
def mkdvEvenDispersion (n : ℕ) (v₀ k : ℝ) : ℝ :=
  2 * k / (v₀ * (k ^ 2 - v₀ ^ 2) ^ n)

@[simp]
theorem mkdvEvenDispersion_one (v₀ k : ℝ) :
    mkdvEvenDispersion 1 v₀ k = 2 * k / (v₀ * (k ^ 2 - v₀ ^ 2)) := by
  simp [mkdvEvenDispersion]

/-- Exponential phase factor $E(x, t) = \beta e^{2kx + \omega_{-2n} t_{-2n}}$ of the even negative
mKdV 1-soliton (eq. (23)). -/
def mkdvEvenSolitonExp (n : ℕ) (v₀ k β x t : ℝ) : ℝ :=
  β * Real.exp (2 * k * x + mkdvEvenDispersion n v₀ k * t)

/-- Logarithmic potential
$\phi(x, t_{-2n}) = v_0 x + \ln\left(\frac{1 + (v_0 - k) E(x, t_{-2n})}
{1 + (v_0 + k) E(x, t_{-2n})}\right)$ of the even negative mKdV 1-soliton (eq. (23)). -/
def mkdvEvenSolitonPhi (n : ℕ) (v₀ k β x t : ℝ) : ℝ :=
  v₀ * x + Real.log ((1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) /
    (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t))

/-- The 1-soliton field $v(x, t_{-2n}) = \partial_x \phi(x, t_{-2n})$ for the even negative mKdV
sub-hierarchy (eq. (23)). -/
def mkdvEvenSolitonV (n : ℕ) (v₀ k β x t : ℝ) : ℝ :=
  deriv (fun y ↦ mkdvEvenSolitonPhi n v₀ k β y t) x

/-- Closed-form expression
$v(x, t_{-2n}) = v_0 - \frac{4 k^2 E}{(1 + (v_0 - k) E)(1 + (v_0 + k) E)}$ for the even 1-soliton
field (eq. (23)). -/
def mkdvEvenSolitonVFormula (n : ℕ) (v₀ k β x t : ℝ) : ℝ :=
  v₀ - 4 * k ^ 2 * mkdvEvenSolitonExp n v₀ k β x t /
    ((1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
      (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t))

theorem hasDerivAt_mkdvEvenSolitonExp_x (n : ℕ) (v₀ k β x t : ℝ) :
    HasDerivAt (fun y ↦ mkdvEvenSolitonExp n v₀ k β y t)
      (2 * k * mkdvEvenSolitonExp n v₀ k β x t) x := by
  unfold mkdvEvenSolitonExp
  have hlin : HasDerivAt (fun y ↦ 2 * k * y + mkdvEvenDispersion n v₀ k * t) (2 * k) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * k)).add_const (mkdvEvenDispersion n v₀ k * t)
  convert hlin.exp.const_mul β using 1; ring

theorem hasDerivAt_mkdvEvenSolitonExp_t (n : ℕ) (v₀ k β x t : ℝ) :
    HasDerivAt (fun s ↦ mkdvEvenSolitonExp n v₀ k β x s)
      (mkdvEvenDispersion n v₀ k * mkdvEvenSolitonExp n v₀ k β x t) t := by
  unfold mkdvEvenSolitonExp
  have hlin : HasDerivAt (fun s ↦ 2 * k * x + mkdvEvenDispersion n v₀ k * s)
      (mkdvEvenDispersion n v₀ k) t := by
    simpa using ((hasDerivAt_id t).const_mul (mkdvEvenDispersion n v₀ k)).const_add (2 * k * x)
  convert hlin.exp.const_mul β using 1; ring

theorem hasDerivAt_mkdvEvenSolitonPhi {n : ℕ} {v₀ k β x t : ℝ}
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) :
    HasDerivAt (fun y ↦ mkdvEvenSolitonPhi n v₀ k β y t)
      (mkdvEvenSolitonVFormula n v₀ k β x t) x := by
  unfold mkdvEvenSolitonPhi mkdvEvenSolitonVFormula
  have hdE := hasDerivAt_mkdvEvenSolitonExp_x n v₀ k β x t
  have hnum : HasDerivAt (fun y ↦ 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β y t)
      ((v₀ - k) * (2 * k * mkdvEvenSolitonExp n v₀ k β x t)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hdE.const_mul (v₀ - k)) using 1; ring
  have hden : HasDerivAt (fun y ↦ 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β y t)
      ((v₀ + k) * (2 * k * mkdvEvenSolitonExp n v₀ k β x t)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hdE.const_mul (v₀ + k)) using 1; ring
  have hdiv : HasDerivAt
      (fun y ↦ (1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β y t) /
        (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β y t))
      (((v₀ - k) * (2 * k * mkdvEvenSolitonExp n v₀ k β x t) *
          (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) -
        (1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
          ((v₀ + k) * (2 * k * mkdvEvenSolitonExp n v₀ k β x t))) /
        (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) ^ 2) x :=
    hnum.div hden (ne_of_gt hplus)
  have hlog := hdiv.log (ne_of_gt (div_pos hminus hplus))
  have hvx : HasDerivAt (fun y ↦ v₀ * y) v₀ x := by
    simpa using (hasDerivAt_id x).const_mul v₀
  convert hvx.add hlog using 1
  set E := mkdvEvenSolitonExp n v₀ k β x t
  have hm_ne : 1 + (v₀ - k) * E ≠ 0 := ne_of_gt hminus
  have hp_ne : 1 + (v₀ + k) * E ≠ 0 := ne_of_gt hplus
  field_simp [hm_ne, hp_ne]
  ring

theorem mkdvEvenSolitonV_eq_formula {n : ℕ} {v₀ k β x t : ℝ}
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) :
    mkdvEvenSolitonV n v₀ k β x t = mkdvEvenSolitonVFormula n v₀ k β x t :=
  (hasDerivAt_mkdvEvenSolitonPhi hminus hplus).deriv

/-- Closed-form antiderivative
$I_+(x, t) = d^{-1}(e^{2\phi}) = e^{2 v_0 x}\left(\frac{1}{2 v_0} -
\frac{2 k E}{(v_0 + k)(1 + (v_0 + k) E)}\right)$ for the $n = 1$ even 1-soliton. -/
def mkdvEvenSolitonIpos (v₀ k β x t : ℝ) : ℝ :=
  Real.exp (2 * v₀ * x) *
    (1 / (2 * v₀) - 2 * k * mkdvEvenSolitonExp 1 v₀ k β x t /
      ((v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t)))

/-- Closed-form antiderivative
$I_-(x, t) = d^{-1}(e^{-2\phi}) = e^{-2 v_0 x}\left(-\frac{1}{2 v_0} -
\frac{2 k E}{(v_0 - k)(1 + (v_0 - k) E)}\right)$ for the $n = 1$ even 1-soliton. -/
def mkdvEvenSolitonIneg (v₀ k β x t : ℝ) : ℝ :=
  Real.exp (-2 * v₀ * x) *
    (-1 / (2 * v₀) - 2 * k * mkdvEvenSolitonExp 1 v₀ k β x t /
      ((v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)))

theorem hasDerivAt_mkdvEvenSolitonIpos {v₀ k β x t : ℝ}
    (hv₀ : v₀ ≠ 0) (hvk : v₀ + k ≠ 0)
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t) :
    HasDerivAt (fun y ↦ mkdvEvenSolitonIpos v₀ k β y t)
      (Real.exp (2 * mkdvEvenSolitonPhi 1 v₀ k β x t)) x := by
  unfold mkdvEvenSolitonIpos mkdvEvenSolitonPhi
  have hdE := hasDerivAt_mkdvEvenSolitonExp_x 1 v₀ k β x t
  have hexp : HasDerivAt (fun y ↦ Real.exp (2 * v₀ * y))
      (2 * v₀ * Real.exp (2 * v₀ * x)) x := by
    have hlin : HasDerivAt (fun y ↦ 2 * v₀ * y) (2 * v₀) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * v₀)
    convert hlin.exp using 1; ring
  have hnum : HasDerivAt (fun y ↦ 2 * k * mkdvEvenSolitonExp 1 v₀ k β y t)
      (2 * k * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)) x := hdE.const_mul (2 * k)
  have hden : HasDerivAt
      (fun y ↦ (v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β y t))
      ((v₀ + k) * ((v₀ + k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t))) x := by
    have hinner : HasDerivAt (fun y ↦ 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β y t)
        ((v₀ + k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add (hdE.const_mul (v₀ + k)) using 1; ring
    exact hinner.const_mul (v₀ + k)
  have hp_ne : 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t ≠ 0 := ne_of_gt hplus
  have hden_ne : (v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t) ≠ 0 :=
    mul_ne_zero hvk hp_ne
  have hfrac : HasDerivAt
      (fun y ↦ 1 / (2 * v₀) - 2 * k * mkdvEvenSolitonExp 1 v₀ k β y t /
        ((v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β y t)))
      (0 - (2 * k * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t) *
          ((v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t)) -
        2 * k * mkdvEvenSolitonExp 1 v₀ k β x t *
          ((v₀ + k) * ((v₀ + k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)))) /
        ((v₀ + k) * (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t)) ^ 2) x :=
    (hasDerivAt_const x (1 / (2 * v₀))).sub (hnum.div hden hden_ne)
  convert hexp.mul hfrac using 1
  have hsplit :
      2 * (v₀ * x + Real.log ((1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t) /
          (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t))) =
        2 * v₀ * x + 2 * Real.log ((1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t) /
          (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t)) := by ring
  rw [hsplit, Real.exp_add, exp_two_mul_log (div_pos hminus hplus), div_pow, mul_pow]
  set Apos := 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t
  have h2v : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  field_simp [hv₀, h2v, hvk, hp_ne]
  dsimp only [Apos]
  ring

theorem hasDerivAt_mkdvEvenSolitonIneg {v₀ k β x t : ℝ}
    (hv₀ : v₀ ≠ 0) (hvmk : v₀ - k ≠ 0)
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t) :
    HasDerivAt (fun y ↦ mkdvEvenSolitonIneg v₀ k β y t)
      (Real.exp (-2 * mkdvEvenSolitonPhi 1 v₀ k β x t)) x := by
  unfold mkdvEvenSolitonIneg mkdvEvenSolitonPhi
  have hdE := hasDerivAt_mkdvEvenSolitonExp_x 1 v₀ k β x t
  have hexp : HasDerivAt (fun y ↦ Real.exp (-2 * v₀ * y))
      (-2 * v₀ * Real.exp (-2 * v₀ * x)) x := by
    have hlin : HasDerivAt (fun y ↦ -2 * v₀ * y) (-2 * v₀) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * v₀)
    convert hlin.exp using 1; ring
  have hnum : HasDerivAt (fun y ↦ 2 * k * mkdvEvenSolitonExp 1 v₀ k β y t)
      (2 * k * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)) x := hdE.const_mul (2 * k)
  have hden : HasDerivAt
      (fun y ↦ (v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β y t))
      ((v₀ - k) * ((v₀ - k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t))) x := by
    have hinner : HasDerivAt (fun y ↦ 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β y t)
        ((v₀ - k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add (hdE.const_mul (v₀ - k)) using 1; ring
    exact hinner.const_mul (v₀ - k)
  have hm_ne : 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t ≠ 0 := ne_of_gt hminus
  have hden_ne : (v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t) ≠ 0 :=
    mul_ne_zero hvmk hm_ne
  have hfrac : HasDerivAt
      (fun y ↦ -1 / (2 * v₀) - 2 * k * mkdvEvenSolitonExp 1 v₀ k β y t /
        ((v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β y t)))
      (0 - (2 * k * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t) *
          ((v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)) -
        2 * k * mkdvEvenSolitonExp 1 v₀ k β x t *
          ((v₀ - k) * ((v₀ - k) * (2 * k * mkdvEvenSolitonExp 1 v₀ k β x t)))) /
        ((v₀ - k) * (1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)) ^ 2) x :=
    (hasDerivAt_const x (-1 / (2 * v₀))).sub (hnum.div hden hden_ne)
  convert hexp.mul hfrac using 1
  have hsplit :
      -2 * (v₀ * x + Real.log ((1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t) /
          (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t))) =
        -2 * v₀ * x + -(2 * Real.log ((1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t) /
          (1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t))) := by ring
  rw [hsplit, Real.exp_add, exp_neg_two_mul_log hminus hplus, div_pow, mul_pow]
  set Aminus := 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t
  have h2v : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  field_simp [hv₀, h2v, hvmk, hm_ne]
  dsimp only [Aminus]
  ring

theorem hasDerivAt_mkdvEvenSolitonV_t {n : ℕ} {v₀ k β x t : ℝ}
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) :
    HasDerivAt (fun s ↦ mkdvEvenSolitonV n v₀ k β x s)
      (-4 * k ^ 2 * mkdvEvenDispersion n v₀ k * mkdvEvenSolitonExp n v₀ k β x t *
        (1 + (k ^ 2 - v₀ ^ 2) * mkdvEvenSolitonExp n v₀ k β x t ^ 2) /
        ((1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
          (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t)) ^ 2) t := by
  have hdE := hasDerivAt_mkdvEvenSolitonExp_t n v₀ k β x t
  set ω := mkdvEvenDispersion n v₀ k
  have hnum : HasDerivAt (fun s ↦ 4 * k ^ 2 * mkdvEvenSolitonExp n v₀ k β x s)
      (4 * k ^ 2 * (ω * mkdvEvenSolitonExp n v₀ k β x t)) t := hdE.const_mul (4 * k ^ 2)
  have hm : HasDerivAt (fun s ↦ 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x s)
      ((v₀ - k) * (ω * mkdvEvenSolitonExp n v₀ k β x t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (hdE.const_mul (v₀ - k)) using 1; ring
  have hp : HasDerivAt (fun s ↦ 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x s)
      ((v₀ + k) * (ω * mkdvEvenSolitonExp n v₀ k β x t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add (hdE.const_mul (v₀ + k)) using 1; ring
  have hden : HasDerivAt
      (fun s ↦ (1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x s) *
        (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x s))
      ((v₀ - k) * (ω * mkdvEvenSolitonExp n v₀ k β x t) *
          (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) +
        (1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
          ((v₀ + k) * (ω * mkdvEvenSolitonExp n v₀ k β x t))) t :=
    hm.mul hp
  have hden_ne :
      (1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
        (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t) ≠ 0 :=
    mul_ne_zero (ne_of_gt hminus) (ne_of_gt hplus)
  have hdiv : HasDerivAt (fun s ↦ mkdvEvenSolitonVFormula n v₀ k β x s)
      (-4 * k ^ 2 * ω * mkdvEvenSolitonExp n v₀ k β x t *
        (1 + (k ^ 2 - v₀ ^ 2) * mkdvEvenSolitonExp n v₀ k β x t ^ 2) /
        ((1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x t) *
          (1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x t)) ^ 2) t := by
    unfold mkdvEvenSolitonVFormula
    convert (hasDerivAt_const t v₀).sub (hnum.div hden hden_ne) using 1
    rw [zero_sub, ← neg_div]
    congr 1; ring
  have hev_m : ∀ᶠ s in 𝓝 t, 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp n v₀ k β x s :=
    hm.continuousAt.eventually (lt_mem_nhds hminus)
  have hev_p : ∀ᶠ s in 𝓝 t, 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp n v₀ k β x s :=
    hp.continuousAt.eventually (lt_mem_nhds hplus)
  have hev_eq : (fun s ↦ mkdvEvenSolitonV n v₀ k β x s) =ᶠ[𝓝 t]
      (fun s ↦ mkdvEvenSolitonVFormula n v₀ k β x s) := by
    filter_upwards [hev_m, hev_p] with s hsm hsp
    exact mkdvEvenSolitonV_eq_formula hsm hsp
  exact hdiv.congr_of_eventuallyEq hev_eq

/-- **Verification of the $n = 1$ even 1-soliton solution** (Section 2, eqs. (17) and (23)): for
$n = 1$, $v_0 \neq 0$, and $k^2 \neq v_0^2$, the even
1-soliton $\phi(x, t) = v_0 x + \ln\left(\frac{1 + (v_0 - k) E}{1 + (v_0 + k) E}\right)$ with
closed-form antiderivatives `mkdvEvenSolitonIpos` and `mkdvEvenSolitonIneg` satisfies the $N = 2$
nonlocal equation of motion `MkdVNegTwoEq`. -/
theorem mkdvNegTwoEq_mkdvEvenSoliton_one {v₀ k β x t : ℝ}
    (hv₀ : v₀ ≠ 0) (hk_ne : k ^ 2 - v₀ ^ 2 ≠ 0)
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t) :
    MkdVNegTwoEq (deriv (fun s ↦ mkdvEvenSolitonV 1 v₀ k β x s) t)
      (mkdvEvenSolitonPhi 1 v₀ k β x t)
      (mkdvEvenSolitonIpos v₀ k β x t)
      (mkdvEvenSolitonIneg v₀ k β x t) := by
  rw [mkdVNegTwoEq_iff, (hasDerivAt_mkdvEvenSolitonV_t hminus hplus).deriv,
    mkdvEvenDispersion_one]
  unfold mkdvEvenSolitonPhi mkdvEvenSolitonIpos mkdvEvenSolitonIneg
  set E := mkdvEvenSolitonExp 1 v₀ k β x t
  have hfac_kv : k ^ 2 - v₀ ^ 2 = -(v₀ - k) * (v₀ + k) := by ring
  have hvmk : v₀ - k ≠ 0 := by
    intro h; apply hk_ne; rw [hfac_kv, h, neg_zero, zero_mul]
  have hvk : v₀ + k ≠ 0 := by
    intro h; apply hk_ne; rw [hfac_kv, h, mul_zero]
  have hexp_pos :
      Real.exp (2 * (v₀ * x + Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)))) =
        Real.exp (2 * v₀ * x) * ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)) ^ 2 := by
    have hsplit :
        2 * (v₀ * x + Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E))) =
          2 * v₀ * x + 2 * Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)) := by ring
    rw [hsplit, Real.exp_add, exp_two_mul_log (div_pos hminus hplus)]
  have hexp_neg :
      Real.exp (-2 * (v₀ * x + Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)))) =
        Real.exp (-2 * v₀ * x) * ((1 + (v₀ + k) * E) / (1 + (v₀ - k) * E)) ^ 2 := by
    have hsplit :
        -2 * (v₀ * x + Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E))) =
          -2 * v₀ * x + -(2 * Real.log ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E))) := by ring
    rw [hsplit, Real.exp_add, exp_neg_two_mul_log hminus hplus]
  rw [hexp_pos, hexp_neg]
  have hcancel_exp1 : Real.exp (-2 * v₀ * x) * Real.exp (2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hcancel_exp2 : Real.exp (2 * v₀ * x) * Real.exp (-2 * v₀ * x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hprod1 :
      Real.exp (-2 * v₀ * x) * ((1 + (v₀ + k) * E) / (1 + (v₀ - k) * E)) ^ 2 *
        (Real.exp (2 * v₀ * x) *
          (1 / (2 * v₀) - 2 * k * E / ((v₀ + k) * (1 + (v₀ + k) * E)))) =
        ((1 + (v₀ + k) * E) / (1 + (v₀ - k) * E)) ^ 2 *
          (1 / (2 * v₀) - 2 * k * E / ((v₀ + k) * (1 + (v₀ + k) * E))) := by
    linear_combination
      ((1 + (v₀ + k) * E) / (1 + (v₀ - k) * E)) ^ 2 *
        (1 / (2 * v₀) - 2 * k * E / ((v₀ + k) * (1 + (v₀ + k) * E))) * hcancel_exp1
  have hprod2 :
      Real.exp (2 * v₀ * x) * ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)) ^ 2 *
        (Real.exp (-2 * v₀ * x) *
          (-1 / (2 * v₀) - 2 * k * E / ((v₀ - k) * (1 + (v₀ - k) * E)))) =
        ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)) ^ 2 *
          (-1 / (2 * v₀) - 2 * k * E / ((v₀ - k) * (1 + (v₀ - k) * E))) := by
    linear_combination
      ((1 + (v₀ - k) * E) / (1 + (v₀ + k) * E)) ^ 2 *
        (-1 / (2 * v₀) - 2 * k * E / ((v₀ - k) * (1 + (v₀ - k) * E))) * hcancel_exp2
  rw [hprod1, hprod2, div_pow, div_pow, mul_pow, hfac_kv]
  have hm_ne : 1 + (v₀ - k) * E ≠ 0 := ne_of_gt hminus
  have hp_ne : 1 + (v₀ + k) * E ≠ 0 := ne_of_gt hplus
  have h2v : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  field_simp [hv₀, h2v, hvmk, hvk, hm_ne, hp_ne]
  ring

end Papers.arxiv_2312_14349

end
