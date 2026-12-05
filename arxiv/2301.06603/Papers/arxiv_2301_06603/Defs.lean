module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Bakherad, Monire Hajmohamadi,
   Rahmatollah Lashkaripour, Satyajit Sahoo, "Some extensions of Berezin number inequalities on
   operators", arXiv:2301.06603, https://arxiv.org/abs/2301.06603. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Definitions and Preliminaries for Berezin Number Inequalities (`arXiv:2301.06603`)

This module formalizes Section 1 ("Introduction and preliminaries") and the Section 3 preliminary
definitions of Bakherad, Hajmohamadi, Lashkaripour, and Sahoo, *Some extensions of Berezin number
inequalities on operators* (`arXiv:2301.06603v1`):

* Reproducing kernel vectors `reproducingKernelVec` and normalized reproducing kernels
  `normalizedKernel` on a functional Hilbert space `[RKHS ℂ H Ω ℂ]`.
* Berezin symbol `berezinSymbol`, Berezin set `berezinSet`, Berezin number `berezinNumber`, and
  Berezin norm `berezinNorm` for bounded linear operators `A : H →L[ℂ] H`, together with their
  fundamental properties (`berezinNumber_smul`, `berezinNumber_add_le`,
  `berezinNumber_le_numericalRadius`, `berezinNumber_le_opNorm`).
* Direct-sum point evaluations `prodEval`, product reproducing kernel vectors `prodKernelVec`,
  normalized product reproducing kernels `prodNormalizedKernel`, and block Berezin symbol/set/number
  (`blockBerezinSymbol`, `blockBerezinSet`, `blockBerezinNumber`) on `WithLp 2 (H₁ × H₂)` for
  $2 \times 2$ operator matrices `ContinuousLinearMap.blockOp S X Y R`.
* Operator real part `realPart` and generalized Aluthge transform `aluthgeTransform`
  ($\tilde{T}_t = |T|^t U |T|^{1-t}$).
* Scalar Young-type and power-mean inequalities from Section 1 (Eq. (1.2)) and Section 3
  (Eqs. (3.7)–(3.8)).
* Scoped canonical finite-dimensional functional Hilbert space structure on
  `EuclideanSpace ℂ (Fin n)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06603

open scoped ComplexConjugate ENNReal InnerProductSpace Real
open ContinuousLinearMap

/-! ### 1. Reproducing Kernels and Berezin Number on a Functional Hilbert Space -/

/-- The reproducing kernel vector $k_\lambda \in \mathcal{H}$ at $\lambda \in \Omega$ in a
functional Hilbert space `[RKHS ℂ H Ω ℂ]`, satisfying $f(\lambda) = \langle k_\lambda, f \rangle$.
-/
def reproducingKernelVec (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ] (x : Ω) : H :=
  RKHS.kerFun H x (1 : ℂ)

/-- The normalized reproducing kernel $\hat{k}_\lambda = \|k_\lambda\|^{-1} k_\lambda$ at
$\lambda \in \Omega$. -/
def normalizedKernel (H : Type*) {Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ] (x : Ω) : H :=
  (‖reproducingKernelVec H x‖⁻¹ : ℝ) • reproducingKernelVec H x

section SingleSpace

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H Ω ℂ]

/-- Unfolding lemma for `reproducingKernelVec`. -/
theorem reproducingKernelVec_def (x : Ω) :
    reproducingKernelVec H x = RKHS.kerFun H x (1 : ℂ) := by rfl

/-- The reproducing kernel vector at `x` is the Riesz representer `(RKHS.eval H x).adjoint 1`. -/
theorem reproducingKernelVec_eq_adjoint_eval (x : Ω) :
    reproducingKernelVec H x = (RKHS.eval H x).adjoint (1 : ℂ) := by
  rw [reproducingKernelVec_def, RKHS.kerFun_eq_adjoint_eval]

/-- Reproducing property (Mathlib inner-product convention, conjugate-linear in first argument):
$\langle k_\lambda, f \rangle = f(\lambda)$. -/
@[simp]
theorem inner_reproducingKernelVec_left (x : Ω) (f : H) :
    ⟪reproducingKernelVec H x, f⟫_ℂ = f x := by
  rw [reproducingKernelVec_def, RKHS.kerFun_inner]
  simp [RCLike.inner_apply]

/-- Reproducing property with the kernel in the second argument:
$\langle f, k_\lambda \rangle = \overline{f(\lambda)}$. -/
@[simp]
theorem inner_reproducingKernelVec_right (f : H) (x : Ω) :
    ⟪f, reproducingKernelVec H x⟫_ℂ = star (f x) := by
  rw [reproducingKernelVec_def, RKHS.inner_kerFun]
  simp [RCLike.inner_apply]

/-- Unfolding lemma for `normalizedKernel`. -/
theorem normalizedKernel_def (x : Ω) :
    normalizedKernel H x = (‖reproducingKernelVec H x‖⁻¹ : ℝ) • reproducingKernelVec H x := by rfl

/-- When $k_\lambda \ne 0$, the normalized reproducing kernel has unit norm. -/
theorem norm_normalizedKernel_eq_one {x : Ω} (hx : reproducingKernelVec H x ≠ 0) :
    ‖normalizedKernel H x‖ = 1 := by
  rw [normalizedKernel_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- When $k_\lambda = 0$, the normalized reproducing kernel is `0`. -/
theorem normalizedKernel_eq_zero_of_eq_zero {x : Ω} (hx : reproducingKernelVec H x = 0) :
    normalizedKernel H x = 0 := by
  rw [normalizedKernel_def, hx, smul_zero]

/-- For every $\lambda \in \Omega$, $\|\hat{k}_\lambda\| \le 1$. -/
theorem norm_normalizedKernel_le_one (x : Ω) :
    ‖normalizedKernel H x‖ ≤ 1 := by
  by_cases hx : reproducingKernelVec H x = 0
  · rw [normalizedKernel_eq_zero_of_eq_zero hx, norm_zero]
    exact zero_le_one
  · rw [norm_normalizedKernel_eq_one hx]

/-- The norm of $\hat{k}_\lambda$ is either `0` or `1`. -/
theorem norm_normalizedKernel_eq_zero_or_one (x : Ω) :
    ‖normalizedKernel H x‖ = 0 ∨ ‖normalizedKernel H x‖ = 1 := by
  by_cases hx : reproducingKernelVec H x = 0
  · left
    rw [normalizedKernel_eq_zero_of_eq_zero hx, norm_zero]
  · right
    exact norm_normalizedKernel_eq_one hx

/-- The Berezin symbol $\widetilde{A}(\lambda) = \langle \hat{k}_\lambda, A \hat{k}_\lambda \rangle$
(linear in $A$, matching the paper's $\langle A \hat{k}_\lambda, \hat{k}_\lambda \rangle$ under
Mathlib's inner-product convention) of a bounded linear operator $A \in \mathcal{B}(\mathcal{H})$
at $\lambda \in \Omega$. -/
def berezinSymbol (A : H →L[ℂ] H) (x : Ω) : ℂ :=
  ⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ

/-- Unfolding lemma for `berezinSymbol`. -/
theorem berezinSymbol_def (A : H →L[ℂ] H) (x : Ω) :
    berezinSymbol A x = ⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ := by rfl

/-- Evaluation of the Berezin symbol at `x`. -/
theorem berezinSymbol_apply (A : H →L[ℂ] H) (x : Ω) :
    berezinSymbol A x = ⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ := by rfl

/-- The Berezin set $\mathbf{Ber}(A) = \{\widetilde{A}(\lambda) : \lambda \in \Omega\}$. -/
def berezinSet (A : H →L[ℂ] H) : Set ℂ :=
  Set.range (berezinSymbol A)

/-- Unfolding lemma for `berezinSet`. -/
theorem berezinSet_def (A : H →L[ℂ] H) :
    berezinSet A = Set.range (berezinSymbol A) := by rfl

/-- Membership characterization for `berezinSet`. -/
@[simp]
theorem mem_berezinSet_iff {A : H →L[ℂ] H} {z : ℂ} :
    z ∈ berezinSet A ↔ ∃ x : Ω, berezinSymbol A x = z := by
  rw [berezinSet_def, Set.mem_range]

/-- Every value $\widetilde{A}(\lambda)$ lies in the Berezin set $\mathbf{Ber}(A)$. -/
theorem berezinSymbol_mem_berezinSet (A : H →L[ℂ] H) (x : Ω) :
    berezinSymbol A x ∈ berezinSet A :=
  mem_berezinSet_iff.mpr ⟨x, rfl⟩

/-- The Berezin number $\mathbf{ber}(A) = \sup\{|\widetilde{A}(\lambda)| : \lambda \in \Omega\}$.
-/
def berezinNumber (A : H →L[ℂ] H) : ℝ :=
  ⨆ x : Ω, ‖berezinSymbol A x‖

/-- Unfolding lemma for `berezinNumber`. -/
theorem berezinNumber_def (A : H →L[ℂ] H) :
    berezinNumber A = ⨆ x : Ω, ‖berezinSymbol A x‖ := by rfl

/-- The Berezin norm $\|A\|_{\mathrm{ber}} = \sup\{\|A \hat{k}_\lambda\| : \lambda \in \Omega\}$.
-/
def berezinNorm (A : H →L[ℂ] H) : ℝ :=
  ⨆ x : Ω, ‖A (normalizedKernel H x)‖

/-- Unfolding lemma for `berezinNorm`. -/
theorem berezinNorm_def (A : H →L[ℂ] H) :
    berezinNorm A = ⨆ x : Ω, ‖A (normalizedKernel H x)‖ := by rfl

/-- Pointwise bound $|\widetilde{A}(\lambda)| \le \|A\|$. -/
theorem norm_berezinSymbol_le_opNorm (A : H →L[ℂ] H) (x : Ω) :
    ‖berezinSymbol A x‖ ≤ ‖A‖ := by
  rw [berezinSymbol_apply]
  have h1 : ‖⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ‖ ≤
      ‖normalizedKernel H x‖ * ‖A (normalizedKernel H x)‖ :=
    norm_inner_le_norm _ _
  have h2 : ‖A (normalizedKernel H x)‖ ≤ ‖A‖ * ‖normalizedKernel H x‖ :=
    A.le_opNorm _
  have hk : ‖normalizedKernel H x‖ ≤ 1 := norm_normalizedKernel_le_one x
  calc ‖⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ‖
      ≤ ‖normalizedKernel H x‖ * (‖A‖ * ‖normalizedKernel H x‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ 1 * (‖A‖ * 1) := by gcongr
    _ = ‖A‖ := by ring

/-- Pointwise bound $\|A \hat{k}_\lambda\| \le \|A\|$. -/
theorem norm_apply_normalizedKernel_le_opNorm (A : H →L[ℂ] H) (x : Ω) :
    ‖A (normalizedKernel H x)‖ ≤ ‖A‖ := by
  calc ‖A (normalizedKernel H x)‖
      ≤ ‖A‖ * ‖normalizedKernel H x‖ := A.le_opNorm _
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (norm_normalizedKernel_le_one x) (norm_nonneg A)
    _ = ‖A‖ := mul_one _

/-- The family $\lambda \mapsto |\widetilde{A}(\lambda)|$ is bounded above by $\|A\|$. -/
theorem bddAbove_range_norm_berezinSymbol (A : H →L[ℂ] H) :
    BddAbove (Set.range fun x : Ω ↦ ‖berezinSymbol A x‖) :=
  ⟨‖A‖, by rintro _ ⟨x, rfl⟩; exact norm_berezinSymbol_le_opNorm A x⟩

/-- The family $\lambda \mapsto \|A \hat{k}_\lambda\|$ is bounded above by $\|A\|$. -/
theorem bddAbove_range_norm_apply_normalizedKernel (A : H →L[ℂ] H) :
    BddAbove (Set.range fun x : Ω ↦ ‖A (normalizedKernel H x)‖) :=
  ⟨‖A‖, by rintro _ ⟨x, rfl⟩; exact norm_apply_normalizedKernel_le_opNorm A x⟩

/-- Pointwise bound $|\widetilde{A}(\lambda)| \le \mathbf{ber}(A)$. -/
theorem norm_berezinSymbol_le_berezinNumber (A : H →L[ℂ] H) (x : Ω) :
    ‖berezinSymbol A x‖ ≤ berezinNumber A := by
  rw [berezinNumber_def]
  exact le_ciSup (bddAbove_range_norm_berezinSymbol A) x

/-- Pointwise bound $\|A \hat{k}_\lambda\| \le \|A\|_{\mathrm{ber}}$. -/
theorem norm_apply_normalizedKernel_le_berezinNorm (A : H →L[ℂ] H) (x : Ω) :
    ‖A (normalizedKernel H x)‖ ≤ berezinNorm A := by
  rw [berezinNorm_def]
  exact le_ciSup (bddAbove_range_norm_apply_normalizedKernel A) x

/-- Nonnegativity of the Berezin number: $0 \le \mathbf{ber}(A)$. -/
theorem berezinNumber_nonneg (A : H →L[ℂ] H) :
    0 ≤ berezinNumber A := by
  rw [berezinNumber_def]
  exact Real.iSup_nonneg fun x ↦ norm_nonneg (berezinSymbol A x)

/-- Nonnegativity of the Berezin norm: $0 \le \|A\|_{\mathrm{ber}}$. -/
theorem berezinNorm_nonneg (A : H →L[ℂ] H) :
    0 ≤ berezinNorm A := by
  rw [berezinNorm_def]
  exact Real.iSup_nonneg fun x ↦ norm_nonneg (A (normalizedKernel H x))

/-- Upper bound criterion for $\mathbf{ber}(A)$. -/
theorem berezinNumber_le_iff {A : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) :
    berezinNumber A ≤ c ↔ ∀ x : Ω, ‖berezinSymbol A x‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_berezinSymbol_le_berezinNumber A x).trans h, fun h ↦ ?_⟩
  rw [berezinNumber_def]
  exact Real.iSup_le h hc

/-- Upper bound criterion for $\|A\|_{\mathrm{ber}}$. -/
theorem berezinNorm_le_iff {A : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) :
    berezinNorm A ≤ c ↔ ∀ x : Ω, ‖A (normalizedKernel H x)‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_apply_normalizedKernel_le_berezinNorm A x).trans h, fun h ↦ ?_⟩
  rw [berezinNorm_def]
  exact Real.iSup_le h hc

/-- Section 1 property: $\mathbf{ber}(A) \le \|A\|$. -/
theorem berezinNumber_le_opNorm (A : H →L[ℂ] H) :
    berezinNumber A ≤ ‖A‖ :=
  (berezinNumber_le_iff (norm_nonneg A)).mpr (norm_berezinSymbol_le_opNorm A)

/-- $\|A\|_{\mathrm{ber}} \le \|A\|$. -/
theorem berezinNorm_le_opNorm (A : H →L[ℂ] H) :
    berezinNorm A ≤ ‖A‖ :=
  (berezinNorm_le_iff (norm_nonneg A)).mpr (norm_apply_normalizedKernel_le_opNorm A)

/-- $\mathbf{ber}(A) \le \|A\|_{\mathrm{ber}}$. -/
theorem berezinNumber_le_berezinNorm (A : H →L[ℂ] H) :
    berezinNumber A ≤ berezinNorm A := by
  refine (berezinNumber_le_iff (berezinNorm_nonneg A)).mpr fun x ↦ ?_
  calc ‖berezinSymbol A x‖
      ≤ ‖normalizedKernel H x‖ * ‖A (normalizedKernel H x)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖A (normalizedKernel H x)‖ :=
        mul_le_mul_of_nonneg_right (norm_normalizedKernel_le_one x) (norm_nonneg _)
    _ = ‖A (normalizedKernel H x)‖ := one_mul _
    _ ≤ berezinNorm A := norm_apply_normalizedKernel_le_berezinNorm A x

/-- Pointwise bound $|\widetilde{A}(\lambda)| \le w(A)$ by the numerical radius. -/
theorem norm_berezinSymbol_le_numericalRadius (A : H →L[ℂ] H) (x : Ω) :
    ‖berezinSymbol A x‖ ≤ A.numericalRadius := by
  rw [berezinSymbol_apply]
  calc ‖⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ‖
      ≤ A.numericalRadius * ‖normalizedKernel H x‖ ^ 2 :=
        A.norm_inner_apply_self_le_numericalRadius (normalizedKernel H x)
    _ ≤ A.numericalRadius * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) (norm_normalizedKernel_le_one (H := H) x))
          A.numericalRadius_nonneg
    _ = A.numericalRadius := mul_one _

/-- The Berezin number is bounded above by the numerical radius: $\mathbf{ber}(A) \le w(A)$. -/
theorem berezinNumber_le_numericalRadius (A : H →L[ℂ] H) :
    berezinNumber A ≤ A.numericalRadius :=
  (berezinNumber_le_iff A.numericalRadius_nonneg).mpr (norm_berezinSymbol_le_numericalRadius A)

/-- The Berezin symbol of `0` is `0`. -/
@[simp]
theorem berezinSymbol_zero (x : Ω) :
    berezinSymbol (0 : H →L[ℂ] H) x = 0 := by
  simp [berezinSymbol_apply]

/-- The Berezin number of `0` is `0`. -/
@[simp]
theorem berezinNumber_zero :
    berezinNumber (0 : H →L[ℂ] H) = 0 := by
  apply le_antisymm
  · rw [berezinNumber_le_iff le_rfl]
    intro x
    simp
  · exact berezinNumber_nonneg 0

/-- Linearity of the Berezin symbol under scalar multiplication:
$\widetilde{\alpha A}(\lambda) = \alpha \widetilde{A}(\lambda)$. -/
@[simp]
theorem berezinSymbol_smul (α : ℂ) (A : H →L[ℂ] H) (x : Ω) :
    berezinSymbol (α • A) x = α * berezinSymbol A x := by
  simp [berezinSymbol_apply, inner_smul_right]

/-- Additivity of the Berezin symbol:
$\widetilde{A + B}(\lambda) = \widetilde{A}(\lambda) + \widetilde{B}(\lambda)$. -/
@[simp]
theorem berezinSymbol_add (A B : H →L[ℂ] H) (x : Ω) :
    berezinSymbol (A + B) x = berezinSymbol A x + berezinSymbol B x := by
  simp [berezinSymbol_apply, inner_add_right]

/-- Berezin symbol of the adjoint: $\widetilde{A^*}(\lambda) = \overline{\widetilde{A}(\lambda)}$.
-/
@[simp]
theorem berezinSymbol_adjoint (A : H →L[ℂ] H) (x : Ω) :
    berezinSymbol A.adjoint x = star (berezinSymbol A x) := by
  rw [berezinSymbol_apply, adjoint_inner_right, ← inner_conj_symm, berezinSymbol_apply]
  rfl

/-- Symmetry of the Berezin number under adjoint: $\mathbf{ber}(A^*) = \mathbf{ber}(A)$. -/
@[simp]
theorem berezinNumber_adjoint (A : H →L[ℂ] H) :
    berezinNumber A.adjoint = berezinNumber A := by
  simp only [berezinNumber_def, berezinSymbol_adjoint, norm_star]

/-- Section 1 homogeneity property (L85):
$\mathbf{ber}(\alpha A) = |\alpha| \mathbf{ber}(A)$ for $\alpha \in \mathbb{C}$. -/
theorem berezinNumber_smul (α : ℂ) (A : H →L[ℂ] H) :
    berezinNumber (α • A) = ‖α‖ * berezinNumber A := by
  by_cases hα : α = 0
  · subst hα
    simp
  · apply le_antisymm
    · rw [berezinNumber_le_iff (mul_nonneg (norm_nonneg α) (berezinNumber_nonneg A))]
      intro x
      rw [berezinSymbol_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_berezinSymbol_le_berezinNumber A x) (norm_nonneg α)
    · have hinv : berezinNumber (α⁻¹ • (α • A)) = berezinNumber A := by
        rw [inv_smul_smul₀ hα]
      have hle : berezinNumber (α⁻¹ • (α • A)) ≤ ‖α⁻¹‖ * berezinNumber (α • A) := by
        rw [berezinNumber_le_iff (mul_nonneg (norm_nonneg α⁻¹) (berezinNumber_nonneg (α • A)))]
        intro x
        rw [berezinSymbol_smul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_berezinSymbol_le_berezinNumber (α • A) x) (norm_nonneg α⁻¹)
      rw [hinv, norm_inv] at hle
      have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Real-scalar homogeneity of the Berezin number:
$\mathbf{ber}(c A) = |c| \mathbf{ber}(A)$ for $c \in \mathbb{R}$. -/
theorem berezinNumber_real_smul (c : ℝ) (A : H →L[ℂ] H) :
    berezinNumber (c • A) = |c| * berezinNumber A := by
  rw [← Complex.coe_smul, berezinNumber_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Section 1 subadditivity property (L86):
$\mathbf{ber}(A + B) \le \mathbf{ber}(A) + \mathbf{ber}(B)$. -/
theorem berezinNumber_add_le (A B : H →L[ℂ] H) :
    berezinNumber (A + B) ≤ berezinNumber A + berezinNumber B := by
  rw [berezinNumber_le_iff (add_nonneg (berezinNumber_nonneg A) (berezinNumber_nonneg B))]
  intro x
  rw [berezinSymbol_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_berezinSymbol_le_berezinNumber A x)
      (norm_berezinSymbol_le_berezinNumber B x))

/-- For any operator $A$ and any vector $v = c \cdot \hat{k}_\lambda$,
$\mathrm{Re} \langle v, A v \rangle \le |c|^2 \mathbf{ber}(A)$. -/
theorem re_inner_smul_normalizedKernel_le_berezinNumber (A : H →L[ℂ] H) (c : ℂ) (x : Ω) :
    RCLike.re ⟪c • normalizedKernel H x, A (c • normalizedKernel H x)⟫_ℂ ≤
      ‖c‖ ^ 2 * berezinNumber A := by
  rw [map_smul, inner_smul_left, inner_smul_right]
  have hcmul : starRingEnd ℂ c * (c * ⟪normalizedKernel H x, A (normalizedKernel H x)⟫_ℂ) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * berezinSymbol A x := by
    rw [← mul_assoc, berezinSymbol_apply]
    congr 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hcmul]
  have hre : RCLike.re (((‖c‖ ^ 2 : ℝ) : ℂ) * berezinSymbol A x) =
      ‖c‖ ^ 2 * RCLike.re (berezinSymbol A x) := by
    change (((‖c‖ ^ 2 : ℝ) : ℂ) * berezinSymbol A x).re = ‖c‖ ^ 2 * (berezinSymbol A x).re
    rw [Complex.re_ofReal_mul]
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖c‖)
  exact (Complex.re_le_norm _).trans (norm_berezinSymbol_le_berezinNumber A x)

end SingleSpace

/-! ### 2. Direct-Sum Reproducing Kernels and Block Berezin Number -/

/-- Continuous point evaluation on $\mathcal{H}_1(\Omega_1) \oplus \mathcal{H}_2(\Omega_2)$
at $p = (\lambda_1, \lambda_2) \in \Omega_1 \times \Omega_2$, sending
$(f_1, f_2) \mapsto f_1(\lambda_1) + f_2(\lambda_2)$. -/
def prodEval (H₁ H₂ : Type*) {Ω₁ Ω₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [RKHS ℂ H₁ Ω₁ ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [RKHS ℂ H₂ Ω₂ ℂ]
    (p : Ω₁ × Ω₂) : WithLp 2 (H₁ × H₂) →L[ℂ] ℂ :=
  (RKHS.eval H₁ p.1).comp (WithLp.fstL 2 ℂ H₁ H₂) +
    (RKHS.eval H₂ p.2).comp (WithLp.sndL 2 ℂ H₁ H₂)

/-- The product reproducing kernel vector
$K_{(\lambda_1, \lambda_2)} = (k_{\lambda_1}, k_{\lambda_2}) \in \mathcal{H}_1 \oplus \mathcal{H}_2$
on $\Omega_1 \times \Omega_2$. -/
def prodKernelVec (H₁ H₂ : Type*) {Ω₁ Ω₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]
    (p : Ω₁ × Ω₂) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (reproducingKernelVec H₁ p.1, reproducingKernelVec H₂ p.2)

/-- The normalized reproducing kernel
$\hat{k}_{(\lambda_1, \lambda_2)} = \|K_{(\lambda_1, \lambda_2)}\|^{-1} K_{(\lambda_1, \lambda_2)}$
in $\mathcal{H}_1(\Omega_1) \oplus \mathcal{H}_2(\Omega_2)$ (L179–182, L294–297). -/
def prodNormalizedKernel (H₁ H₂ : Type*) {Ω₁ Ω₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]
    (p : Ω₁ × Ω₂) : WithLp 2 (H₁ × H₂) :=
  (‖prodKernelVec H₁ H₂ p‖⁻¹ : ℝ) • prodKernelVec H₁ H₂ p

section DirectSum

variable {H₁ H₂ Ω₁ Ω₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ Ω₁ ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ Ω₂ ℂ]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Unfolding lemma for `prodEval`. -/
theorem prodEval_def (p : Ω₁ × Ω₂) :
    prodEval H₁ H₂ p =
      (RKHS.eval H₁ p.1).comp (WithLp.fstL 2 ℂ H₁ H₂) +
        (RKHS.eval H₂ p.2).comp (WithLp.sndL 2 ℂ H₁ H₂) := by rfl

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Evaluation of `prodEval` on a direct-sum vector. -/
@[simp]
theorem prodEval_apply (p : Ω₁ × Ω₂) (f : WithLp 2 (H₁ × H₂)) :
    prodEval H₁ H₂ p f = f.fst p.1 + f.snd p.2 := by
  simp [prodEval_def]

/-- Unfolding lemma for `prodKernelVec`. -/
theorem prodKernelVec_def (p : Ω₁ × Ω₂) :
    prodKernelVec H₁ H₂ p =
      WithLp.toLp 2 (reproducingKernelVec H₁ p.1, reproducingKernelVec H₂ p.2) := by rfl

/-- First coordinate of `prodKernelVec`. -/
@[simp]
theorem fst_prodKernelVec (p : Ω₁ × Ω₂) :
    (prodKernelVec H₁ H₂ p).fst = reproducingKernelVec H₁ p.1 := by rfl

/-- Second coordinate of `prodKernelVec`. -/
@[simp]
theorem snd_prodKernelVec (p : Ω₁ × Ω₂) :
    (prodKernelVec H₁ H₂ p).snd = reproducingKernelVec H₂ p.2 := by rfl

/-- Reproducing property on $\mathcal{H}_1 \oplus \mathcal{H}_2$:
$\langle K_{(\lambda_1, \lambda_2)}, (f_1, f_2) \rangle = f_1(\lambda_1) + f_2(\lambda_2)$. -/
theorem inner_prodKernelVec_left (p : Ω₁ × Ω₂) (f : WithLp 2 (H₁ × H₂)) :
    ⟪prodKernelVec H₁ H₂ p, f⟫_ℂ = f.fst p.1 + f.snd p.2 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(prodKernelVec H₁ H₂ p).fst, f.fst⟫_ℂ + ⟪(prodKernelVec H₁ H₂ p).snd, f.snd⟫_ℂ = _
  rw [fst_prodKernelVec, snd_prodKernelVec, inner_reproducingKernelVec_left,
    inner_reproducingKernelVec_left]

/-- $K_{(\lambda_1, \lambda_2)}$ is the Riesz representer `(prodEval H₁ H₂ p).adjoint 1`. -/
theorem prodKernelVec_eq_adjoint_prodEval (p : Ω₁ × Ω₂) :
    prodKernelVec H₁ H₂ p = (prodEval H₁ H₂ p).adjoint (1 : ℂ) := by
  apply ext_inner_right ℂ
  intro f
  rw [inner_prodKernelVec_left, adjoint_inner_left, prodEval_apply]
  simp [RCLike.inner_apply]

/-- Unfolding lemma for `prodNormalizedKernel`. -/
theorem prodNormalizedKernel_def (p : Ω₁ × Ω₂) :
    prodNormalizedKernel H₁ H₂ p =
      (‖prodKernelVec H₁ H₂ p‖⁻¹ : ℝ) • prodKernelVec H₁ H₂ p := by rfl

/-- When $K_{(\lambda_1, \lambda_2)} \ne 0$, the normalized product kernel has unit norm. -/
theorem norm_prodNormalizedKernel_eq_one {p : Ω₁ × Ω₂} (hp : prodKernelVec H₁ H₂ p ≠ 0) :
    ‖prodNormalizedKernel H₁ H₂ p‖ = 1 := by
  rw [prodNormalizedKernel_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

/-- For every $p \in \Omega_1 \times \Omega_2$, $\|\hat{k}_p\| \le 1$. -/
theorem norm_prodNormalizedKernel_le_one (p : Ω₁ × Ω₂) :
    ‖prodNormalizedKernel H₁ H₂ p‖ ≤ 1 := by
  by_cases hp : prodKernelVec H₁ H₂ p = 0
  · simp [prodNormalizedKernel_def, hp]
  · rw [norm_prodNormalizedKernel_eq_one hp]

/-- The norm of $\hat{k}_p$ is either `0` or `1`. -/
theorem norm_prodNormalizedKernel_eq_zero_or_one (p : Ω₁ × Ω₂) :
    ‖prodNormalizedKernel H₁ H₂ p‖ = 0 ∨ ‖prodNormalizedKernel H₁ H₂ p‖ = 1 := by
  by_cases hp : prodKernelVec H₁ H₂ p = 0
  · left
    simp [prodNormalizedKernel_def, hp]
  · right
    exact norm_prodNormalizedKernel_eq_one hp

/-- The component norms of $\hat{k}_{(\lambda_1, \lambda_2)}$ satisfy
$\|\hat{k}_1\|^2 + \|\hat{k}_2\|^2 = \|\hat{k}_{(\lambda_1, \lambda_2)}\|^2 \le 1$. -/
theorem norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (p : Ω₁ × Ω₂) :
    ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 + ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 ≤ 1 := by
  have h1 : ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 +
      ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 = ‖prodNormalizedKernel H₁ H₂ p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
  rw [h1]
  nlinarith [norm_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p,
    norm_nonneg (prodNormalizedKernel H₁ H₂ p)]

/-- First component of $\hat{k}_p$ has norm at most $1$. -/
theorem norm_fst_prodNormalizedKernel_le_one (p : Ω₁ × Ω₂) :
    ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ≤ 1 := by
  have h := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  have h2 : 0 ≤ ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (prodNormalizedKernel H₁ H₂ p).fst]

/-- Second component of $\hat{k}_p$ has norm at most $1$. -/
theorem norm_snd_prodNormalizedKernel_le_one (p : Ω₁ × Ω₂) :
    ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ≤ 1 := by
  have h := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  have h1 : 0 ≤ ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (prodNormalizedKernel H₁ H₂ p).snd]

/-- Product of component norms of $\hat{k}_p$ is at most $1/2$. -/
theorem norm_fst_mul_norm_snd_prodNormalizedKernel_le_half (p : Ω₁ × Ω₂) :
    ‖(prodNormalizedKernel H₁ H₂ p).fst‖ * ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ≤ 1 / 2 := by
  have h := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  have hsq : 0 ≤ (‖(prodNormalizedKernel H₁ H₂ p).fst‖ -
      ‖(prodNormalizedKernel H₁ H₂ p).snd‖) ^ 2 := sq_nonneg _
  linarith

/-- The first component of $\hat{k}_{(\lambda_1, \lambda_2)}$ is a nonnegative multiple of
$\hat{k}_{\lambda_1}$ with coefficient $\|\hat{k}_1\|$. -/
theorem fst_prodNormalizedKernel_eq_smul_normalizedKernel (p : Ω₁ × Ω₂) :
    (prodNormalizedKernel H₁ H₂ p).fst =
      ‖(prodNormalizedKernel H₁ H₂ p).fst‖ • normalizedKernel H₁ p.1 := by
  simp only [prodNormalizedKernel_def, WithLp.smul_fst, fst_prodKernelVec, normalizedKernel_def]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, smul_smul]
  by_cases hk : reproducingKernelVec H₁ p.1 = 0
  · simp [hk]
  · have hkn : ‖reproducingKernelVec H₁ p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    congr 1
    field_simp

/-- The second component of $\hat{k}_{(\lambda_1, \lambda_2)}$ is a nonnegative multiple of
$\hat{k}_{\lambda_2}$ with coefficient $\|\hat{k}_2\|$. -/
theorem snd_prodNormalizedKernel_eq_smul_normalizedKernel (p : Ω₁ × Ω₂) :
    (prodNormalizedKernel H₁ H₂ p).snd =
      ‖(prodNormalizedKernel H₁ H₂ p).snd‖ • normalizedKernel H₂ p.2 := by
  simp only [prodNormalizedKernel_def, WithLp.smul_snd, snd_prodKernelVec, normalizedKernel_def]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, smul_smul]
  by_cases hk : reproducingKernelVec H₂ p.2 = 0
  · simp [hk]
  · have hkn : ‖reproducingKernelVec H₂ p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    congr 1
    field_simp

/-- For any operator $A$ on $\mathcal{H}_1$,
$\mathrm{Re} \langle \hat{k}_1, A \hat{k}_1 \rangle \le \|\hat{k}_1\|^2 \mathbf{ber}(A)$. -/
theorem re_inner_fst_prodNormalizedKernel_le_mul_berezinNumber (A : H₁ →L[ℂ] H₁)
    (p : Ω₁ × Ω₂) :
    RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst, A (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ ≤
      ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 * berezinNumber A := by
  let c : ℝ := ‖(prodNormalizedKernel H₁ H₂ p).fst‖
  have hfst : (prodNormalizedKernel H₁ H₂ p).fst = (c : ℂ) • normalizedKernel H₁ p.1 := by
    rw [fst_prodNormalizedKernel_eq_smul_normalizedKernel, Complex.coe_smul]
  have hle := re_inner_smul_normalizedKernel_le_berezinNumber A (c : ℂ) p.1
  have hc_norm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hc_norm] at hle
  rw [← hfst] at hle
  exact hle

/-- For any operator $A$ on $\mathcal{H}_1$,
$\mathrm{Re} \langle \hat{k}_1, A \hat{k}_1 \rangle \le \mathbf{ber}(A)$. -/
theorem re_inner_fst_prodNormalizedKernel_le_berezinNumber (A : H₁ →L[ℂ] H₁)
    (p : Ω₁ × Ω₂) :
    RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).fst, A (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ ≤
      berezinNumber A := by
  refine (re_inner_fst_prodNormalizedKernel_le_mul_berezinNumber A p).trans ?_
  have h1 : ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 ≤ 1 := by
    have h := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
    linarith [sq_nonneg ‖(prodNormalizedKernel H₁ H₂ p).snd‖]
  calc ‖(prodNormalizedKernel H₁ H₂ p).fst‖ ^ 2 * berezinNumber A
      ≤ 1 * berezinNumber A :=
        mul_le_mul_of_nonneg_right h1 (berezinNumber_nonneg A)
    _ = berezinNumber A := one_mul _

/-- For any operator $B$ on $\mathcal{H}_2$,
$\mathrm{Re} \langle \hat{k}_2, B \hat{k}_2 \rangle \le \|\hat{k}_2\|^2 \mathbf{ber}(B)$. -/
theorem re_inner_snd_prodNormalizedKernel_le_mul_berezinNumber (B : H₂ →L[ℂ] H₂)
    (p : Ω₁ × Ω₂) :
    RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd, B (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ ≤
      ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 * berezinNumber B := by
  let c : ℝ := ‖(prodNormalizedKernel H₁ H₂ p).snd‖
  have hsnd : (prodNormalizedKernel H₁ H₂ p).snd = (c : ℂ) • normalizedKernel H₂ p.2 := by
    rw [snd_prodNormalizedKernel_eq_smul_normalizedKernel, Complex.coe_smul]
  have hle := re_inner_smul_normalizedKernel_le_berezinNumber B (c : ℂ) p.2
  have hc_norm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hc_norm] at hle
  rw [← hsnd] at hle
  exact hle

/-- For any operator $B$ on $\mathcal{H}_2$,
$\mathrm{Re} \langle \hat{k}_2, B \hat{k}_2 \rangle \le \mathbf{ber}(B)$. -/
theorem re_inner_snd_prodNormalizedKernel_le_berezinNumber (B : H₂ →L[ℂ] H₂)
    (p : Ω₁ × Ω₂) :
    RCLike.re ⟪(prodNormalizedKernel H₁ H₂ p).snd, B (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ ≤
      berezinNumber B := by
  refine (re_inner_snd_prodNormalizedKernel_le_mul_berezinNumber B p).trans ?_
  have h2 : ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 ≤ 1 := by
    have h := norm_fst_sq_add_norm_snd_sq_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
    linarith [sq_nonneg ‖(prodNormalizedKernel H₁ H₂ p).fst‖]
  calc ‖(prodNormalizedKernel H₁ H₂ p).snd‖ ^ 2 * berezinNumber B
      ≤ 1 * berezinNumber B :=
        mul_le_mul_of_nonneg_right h2 (berezinNumber_nonneg B)
    _ = berezinNumber B := one_mul _

/-- The Berezin symbol $\widetilde{T}(\lambda_1, \lambda_2) =
\langle \hat{k}_{(\lambda_1, \lambda_2)}, T \hat{k}_{(\lambda_1, \lambda_2)} \rangle$ of an
operator $T \in \mathcal{B}(\mathcal{H}_1 \oplus \mathcal{H}_2)$. -/
def blockBerezinSymbol
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (p : Ω₁ × Ω₂) : ℂ :=
  ⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ

/-- Unfolding lemma for `blockBerezinSymbol`. -/
theorem blockBerezinSymbol_def
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (p : Ω₁ × Ω₂) :
    blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p =
      ⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ := by rfl

/-- Evaluation of `blockBerezinSymbol` at `p`. -/
@[simp]
theorem blockBerezinSymbol_apply
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (p : Ω₁ × Ω₂) :
    blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p =
      ⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ := by rfl

/-- The Berezin set $\mathbf{Ber}(T)$ on $\mathcal{H}_1(\Omega_1) \oplus \mathcal{H}_2(\Omega_2)$.
-/
def blockBerezinSet (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) : Set ℂ :=
  Set.range (blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T)

/-- Unfolding lemma for `blockBerezinSet`. -/
theorem blockBerezinSet_def (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinSet (Ω₁ := Ω₁) (Ω₂ := Ω₂) T =
      Set.range (blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T) := by rfl

/-- The Berezin number $\mathbf{ber}(T) = \sup_{(\lambda_1, \lambda_2) \in \Omega_1 \times \Omega_2}
|\langle \hat{k}_{(\lambda_1, \lambda_2)}, T \hat{k}_{(\lambda_1, \lambda_2)} \rangle|$ of an
operator matrix $T \in \mathcal{B}(\mathcal{H}_1(\Omega_1) \oplus \mathcal{H}_2(\Omega_2))$. -/
def blockBerezinNumber (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) : ℝ :=
  ⨆ p : Ω₁ × Ω₂, ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖

/-- Unfolding lemma for `blockBerezinNumber`. -/
theorem blockBerezinNumber_def (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T =
      ⨆ p : Ω₁ × Ω₂, ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ := by rfl

/-- Pointwise bound on the block Berezin symbol by the operator norm. -/
theorem norm_blockBerezinSymbol_le_opNorm
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (p : Ω₁ × Ω₂) :
    ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ ≤ ‖T‖ := by
  rw [blockBerezinSymbol_apply]
  have h1 : ‖⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ‖ ≤
      ‖prodNormalizedKernel H₁ H₂ p‖ * ‖T (prodNormalizedKernel H₁ H₂ p)‖ :=
    norm_inner_le_norm (𝕜 := ℂ) _ _
  have h2 := T.le_opNorm (prodNormalizedKernel H₁ H₂ p)
  have hk := norm_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p
  calc ‖⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ‖
      ≤ ‖prodNormalizedKernel H₁ H₂ p‖ * (‖T‖ * ‖prodNormalizedKernel H₁ H₂ p‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by gcongr
    _ = ‖T‖ := by ring

/-- The range of `‖blockBerezinSymbol T p‖` is bounded above by `‖T‖`. -/
theorem bddAbove_range_norm_blockBerezinSymbol
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    BddAbove (Set.range fun p : Ω₁ × Ω₂ ↦ ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖) :=
  ⟨‖T‖, by rintro _ ⟨p, rfl⟩; exact norm_blockBerezinSymbol_le_opNorm T p⟩

/-- Pointwise bound on the block Berezin symbol by the block Berezin number. -/
theorem norm_blockBerezinSymbol_le_blockBerezinNumber
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (p : Ω₁ × Ω₂) :
    ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ ≤
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
  rw [blockBerezinNumber_def]
  exact le_ciSup (bddAbove_range_norm_blockBerezinSymbol T) p

/-- Nonnegativity of `blockBerezinNumber`. -/
theorem blockBerezinNumber_nonneg
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    0 ≤ blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
  rw [blockBerezinNumber_def]
  exact Real.iSup_nonneg fun p ↦ norm_nonneg (blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p)

/-- Upper bound criterion for `blockBerezinNumber`. -/
theorem blockBerezinNumber_le_iff
    {T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)} {c : ℝ} (hc : 0 ≤ c) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T ≤ c ↔
      ∀ p : Ω₁ × Ω₂, ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) T p‖ ≤ c := by
  refine ⟨fun h p ↦ (norm_blockBerezinSymbol_le_blockBerezinNumber T p).trans h, fun h ↦ ?_⟩
  rw [blockBerezinNumber_def]
  exact Real.iSup_le h hc

/-- Upper bound on `blockBerezinNumber` by operator norm. -/
theorem blockBerezinNumber_le_opNorm
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T ≤ ‖T‖ :=
  (blockBerezinNumber_le_iff (norm_nonneg T)).mpr (norm_blockBerezinSymbol_le_opNorm T)

/-- Upper bound on `blockBerezinNumber` by numerical radius. -/
theorem blockBerezinNumber_le_numericalRadius
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T ≤ T.numericalRadius := by
  refine (blockBerezinNumber_le_iff T.numericalRadius_nonneg).mpr fun p ↦ ?_
  rw [blockBerezinSymbol_apply]
  calc ‖⟪prodNormalizedKernel H₁ H₂ p, T (prodNormalizedKernel H₁ H₂ p)⟫_ℂ‖
      ≤ T.numericalRadius * ‖prodNormalizedKernel H₁ H₂ p‖ ^ 2 :=
        T.norm_inner_apply_self_le_numericalRadius (prodNormalizedKernel H₁ H₂ p)
    _ ≤ T.numericalRadius * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) (norm_prodNormalizedKernel_le_one (H₁ := H₁) (H₂ := H₂) p))
          T.numericalRadius_nonneg
    _ = T.numericalRadius := mul_one _

/-- Scalar homogeneity of `blockBerezinNumber`. -/
theorem blockBerezinNumber_smul (α : ℂ)
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α • T) =
      ‖α‖ * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
  by_cases hα : α = 0
  · subst hα
    apply le_antisymm
    · rw [zero_smul, blockBerezinNumber_le_iff (by simp)]
      intro p
      simp [blockBerezinSymbol_apply]
    · simp [blockBerezinNumber_nonneg]
  · apply le_antisymm
    · rw [blockBerezinNumber_le_iff (mul_nonneg (norm_nonneg α) (blockBerezinNumber_nonneg T))]
      intro p
      simp only [blockBerezinSymbol_apply, smul_apply, inner_smul_right, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_blockBerezinSymbol_le_blockBerezinNumber T p) (norm_nonneg α)
    · have hinv : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α⁻¹ • (α • T)) =
          blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
        rw [inv_smul_smul₀ hα]
      have hle : blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α⁻¹ • (α • T)) ≤
          ‖α⁻¹‖ * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α • T) := by
        rw [blockBerezinNumber_le_iff
          (mul_nonneg (norm_nonneg α⁻¹) (blockBerezinNumber_nonneg (α • T)))]
        intro p
        have hsym : ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α⁻¹ • (α • T)) p‖ =
            ‖α⁻¹‖ * ‖blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (α • T) p‖ := by
          rw [blockBerezinSymbol_apply, smul_apply, inner_smul_right, norm_mul,
            blockBerezinSymbol_apply]
        rw [hsym]
        exact mul_le_mul_of_nonneg_left
          (norm_blockBerezinSymbol_le_blockBerezinNumber (α • T) p) (norm_nonneg α⁻¹)
      rw [hinv, norm_inv] at hle
      have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Real-scalar homogeneity of `blockBerezinNumber`. -/
theorem blockBerezinNumber_real_smul (c : ℝ)
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c • T) =
      |c| * blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T := by
  rw [← Complex.coe_smul, blockBerezinNumber_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Subadditivity of `blockBerezinNumber`. -/
theorem blockBerezinNumber_add_le
    (T₁ T₂ : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) (T₁ + T₂) ≤
      blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T₁ +
        blockBerezinNumber (Ω₁ := Ω₁) (Ω₂ := Ω₂) T₂ := by
  rw [blockBerezinNumber_le_iff (add_nonneg (blockBerezinNumber_nonneg T₁)
    (blockBerezinNumber_nonneg T₂))]
  intro p
  simp only [blockBerezinSymbol_apply, add_apply, inner_add_right]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_blockBerezinSymbol_le_blockBerezinNumber T₁ p)
      (norm_blockBerezinSymbol_le_blockBerezinNumber T₂ p))

/-- Expansion of $\widetilde{T}(\lambda_1, \lambda_2)$ for a $2 \times 2$ block operator matrix
$T = \begin{bmatrix} S & X \\ Y & R \end{bmatrix}$. -/
theorem blockBerezinSymbol_blockOp
    (S : H₁ →L[ℂ] H₁) (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (R : H₂ →L[ℂ] H₂)
    (p : Ω₁ × Ω₂) :
    blockBerezinSymbol (Ω₁ := Ω₁) (Ω₂ := Ω₂) (blockOp S X Y R) p =
      ⟪(prodNormalizedKernel H₁ H₂ p).fst, S (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ +
      ⟪(prodNormalizedKernel H₁ H₂ p).fst, X (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ +
      ⟪(prodNormalizedKernel H₁ H₂ p).snd, Y (prodNormalizedKernel H₁ H₂ p).fst⟫_ℂ +
      ⟪(prodNormalizedKernel H₁ H₂ p).snd, R (prodNormalizedKernel H₁ H₂ p).snd⟫_ℂ := by
  rw [blockBerezinSymbol_apply, inner_blockOp_apply]

end DirectSum

/-! ### 3. Operator Real Part and Generalized Aluthge Transform -/

section OperatorConstructs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The real (Cartesian) part $\mathrm{Re}(T) = \frac{1}{2}(T + T^*)$ of a bounded linear
operator $T \in \mathcal{B}(\mathcal{H})$ (L147, L438, L541). -/
def realPart (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / 2 : ℝ) • (T + T.adjoint)

/-- Unfolding lemma for `realPart`. -/
theorem realPart_def (T : E →L[ℂ] E) :
    realPart T = (1 / 2 : ℝ) • (T + T.adjoint) := by rfl

/-- Evaluation of `realPart T` on a vector `x`. -/
theorem realPart_apply (T : E →L[ℂ] E) (x : E) :
    realPart T x = (1 / 2 : ℝ) • (T x + T.adjoint x) := by
  simp [realPart_def]

/-- `realPart T` is self-adjoint. -/
theorem isSelfAdjoint_realPart (T : E →L[ℂ] E) :
    IsSelfAdjoint (realPart T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', realPart_def, ← Complex.coe_smul, map_smulₛₗ,
    map_add, adjoint_adjoint, add_comm]
  simp [map_ofNat]

/-- For any vector $x \in \mathcal{H}$,
$\langle x, \mathrm{Re}(T) x \rangle = \mathrm{Re} \langle x, T x \rangle$. -/
@[simp]
theorem inner_realPart_self (T : E →L[ℂ] E) (x : E) :
    ⟪x, realPart T x⟫_ℂ = (RCLike.re ⟪x, T x⟫_ℂ : ℂ) := by
  rw [realPart_apply, ← Complex.coe_smul, inner_smul_right, inner_add_right, adjoint_inner_right]
  have h : ⟪x, T x⟫_ℂ + ⟪T x, x⟫_ℂ = 2 * (RCLike.re ⟪x, T x⟫_ℂ : ℂ) := by
    rw [← inner_conj_symm (T x) x, Complex.add_conj]
    push_cast
    rfl
  rw [h]
  push_cast
  ring

/-- The generalized Aluthge transform $\tilde{T}_t = |T|^t U |T|^{1-t}$ of a bounded linear
operator $T \in \mathcal{B}(\mathcal{H})$ with polar decomposition $T = U |T|$ (L341–344). -/
def aluthgeTransform (T : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  (T.modulus ^ t) ∘L T.polarFactor ∘L (T.modulus ^ (1 - t))

/-- Unfolding lemma for `aluthgeTransform`. -/
theorem aluthgeTransform_def (T : E →L[ℂ] E) (t : ℝ) :
    aluthgeTransform T t = (T.modulus ^ t) ∘L T.polarFactor ∘L (T.modulus ^ (1 - t)) := by rfl

/-- Evaluation of `aluthgeTransform T t` on a vector `x`. -/
@[simp]
theorem aluthgeTransform_apply (T : E →L[ℂ] E) (t : ℝ) (x : E) :
    aluthgeTransform T t x = (T.modulus ^ t) (T.polarFactor ((T.modulus ^ (1 - t)) x)) := by rfl

end OperatorConstructs

/-! ### 4. Scalar Young and Power-Mean Inequalities (Section 1 Eq. (1.2), Section 3 (3.7)–(3.8)) -/

section ScalarInequalities

/-- Algebraic refinement of the arithmetic-geometric mean (case $p = q = 2, m = 1$ of Eq. (1.2),
L106, used in Theorem 2.9 L310–311):
$\sqrt{a}\sqrt{b} + \frac{1}{2}(\sqrt{a} - \sqrt{b})^2 = \frac{1}{2}(a + b)$ for $a, b \ge 0$. -/
theorem sqrt_mul_sqrt_add_half_sq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a * √b + (1 / 2 : ℝ) * (√a - √b) ^ 2 = (1 / 2 : ℝ) * (a + b) := by
  have ha2 : √a ^ 2 = a := Real.sq_sqrt ha
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb
  linarith

/-- Refined scalar Young inequality for $p = q = 2$ (Section 1, Eq. (1.2), L106):
for $a, b \ge 0$ and $m \ge 1$,
$(\sqrt{a}\sqrt{b})^m + (1 / 2)^m (a^{m/2} - b^{m/2})^2 \le 2^{-m} (a + b)^m$. -/
theorem refined_young_equal_weights {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    (√a * √b) ^ m + (1 / 2 : ℝ) ^ m * (a ^ ((m : ℝ) / 2) - b ^ ((m : ℝ) / 2)) ^ 2 ≤
      (1 / 2 : ℝ) ^ m * (a + b) ^ m := by
  have ham : a ^ ((m : ℝ) / 2) = √a ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul ha]
    ring_nf
  have hbm : b ^ ((m : ℝ) / 2) = √b ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul hb]
    ring_nf
  rw [ham, hbm]
  have h_ind : ∀ k : ℕ, 1 ≤ k →
      2 ^ k * (√a * √b) ^ k + (√a ^ k - √b ^ k) ^ 2 ≤ (√a ^ 2 + √b ^ 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [pow_one]
      linarith
    | succ k hk ih =>
      have h_id :
          (2 ^ k * (√a * √b) ^ k + (√a ^ k - √b ^ k) ^ 2) * (√a ^ 2 + √b ^ 2) -
            (2 ^ (k + 1) * (√a * √b) ^ (k + 1) + (√a ^ (k + 1) - √b ^ (k + 1)) ^ 2) =
          (2 ^ k - 2) * (√a * √b) ^ k * (√a - √b) ^ 2 + (√a ^ k * √b - √a * √b ^ k) ^ 2 := by
        simp only [pow_succ]
        ring
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      have h_nonneg : 0 ≤ (2 ^ k - 2) * (√a * √b) ^ k * (√a - √b) ^ 2 +
          (√a ^ k * √b - √a * √b ^ k) ^ 2 := by
        refine add_nonneg ?_ (sq_nonneg _)
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (sub_nonneg.mpr h2k) (pow_nonneg (by positivity) k)
      have h_step : 2 ^ (k + 1) * (√a * √b) ^ (k + 1) + (√a ^ (k + 1) - √b ^ (k + 1)) ^ 2 ≤
          (2 ^ k * (√a * √b) ^ k + (√a ^ k - √b ^ k) ^ 2) * (√a ^ 2 + √b ^ 2) := by
        linarith
      calc 2 ^ (k + 1) * (√a * √b) ^ (k + 1) + (√a ^ (k + 1) - √b ^ (k + 1)) ^ 2
          ≤ (2 ^ k * (√a * √b) ^ k + (√a ^ k - √b ^ k) ^ 2) * (√a ^ 2 + √b ^ 2) := h_step
        _ ≤ (√a ^ 2 + √b ^ 2) ^ k * (√a ^ 2 + √b ^ 2) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (√a ^ 2 + √b ^ 2) ^ (k + 1) := (pow_succ _ _).symm
  have hm_ineq := h_ind m hm
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hm_ineq
  have hmul := mul_le_mul_of_nonneg_left hm_ineq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
  have hcancel : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc (√a * √b) ^ m + (1 / 2 : ℝ) ^ m * (√a ^ m - √b ^ m) ^ 2
      = (1 / 2 : ℝ) ^ m * (2 ^ m * (√a * √b) ^ m + (√a ^ m - √b ^ m) ^ 2) := by
        linear_combination (√a * √b) ^ m * hcancel.symm
    _ ≤ (1 / 2 : ℝ) ^ m * (a + b) ^ m := hmul

/-- Weighted arithmetic-geometric mean and power-mean inequality (Section 3, Eq. (3.7), L608):
for $a, b \ge 0$, $\nu \in [0, 1]$, and $r \ge 1$,
$a^\nu b^{1-\nu} \le \nu a + (1-\nu) b \le (\nu a^r + (1-\nu) b^r)^{1/r}$. -/
theorem rpow_mul_rpow_le_weighted_add_le_rpow {a b ν r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hr : 1 ≤ r) :
    a ^ ν * b ^ (1 - ν) ≤ ν * a + (1 - ν) * b ∧
      ν * a + (1 - ν) * b ≤ (ν * a ^ r + (1 - ν) * b ^ r) ^ (1 / r) := by
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν₁
  have hsum : ν + (1 - ν) = 1 := by ring
  refine ⟨Real.geom_mean_le_arith_mean2_weighted hν₀ h1ν ha hb hsum, ?_⟩
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ r) := convexOn_rpow hr
  have hj := hconv.2 ha hb hν₀ h1ν hsum
  have h_pos : 0 < r := by linarith
  have h_nonneg : 0 ≤ ν * a + (1 - ν) * b := by positivity
  calc ν * a + (1 - ν) * b
      = ((ν * a + (1 - ν) * b) ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul h_nonneg, mul_one_div_cancel h_pos.ne', Real.rpow_one]
    _ ≤ (ν * a ^ r + (1 - ν) * b ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h_nonneg r) hj (by positivity)

/-- Classical Young and power-mean inequality (Section 3, Eq. (3.8), L612):
for $a, b \ge 0$, $r \ge 1$, and $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$,
$a b \le \frac{a^p}{p} + \frac{b^q}{q} \le (\frac{a^{pr}}{p} + \frac{b^{qr}}{q})^{1/r}$. -/
theorem mul_le_young_le_rpow {a b r p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    a * b ≤ a ^ p / p + b ^ q / q ∧
      a ^ p / p + b ^ q / q ≤ (a ^ (p * r) / p + b ^ (q * r) / q) ^ (1 / r) := by
  have hp0 : 0 ≤ 1 / p := by positivity
  have hq0 : 0 ≤ 1 / q := by positivity
  have h1 := rpow_mul_rpow_le_weighted_add_le_rpow
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb q) hp0 (by linarith) hr
  have hap : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel (by linarith), Real.rpow_one]
  have hbq : (b ^ q) ^ (1 - 1 / p) = b := by
    have h1p : 1 - 1 / p = 1 / q := by linarith
    rw [h1p, ← Real.rpow_mul hb, mul_one_div_cancel (by linarith), Real.rpow_one]
  have h2 := h1.1
  rw [hap, hbq] at h2
  have h3 := h1.2
  have h1p : 1 - 1 / p = 1 / q := by linarith
  rw [h1p, ← Real.rpow_mul ha, ← Real.rpow_mul hb] at h3
  refine ⟨?_, ?_⟩
  · linarith [
      show (1 / p) * a ^ p + (1 - 1 / p) * b ^ q = a ^ p / p + b ^ q / q by
        rw [h1p]; ring]
  · convert h3 using 1 <;> ring_nf

end ScalarInequalities

/-! ### 5. Canonical Finite-Dimensional Functional Hilbert Space `EuclideanSpace ℂ (Fin n)` -/

section FiniteDimensionalRKHS

/-- `EuclideanSpace ℂ (Fin n)` is a functional Hilbert space on `Fin n` with point evaluations
$f \mapsto f(i)$. Scoped to `Papers.arxiv_2301_06603` to avoid global orphan instances. -/
scoped instance instRKHSEuclideanSpace (n : ℕ) :
    RKHS ℂ (EuclideanSpace ℂ (Fin n)) (Fin n) ℂ where
  coeCLM := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).toContinuousLinearMap
  coeCLM_injective := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).injective

/-- Point evaluation in `EuclideanSpace ℂ (Fin n)` is coordinate projection. -/
theorem euclideanSpace_eval_apply {n : ℕ} (i : Fin n) (f : EuclideanSpace ℂ (Fin n)) :
    RKHS.eval (EuclideanSpace ℂ (Fin n)) i f = f.ofLp i := by
  rw [RKHS.eval_apply]
  rfl

/-- The reproducing kernel vector at $i \in \mathrm{Fin}\, n$ in `EuclideanSpace ℂ (Fin n)` is the
standard basis vector `EuclideanSpace.single i 1`. -/
theorem reproducingKernelVec_euclideanSpace {n : ℕ} (i : Fin n) :
    reproducingKernelVec (EuclideanSpace ℂ (Fin n)) i = EuclideanSpace.single i (1 : ℂ) := by
  apply ext_inner_right ℂ
  intro f
  rw [inner_reproducingKernelVec_left, EuclideanSpace.inner_single_left]
  simp
  rfl

/-- Each reproducing kernel vector in `EuclideanSpace ℂ (Fin n)` has unit norm. -/
@[simp]
theorem norm_reproducingKernelVec_euclideanSpace {n : ℕ} (i : Fin n) :
    ‖reproducingKernelVec (EuclideanSpace ℂ (Fin n)) i‖ = 1 := by
  rw [reproducingKernelVec_euclideanSpace]
  simp

/-- The normalized reproducing kernel at $i \in \mathrm{Fin}\, n$ in `EuclideanSpace ℂ (Fin n)` is
`EuclideanSpace.single i 1`. -/
@[simp]
theorem normalizedKernel_euclideanSpace {n : ℕ} (i : Fin n) :
    normalizedKernel (EuclideanSpace ℂ (Fin n)) i = EuclideanSpace.single i (1 : ℂ) := by
  rw [normalizedKernel_def, norm_reproducingKernelVec_euclideanSpace, inv_one, one_smul,
    reproducingKernelVec_euclideanSpace]

end FiniteDimensionalRKHS

end Papers.arxiv_2301_06603
