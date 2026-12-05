module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v1), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Dimensional Stress-Tensor Algebra and Cayley-Hamilton Identities

This module defines the two-dimensional Lorentzian metric matrix predicate, the scalar
invariants $x_1 = \mathrm{tr}(\gamma^{-1} T)$ and $x_2 = \mathrm{tr}((\gamma^{-1} T)^2)$,
the trace-reversed and traceless stress tensors, and the $T\overline{T}$ and root-$T\overline{T}$
operators, together with the $2 \times 2$ Cayley-Hamilton reductions used throughout Sections 1--4
of Ebert, Ferko, and Sun (`arXiv:2304.08723v1`).

## Main declarations
- `Papers.arxiv_2304_08723.IsLorentzianMatrix2`: symmetric $2\times 2$ metric with negative
  determinant.
- `Papers.arxiv_2304_08723.stressTrace`, `Papers.arxiv_2304_08723.stressSqTrace`,
  `Papers.arxiv_2304_08723.traceReversed`, `Papers.arxiv_2304_08723.tracelessPart`,
  `Papers.arxiv_2304_08723.ttbarOperator`, `Papers.arxiv_2304_08723.rootTTOpSq`,
  `Papers.arxiv_2304_08723.rootTTOperator`: stress-tensor invariants and operators.
- `Papers.arxiv_2304_08723.fin2_cayleyHamilton`,
  `Papers.arxiv_2304_08723.fin2_pow_mem_span`,
  `Papers.arxiv_2304_08723.fin2_trace_pow_add_two`,
  `Papers.arxiv_2304_08723.fin2_trace_pow_determined`,
  `Papers.arxiv_2304_08723.traceless_sq_eq_rootTTOpSq_smul`,
  `Papers.arxiv_2304_08723.stress_sq_decomp`: $2\times 2$ Cayley-Hamilton reductions.
- `Papers.arxiv_2304_08723.erratum_rootTT_det_down_counterexample` and
  `Papers.arxiv_2304_08723.rootTTOperator_eq_sqrt_neg_det_mixed`: counterexample and sharp
  repair for $\mathcal{R}^{(0)} = \sqrt{-\det(\widetilde{T}^{(0)}_{\alpha\beta})}$.

## Source correspondence
- `arxiv_v3.tex`: equations (348), (393), (416)--(421), (437),
  (862)--(875), and (991)--(1002).

## Formalization notes
- Erratum 1: eq. (420) writes $\mathcal{R}^{(0)} = \sqrt{-\det(\widetilde{T}^{(0)}_{\alpha\beta})}$,
  which requires $\det \gamma^{(0)} = 1$; for general metrics (including the Ba\~nados boundary
  metric $ds^2 = du\,dv$ with $\det g^{(0)} = -1/4$), the sharp identity is
  $\mathcal{R}^{(0)} = \sqrt{-\det(\gamma^{(0)-1}\widetilde{T}^{(0)})}$.
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real

noncomputable section

/-- A $2 \times 2$ real matrix represents a Lorentzian boundary metric if it is symmetric and has
strictly negative determinant. -/
def IsLorentzianMatrix2 (γ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  γ.IsSymm ∧ γ.det < 0

theorem isLorentzianMatrix2_def (γ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLorentzianMatrix2 γ ↔ γ.IsSymm ∧ γ.det < 0 := by
  rfl

theorem IsLorentzianMatrix2.det_ne_zero {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) : γ.det ≠ 0 :=
  hγ.2.ne

theorem IsLorentzianMatrix2.isUnit {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) : IsUnit γ.det :=
  hγ.det_ne_zero.isUnit

theorem IsLorentzianMatrix2.mul_inv_self {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) : γ * γ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv γ hγ.isUnit

theorem IsLorentzianMatrix2.inv_mul_self {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) : γ⁻¹ * γ = 1 :=
  Matrix.nonsing_inv_mul γ hγ.isUnit

theorem IsLorentzianMatrix2.inv_symm {γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) : γ⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hγ.1]

/-- First scalar invariant $x_1 = T^\alpha{}_\alpha = \mathrm{tr}(\gamma^{-1} T)$. -/
def stressTrace (γ T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (γ⁻¹ * T).trace

theorem stressTrace_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    stressTrace γ T = (γ⁻¹ * T).trace := by
  rfl

/-- Second scalar invariant $x_2 = T^{\alpha\beta} T_{\alpha\beta} =
\mathrm{tr}((\gamma^{-1} T)^2)$. -/
def stressSqTrace (γ T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((γ⁻¹ * T) * (γ⁻¹ * T)).trace

theorem stressSqTrace_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    stressSqTrace γ T = ((γ⁻¹ * T) * (γ⁻¹ * T)).trace := by
  rfl

/-- Trace-reversed stress tensor $\widehat{T}_{\alpha\beta} = T_{\alpha\beta} -
\gamma_{\alpha\beta} T^\rho{}_\rho$. -/
def traceReversed (γ T : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T - stressTrace γ T • γ

theorem traceReversed_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    traceReversed γ T = T - stressTrace γ T • γ := by
  rfl

/-- Traceless part of the stress tensor $\widetilde{T}_{\alpha\beta} = T_{\alpha\beta} -
\frac{1}{2} \gamma_{\alpha\beta} T^\rho{}_\rho$. -/
def tracelessPart (γ T : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T - ((1 / 2 : ℝ) * stressTrace γ T) • γ

theorem tracelessPart_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    tracelessPart γ T = T - ((1 / 2 : ℝ) * stressTrace γ T) • γ := by
  rfl

/-- The $T\overline{T}$ operator $\mathcal{O}_{T\overline{T}} = x_2 - x_1^2$. -/
def ttbarOperator (γ T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  stressSqTrace γ T - (stressTrace γ T) ^ 2

theorem ttbarOperator_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    ttbarOperator γ T = stressSqTrace γ T - (stressTrace γ T) ^ 2 := by
  rfl

/-- The quadratic invariant $\frac{1}{2} x_2 - \frac{1}{4} x_1^2$ under the square root
in the root-$T\overline{T}$ operator. -/
def rootTTOpSq (γ T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * stressSqTrace γ T - (1 / 4 : ℝ) * (stressTrace γ T) ^ 2

theorem rootTTOpSq_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    rootTTOpSq γ T = (1 / 2 : ℝ) * stressSqTrace γ T - (1 / 4 : ℝ) * (stressTrace γ T) ^ 2 := by
  rfl

/-- The root-$T\overline{T}$ operator $\mathcal{R} = \sqrt{\frac{1}{2} x_2 - \frac{1}{4} x_1^2}$.
-/
def rootTTOperator (γ T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (rootTTOpSq γ T)

theorem rootTTOperator_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    rootTTOperator γ T = Real.sqrt (rootTTOpSq γ T) := by
  rfl

/-- Cayley-Hamilton identity for $2 \times 2$ real matrices:
$M^2 - \mathrm{tr}(M) M + \det(M) I = 0$. -/
theorem fin2_cayleyHamilton (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have hch := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at hch
  simpa [sub_eq_add_neg, add_assoc, sq, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] using hch

/-- Entry-free $2 \times 2$ trace identity $\mathrm{tr}(M^2) - \mathrm{tr}(M)^2 = -2 \det(M)$. -/
theorem fin2_trace_sq_sub_trace_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * M).trace - M.trace ^ 2 = -2 * M.det := by
  have h := congrArg Matrix.trace (fin2_cayleyHamilton M)
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Matrix.trace_zero] at h
  norm_num at h
  nlinarith [sq M.trace]

/-- Any $2 \times 2$ matrix power $M^k$ lies in the span of $\{1, M\}$. -/
theorem fin2_pow_mem_span (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    ∃ a b : ℝ, M ^ k = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨a, b, hk⟩
    have hM2 : M * M = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M.trace • M := by
      have h := fin2_cayleyHamilton M
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linarith
    refine ⟨b * (-M.det), a + b * M.trace, ?_⟩
    rw [pow_succ, hk, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hM2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring

/-- Cayley-Hamilton trace recurrence for $2 \times 2$ real matrices:
$\mathrm{tr}(M^{k+2}) = \mathrm{tr}(M)\,\mathrm{tr}(M^{k+1}) -
\frac{1}{2}(\mathrm{tr}(M)^2 - \mathrm{tr}(M^2))\,\mathrm{tr}(M^k)$. -/
theorem fin2_trace_pow_add_two (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (M ^ (k + 2)).trace =
      M.trace * (M ^ (k + 1)).trace -
        ((1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace)) * (M ^ k).trace := by
  have hM2 : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := fin2_cayleyHamilton M
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linarith
  have hpow : M ^ (k + 2) = M.trace • M ^ (k + 1) - M.det • M ^ k := by
    calc
      M ^ (k + 2) = M ^ k * (M * M) := by rw [pow_add, pow_two]
      _ = M ^ k * (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hM2]
      _ = M.trace • (M ^ k * M) - M.det • (M ^ k * 1) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
      _ = M.trace • M ^ (k + 1) - M.det • M ^ k := by rw [pow_succ, Matrix.mul_one]
  have htr : (M ^ (k + 2)).trace = M.trace * (M ^ (k + 1)).trace - M.det * (M ^ k).trace := by
    rw [hpow]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hdet : M.det = (1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace) := by
    linarith [fin2_trace_sq_sub_trace_sq M]
  rw [htr, hdet]

private def fin2TracePowPoly : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ ↦ 2
  | 1 => fun t1 _ ↦ t1
  | k + 2 => fun t1 t2 ↦
      t1 * fin2TracePowPoly (k + 1) t1 t2 -
        ((1 / 2 : ℝ) * (t1 ^ 2 - t2)) * fin2TracePowPoly k t1 t2

private theorem fin2_trace_pow_eq_poly (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M ^ k).trace = fin2TracePowPoly k M.trace (M * M).trace := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [fin2TracePowPoly]
  | one =>
    simp [fin2TracePowPoly]
  | more k ih0 ih1 =>
    rw [fin2_trace_pow_add_two, ih0, ih1]
    rfl

/-- Eq. (437): for every $k \in \mathbb{N}$, there exists a universal polynomial function
$P : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (independent of $M$) expressing
$\mathrm{tr}(M^k)$ in terms of $\mathrm{tr}(M)$ and $\mathrm{tr}(M^2)$ for all
$M \in M_2(\mathbb{R})$. -/
theorem fin2_trace_pow_determined (k : ℕ) :
    ∃ P : ℝ → ℝ → ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M ^ k).trace = P M.trace (M * M).trace :=
  ⟨fin2TracePowPoly k, fin2_trace_pow_eq_poly k⟩

theorem tracelessPart_isSymm {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : γ.IsSymm) (hT : T.IsSymm) :
    (tracelessPart γ T).IsSymm := by
  rw [tracelessPart_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hγ, hT]

theorem traceReversed_isSymm {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : γ.IsSymm) (hT : T.IsSymm) :
    (traceReversed γ T).IsSymm := by
  rw [traceReversed_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hγ, hT]

theorem tracelessPart_trace {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    stressTrace γ (tracelessPart γ T) = 0 := by
  rw [stressTrace_def, tracelessPart_def, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.nonsing_inv_mul γ hγ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, stressTrace_def]
  ring

theorem traceReversed_trace {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    stressTrace γ (traceReversed γ T) = -stressTrace γ T := by
  rw [stressTrace_def, traceReversed_def, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.nonsing_inv_mul γ hγ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, stressTrace_def]
  ring

theorem stress_eq_traceless_add_trace (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    T = tracelessPart γ T + ((1 / 2 : ℝ) * stressTrace γ T) • γ := by
  rw [tracelessPart_def, sub_add_cancel]

theorem stress_eq_traceReversed_add_trace (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    T = traceReversed γ T + stressTrace γ T • γ := by
  rw [traceReversed_def, sub_add_cancel]

theorem stress_eq_traceReversed_sub_trace {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    T = traceReversed γ T - stressTrace γ (traceReversed γ T) • γ := by
  rw [traceReversed_trace hγ, neg_smul, sub_neg_eq_add, ← stress_eq_traceReversed_add_trace]

theorem rootTTOpSq_eq_traceless {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    rootTTOpSq γ T = (1 / 2 : ℝ) * stressSqTrace γ (tracelessPart γ T) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * T
  let c : ℝ := (1 / 2 : ℝ) * stressTrace γ T
  have hM : γ⁻¹ * tracelessPart γ T = M - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [tracelessPart_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ]
  have hsq : (M - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (M - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      M * M - c • M - c • M + (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [rootTTOpSq_def, stressSqTrace_def, stressSqTrace_def, hM, hsq]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, M, c, ← stressTrace_def, ← stressSqTrace_def]
  ring

theorem rootTTOpSq_eq_neg_det_mixed {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    rootTTOpSq γ T = -(γ⁻¹ * tracelessPart γ T).det := by
  have htr : (γ⁻¹ * tracelessPart γ T).trace = 0 := by
    rw [← stressTrace_def, tracelessPart_trace hγ]
  have h := fin2_trace_sq_sub_trace_sq (γ⁻¹ * tracelessPart γ T)
  rw [htr] at h
  rw [rootTTOpSq_eq_traceless hγ, stressSqTrace_def]
  linarith

theorem rootTTOpSq_eq_neg_det_div_det {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    rootTTOpSq γ T = -(tracelessPart γ T).det / γ.det := by
  rw [rootTTOpSq_eq_neg_det_mixed hγ, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  have h0 : γ.det ≠ 0 := hγ.ne_zero
  field_simp [h0]

/-- Repair of eq. (420): $\mathcal{R} = \sqrt{-\det(\gamma^{-1}\widetilde{T})}$ for every metric
with $\det \gamma \neq 0$. -/
theorem rootTTOperator_eq_sqrt_neg_det_mixed {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    rootTTOperator γ T = Real.sqrt (-(γ⁻¹ * tracelessPart γ T).det) := by
  rw [rootTTOperator_def, rootTTOpSq_eq_neg_det_mixed hγ]

/-- When $\det \gamma = 1$ (e.g. unit Euclidean metric), eq. (420)
$\mathcal{R} = \sqrt{-\det(\widetilde{T})}$ holds. -/
theorem rootTTOperator_eq_sqrt_neg_det_of_det_eq_one {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : γ.det = 1) :
    rootTTOperator γ T = Real.sqrt (-(tracelessPart γ T).det) := by
  have hu : IsUnit γ.det := by rw [hγ]; exact isUnit_one
  rw [rootTTOperator_def, rootTTOpSq_eq_neg_det_div_det hu, hγ]
  simp

/-- When $\det \gamma = -1$ (e.g. 2D Minkowski metric), the corrected lowered-index determinant
formula is $\mathcal{R} = \sqrt{\det(\widetilde{T})}$. -/
theorem rootTTOperator_eq_sqrt_det_of_det_eq_neg_one {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : γ.det = -1) :
    rootTTOperator γ T = Real.sqrt (tracelessPart γ T).det := by
  have hu : IsUnit γ.det := by rw [hγ]; exact isUnit_one.neg
  rw [rootTTOperator_def, rootTTOpSq_eq_neg_det_div_det hu, hγ]
  simp

/-- Counterexample to eq. (420) $\mathcal{R} = \sqrt{-\det(\widetilde{T}_{\alpha\beta})}$ when
$\det \gamma \neq 1$: on the Ba\~nados boundary metric $ds^2 = du\,dv$ with
$\gamma = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 0 \end{pmatrix}$ ($\det \gamma = -1/4$) and traceless
$T = \begin{pmatrix} 1/2 & 0 \\ 0 & 1/2 \end{pmatrix}$, we have $\mathcal{R} = 1$ whereas
$-\det(\widetilde{T}) = -1/4 < 0$ and $\sqrt{-\det(\widetilde{T})} = 0$. -/
theorem erratum_rootTT_det_down_counterexample :
    let γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0] ]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![(1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)] ]
    IsLorentzianMatrix2 γ ∧ stressTrace γ T = 0 ∧
      rootTTOperator γ T = 1 ∧
      -(tracelessPart γ T).det = -(1 / 4 : ℝ) ∧
      Real.sqrt (-(tracelessPart γ T).det) ≠ rootTTOperator γ T := by
  intro γ T
  have hsymm : γ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
  have hdet : γ.det = -(1 / 4 : ℝ) := by
    rw [Matrix.det_fin_two]; norm_num [γ]
  have hinv : γ⁻¹ = Matrix.of ![ ![0, (2 : ℝ)], ![(2 : ℝ), 0] ] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [γ]
  have htr : stressTrace γ T = 0 := by
    rw [stressTrace_def, hinv]
    simp [Matrix.trace, T]
  have hsq : stressSqTrace γ T = 2 := by
    rw [stressSqTrace_def, hinv]
    simp [Matrix.trace, T]
    norm_num
  have hR2 : rootTTOpSq γ T = 1 := by
    rw [rootTTOpSq_def, htr, hsq]; norm_num
  have hR : rootTTOperator γ T = 1 := by
    rw [rootTTOperator_def, hR2, Real.sqrt_one]
  have hTt : tracelessPart γ T = T := by
    rw [tracelessPart_def, htr]; simp
  have hdetTt : -(tracelessPart γ T).det = -(1 / 4 : ℝ) := by
    rw [hTt, Matrix.det_fin_two]; norm_num [T]
  refine ⟨⟨hsymm, by rw [hdet]; norm_num⟩, htr, hR, hdetTt, ?_⟩
  rw [hdetTt, hR, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  norm_num

/-- Eq. (874): for a traceless stress tensor, $(\widetilde{T} \gamma^{-1} \widetilde{T}) =
\mathcal{R}^2 \gamma$. -/
theorem traceless_sq_eq_rootTTOpSq_smul {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    tracelessPart γ T * γ⁻¹ * tracelessPart γ T = rootTTOpSq γ T • γ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * tracelessPart γ T
  have htr : M.trace = 0 := by
    dsimp [M]; rw [← stressTrace_def, tracelessPart_trace hγ]
  have hdet : M.det = -rootTTOpSq γ T := by
    dsimp [M]; rw [rootTTOpSq_eq_neg_det_mixed hγ]; ring
  have hch := fin2_cayleyHamilton M
  rw [htr, zero_smul, sub_zero, hdet] at hch
  have hM2 : M * M = rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h' : M * M - rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      simpa [sub_eq_add_neg, neg_smul] using hch
    exact sub_eq_zero.mp h'
  calc
    tracelessPart γ T * γ⁻¹ * tracelessPart γ T
        = (γ * γ⁻¹) * (tracelessPart γ T * γ⁻¹ * tracelessPart γ T) := by
            rw [Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
    _ = γ * (M * M) := by
            simp [M, Matrix.mul_assoc]
    _ = γ * (rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hM2]
    _ = rootTTOpSq γ T • γ := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- Eq. (996)--(1002): decomposition of $T \gamma^{-1} T$ into $\gamma$ and $\widetilde{T}$. -/
theorem stress_sq_decomp {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    T * γ⁻¹ * T =
      (rootTTOpSq γ T + (1 / 4 : ℝ) * stressTrace γ T ^ 2) • γ +
        stressTrace γ T • tracelessPart γ T := by
  let Tt := tracelessPart γ T
  let c : ℝ := (1 / 2 : ℝ) * stressTrace γ T
  have hT : T = Tt + c • γ := stress_eq_traceless_add_trace γ T
  have h1 : (Tt + c • γ) * γ⁻¹ = Tt * γ⁻¹ + c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_mul, smul_mul_assoc, Matrix.mul_nonsing_inv γ hγ]
  have h2 : (Tt * γ⁻¹ + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Tt + c • γ) =
      Tt * γ⁻¹ * Tt + c • (Tt * (γ⁻¹ * γ)) + c • Tt + (c * c) • γ := by
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, one_mul, smul_smul, Matrix.mul_assoc (Tt) γ⁻¹ γ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    T * γ⁻¹ * T = (Tt + c • γ) * γ⁻¹ * (Tt + c • γ) := by rw [hT]
    _ = (Tt * γ⁻¹ + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Tt + c • γ) := by rw [h1]
    _ = Tt * γ⁻¹ * Tt + c • (Tt * (γ⁻¹ * γ)) + c • Tt + (c * c) • γ := h2
    _ = rootTTOpSq γ T • γ + c • Tt + c • Tt + (c * c) • γ := by
          rw [Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one, traceless_sq_eq_rootTTOpSq_smul hγ]
    _ = (rootTTOpSq γ T + (1 / 4 : ℝ) * stressTrace γ T ^ 2) • γ +
          stressTrace γ T • Tt := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
          ring

end

end Papers.arxiv_2304_08723
