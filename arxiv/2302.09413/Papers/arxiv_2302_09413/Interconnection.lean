module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v1), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09413.StateAndFilter

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear System Interconnections, Sum/Product Norm Lemmas, and Closed-Loop Equivalences

Formalization of the system interconnections (`\mathcal{S}_1 + \mathcal{S}_2`,
`\mathcal{S}_2 \mathcal{S}_1`), Appendix Lemmas 2–3, and state-space similarity equivalences for
output-feedback closed loops from Alexey Peregudin and Igor Furtat, *New Dualities in Linear
Systems and Optimal Output Control under Bounded Disturbances* (`arXiv:2302.09413v1`,
`main.tex`).

## Main declarations

- **System interconnections and similarity invariance** (with `ProperLTI` imported from
  `Papers/arxiv_2302_09413/Defs.lean`):
  `Papers.arxiv_2302_09413.systemSum`, `Papers.arxiv_2302_09413.systemSum_def`,
  `Papers.arxiv_2302_09413.systemProdLeftStrict`,
  `Papers.arxiv_2302_09413.systemProdLeftStrict_def`,
  `Papers.arxiv_2302_09413.systemProdRightStrict`,
  `Papers.arxiv_2302_09413.systemProdRightStrict_def`,
  `Papers.arxiv_2302_09413.isHurwitzStable_fromBlocks_zero₁₂`,
  `Papers.arxiv_2302_09413.isHurwitzStable_fromBlocks_zero₂₁`,
  `Papers.arxiv_2302_09413.isHurwitzStable_conj_of_mul_eq_one`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_conj_of_mul_eq_one`.
- **Parallel sum-norm identity, counterexample, and orthogonal repairs**:
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_eq_add_cross`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_iff`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_of_input_orth`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_of_output_orth`,
  `Papers.arxiv_2302_09413.not_lemma_sum_norm`.
- **Cascade product-norm identities**:
  `Papers.arxiv_2302_09413.epsAlphaNormSq_product_left`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_product_right`.
- **Output-feedback closed-loop realizations and similarity equivalences**:
  `Papers.arxiv_2302_09413.outputFeedbackClosedLoop`,
  `Papers.arxiv_2302_09413.outputFeedbackClosedLoop_def`,
  `Papers.arxiv_2302_09413.outputFeedbackErrorClosedLoop`,
  `Papers.arxiv_2302_09413.outputFeedbackErrorClosedLoop_def`,
  `Papers.arxiv_2302_09413.outputFeedbackObserverErrorClosedLoop`,
  `Papers.arxiv_2302_09413.outputFeedbackObserverErrorClosedLoop_def`,
  `Papers.arxiv_2302_09413.outputFeedbackClosedLoop_isHurwitzStable_iff_error`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_outputFeedbackClosedLoop_eq_error`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_outputFeedbackError_eq_observerError`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v1`), Appendix
Subsection "Proof of Theorem 8":
- `\label{lemma:sum-norm}`: `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_eq_add_cross`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_iff`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_of_input_orth`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_systemSum_of_output_orth` (with counterexample
  `Papers.arxiv_2302_09413.not_lemma_sum_norm`).
- `\label{lemma:product-norm}`: `Papers.arxiv_2302_09413.epsAlphaNormSq_product_left` (part (i)),
  `Papers.arxiv_2302_09413.epsAlphaNormSq_product_right` (part (ii)).
- Closed-loop realizations:
  `Papers.arxiv_2302_09413.outputFeedbackClosedLoop`,
  `Papers.arxiv_2302_09413.outputFeedbackErrorClosedLoop`,
  `Papers.arxiv_2302_09413.outputFeedbackObserverErrorClosedLoop`.

## Formalization notes

- **`\label{lemma:sum-norm}`**: The paper claims
  $\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(\alpha)}^2 =
  \|\mathcal{S}_1\|_{\varepsilon(\alpha)}^2 + \|\mathcal{S}_2\|_{\varepsilon(\alpha)}^2$
  for any well-defined parallel sum $\mathcal{S}_1 + \mathcal{S}_2$, claiming block-diagonal
  Gramians $\mathrm{diag}(P_1, P_2)$ and $\mathrm{diag}(Q_1, Q_2)$. In reality the cross-Gramian
  blocks $P_{12}, Q_{12}$ satisfy coupled Sylvester equations and contribute
  $2\,\mathrm{trace}(C_1 P_{12} C_2^\top)$; for the minimal pair
  $\mathcal{S}_1 = (-1, 1, 1)$ and $\mathcal{S}_2 = (-2, 1, 1)$ at $\alpha = 1$ (whose parallel
  sum $\mathcal{S}_1 + \mathcal{S}_2$ is itself controllable, observable, Hurwitz stable, and
  full-rank in $B$ and $C$),
  $\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(1)}^2 = \frac{7}{3} \neq \frac{4}{3} =
  \|\mathcal{S}_1\|_{\varepsilon(1)}^2 + \|\mathcal{S}_2\|_{\varepsilon(1)}^2$
  (`not_lemma_sum_norm`). The exact identity and orthogonal sufficiency conditions ($B_1 B_2^\top
  = 0$ or $C_1^\top C_2 = 0$) are formalized here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open scoped Matrix

/-! ### 1. System Interconnections and Similarity Invariance -/

section Interconnections

section SumDefs

variable {n₁ n₂ m k : Type*}

/-- Parallel sum $\mathcal{S}_1 + \mathcal{S}_2$ of two strictly proper LTI systems sharing input
and output dimensions. -/
def systemSum (S₁ : StrictProperLTI n₁ m k) (S₂ : StrictProperLTI n₂ m k) :
    StrictProperLTI (n₁ ⊕ n₂) m k where
  A := Matrix.fromBlocks S₁.A 0 0 S₂.A
  B := Matrix.fromRows S₁.B S₂.B
  C := Matrix.fromCols S₁.C S₂.C

/-- Definitional unfolding of `Papers.arxiv_2302_09413.systemSum`. -/
theorem systemSum_def (S₁ : StrictProperLTI n₁ m k) (S₂ : StrictProperLTI n₂ m k) :
    systemSum S₁ S₂ =
      ⟨Matrix.fromBlocks S₁.A 0 0 S₂.A, Matrix.fromRows S₁.B S₂.B, Matrix.fromCols S₁.C S₂.C⟩ :=
  rfl

@[simp, grind =]
theorem systemSum_A (S₁ : StrictProperLTI n₁ m k) (S₂ : StrictProperLTI n₂ m k) :
    (systemSum S₁ S₂).A = Matrix.fromBlocks S₁.A 0 0 S₂.A := rfl

@[simp, grind =]
theorem systemSum_B (S₁ : StrictProperLTI n₁ m k) (S₂ : StrictProperLTI n₂ m k) :
    (systemSum S₁ S₂).B = Matrix.fromRows S₁.B S₂.B := rfl

@[simp, grind =]
theorem systemSum_C (S₁ : StrictProperLTI n₁ m k) (S₂ : StrictProperLTI n₂ m k) :
    (systemSum S₁ S₂).C = Matrix.fromCols S₁.C S₂.C := rfl

end SumDefs

section ProdDefs

variable {n₁ n₂ m p k : Type*} [Fintype p]

/-- Series cascade $\mathcal{S}_2 \mathcal{S}_1$ where $\mathcal{S}_1$ is strictly proper and
$\mathcal{S}_2$ is proper. -/
def systemProdLeftStrict (S₂ : ProperLTI n₂ p k) (S₁ : StrictProperLTI n₁ m p) :
    StrictProperLTI (n₁ ⊕ n₂) m k where
  A := Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A
  B := Matrix.fromRows S₁.B 0
  C := Matrix.fromCols (S₂.D * S₁.C) S₂.C

/-- Definitional unfolding of `Papers.arxiv_2302_09413.systemProdLeftStrict`. -/
theorem systemProdLeftStrict_def (S₂ : ProperLTI n₂ p k) (S₁ : StrictProperLTI n₁ m p) :
    systemProdLeftStrict S₂ S₁ =
      ⟨Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A, Matrix.fromRows S₁.B 0,
        Matrix.fromCols (S₂.D * S₁.C) S₂.C⟩ := rfl

@[simp, grind =]
theorem systemProdLeftStrict_A (S₂ : ProperLTI n₂ p k) (S₁ : StrictProperLTI n₁ m p) :
    (systemProdLeftStrict S₂ S₁).A = Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A := rfl

@[simp, grind =]
theorem systemProdLeftStrict_B (S₂ : ProperLTI n₂ p k) (S₁ : StrictProperLTI n₁ m p) :
    (systemProdLeftStrict S₂ S₁).B = Matrix.fromRows S₁.B 0 := rfl

@[simp, grind =]
theorem systemProdLeftStrict_C (S₂ : ProperLTI n₂ p k) (S₁ : StrictProperLTI n₁ m p) :
    (systemProdLeftStrict S₂ S₁).C = Matrix.fromCols (S₂.D * S₁.C) S₂.C := rfl

/-- Series cascade $\mathcal{S}_2 \mathcal{S}_1$ where $\mathcal{S}_1$ is proper and
$\mathcal{S}_2$ is strictly proper. -/
def systemProdRightStrict (S₂ : StrictProperLTI n₂ p k) (S₁ : ProperLTI n₁ m p) :
    StrictProperLTI (n₁ ⊕ n₂) m k where
  A := Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A
  B := Matrix.fromRows S₁.B (S₂.B * S₁.D)
  C := Matrix.fromCols 0 S₂.C

/-- Definitional unfolding of `Papers.arxiv_2302_09413.systemProdRightStrict`. -/
theorem systemProdRightStrict_def (S₂ : StrictProperLTI n₂ p k) (S₁ : ProperLTI n₁ m p) :
    systemProdRightStrict S₂ S₁ =
      ⟨Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A, Matrix.fromRows S₁.B (S₂.B * S₁.D),
        Matrix.fromCols 0 S₂.C⟩ := rfl

@[simp, grind =]
theorem systemProdRightStrict_A (S₂ : StrictProperLTI n₂ p k) (S₁ : ProperLTI n₁ m p) :
    (systemProdRightStrict S₂ S₁).A = Matrix.fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A := rfl

@[simp, grind =]
theorem systemProdRightStrict_B (S₂ : StrictProperLTI n₂ p k) (S₁ : ProperLTI n₁ m p) :
    (systemProdRightStrict S₂ S₁).B = Matrix.fromRows S₁.B (S₂.B * S₁.D) := rfl

@[simp, grind =]
theorem systemProdRightStrict_C (S₂ : StrictProperLTI n₂ p k) (S₁ : ProperLTI n₁ m p) :
    (systemProdRightStrict S₂ S₁).C = Matrix.fromCols 0 S₂.C := rfl

end ProdDefs

end Interconnections

section BlockAndSimilarity

/-- A block lower-triangular real matrix `fromBlocks M₁₁ 0 M₂₁ M₂₂` is Hurwitz stable whenever
both diagonal blocks `M₁₁` and `M₂₂` are Hurwitz stable. -/
theorem isHurwitzStable_fromBlocks_zero₁₂ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {M₁₁ : Matrix n₁ n₁ ℝ} {M₂₁ : Matrix n₂ n₁ ℝ}
    {M₂₂ : Matrix n₂ n₂ ℝ} (h₁ : M₁₁.IsHurwitzStable) (h₂ : M₂₂.IsHurwitzStable) :
    (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact Matrix.isHurwitzStable_iff.mp h₁ z h
  · exact Matrix.isHurwitzStable_iff.mp h₂ z h

/-- A block upper-triangular real matrix `fromBlocks M₁₁ M₁₂ 0 M₂₂` is Hurwitz stable whenever
both diagonal blocks `M₁₁` and `M₂₂` are Hurwitz stable. -/
theorem isHurwitzStable_fromBlocks_zero₂₁ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {M₁₁ : Matrix n₁ n₁ ℝ} {M₁₂ : Matrix n₁ n₂ ℝ}
    {M₂₂ : Matrix n₂ n₂ ℝ} (h₁ : M₁₁.IsHurwitzStable) (h₂ : M₂₂.IsHurwitzStable) :
    (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact Matrix.isHurwitzStable_iff.mp h₁ z h
  · exact Matrix.isHurwitzStable_iff.mp h₂ z h

/-- Hurwitz stability is invariant under similarity `U * M * V` with `U * V = 1` and
`V * U = 1`. -/
theorem isHurwitzStable_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U V M : Matrix n n ℝ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (U * M * V).IsHurwitzStable ↔ M.IsHurwitzStable := by
  have hdet : U.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hUV
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hcomm : (U * M * V) * U = U * M := by
    rw [Matrix.mul_assoc (U * M) V U, hVU, Matrix.mul_one]
  have hchar : (U * M * V).charpoly = M.charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul hdet hcomm
  simp only [Matrix.isHurwitzStable_iff, hchar]

/-- State-space similarity `x ↦ U x` (with `U * V = 1`, `V * U = 1`) preserves
`epsAlphaNormSq`. -/
theorem epsAlphaNormSq_conj_of_mul_eq_one {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] {S : StrictProperLTI n m k} {U V : Matrix n n ℝ} {α : ℝ}
    (hα : 0 < α) (hUV : U * V = 1) (hVU : V * U = 1)
    (hH : (S.A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    epsAlphaNormSq ⟨U * S.A * V, U * S.B, S.C * V⟩ α = epsAlphaNormSq S α := by
  let S' : StrictProperLTI n m k := ⟨U * S.A * V, U * S.B, S.C * V⟩
  have hshift : S'.A + (α / 2) • (1 : Matrix n n ℝ) =
      U * (S.A + (α / 2) • (1 : Matrix n n ℝ)) * V := by
    simp only [S', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUV]
  have hH' : (S'.A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    rw [hshift]
    exact (isHurwitzStable_conj_of_mul_eq_one hUV hVU).mpr hH
  let P : Matrix n n ℝ :=
    Matrix.infiniteControllabilityGramian (S.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.B)
  have hP_lyap : S.A * P + P * S.Aᵀ + α • P + α⁻¹ • (S.B * S.Bᵀ) = 0 :=
    infiniteControllabilityGramian_shifted_eq S.B hα hH
  let P' : Matrix n n ℝ := U * P * Uᵀ
  have hVU_t : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hP'_lyap : S'.A * P' + P' * S'.Aᵀ + α • P' + α⁻¹ • (S'.B * S'.Bᵀ) = 0 := by
    have h1 : S'.A * P' = U * (S.A * P) * Uᵀ := by
      calc (U * S.A * V) * (U * P * Uᵀ)
          = U * S.A * (V * U) * P * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (S.A * P) * Uᵀ := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : P' * S'.Aᵀ = U * (P * S.Aᵀ) * Uᵀ := by
      calc (U * P * Uᵀ) * (U * S.A * V)ᵀ
          = U * P * (Uᵀ * Vᵀ) * S.Aᵀ * Uᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = U * (P * S.Aᵀ) * Uᵀ := by rw [hVU_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h3 : S'.B * S'.Bᵀ = U * (S.B * S.Bᵀ) * Uᵀ := by
      rw [Matrix.transpose_mul]; simp only [S', Matrix.mul_assoc]
    rw [h1, h2, h3]
    calc U * (S.A * P) * Uᵀ + U * (P * S.Aᵀ) * Uᵀ + α • (U * P * Uᵀ) +
          α⁻¹ • (U * (S.B * S.Bᵀ) * Uᵀ)
        = U * (S.A * P + P * S.Aᵀ + α • P + α⁻¹ • (S.B * S.Bᵀ)) * Uᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = 0 := by rw [hP_lyap, Matrix.mul_zero, Matrix.zero_mul]
  rw [epsAlphaNormSq_eq_trace_of_alpha_reachability hα hH' hP'_lyap, epsAlphaNormSq_def]
  have htr : S'.C * P' * S'.Cᵀ = S.C * P * S.Cᵀ := by
    calc (S.C * V) * (U * P * Uᵀ) * (S.C * V)ᵀ
        = S.C * (V * U) * P * (Uᵀ * Vᵀ) * S.Cᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S.C * P * S.Cᵀ := by rw [hVU, hVU_t, Matrix.mul_one, Matrix.mul_one]
  rw [htr]

end BlockAndSimilarity

/-! ### 2. Parallel Sum Norm Identity and Counterexample -/

section SumNorm

private lemma smul_inv_sqrt_sq {α : ℝ} (hα : 0 < α) :
    (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hα.le]

/-- **Exact parallel-sum $\varepsilon(\alpha)$-norm formula (repaired `\label{lemma:sum-norm}`)**:
for $\alpha > 0$ and Hurwitz-stable shifted systems $S_1, S_2$, `systemSum S₁ S₂` has Hurwitz-stable
shift and satisfies
$\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(\alpha)}^2 =
\|\mathcal{S}_1\|_{\varepsilon(\alpha)}^2 + \|\mathcal{S}_2\|_{\varepsilon(\alpha)}^2 +
2\,\mathrm{trace}(C_1 P_{12} C_2^\top)$, where $P_{12}$ is the upper-right cross-Gramian block
solving $(A_1 + \frac{\alpha}{2} I) P_{12} + P_{12} (A_2 + \frac{\alpha}{2} I)^\top +
\alpha^{-1} B_1 B_2^\top = 0$. -/
theorem epsAlphaNormSq_systemSum_eq_add_cross {n₁ n₂ m k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype k]
    {S₁ : StrictProperLTI n₁ m k} {S₂ : StrictProperLTI n₂ m k} {α : ℝ} (hα : 0 < α)
    (h₁ : (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)).IsHurwitzStable)
    (h₂ : (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ)).IsHurwitzStable) :
    let P_sum := Matrix.infiniteControllabilityGramian
      ((systemSum S₁ S₂).A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)
    let P₁₂ := P_sum.toBlocks₁₂
    ((systemSum S₁ S₂).A + (α / 2) • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable ∧
      (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)) * P₁₂ +
          P₁₂ * (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ))ᵀ + α⁻¹ • (S₁.B * S₂.Bᵀ) = 0 ∧
      epsAlphaNormSq (systemSum S₁ S₂) α =
        epsAlphaNormSq S₁ α + epsAlphaNormSq S₂ α + 2 * (S₁.C * P₁₂ * S₂.Cᵀ).trace := by
  intro P_sum P₁₂
  have hA_sum_eq :
      (systemSum S₁ S₂).A + (α / 2) • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) =
        Matrix.fromBlocks (S₁.A + (α / 2) • 1) 0 0 (S₂.A + (α / 2) • 1) := by
    simp only [systemSum_A, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero]
  have hH_sum :
      ((systemSum S₁ S₂).A + (α / 2) • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable := by
    rw [hA_sum_eq]
    exact isHurwitzStable_fromBlocks_zero₂₁ h₁ h₂
  have hgram := hH_sum.mul_infiniteControllabilityGramian_add_mul_transpose
    ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)
  change ((systemSum S₁ S₂).A + (α / 2) • 1) * P_sum +
      P_sum * ((systemSum S₁ S₂).A + (α / 2) • 1)ᵀ =
    -(((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B) *
      ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)ᵀ) at hgram
  have hB_sq :
      ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B) * ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)ᵀ =
        Matrix.fromBlocks (α⁻¹ • (S₁.B * S₁.Bᵀ)) (α⁻¹ • (S₁.B * S₂.Bᵀ))
          (α⁻¹ • (S₂.B * S₁.Bᵀ)) (α⁻¹ • (S₂.B * S₂.Bᵀ)) := by
    rw [systemSum_B, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_inv_sqrt_sq hα, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
      Matrix.fromBlocks_smul]
  rw [← Matrix.fromBlocks_toBlocks P_sum, hA_sum_eq, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hB_sq,
    Matrix.fromBlocks_neg] at hgram
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero,
    Matrix.fromBlocks_inj] at hgram
  obtain ⟨h11, h12, -, h22⟩ := hgram
  have hP11 :
      P_sum.toBlocks₁₁ =
        Matrix.infiniteControllabilityGramian (S₁.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₁.B) := by
    refine h₁.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_inv_sqrt_sq hα]
    exact h11
  have hP22 :
      P_sum.toBlocks₂₂ =
        Matrix.infiniteControllabilityGramian (S₂.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₂.B) := by
    refine h₂.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_inv_sqrt_sq hα]
    exact h22
  have hP_symm := Matrix.isSymm_infiniteControllabilityGramian
    ((systemSum S₁ S₂).A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)
  have hP21 : P_sum.toBlocks₂₁ = P₁₂ᵀ := by
    have htr : (Matrix.fromBlocks P_sum.toBlocks₁₁ P_sum.toBlocks₁₂ P_sum.toBlocks₂₁
        P_sum.toBlocks₂₂)ᵀ =
        Matrix.fromBlocks P_sum.toBlocks₁₁ P_sum.toBlocks₁₂ P_sum.toBlocks₂₁ P_sum.toBlocks₂₂ := by
      rw [Matrix.fromBlocks_toBlocks]; exact hP_symm.eq
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj] at htr
    exact htr.2.2.1.symm
  have h12_eq :
      (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)) * P₁₂ +
          P₁₂ * (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ))ᵀ + α⁻¹ • (S₁.B * S₂.Bᵀ) = 0 :=
    add_eq_zero_iff_eq_neg.mpr h12
  have hnorm_eq : epsAlphaNormSq (systemSum S₁ S₂) α =
      epsAlphaNormSq S₁ α + epsAlphaNormSq S₂ α + 2 * (S₁.C * P₁₂ * S₂.Cᵀ).trace := by
    rw [epsAlphaNormSq_def]
    have hmulC :
        (systemSum S₁ S₂).C * P_sum * (systemSum S₁ S₂).Cᵀ =
          S₁.C * P_sum.toBlocks₁₁ * S₁.Cᵀ + S₂.C * P₁₂ᵀ * S₁.Cᵀ +
            S₁.C * P₁₂ * S₂.Cᵀ + S₂.C * P_sum.toBlocks₂₂ * S₂.Cᵀ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks P_sum]
      rw [systemSum_C, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows, hP21]
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel
    have htr_cross : (S₂.C * P₁₂ᵀ * S₁.Cᵀ).trace = (S₁.C * P₁₂ * S₂.Cᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
    change ((systemSum S₁ S₂).C * P_sum * (systemSum S₁ S₂).Cᵀ).trace = _
    rw [hmulC, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr_cross, hP11, hP22,
      ← epsAlphaNormSq_def, ← epsAlphaNormSq_def]
    ring
  exact ⟨hH_sum, h12_eq, hnorm_eq⟩

/-- Exact characterization of when `\label{lemma:sum-norm}` holds (`trace(C₁ P₁₂ C₂ᵀ) = 0`). -/
theorem epsAlphaNormSq_systemSum_iff {n₁ n₂ m k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype k]
    {S₁ : StrictProperLTI n₁ m k} {S₂ : StrictProperLTI n₂ m k} {α : ℝ} (hα : 0 < α)
    (h₁ : (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)).IsHurwitzStable)
    (h₂ : (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ)).IsHurwitzStable) :
    epsAlphaNormSq (systemSum S₁ S₂) α = epsAlphaNormSq S₁ α + epsAlphaNormSq S₂ α ↔
      (S₁.C * (Matrix.infiniteControllabilityGramian
        ((systemSum S₁ S₂).A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • (systemSum S₁ S₂).B)).toBlocks₁₂ *
        S₂.Cᵀ).trace = 0 := by
  have h := (epsAlphaNormSq_systemSum_eq_add_cross hα h₁ h₂).2.2
  rw [h]
  constructor <;> intro heq <;> linarith

/-- **Repaired Lemma 2, orthogonal input channels ($B_1 B_2^\top = 0$)**:
when $B_1 B_2^\top = 0$, $\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(\alpha)}^2 =
\|\mathcal{S}_1\|_{\varepsilon(\alpha)}^2 + \|\mathcal{S}_2\|_{\varepsilon(\alpha)}^2$. -/
theorem epsAlphaNormSq_systemSum_of_input_orth {n₁ n₂ m k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype k]
    {S₁ : StrictProperLTI n₁ m k} {S₂ : StrictProperLTI n₂ m k} {α : ℝ} (hα : 0 < α)
    (h₁ : (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)).IsHurwitzStable)
    (h₂ : (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ)).IsHurwitzStable)
    (hB : S₁.B * S₂.Bᵀ = 0) :
    epsAlphaNormSq (systemSum S₁ S₂) α = epsAlphaNormSq S₁ α + epsAlphaNormSq S₂ α := by
  have hH_sum := (epsAlphaNormSq_systemSum_eq_add_cross hα h₁ h₂).1
  let P₁ := Matrix.infiniteControllabilityGramian (S₁.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₁.B)
  let P₂ := Matrix.infiniteControllabilityGramian (S₂.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₂.B)
  have hL₁ : S₁.A * P₁ + P₁ * S₁.Aᵀ + α • P₁ + α⁻¹ • (S₁.B * S₁.Bᵀ) = 0 :=
    infiniteControllabilityGramian_shifted_eq S₁.B hα h₁
  have hL₂ : S₂.A * P₂ + P₂ * S₂.Aᵀ + α • P₂ + α⁻¹ • (S₂.B * S₂.Bᵀ) = 0 :=
    infiniteControllabilityGramian_shifted_eq S₂.B hα h₂
  have hB₂₁ : S₂.B * S₁.Bᵀ = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hB
  let P_diag := Matrix.fromBlocks P₁ 0 0 P₂
  have hP_lyap :
      (systemSum S₁ S₂).A * P_diag + P_diag * (systemSum S₁ S₂).Aᵀ + α • P_diag +
        α⁻¹ • ((systemSum S₁ S₂).B * (systemSum S₁ S₂).Bᵀ) = 0 := by
    rw [systemSum_A, systemSum_B, Matrix.transpose_fromRows, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols,
      hB, hB₂₁, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
      zero_add, hL₁, hL₂, Matrix.fromBlocks_zero]
  rw [epsAlphaNormSq_eq_trace_of_alpha_reachability hα hH_sum hP_lyap]
  rw [systemSum_C, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.trace_add, epsAlphaNormSq_def]
  rfl

/-- **Repaired Lemma 2, orthogonal output channels
($C_1^\top C_2 = 0$)**:
when $C_1^\top C_2 = 0$, $\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(\alpha)}^2 =
\|\mathcal{S}_1\|_{\varepsilon(\alpha)}^2 + \|\mathcal{S}_2\|_{\varepsilon(\alpha)}^2$. -/
theorem epsAlphaNormSq_systemSum_of_output_orth {n₁ n₂ m k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype k]
    {S₁ : StrictProperLTI n₁ m k} {S₂ : StrictProperLTI n₂ m k} {α : ℝ} (hα : 0 < α)
    (h₁ : (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)).IsHurwitzStable)
    (h₂ : (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ)).IsHurwitzStable)
    (hC : S₁.Cᵀ * S₂.C = 0) :
    epsAlphaNormSq (systemSum S₁ S₂) α = epsAlphaNormSq S₁ α + epsAlphaNormSq S₂ α := by
  have hH_sum := (epsAlphaNormSq_systemSum_eq_add_cross hα h₁ h₂).1
  let Q₁ := Matrix.infiniteControllabilityGramian (S₁.Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₁.Cᵀ)
  let Q₂ := Matrix.infiniteControllabilityGramian (S₂.Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S₂.Cᵀ)
  have hL₁ : Q₁ * S₁.A + S₁.Aᵀ * Q₁ + α • Q₁ + α⁻¹ • (S₁.Cᵀ * S₁.C) = 0 :=
    infiniteObservabilityGramian_shifted_eq S₁.C hα h₁
  have hL₂ : Q₂ * S₂.A + S₂.Aᵀ * Q₂ + α • Q₂ + α⁻¹ • (S₂.Cᵀ * S₂.C) = 0 :=
    infiniteObservabilityGramian_shifted_eq S₂.C hα h₂
  have hC₂₁ : S₂.Cᵀ * S₁.C = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hC
  let Q_diag := Matrix.fromBlocks Q₁ 0 0 Q₂
  have hQ_lyap :
      Q_diag * (systemSum S₁ S₂).A + (systemSum S₁ S₂).Aᵀ * Q_diag + α • Q_diag +
        α⁻¹ • ((systemSum S₁ S₂).Cᵀ * (systemSum S₁ S₂).C) = 0 := by
    rw [systemSum_A, systemSum_C, Matrix.transpose_fromCols, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols,
      hC, hC₂₁, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
      zero_add, hL₁, hL₂, Matrix.fromBlocks_zero]
  rw [epsAlphaNormSq_eq_trace_of_alpha_observability hα hH_sum hQ_lyap]
  rw [systemSum_B, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.trace_add]
  rw [← epsAlphaNormSq_transpose hα h₁, ← epsAlphaNormSq_transpose hα h₂, epsAlphaNormSq_def,
    epsAlphaNormSq_def]
  simp only [Matrix.transpose_transpose]
  rfl

/-- **Counterexample to literal Lemma 2**: taking
$\mathcal{S}_1 = (-1, 1, 1)$ and $\mathcal{S}_2 = (-2, 1, 1)$ on $\mathbb{R}^1$ and $\alpha = 1$,
$\mathcal{S}_1$, $\mathcal{S}_2$, and their parallel sum $\mathcal{S}_1 + \mathcal{S}_2$ all
satisfy every Section 2.2 standing assumption (Hurwitz stability, $\frac{1}{2}$-shifted Hurwitz
stability, controllability, observability, and full column/row rank of $B$ and $C$), yet
$\|\mathcal{S}_1 + \mathcal{S}_2\|_{\varepsilon(1)}^2 = \frac{7}{3} \neq \frac{4}{3} =
\|\mathcal{S}_1\|_{\varepsilon(1)}^2 + \|\mathcal{S}_2\|_{\varepsilon(1)}^2$. -/
theorem not_lemma_sum_norm :
    let S₁ : StrictProperLTI (Fin 1) (Fin 1) (Fin 1) :=
      ⟨-(1 : Matrix (Fin 1) (Fin 1) ℝ), 1, 1⟩
    let S₂ : StrictProperLTI (Fin 1) (Fin 1) (Fin 1) :=
      ⟨-(2 : Matrix (Fin 1) (Fin 1) ℝ), 1, 1⟩
    S₁.A.IsHurwitzStable ∧
      S₂.A.IsHurwitzStable ∧
      (systemSum S₁ S₂).A.IsHurwitzStable ∧
      (S₁.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
      (S₂.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
      ((systemSum S₁ S₂).A +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).IsHurwitzStable ∧
      Matrix.IsControllable S₁.A S₁.B ∧
      Matrix.IsObservable S₁.A S₁.C ∧
      Matrix.IsControllable S₂.A S₂.B ∧
      Matrix.IsObservable S₂.A S₂.C ∧
      Matrix.IsControllable (systemSum S₁ S₂).A (systemSum S₁ S₂).B ∧
      Matrix.IsObservable (systemSum S₁ S₂).A (systemSum S₁ S₂).C ∧
      Function.Injective S₁.B.mulVec ∧
      Function.Injective S₁.Cᵀ.mulVec ∧
      Function.Injective S₂.B.mulVec ∧
      Function.Injective S₂.Cᵀ.mulVec ∧
      Function.Injective (systemSum S₁ S₂).B.mulVec ∧
      Function.Injective (systemSum S₁ S₂).Cᵀ.mulVec ∧
      epsAlphaNormSq S₁ 1 = 1 ∧
      epsAlphaNormSq S₂ 1 = 1 / 3 ∧
      epsAlphaNormSq (systemSum S₁ S₂) 1 = 7 / 3 ∧
      epsAlphaNormSq (systemSum S₁ S₂) 1 ≠ epsAlphaNormSq S₁ 1 + epsAlphaNormSq S₂ 1 := by
  intro S₁ S₂
  have h2_00 : (2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2 := by
    rw [show (2 : Matrix (Fin 1) (Fin 1) ℝ) = 1 + 1 by norm_num]
    simp; norm_num
  have hS₁_A : S₁.A.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hS₂_A_eq : S₂.A = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S₂, h2_00]
  have hS₂_A : S₂.A.IsHurwitzStable := by
    rw [hS₂_A_eq, Matrix.isHurwitzStable_smul_one_iff]
    norm_num
  have hsum_A : (systemSum S₁ S₂).A.IsHurwitzStable := by
    rw [systemSum_A]
    exact isHurwitzStable_fromBlocks_zero₂₁ hS₁_A hS₂_A
  have hS₁_shift_eq : S₁.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S₁]; norm_num
  have hS₁_shift : (S₁.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable := by
    rw [hS₁_shift_eq, Matrix.isHurwitzStable_smul_one_iff]
    norm_num
  have hS₂_shift_eq : S₂.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S₂, h2_00]; norm_num
  have hS₂_shift : (S₂.A + (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable := by
    rw [hS₂_shift_eq, Matrix.isHurwitzStable_smul_one_iff]
    norm_num
  have hH_sum :
      ((systemSum S₁ S₂).A +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).IsHurwitzStable :=
    (epsAlphaNormSq_systemSum_eq_add_cross zero_lt_one hS₁_shift hS₂_shift).1
  have hobs₁ : Matrix.IsObservable S₁.A S₁.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa [S₁] using hv 0
  have hctrl₁ : Matrix.IsControllable S₁.A S₁.B := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field]
    simpa [S₁] using hobs₁
  have hobs₂ : Matrix.IsObservable S₂.A S₂.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa [S₂] using hv 0
  have hctrl₂ : Matrix.IsControllable S₂.A S₂.B := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field]
    have hA₂t : S₂.Aᵀ = S₂.A := by
      ext i j; fin_cases i; fin_cases j; simp [S₂]
    rw [hA₂t]
    simpa [S₂] using hobs₂
  have hobs_sum : Matrix.IsObservable (systemSum S₁ S₂).A (systemSum S₁ S₂).C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := congrFun (hv 0) 0
    have h1 := congrFun (hv 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one] at h1
    simp [S₁, S₂, h2_00, systemSum_A, systemSum_C, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] at h0 h1
    ext (i | i)
    · rw [Fin.eq_zero i]; change v (Sum.inl 0) = 0; linarith
    · rw [Fin.eq_zero i]; change v (Sum.inr 0) = 0; linarith
  have hctrl_sum : Matrix.IsControllable (systemSum S₁ S₂).A (systemSum S₁ S₂).B := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field]
    have hAt : (systemSum S₁ S₂).Aᵀ = (systemSum S₁ S₂).A := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [S₁, S₂, systemSum_A]
    have hBt : (systemSum S₁ S₂).Bᵀ = (systemSum S₁ S₂).C := by
      ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [S₁, S₂, systemSum_B, systemSum_C]
    rw [hAt, hBt]
    exact hobs_sum
  have hinj_B₁ : Function.Injective S₁.B.mulVec := by
    intro u v huv; simpa [S₁] using huv
  have hinj_C₁ : Function.Injective S₁.Cᵀ.mulVec := by
    intro u v huv; simpa [S₁] using huv
  have hinj_B₂ : Function.Injective S₂.B.mulVec := by
    intro u v huv; simpa [S₂] using huv
  have hinj_C₂ : Function.Injective S₂.Cᵀ.mulVec := by
    intro u v huv; simpa [S₂] using huv
  have hinj_Bsum : Function.Injective (systemSum S₁ S₂).B.mulVec := by
    intro u v huv
    ext i; fin_cases i
    simpa [S₁, S₂, systemSum_B, Matrix.mulVec, dotProduct] using congrFun huv (Sum.inl 0)
  have hinj_Csum : Function.Injective (systemSum S₁ S₂).Cᵀ.mulVec := by
    intro u v huv
    ext i; fin_cases i
    simpa [S₁, S₂, systemSum_C, Matrix.mulVec, dotProduct] using congrFun huv (Sum.inl 0)
  have hP₁ : S₁.A * (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ) * S₁.Aᵀ +
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ)⁻¹ • (S₁.B * S₁.Bᵀ) = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [S₁]
  have hnorm₁ : epsAlphaNormSq S₁ 1 = 1 := by
    rw [epsAlphaNormSq_eq_trace_of_alpha_reachability zero_lt_one hS₁_shift hP₁]
    simp [S₁]
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 3 : ℝ) • 1
  have hP₂ : S₂.A * P₂ + P₂ * S₂.Aᵀ + (1 : ℝ) • P₂ + (1 : ℝ)⁻¹ • (S₂.B * S₂.Bᵀ) = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [S₂, P₂, h2_00]; norm_num
  have hnorm₂ : epsAlphaNormSq S₂ 1 = 1 / 3 := by
    rw [epsAlphaNormSq_eq_trace_of_alpha_reachability zero_lt_one hS₂_shift hP₂]
    simp [S₂, P₂]
  let P_sum : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 3 : ℝ) • 1)
  have hP_sum : (systemSum S₁ S₂).A * P_sum + P_sum * (systemSum S₁ S₂).Aᵀ + (1 : ℝ) • P_sum +
      (1 : ℝ)⁻¹ • ((systemSum S₁ S₂).B * (systemSum S₁ S₂).Bᵀ) = 0 := by
    rw [systemSum_A, systemSum_B, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j)
    all_goals fin_cases i; fin_cases j; simp [S₁, S₂, P_sum, h2_00]
    norm_num
  have hnorm_sum : epsAlphaNormSq (systemSum S₁ S₂) 1 = 7 / 3 := by
    rw [epsAlphaNormSq_eq_trace_of_alpha_reachability zero_lt_one hH_sum hP_sum]
    simp [systemSum_C, P_sum, S₁, S₂, Matrix.trace, Matrix.mul_apply]
    norm_num
  refine ⟨hS₁_A, hS₂_A, hsum_A, hS₁_shift, hS₂_shift, hH_sum, hctrl₁, hobs₁, hctrl₂, hobs₂,
    hctrl_sum, hobs_sum, hinj_B₁, hinj_C₁, hinj_B₂, hinj_C₂, hinj_Bsum, hinj_Csum, hnorm₁,
    hnorm₂, hnorm_sum, ?_⟩
  rw [hnorm₁, hnorm₂, hnorm_sum]
  norm_num

end SumNorm

/-! ### 3. Cascade Product-Norm Identities -/

section ProductNorm

/-- **Lemma 3(i)**: if $Q_\alpha \succ 0$ solves `\label{ricQ}`
for $(A_2, B_2, C_2, D_2)$ with $C_2^\top D_2 = 0$, invertible $D_2^\top D_2$, observable
$(C_2, A_2)$, $K = -\alpha (D_2^\top D_2)^{-1} B_2^\top Q_\alpha$, and
$A_1 + \frac{\alpha}{2} I$ is Hurwitz stable, then the cascade $\mathcal{S}_2^* \mathcal{S}_1$
has Hurwitz-stable $\frac{\alpha}{2}$-shift and
$\|\mathcal{S}_2^* \mathcal{S}_1\|_{\varepsilon(\alpha)} =
\|\mathcal{S}_1'\|_{\varepsilon(\alpha)}$. -/
theorem epsAlphaNormSq_product_left {n₁ n₂ m p k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p] [DecidableEq p] [Fintype k]
    {S₁ : StrictProperLTI n₁ m p} {A₂ : Matrix n₂ n₂ ℝ} {B₂ : Matrix n₂ p ℝ}
    {C₂ : Matrix k n₂ ℝ} {D₂ : Matrix k p ℝ} {α : ℝ} {Q_α : Matrix n₂ n₂ ℝ}
    (hα : 0 < α) (hCD : C₂ᵀ * D₂ = 0) (hD : IsUnit (D₂ᵀ * D₂))
    (hobs : Matrix.IsObservable A₂ C₂) (hQ : IsStateFeedbackRiccatiEq A₂ B₂ C₂ D₂ α Q_α)
    (hS₁ : (S₁.A + (α / 2) • (1 : Matrix n₁ n₁ ℝ)).IsHurwitzStable) :
    let K := stateFeedbackOptimalGain B₂ D₂ α Q_α
    let S₂_star : ProperLTI n₂ p k := ⟨A₂ + B₂ * K, B₂, C₂ + D₂ * K, D₂⟩
    let S₁' : StrictProperLTI n₁ m k := ⟨S₁.A, S₁.B, D₂ * S₁.C⟩
    ((systemProdLeftStrict S₂_star S₁).A + (α / 2) •
        (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable ∧
      epsAlphaNormSq (systemProdLeftStrict S₂_star S₁) α = epsAlphaNormSq S₁' α ∧
      epsAlphaNorm (systemProdLeftStrict S₂_star S₁) α = epsAlphaNorm S₁' α := by
  intro K S₂_star S₁'
  obtain ⟨hS₂_shift, -, -, -, -⟩ :=
    optimal_stateFeedback_epsAlpha (B_w := B₂) hα hCD hD hobs hQ
  have hA_eq :
      (systemProdLeftStrict S₂_star S₁).A + (α / 2) • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) =
        Matrix.fromBlocks (S₁.A + (α / 2) • 1) 0 (B₂ * S₁.C) (A₂ + B₂ * K + (α / 2) • 1) := by
    simp only [systemProdLeftStrict_A, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero, S₂_star]
  have hH_bar :
      ((systemProdLeftStrict S₂_star S₁).A + (α / 2) •
        (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable := by
    rw [hA_eq]
    exact isHurwitzStable_fromBlocks_zero₁₂ hS₁ hS₂_shift
  let Q₁' := Matrix.infiniteControllabilityGramian (S₁.Aᵀ + (α / 2) • 1)
    ((Real.sqrt α)⁻¹ • S₁'.Cᵀ)
  have hQ₁'_lyap : Q₁' * S₁.A + S₁.Aᵀ * Q₁' + α • Q₁' + α⁻¹ • (S₁'.Cᵀ * S₁'.C) = 0 :=
    infiniteObservabilityGramian_shifted_eq S₁'.C hα hS₁
  have hQ₂_lyap :
      Q_α * (A₂ + B₂ * K) + (A₂ + B₂ * K)ᵀ * Q_α + α • Q_α +
        α⁻¹ • ((C₂ + D₂ * K)ᵀ * (C₂ + D₂ * K)) = 0 :=
    stateFeedbackOptimalGain_closedLoop_lyap hα hCD hD hQ
  have hDC : D₂ᵀ * C₂ = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hCD
  have hDDinv : (D₂ᵀ * D₂) * (D₂ᵀ * D₂)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hQ_symm : Q_α.IsSymm := hQ.1.isHermitian.isSymm
  have h12_eq : S₁.Cᵀ * B₂ᵀ * Q_α + α⁻¹ • (S₁.Cᵀ * D₂ᵀ * (C₂ + D₂ * K)) = 0 := by
    have hD_K : α⁻¹ • (D₂ᵀ * (C₂ + D₂ * K)) = -(B₂ᵀ * Q_α) := by
      rw [Matrix.mul_add, hDC, zero_add, ← Matrix.mul_assoc]
      simp only [K, stateFeedbackOptimalGain_def, Matrix.mul_neg, Matrix.mul_smul, smul_neg,
        smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      rw [← Matrix.mul_assoc (D₂ᵀ * D₂) ((D₂ᵀ * D₂)⁻¹ * B₂ᵀ) Q_α,
        ← Matrix.mul_assoc (D₂ᵀ * D₂) (D₂ᵀ * D₂)⁻¹ B₂ᵀ, hDDinv, Matrix.one_mul]
    rw [Matrix.mul_assoc S₁.Cᵀ D₂ᵀ (C₂ + D₂ * K), ← Matrix.mul_smul, hD_K, Matrix.mul_neg,
      ← Matrix.mul_assoc, add_neg_cancel]
  have h21_eq : Q_α * B₂ * S₁.C + α⁻¹ • ((C₂ + D₂ * K)ᵀ * D₂ * S₁.C) = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ_symm.eq, Matrix.transpose_zero]
    simpa only [Matrix.mul_assoc] using h12_eq
  let Q_bar : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := Matrix.fromBlocks Q₁' 0 0 Q_α
  have hQ_bar_lyap :
      Q_bar * (systemProdLeftStrict S₂_star S₁).A +
          (systemProdLeftStrict S₂_star S₁).Aᵀ * Q_bar + α • Q_bar +
          α⁻¹ • ((systemProdLeftStrict S₂_star S₁).Cᵀ *
            (systemProdLeftStrict S₂_star S₁).C) = 0 := by
    rw [systemProdLeftStrict_A, systemProdLeftStrict_C, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_fromCols, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_add,
      Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add,
      Matrix.transpose_mul, S₂_star]
    have h11 : Q₁' * S₁.A + S₁.Aᵀ * Q₁' + α • Q₁' + α⁻¹ • (S₁.Cᵀ * D₂ᵀ * (D₂ * S₁.C)) = 0 := by
      simpa only [S₁', Matrix.transpose_mul, Matrix.mul_assoc] using hQ₁'_lyap
    have h12 : S₁.Cᵀ * B₂ᵀ * Q_α + α⁻¹ • (S₁.Cᵀ * D₂ᵀ * (C₂ + D₂ * K)) = 0 := h12_eq
    have h21 : Q_α * (B₂ * S₁.C) + α⁻¹ • ((C₂ + D₂ * K)ᵀ * (D₂ * S₁.C)) = 0 := by
      simpa only [Matrix.mul_assoc] using h21_eq
    rw [h11, h12, h21, hQ₂_lyap, Matrix.fromBlocks_zero]
  have hnorm_sq : epsAlphaNormSq (systemProdLeftStrict S₂_star S₁) α = epsAlphaNormSq S₁' α := by
    rw [epsAlphaNormSq_eq_trace_of_alpha_observability hα hH_bar hQ_bar_lyap,
      epsAlphaNormSq_eq_trace_of_alpha_observability (S := S₁') hα hS₁ hQ₁'_lyap]
    rw [systemProdLeftStrict_B, Matrix.transpose_fromRows, Matrix.transpose_zero,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rfl
  exact ⟨hH_bar, hnorm_sq, by rw [epsAlphaNorm_def, epsAlphaNorm_def, hnorm_sq]⟩

/-- **Lemma 3(ii)**: if $P_\alpha \succ 0$ solves `\label{ricP}`
for $(A_1, B_1, C_1, D_1)$ with $B_1 D_1^\top = 0$, invertible $D_1 D_1^\top$, controllable
$(A_1, B_1)$, $L = -\alpha P_\alpha C_1^\top (D_1 D_1^\top)^{-1}$, and
$A_2 + \frac{\alpha}{2} I$ is Hurwitz stable, then the cascade $\mathcal{S}_2 \mathcal{S}_1^*$
has Hurwitz-stable $\frac{\alpha}{2}$-shift and
$\|\mathcal{S}_2 \mathcal{S}_1^*\|_{\varepsilon(\alpha)} =
\|\mathcal{S}_2'\|_{\varepsilon(\alpha)}$. -/
theorem epsAlphaNormSq_product_right {n₁ n₂ m p k : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p] [DecidableEq p] [Fintype k]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₁ m ℝ} {C₁ : Matrix p n₁ ℝ} {D₁ : Matrix p m ℝ}
    {S₂ : StrictProperLTI n₂ p k} {α : ℝ} {P_α : Matrix n₁ n₁ ℝ}
    (hα : 0 < α) (hBD : B₁ * D₁ᵀ = 0) (hD : IsUnit (D₁ * D₁ᵀ))
    (hctrl : Matrix.IsControllable A₁ B₁) (hP : IsFilterRiccatiEq A₁ B₁ C₁ D₁ α P_α)
    (hS₂ : (S₂.A + (α / 2) • (1 : Matrix n₂ n₂ ℝ)).IsHurwitzStable) :
    let L := filterOptimalGain C₁ D₁ α P_α
    let S₁_star : ProperLTI n₁ m p := ⟨A₁ + L * C₁, B₁ + L * D₁, C₁, D₁⟩
    let S₂' : StrictProperLTI n₂ m k := ⟨S₂.A, S₂.B * D₁, S₂.C⟩
    ((systemProdRightStrict S₂ S₁_star).A + (α / 2) •
        (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable ∧
      epsAlphaNormSq (systemProdRightStrict S₂ S₁_star) α = epsAlphaNormSq S₂' α ∧
      epsAlphaNorm (systemProdRightStrict S₂ S₁_star) α = epsAlphaNorm S₂' α := by
  intro L S₁_star S₂'
  obtain ⟨hS₁_shift, -, -, -, -⟩ :=
    optimal_filter_epsAlpha (C_z := C₁) hα hBD hD hctrl hP
  have hA_eq :
      (systemProdRightStrict S₂ S₁_star).A + (α / 2) • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) =
        Matrix.fromBlocks (A₁ + L * C₁ + (α / 2) • 1) 0 (S₂.B * C₁) (S₂.A + (α / 2) • 1) := by
    simp only [systemProdRightStrict_A, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero, S₁_star]
  have hH_bar :
      ((systemProdRightStrict S₂ S₁_star).A + (α / 2) •
        (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)).IsHurwitzStable := by
    rw [hA_eq]
    exact isHurwitzStable_fromBlocks_zero₁₂ hS₁_shift hS₂
  let P₂' := Matrix.infiniteControllabilityGramian (S₂.A + (α / 2) • 1)
    ((Real.sqrt α)⁻¹ • S₂'.B)
  have hP₂'_lyap : S₂.A * P₂' + P₂' * S₂.Aᵀ + α • P₂' + α⁻¹ • (S₂'.B * S₂'.Bᵀ) = 0 :=
    infiniteControllabilityGramian_shifted_eq S₂'.B hα hS₂
  have hP₁_lyap :
      (A₁ + L * C₁) * P_α + P_α * (A₁ + L * C₁)ᵀ + α • P_α +
        α⁻¹ • ((B₁ + L * D₁) * (B₁ + L * D₁)ᵀ) = 0 :=
    filterOptimalGain_closedLoop_lyap hα hBD hD hP
  have hDinvD : (D₁ * D₁ᵀ)⁻¹ * (D₁ * D₁ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hP_symm : P_α.IsSymm := hP.1.isHermitian.isSymm
  have h12_eq : P_α * C₁ᵀ * S₂.Bᵀ + α⁻¹ • ((B₁ + L * D₁) * D₁ᵀ * S₂.Bᵀ) = 0 := by
    have hL_D : α⁻¹ • ((B₁ + L * D₁) * D₁ᵀ) = -(P_α * C₁ᵀ) := by
      rw [Matrix.add_mul, hBD, zero_add, Matrix.mul_assoc L D₁ D₁ᵀ]
      simp only [L, filterOptimalGain_def, Matrix.neg_mul, Matrix.smul_mul, smul_neg, smul_smul,
        inv_mul_cancel₀ hα.ne', one_smul]
      rw [Matrix.mul_assoc (P_α * C₁ᵀ) (D₁ * D₁ᵀ)⁻¹ (D₁ * D₁ᵀ), hDinvD, Matrix.mul_one]
    rw [← Matrix.smul_mul, hL_D, Matrix.neg_mul, add_neg_cancel]
  have h21_eq : S₂.B * C₁ * P_α + α⁻¹ • (S₂.B * D₁ * (B₁ + L * D₁)ᵀ) = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP_symm.eq, Matrix.transpose_zero]
    simpa only [Matrix.mul_assoc] using h12_eq
  let P_bar : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := Matrix.fromBlocks P_α 0 0 P₂'
  have hP_bar_lyap :
      (systemProdRightStrict S₂ S₁_star).A * P_bar +
          P_bar * (systemProdRightStrict S₂ S₁_star).Aᵀ + α • P_bar +
          α⁻¹ • ((systemProdRightStrict S₂ S₁_star).B *
            (systemProdRightStrict S₂ S₁_star).Bᵀ) = 0 := by
    rw [systemProdRightStrict_A, systemProdRightStrict_B, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_fromRows, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_add,
      Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add,
      Matrix.transpose_mul, S₁_star]
    have h12 : P_α * (C₁ᵀ * S₂.Bᵀ) + α⁻¹ • ((B₁ + L * D₁) * (D₁ᵀ * S₂.Bᵀ)) = 0 := by
      simpa only [Matrix.mul_assoc] using h12_eq
    have h22 : S₂.A * P₂' + P₂' * S₂.Aᵀ + α • P₂' +
        α⁻¹ • (S₂.B * D₁ * (D₁ᵀ * S₂.Bᵀ)) = 0 := by
      simpa only [S₂', Matrix.transpose_mul, Matrix.mul_assoc] using hP₂'_lyap
    rw [hP₁_lyap, h12, h21_eq, h22, Matrix.fromBlocks_zero]
  have hnorm_sq : epsAlphaNormSq (systemProdRightStrict S₂ S₁_star) α = epsAlphaNormSq S₂' α := by
    rw [epsAlphaNormSq_eq_trace_of_alpha_reachability hα hH_bar hP_bar_lyap,
      epsAlphaNormSq_eq_trace_of_alpha_reachability (S := S₂') hα hS₂ hP₂'_lyap]
    rw [systemProdRightStrict_C, Matrix.transpose_fromCols, Matrix.transpose_zero,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add]
    rfl
  exact ⟨hH_bar, hnorm_sq, by rw [epsAlphaNorm_def, epsAlphaNorm_def, hnorm_sq]⟩

end ProductNorm

/-! ### 4. Output-Feedback Closed-Loop Realizations and Similarity Equivalences -/

section OutputFeedbackRealizations

variable {n m m_bar k k_bar : Type*} [Fintype m] [Fintype k]

/-- Output-feedback closed-loop system $\mathcal{S}_{KL}$ in $(x, \hat x)$ coordinates:
$\dot x = A x + B_2 K \hat x + B_1 w$,
$\dot{\hat x} = -L C_1 x + (A + B_2 K + L C_1) \hat x - L D_1 w$,
$z = C_2 x + D_2 K \hat x$. -/
def outputFeedbackClosedLoop (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ) (B₂ : Matrix n m ℝ)
    (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ) (D₂ : Matrix k_bar m ℝ)
    (K : Matrix m n ℝ) (L : Matrix n k ℝ) : StrictProperLTI (n ⊕ n) m_bar k_bar where
  A := Matrix.fromBlocks A (B₂ * K) (-(L * C₁)) (A + B₂ * K + L * C₁)
  B := Matrix.fromRows B₁ (-(L * D₁))
  C := Matrix.fromCols C₂ (D₂ * K)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.outputFeedbackClosedLoop`. -/
theorem outputFeedbackClosedLoop_def (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L =
      ⟨Matrix.fromBlocks A (B₂ * K) (-(L * C₁)) (A + B₂ * K + L * C₁),
        Matrix.fromRows B₁ (-(L * D₁)), Matrix.fromCols C₂ (D₂ * K)⟩ := rfl

@[simp, grind =]
theorem outputFeedbackClosedLoop_A (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A =
      Matrix.fromBlocks A (B₂ * K) (-(L * C₁)) (A + B₂ * K + L * C₁) := rfl

@[simp, grind =]
theorem outputFeedbackClosedLoop_B (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).B =
      Matrix.fromRows B₁ (-(L * D₁)) := rfl

@[simp, grind =]
theorem outputFeedbackClosedLoop_C (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).C =
      Matrix.fromCols C₂ (D₂ * K) := rfl

/-- Equivalent error-coordinates realization of $\mathcal{S}_{KL}$ in $(x, e)$ where
$e = x - \hat x$. -/
def outputFeedbackErrorClosedLoop (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    StrictProperLTI (n ⊕ n) m_bar k_bar where
  A := Matrix.fromBlocks (A + B₂ * K) (-(B₂ * K)) 0 (A + L * C₁)
  B := Matrix.fromRows B₁ (B₁ + L * D₁)
  C := Matrix.fromCols (C₂ + D₂ * K) (-(D₂ * K))

/-- Definitional unfolding of `Papers.arxiv_2302_09413.outputFeedbackErrorClosedLoop`. -/
theorem outputFeedbackErrorClosedLoop_def (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L =
      ⟨Matrix.fromBlocks (A + B₂ * K) (-(B₂ * K)) 0 (A + L * C₁),
        Matrix.fromRows B₁ (B₁ + L * D₁), Matrix.fromCols (C₂ + D₂ * K) (-(D₂ * K))⟩ := rfl

@[simp, grind =]
theorem outputFeedbackErrorClosedLoop_A (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A =
      Matrix.fromBlocks (A + B₂ * K) (-(B₂ * K)) 0 (A + L * C₁) := rfl

@[simp, grind =]
theorem outputFeedbackErrorClosedLoop_B (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).B =
      Matrix.fromRows B₁ (B₁ + L * D₁) := rfl

@[simp, grind =]
theorem outputFeedbackErrorClosedLoop_C (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).C =
      Matrix.fromCols (C₂ + D₂ * K) (-(D₂ * K)) := rfl

/-- Equivalent observer-error realization of $\mathcal{S}_{KL}$ in $(\hat x, e)$ where
$e = x - \hat x$. -/
def outputFeedbackObserverErrorClosedLoop (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    StrictProperLTI (n ⊕ n) m_bar k_bar where
  A := Matrix.fromBlocks (A + B₂ * K) (-(L * C₁)) 0 (A + L * C₁)
  B := Matrix.fromRows (-(L * D₁)) (B₁ + L * D₁)
  C := Matrix.fromCols (C₂ + D₂ * K) C₂

/-- Definitional unfolding of `Papers.arxiv_2302_09413.outputFeedbackObserverErrorClosedLoop`. -/
theorem outputFeedbackObserverErrorClosedLoop_def (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L =
      ⟨Matrix.fromBlocks (A + B₂ * K) (-(L * C₁)) 0 (A + L * C₁),
        Matrix.fromRows (-(L * D₁)) (B₁ + L * D₁), Matrix.fromCols (C₂ + D₂ * K) C₂⟩ := rfl

@[simp, grind =]
theorem outputFeedbackObserverErrorClosedLoop_A (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A =
      Matrix.fromBlocks (A + B₂ * K) (-(L * C₁)) 0 (A + L * C₁) := rfl

@[simp, grind =]
theorem outputFeedbackObserverErrorClosedLoop_B (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).B =
      Matrix.fromRows (-(L * D₁)) (B₁ + L * D₁) := rfl

@[simp, grind =]
theorem outputFeedbackObserverErrorClosedLoop_C (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).C =
      Matrix.fromCols (C₂ + D₂ * K) C₂ := rfl

section Equivalences

variable [Fintype n] [DecidableEq n]

private lemma shearError_mul_self :
    (Matrix.fromBlocks 1 0 1 (-1) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      (Matrix.fromBlocks 1 0 1 (-1) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma shearObs_mul_inv :
    (Matrix.fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      (Matrix.fromBlocks 1 (-1) 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma shearObs_inv_mul :
    (Matrix.fromBlocks 1 (-1) 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      (Matrix.fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma outputFeedback_similarity_xe (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    let U : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 1 (-1)
    let S := outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
    let Sxe := outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
    Sxe.A = U * S.A * U ∧ Sxe.B = U * S.B ∧ Sxe.C = S.C * U := by
  intro U S Sxe
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [U, S, Sxe, outputFeedbackClosedLoop, outputFeedbackErrorClosedLoop]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero, neg_neg, add_zero, zero_add]
    rw [Matrix.fromBlocks_inj]
    exact ⟨rfl, rfl, by abel, by abel⟩
  · dsimp only [U, S, Sxe, outputFeedbackClosedLoop, outputFeedbackErrorClosedLoop]
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, neg_neg, add_zero]
  · dsimp only [U, S, Sxe, outputFeedbackClosedLoop, outputFeedbackErrorClosedLoop]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_zero, zero_add]

private lemma outputFeedback_similarity_xhat_e (A : Matrix n n ℝ) (B₁ : Matrix n m_bar ℝ)
    (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ) (D₁ : Matrix k m_bar ℝ)
    (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 0 1
    let Tinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 (-1) 0 1
    let Sxe := outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
    let Shat := outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
    Sxe.A = T * Shat.A * Tinv ∧ Sxe.B = T * Shat.B ∧ Shat.C = Sxe.C * T := by
  intro T Tinv Sxe Shat
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [T, Tinv, Sxe, Shat, outputFeedbackErrorClosedLoop,
      outputFeedbackObserverErrorClosedLoop]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
      neg_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_inj]
    exact ⟨rfl, by abel, rfl, rfl⟩
  · dsimp only [T, Sxe, Shat, outputFeedbackErrorClosedLoop,
      outputFeedbackObserverErrorClosedLoop]
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    rw [Matrix.fromRows_ext_iff]
    refine ⟨?_, rfl⟩
    abel
  · dsimp only [T, Sxe, Shat, outputFeedbackErrorClosedLoop,
      outputFeedbackObserverErrorClosedLoop]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    rw [Matrix.fromCols_ext_iff]
    refine ⟨rfl, ?_⟩
    abel

/-- Hurwitz stability equivalence between `outputFeedbackClosedLoop` and
`outputFeedbackErrorClosedLoop` (for any shift $c \in \mathbb{R}$). -/
theorem outputFeedbackClosedLoop_isHurwitzStable_iff_error (A : Matrix n n ℝ)
    (B₁ : Matrix n m_bar ℝ) (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ)
    (D₁ : Matrix k m_bar ℝ) (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ)
    (c : ℝ) :
    ((outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + c • 1).IsHurwitzStable ↔
      ((outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + c • 1).IsHurwitzStable := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 1 (-1)
  have hsim := outputFeedback_similarity_xe A B₁ B₂ C₁ C₂ D₁ D₂ K L
  dsimp only at hsim
  have hA :
      (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + c • 1 =
        U * ((outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + c • 1) * U := by
    rw [hsim.1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      shearError_mul_self]
  rw [hA]
  exact (isHurwitzStable_conj_of_mul_eq_one shearError_mul_self shearError_mul_self).symm

variable [Fintype m_bar] [Fintype k_bar]

/-- Equality of $\varepsilon(\alpha)$-norms between `outputFeedbackClosedLoop` and
`outputFeedbackErrorClosedLoop`. -/
theorem epsAlphaNormSq_outputFeedbackClosedLoop_eq_error (A : Matrix n n ℝ)
    (B₁ : Matrix n m_bar ℝ) (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ)
    (D₁ : Matrix k m_bar ℝ) (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ)
    {α : ℝ} (hα : 0 < α)
    (hH : ((outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + (α / 2) • 1).IsHurwitzStable) :
    epsAlphaNormSq (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α =
      epsAlphaNormSq (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 1 (-1)
  have hsim := outputFeedback_similarity_xe A B₁ B₂ C₁ C₂ D₁ D₂ K L
  dsimp only at hsim
  have hconj := epsAlphaNormSq_conj_of_mul_eq_one
    (S := outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) hα shearError_mul_self
    shearError_mul_self hH
  have hS :
      (⟨U * (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A * U,
          U * (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).B,
          (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).C * U⟩ :
          StrictProperLTI (n ⊕ n) m_bar k_bar) =
        outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L := by
    ext1
    · exact hsim.1.symm
    · exact hsim.2.1.symm
    · exact hsim.2.2.symm
  rw [← hS, hconj]

/-- Equality of $\varepsilon(\alpha)$-norms between `outputFeedbackErrorClosedLoop` and
`outputFeedbackObserverErrorClosedLoop`. -/
theorem epsAlphaNormSq_outputFeedbackError_eq_observerError (A : Matrix n n ℝ)
    (B₁ : Matrix n m_bar ℝ) (B₂ : Matrix n m ℝ) (C₁ : Matrix k n ℝ) (C₂ : Matrix k_bar n ℝ)
    (D₁ : Matrix k m_bar ℝ) (D₂ : Matrix k_bar m ℝ) (K : Matrix m n ℝ) (L : Matrix n k ℝ)
    {α : ℝ} (hα : 0 < α)
    (hH : ((outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A +
      (α / 2) • 1).IsHurwitzStable) :
    epsAlphaNormSq (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α =
      epsAlphaNormSq (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α := by
  let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 0 1
  let Tinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 (-1) 0 1
  have hsim := outputFeedback_similarity_xhat_e A B₁ B₂ C₁ C₂ D₁ D₂ K L
  dsimp only at hsim
  have hH_hat :
      ((outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A +
        (α / 2) • 1).IsHurwitzStable := by
    have hA :
        (outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A + (α / 2) • 1 =
          T * ((outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A +
            (α / 2) • 1) * Tinv := by
      rw [hsim.1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        shearObs_mul_inv]
    rw [hA] at hH
    exact (isHurwitzStable_conj_of_mul_eq_one shearObs_mul_inv shearObs_inv_mul).mp hH
  have hconj := epsAlphaNormSq_conj_of_mul_eq_one
    (S := outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) hα shearObs_mul_inv
    shearObs_inv_mul hH_hat
  have hS :
      (⟨T * (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A * Tinv,
          T * (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).B,
          (outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).C * Tinv⟩ :
          StrictProperLTI (n ⊕ n) m_bar k_bar) =
        outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L := by
    ext1
    · exact hsim.1.symm
    · exact hsim.2.1.symm
    · dsimp only [Tinv]
      rw [hsim.2.2, Matrix.mul_assoc, shearObs_mul_inv, Matrix.mul_one]
  rw [← hS, hconj]

end Equivalences

end OutputFeedbackRealizations

end Papers.arxiv_2302_09413

end
