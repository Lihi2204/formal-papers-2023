module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import Papers.arxiv_2303_03883.ConvexSets

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Constant-Trace Positive-Definite Slices and Alternating-Projection Benchmarks

This module formalizes the constant-trace positive-definite slice geometry, sharp trace-root
lower bound $\rho^2(A, B) \ge (\sqrt{\mathrm{Tr}(A)} - \sqrt{\mathrm{Tr}(B)})^2$, collinearity
equality criterion $B = (\mathrm{Tr}(B)/\mathrm{Tr}(A)) A$, one-step alternating projection
convergence, the `Fin 5` Use Case 1 benchmark in Table 1, and the collapse analysis of the
repeated constraint in eq. (259) of Shravan Mohan, *"A note on the Bures-Wasserstein metric"*
(`arXiv:2303.03883v1`).

## Main declarations

- **Constant-trace positive-definite slices and `Fin 5` benchmark**:
  `Papers.arxiv_2303_03883.posDefTraceSlice`,
  `Papers.arxiv_2303_03883.posDefTraceSlice_def`,
  `Papers.arxiv_2303_03883.mem_posDefTraceSlice_iff`,
  `Papers.arxiv_2303_03883.convex_posDefTraceSlice`,
  `Papers.arxiv_2303_03883.nonempty_posDefTraceSlice`,
  `Papers.arxiv_2303_03883.abs_sqrt_trace_sub_le_buresWassersteinDist`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_ge_sq_sqrt_trace_sub`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_eq_sq_sqrt_trace_sub_iff_of_posSemidef`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_eq_sq_sqrt_trace_sub_iff`,
  `Papers.arxiv_2303_03883.isLeast_buresWassersteinSq_posDefTraceSlice`,
  `Papers.arxiv_2303_03883.isLeast_buresWassersteinDist_posDefTraceSlice`,
  `Papers.arxiv_2303_03883.isMinOn_posDefTraceSlice_prod_iff`,
  `Papers.arxiv_2303_03883.one_step_alternating_posDefTraceSlice`,
  `Papers.arxiv_2303_03883.table1_useCase1_posDefTraceSlice_fin_five`.
- **Analysis of the literal second-step constraint in eq. (259)**:
  `Papers.arxiv_2303_03883.literal_eq259_min_eq_zero`,
  `Papers.arxiv_2303_03883.literal_second_step_eq259_min_zero_lt_buresDist`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`), Section III, lines 165–177
  (Table 1, row 1) and line 297:
  - Constant-trace positive-definite slices $\mathcal{A} = \{X \in \mathcal{P}(5) :
    \mathrm{Tr}(X) = 1\}$ and $\mathcal{B} = \{X \in \mathcal{P}(5) : \mathrm{Tr}(X) = 2\}$:
    `Papers.arxiv_2303_03883.posDefTraceSlice`,
    `Papers.arxiv_2303_03883.buresWassersteinSq_ge_sq_sqrt_trace_sub`,
    `Papers.arxiv_2303_03883.buresWassersteinSq_eq_sq_sqrt_trace_sub_iff`,
    `Papers.arxiv_2303_03883.isLeast_buresWassersteinSq_posDefTraceSlice`,
    `Papers.arxiv_2303_03883.one_step_alternating_posDefTraceSlice`,
    `Papers.arxiv_2303_03883.table1_useCase1_posDefTraceSlice_fin_five`.
- `bare_jrnl.tex` (`arXiv:2303.03883v1`), Section II, lines 255–260:
  - Literal second alternating subproblem with repeated constraint $A \in \mathcal{A}$:
    `Papers.arxiv_2303_03883.literal_eq259_min_eq_zero`,
    `Papers.arxiv_2303_03883.literal_second_step_eq259_min_zero_lt_buresDist`.

## Formalization Notes

- In `bare_jrnl.tex` (`arXiv:2303.03883v1`), lines 255–260, the
  displayed second alternating subproblem minimizes $\mathrm{Tr}(A) + \mathrm{Tr}(B) -
  2\,\mathrm{Tr}(\sqrt{A} K)$ over $(K, B)$ subject to $\begin{bmatrix} B & K^\top \\ K & I
  \end{bmatrix} \succeq 0$ and $A \in \mathcal{A}$, repeating $A \in \mathcal{A}$ rather than the
  constraint $B \in \mathcal{B}$ stated in Figure 1 (line 116). Under the literal constraint
  $A \in \mathcal{A}$ with $B \in \mathcal{P}(n)$ unconstrained by $\mathcal{B}$, any
  $A \in \mathcal{A} \cap \mathcal{P}(n)$ yields minimum value $0$ at $(B, K) = (A, \sqrt{A})$
  (`Papers.arxiv_2303_03883.literal_eq259_min_eq_zero`), whereas on the Table 1 convex sets
  $\mathcal{A} = \{X \in \mathcal{P}(5) : \mathrm{Tr}(X) = 1\}$ and
  $\mathcal{B} = \{X \in \mathcal{P}(5) : \mathrm{Tr}(X) = 2\}$ the repaired subproblem with
  $B \in \mathcal{B}$ has strictly positive minimum $3 - 2\sqrt{2} > 0$
  (`Papers.arxiv_2303_03883.literal_second_step_eq259_min_zero_lt_buresDist`). Notice also that in
  Table 1 (lines 165–177), the displayed matrices satisfy $\mathrm{Tr}(A) \approx 2$ and
  $\mathrm{Tr}(B) = 1$ with $A \approx 2 B$ (swapping the printed labels relative to
  $\mathrm{Tr} = 1$ and $\mathrm{Tr} = 2$), matching the exact proportionality characterization
  proved in `Papers.arxiv_2303_03883.table1_useCase1_posDefTraceSlice_fin_five`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

section PrivateHelpers

attribute [local instance] Classical.decEq

private lemma cfc_sqrt_transpose_self {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq

private lemma cfc_sqrt_mem_scaledContractionBlockSet {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    CFC.sqrt X ∈ scaledContractionBlockSet X := by
  rw [mem_scaledContractionBlockSet_iff_posSemidef_sub, cfc_sqrt_transpose_self,
    CFC.sqrt_mul_sqrt_self X hX.nonneg, sub_self]
  exact PosSemidef.zero

end PrivateHelpers


/-! ### 3. Constant-Trace Positive-Definite Slices and Exact Set-to-Set Solutions -/

section TraceSliceDefs

/-- The constant-trace positive-definite slice `{X : Matrix n n ℝ | X.PosDef ∧ X.trace = t}` of
symmetric positive-definite `n × n` real matrices with trace `t`. -/
def posDefTraceSlice (n : Type*) [Fintype n] (t : ℝ) : Set (Matrix n n ℝ) :=
  {X | X.PosDef ∧ X.trace = t}

/-- Definitional expansion of `posDefTraceSlice`. -/
theorem posDefTraceSlice_def (n : Type*) [Fintype n] (t : ℝ) :
    posDefTraceSlice n t = {X | X.PosDef ∧ X.trace = t} := rfl

variable {n : Type*} [Fintype n]

/-- Membership characterization of `posDefTraceSlice`. -/
@[simp, grind =]
theorem mem_posDefTraceSlice_iff {t : ℝ} {X : Matrix n n ℝ} :
    X ∈ posDefTraceSlice n t ↔ X.PosDef ∧ X.trace = t := Iff.rfl

/-- Every constant-trace positive-definite slice `posDefTraceSlice n t` is convex. -/
theorem convex_posDefTraceSlice (t : ℝ) : Convex ℝ (posDefTraceSlice n t) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_posDefTraceSlice_iff] at hX hY ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [zero_smul, hb1, one_smul, zero_add]
      exact hY.1
    · exact (hX.1.smul ha_pos).add_posSemidef (hY.1.posSemidef.smul hb)
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hX.2, hY.2, ← add_mul,
      hab, one_mul]

/-- When `n` is nonempty and `0 < t`, `posDefTraceSlice n t` is nonempty, witnessed by the scaled
identity `(t / Fintype.card n) • 1`. -/
theorem nonempty_posDefTraceSlice [Nonempty n] {t : ℝ} (ht : 0 < t) :
    (posDefTraceSlice n t).Nonempty := by
  classical
  have hcard : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < t / (Fintype.card n : ℝ) := div_pos ht hcard
  refine ⟨(t / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ), mem_posDefTraceSlice_iff.mpr ⟨?_, ?_⟩⟩
  · exact PosDef.one.smul hc
  · rw [trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ t hcard.ne']

end TraceSliceDefs

section TraceLowerBoundAndSlices

variable {n : Type*} [Fintype n] [DecidableEq n]

section FrobeniusBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_cfc_sqrt_eq_sqrt_trace {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ‖CFC.sqrt X‖ = Real.sqrt X.trace := by
  have hsq : ‖CFC.sqrt X‖ ^ 2 = X.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, cfc_sqrt_transpose_self,
      CFC.sqrt_mul_sqrt_self X hX.nonneg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma frobenius_norm_mul_orth_eq {M V : Matrix n n ℝ} (hV : Vᵀ * V = 1) :
    ‖M * V‖ = ‖M‖ := by
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hsq : ‖M * V‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul]
    calc (Vᵀ * Mᵀ * (M * V)).trace
        = ((Vᵀ * (Mᵀ * M)) * V).trace := by simp only [Matrix.mul_assoc]
      _ = (V * Vᵀ * (Mᵀ * M)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      _ = (Mᵀ * M).trace := by rw [hVVt, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Trace-root lower bound on `buresWassersteinDist`**: for positive-semidefinite `A` and `B`,
`|Real.sqrt A.trace - Real.sqrt B.trace| ≤ buresWassersteinDist A B`. -/
theorem abs_sqrt_trace_sub_le_buresWassersteinDist {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |Real.sqrt A.trace - Real.sqrt B.trace| ≤ buresWassersteinDist A B := by
  obtain ⟨V, hV, hV_eq⟩ := (isLeast_frobenius_sqrt_sub_mul_orthogonal hA hB).1
  dsimp only at hV_eq
  rw [← hV_eq, ← frobenius_norm_cfc_sqrt_eq_sqrt_trace hA,
    ← frobenius_norm_cfc_sqrt_eq_sqrt_trace hB, ← frobenius_norm_mul_orth_eq (M := CFC.sqrt B) hV]
  exact abs_norm_sub_norm_le (CFC.sqrt A) (CFC.sqrt B * V)

end FrobeniusBound

/-- **Trace-root lower bound on `buresWassersteinSq`**: for positive-semidefinite `A` and `B`,
`(Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 ≤ buresWassersteinSq A B`. -/
theorem buresWassersteinSq_ge_sq_sqrt_trace_sub {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 ≤ buresWassersteinSq A B := by
  have hle := abs_sqrt_trace_sub_le_buresWassersteinDist hA hB
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rwa [sq_abs, sq_buresWassersteinDist hA hB] at hsq

/-- **Equality characterization in the trace-root Bures–Wasserstein bound (positive-semidefinite
form)**: for positive-semidefinite `A` and `B` with `0 < A.trace`,
`buresWassersteinSq A B = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2` if and only if
`B = (B.trace / A.trace) • A`. -/
theorem buresWassersteinSq_eq_sq_sqrt_trace_sub_iff_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAtr : 0 < A.trace) :
    buresWassersteinSq A B = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 ↔
      B = (B.trace / A.trace) • A := by
  have hBtr : 0 ≤ B.trace := hB.trace_nonneg
  constructor
  · intro heq
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨V, hV, hV_eq⟩ := (isLeast_frobenius_sqrt_sub_mul_sq_orthogonal hA hB).1
    dsimp only at hV_eq
    let L : Matrix n n ℝ := CFC.sqrt A
    let M : Matrix n n ℝ := CFC.sqrt B * V
    have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    have hLLt : L * Lᵀ = A := hA.sqrt_mul_transpose_sqrt
    have hLtL_tr : (Lᵀ * L).trace = A.trace := by
      rw [trace_mul_comm, hLLt]
    have hMMt : M * Mᵀ = B := by
      calc (CFC.sqrt B * V) * (CFC.sqrt B * V)ᵀ
          = CFC.sqrt B * (V * Vᵀ) * (CFC.sqrt B)ᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = B := by rw [hVVt, Matrix.mul_one, hB.sqrt_mul_transpose_sqrt]
    have hMtM_tr : (Mᵀ * M).trace = B.trace := by
      rw [trace_mul_comm, hMMt]
    have hexp_frob : ‖L - M‖ ^ 2 = A.trace + B.trace - 2 * (Lᵀ * M).trace := by
      rw [frobenius_sub_mul_sq_eq (CFC.sqrt A) (CFC.sqrt B) hV,
        frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_trace_transpose_mul_self, hLtL_tr,
        cfc_sqrt_transpose_self B, CFC.sqrt_mul_sqrt_self B hB.nonneg]
      change A.trace + B.trace - 2 * (Lᵀ * CFC.sqrt B * V).trace =
        A.trace + B.trace - 2 * (Lᵀ * (CFC.sqrt B * V)).trace
      rw [Matrix.mul_assoc]
    have hexp_rhs : (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 =
        A.trace + B.trace - 2 * (Real.sqrt A.trace * Real.sqrt B.trace) := by
      calc (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2
          = Real.sqrt A.trace ^ 2 + Real.sqrt B.trace ^ 2 -
              2 * (Real.sqrt A.trace * Real.sqrt B.trace) := by ring
        _ = A.trace + B.trace - 2 * (Real.sqrt A.trace * Real.sqrt B.trace) := by
            rw [Real.sq_sqrt hAtr.le, Real.sq_sqrt hBtr]
    have hinner : (Lᵀ * M).trace = Real.sqrt A.trace * Real.sqrt B.trace := by
      have hcomb : A.trace + B.trace - 2 * (Lᵀ * M).trace =
          A.trace + B.trace - 2 * (Real.sqrt A.trace * Real.sqrt B.trace) := by
        calc A.trace + B.trace - 2 * (Lᵀ * M).trace
            = ‖L - M‖ ^ 2 := hexp_frob.symm
          _ = buresWassersteinSq A B := hV_eq
          _ = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 := heq
          _ = A.trace + B.trace - 2 * (Real.sqrt A.trace * Real.sqrt B.trace) := hexp_rhs
      linarith
    set α : ℝ := Real.sqrt B.trace
    set β : ℝ := Real.sqrt A.trace
    have hα_sq : α * α = B.trace := Real.mul_self_sqrt hBtr
    have hβ_sq : β * β = A.trace := Real.mul_self_sqrt hAtr.le
    have hMtL_tr : (Mᵀ * L).trace = (Lᵀ * M).trace := by
      rw [← trace_transpose (Mᵀ * L), transpose_mul, transpose_transpose]
    have hW_zero : ‖α • L - β • M‖ ^ 2 = 0 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
      have hW_expand : (α • L - β • M)ᵀ * (α • L - β • M) =
          (α * α) • (Lᵀ * L) - (α * β) • (Lᵀ * M) - (β * α) • (Mᵀ * L) +
            (β * β) • (Mᵀ * M) := by
        rw [transpose_sub, transpose_smul, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        abel
      rw [hW_expand, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul,
        trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hLtL_tr, hMtM_tr, hMtL_tr, hinner, hα_sq, hβ_sq]
      have hprod_sq : (β * α) * (β * α) = A.trace * B.trace := by
        calc (β * α) * (β * α) = (β * β) * (α * α) := by ring
          _ = A.trace * B.trace := by rw [hβ_sq, hα_sq]
      linarith [hprod_sq]
    have hLM_eq : α • L = β • M :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hW_zero))
    have hgram := congrArg (fun Z : Matrix n n ℝ ↦ Z * Zᵀ) hLM_eq
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα_sq, hLLt,
      transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hβ_sq, hMMt] at hgram
    calc B = (A.trace)⁻¹ • (A.trace • B) := (inv_smul_smul₀ hAtr.ne' B).symm
      _ = (A.trace)⁻¹ • (B.trace • A) := by rw [← hgram]
      _ = (B.trace / A.trace) • A := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  · intro hB_eq
    have hc_nonneg : 0 ≤ B.trace / A.trace := div_nonneg hBtr hAtr.le
    have hsqrt_pos : 0 < Real.sqrt A.trace := Real.sqrt_pos.mpr hAtr
    have hsqrt_sq : Real.sqrt A.trace ^ 2 = A.trace := Real.sq_sqrt hAtr.le
    calc buresWassersteinSq A B
        = buresWassersteinSq ((1 : ℝ) • A) ((B.trace / A.trace) • A) := by
          rw [one_smul, ← hB_eq]
      _ = (1 - Real.sqrt B.trace / Real.sqrt A.trace) ^ 2 * Real.sqrt A.trace ^ 2 := by
          rw [buresWassersteinSq_smul_same zero_le_one hc_nonneg hA, Real.sqrt_one,
            Real.sqrt_div hBtr A.trace, hsqrt_sq]
      _ = ((1 - Real.sqrt B.trace / Real.sqrt A.trace) * Real.sqrt A.trace) ^ 2 := by
          rw [mul_pow]
      _ = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hsqrt_pos.ne']

/-- **Equality characterization in the trace-root Bures–Wasserstein bound (positive-definite
form)**: on a nonempty index type `n`, two positive-definite matrices `A` and `B` satisfy
`buresWassersteinSq A B = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2` if and only if
`B = (B.trace / A.trace) • A`. -/
theorem buresWassersteinSq_eq_sq_sqrt_trace_sub_iff [Nonempty n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    buresWassersteinSq A B = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 ↔
      B = (B.trace / A.trace) • A :=
  buresWassersteinSq_eq_sq_sqrt_trace_sub_iff_of_posSemidef hA.posSemidef hB.posSemidef
    hA.trace_pos

/-- **Exact set-to-set squared Bures–Wasserstein distance between constant-trace positive-definite
slices**: for a nonempty index type `n` and positive traces `0 < t₁` and `0 < t₂`, the minimum of
`buresWassersteinSq A B` over `(A, B) ∈ posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂` is
`(Real.sqrt t₁ - Real.sqrt t₂) ^ 2`. -/
theorem isLeast_buresWassersteinSq_posDefTraceSlice [Nonempty n] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    IsLeast
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2) ''
        (posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂))
      ((Real.sqrt t₁ - Real.sqrt t₂) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A₀, hA₀⟩ := nonempty_posDefTraceSlice (n := n) ht₁
    obtain ⟨hA₀_pd, hA₀_tr⟩ := mem_posDefTraceSlice_iff.mp hA₀
    let B₀ : Matrix n n ℝ := (t₂ / t₁) • A₀
    have hB₀ : B₀ ∈ posDefTraceSlice n t₂ := by
      rw [mem_posDefTraceSlice_iff]
      refine ⟨hA₀_pd.smul (div_pos ht₂ ht₁), ?_⟩
      dsimp only [B₀]
      rw [trace_smul, smul_eq_mul, hA₀_tr, div_mul_cancel₀ t₂ ht₁.ne']
    have hB₀_pd := (mem_posDefTraceSlice_iff.mp hB₀).1
    have hB₀_tr := (mem_posDefTraceSlice_iff.mp hB₀).2
    refine ⟨(A₀, B₀), ⟨hA₀, hB₀⟩, ?_⟩
    dsimp only
    rw [← hA₀_tr, ← hB₀_tr, buresWassersteinSq_eq_sq_sqrt_trace_sub_iff hA₀_pd hB₀_pd,
      hA₀_tr, hB₀_tr]
  · rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    obtain ⟨hp₁_pd, hp₁_tr⟩ := mem_posDefTraceSlice_iff.mp hp₁
    obtain ⟨hp₂_pd, hp₂_tr⟩ := mem_posDefTraceSlice_iff.mp hp₂
    dsimp only
    rw [← hp₁_tr, ← hp₂_tr]
    exact buresWassersteinSq_ge_sq_sqrt_trace_sub hp₁_pd.posSemidef hp₂_pd.posSemidef

/-- **Exact set-to-set Bures–Wasserstein distance between constant-trace positive-definite
slices**: for a nonempty index type `n` and positive traces `0 < t₁` and `0 < t₂`, the minimum of
`buresWassersteinDist A B` over `(A, B) ∈ posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂` is
`|Real.sqrt t₁ - Real.sqrt t₂|`. -/
theorem isLeast_buresWassersteinDist_posDefTraceSlice [Nonempty n] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    IsLeast
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) ''
        (posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂))
      |Real.sqrt t₁ - Real.sqrt t₂| := by
  have hsq := isLeast_buresWassersteinSq_posDefTraceSlice (n := n) ht₁ ht₂
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hp_eq⟩ := hsq.1
    refine ⟨p, hp, ?_⟩
    dsimp only at hp_eq ⊢
    rw [buresWassersteinDist_def, hp_eq, Real.sqrt_sq_eq_abs]
  · rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [buresWassersteinDist_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq.2 ⟨p, hp, rfl⟩)

/-- **Global minimizer characterization on constant-trace positive-definite slices**: for a
nonempty index type `n`, `0 < t₁`, `0 < t₂`, and `(A, B) ∈ posDefTraceSlice n t₁ ×ˢ
posDefTraceSlice n t₂`, `(A, B)` minimizes `buresWassersteinSq` on `posDefTraceSlice n t₁ ×ˢ
posDefTraceSlice n t₂` if and only if `B = (t₂ / t₁) • A`. -/
theorem isMinOn_posDefTraceSlice_prod_iff [Nonempty n] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {A B : Matrix n n ℝ}
    (hA : A ∈ posDefTraceSlice n t₁) (hB : B ∈ posDefTraceSlice n t₂) :
    IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
      (posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂) (A, B) ↔
      B = (t₂ / t₁) • A := by
  have hleast := isLeast_buresWassersteinSq_posDefTraceSlice (n := n) ht₁ ht₂
  obtain ⟨hA_pd, hA_tr⟩ := mem_posDefTraceSlice_iff.mp hA
  obtain ⟨hB_pd, hB_tr⟩ := mem_posDefTraceSlice_iff.mp hB
  constructor
  · intro hmin
    obtain ⟨q, hq, hq_eq⟩ := hleast.1
    have hle : buresWassersteinSq A B ≤ (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 := by
      rw [← hq_eq]
      exact hmin hq
    have hge : (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 ≤ buresWassersteinSq A B :=
      hleast.2 ⟨(A, B), ⟨hA, hB⟩, rfl⟩
    have heq : buresWassersteinSq A B = (Real.sqrt A.trace - Real.sqrt B.trace) ^ 2 := by
      rw [hA_tr, hB_tr]
      exact le_antisymm hle hge
    have hprop := (buresWassersteinSq_eq_sq_sqrt_trace_sub_iff hA_pd hB_pd).mp heq
    rwa [hA_tr, hB_tr] at hprop
  · intro hB_eq p hp
    have heq : buresWassersteinSq A B = (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 := by
      rw [← hA_tr, ← hB_tr, buresWassersteinSq_eq_sq_sqrt_trace_sub_iff hA_pd hB_pd,
        hA_tr, hB_tr]
      exact hB_eq
    change buresWassersteinSq A B ≤ buresWassersteinSq p.1 p.2
    rw [heq]
    exact hleast.2 ⟨p, hp, rfl⟩

/-- **One-step alternating projection convergence on constant-trace positive-definite slices**:
starting from any `A₀ ∈ posDefTraceSlice n t₁` (`0 < t₁`, `0 < t₂`), setting
`B₀ = (t₂ / t₁) • A₀` yields a stationary alternating Bures–Wasserstein projection sequence
`(fun _ ↦ A₀, fun _ ↦ B₀)` attaining the global set-to-set minimum in one step. -/
theorem one_step_alternating_posDefTraceSlice [Nonempty n] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {A₀ : Matrix n n ℝ}
    (hA₀ : A₀ ∈ posDefTraceSlice n t₁) :
    let B₀ : Matrix n n ℝ := (t₂ / t₁) • A₀
    B₀ ∈ posDefTraceSlice n t₂ ∧
      IsAlternatingBuresSeq (posDefTraceSlice n t₁) (posDefTraceSlice n t₂)
        (fun _ ↦ A₀) (fun _ ↦ B₀) ∧
      buresWassersteinSq A₀ B₀ = (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 ∧
      IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
        (posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂) (A₀, B₀) := by
  dsimp only
  set B₀ : Matrix n n ℝ := (t₂ / t₁) • A₀
  obtain ⟨hA₀_pd, hA₀_tr⟩ := mem_posDefTraceSlice_iff.mp hA₀
  have hB₀ : B₀ ∈ posDefTraceSlice n t₂ := by
    rw [mem_posDefTraceSlice_iff]
    refine ⟨hA₀_pd.smul (div_pos ht₂ ht₁), ?_⟩
    dsimp only [B₀]
    rw [trace_smul, smul_eq_mul, hA₀_tr, div_mul_cancel₀ t₂ ht₁.ne']
  have hmin_prod : IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
      (posDefTraceSlice n t₁ ×ˢ posDefTraceSlice n t₂) (A₀, B₀) :=
    (isMinOn_posDefTraceSlice_prod_iff ht₁ ht₂ hA₀ hB₀).mpr rfl
  have hval : buresWassersteinSq A₀ B₀ = (Real.sqrt t₁ - Real.sqrt t₂) ^ 2 := by
    obtain ⟨hB₀_pd, hB₀_tr⟩ := mem_posDefTraceSlice_iff.mp hB₀
    rw [← hA₀_tr, ← hB₀_tr, buresWassersteinSq_eq_sq_sqrt_trace_sub_iff hA₀_pd hB₀_pd,
      hA₀_tr, hB₀_tr]
  have hmin_iff := isMinOn_iff.mp hmin_prod
  refine ⟨hB₀, isAlternatingBuresSeq_iff.mpr ⟨hA₀, fun _ ↦ ⟨hB₀, isMinOn_iff.mpr fun X hX ↦ ?_⟩,
    fun _ ↦ ⟨hA₀, isMinOn_iff.mpr fun X hX ↦ ?_⟩⟩, hval, hmin_prod⟩
  · exact hmin_iff (A₀, X) ⟨hA₀, hX⟩
  · obtain ⟨hB₀_pd, _⟩ := mem_posDefTraceSlice_iff.mp hB₀
    obtain ⟨hX_pd, _⟩ := mem_posDefTraceSlice_iff.mp hX
    rw [buresWassersteinSq_comm hB₀_pd.posSemidef hA₀_pd.posSemidef,
      buresWassersteinSq_comm hB₀_pd.posSemidef hX_pd.posSemidef]
    exact hmin_iff (X, B₀) ⟨hX, hB₀⟩

/-- **Exact solution of the `Fin 5` constant-trace positive-definite slice benchmark**: for
`𝒜 = posDefTraceSlice (Fin 5) 1` and `ℬ = posDefTraceSlice (Fin 5) 2`, both sets are nonempty
convex subsets of positive-definite `5 × 5` matrices, the global minimum squared distance is
`3 - 2 * Real.sqrt 2`, the global minimum distance is `Real.sqrt 2 - 1`, a pair `(A, B) ∈ 𝒜 ×ˢ ℬ`
is optimal if and only if `B = (2 : ℝ) • A`, and any `A₀ ∈ 𝒜` reaches the global minimum in one
alternating step `B₀ = (2 : ℝ) • A₀`. -/
theorem table1_useCase1_posDefTraceSlice_fin_five :
    let 𝒜 := posDefTraceSlice (Fin 5) 1
    let ℬ := posDefTraceSlice (Fin 5) 2
    Convex ℝ 𝒜 ∧
      Convex ℝ ℬ ∧
      𝒜.Nonempty ∧
      ℬ.Nonempty ∧
      IsLeast
        ((fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ ↦
          buresWassersteinSq p.1 p.2) '' (𝒜 ×ˢ ℬ))
        (3 - 2 * Real.sqrt 2) ∧
      IsLeast
        ((fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ ↦
          buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ))
        (Real.sqrt 2 - 1) ∧
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ,
        IsMinOn
          (fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ ↦
            buresWassersteinSq p.1 p.2)
          (𝒜 ×ˢ ℬ) (A, B) ↔ B = (2 : ℝ) • A) ∧
      (∀ A₀ ∈ 𝒜,
        (2 : ℝ) • A₀ ∈ ℬ ∧
          IsAlternatingBuresSeq 𝒜 ℬ (fun _ ↦ A₀) (fun _ ↦ (2 : ℝ) • A₀) ∧
          buresWassersteinSq A₀ ((2 : ℝ) • A₀) = 3 - 2 * Real.sqrt 2) := by
  dsimp only
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hsq_val : (Real.sqrt 1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [Real.sqrt_one]
    calc (1 - Real.sqrt 2) ^ 2
        = 1 - 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
      _ = 3 - 2 * Real.sqrt 2 := by rw [Real.sq_sqrt zero_le_two]; ring
  have hdist_val : |Real.sqrt 1 - Real.sqrt 2| = Real.sqrt 2 - 1 := by
    rw [Real.sqrt_one]
    have hle : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one zero_le_two]
      norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  refine ⟨convex_posDefTraceSlice 1, convex_posDefTraceSlice 2,
    nonempty_posDefTraceSlice h1, nonempty_posDefTraceSlice h2, ?_, ?_, ?_, ?_⟩
  · rw [← hsq_val]
    exact isLeast_buresWassersteinSq_posDefTraceSlice h1 h2
  · rw [← hdist_val]
    exact isLeast_buresWassersteinDist_posDefTraceSlice h1 h2
  · intro A hA B hB
    rw [isMinOn_posDefTraceSlice_prod_iff h1 h2 hA hB, div_one]
  · intro A₀ hA₀
    have hstep := one_step_alternating_posDefTraceSlice h1 h2 hA₀
    dsimp only at hstep
    rw [div_one, hsq_val] at hstep
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩

end TraceLowerBoundAndSlices

/-! ### 4. Collapse of the Literal Repeated-Constraint Subproblem -/

section LiteralSecondStepCollapse

/-- **Collapse of the literal repeated-constraint subproblem to `0`**: for any matrix subset `𝒜`
and any positive-definite `A ∈ 𝒜`, minimizing `A.trace + B.trace - 2 * (CFC.sqrt A * K).trace` over
`{(B, K) | B.PosDef ∧ K ∈ scaledContractionBlockSet B ∧ A ∈ 𝒜}` (with `A ∈ 𝒜` repeated in place
of a constraint on `B`) attains minimum value `0` at `(B, K) = (A, CFC.sqrt A)`. -/
theorem literal_eq259_min_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {𝒜 : Set (Matrix n n ℝ)} {A : Matrix n n ℝ} (hA_pd : A.PosDef) (hA_mem : A ∈ 𝒜) :
    (A, CFC.sqrt A) ∈
        {p : Matrix n n ℝ × Matrix n n ℝ |
          p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧ A ∈ 𝒜} ∧
      IsLeast
        ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
          A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) ''
          {p | p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧ A ∈ 𝒜})
        0 := by
  have hfeas : (A, CFC.sqrt A) ∈
      {p : Matrix n n ℝ × Matrix n n ℝ |
        p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧ A ∈ 𝒜} :=
    ⟨hA_pd, cfc_sqrt_mem_scaledContractionBlockSet hA_pd.posSemidef, hA_mem⟩
  refine ⟨hfeas, ⟨⟨(A, CFC.sqrt A), hfeas, ?_⟩, ?_⟩⟩
  · dsimp only
    rw [CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg]
    ring
  · rintro _ ⟨p, ⟨hp_pd, hp_K, _⟩, rfl⟩
    dsimp only
    exact (buresWassersteinSq_nonneg hA_pd.posSemidef hp_pd.posSemidef).trans
      ((isLeast_bures_sdp_buresWassersteinSq hA_pd.posSemidef hp_pd.posSemidef).2 ⟨p.2, hp_K, rfl⟩)

/-- **Strict gap between the literal repeated-constraint subproblem and the repaired `ℬ`-constrained
subproblem on `Fin 5`**: for the nonempty convex positive-definite slices
`𝒜 = posDefTraceSlice (Fin 5) 1` and `ℬ = posDefTraceSlice (Fin 5) 2` and any `A ∈ 𝒜`, the literal
subproblem with repeated constraint `A ∈ 𝒜` attains minimum `0` at `(A, CFC.sqrt A)` (with
`A ∉ ℬ`), whereas the repaired subproblem over `buresSetLiftedFeasible ℬ` has minimum
`3 - 2 * Real.sqrt 2 > 0`. -/
theorem literal_second_step_eq259_min_zero_lt_buresDist :
    let 𝒜 := posDefTraceSlice (Fin 5) 1
    let ℬ := posDefTraceSlice (Fin 5) 2
    Convex ℝ 𝒜 ∧
      Convex ℝ ℬ ∧
      𝒜.Nonempty ∧
      ℬ.Nonempty ∧
      0 < 3 - 2 * Real.sqrt 2 ∧
      ∀ A ∈ 𝒜,
        A ∉ ℬ ∧
          IsLeast
            ((fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ ↦
              A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) ''
              {p | p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧ A ∈ 𝒜})
            0 ∧
          IsLeast
            ((fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ ↦
              A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) ''
              buresSetLiftedFeasible ℬ)
            (3 - 2 * Real.sqrt 2) := by
  dsimp only
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsq_eq : 3 - 2 * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ 2 := by
    calc 3 - 2 * Real.sqrt 2
        = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by rw [Real.sq_sqrt zero_le_two]; ring
      _ = (Real.sqrt 2 - 1) ^ 2 := by ring
  have hpos : 0 < 3 - 2 * Real.sqrt 2 := by
    rw [hsq_eq]
    exact sq_pos_of_pos (sub_pos.mpr hgt1)
  have hℬ_psd : ∀ X ∈ posDefTraceSlice (Fin 5) 2, X.PosSemidef :=
    fun _ hX ↦ (mem_posDefTraceSlice_iff.mp hX).1.posSemidef
  refine ⟨convex_posDefTraceSlice 1, convex_posDefTraceSlice 2,
    nonempty_posDefTraceSlice h1, nonempty_posDefTraceSlice h2, hpos, fun A hA ↦ ?_⟩
  obtain ⟨hA_pd, hA_tr⟩ := mem_posDefTraceSlice_iff.mp hA
  have hnot_mem : A ∉ posDefTraceSlice (Fin 5) 2 := by
    intro hmem
    have htr2 := (mem_posDefTraceSlice_iff.mp hmem).2
    linarith
  refine ⟨hnot_mem, (literal_eq259_min_eq_zero hA_pd hA).2, ?_⟩
  have hstep := one_step_alternating_posDefTraceSlice h1 h2 hA
  dsimp only at hstep
  rw [div_one] at hstep
  have hB₀_mem : (2 : ℝ) • A ∈ posDefTraceSlice (Fin 5) 2 := hstep.1
  have hB₀_val : buresWassersteinSq A ((2 : ℝ) • A) = 3 - 2 * Real.sqrt 2 := by
    rw [hstep.2.2.1, Real.sqrt_one, hsq_eq]
    ring
  have hminB : IsMinOn (fun X ↦ buresWassersteinSq A X) (posDefTraceSlice (Fin 5) 2)
      ((2 : ℝ) • A) := (isAlternatingBuresSeq_iff.mp hstep.2.1).2.1 0 |>.2
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ :=
    (isLeast_bures_point_to_set_sdp_iff hA_pd.posSemidef hℬ_psd).mpr ⟨hB₀_mem, hminB⟩
  have hK₀_val : A.trace + ((2 : ℝ) • A).trace - 2 * (CFC.sqrt A * K₀).trace =
      3 - 2 * Real.sqrt 2 := by
    rw [((isMinOn_buresSetLiftedFeasible_iff hA_pd.posSemidef hℬ_psd hK₀_mem).mp hK₀_min).1,
      hB₀_val]
  refine ⟨⟨((2 : ℝ) • A, K₀), hK₀_mem, hK₀_val⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [← hK₀_val]
  exact hK₀_min hp

end LiteralSecondStepCollapse

end Papers.arxiv_2303_03883

end

end
