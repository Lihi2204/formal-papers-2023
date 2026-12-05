module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2306_04016.Defs
public import Papers.arxiv_2306_04016.PolytopeAndAssignment

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frank-Wolfe Relaxation, Exact Line Search, and `ssSGM` Algorithm Invariants

This module proves the polyhedral convexity, quadratic Taylor expansion, exact 1D line-search
optimality, iterate feasibility, objective monotonicity, Frobenius projection equivalence, and
bijective correspondence decoding for Algorithms 1 (`ssSGM`) and 2 (`GLAP`) of Meng, Lou, Lin,
Lyzinski, and Fishkind (`arXiv:2306.04016v2`), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_04016.smul_add_one_sub_smul_mem_doublySubstochasticFixedSum`: closure of
  `𝒟_{c,d,e}` under convex combinations.
- `Papers.arxiv_2306_04016.fwInitMatrix_mem_doublySubstochasticFixedSum`: feasibility of the
  uniform initial iterate `fwInitMatrix c d e ∈ 𝒟_{c,d,e}`.
- `Papers.arxiv_2306_04016.seededMatchingObj_add_eq` and
  `Papers.arxiv_2306_04016.seededMatchingObj_line_eq`: exact quadratic expansion of
  `seededMatchingObj` around `Z` and along line segments `λ • X* + (1 - λ) • Z`.
- `Papers.arxiv_2306_04016.isMaxOn_fwLineSearchCoeff` and
  `Papers.arxiv_2306_04016.seededMatchingObj_le_fwLineSearchStep`: exact maximization on `[0, 1]`
  by `fwLineSearchCoeff` and objective ascent of `fwLineSearchStep`.
- `Papers.arxiv_2306_04016.ssSgmIter_mem_doublySubstochasticFixedSum` and
  `Papers.arxiv_2306_04016.seededMatchingObj_ssSgmIter_mono`: invariant feasibility in
  `𝒟_{m-s,n-s,K-s}` and monotone nondecrease of the relaxed objective along `ssSgmIter`.
- `Papers.arxiv_2306_04016.frobeniusNormSq_sub_eq_of_mem_partialPermMatrices` and
  `Papers.arxiv_2306_04016.isMinOn_ssSgmProject`: Frobenius nearest-point projection equivalence.
- `Papers.arxiv_2306_04016.ssSgmDecode`: decoded partial vertex bijection
  `ssSgmLeftSupport Xstar ≃ ssSgmRightSupport Xstar` fixing all `s` seed vertices.

## Source correspondence

- `ssSGM.tex`, Section 3.2 (`\label{section:fwm}`, lines 303–357),
  Algorithm 1 (`\label{alg:sssgm}`, lines 359–386), and Algorithm 2 (`\label{alg:glap}`,
  lines 394–419).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04016

open scoped Matrix BigOperators

/-! ### Convexity Closure and Initial Iterate Feasibility in `𝒟_{c,d,e}` -/

section PolytopeConvexity

/-- Any convex combination `λ • X* + (1 - λ) • Z` with `λ ∈ [0, 1]` and `Z, X* ∈ 𝒟_{c,d,e}`
remains in `𝒟_{c,d,e}`. -/
theorem smul_add_one_sub_smul_mem_doublySubstochasticFixedSum {c d e : ℕ}
    {Z Xstar : Matrix (Fin c) (Fin d) ℝ}
    (hZ : Z ∈ doublySubstochasticFixedSum c d e)
    (hX : Xstar ∈ doublySubstochasticFixedSum c d e)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    lam • Xstar + (1 - lam) • Z ∈ doublySubstochasticFixedSum c d e :=
  convex_doublySubstochasticFixedSum c d e hX hZ hlam.1 (sub_nonneg.mpr hlam.2)
    (add_sub_cancel lam 1)

/-- The uniform initial matrix `fwInitMatrix c d e` with entries `e / (c * d)` belongs to
`𝒟_{c,d,e}` whenever `e ≤ c` and `e ≤ d` (including degenerate cases `c = 0` or `d = 0`). -/
theorem fwInitMatrix_mem_doublySubstochasticFixedSum {c d e : ℕ} (hec : e ≤ c) (hed : e ≤ d) :
    fwInitMatrix c d e ∈ doublySubstochasticFixedSum c d e := by
  rw [mem_doublySubstochasticFixedSum_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [fwInitMatrix_apply]
    exact div_nonneg (Nat.cast_nonneg e) (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d))
  · simp only [fwInitMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hc : 0 < c := i.pos
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hec' : (e : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hec
      calc
        (d : ℝ) * ((e : ℝ) / ((c : ℝ) * (d : ℝ)))
            = ((d : ℝ) * (e : ℝ)) / ((d : ℝ) * (c : ℝ)) := by ring
        _ = (e : ℝ) / (c : ℝ) := mul_div_mul_left (e : ℝ) (c : ℝ) hd_ne
        _ ≤ 1 := (div_le_one hc_pos).mpr hec'
  · simp only [fwInitMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have hd : 0 < d := j.pos
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      have hed' : (e : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hed
      calc
        (c : ℝ) * ((e : ℝ) / ((c : ℝ) * (d : ℝ)))
            = ((c : ℝ) * (e : ℝ)) / ((c : ℝ) * (d : ℝ)) := by ring
        _ = (e : ℝ) / (d : ℝ) := mul_div_mul_left (e : ℝ) (d : ℝ) hc_ne
        _ ≤ 1 := (div_le_one hd_pos).mpr hed'
  · simp only [fwInitMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have he : e = 0 := Nat.eq_zero_of_le_zero hec
      simp [he]
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · have he : e = 0 := Nat.eq_zero_of_le_zero hed
        simp [he]
      · have hcd : (c : ℝ) * (d : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr hd.ne')
        calc
          (c : ℝ) * ((d : ℝ) * ((e : ℝ) / ((c : ℝ) * (d : ℝ))))
              = ((c : ℝ) * (d : ℝ)) * ((e : ℝ) / ((c : ℝ) * (d : ℝ))) := by ring
          _ = (e : ℝ) := mul_div_cancel₀ (e : ℝ) hcd

end PolytopeConvexity

/-! ### Quadratic Taylor Expansion of the Seeded Matching Objective -/

section QuadraticExpansion

private lemma seedDirectSum_add_eq {s c d : ℕ} (Z Δ : Matrix (Fin c) (Fin d) ℝ) :
    seedDirectSum (s := s) (Z + Δ) =
      seedDirectSum (s := s) Z +
        Matrix.fromBlocks (0 : Matrix (Fin s) (Fin s) ℝ) 0 0 Δ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [seedDirectSum_def, Matrix.one_apply]

private lemma trace_quad_cross_symm {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} (hA : A.IsSymm) {B : Matrix β β ℝ} (hB : B.IsSymm)
    (P Q : Matrix α β ℝ) :
    Matrix.trace (A * P * B * Qᵀ) = Matrix.trace (A * Q * B * Pᵀ) := by
  classical
  calc
    Matrix.trace (A * P * B * Qᵀ)
        = Matrix.trace ((A * P * B * Qᵀ)ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (Q * Bᵀ * Pᵀ * Aᵀ) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (Q * (B * Pᵀ * A)) := by
        rw [hA.eq, hB.eq]
        simp [Matrix.mul_assoc]
    _ = Matrix.trace ((B * Pᵀ * A) * Q) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B * (Pᵀ * A * Q)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((Pᵀ * A * Q) * B) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Pᵀ * (A * Q * B)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (A * Q * B * Pᵀ) := Matrix.trace_mul_comm _ _

private lemma matchingTraceObj_add_eq {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} (hA : A.IsSymm) {B : Matrix β β ℝ} (hB : B.IsSymm)
    (P Q : Matrix α β ℝ) :
    matchingTraceObj A B (P + Q) - matchingTraceObj A B P =
      2 * Matrix.trace (A * Q * B * Pᵀ) + Matrix.trace (A * Q * B * Qᵀ) := by
  classical
  rw [matchingTraceObj_def, matchingTraceObj_def]
  have hexp :
      A * (P + Q) * B * (P + Q)ᵀ =
        A * P * B * Pᵀ + (A * P * B * Qᵀ + (A * Q * B * Pᵀ + A * Q * B * Qᵀ)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_quad_cross_symm hA hB P Q]
  ring

private lemma trace_toBlocks_cross_symm {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Δ : Matrix (Fin c) (Fin d) ℝ) :
    Matrix.trace (A.toBlocks₁₂ * Δ * B.toBlocks₂₁) =
      Matrix.trace ((A.toBlocks₂₁ * B.toBlocks₁₂)ᵀ * Δ) := by
  have hA12 : A.toBlocks₁₂ = (A.toBlocks₂₁)ᵀ := by
    ext i j
    have hij := congrFun (congrFun hA.eq (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hij.symm
  have hB21 : B.toBlocks₂₁ = (B.toBlocks₁₂)ᵀ := by
    ext i j
    have hij := congrFun (congrFun hB.eq (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hij.symm
  rw [hA12, hB21]
  calc
    Matrix.trace ((A.toBlocks₂₁)ᵀ * Δ * (B.toBlocks₁₂)ᵀ)
        = Matrix.trace (((A.toBlocks₂₁)ᵀ * Δ * (B.toBlocks₁₂)ᵀ)ᵀ) :=
          (Matrix.trace_transpose _).symm
    _ = Matrix.trace (B.toBlocks₁₂ * (Δᵀ * A.toBlocks₂₁)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (Δᵀ * (A.toBlocks₂₁ * B.toBlocks₁₂)) := by
          rw [Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
    _ = Matrix.trace ((Δᵀ * (A.toBlocks₂₁ * B.toBlocks₁₂))ᵀ) :=
          (Matrix.trace_transpose _).symm
    _ = Matrix.trace ((A.toBlocks₂₁ * B.toBlocks₁₂)ᵀ * Δ) := by
          simp [Matrix.transpose_mul]

private lemma trace_toBlocks_quad_symm {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Z Δ : Matrix (Fin c) (Fin d) ℝ) :
    Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Zᵀ) =
      Matrix.trace ((A.toBlocks₂₂ * Z * B.toBlocks₂₂)ᵀ * Δ) := by
  have hA22 : A.toBlocks₂₂ᵀ = A.toBlocks₂₂ := by
    ext i j
    have hij := congrFun (congrFun hA.eq (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂] using hij
  have hB22 : B.toBlocks₂₂ᵀ = B.toBlocks₂₂ := by
    ext i j
    have hij := congrFun (congrFun hB.eq (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂] using hij
  calc
    Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Zᵀ)
        = Matrix.trace ((A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Zᵀ)ᵀ) :=
          (Matrix.trace_transpose _).symm
    _ = Matrix.trace ((Z * B.toBlocks₂₂ * Δᵀ) * A.toBlocks₂₂) := by
          simp [Matrix.transpose_mul, hA22, hB22, Matrix.mul_assoc]
    _ = Matrix.trace (A.toBlocks₂₂ * Z * B.toBlocks₂₂ * Δᵀ) := by
          rw [Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
    _ = Matrix.trace ((A.toBlocks₂₂ * Z * B.toBlocks₂₂ * Δᵀ)ᵀ) :=
          (Matrix.trace_transpose _).symm
    _ = Matrix.trace ((A.toBlocks₂₂ * Z * B.toBlocks₂₂)ᵀ * Δ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
          exact Matrix.trace_mul_comm Δ _

private lemma trace_fromBlocks_eq {m n : ℕ}
    (M₁₁ : Matrix (Fin m) (Fin m) ℝ) (M₁₂ : Matrix (Fin m) (Fin n) ℝ)
    (M₂₁ : Matrix (Fin n) (Fin m) ℝ) (M₂₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      Matrix.trace M₁₁ + Matrix.trace M₂₂ := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Exact quadratic Taylor expansion of `seededMatchingObj A B` at `Z` in direction `Δ`:
`f(Z + Δ) - f(Z) = 2 ⟨A^{(21)} B^{(12)} + A^{(22)} Z B^{(22)}, Δ⟩ + tr(A^{(22)} Δ B^{(22)} Δᵀ)`. -/
theorem seededMatchingObj_add_eq {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Z Δ : Matrix (Fin c) (Fin d) ℝ) :
    seededMatchingObj A B (Z + Δ) - seededMatchingObj A B Z =
      2 * glapObj (fwLinearCoeff A B Z) Δ +
        Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Δᵀ) := by
  let P₀ : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin d) ℝ := seedDirectSum (s := s) Z
  let EΔ : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin s) (Fin s) ℝ) 0 0 Δ
  have hAE :
      A * EΔ =
        Matrix.fromBlocks (0 : Matrix (Fin s) (Fin s) ℝ)
          (A.toBlocks₁₂ * Δ) 0 (A.toBlocks₂₂ * Δ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [EΔ, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  have hAEB :
      A * EΔ * B =
        Matrix.fromBlocks
          (A.toBlocks₁₂ * Δ * B.toBlocks₂₁)
          (A.toBlocks₁₂ * Δ * B.toBlocks₂₂)
          (A.toBlocks₂₂ * Δ * B.toBlocks₂₁)
          (A.toBlocks₂₂ * Δ * B.toBlocks₂₂) := by
    rw [hAE]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  have hlin :
      Matrix.trace (A * EΔ * B * P₀ᵀ) = glapObj (fwLinearCoeff A B Z) Δ := by
    have hprod :
        A * EΔ * B * P₀ᵀ =
          Matrix.fromBlocks
            (A.toBlocks₁₂ * Δ * B.toBlocks₂₁)
            (A.toBlocks₁₂ * Δ * B.toBlocks₂₂ * Zᵀ)
            (A.toBlocks₂₂ * Δ * B.toBlocks₂₁)
            (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Zᵀ) := by
      rw [hAEB]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [P₀, seedDirectSum_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hprod, trace_fromBlocks_eq, trace_toBlocks_cross_symm hA hB Δ,
      trace_toBlocks_quad_symm hA hB Z Δ, ← Matrix.trace_add, ← Matrix.add_mul,
      ← Matrix.transpose_add, ← fwLinearCoeff_def, ← glapObj_def]
  have hquad :
      Matrix.trace (A * EΔ * B * EΔᵀ) =
        Matrix.trace (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Δᵀ) := by
    have hprod :
        A * EΔ * B * EΔᵀ =
          Matrix.fromBlocks
            (0 : Matrix (Fin s) (Fin s) ℝ)
            (A.toBlocks₁₂ * Δ * B.toBlocks₂₂ * Δᵀ)
            0
            (A.toBlocks₂₂ * Δ * B.toBlocks₂₂ * Δᵀ) := by
      rw [hAEB]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [EΔ, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hprod, trace_fromBlocks_eq, Matrix.trace_zero, zero_add]
  rw [seededMatchingObj_def, seededMatchingObj_def, seedDirectSum_add_eq Z Δ]
  change matchingTraceObj A B (P₀ + EΔ) - matchingTraceObj A B P₀ = _
  rw [matchingTraceObj_add_eq hA hB P₀ EΔ, hlin, hquad]

/-- Linear scaling of `glapObj` in its second argument. -/
theorem glapObj_smul_right {c d : ℕ} (M : Matrix (Fin c) (Fin d) ℝ) (r : ℝ)
    (X : Matrix (Fin c) (Fin d) ℝ) :
    glapObj M (r • X) = r * glapObj M X := by
  simp only [glapObj_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact 1D quadratic parametrization of `seededMatchingObj` along the line segment
`λ • X* + (1 - λ) • Z`. -/
theorem seededMatchingObj_line_eq {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) (lam : ℝ) :
    seededMatchingObj A B (lam • Xstar + (1 - lam) • Z) - seededMatchingObj A B Z =
      (2 * glapObj (fwLinearCoeff A B Z) (Xstar - Z)) * lam +
        (Matrix.trace (A.toBlocks₂₂ * (Xstar - Z) * B.toBlocks₂₂ * (Xstar - Z)ᵀ)) * lam ^ 2 := by
  have hseg : lam • Xstar + (1 - lam) • Z = Z + lam • (Xstar - Z) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hseg, seededMatchingObj_add_eq hA hB Z (lam • (Xstar - Z)), glapObj_smul_right]
  have hquad :
      Matrix.trace (A.toBlocks₂₂ * (lam • (Xstar - Z)) * B.toBlocks₂₂ * (lam • (Xstar - Z))ᵀ) =
        Matrix.trace (A.toBlocks₂₂ * (Xstar - Z) * B.toBlocks₂₂ * (Xstar - Z)ᵀ) * lam ^ 2 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hquad]
  ring

end QuadraticExpansion

/-! ### Exact 1D Line Search on `[0, 1]` -/

section LineSearch

/-- The exact line-search step size `fwLineSearchCoeff A B Z Xstar` always lies in `[0, 1]`. -/
theorem fwLineSearchCoeff_mem_Icc {s c d : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) :
    fwLineSearchCoeff A B Z Xstar ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fwLineSearchCoeff_def]
  dsimp only
  split_ifs with hq2 hpos
  · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  · exact Set.right_mem_Icc.mpr zero_le_one
  · exact Set.left_mem_Icc.mpr zero_le_one

/-- The Frank-Wolfe line-search update `fwLineSearchStep A B Z Xstar` preserves membership in
`𝒟_{c,d,e}`. -/
theorem fwLineSearchStep_mem_doublySubstochasticFixedSum {s c d e : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    {Z Xstar : Matrix (Fin c) (Fin d) ℝ}
    (hZ : Z ∈ doublySubstochasticFixedSum c d e)
    (hX : Xstar ∈ doublySubstochasticFixedSum c d e) :
    fwLineSearchStep A B Z Xstar ∈ doublySubstochasticFixedSum c d e := by
  rw [fwLineSearchStep_def]
  dsimp only
  exact smul_add_one_sub_smul_mem_doublySubstochasticFixedSum hZ hX
    (fwLineSearchCoeff_mem_Icc A B Z Xstar)

/-- Exact global maximization of a 1D quadratic function `λ ↦ q₁ λ + q₂ λ²` over `[0, 1]`. -/
theorem quad1D_le_opt_on_Icc (q1 q2 : ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let lamStar :=
      if q2 < 0 then max 0 (min 1 (-q1 / (2 * q2)))
      else if 0 < q1 + q2 then 1 else 0
    q1 * lam + q2 * lam ^ 2 ≤ q1 * lamStar + q2 * lamStar ^ 2 := by
  dsimp only
  rcases hlam with ⟨hlam0, hlam1⟩
  split_ifs with hq2 hpos
  · set v := -q1 / (2 * q2)
    have hq2_ne : 2 * q2 ≠ 0 := by linarith
    have hq1 : q1 = -2 * q2 * v := by
      dsimp only [v]
      have hmul : -2 * q2 * (-q1 / (2 * q2)) = -(-q1) := by
        calc
          -2 * q2 * (-q1 / (2 * q2)) = -((2 * q2) * (-q1 / (2 * q2))) := by ring
          _ = -(-q1) := by rw [mul_div_cancel₀ _ hq2_ne]
      linarith
    have hsq : ∀ t : ℝ, q1 * t + q2 * t ^ 2 = q2 * (t - v) ^ 2 - q2 * v ^ 2 := by
      intro t
      rw [hq1]
      ring
    rw [hsq lam, hsq (max 0 (min 1 v))]
    have hdist : (max 0 (min 1 v) - v) ^ 2 ≤ (lam - v) ^ 2 := by
      by_cases hv0 : v < 0
      · have hmin : min 1 v = v := min_eq_right (by linarith)
        have hmax : max 0 (min 1 v) = 0 := by rw [hmin]; exact max_eq_left (le_of_lt hv0)
        rw [hmax]
        nlinarith
      · push Not at hv0
        by_cases hv1 : 1 < v
        · have hmin : min 1 v = 1 := min_eq_left (le_of_lt hv1)
          have hmax : max 0 (min 1 v) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
          rw [hmax]
          nlinarith
        · push Not at hv1
          have hmin : min 1 v = v := min_eq_right hv1
          have hmax : max 0 (min 1 v) = v := by rw [hmin]; exact max_eq_right hv0
          rw [hmax, sub_self, zero_pow two_ne_zero]
          exact sq_nonneg _
    have hmul : q2 * (lam - v) ^ 2 ≤ q2 * (max 0 (min 1 v) - v) ^ 2 :=
      mul_le_mul_of_nonpos_left hdist (le_of_lt hq2)
    linarith
  · push Not at hq2
    have hlam_sq : lam ^ 2 ≤ lam := by nlinarith
    have hq2_sq : q2 * lam ^ 2 ≤ q2 * lam := mul_le_mul_of_nonneg_left hlam_sq hq2
    have h1 : (q1 + q2) * lam ≤ (q1 + q2) * 1 :=
      mul_le_mul_of_nonneg_left hlam1 (le_of_lt hpos)
    linarith
  · push Not at hq2 hpos
    have hlam_sq : lam ^ 2 ≤ lam := by nlinarith
    have hq2_sq : q2 * lam ^ 2 ≤ q2 * lam := mul_le_mul_of_nonneg_left hlam_sq hq2
    have h0 : (q1 + q2) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos hlam0
    linarith

/-- `fwLineSearchCoeff A B Z Xstar` globally maximizes the relaxed seeded matching objective
along the line segment `{λ • X* + (1 - λ) • Z : λ ∈ [0, 1]}`. -/
theorem isMaxOn_fwLineSearchCoeff {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) :
    IsMaxOn (fun lam : ℝ ↦ seededMatchingObj A B (lam • Xstar + (1 - lam) • Z))
      (Set.Icc (0 : ℝ) 1) (fwLineSearchCoeff A B Z Xstar) := by
  intro lam hlam
  change seededMatchingObj A B (lam • Xstar + (1 - lam) • Z) ≤
    seededMatchingObj A B (fwLineSearchCoeff A B Z Xstar • Xstar +
      (1 - fwLineSearchCoeff A B Z Xstar) • Z)
  have h1 := seededMatchingObj_line_eq hA hB Z Xstar lam
  have h2 := seededMatchingObj_line_eq hA hB Z Xstar (fwLineSearchCoeff A B Z Xstar)
  have hq := quad1D_le_opt_on_Icc
    (2 * glapObj (fwLinearCoeff A B Z) (Xstar - Z))
    (Matrix.trace (A.toBlocks₂₂ * (Xstar - Z) * B.toBlocks₂₂ * (Xstar - Z)ᵀ)) hlam
  rw [fwLineSearchCoeff_def] at h2 ⊢
  dsimp only at h2 hq ⊢
  linarith

/-- The exact line-search step never decreases `seededMatchingObj A B`. -/
theorem seededMatchingObj_le_fwLineSearchStep {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (Z Xstar : Matrix (Fin c) (Fin d) ℝ) :
    seededMatchingObj A B Z ≤ seededMatchingObj A B (fwLineSearchStep A B Z Xstar) := by
  have hmax := isMaxOn_fwLineSearchCoeff hA hB Z Xstar (Set.left_mem_Icc.mpr zero_le_one)
  change seededMatchingObj A B ((0 : ℝ) • Xstar + (1 - (0 : ℝ)) • Z) ≤
    seededMatchingObj A B (fwLineSearchCoeff A B Z Xstar • Xstar +
      (1 - fwLineSearchCoeff A B Z Xstar) • Z) at hmax
  have hzero : (0 : ℝ) • Xstar + (1 - (0 : ℝ)) • Z = Z := by simp
  rw [hzero] at hmax
  rw [fwLineSearchStep_def]
  exact hmax

end LineSearch

/-! ### Algorithm 1 (`ssSGM`) and Algorithm 2 (`GLAP`) Invariants & Decoding -/

section AlgorithmInvariants

/-- One Frank-Wolfe step `ssSgmStep A B e Z` maps `𝒟_{c,d,e}` into `𝒟_{c,d,e}`. -/
theorem ssSgmStep_mem_doublySubstochasticFixedSum {s c d e : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (hec : e ≤ c) (hed : e ≤ d) {Z : Matrix (Fin c) (Fin d) ℝ}
    (hZ : Z ∈ doublySubstochasticFixedSum c d e) :
    ssSgmStep A B e Z ∈ doublySubstochasticFixedSum c d e := by
  rw [ssSgmStep_def]
  exact fwLineSearchStep_mem_doublySubstochasticFixedSum A B hZ
    (partialPermMatrices_subset_doublySubstochasticFixedSum c d e
      (glapSolve_mem_partialPermMatrices (fwLinearCoeff A B Z) hec hed))

/-- One Frank-Wolfe step `ssSgmStep A B e` never decreases `seededMatchingObj A B`. -/
theorem seededMatchingObj_le_ssSgmStep {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (e : ℕ) (Z : Matrix (Fin c) (Fin d) ℝ) :
    seededMatchingObj A B Z ≤ seededMatchingObj A B (ssSgmStep A B e Z) := by
  rw [ssSgmStep_def]
  exact seededMatchingObj_le_fwLineSearchStep hA hB Z _

/-- Every Frank-Wolfe iterate `ssSgmIter A B e t` stays inside `𝒟_{c,d,e}` for `e ≤ min c d`. -/
theorem ssSgmIter_mem_doublySubstochasticFixedSum {s c d e : ℕ}
    (A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ)
    (B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ)
    (hec : e ≤ c) (hed : e ≤ d) (t : ℕ) :
    ssSgmIter A B e t ∈ doublySubstochasticFixedSum c d e := by
  induction t with
  | zero => exact fwInitMatrix_mem_doublySubstochasticFixedSum hec hed
  | succ t ih => exact ssSgmStep_mem_doublySubstochasticFixedSum A B hec hed ih

/-- Along the `ssSGM` Frank-Wolfe trajectory `t ↦ ssSgmIter A B e t`, the relaxed objective
`seededMatchingObj A B (ssSgmIter A B e t)` is monotonically nondecreasing in `t`. -/
theorem seededMatchingObj_ssSgmIter_mono {s c d : ℕ}
    {A : Matrix (Fin s ⊕ Fin c) (Fin s ⊕ Fin c) ℝ} (hA : A.IsSymm)
    {B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℝ} (hB : B.IsSymm)
    (e : ℕ) :
    Monotone (fun t : ℕ ↦ seededMatchingObj A B (ssSgmIter A B e t)) :=
  monotone_nat_of_le_succ fun t ↦ seededMatchingObj_le_ssSgmStep hA hB e (ssSgmIter A B e t)

/-- Specialization of `ssSgmIter_mem_doublySubstochasticFixedSum` to the problem dimensions
`(m - s, n - s, K - s)` with `s ≤ K ≤ min m n`. -/
theorem ssSgmIter_mem_doublySubstochasticFixedSum_sub {m n K s : ℕ}
    (hsK : s ≤ K) (hKm : K ≤ m) (hKn : K ≤ n)
    (A : Matrix (Fin s ⊕ Fin (m - s)) (Fin s ⊕ Fin (m - s)) ℝ)
    (B : Matrix (Fin s ⊕ Fin (n - s)) (Fin s ⊕ Fin (n - s)) ℝ)
    (t : ℕ) :
    ssSgmIter A B (K - s) t ∈ doublySubstochasticFixedSum (m - s) (n - s) (K - s) :=
  ssSgmIter_mem_doublySubstochasticFixedSum A B (by omega) (by omega) t

/-- Frobenius projection identity: for any binary partial permutation matrix `X ∈ Π_{c,d,e}`,
`‖X - Z‖_F² = e - 2 tr(Zᵀ X) + ‖Z‖_F²`. -/
theorem frobeniusNormSq_sub_eq_of_mem_partialPermMatrices {c d e : ℕ}
    {X : Matrix (Fin c) (Fin d) ℝ} (hX : X ∈ partialPermMatrices c d e)
    (Z : Matrix (Fin c) (Fin d) ℝ) :
    ∑ i : Fin c, ∑ j : Fin d, (X i j - Z i j) ^ 2 =
      (e : ℝ) - 2 * glapObj Z X + ∑ i : Fin c, ∑ j : Fin d, (Z i j) ^ 2 := by
  rw [mem_partialPermMatrices_iff] at hX
  rcases hX with ⟨h01, _, _, hsum⟩
  have hXsq : ∀ i j, (X i j) ^ 2 = X i j := by
    intro i j
    rcases h01 i j with h | h <;> simp [h]
  have hterm :
      ∀ i j, (X i j - Z i j) ^ 2 = X i j - 2 * (Z i j * X i j) + (Z i j) ^ 2 := by
    intro i j
    calc
      (X i j - Z i j) ^ 2 = (X i j) ^ 2 - 2 * (Z i j * X i j) + (Z i j) ^ 2 := by ring
      _ = X i j - 2 * (Z i j * X i j) + (Z i j) ^ 2 := by rw [hXsq i j]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, ← glapObj_eq_sum]

/-- The discrete projection `ssSgmProject Z e` belongs to `Π_{c,d,e}` for `e ≤ min c d`. -/
theorem ssSgmProject_mem_partialPermMatrices {c d e : ℕ} (Z : Matrix (Fin c) (Fin d) ℝ)
    (hec : e ≤ c) (hed : e ≤ d) :
    ssSgmProject Z e ∈ partialPermMatrices c d e := by
  rw [ssSgmProject_def]
  exact glapSolve_mem_partialPermMatrices Z hec hed

/-- The discrete projection `ssSgmProject Z e` minimizes the squared Frobenius distance
`X ↦ ∑ i, ∑ j, (X i j - Z i j) ^ 2` over `Π_{c,d,e}` (Section 3.2, lines 349–354). -/
theorem isMinOn_ssSgmProject {c d e : ℕ} (Z : Matrix (Fin c) (Fin d) ℝ)
    (hec : e ≤ c) (hed : e ≤ d) :
    IsMinOn (fun X : Matrix (Fin c) (Fin d) ℝ ↦ ∑ i, ∑ j, (X i j - Z i j) ^ 2)
      (partialPermMatrices c d e) (ssSgmProject Z e) := by
  intro X hX
  change ∑ i, ∑ j, (ssSgmProject Z e i j - Z i j) ^ 2 ≤ ∑ i, ∑ j, (X i j - Z i j) ^ 2
  have hproj_mem := ssSgmProject_mem_partialPermMatrices Z hec hed
  rw [frobeniusNormSq_sub_eq_of_mem_partialPermMatrices hproj_mem Z,
    frobeniusNormSq_sub_eq_of_mem_partialPermMatrices hX Z]
  have hmax : glapObj Z X ≤ glapObj Z (ssSgmProject Z e) := by
    rw [ssSgmProject_def]
    exact isMaxOn_glapObj_glapSolve Z hec hed hX
  linarith

/-! ### Decoded Seeded Subgraph-to-Subgraph Correspondence -/

/-- Membership characterization for `ssSgmLeftSupport`. -/
@[simp]
theorem mem_ssSgmLeftSupport_iff {s c d : ℕ} {Xstar : Matrix (Fin c) (Fin d) ℝ}
    {i : Fin s ⊕ Fin c} :
    i ∈ ssSgmLeftSupport (s := s) Xstar ↔
      ∃ j : Fin s ⊕ Fin d, seedDirectSum (s := s) Xstar i j = 1 := by
  classical
  change i ∈ Finset.univ.filter _ ↔ _
  simp

/-- Membership characterization for `ssSgmRightSupport`. -/
@[simp]
theorem mem_ssSgmRightSupport_iff {s c d : ℕ} {Xstar : Matrix (Fin c) (Fin d) ℝ}
    {j : Fin s ⊕ Fin d} :
    j ∈ ssSgmRightSupport (s := s) Xstar ↔
      ∃ i : Fin s ⊕ Fin c, seedDirectSum (s := s) Xstar i j = 1 := by
  classical
  change j ∈ Finset.univ.filter _ ↔ _
  simp

/-- Every seed vertex `Sum.inl i` belongs to `ssSgmLeftSupport Xstar`. -/
theorem inl_mem_ssSgmLeftSupport {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) (i : Fin s) :
    Sum.inl i ∈ ssSgmLeftSupport (s := s) Xstar := by
  rw [mem_ssSgmLeftSupport_iff]
  exact ⟨Sum.inl i, by simp⟩

/-- Every seed vertex `Sum.inl i` belongs to `ssSgmRightSupport Xstar`. -/
theorem inl_mem_ssSgmRightSupport {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) (i : Fin s) :
    Sum.inl i ∈ ssSgmRightSupport (s := s) Xstar := by
  rw [mem_ssSgmRightSupport_iff]
  exact ⟨Sum.inl i, by simp⟩

/-- A nonseed vertex `Sum.inr i` lies in `ssSgmLeftSupport Xstar` iff row `i` of `Xstar`
contains a `1`. -/
theorem inr_mem_ssSgmLeftSupport_iff {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) (i : Fin c) :
    Sum.inr i ∈ ssSgmLeftSupport (s := s) Xstar ↔ ∃ j : Fin d, Xstar i j = 1 := by
  rw [mem_ssSgmLeftSupport_iff]
  constructor
  · rintro ⟨j | j, hj⟩
    · simp at hj
    · exact ⟨j, by simpa using hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨Sum.inr j, by simpa using hj⟩

/-- A nonseed vertex `Sum.inr j` lies in `ssSgmRightSupport Xstar` iff column `j` of `Xstar`
contains a `1`. -/
theorem inr_mem_ssSgmRightSupport_iff {s c d : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ) (j : Fin d) :
    Sum.inr j ∈ ssSgmRightSupport (s := s) Xstar ↔ ∃ i : Fin c, Xstar i j = 1 := by
  rw [mem_ssSgmRightSupport_iff]
  constructor
  · rintro ⟨i | i, hi⟩
    · simp at hi
    · exact ⟨i, by simpa using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨Sum.inr i, by simpa using hi⟩

private lemma partialPerm_unique_col {c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ}
    (hX : X ∈ partialPermMatrices c d e) {i : Fin c} {j₁ j₂ : Fin d}
    (h₁ : X i j₁ = 1) (h₂ : X i j₂ = 1) : j₁ = j₂ := by
  by_contra hne
  rw [mem_partialPermMatrices_iff] at hX
  rcases hX with ⟨h01, hrow, _, _⟩
  have hnonneg : ∀ j, 0 ≤ X i j := fun j ↦ by
    rcases h01 i j with h0 | h1 <;> linarith
  have hsum2 : X i j₁ + X i j₂ ≤ ∑ j : Fin d, X i j :=
    Finset.add_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne
  linarith [hrow i]

private lemma partialPerm_unique_row {c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ}
    (hX : X ∈ partialPermMatrices c d e) {i₁ i₂ : Fin c} {j : Fin d}
    (h₁ : X i₁ j = 1) (h₂ : X i₂ j = 1) : i₁ = i₂ := by
  by_contra hne
  rw [mem_partialPermMatrices_iff] at hX
  rcases hX with ⟨h01, _, hcol, _⟩
  have hnonneg : ∀ i, 0 ≤ X i j := fun i ↦ by
    rcases h01 i j with h0 | h1 <;> linarith
  have hsum2 : X i₁ j + X i₂ j ≤ ∑ i : Fin c, X i j :=
    Finset.add_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne
  linarith [hcol j]

private lemma seedDirectSum_unique_col {s c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ}
    (hX : X ∈ partialPermMatrices c d e) {i : Fin s ⊕ Fin c} {j₁ j₂ : Fin s ⊕ Fin d}
    (h₁ : seedDirectSum (s := s) X i j₁ = 1) (h₂ : seedDirectSum (s := s) X i j₂ = 1) :
    j₁ = j₂ := by
  rcases i with i | i <;> rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂
  · simp only [seedDirectSum_inl_inl, ite_eq_left_iff, zero_ne_one, imp_false,
      Classical.not_not] at h₁ h₂
    exact congrArg Sum.inl (h₁.symm.trans h₂)
  · simp at h₂
  · simp at h₁
  · simp at h₁
  · simp at h₁
  · simp at h₁
  · simp at h₂
  · simp only [seedDirectSum_inr_inr] at h₁ h₂
    exact congrArg Sum.inr (partialPerm_unique_col hX h₁ h₂)

private lemma seedDirectSum_unique_row {s c d e : ℕ} {X : Matrix (Fin c) (Fin d) ℝ}
    (hX : X ∈ partialPermMatrices c d e) {i₁ i₂ : Fin s ⊕ Fin c} {j : Fin s ⊕ Fin d}
    (h₁ : seedDirectSum (s := s) X i₁ j = 1) (h₂ : seedDirectSum (s := s) X i₂ j = 1) :
    i₁ = i₂ := by
  rcases j with j | j <;> rcases i₁ with i₁ | i₁ <;> rcases i₂ with i₂ | i₂
  · simp only [seedDirectSum_inl_inl, ite_eq_left_iff, zero_ne_one, imp_false,
      Classical.not_not] at h₁ h₂
    exact congrArg Sum.inl (h₁.trans h₂.symm)
  · simp at h₂
  · simp at h₁
  · simp at h₁
  · simp at h₁
  · simp at h₁
  · simp at h₂
  · simp only [seedDirectSum_inr_inr] at h₁ h₂
    exact congrArg Sum.inr (partialPerm_unique_row hX h₁ h₂)

/-- The decoded partial vertex correspondence `ϕ : Ω ≃ Λ` between `ssSgmLeftSupport Xstar`
and `ssSgmRightSupport Xstar` defined by `ϕ(v_i) = w_j ↔ (I_s ⊕ X*)_{ij} = 1`
(Algorithm 1 output, lines 383–385). -/
noncomputable def ssSgmDecode {s c d e : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ)
    (hX : Xstar ∈ partialPermMatrices c d e) :
    ssSgmLeftSupport (s := s) Xstar ≃ ssSgmRightSupport (s := s) Xstar where
  toFun i :=
    let hj : ∃ j : Fin s ⊕ Fin d, seedDirectSum (s := s) Xstar i.1 j = 1 :=
      mem_ssSgmLeftSupport_iff.mp i.2
    ⟨Classical.choose hj, mem_ssSgmRightSupport_iff.mpr ⟨i.1, Classical.choose_spec hj⟩⟩
  invFun j :=
    let hi : ∃ i : Fin s ⊕ Fin c, seedDirectSum (s := s) Xstar i j.1 = 1 :=
      mem_ssSgmRightSupport_iff.mp j.2
    ⟨Classical.choose hi, mem_ssSgmLeftSupport_iff.mpr ⟨j.1, Classical.choose_spec hi⟩⟩
  left_inv i := by
    apply Subtype.ext
    dsimp only
    let hj : ∃ j : Fin s ⊕ Fin d, seedDirectSum (s := s) Xstar i.1 j = 1 :=
      mem_ssSgmLeftSupport_iff.mp i.2
    let hi : ∃ i' : Fin s ⊕ Fin c,
        seedDirectSum (s := s) Xstar i' (Classical.choose hj) = 1 :=
      ⟨i.1, Classical.choose_spec hj⟩
    exact seedDirectSum_unique_row hX (Classical.choose_spec hi) (Classical.choose_spec hj)
  right_inv j := by
    apply Subtype.ext
    dsimp only
    let hi : ∃ i : Fin s ⊕ Fin c, seedDirectSum (s := s) Xstar i j.1 = 1 :=
      mem_ssSgmRightSupport_iff.mp j.2
    let hj : ∃ j' : Fin s ⊕ Fin d,
        seedDirectSum (s := s) Xstar (Classical.choose hi) j' = 1 :=
      ⟨j.1, Classical.choose_spec hi⟩
    exact seedDirectSum_unique_col hX (Classical.choose_spec hj) (Classical.choose_spec hi)

/-- Equivalence `ssSgmDecode Xstar hX i = j ↔ (I_s ⊕ X*)_{ij} = 1` (Algorithm 1, lines 383–385). -/
@[simp]
theorem ssSgmDecode_apply_iff {s c d e : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ)
    (hX : Xstar ∈ partialPermMatrices c d e)
    (i : ssSgmLeftSupport (s := s) Xstar) (j : Fin s ⊕ Fin d) :
    (ssSgmDecode (s := s) Xstar hX i : Fin s ⊕ Fin d) = j ↔
      seedDirectSum (s := s) Xstar i.1 j = 1 := by
  let hj : ∃ j' : Fin s ⊕ Fin d, seedDirectSum (s := s) Xstar i.1 j' = 1 :=
    mem_ssSgmLeftSupport_iff.mp i.2
  change Classical.choose hj = j ↔ seedDirectSum (s := s) Xstar i.1 j = 1
  constructor
  · rintro rfl
    exact Classical.choose_spec hj
  · intro h1
    exact seedDirectSum_unique_col hX (Classical.choose_spec hj) h1

/-- Every seed vertex `Sum.inl i` is mapped to itself by `ssSgmDecode`. -/
@[simp]
theorem ssSgmDecode_inl {s c d e : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ)
    (hX : Xstar ∈ partialPermMatrices c d e) (i : Fin s) :
    (ssSgmDecode (s := s) Xstar hX ⟨Sum.inl i, inl_mem_ssSgmLeftSupport Xstar i⟩ :
      Fin s ⊕ Fin d) = Sum.inl i :=
  (ssSgmDecode_apply_iff (s := s) Xstar hX _ _).mpr (by simp)

/-- For `Xstar ∈ Π_{c,d,e}`, the left support `ssSgmLeftSupport Xstar` has cardinality `s + e`. -/
theorem card_ssSgmLeftSupport {s c d e : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ)
    (hX : Xstar ∈ partialPermMatrices c d e) :
    (ssSgmLeftSupport (s := s) Xstar).card = s + e := by
  classical
  have hdecomp :
      ssSgmLeftSupport (s := s) Xstar =
        (Finset.univ.image (Sum.inl : Fin s → Fin s ⊕ Fin c)) ∪
          ((Finset.univ.filter fun i : Fin c ↦ ∃ j : Fin d, Xstar i j = 1).image Sum.inr) := by
    ext x
    rcases x with i | i <;> simp
  have hdisj :
      Disjoint (Finset.univ.image (Sum.inl : Fin s → Fin s ⊕ Fin c))
        ((Finset.univ.filter fun i : Fin c ↦ ∃ j : Fin d, Xstar i j = 1).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, h⟩
    cases h
  rw [hdecomp, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [mem_partialPermMatrices_iff] at hX
  rcases hX with ⟨h01, hrow, _, hsum⟩
  have hrow_eq :
      ∀ i : Fin c,
        (∑ j : Fin d, Xstar i j) =
          if (∃ j : Fin d, Xstar i j = 1) then (1 : ℝ) else 0 := by
    intro i
    split_ifs with hex
    · rcases hex with ⟨j₀, hj₀⟩
      have hnonneg : ∀ j : Fin d, 0 ≤ Xstar i j := fun j ↦ by
        rcases h01 i j with h0 | h1 <;> linarith
      have hge : 1 ≤ ∑ j : Fin d, Xstar i j := by
        rw [← hj₀]
        exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀)
      exact le_antisymm (hrow i) hge
    · apply Finset.sum_eq_zero
      intro j _
      rcases h01 i j with h0 | h1
      · exact h0
      · exact False.elim (hex ⟨j, h1⟩)
  simp_rw [hrow_eq] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact Nat.cast_injective hsum

/-- For `Xstar ∈ Π_{c,d,e}`, the right support `ssSgmRightSupport Xstar` has cardinality `s + e`. -/
theorem card_ssSgmRightSupport {s c d e : ℕ} (Xstar : Matrix (Fin c) (Fin d) ℝ)
    (hX : Xstar ∈ partialPermMatrices c d e) :
    (ssSgmRightSupport (s := s) Xstar).card = s + e := by
  have hcard :
      Fintype.card (ssSgmLeftSupport (s := s) Xstar) =
        Fintype.card (ssSgmRightSupport (s := s) Xstar) :=
    Fintype.card_congr (ssSgmDecode (s := s) Xstar hX)
  rw [← Fintype.card_coe (ssSgmRightSupport (s := s) Xstar), ← hcard,
    Fintype.card_coe (ssSgmLeftSupport (s := s) Xstar),
    card_ssSgmLeftSupport Xstar hX]

/-- For `Xstar ∈ Π_{m-s,n-s,K-s}` with `s ≤ K`, the decoded left and right vertex sets both
have cardinality `K`. -/
theorem card_ssSgmSupports_eq_K {m n K s : ℕ} (hsK : s ≤ K)
    (Xstar : Matrix (Fin (m - s)) (Fin (n - s)) ℝ)
    (hX : Xstar ∈ partialPermMatrices (m - s) (n - s) (K - s)) :
    (ssSgmLeftSupport (s := s) Xstar).card = K ∧
      (ssSgmRightSupport (s := s) Xstar).card = K := by
  refine ⟨?_, ?_⟩
  · rw [card_ssSgmLeftSupport Xstar hX]
    omega
  · rw [card_ssSgmRightSupport Xstar hX]
    omega

end AlgorithmInvariants

end Papers.arxiv_2306_04016
