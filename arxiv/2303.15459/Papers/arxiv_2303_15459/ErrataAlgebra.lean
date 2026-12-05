module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.POptimCase1
public import Papers.arxiv_2303_15459.POptimCase2

import Papers.arxiv_2303_15459.HyperbolicJacobian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic and Pointwise P-Optimization Discrepancies in `arXiv:2303.15459`

Formal counterexamples and disproof theorems for the four algebraic and pointwise P-optimization
statement discrepancies identified in `main.tex`:

1. `erratum_F_factor_half`: missing factor `1 / 2` in `F = ‖D - P‖²` at `main.tex:217` relative
   to `main.tex:140, 220, 228, 235`.
2. `erratum_d_vector_nonsymmetric`: non-symmetric off-diagonal entry `d₁₂` instead of `dₛ` in
   `d = (d₁₁, d₂₂, d₁₂)ᵀ` at `main.tex:270` relative to `main.tex:252`.
3. `erratum_case1_non_uniqueness`: spurious deduction `μ₂ = 0` (`main.tex:317`) and two-solution
   uniqueness claim (`main.tex:323`) in Case 1 (`Dₛ = d I`), ignoring the constraint coupling.
4. `erratum_case2_double_root_and_singular_lambda`: three-distinct-roots claim (`main.tex:332`)
   and invertibility claim for `Λ(1 ± √|δₛ| / f)` (`main.tex:361`) in Case 2 (`d₁₁ = -d₂₂`)
   at the double-root threshold `√|δₛ| = 2 f`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open scoped Matrix Matrix.Norms.Frobenius

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### 1. Missing `1 / 2` Factor in Pointwise Objective `F` (`main.tex:217`) -/

/-- Counterexample for the missing `1 / 2` factor in `F = ‖D - P‖²` (`main.tex:217`) relative to
`main.tex:140, 220, 228, 235`: for `D = 0` and the symmetric hyperbolic matrix
`P = symMat2 1 (-1) 0` (`Pᵀ = P`, `det P = -1²`), `‖D - P‖² = 2` whereas both `objF D P` and
`objFs (symPart D) P + (1 / 4) * (D 0 1 - D 1 0)²` equal `1`. -/
theorem erratum_F_factor_half :
    let D : M2 := 0
    let P : M2 := symMat2 1 (-1) 0
    P.IsSymm ∧ P.det = -(1 : ℝ) ^ 2 ∧
      ‖D - P‖ ^ 2 = 2 ∧
      objF D P = 1 ∧
      objFs (symPart D) P + (1 / 4 : ℝ) * (D 0 1 - D 1 0) ^ 2 = 1 ∧
      ‖D - P‖ ^ 2 ≠ objFs (symPart D) P + (1 / 4 : ℝ) * (D 0 1 - D 1 0) ^ 2 := by
  intro D P
  have hsym : P.IsSymm := symMat2_isSymm 1 (-1) 0
  have hdet : P.det = -(1 : ℝ) ^ 2 := by rw [det_symMat2]; ring
  have hnorm : ‖D - P‖ ^ 2 = 2 := by
    rw [zero_sub, norm_neg, frobenius_norm_sq_fin2]
    simp [P]
    norm_num
  have hF : objF D P = 1 := by
    rw [objF_eq_coord hsym]
    simp [D, P]
    norm_num
  have hFs : objFs (symPart D) P + (1 / 4 : ℝ) * (D 0 1 - D 1 0) ^ 2 = 1 := by
    rw [objFs_eq_coord hsym]
    simp [D, P]
    norm_num
  refine ⟨hsym, hdet, hnorm, hF, hFs, ?_⟩
  rw [hnorm, hFs]
  norm_num

/-! ### 2. Non-Symmetric Vector `d = (d₁₁, d₂₂, d₁₂)ᵀ` (`main.tex:270`) -/

/-- Counterexample for writing `d = (d₁₁, d₂₂, d₁₂)ᵀ` instead of `(d₁₁, d₂₂, dₛ)ᵀ` at
`main.tex:270` (versus `main.tex:252`): for `D = !![0, 2; 0, 0]` and `f = 1` (`d₁₁ = d₂₂ = 0`,
`dₛ = 1 ≠ 2 = d₁₂`), a genuine KKT solution exists (namely `(0, 0, 1, 0)`), and every `IsPKKT`
solution satisfies `lambdaMatrix lam *ᵥ ![p₁₁, p₂₂, p₁₂] ≠ ![D 0 0, D 1 1, D 0 1]`. -/
theorem erratum_d_vector_nonsymmetric :
    let D : M2 := Matrix.of ![![0, 2], ![0, 0]]
    symPart D 0 1 = 1 ∧ D 0 1 = 2 ∧
      (∃ p₁₁ p₂₂ p₁₂ lam : ℝ,
        IsPKKT (symPart D 0 0) (symPart D 1 1) (symPart D 0 1) 1 p₁₁ p₂₂ p₁₂ lam) ∧
      ∀ p₁₁ p₂₂ p₁₂ lam : ℝ,
        IsPKKT (symPart D 0 0) (symPart D 1 1) (symPart D 0 1) 1 p₁₁ p₂₂ p₁₂ lam →
          lambdaMatrix lam *ᵥ ![p₁₁, p₂₂, p₁₂] ≠ ![D 0 0, D 1 1, D 0 1] := by
  intro D
  have hds : symPart D 0 1 = 1 := by
    rw [symPart_apply]
    simp [D]
  have hd12 : D 0 1 = 2 := by simp [D]
  have hd00 : symPart D 0 0 = 0 := by rw [symPart_apply]; simp [D]
  have hd11 : symPart D 1 1 = 0 := by rw [symPart_apply]; simp [D]
  refine ⟨hds, hd12, ⟨0, 0, 1, 0, ?_⟩, ?_⟩
  · rw [isPKKT_iff, hd00, hd11, hds]
    norm_num
  · intro p₁₁ p₂₂ p₁₂ lam hpk heq
    have hlin := ((isPKKT_iff_lambdaMatrix _ _ _ _ _ _ _ _).mp hpk).1
    rw [heq] at hlin
    have h2 := congrFun hlin 2
    simp [D, symPart_apply] at h2

/-! ### 3. Case 1 Non-Uniqueness and False `μ₂ = 0` (`main.tex:317, 323`) -/

/-- Counterexample for `μ₂ = 0` (`main.tex:317`) and the two-solution uniqueness claim
(`main.tex:323`) in Case 1 (`Dₛ = d I`): for `d = 0` and `f = 1`, `P = symMat2 0 0 1` has
`P 0 1 = 1 ≠ 0`, differs from both diagonal roots, yet satisfies `IsPKKT 0 0 0 1 0 0 1 1` and
attains the global minimum `1` of `objFs 0` on `{Q : M2 | Q.IsSymm ∧ Q.det = -(1 : ℝ) ^ 2}`. -/
theorem erratum_case1_non_uniqueness :
    let P : M2 := symMat2 0 0 1
    let S : Set M2 := {Q : M2 | Q.IsSymm ∧ Q.det = -(1 : ℝ) ^ 2}
    P 0 1 ≠ 0 ∧
      P ≠ symMat2 (case1_diagRootPos 0 1) (-case1_diagRootPos 0 1) 0 ∧
      P ≠ symMat2 (case1_diagRootNeg 0 1) (-case1_diagRootNeg 0 1) 0 ∧
      IsPKKT 0 0 0 1 0 0 1 1 ∧
      P ∈ S ∧ IsMinOn (objFs (0 : M2)) S P ∧ objFs (0 : M2) P = 1 := by
  intro P S
  have hzero : symMat2 (0 : ℝ) 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hp01 : P 0 1 ≠ 0 := by simp [P]
  have hnePos : P ≠ symMat2 (case1_diagRootPos 0 1) (-case1_diagRootPos 0 1) 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [P] at h01
  have hneNeg : P ≠ symMat2 (case1_diagRootNeg 0 1) (-case1_diagRootNeg 0 1) 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [P] at h01
  have hpk : IsPKKT 0 0 0 1 0 0 1 1 := by
    rw [isPKKT_iff]
    norm_num
  have hmin : P ∈ S ∧ IsMinOn (objFs (0 : M2)) S P := by
    rw [← hzero]
    exact (case1_isGlobalMin_iff (d := 0) (f := 1) one_ne_zero).mpr ⟨by ring, by ring⟩
  have hval : objFs (0 : M2) P = 1 := by
    rw [← hzero, case1_objFs_eq_of_trace_eq (d := 0) (f := 1) (by ring) (by ring)]
    ring
  exact ⟨hp01, hnePos, hneNeg, hpk, hmin.1, hmin.2, hval⟩

/-! ### 4. Case 2 Double Root and Singular `Λ(-1)` (`main.tex:332, 361`) -/

/-- Counterexample for the three-distinct-roots claim (`main.tex:332`) and invertibility claim for
`Λ(1 ± √|δₛ| / f)` (`main.tex:361`) in Case 2 (`d₁₁ = -d₂₂`): for `d = 2`, `dₛ = 0`, `f = 1`
(with `symMat2 2 (-2) 0 ≠ 0`), `1 - √(d² + dₛ²) / f = -1`, so `lambdaMatrix (-1)` is singular
(`det = 0`, with no right inverse) and `quarticLambdaPoly 2 (-2) 0 1` has only the two distinct
real roots `-1` and `3`. -/
theorem erratum_case2_double_root_and_singular_lambda :
    let Ds : M2 := symMat2 2 (-2) 0
    Ds ≠ 0 ∧
      1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1 = -1 ∧
      1 + Real.sqrt (2 ^ 2 + 0 ^ 2) / 1 = 3 ∧
      (lambdaMatrix (1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1)).det = 0 ∧
      (¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        lambdaMatrix (1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1) * M = 1) ∧
      (∀ lam : ℝ, quarticLambdaPoly 2 (-2) 0 1 lam = 0 ↔ lam = -1 ∨ lam = 3) := by
  intro Ds
  have hDs : Ds ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Ds] at h00
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlamNeg : 1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1 = -1 := by
    rw [hsqrt]
    norm_num
  have hlamPos : 1 + Real.sqrt (2 ^ 2 + 0 ^ 2) / 1 = 3 := by
    rw [hsqrt]
    norm_num
  have hdet0 : (lambdaMatrix (1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1)).det = 0 := by
    rw [hlamNeg, det_lambdaMatrix]
    ring
  have hnoInv : ¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      lambdaMatrix (1 - Real.sqrt (2 ^ 2 + 0 ^ 2) / 1) * M = 1 := by
    rintro ⟨M, hM⟩
    have hd := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at hd
    norm_num at hd
  have hroots : ∀ lam : ℝ, quarticLambdaPoly 2 (-2) 0 1 lam = 0 ↔ lam = -1 ∨ lam = 3 := by
    intro lam
    rw [case2_quartic_roots_iff_of_pos (d := 2) (dₛ := 0) one_pos, hlamPos, hlamNeg]
    constructor
    · rintro (rfl | rfl | rfl) <;> [left; right; left] <;> rfl
    · rintro (rfl | rfl)
      · left; rfl
      · right; left; rfl
  exact ⟨hDs, hlamNeg, hlamPos, hdet0, hnoInv, hroots⟩

end Papers.arxiv_2303_15459

end
