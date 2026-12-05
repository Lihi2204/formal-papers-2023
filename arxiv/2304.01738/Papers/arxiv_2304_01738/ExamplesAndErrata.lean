module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2304_01738.Sl3WeightDiagram
public import Papers.arxiv_2304_01738.UqSl2ClebschGordan
public import Papers.arxiv_2304_01738.UqSl3ClebschGordan
public import Papers.arxiv_2304_01738.UqSl3OrthonormalSymmetry

import Mathlib.Tactic
import Papers.arxiv_2304_01738.UqSl2SpinHalfMinus

/-!
# Appendix B Concrete $U_q(\mathfrak{sl}_3)$ q-CG Evaluations and Printed Formula Counterexamples

This module formalizes the concrete symmetric-representation decompositions and exact
$U_q(\mathfrak{sl}_3)$ quantum Clebsch--Gordan (q-CG) evaluations in Appendix B
(`main.tex`) of Ayaz Ahmed, P. Ramadevi, and Shoaib Akhtar,
*Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$* (`arXiv:2304.01738`), and provides compiling
counterexamples and sharp repairs for printed typos in Eq. (25) and
Eqs. (31)--(32).

## Main declarations

- `Papers.arxiv_2304_01738.appendixB_dim_decompositions`: exact dimension checks for all six
  tensor products tabulated in Appendix B:
  $(1,0) \otimes (1,0)$, $(2,0) \otimes (1,0)$, $(2,0) \otimes (2,0)$,
  $(3,0) \otimes (1,0)$, $(3,0) \otimes (2,0)$, and $(3,0) \otimes (3,0)$ (including the
  $3$-multiplicity center state in $(2,2)$).
- `Papers.arxiv_2304_01738.appendixB_fund_antisym_qcg`: exact evaluation of the two non-vanishing
  $U_q(\mathfrak{sl}_3)$ q-CG coefficients for $\boldsymbol{\mu}_1 \otimes \boldsymbol{\mu}_1 \to
  \boldsymbol{\mu}_2$ at weight
  $\boldsymbol{\mu}_2 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2$:
  $\frac{q^{-1/4}}{\sqrt{[2]}}$ and $-\frac{q^{1/4}}{\sqrt{[2]}}$ (`main.tex`, lines 768--778).
- `Papers.arxiv_2304_01738.appendixB_2x1_inner_shell_nondegenerate`,
  `Papers.arxiv_2304_01738.appendixB_2x1_inner_shell_gramSchmidt_nonvacuous`: non-vacuity,
  explicit linear-independence witness, and Gram--Schmidt orthonormalization (`\label{gmproc}`,
  Eq. (34)) for the multiplicity-$2$ inner shell in $(2,0) \otimes (1,0) \to (1,1)$
  ($l_1 = l_2 = l_3 = 1$), proved uniformly for complex $s$ under `PosQParam s 3` ($q = s^2$,
  covering both real $s > 0, s \neq 1$ and $k$-th roots of unity $s = e^{i\pi/k}$ with $k > 3$,
  `main.tex:157`).
- `Papers.arxiv_2304_01738.unrepairedEq25Sl2QCG`,
  `Papers.arxiv_2304_01738.unrepairedEq25_invalid_at_s_one`,
  `Papers.arxiv_2304_01738.uqSl3HighestWeightQCG`: compiling counterexample demonstrating
  that Eq. (25) with the printed top-right spin $\frac{n_1 + n_2}{2}$
  violates $m \le j$ and evaluates to the wrong triplet symbol for $n_1 = n_2 = s = 1$, whereas
  the repaired spin $\frac{n_1 + n_2}{2} - s$ yields the valid antisymmetric singlet symbol.
- `Papers.arxiv_2304_01738.unrepairedEq29SingleTerm`,
  `Papers.arxiv_2304_01738.unrepairedEq29_omitted_sum_mismatch`: compiling counterexample
  proved uniformly under `PosQParam s 3` showing that a fixed constituent weight pair in
  $(2, 0) \otimes (1, 0) \to (1, 1)$ receives non-zero contributions from both $(k_1, k_2) =
  (0, 1)$ and $(1, 0)$, so the omitted $\sum_{k_1 + k_2 = s}$ in Eqs. (31)--(32) misses the true
  q-CG coefficient `uqSl3BlackQCG`.

## Source correspondence

- `main.tex`:
  - Eq. (25) (`\label{su2q1cg}`, line 450): `unrepairedEq25Sl2QCG`,
    `unrepairedEq25_invalid_at_s_one`, `uqSl3HighestWeightQCG`
  - Eqs. (31)--(32) (`\label{qcg}`, lines 496--500): `unrepairedEq29SingleTerm`,
    `unrepairedEq29_omitted_sum_mismatch`, `uqSl3BlackQCG`
  - Eq. (34) (`\label{gmproc}`, line 514) & Appendix B (lines 742--958):
    `appendixB_dim_decompositions`, `appendixB_fund_antisym_qcg`,
    `appendixB_2x1_inner_shell_nondegenerate`, `appendixB_2x1_inner_shell_gramSchmidt_nonvacuous`

## Formalization notes

- **Eq. (25) (`\label{su2q1cg}`, line 450)**: In `main.tex`, the
  top-right spin of the $U_q(\mathfrak{sl}_2)$ $3j$-symbol for the highest-weight state of
  $\boldsymbol{\Lambda}^{(s)} = (n_1 + n_2 - 2s)\boldsymbol{\mu}_1 + s\boldsymbol{\mu}_2$ is
  printed as $\frac{n_1 + n_2}{2}$ rather than $\frac{n_1 + n_2}{2} - s$. For every $s \ge 1$,
  the bottom-right projection is $m = \frac{n_1 + n_2}{2} - s < \frac{n_1 + n_2}{2} = j$, which
  is not a highest-weight state ($m < j$) and yields the symmetric triplet rather than the
  antisymmetric singlet when $n_1 = n_2 = s = 1$.
- **Eqs. (28), (30), (31)--(32) (`\label{uncoup}`, lines
  470--500)**: In addition to index typos in the lowering equations (`l_2` attached to
  `\Delta E^-_{\alpha_1}`, `\omega_2 = \lambda_1 - k_2\alpha_1`, `\omega_2 - x_2\alpha_1`, and
  `F_{\alpha_1, l_0}`), Eqs. (31)--(32) read off a single summand for fixed `(k_1, k_2)` rather
  than summing over all intermediate pairs `(k_1, k_2)` with `k_1 + k_2 = s` reaching the same
  constituent weights.
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Appendix B: Tensor-product decompositions and multiplicity checks -/

/-- Exact dimension decompositions for all six symmetric tensor products tabulated in Appendix B
(`\label{Appendix B:qcg data}`, lines 742--958), together with the $3$-multiplicity center state
in $(2, 2) \subset (3, 0) \otimes (3, 0)$. -/
theorem appendixB_dim_decompositions :
    -- (1,0) ⊗ (1,0) = (2,0) ⊕ (0,1): 3 × 3 = 6 + 3
    (sl3IrrepDim 1 0 * sl3IrrepDim 1 0 = 9 ∧
      sl3IrrepDim 2 0 + sl3IrrepDim 0 1 = 9) ∧
    -- (2,0) ⊗ (1,0) = (3,0) ⊕ (1,1): 6 × 3 = 10 + 8
    (sl3IrrepDim 2 0 * sl3IrrepDim 1 0 = 18 ∧
      sl3IrrepDim 3 0 + sl3IrrepDim 1 1 = 18) ∧
    -- (2,0) ⊗ (2,0) = (4,0) ⊕ (2,1) ⊕ (0,2): 6 × 6 = 15 + 15 + 6
    (sl3IrrepDim 2 0 * sl3IrrepDim 2 0 = 36 ∧
      sl3IrrepDim 4 0 + sl3IrrepDim 2 1 + sl3IrrepDim 0 2 = 36) ∧
    -- (3,0) ⊗ (1,0) = (4,0) ⊕ (2,1): 10 × 3 = 15 + 15
    (sl3IrrepDim 3 0 * sl3IrrepDim 1 0 = 30 ∧
      sl3IrrepDim 4 0 + sl3IrrepDim 2 1 = 30) ∧
    -- (3,0) ⊗ (2,0) = (5,0) ⊕ (3,1) ⊕ (1,2): 10 × 6 = 21 + 24 + 15
    (sl3IrrepDim 3 0 * sl3IrrepDim 2 0 = 60 ∧
      sl3IrrepDim 5 0 + sl3IrrepDim 3 1 + sl3IrrepDim 1 2 = 60) ∧
    -- (3,0) ⊗ (3,0) = (6,0) ⊕ (4,1) ⊕ (2,2) ⊕ (0,3): 10 × 10 = 28 + 35 + 27 + 10
    (sl3IrrepDim 3 0 * sl3IrrepDim 3 0 = 100 ∧
      sl3IrrepDim 6 0 + sl3IrrepDim 4 1 + sl3IrrepDim 2 2 + sl3IrrepDim 0 3 = 100) ∧
    -- 3-multiplicity center weight (0,0) = Λ^(2) - 2α_1 - 2α_2 in (2,2)
    weightMultiplicity 2 2 2 2 = 3 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  rw [weightMultiplicity_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (by rw [IsValidWeight_iff]; decide) h]
  decide

/-! ### Appendix B: Exact evaluation for
$\boldsymbol{\mu}_1 \otimes \boldsymbol{\mu}_1 \to \boldsymbol{\mu}_2$ -/

private lemma cpow_half_sq_ex (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ 2 = q := by
  have h := Complex.cpow_nat_inv_pow q (show 2 ≠ 0 by decide)
  norm_num at h
  exact h

/-- **Appendix B exact q-CG evaluation** (`main.tex`, lines 768--778):
for $\boldsymbol{\mu}_1 \otimes \boldsymbol{\mu}_1 \to \boldsymbol{\mu}_2$ ($n_1 = n_2 = s = 1$)
at weight $\boldsymbol{\mu}_2 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2 =
\boldsymbol{\mu}_2 - \boldsymbol{\alpha}_3$ ($l_3 = 1$), the two non-vanishing
$U_q(\mathfrak{sl}_3)$ q-CG coefficients are
$$\begin{bmatrix} \boldsymbol{\mu}_1 & \boldsymbol{\mu}_1 & \boldsymbol{\mu}_2 \\
  \boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 &
  \boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2 &
  \boldsymbol{\mu}_2 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2
  \end{bmatrix}_{U_q(\mathfrak{sl}_3)} = \frac{q^{-1/4}}{\sqrt{[2]}}, \qquad
  \begin{bmatrix} \boldsymbol{\mu}_1 & \boldsymbol{\mu}_1 & \boldsymbol{\mu}_2 \\
  \boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2 &
  \boldsymbol{\mu}_1 - \boldsymbol{\alpha}_1 &
  \boldsymbol{\mu}_2 - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2
  \end{bmatrix}_{U_q(\mathfrak{sl}_3)} = -\frac{q^{1/4}}{\sqrt{[2]}}.$$ -/
theorem appendixB_fund_antisym_qcg {q : ℂ}
    (hs_diff : q ^ (1 / 2 : ℂ) - (q ^ (1 / 2 : ℂ))⁻¹ ≠ 0)
    (hq2 : qNumber (q ^ (1 / 2 : ℂ)) 2 ≠ 0) :
    let s := q ^ (1 / 2 : ℂ)
    uqSl3Alpha3QCG q s 1 1 1 1 1 0 1 1 = q ^ (-1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ ∧
    uqSl3Alpha3QCG q s 1 1 1 1 1 1 1 0 = -q ^ (1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by
  intro s
  have hq2' : qNumber s 2 ≠ 0 := hq2
  have hv0_1 : IsValidSl2QCGArgs 1 1 0 1 (-1) 0 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hv0_2 : IsValidSl2QCGArgs 1 1 0 (-1) 1 0 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hs_diff, one_mul]
    congr 1
  have hrad0 : qNumber s 1 * qFactorial s 1 * qFactorial s 1 /
      (qFactorial s 2 * qFactorial s 1) = (qNumber s 2)⁻¹ := by
    rw [qFactorial_one hs_diff, qNumber_one hs_diff, hfac2]
    field_simp [hq2']
  have hhw0 : uqSl3HighestWeightQCG q s 1 1 1 0 1 =
      q ^ (1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by
    rw [uqSl3HighestWeightQCG_def, uqSl2QCG_def]
    simp only [↓reduceIte]
    rw [uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
    dsimp only
    norm_num
    simp only [hv0_1, ↓reduceIte]
    rw [hrad0, qFactorial_one hs_diff]
    ring
  have hhw1 : uqSl3HighestWeightQCG q s 1 1 1 1 0 =
      -q ^ (-1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by
    rw [uqSl3HighestWeightQCG_def, uqSl2QCG_def]
    simp only [↓reduceIte]
    rw [uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
    dsimp only
    norm_num
    simp only [hv0_2, ↓reduceIte]
    rw [qFactorial_one hs_diff, qNumber_one hs_diff, hfac2]
    have hsimp : (1 * 1 * 1 / (qNumber s 2 * 1) : ℂ) = (qNumber s 2)⁻¹ := by
      field_simp [hq2']
    rw [hsimp]
    ring
  have hcoup_a3 : sl3CoupledLoweringFactor s 0 1 0 0 2 1 = 1 := by
    rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs_diff]
    simp
  have hcop_1_01 : sl3CoproductLoweringFactor q s 1 0 1 0 1 0 0 0 2 0 1 = 1 := by
    simp only [sl3CoproductLoweringFactor_def, sl3SubalgebraTwoJM_def]
    norm_num
    rw [qFactorial_one hs_diff]
    simp
  have hcop_0_10 : sl3CoproductLoweringFactor q s 1 0 0 0 1 0 1 0 2 1 0 = 1 := by
    simp only [sl3CoproductLoweringFactor_def, sl3SubalgebraTwoJM_def]
    norm_num
    rw [qFactorial_one hs_diff]
    simp
  refine ⟨?_, ?_⟩
  · rw [uqSl3Alpha3QCG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      Finset.sum_eq_single 1]
    · simp only [Nat.sub_self, Nat.cast_one, Nat.cast_zero, and_self, ↓reduceIte,
        hhw1, hcoup_a3, hcop_1_01, div_one, mul_one]
      ring
    · intro b _ hbne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hbne
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.min_self 1 ▸ le_rfl⟩) hnot
  · rw [uqSl3Alpha3QCG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, Nat.cast_zero, Nat.cast_one, and_self, ↓reduceIte,
        hhw0, hcoup_a3, hcop_0_10, div_one, mul_one]
      ring
    · intro b _ hbne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hbne
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩) hnot

/-! ### Appendix B: Non-vacuity of inner-shell multiplicity in $(2,0) \otimes (1,0) \to (1,1)$ -/

/-- Non-vacuity and weight-conservation witness for the multiplicity-$2$ inner weight
$\boldsymbol{\Lambda}^{(1)} - \boldsymbol{\alpha}_1 - \boldsymbol{\alpha}_2 = (0, 0)$ in
$(2, 0) \otimes (1, 0) \to (1, 1)$ ($n_1 = 2, n_2 = 1, s = 1, l_1 = l_2 = l_3 = 1$, Appendix B,
lines 800--820): both the $(E^-_{\boldsymbol{\alpha}_2})(E^-_{\boldsymbol{\alpha}_1})$ path
(`2x1_1,1_red.pdf`) and the $(E^-_{\boldsymbol{\alpha}_3})$ path (`2x1_1,1_black.pdf`) land on
the same valid weight $(0, 0)$ of multiplicity $2$ and produce non-vanishing coupled lowering
factors. -/
theorem appendixB_2x1_inner_shell_nondegenerate {s : ℂ} (hs : s - s⁻¹ ≠ 0) :
    IsValidWeight 1 1 1 1 ∧
    weightMultiplicity 1 1 1 1 = 2 ∧
    weightVec 1 1 1 1 = (0, 0) ∧
    sl3CoupledLoweringFactor s 1 1 0 0 0 1 = 1 ∧
    sl3CoupledLoweringFactor s 1 1 1 0 1 1 = Complex.sqrt (qNumber s 2) ∧
    sl3CoupledLoweringFactor s 1 1 0 0 2 1 = Complex.sqrt (qNumber s 2) := by
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hs, one_mul]
    congr 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsValidWeight_iff]; decide
  · rw [weightMultiplicity_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by rw [IsValidWeight_iff]; decide) h]
    decide
  · rw [weightVec_def]; norm_num
  · rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs]
    simp
  · rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs, hfac2]
    simp
  · rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only
    norm_num
    rw [qFactorial_one hs, hfac2]
    simp

private lemma stateInnerProd_re_pos_of_apply_ne_zero {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (i₀ : ι) (hi₀ : w i₀ ≠ 0) :
    0 < (stateInnerProd w w).re := by
  have hre : (stateInnerProd w w).re = ∑ i : ι, ‖w i‖ ^ 2 := by
    rw [stateInnerProd_def]
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hre]
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ i₀))

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h ↦ hz h.1

private lemma complex_sqrt_of_real_pos_ne_zero {x : ℝ} (hx : 0 < x) :
    Complex.sqrt (x : ℂ) ≠ 0 := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx.le)]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'

private lemma sqrt_qNum2_div_qNum3_ex {s : ℂ} (hs : PosQParam s 3) :
    Complex.sqrt (qNumber s 2 / qNumber s 3) =
      Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 1 / qNumber s 3) := by
  have hq2 := hs.qNumber_re_pos (by decide) (by decide : 2 ≤ 3)
  have hq3 := hs.qNumber_re_pos (by decide) (by decide : 3 ≤ 3)
  have hq1_one : qNumber s 1 = 1 := qNumber_one hs.sub_inv_ne_zero
  set r2 := (qNumber s (2 : ℤ)).re
  set r3 := (qNumber s (3 : ℤ)).re
  have hr2_nn : 0 ≤ r2 := hq2.le
  have h2_eq : qNumber s 2 = (r2 : ℂ) := hs.qNumber_eq_re (by decide : 2 ≤ 3)
  have h3_eq : qNumber s 3 = (r3 : ℂ) := hs.qNumber_eq_re (by decide : 3 ≤ 3)
  rw [hq1_one, h2_eq, h3_eq, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div,
    Complex.sqrt_of_nonneg (by exact_mod_cast (div_pos hq2 hq3).le),
    Complex.sqrt_of_nonneg (by exact_mod_cast hq2.le),
    Complex.sqrt_of_nonneg (by exact_mod_cast (div_pos zero_lt_one hq3).le),
    ← Complex.ofReal_mul]
  congr 1
  simp only [Complex.ofReal_re]
  rw [div_eq_mul_one_div, Real.sqrt_mul hr2_nn]

private lemma uqSl3BlackQCG_2x1_terms {s : ℂ} (hs : PosQParam s 3) :
    let q : ℂ := s ^ 2
    (-1 : ℂ) ^ 1 * (uqSl3HighestWeightQCG q s 2 1 1 0 1 *
      (sl3CoproductLoweringFactor q s 2 0 0 0 1 0 1 0 0 1 0 /
        sl3CoupledLoweringFactor s 1 1 0 0 0 1) *
      (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 1 0 1 1 0 /
        sl3CoupledLoweringFactor s 1 1 1 0 1 1)) =
      -(q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3)) ∧
    (-1 : ℂ) ^ 1 * (uqSl3HighestWeightQCG q s 2 1 1 1 0 *
      (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 0 0 0 0 1 /
        sl3CoupledLoweringFactor s 1 1 0 0 0 1) *
      (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 1 0 1 1 0 /
        sl3CoupledLoweringFactor s 1 1 1 0 1 1)) =
      q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) ∧
    uqSl3BlackQCG q s 2 1 1 1 1 1 1 1 0 =
      -q ^ (3 / 4 : ℂ) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) := by
  intro q
  have hq : q ≠ 0 := pow_ne_zero 2 hs.ne_zero
  have hd : s - s⁻¹ ≠ 0 := hs.sub_inv_ne_zero
  have hq2_pos : 0 < (qNumber s 2).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 2 ≤ 3)
  have hq2_eq : qNumber s 2 = ((qNumber s 2).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 2 ≤ 3)
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hd, one_mul]; congr 1
  have hsqrt2 : Complex.sqrt (qNumber s 2) ≠ 0 := by
    rw [hq2_eq]
    exact complex_sqrt_of_real_pos_ne_zero hq2_pos
  have hsqrt2_sq : Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 2) = qNumber s 2 := by
    conv_lhs =>
      rw [hq2_eq, Complex.sqrt_of_nonneg (by exact_mod_cast hq2_pos.le),
        Complex.ofReal_re, ← Complex.ofReal_mul, Real.mul_self_sqrt hq2_pos.le]
    exact hq2_eq.symm
  have hqcg1 : uqSl3HighestWeightQCG q s 2 1 1 0 1 =
      q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) := by
    rw [uqSl3HighestWeightQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    simpa [q] using uqSl2QCG_spin_half_minus_down 2 0 hs (by decide)
  have hqcg2 : uqSl3HighestWeightQCG q s 2 1 1 1 0 =
      -q ^ (-(2⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) := by
    rw [uqSl3HighestWeightQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hraw := uqSl2QCG_spin_half_minus_up 2 1 hs (by decide) (by decide)
    dsimp only at hraw; norm_num at hraw; simpa [q] using hraw
  have hcoup1 : sl3CoupledLoweringFactor s 1 1 0 0 0 1 = 1 := by
    rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only; norm_num; rw [qFactorial_one hd]; simp
  have hcoup2 : sl3CoupledLoweringFactor s 1 1 1 0 1 1 = Complex.sqrt (qNumber s 2) := by
    rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
    dsimp only; norm_num; rw [qFactorial_one hd, hfac2]; simp
  have hcop1_0 : sl3CoproductLoweringFactor q s 2 0 0 0 1 0 1 0 0 1 0 =
      q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 2) := by
    rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
    norm_num; rw [qFactorial_one hd, hfac2]; simp [one_div]
  have hcop1_1 : sl3CoproductLoweringFactor q s 2 0 1 0 1 0 0 0 0 0 1 = 1 := by
    rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
    norm_num; rw [qFactorial_one hd]; simp
  have hcop2_u : sl3CoproductLoweringFactor q s 2 0 1 0 1 0 1 0 1 1 0 = q ^ (4⁻¹ : ℂ) := by
    rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
    norm_num; rw [qFactorial_one hd]; simp [one_div]
  have hq_cancel : q ^ (4⁻¹ : ℂ) * q ^ (-(4⁻¹ : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hq]; norm_num
  have hq_m14 : q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ) = q ^ (-(4⁻¹ : ℂ)) := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; norm_num
  have ht0 :
      (-1 : ℂ) ^ 1 * (uqSl3HighestWeightQCG q s 2 1 1 0 1 *
        (sl3CoproductLoweringFactor q s 2 0 0 0 1 0 1 0 0 1 0 /
          sl3CoupledLoweringFactor s 1 1 0 0 0 1) *
        (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 1 0 1 1 0 /
          sl3CoupledLoweringFactor s 1 1 1 0 1 1)) =
        -(q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3)) := by
    rw [hqcg1, hcoup1, hcoup2, hcop1_0, hcop2_u]
    calc (-1 : ℂ) ^ 1 * (q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) *
            ((q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 2)) / 1) *
            (q ^ (4⁻¹ : ℂ) / Complex.sqrt (qNumber s 2)))
        = -((q ^ (4⁻¹ : ℂ) * q ^ (-(4⁻¹ : ℂ))) * q ^ (4⁻¹ : ℂ) *
            (Complex.sqrt (qNumber s 2) / Complex.sqrt (qNumber s 2)) *
            Complex.sqrt (qNumber s 2 / qNumber s 3)) := by ring
      _ = -(q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3)) := by
          rw [hq_cancel, div_self hsqrt2, one_mul, mul_one]
  have ht1 :
      (-1 : ℂ) ^ 1 * (uqSl3HighestWeightQCG q s 2 1 1 1 0 *
        (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 0 0 0 0 1 /
          sl3CoupledLoweringFactor s 1 1 0 0 0 1) *
        (sl3CoproductLoweringFactor q s 2 0 1 0 1 0 1 0 1 1 0 /
          sl3CoupledLoweringFactor s 1 1 1 0 1 1)) =
        q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2) := by
    rw [hqcg2, hcoup1, hcoup2, hcop1_1, hcop2_u]
    calc (-1 : ℂ) ^ 1 * ((-q ^ (-(2⁻¹ : ℂ)) *
            Complex.sqrt (qNumber s 1 / qNumber s 3)) *
            (1 / 1) * (q ^ (4⁻¹ : ℂ) / Complex.sqrt (qNumber s 2)))
        = (q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ)) *
            Complex.sqrt (qNumber s 1 / qNumber s 3) /
            Complex.sqrt (qNumber s 2) := by ring
      _ = q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
            Complex.sqrt (qNumber s 2) := by rw [hq_m14]
  refine ⟨ht0, ht1, ?_⟩
  have hIcc : Finset.Icc 0 (min 2 1) = {0, 1} := by decide
  rw [uqSl3BlackQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
    hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
    ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  norm_num only
  have ht0' := ht0
  have ht1' := ht1
  rw [show (-1 : ℂ) ^ 1 = -1 by norm_num] at ht0' ht1'
  rw [mul_add, ht0', ht1']
  have hq2_split : qNumber s 2 = q ^ (2⁻¹ : ℂ) + q ^ (-(2⁻¹ : ℂ)) := by
    have hs_eq : s = q ^ (2⁻¹ : ℂ) := by
      simpa [q] using (hs.sq_cpow_div_two 1).symm
    rw [qNumber_two hd, hs_eq, ← Complex.cpow_neg]
  have hq_lin : -(qNumber s 2 * q ^ (4⁻¹ : ℂ)) + q ^ (-(4⁻¹ : ℂ)) = -q ^ (3 / 4 : ℂ) := by
    rw [hq2_split, add_mul, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    have h1 : (2⁻¹ : ℂ) + 4⁻¹ = (3 / 4 : ℂ) := by norm_num
    have h2 : -(2⁻¹ : ℂ) + 4⁻¹ = -(4⁻¹ : ℂ) := by norm_num
    rw [h1, h2]; ring
  rw [sqrt_qNum2_div_qNum3_ex hs]
  calc -(q ^ (4⁻¹ : ℂ) * (Complex.sqrt (qNumber s 2) *
          Complex.sqrt (qNumber s 1 / qNumber s 3))) +
        q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2)
      = (-((Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 2)) *
            q ^ (4⁻¹ : ℂ)) + q ^ (-(4⁻¹ : ℂ))) *
          Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2) := by field_simp [hsqrt2]
    _ = (-(qNumber s 2 * q ^ (4⁻¹ : ℂ)) + q ^ (-(4⁻¹ : ℂ))) *
          Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2) := by rw [hsqrt2_sq]
    _ = -q ^ (3 / 4 : ℂ) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2) := by rw [hq_lin]

/-- Joint non-vacuity witness for Gram--Schmidt inner-shell orthonormalization (`Eq. (34)`) in
$(2, 0) \otimes (1, 0) \to (1, 1)$ ($n_1 = 2, n_2 = 1, s = 1, l = 1$) under
`PosQParam s 3` ($q = s^2$, covering both real $s > 0, s \neq 1$ and $k$-th roots of unity
$s = e^{i\pi/k}$ with $k > 3$, `main.tex:157`): the $\boldsymbol{\alpha}_3$-lowered state
$u = \text{uqSl3Alpha3InnerVec}$ (`2x1_1,1_black.pdf`) satisfies $\langle u, u \rangle \neq 0$
(via $(1, 1, 1, 0)$) while the $(E^-_{\boldsymbol{\alpha}_2})(E^-_{\boldsymbol{\alpha}_1})$
state $v = \text{uqSl3BlackInnerVec}$ (`2x1_1,1_red.pdf`) is linearly independent of $u$, giving
$\mathrm{Re}\langle v_\perp, v_\perp \rangle > 0$, discharging both hypotheses of
`uqSl3InnerShellOrthoQCG_ortho_and_norm`, and yielding $\langle u, e_2 \rangle = 0$ and
$\langle e_2, e_2 \rangle = 1$ (`2x1_1,1_red_ON.pdf`). -/
theorem appendixB_2x1_inner_shell_gramSchmidt_nonvacuous {s : ℂ} (hs : PosQParam s 3) :
    let q : ℂ := s ^ 2
    let u := uqSl3Alpha3InnerVec q s 2 1 1 1
    let v := uqSl3BlackInnerVec q s 2 1 1 1
    let e2 : InnerShellBasisIdx 2 1 → ℂ := fun idx ↦
      uqSl3InnerShellOrthoQCG q s 2 1 1 1 idx.1.1 idx.2.1.1 idx.2.2.1.1 idx.2.2.2.1
    stateInnerProd u u ≠ 0 ∧
    0 < (stateInnerProd (gramSchmidtOrthoVec u v) (gramSchmidtOrthoVec u v)).re ∧
    stateInnerProd u e2 = 0 ∧
    stateInnerProd e2 e2 = 1 := by
  intro q u v e2
  have hs0 : s ≠ 0 := hs.ne_zero
  have hq : q ≠ 0 := pow_ne_zero 2 hs0
  have hd : s - s⁻¹ ≠ 0 := hs.sub_inv_ne_zero
  have hq1_pos : 0 < (qNumber s 1).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 1 ≤ 3)
  have hq2_pos : 0 < (qNumber s 2).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 2 ≤ 3)
  have hq3_pos : 0 < (qNumber s 3).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 3 ≤ 3)
  have hq1_eq : qNumber s 1 = ((qNumber s 1).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 1 ≤ 3)
  have hq2_eq : qNumber s 2 = ((qNumber s 2).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 2 ≤ 3)
  have hq3_eq : qNumber s 3 = ((qNumber s 3).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 3 ≤ 3)
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hd, one_mul]; congr 1
  have hsqrt2 : Complex.sqrt (qNumber s 2) ≠ 0 := by
    rw [hq2_eq]; exact complex_sqrt_of_real_pos_ne_zero hq2_pos
  have hIcc : Finset.Icc 0 (min 2 1) = {0, 1} := by decide
  let idx_u : InnerShellBasisIdx 2 1 :=
    (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  let idx_v : InnerShellBasisIdx 2 1 :=
    (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  have hu_at_u : u idx_u = -q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) := by
    dsimp only [u, idx_u]
    rw [uqSl3Alpha3InnerVec_def, uqSl3Alpha3QCG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), add_zero,
      uqSl3HighestWeightQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hqcg1 : uqSl2QCG q s 2 1 1 2 (-1) 1 =
        q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) := by
      simpa [q] using uqSl2QCG_spin_half_minus_down 2 0 hs (by decide)
    have hcoup : sl3CoupledLoweringFactor s 1 1 0 0 2 1 = Complex.sqrt (qNumber s 2) := by
      rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
      dsimp only; norm_num; rw [qFactorial_one hd, hfac2]; simp
    have hcop : sl3CoproductLoweringFactor q s 2 0 0 0 1 0 1 0 2 1 0 =
        Complex.sqrt (qNumber s 2) := by
      rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
      norm_num; rw [qFactorial_one hd, hfac2]; simp
    push_cast; rw [hqcg1, hcoup, hcop]
    calc _ = -q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) *
            (Complex.sqrt (qNumber s 2) / Complex.sqrt (qNumber s 2)) := by ring
      _ = -q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3) := by
          rw [div_self hsqrt2, mul_one]
  have hu_idx : u idx_u ≠ 0 := by
    rw [hu_at_u, neg_mul, neg_ne_zero]
    conv_lhs => enter [2, 1]; rw [hq2_eq, hq3_eq, ← Complex.ofReal_div]
    exact mul_ne_zero (cpow_ne_zero_of_ne_zero hq _)
      (complex_sqrt_of_real_pos_ne_zero (div_pos hq2_pos hq3_pos))
  have hu_pos : 0 < (stateInnerProd u u).re :=
    stateInnerProd_re_pos_of_apply_ne_zero u idx_u hu_idx
  have hu_ne : stateInnerProd u u ≠ 0 := fun h ↦ by simp [h] at hu_pos
  have hu_at_v : u idx_v =
      q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) := by
    dsimp only [u, idx_v]
    rw [uqSl3Alpha3InnerVec_def, uqSl3Alpha3QCG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h, zero_add,
      uqSl3HighestWeightQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hqcg2 : uqSl2QCG q s 2 1 1 0 1 1 =
        -q ^ (-(2⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) := by
      have hraw := uqSl2QCG_spin_half_minus_up 2 1 hs (by decide) (by decide)
      dsimp only at hraw; norm_num at hraw; simpa [q] using hraw
    have hcoup : sl3CoupledLoweringFactor s 1 1 0 0 2 1 = Complex.sqrt (qNumber s 2) := by
      rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
      dsimp only; norm_num; rw [qFactorial_one hd, hfac2]; simp
    have hcop : sl3CoproductLoweringFactor q s 2 0 1 0 1 0 0 0 2 1 0 = q ^ (4⁻¹ : ℂ) := by
      rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
      norm_num; rw [qFactorial_one hd]; simp [one_div]
    push_cast; rw [hqcg2, hcoup, hcop]
    have hpow : q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ) = q ^ (-(4⁻¹ : ℂ)) := by
      rw [← Complex.cpow_add _ _ hq]; congr 1; norm_num
    calc _ = (q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ)) *
            Complex.sqrt (qNumber s 1 / qNumber s 3) / Complex.sqrt (qNumber s 2) := by ring
      _ = q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
            Complex.sqrt (qNumber s 2) := by rw [hpow]
  have hu_v_ne : u idx_v ≠ 0 := by
    rw [hu_at_v]
    have h13_ne : Complex.sqrt (qNumber s 1 / qNumber s 3) ≠ 0 := by
      rw [hq1_eq, hq3_eq, ← Complex.ofReal_div]
      exact complex_sqrt_of_real_pos_ne_zero (div_pos hq1_pos hq3_pos)
    exact div_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero hq _) h13_ne) hsqrt2
  have hsqrt2_sq : Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 2) = qNumber s 2 := by
    conv_lhs =>
      rw [hq2_eq, Complex.sqrt_of_nonneg (by exact_mod_cast hq2_pos.le),
        Complex.ofReal_re, ← Complex.ofReal_mul, Real.mul_self_sqrt hq2_pos.le]
    exact hq2_eq.symm
  have hv_at_v : v idx_v = qNumber s 2 * u idx_v := by
    have hu_v_pair : u (2, 1, 0, 0) =
        q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
          Complex.sqrt (qNumber s 2) := hu_at_v
    dsimp only [v, idx_v]
    rw [uqSl3BlackInnerVec_def, uqSl3BlackQCG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h, zero_add,
      uqSl3HighestWeightQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    have hqcg2 : uqSl2QCG q s 2 1 1 0 1 1 =
        -q ^ (-(2⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) := by
      have hraw := uqSl2QCG_spin_half_minus_up 2 1 hs (by decide) (by decide)
      dsimp only at hraw; norm_num at hraw; simpa [q] using hraw
    have hcoup1 : sl3CoupledLoweringFactor s 1 1 0 0 0 1 = 1 := by
      rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
      dsimp only; norm_num; rw [qFactorial_one hd]; simp
    have hcoup2 : sl3CoupledLoweringFactor s 1 1 1 0 1 1 = Complex.sqrt (qNumber s 2) := by
      rw [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
      dsimp only; norm_num; rw [qFactorial_one hd, hfac2]; simp
    have hcop1 : sl3CoproductLoweringFactor q s 2 0 1 0 1 0 0 0 0 1 0 =
        q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2) := by
      rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
      norm_num; rw [qFactorial_one hd, hfac2]; simp
    have hcop2 : sl3CoproductLoweringFactor q s 2 0 2 0 1 0 0 0 1 1 0 =
        Complex.sqrt (qNumber s 2) := by
      rw [sl3CoproductLoweringFactor_def]; simp only [sl3SubalgebraTwoJM_def]
      norm_num; rw [qFactorial_one hd, hfac2]; simp
    push_cast; rw [hqcg2, hcoup1, hcoup2, hcop1, hcop2, hu_v_pair]
    have hpow : q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ) = q ^ (-(4⁻¹ : ℂ)) := by
      rw [← Complex.cpow_add _ _ hq]; congr 1; norm_num
    calc _ = (Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 2)) *
            ((q ^ (-(2⁻¹ : ℂ)) * q ^ (4⁻¹ : ℂ)) *
              Complex.sqrt (qNumber s 1 / qNumber s 3) /
              Complex.sqrt (qNumber s 2)) := by field_simp [hsqrt2]
      _ = qNumber s 2 *
            (q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
              Complex.sqrt (qNumber s 2)) := by rw [hsqrt2_sq, hpow]
  have hv_at_u : v idx_u =
      -q ^ (3 / 4 : ℂ) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) := by
    dsimp only [v, idx_u]
    rw [uqSl3BlackInnerVec_def]
    exact (uqSl3BlackQCG_2x1_terms hs).2.2
  have hvPerp_ne : gramSchmidtOrthoVec u v ≠ 0 := by
    intro h0
    have hv0 : gramSchmidtOrthoVec u v idx_v = 0 := congr_fun h0 idx_v
    have hu0 : gramSchmidtOrthoVec u v idx_u = 0 := congr_fun h0 idx_u
    rw [gramSchmidtOrthoVec_def] at hv0 hu0
    rw [hv_at_v, sub_eq_zero] at hv0
    have hc : stateInnerProd u v / stateInnerProd u u = qNumber s 2 :=
      mul_right_cancel₀ hu_v_ne hv0.symm
    rw [hc, hv_at_u, hu_at_u, sqrt_qNum2_div_qNum3_ex hs] at hu0
    have hq2_eq_s : qNumber s 2 = s + s⁻¹ := qNumber_two hd
    have hsqrt13_ne : Complex.sqrt (qNumber s 1 / qNumber s 3) ≠ 0 := by
      rw [hq1_eq, hq3_eq, ← Complex.ofReal_div]
      exact complex_sqrt_of_real_pos_ne_zero (div_pos hq1_pos hq3_pos)
    have hnum_zero :
        (-q ^ (3 / 4 : ℂ) + qNumber s 2 ^ 2 * q ^ (4⁻¹ : ℂ)) *
          Complex.sqrt (qNumber s 1 / qNumber s 3) / Complex.sqrt (qNumber s 2) = 0 := by
      have hmid :
          -q ^ (3 / 4 : ℂ) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
              Complex.sqrt (qNumber s 2) -
            qNumber s 2 *
              (-q ^ (4⁻¹ : ℂ) *
                (Complex.sqrt (qNumber s 2) * Complex.sqrt (qNumber s 1 / qNumber s 3))) =
          (-q ^ (3 / 4 : ℂ) +
              (qNumber s 2 * (Complex.sqrt (qNumber s 2) *
                Complex.sqrt (qNumber s 2))) * q ^ (4⁻¹ : ℂ)) *
              Complex.sqrt (qNumber s 1 / qNumber s 3) /
              Complex.sqrt (qNumber s 2) := by
        field_simp [hsqrt2]; ring
      rw [hsqrt2_sq, ← sq] at hmid
      exact hmid.symm.trans hu0
    have hcoeff_zero : -q ^ (3 / 4 : ℂ) + qNumber s 2 ^ 2 * q ^ (4⁻¹ : ℂ) = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hnum_zero).resolve_right hsqrt2)).resolve_right
        hsqrt13_ne
    have hq_q1 : q ^ (4⁻¹ : ℂ) = s ^ (2⁻¹ : ℂ) := by
      simpa [q] using hs.sq_cpow_div_four 1
    have hq_q3 : q ^ (3 / 4 : ℂ) = s * s ^ (2⁻¹ : ℂ) := by
      dsimp only [q]
      rw [hs.sq_cpow, show (2 : ℂ) * (3 / 4 : ℂ) = 1 + 2⁻¹ by norm_num,
        Complex.cpow_add _ _ hs0, Complex.cpow_one]
    rw [hq_q1, hq_q3] at hcoeff_zero
    have hfactor_zero : (-s + qNumber s 2 ^ 2) * s ^ (2⁻¹ : ℂ) = 0 := by
      linear_combination hcoeff_zero
    have hquad_zero : -s + qNumber s 2 ^ 2 = 0 :=
      (mul_eq_zero.mp hfactor_zero).resolve_right (cpow_ne_zero_of_ne_zero hs0 _)
    have hs_real_eq : s = (((qNumber s 2).re ^ 2 : ℝ) : ℂ) := by
      have hs_sq : s = qNumber s 2 ^ 2 := by linear_combination -hquad_zero
      conv_lhs => rw [hs_sq, hq2_eq, ← Complex.ofReal_pow]
    set r : ℝ := (qNumber s 2).re ^ 2
    have hr_pos : 0 < r := sq_pos_of_pos hq2_pos
    have hq2_r : qNumber s 2 = ((r + r⁻¹ : ℝ) : ℂ) := by
      rw [hq2_eq_s, hs_real_eq, ← Complex.ofReal_inv, ← Complex.ofReal_add]
    have hquad_r : -(r : ℂ) + ((r + r⁻¹ : ℝ) : ℂ) ^ 2 = 0 := by
      rw [← hs_real_eq, ← hq2_r]
      exact hquad_zero
    have hreal_zero : -r + (r + r⁻¹) ^ 2 = 0 := by exact_mod_cast hquad_r
    have hpoly_zero : r ^ 2 * (-r + (r + r⁻¹) ^ 2) = 0 := by rw [hreal_zero, mul_zero]
    have hr_inv_sq : r ^ 2 * (r + r⁻¹) ^ 2 = (r ^ 2 + 1) ^ 2 := by
      have : r * (r + r⁻¹) = r ^ 2 + 1 := by rw [mul_add, ← sq, mul_inv_cancel₀ hr_pos.ne']
      calc r ^ 2 * (r + r⁻¹) ^ 2 = (r * (r + r⁻¹)) ^ 2 := by ring
        _ = (r ^ 2 + 1) ^ 2 := by rw [this]
    have hpoly_expanded : r ^ 2 * (-r + (r + r⁻¹) ^ 2) =
        r ^ 2 * (r - 1 / 2) ^ 2 + 7 / 4 * r ^ 2 + 1 := by
      rw [mul_add, hr_inv_sq]; ring
    nlinarith [sq_nonneg r, sq_nonneg (r - 1 / 2)]
  have hvPerp_pos :
      0 < (stateInnerProd (gramSchmidtOrthoVec u v) (gramSchmidtOrthoVec u v)).re := by
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hvPerp_ne
    exact stateInnerProd_re_pos_of_apply_ne_zero (gramSchmidtOrthoVec u v) idx hidx
  obtain ⟨hortho, hnorm⟩ :=
    uqSl3InnerShellOrthoQCG_ortho_and_norm q s 2 1 1 1 hu_ne hvPerp_pos
  exact ⟨hu_ne, hvPerp_pos, hortho, hnorm⟩

/-! ### Printed Formula Counterexamples: Eqs. and -/

/-- Literal $U_q(\mathfrak{sl}_2)$ $3j$-symbol with the un-repaired printed top-right spin
$\frac{n_1 + n_2}{2}$ (`2j = n1 + n2`) from Eq. (`\label{su2q1cg}`, line 450 of
`main.tex`). -/
@[expose] noncomputable def unrepairedEq25Sl2QCG (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ) : ℂ :=
  uqSl2QCG q s n1 n2 (n1 + n2) ((n1 : ℤ) - 2 * k1) ((n2 : ℤ) - 2 * k2)
    ((n1 + n2 - 2 * sIdx : ℕ) : ℤ)

/-- Definitional unfolding of `unrepairedEq25Sl2QCG`. -/
theorem unrepairedEq25Sl2QCG_def (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ) :
    unrepairedEq25Sl2QCG q s n1 n2 sIdx k1 k2 =
      uqSl2QCG q s n1 n2 (n1 + n2) ((n1 : ℤ) - 2 * k1) ((n2 : ℤ) - 2 * k2)
        ((n1 + n2 - 2 * sIdx : ℕ) : ℤ) := rfl

/-- **Compiling counterexample to Eq. (`\label{su2q1cg}`, line 450)**:
for $n_1 = 1, n_2 = 1, s = 1$
($\boldsymbol{\mu}_1 \otimes \boldsymbol{\mu}_1 \to \boldsymbol{\mu}_2$),
the printed top-right spin $\frac{n_1 + n_2}{2} = 1$ (`2j = 2`) with bottom-right projection
$m = \frac{n_1 + n_2}{2} - s = 0$ (`2m = 0`) violates the highest-weight condition $m = j$
(`¬ IsValidSl2QCGArgs 1 1 2 1 (-1) 2`, so the highest-weight $3j$-symbol vanishes), and at
$(k_1, k_2) = (1, 0)$ with $s = q^{1/2}$ it evaluates to the symmetric triplet coefficient
$+q^{1/4}/\sqrt{[2]}$ instead of the antisymmetric singlet coefficient $-q^{-1/4}/\sqrt{[2]}$,
differing whenever $q \neq 0$ and $[2]_q, [3]_q \neq 0$. -/
theorem unrepairedEq25_invalid_at_s_one {q : ℂ} (hq : q ≠ 0)
    (hs_diff : q ^ (1 / 2 : ℂ) - (q ^ (1 / 2 : ℂ))⁻¹ ≠ 0)
    (hq2 : qNumber (q ^ (1 / 2 : ℂ)) 2 ≠ 0)
    (hq3 : qNumber (q ^ (1 / 2 : ℂ)) 3 ≠ 0) :
    let s := q ^ (1 / 2 : ℂ)
    ¬ IsValidSl2QCGArgs 1 1 2 1 (-1) 2 ∧
    uqSl2QCG q s 1 1 2 1 (-1) 2 = 0 ∧
    unrepairedEq25Sl2QCG q s 1 1 1 1 0 = q ^ (1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ ∧
    uqSl3HighestWeightQCG q s 1 1 1 1 0 = -q ^ (-1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ ∧
    unrepairedEq25Sl2QCG q s 1 1 1 1 0 ≠ uqSl3HighestWeightQCG q s 1 1 1 1 0 := by
  intro s
  have hq2' : qNumber s 2 ≠ 0 := hq2
  have hq3' : qNumber s 3 ≠ 0 := hq3
  have hnot : ¬ IsValidSl2QCGArgs 1 1 2 1 (-1) 2 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hv2_2 : IsValidSl2QCGArgs 1 1 2 (-1) 1 0 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hv0_2 : IsValidSl2QCGArgs 1 1 0 (-1) 1 0 := by rw [IsValidSl2QCGArgs_iff]; decide
  have hs_sq : s ^ 2 = q := cpow_half_sq_ex q
  have hfac2 : qFactorial s 2 = qNumber s 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, qFactorial_succ, qFactorial_one hs_diff, one_mul]; congr 1
  have hfac3 : qFactorial s 3 = qNumber s 2 * qNumber s 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, qFactorial_succ, hfac2]; congr 1
  have hrad2 : qNumber s 3 * qFactorial s 1 * qFactorial s 1 * qFactorial s 1 /
      (qFactorial s 3 * qFactorial s 1 * qFactorial s 1 * qFactorial s 1) =
      (qNumber s 2)⁻¹ := by
    rw [qFactorial_one hs_diff, hfac3]; field_simp [hq2', hq3']
  have hunrep : unrepairedEq25Sl2QCG q s 1 1 1 1 0 =
      q ^ (1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by
    rw [unrepairedEq25Sl2QCG_def, uqSl2QCG_def, uqSl2QCGPrefactor_def, uqSl2QCGSum_def]
    dsimp only; norm_num; simp only [hv2_2, ↓reduceIte]
    rw [hrad2, qFactorial_one hs_diff, hs_sq]
    have hpow : q ^ (-(3 / 4) : ℂ) * q = q ^ (1 / 4 : ℂ) := by
      conv_lhs => rhs; rw [← Complex.cpow_one q]
      rw [← Complex.cpow_add _ _ hq]; congr 1; norm_num
    calc -(q ^ (-(3 / 4) : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ * (-(q * 1 * 1) / 1))
        = (q ^ (-(3 / 4) : ℂ) * q) * Complex.sqrt (qNumber s 2)⁻¹ := by ring
      _ = q ^ (1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by rw [hpow]
  have hrep : uqSl3HighestWeightQCG q s 1 1 1 1 0 =
      -q ^ (-1 / 4 : ℂ) * Complex.sqrt (qNumber s 2)⁻¹ := by
    rw [uqSl3HighestWeightQCG_def, uqSl2QCG_def]; simp only [↓reduceIte]
    rw [uqSl2QCGPrefactor_def, uqSl2QCGSum_def]; dsimp only; norm_num
    simp only [hv0_2, ↓reduceIte]
    rw [qFactorial_one hs_diff, qNumber_one hs_diff, hfac2]
    have hsimp : (1 * 1 * 1 / (qNumber s 2 * 1) : ℂ) = (qNumber s 2)⁻¹ := by field_simp [hq2']
    rw [hsimp]; ring
  refine ⟨hnot, uqSl2QCG_eq_zero_of_not_valid q s 1 1 2 1 (-1) 2 hnot, hunrep, hrep, ?_⟩
  rw [hunrep, hrep]
  intro heq
  have hsqrt_ne : Complex.sqrt (qNumber s 2)⁻¹ ≠ 0 := by
    intro h0
    have hmul : Complex.sqrt (qNumber s 2)⁻¹ * Complex.sqrt (qNumber s 2)⁻¹ = 0 := by
      rw [h0, mul_zero]
    have hsq_id : Complex.sqrt (qNumber s 2)⁻¹ * Complex.sqrt (qNumber s 2)⁻¹ =
        (qNumber s 2)⁻¹ := by
      rw [Complex.sqrt, ← sq, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
      exact Complex.cpow_nat_inv_pow _ (by decide)
    rw [hsq_id] at hmul; exact inv_ne_zero hq2' hmul
  have hpow_eq : q ^ (1 / 4 : ℂ) = -q ^ (-1 / 4 : ℂ) := mul_right_cancel₀ hsqrt_ne heq
  have h1 : (q ^ (1 / 4 : ℂ)) ^ 2 = q ^ (1 / 2 : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ hq]; congr 1; norm_num
  have h2 : (-q ^ (-1 / 4 : ℂ)) ^ 2 = q ^ (-1 / 2 : ℂ) := by
    rw [neg_sq, sq, ← Complex.cpow_add _ _ hq]; congr 1; norm_num
  have hsq_eq : q ^ (1 / 2 : ℂ) = q ^ (-1 / 2 : ℂ) := by rw [← h1, hpow_eq, h2]
  have hmul_q : q ^ (1 / 2 : ℂ) * q ^ (1 / 2 : ℂ) = q ^ (-1 / 2 : ℂ) * q ^ (1 / 2 : ℂ) := by
    rw [hsq_eq]
  rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq] at hmul_q
  norm_num at hmul_q
  rw [hmul_q] at hpow_eq
  norm_num at hpow_eq

/-- Single-$(k_1, k_2)$ term of Eq. (`\label{qcg}`, Eqs. (31)--(32), lines 496--500) without summing
over $k_1 + k_2 = s$ ($k_2 = s - k_1$), for fixed constituent weights $(A_1, B_1, A_2, B_2)$. -/
@[expose] noncomputable def unrepairedEq29SingleTerm (q s : ℂ)
    (n1 n2 sIdx l1 l2 A1 B1 A2 B2 k1 : ℕ) : ℂ :=
  if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 ∧
      k1 ≤ min n1 sIdx ∧ k1 ≤ A1 ∧ sIdx - k1 ≤ A2 then
    let k2 := sIdx - k1
    (-1 : ℂ) ^ sIdx * uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
      (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 0 (A1 - k1) (A2 - k2) /
        sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 0 l1) *
      (sl3CoproductLoweringFactor q s n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 1 B1 B2 /
        sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx (l1 : ℤ) 0 1 l2)
  else 0

/-- Definitional unfolding of `unrepairedEq29SingleTerm`. -/
theorem unrepairedEq29SingleTerm_def (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 k1 : ℕ) :
    unrepairedEq29SingleTerm q s n1 n2 sIdx l1 l2 A1 B1 A2 B2 k1 =
      if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 ∧
          k1 ≤ min n1 sIdx ∧ k1 ≤ A1 ∧ sIdx - k1 ≤ A2 then
        let k2 := sIdx - k1
        (-1 : ℂ) ^ sIdx * uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
          (sl3CoproductLoweringFactor q s n1 0 k1 0 n2 0 k2 0 0 (A1 - k1) (A2 - k2) /
            sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 0 l1) *
          (sl3CoproductLoweringFactor q s n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 1 B1 B2 /
            sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx (l1 : ℤ) 0 1 l2)
      else 0 := rfl

/-- **Compiling counterexample to the omitted summation in Eq. (`\label{qcg}`, Eqs. (31)--(32),
lines 496--500)**: for $(2, 0) \otimes (1, 0) \to (1, 1)$ at $(s, l_1, l_2) = (1, 1, 1)$ and
constituent weight pair $(A_1, B_1, A_2, B_2) = (1, 1, 1, 0)$, both $(k_1, k_2) = (0, 1)$ and
$(k_1, k_2) = (1, 0)$ yield non-zero summands under `PosQParam s 3` ($q = s^2$, covering both
real $s > 0, s \neq 1$ and $k$-th roots of unity $s = e^{i\pi/k}$ with $k > 3$, `main.tex:157`),
and neither single summand matches the true q-CG coefficient `uqSl3BlackQCG` (which equals their
sum). -/
theorem unrepairedEq29_omitted_sum_mismatch {s : ℂ} (hs : PosQParam s 3) :
    let q : ℂ := s ^ 2
    unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 =
      -(q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3)) ∧
    unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 =
      q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) ∧
    uqSl3BlackQCG q s 2 1 1 1 1 1 1 1 0 =
      unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 +
        unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 ∧
    unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 ≠
      uqSl3BlackQCG q s 2 1 1 1 1 1 1 1 0 ∧
    unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 ≠
      uqSl3BlackQCG q s 2 1 1 1 1 1 1 1 0 := by
  intro q
  have hq : q ≠ 0 := pow_ne_zero 2 hs.ne_zero
  have hq1_pos : 0 < (qNumber s 1).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 1 ≤ 3)
  have hq2_pos : 0 < (qNumber s 2).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 2 ≤ 3)
  have hq3_pos : 0 < (qNumber s 3).re := by
    simpa using hs.qNumber_re_pos (by decide) (by decide : 3 ≤ 3)
  have hq1_eq : qNumber s 1 = ((qNumber s 1).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 1 ≤ 3)
  have hq2_eq : qNumber s 2 = ((qNumber s 2).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 2 ≤ 3)
  have hq3_eq : qNumber s 3 = ((qNumber s 3).re : ℂ) := by
    simpa using hs.qNumber_eq_re (by decide : 3 ≤ 3)
  have hterms := uqSl3BlackQCG_2x1_terms hs
  dsimp only at hterms
  have ht0 : unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 =
      -(q ^ (4⁻¹ : ℂ) * Complex.sqrt (qNumber s 2 / qNumber s 3)) := by
    rw [unrepairedEq29SingleTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    simpa [mul_assoc] using hterms.1
  have ht1 : unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 =
      q ^ (-(4⁻¹ : ℂ)) * Complex.sqrt (qNumber s 1 / qNumber s 3) /
        Complex.sqrt (qNumber s 2) := by
    rw [unrepairedEq29SingleTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    simpa [mul_assoc] using hterms.2.1
  have hsum : uqSl3BlackQCG q s 2 1 1 1 1 1 1 1 0 =
      unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 +
        unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 := by
    have hIcc : Finset.Icc 0 (min 2 1) = {0, 1} := by decide
    rw [uqSl3BlackQCG_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      hIcc, Finset.sum_insert (by simp), Finset.sum_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h, mul_add,
      unrepairedEq29SingleTerm_def, unrepairedEq29SingleTerm_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num only
    ring
  have ht0_ne : unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 0 ≠ 0 := by
    rw [ht0, neg_ne_zero]
    conv_lhs => enter [2, 1]; rw [hq2_eq, hq3_eq, ← Complex.ofReal_div]
    exact mul_ne_zero (cpow_ne_zero_of_ne_zero hq _)
      (complex_sqrt_of_real_pos_ne_zero (div_pos hq2_pos hq3_pos))
  have ht1_ne : unrepairedEq29SingleTerm q s 2 1 1 1 1 1 1 1 0 1 ≠ 0 := by
    rw [ht1]
    have h13_ne : Complex.sqrt (qNumber s 1 / qNumber s 3) ≠ 0 := by
      rw [hq1_eq, hq3_eq, ← Complex.ofReal_div]
      exact complex_sqrt_of_real_pos_ne_zero (div_pos hq1_pos hq3_pos)
    have h2_ne : Complex.sqrt (qNumber s 2) ≠ 0 := by
      rw [hq2_eq]
      exact complex_sqrt_of_real_pos_ne_zero hq2_pos
    exact div_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero hq _) h13_ne) h2_ne
  refine ⟨ht0, ht1, hsum, ?_, ?_⟩
  · intro heq; rw [heq] at hsum; exact ht1_ne (by linear_combination -hsum)
  · intro heq; rw [heq] at hsum; exact ht0_ne (by linear_combination -hsum)

end Papers.arxiv_2304_01738
