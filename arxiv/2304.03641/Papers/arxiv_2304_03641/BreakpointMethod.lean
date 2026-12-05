module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2304_03641.Optimality
public import Papers.arxiv_2304_03641.OrthogonalBasis
public import Papers.arxiv_2304_03641.SubproblemOneD

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-by-Two Subproblem Solvers: Matrix Reduction and Breakpoint Searching Method

Formalizes Appendix Section C (`\label{app:sect:bps}`,
`iclr2026_conference.tex`, `L2013–2180`) of Ganzhao Yuan
(`arXiv:2304.03641v4`):
1. Matrix-to-1D reduction (`\label{eq:one:dim:t}` `L2021–2027`, Lemma 8.1
   `\label{lemma:one:dim:tan}` `L2061–2132`): `obcdQuadObj_unitCircle`, `obcdQuadObj_givensRot`,
   `obcdQuadObj_jacobiRefl`, `obcdQuadERealObj_unitCircle`, `obcdQuadERealObj_givensRot`,
   `obcdQuadERealObj_jacobiRefl`, `isMinOn_obcdExactERealObj_of_eight_candidates`,
   `exists_isMinOn_obcdExactERealObj_eight_candidates`. Active Lemma 8.1 (`L2061–2122`) already
   includes the $\cos\theta = 0$ vertical circle candidates `(0, 1)` and `(0, -1)`.
2. Breakpoint Searching Method (`\label{eq:break:l0:l0}` `L2145–2153`, `\label{eq:break:l1}`
   `L2166–2169`, `\label{eq:break:positive}` `L2175–2178`): `smoothTanQuarticPoly`, `l0TanObj`,
   `l1TanObj`, `l1TanObj_eq_fold_zero_slope`, `counterexample_l1_drop_zero_slope`,
   `hasDerivAt_l1TanObj_on_open`, `nonnegFeasibleSet`, `exists_isMinOn_nonneg_bounded`,
   `mem_nonneg_bounded_candidates_of_isMinOn`.

## Source notes
- `iclr2026_conference.tex:2136`: dropping `y i = 0` is invalid for $\ell_1$
  (`counterexample_l1_drop_zero_slope`) and `y i = 0 ∧ x i < 0` yields empty feasible domain
  for $\mathcal{I}_{\ge 0}$.
- `iclr2026_conference.tex:2153, 2169`: linear breakpoints are `-(x i / y i)` rather than
  `+(x i / y i)` (contrast `iclr2026_conference.tex:2178`, which uses `-x_I / y_I` and
  `-x_J / y_J`).
-/

public section

open Filter Set Polynomial
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

private lemma ereal_add_coe_le_iff_local (u v : EReal) (c : ℝ) :
    u + (c : EReal) ≤ v + (c : EReal) ↔ u ≤ v := by
  cases u with
  | bot => simp
  | top => cases v <;> simp [← EReal.coe_add]
  | coe x => cases v with
    | bot => simp
    | top => simp
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-! ### 1. Matrix-to-1D Reduction and Eight-Candidate Global Minimality (`St(2, 2)`) -/

section MatrixToOneD

/-- $2 \times 2$ rotation-type matrix determined by `cs = (c, s) ∈ ℝ × ℝ`. -/
def unitCircleRotMat (cs : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => cs.1 | 0, 1 => cs.2 | 1, 0 => -cs.2 | 1, 1 => cs.1

/-- $2 \times 2$ reflection-type matrix determined by `cs = (c, s) ∈ ℝ × ℝ`. -/
def unitCircleReflMat (cs : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -cs.1 | 0, 1 => cs.2 | 1, 0 => cs.2 | 1, 1 => cs.1

@[simp] theorem unitCircleRotMat_apply (cs : ℝ × ℝ) (i j : Fin 2) :
    unitCircleRotMat cs i j =
      match i, j with | 0, 0 => cs.1 | 0, 1 => cs.2 | 1, 0 => -cs.2 | 1, 1 => cs.1 := by
  unfold unitCircleRotMat; rfl

@[simp] theorem unitCircleReflMat_apply (cs : ℝ × ℝ) (i j : Fin 2) :
    unitCircleReflMat cs i j =
      match i, j with | 0, 0 => -cs.1 | 0, 1 => cs.2 | 1, 0 => cs.2 | 1, 1 => cs.1 := by
  unfold unitCircleReflMat; rfl

/-- At `(cos θ, sin θ)`, `unitCircleRotMat` equals `givensRot θ`. -/
@[simp] theorem unitCircleRotMat_cos_sin (θ : ℝ) :
    unitCircleRotMat (Real.cos θ, Real.sin θ) = givensRot θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At `(cos θ, sin θ)`, `unitCircleReflMat` equals `jacobiRefl θ`. -/
@[simp] theorem unitCircleReflMat_cos_sin (θ : ℝ) :
    unitCircleReflMat (Real.cos θ, Real.sin θ) = jacobiRefl θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Any unit-circle pair `cs` (`cs.1^2 + cs.2^2 = 1`) gives `unitCircleRotMat cs ∈ St(2, 2)`. -/
theorem unitCircleRotMat_mem_stiefelMatrixSet {cs : ℝ × ℝ} (hcs : cs.1 ^ 2 + cs.2 ^ 2 = 1) :
    unitCircleRotMat cs ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Any unit-circle pair `cs` (`cs.1^2 + cs.2^2 = 1`) gives `unitCircleReflMat cs ∈ St(2, 2)`. -/
theorem unitCircleReflMat_mem_stiefelMatrixSet {cs : ℝ × ℝ} (hcs : cs.1 ^ 2 + cs.2 ^ 2 = 1) :
    unitCircleReflMat cs ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Reduced 1D linear cosine coefficient `a = P₁₁ ± P₀₀`. -/
def redOneDimA (isRot : Bool) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if isRot then P 1 1 + P 0 0 else P 1 1 - P 0 0

/-- Reduced 1D linear sine coefficient `b = P₀₁ ∓ P₁₀`. -/
def redOneDimB (isRot : Bool) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if isRot then P 0 1 - P 1 0 else P 0 1 + P 1 0

/-- Reduced 1D quadratic `cos²` coefficient `c = (1/2)*(Q₀₀,₀₀ + Q₁₁,₁₁) ± Q₀₀,₁₁`. -/
noncomputable def redOneDimC (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) +
    if isRot then Q (0, 0) (1, 1) else -Q (0, 0) (1, 1)

/-- Reduced 1D quadratic `sin²` coefficient `e = (1/2)*(Q₀₁,₀₁ + Q₁₀,₁₀) ∓ Q₀₁,₁₀`. -/
noncomputable def redOneDimE (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) +
    if isRot then -Q (0, 1) (1, 0) else Q (0, 1) (1, 0)

/-- Reduced 1D quadratic `cos sin` coefficient `d = -Q₀₀,₀₁ ± Q₀₀,₁₀ ∓ Q₀₁,₁₁ + Q₁₀,₁₁`. -/
def redOneDimD (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  -Q (0, 0) (0, 1) + (if isRot then Q (0, 0) (1, 0) else -Q (0, 0) (1, 0)) +
    (if isRot then -Q (0, 1) (1, 1) else Q (0, 1) (1, 1)) + Q (1, 0) (1, 1)

/-- Reduced 1D penalty vector `x = [± Z₀; Z₁]`. -/
def redOneDimX {r : ℕ} (isRot : Bool) (Z : Matrix (Fin 2) (Fin r) ℝ) : Fin (r + r) → ℝ :=
  Fin.append (if isRot then Z 0 else -Z 0) (Z 1)

/-- Reduced 1D penalty vector `y = [Z₁; ∓ Z₀]`. -/
def redOneDimY {r : ℕ} (isRot : Bool) (Z : Matrix (Fin 2) (Fin r) ℝ) : Fin (r + r) → ℝ :=
  Fin.append (Z 1) (if isRot then -Z 0 else Z 0)

theorem redOneDimA_def (isRot : Bool) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    redOneDimA isRot P = if isRot then P 1 1 + P 0 0 else P 1 1 - P 0 0 := by
  unfold redOneDimA; rfl

theorem redOneDimB_def (isRot : Bool) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    redOneDimB isRot P = if isRot then P 0 1 - P 1 0 else P 0 1 + P 1 0 := by
  unfold redOneDimB; rfl

theorem redOneDimC_def (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    redOneDimC isRot Q = (1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) +
      if isRot then Q (0, 0) (1, 1) else -Q (0, 0) (1, 1) := by
  unfold redOneDimC; rfl

theorem redOneDimE_def (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    redOneDimE isRot Q = (1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) +
      if isRot then -Q (0, 1) (1, 0) else Q (0, 1) (1, 0) := by
  unfold redOneDimE; rfl

theorem redOneDimD_def (isRot : Bool) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    redOneDimD isRot Q = -Q (0, 0) (0, 1) + (if isRot then Q (0, 0) (1, 0) else -Q (0, 0) (1, 0)) +
      (if isRot then -Q (0, 1) (1, 1) else Q (0, 1) (1, 1)) + Q (1, 0) (1, 1) := by
  unfold redOneDimD; rfl

theorem redOneDimX_def {r : ℕ} (isRot : Bool) (Z : Matrix (Fin 2) (Fin r) ℝ) :
    redOneDimX isRot Z = Fin.append (if isRot then Z 0 else -Z 0) (Z 1) := by
  unfold redOneDimX; rfl

theorem redOneDimY_def {r : ℕ} (isRot : Bool) (Z : Matrix (Fin 2) (Fin r) ℝ) :
    redOneDimY isRot Z = Fin.append (Z 1) (if isRot then -Z 0 else Z 0) := by
  unfold redOneDimY; rfl

/-- Row action of `if isRot then unitCircleRotMat cs else unitCircleReflMat cs` on `Z`. -/
theorem unitCircleMat_mul_rows (isRot : Bool) {r : ℕ} (cs : ℝ × ℝ)
    (Z : Matrix (Fin 2) (Fin r) ℝ) :
    ((if isRot then unitCircleRotMat cs else unitCircleReflMat cs) * Z) 0 =
        cs.1 • (if isRot then Z 0 else -Z 0) + cs.2 • Z 1 ∧
      ((if isRot then unitCircleRotMat cs else unitCircleReflMat cs) * Z) 1 =
        cs.1 • Z 1 + cs.2 • (if isRot then -Z 0 else Z 0) := by
  cases isRot <;> constructor <;> ext j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma quad_smooth_unitCircle (isRot : Bool)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (cs : ℝ × ℝ) :
    (1 / 2 : ℝ) * weightedNormSq Q (if isRot then unitCircleRotMat cs else unitCircleReflMat cs) +
        ⟪if isRot then unitCircleRotMat cs else unitCircleReflMat cs, P⟫_ℝ =
      redOneDimA isRot P * cs.1 + redOneDimB isRot P * cs.2 + redOneDimC isRot Q * cs.1 ^ 2 +
        redOneDimD isRot Q * cs.1 * cs.2 + redOneDimE isRot Q * cs.2 ^ 2 := by
  rw [weightedNormSq_def, Matrix.frobenius_real_inner_eq_sum_mul]
  cases isRot <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.vec, unitCircleRotMat_apply, unitCircleReflMat_apply, redOneDimA_def,
      redOneDimB_def, redOneDimC_def, redOneDimD_def, redOneDimE_def]
     rw [hQ.apply (0, 0) (0, 1), hQ.apply (0, 0) (1, 0), hQ.apply (0, 0) (1, 1),
       hQ.apply (0, 1) (1, 0), hQ.apply (0, 1) (1, 1), hQ.apply (1, 0) (1, 1)]; ring)

/-- Matrix-to-1D reduction of `obcdQuadObj` at rotation or reflection. -/
theorem obcdQuadObj_unitCircle (isRot : Bool) {r : ℕ} (φ : ℝ → ℝ) (h' : (Fin r → ℝ) → ℝ)
    (h'₂ : (Fin (r + r) → ℝ) → ℝ) (hh' : ∀ z, h' z = ∑ j, φ (z j))
    (hh'₂ : ∀ z, h'₂ z = ∑ j, φ (z j)) (Z : Matrix (Fin 2) (Fin r) ℝ)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (cs : ℝ × ℝ) :
    obcdQuadObj (fun M ↦ ∑ i : Fin 2, h' (M i)) Z Q P
        (if isRot then unitCircleRotMat cs else unitCircleReflMat cs) =
      oneDimCircleObj (redOneDimA isRot P) (redOneDimB isRot P) (redOneDimC isRot Q)
        (redOneDimD isRot Q) (redOneDimE isRot Q) h'₂ (redOneDimX isRot Z)
        (redOneDimY isRot Z) cs := by
  have hrows := unitCircleMat_mul_rows isRot cs Z
  rw [obcdQuadObj_def, oneDimCircleObj_def, Fin.sum_univ_two, hrows.1, hrows.2,
    quad_smooth_unitCircle isRot hQ P cs, redOneDimX_def, redOneDimY_def,
    oneDimCircleObj_separable_concat φ h' h'₂ hh' hh'₂ cs.1 cs.2
      (if isRot then Z 0 else -Z 0) (Z 1) (Z 1) (if isRot then -Z 0 else Z 0)]

/-- Matrix-to-1D reduction of `obcdQuadObj` at `givensRot θ` (`iclr2026_conference.tex:2021–2027`,
top signs). -/
theorem obcdQuadObj_givensRot {r : ℕ} (φ : ℝ → ℝ) (h' : (Fin r → ℝ) → ℝ)
    (h'₂ : (Fin (r + r) → ℝ) → ℝ) (hh' : ∀ z, h' z = ∑ j, φ (z j))
    (hh'₂ : ∀ z, h'₂ z = ∑ j, φ (z j)) (Z : Matrix (Fin 2) (Fin r) ℝ)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    obcdQuadObj (fun M ↦ ∑ i : Fin 2, h' (M i)) Z Q P (givensRot θ) =
      oneDimCircleObj (P 1 1 + P 0 0) (P 0 1 - P 1 0)
        ((1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) + Q (0, 0) (1, 1))
        (-Q (0, 0) (0, 1) + Q (0, 0) (1, 0) - Q (0, 1) (1, 1) + Q (1, 0) (1, 1))
        ((1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) - Q (0, 1) (1, 0))
        h'₂ (Fin.append (Z 0) (Z 1)) (Fin.append (Z 1) (-Z 0)) (Real.cos θ, Real.sin θ) := by
  simpa [redOneDimA_def, redOneDimB_def, redOneDimC_def, redOneDimD_def, redOneDimE_def,
    redOneDimX_def, redOneDimY_def, sub_eq_add_neg] using
    obcdQuadObj_unitCircle true φ h' h'₂ hh' hh'₂ Z hQ P (Real.cos θ, Real.sin θ)

/-- Matrix-to-1D reduction of `obcdQuadObj` at `jacobiRefl θ` (`iclr2026_conference.tex:2021–2027`,
bottom signs). -/
theorem obcdQuadObj_jacobiRefl {r : ℕ} (φ : ℝ → ℝ) (h' : (Fin r → ℝ) → ℝ)
    (h'₂ : (Fin (r + r) → ℝ) → ℝ) (hh' : ∀ z, h' z = ∑ j, φ (z j))
    (hh'₂ : ∀ z, h'₂ z = ∑ j, φ (z j)) (Z : Matrix (Fin 2) (Fin r) ℝ)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    obcdQuadObj (fun M ↦ ∑ i : Fin 2, h' (M i)) Z Q P (jacobiRefl θ) =
      oneDimCircleObj (P 1 1 - P 0 0) (P 0 1 + P 1 0)
        ((1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) - Q (0, 0) (1, 1))
        (-Q (0, 0) (0, 1) - Q (0, 0) (1, 0) + Q (0, 1) (1, 1) + Q (1, 0) (1, 1))
        ((1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) + Q (0, 1) (1, 0))
        h'₂ (Fin.append (-Z 0) (Z 1)) (Fin.append (Z 1) (Z 0)) (Real.cos θ, Real.sin θ) := by
  simpa [redOneDimA_def, redOneDimB_def, redOneDimC_def, redOneDimD_def, redOneDimE_def,
    redOneDimX_def, redOneDimY_def, sub_eq_add_neg] using
    obcdQuadObj_unitCircle false φ h' h'₂ hh' hh'₂ Z hQ P (Real.cos θ, Real.sin θ)

/-- Extended-real matrix-to-1D reduction of `obcdQuadERealObj` at rotation or reflection. -/
theorem obcdQuadERealObj_unitCircle (isRot : Bool) {r : ℕ} (φ : ℝ → EReal)
    (hRow : (Fin r → ℝ) → EReal) (hRow2 : (Fin (r + r) → ℝ) → EReal)
    (hhRow : ∀ z, hRow z = ∑ j, φ (z j)) (hhRow2 : ∀ z, hRow2 z = ∑ j, φ (z j))
    (Z : Matrix (Fin 2) (Fin r) ℝ) {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (cs : ℝ × ℝ) :
    obcdQuadERealObj (rowSepPenalty hRow) Z Q P
        (if isRot then unitCircleRotMat cs else unitCircleReflMat cs) =
      oneDimCircleERealObj (redOneDimA isRot P) (redOneDimB isRot P) (redOneDimC isRot Q)
        (redOneDimD isRot Q) (redOneDimE isRot Q) hRow2 (redOneDimX isRot Z)
        (redOneDimY isRot Z) cs := by
  have hrows := unitCircleMat_mul_rows isRot cs Z
  rw [obcdQuadERealObj_def, rowSepPenalty_def, oneDimCircleERealObj_def, Fin.sum_univ_two, hrows.1,
    hrows.2, quad_smooth_unitCircle isRot hQ P cs, redOneDimX_def, redOneDimY_def,
    oneDimCircleERealObj_separable_concat φ hRow hRow2 hhRow hhRow2 cs.1 cs.2
      (if isRot then Z 0 else -Z 0) (Z 1) (Z 1) (if isRot then -Z 0 else Z 0), add_comm]

/-- Extended-real matrix-to-1D reduction of `obcdQuadERealObj` at `givensRot θ`. -/
theorem obcdQuadERealObj_givensRot {r : ℕ} (φ : ℝ → EReal)
    (hRow : (Fin r → ℝ) → EReal) (hRow2 : (Fin (r + r) → ℝ) → EReal)
    (hhRow : ∀ z, hRow z = ∑ j, φ (z j)) (hhRow2 : ∀ z, hRow2 z = ∑ j, φ (z j))
    (Z : Matrix (Fin 2) (Fin r) ℝ) {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    obcdQuadERealObj (rowSepPenalty hRow) Z Q P (givensRot θ) =
      oneDimCircleERealObj (P 1 1 + P 0 0) (P 0 1 - P 1 0)
        ((1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) + Q (0, 0) (1, 1))
        (-Q (0, 0) (0, 1) + Q (0, 0) (1, 0) - Q (0, 1) (1, 1) + Q (1, 0) (1, 1))
        ((1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) - Q (0, 1) (1, 0))
        hRow2 (Fin.append (Z 0) (Z 1)) (Fin.append (Z 1) (-Z 0)) (Real.cos θ, Real.sin θ) := by
  simpa [redOneDimA_def, redOneDimB_def, redOneDimC_def, redOneDimD_def, redOneDimE_def,
    redOneDimX_def, redOneDimY_def, sub_eq_add_neg] using
    obcdQuadERealObj_unitCircle true φ hRow hRow2 hhRow hhRow2 Z hQ P (Real.cos θ, Real.sin θ)

/-- Extended-real matrix-to-1D reduction of `obcdQuadERealObj` at `jacobiRefl θ`. -/
theorem obcdQuadERealObj_jacobiRefl {r : ℕ} (φ : ℝ → EReal)
    (hRow : (Fin r → ℝ) → EReal) (hRow2 : (Fin (r + r) → ℝ) → EReal)
    (hhRow : ∀ z, hRow z = ∑ j, φ (z j)) (hhRow2 : ∀ z, hRow2 z = ∑ j, φ (z j))
    (Z : Matrix (Fin 2) (Fin r) ℝ) {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    obcdQuadERealObj (rowSepPenalty hRow) Z Q P (jacobiRefl θ) =
      oneDimCircleERealObj (P 1 1 - P 0 0) (P 0 1 + P 1 0)
        ((1 / 2 : ℝ) * (Q (0, 0) (0, 0) + Q (1, 1) (1, 1)) - Q (0, 0) (1, 1))
        (-Q (0, 0) (0, 1) - Q (0, 0) (1, 0) + Q (0, 1) (1, 1) + Q (1, 0) (1, 1))
        ((1 / 2 : ℝ) * (Q (0, 1) (0, 1) + Q (1, 0) (1, 0)) + Q (0, 1) (1, 0))
        hRow2 (Fin.append (-Z 0) (Z 1)) (Fin.append (Z 1) (Z 0)) (Real.cos θ, Real.sin θ) := by
  simpa [redOneDimA_def, redOneDimB_def, redOneDimC_def, redOneDimD_def, redOneDimE_def,
    redOneDimX_def, redOneDimY_def, sub_eq_add_neg] using
    obcdQuadERealObj_unitCircle false φ hRow hRow2 hhRow hhRow2 Z hQ P (Real.cos θ, Real.sin θ)

/-- Eight candidate $2 \times 2$ orthogonal matrices from tangent minimizers and `(0, ±1)`. -/
noncomputable def eightStiefelCandidates
    (tPosRot tNegRot tPosRefl tNegRefl : ℝ) : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => unitCircleRotMat (circlePos tPosRot)   | 1 => unitCircleRotMat (circleNeg tNegRot)
  | 2 => unitCircleRotMat (0, 1)                | 3 => unitCircleRotMat (0, -1)
  | 4 => unitCircleReflMat (circlePos tPosRefl) | 5 => unitCircleReflMat (circleNeg tNegRefl)
  | 6 => unitCircleReflMat (0, 1)               | 7 => unitCircleReflMat (0, -1)

/-- Zeroth candidate of `eightStiefelCandidates` is `unitCircleRotMat (circlePos tPosRot)`. -/
theorem eightStiefelCandidates_zero (tPosRot tNegRot tPosRefl tNegRefl : ℝ) :
    eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl 0 =
      unitCircleRotMat (circlePos tPosRot) := by
  unfold eightStiefelCandidates; rfl

/-- Every matrix in `eightStiefelCandidates` lies in `Matrix.stiefelMatrixSet (Fin 2) (Fin 2)`. -/
theorem eightStiefelCandidates_mem_stiefelMatrixSet
    (tPosRot tNegRot tPosRefl tNegRefl : ℝ) (i : Fin 8) :
    eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i ∈
      Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  fin_cases i <;>
    first | exact unitCircleRotMat_mem_stiefelMatrixSet (circlePos_sq_add_sq _)
          | exact unitCircleRotMat_mem_stiefelMatrixSet (circleNeg_sq_add_sq _)
          | exact unitCircleRotMat_mem_stiefelMatrixSet (by norm_num)
          | exact unitCircleReflMat_mem_stiefelMatrixSet (circlePos_sq_add_sq _)
          | exact unitCircleReflMat_mem_stiefelMatrixSet (circleNeg_sq_add_sq _)
          | exact unitCircleReflMat_mem_stiefelMatrixSet (by norm_num)

/-- Full 8-candidate global $\mathrm{St}(2, 2)$ optimality theorem for `obcdExactERealObj`
(Lemma 8.1 `\label{lemma:one:dim:tan}`, `iclr2026_conference.tex:2061–2132`, where `L2061–2122`
already includes `(0, 1)` and `(0, -1)`). -/
theorem isMinOn_obcdExactERealObj_of_eight_candidates {n r : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (φ : ℝ → EReal)
    (hRow : (Fin r → ℝ) → EReal) (hRow2 : (Fin (r + r) → ℝ) → EReal)
    (hhRow : ∀ z, hRow z = ∑ j, φ (z j)) (hhRow2 : ∀ z, hRow2 z = ∑ j, φ (z j))
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin 2 ↪ Fin n)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {tPosRot tNegRot tPosRefl tNegRefl : ℝ}
    (hRotPos : IsMinOn (tanPosERealObj (redOneDimA true (reducedLinearMat gradfX X B Q θ))
      (redOneDimB true (reducedLinearMat gradfX X B Q θ)) (redOneDimC true Q - redOneDimE true Q)
      (redOneDimD true Q) hRow2 (redOneDimX true ((blockIndMat B)ᵀ * X))
      (redOneDimY true ((blockIndMat B)ᵀ * X))) Set.univ tPosRot)
    (hRotNeg : IsMinOn (tanNegERealObj (redOneDimA true (reducedLinearMat gradfX X B Q θ))
      (redOneDimB true (reducedLinearMat gradfX X B Q θ)) (redOneDimC true Q - redOneDimE true Q)
      (redOneDimD true Q) hRow2 (redOneDimX true ((blockIndMat B)ᵀ * X))
      (redOneDimY true ((blockIndMat B)ᵀ * X))) Set.univ tNegRot)
    (hReflPos : IsMinOn (tanPosERealObj (redOneDimA false (reducedLinearMat gradfX X B Q θ))
      (redOneDimB false (reducedLinearMat gradfX X B Q θ))
      (redOneDimC false Q - redOneDimE false Q) (redOneDimD false Q) hRow2
      (redOneDimX false ((blockIndMat B)ᵀ * X)) (redOneDimY false ((blockIndMat B)ᵀ * X)))
      Set.univ tPosRefl)
    (hReflNeg : IsMinOn (tanNegERealObj (redOneDimA false (reducedLinearMat gradfX X B Q θ))
      (redOneDimB false (reducedLinearMat gradfX X B Q θ))
      (redOneDimC false Q - redOneDimE false Q) (redOneDimD false Q) hRow2
      (redOneDimX false ((blockIndMat B)ᵀ * X)) (redOneDimY false ((blockIndMat B)ᵀ * X)))
      Set.univ tNegRefl)
    {i₀ : Fin 8}
    (hbest : ∀ i : Fin 8, obcdExactERealObj gradfX hRow X B Q θ
        (eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i₀) ≤
      obcdExactERealObj gradfX hRow X B Q θ
        (eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i)) :
    IsMinOn (obcdExactERealObj gradfX hRow X B Q θ)
      (Matrix.stiefelMatrixSet (Fin 2) (Fin 2))
      (eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i₀) := by
  let cands := eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl
  let P := reducedLinearMat gradfX X B Q θ; let Z := (blockIndMat B)ᵀ * X
  have hi₀ := eightStiefelCandidates_mem_stiefelMatrixSet tPosRot tNegRot tPosRefl tNegRefl i₀
  rw [isMinOn_obcdExactERealObj_iff_obcdQuadERealObj gradfX hRow X B hQ θ hi₀]
  have hbestQ : ∀ i : Fin 8, obcdQuadERealObj (rowSepPenalty hRow) Z Q P (cands i₀) ≤
      obcdQuadERealObj (rowSepPenalty hRow) Z Q P (cands i) := fun i ↦ by
    have hi := eightStiefelCandidates_mem_stiefelMatrixSet tPosRot tNegRot tPosRefl tNegRefl i
    have hs := hbest i
    rw [obcdExactERealObj_eq_obcdQuadERealObj_add gradfX hRow X B hQ θ hi₀,
      obcdExactERealObj_eq_obcdQuadERealObj_add gradfX hRow X B hQ θ hi] at hs
    exact (ereal_add_coe_le_iff_local _ _ _).mp hs
  have hrot := (isMinOn_oneDimCircleERealObj_of_tan_and_vertical (redOneDimA true P)
    (redOneDimB true P) (redOneDimC true Q) (redOneDimD true Q) (redOneDimE true Q) hRow2
    (redOneDimX true Z) (redOneDimY true Z) hRotPos hRotNeg).1
  have hrefl := (isMinOn_oneDimCircleERealObj_of_tan_and_vertical (redOneDimA false P)
    (redOneDimB false P) (redOneDimC false Q) (redOneDimD false Q) (redOneDimE false Q) hRow2
    (redOneDimX false Z) (redOneDimY false Z) hReflPos hReflNeg).1
  intro W hW
  change obcdQuadERealObj (rowSepPenalty hRow) Z Q P (cands i₀) ≤
    obcdQuadERealObj (rowSepPenalty hRow) Z Q P W
  rcases exists_eq_givensRot_or_jacobiRefl hW with ⟨α, rfl | rfl⟩
  · have hred := obcdQuadERealObj_unitCircle true φ hRow hRow2 hhRow hhRow2 Z hQ P
    simp only [↓reduceIte] at hred; rw [← unitCircleRotMat_cos_sin, hred]
    have h0 := hbestQ 0; have h1 := hbestQ 1; have h2 := hbestQ 2; have h3 := hbestQ 3
    simp only [cands, eightStiefelCandidates, hred] at h0 h1 h2 h3
    exact le_trans (le_min (le_min h0 h1) (le_min h2 h3)) (hrot α)
  · have hred := obcdQuadERealObj_unitCircle false φ hRow hRow2 hhRow hhRow2 Z hQ P
    simp only [Bool.false_eq_true, ↓reduceIte] at hred; rw [← unitCircleReflMat_cos_sin, hred]
    have h4 := hbestQ 4; have h5 := hbestQ 5; have h6 := hbestQ 6; have h7 := hbestQ 7
    simp only [cands, eightStiefelCandidates, hred] at h4 h5 h6 h7
    exact le_trans (le_min (le_min h4 h5) (le_min h6 h7)) (hrefl α)

/-- Existence of a global minimizer of `obcdExactERealObj` on `St(2, 2)` among
`eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl`. -/
theorem exists_isMinOn_obcdExactERealObj_eight_candidates {n r : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (φ : ℝ → EReal)
    (hRow : (Fin r → ℝ) → EReal) (hRow2 : (Fin (r + r) → ℝ) → EReal)
    (hhRow : ∀ z, hRow z = ∑ j, φ (z j)) (hhRow2 : ∀ z, hRow2 z = ∑ j, φ (z j))
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin 2 ↪ Fin n)
    {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {tPosRot tNegRot tPosRefl tNegRefl : ℝ}
    (hRotPos : IsMinOn (tanPosERealObj (redOneDimA true (reducedLinearMat gradfX X B Q θ))
      (redOneDimB true (reducedLinearMat gradfX X B Q θ)) (redOneDimC true Q - redOneDimE true Q)
      (redOneDimD true Q) hRow2 (redOneDimX true ((blockIndMat B)ᵀ * X))
      (redOneDimY true ((blockIndMat B)ᵀ * X))) Set.univ tPosRot)
    (hRotNeg : IsMinOn (tanNegERealObj (redOneDimA true (reducedLinearMat gradfX X B Q θ))
      (redOneDimB true (reducedLinearMat gradfX X B Q θ)) (redOneDimC true Q - redOneDimE true Q)
      (redOneDimD true Q) hRow2 (redOneDimX true ((blockIndMat B)ᵀ * X))
      (redOneDimY true ((blockIndMat B)ᵀ * X))) Set.univ tNegRot)
    (hReflPos : IsMinOn (tanPosERealObj (redOneDimA false (reducedLinearMat gradfX X B Q θ))
      (redOneDimB false (reducedLinearMat gradfX X B Q θ))
      (redOneDimC false Q - redOneDimE false Q) (redOneDimD false Q) hRow2
      (redOneDimX false ((blockIndMat B)ᵀ * X)) (redOneDimY false ((blockIndMat B)ᵀ * X)))
      Set.univ tPosRefl)
    (hReflNeg : IsMinOn (tanNegERealObj (redOneDimA false (reducedLinearMat gradfX X B Q θ))
      (redOneDimB false (reducedLinearMat gradfX X B Q θ))
      (redOneDimC false Q - redOneDimE false Q) (redOneDimD false Q) hRow2
      (redOneDimX false ((blockIndMat B)ᵀ * X)) (redOneDimY false ((blockIndMat B)ᵀ * X)))
      Set.univ tNegRefl) :
    ∃ i₀ : Fin 8,
      let Vbar := eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i₀
      Vbar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
        IsMinOn (obcdExactERealObj gradfX hRow X B Q θ)
          (Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) Vbar := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 8))
    (fun i ↦ obcdExactERealObj gradfX hRow X B Q θ
      (eightStiefelCandidates tPosRot tNegRot tPosRefl tNegRefl i)) ⟨0, Finset.mem_univ 0⟩
  exact ⟨i₀, eightStiefelCandidates_mem_stiefelMatrixSet tPosRot tNegRot tPosRefl tNegRefl i₀,
    isMinOn_obcdExactERealObj_of_eight_candidates gradfX φ hRow hRow2 hhRow hhRow2 X B hQ θ
      hRotPos hRotNeg hReflPos hReflNeg (fun i ↦ hmin i (Finset.mem_univ i))⟩

end MatrixToOneD

/-! ### 2. Quartic Criticality Polynomial and Breakpoint Searching Method (`BSM`) -/

section BreakpointSearchingMethod

/-- Quartic criticality polynomial `(d (1 - X²) - 2 w X)² - (b - a X)² (1 + X²)`. -/
noncomputable def smoothTanQuarticPoly (a b w d : ℝ) : Polynomial ℝ :=
  (C d * (1 - X ^ 2) - C (2 * w) * X) ^ 2 - (C b - C a * X) ^ 2 * (1 + X ^ 2)

/-- Evaluation of `smoothTanQuarticPoly` at `t : ℝ`. -/
@[simp] theorem eval_smoothTanQuarticPoly (a b w d t : ℝ) :
    (smoothTanQuarticPoly a b w d).eval t =
      (d * (1 - t ^ 2) - 2 * w * t) ^ 2 - (b - a * t) ^ 2 * (1 + t ^ 2) := by
  unfold smoothTanQuarticPoly; simp

/-- Expanded monomial form of `smoothTanQuarticPoly`. -/
theorem smoothTanQuarticPoly_eq_expanded (a b w d : ℝ) :
    smoothTanQuarticPoly a b w d =
      C (d ^ 2 - b ^ 2) + C (2 * a * b - 4 * d * w) * X +
        C (4 * w ^ 2 - 2 * d ^ 2 - a ^ 2 - b ^ 2) * X ^ 2 +
        C (4 * d * w + 2 * a * b) * X ^ 3 + C (d ^ 2 - a ^ 2) * X ^ 4 := by
  unfold smoothTanQuarticPoly; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring

/-- `smoothTanQuarticPoly a b w d` has `natDegree ≤ 4`. -/
theorem natDegree_smoothTanQuarticPoly_le (a b w d : ℝ) :
    (smoothTanQuarticPoly a b w d).natDegree ≤ 4 := by
  rw [smoothTanQuarticPoly_eq_expanded]
  have hle : ∀ p q : Polynomial ℝ, p.natDegree ≤ 4 → q.natDegree ≤ 4 → (p + q).natDegree ≤ 4 :=
    fun _ _ ↦ natDegree_add_le_of_le
  have hc0 : (C (d ^ 2 - b ^ 2)).natDegree ≤ 4 := (natDegree_C _).le.trans (by decide)
  have hc1 : (C (2 * a * b - 4 * d * w) * X).natDegree ≤ 4 :=
    (natDegree_mul_le.trans (add_le_add (natDegree_C _).le natDegree_X_le)).trans (by decide)
  exact hle _ _ (hle _ _ (hle _ _ (hle _ _ hc0 hc1)
    ((natDegree_C_mul_X_pow_le _ 2).trans (by decide)))
    ((natDegree_C_mul_X_pow_le _ 3).trans (by decide))) (natDegree_C_mul_X_pow_le _ 4)

/-- `smoothTanQuarticPoly a b w d` is `0` iff `a = 0 ∧ b = 0 ∧ w = 0 ∧ d = 0`. -/
theorem smoothTanQuarticPoly_eq_zero_iff (a b w d : ℝ) :
    smoothTanQuarticPoly a b w d = 0 ↔ a = 0 ∧ b = 0 ∧ w = 0 ∧ d = 0 := by
  constructor
  · intro hp
    have hc : ∀ k, (smoothTanQuarticPoly a b w d).coeff k = 0 := fun k ↦ by rw [hp, coeff_zero]
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3; have hc4 := hc 4
    rw [smoothTanQuarticPoly_eq_expanded] at hc0 hc1 hc2 hc3 hc4
    simp only [coeff_add, coeff_C_zero, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C_succ,
      zero_add] at hc0 hc1 hc2 hc3 hc4
    norm_num at hc0 hc1 hc2 hc3 hc4
    have hab : a * b = 0 := by linarith
    have hsq : a ^ 2 = b ^ 2 := by linarith
    have ha4 : a ^ 4 = 0 := by
      calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
        _ = a ^ 2 * b ^ 2 := by rw [hsq]
        _ = (a * b) ^ 2 := by ring
        _ = 0 := by rw [hab, zero_pow two_ne_zero]
    have ha : a = 0 := eq_zero_of_pow_eq_zero ha4; subst ha
    have hd : d = 0 := sq_eq_zero_iff.mp (by rw [zero_pow two_ne_zero, sub_zero] at hc4; exact hc4)
    subst hd
    have hb : b = 0 := sq_eq_zero_iff.mp (by
      rw [zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hc0; exact hc0)
    subst hb
    have hw : w = 0 := sq_eq_zero_iff.mp (by
      simp only [zero_pow two_ne_zero, mul_zero, sub_zero] at hc2; linarith)
    exact ⟨rfl, rfl, hw, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; unfold smoothTanQuarticPoly; simp

/-- `smoothTanQuarticPoly a b w d` has at most 4 distinct real roots. -/
theorem card_roots_smoothTanQuarticPoly_le (a b w d : ℝ) :
    (smoothTanQuarticPoly a b w d).roots.toFinset.card ≤ 4 :=
  (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_smoothTanQuarticPoly_le a b w d))

/-- Away from `(0, 0, 0, 0)`, `roots.toFinset` characterizes roots of `smoothTanQuarticPoly`. -/
theorem mem_roots_smoothTanQuarticPoly_iff {a b w d : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0) (t : ℝ) :
    t ∈ (smoothTanQuarticPoly a b w d).roots.toFinset ↔
      (smoothTanQuarticPoly a b w d).eval t = 0 := by
  have hp0 : smoothTanQuarticPoly a b w d ≠ 0 := fun h0 ↦ by
    rcases (smoothTanQuarticPoly_eq_zero_iff a b w d).mp h0 with ⟨rfl, rfl, rfl, rfl⟩; simp at hne
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]

/-- Finite set of linear crossings `{ -(x i / y i) | i, y i ≠ 0 }`. -/
noncomputable def linearCrossingFinset {m : ℕ} (x y : Fin m → ℝ) : Finset ℝ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0).image fun i ↦ -(x i / y i)

/-- Membership characterization for `linearCrossingFinset`. -/
theorem mem_linearCrossingFinset_iff {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) :
    t ∈ linearCrossingFinset x y ↔ ∃ i : Fin m, y i ≠ 0 ∧ t = -(x i / y i) := by
  classical
  simp only [linearCrossingFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hy, h⟩ ↦ ⟨i, hy, h.symm⟩, fun ⟨i, hy, h⟩ ↦ ⟨i, hy, h.symm⟩⟩

/-- Cardinality bound `(linearCrossingFinset x y).card ≤ m`. -/
theorem card_linearCrossingFinset_le {m : ℕ} (x y : Fin m → ℝ) :
    (linearCrossingFinset x y).card ≤ m := by
  classical exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))

/-! #### 2.1 The `ℓ₀` Tangent Subproblem (`iclr2026_conference.tex:2142–2153`) -/

/-- $\ell_0$ tangent-substituted objective `smoothTanObj + lam * ‖x + t • y‖₀`. -/
noncomputable def l0TanObj {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  smoothTanObj a b w d t + lam * ∑ i : Fin m, if x i + t * y i = 0 then (0 : ℝ) else 1

/-- Definitional expansion of `l0TanObj`. -/
theorem l0TanObj_def {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    l0TanObj a b w d lam x y t =
      smoothTanObj a b w d t + lam * ∑ i : Fin m, if x i + t * y i = 0 then (0 : ℝ) else 1 := by
  unfold l0TanObj; rfl

/-- `tanPosERealObj` with `l0RowPenalty lam` equals `(l0TanObj a b w d lam x y t : EReal)`. -/
theorem tanPosERealObj_l0RowPenalty_eq {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    tanPosERealObj a b w d (l0RowPenalty lam) x y t = (l0TanObj a b w d lam x y t : EReal) := by
  have hinv : 1 / Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
  have hsum : (∑ j : Fin m, if ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) j = 0
        then (0 : ℝ) else 1) = ∑ i : Fin m, if x i + t * y i = 0 then 0 else 1 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_eq_zero, hinv, false_or]
  rw [tanPosERealObj_def, l0RowPenalty_def, l0TanObj_def, smoothTanObj_def, ← EReal.coe_add, hsum]

/-- Constant contribution of `y i = 0` coordinates to `l0TanObj`. -/
noncomputable def l0ZeroSlopeConst {m : ℕ} (lam : ℝ) (x y : Fin m → ℝ) : ℝ :=
  lam * ∑ i : Fin m with y i = 0, if x i = 0 then (0 : ℝ) else 1

/-- Exact `y i = 0` elimination up to `l0ZeroSlopeConst lam x y`. -/
theorem l0TanObj_eq_add_filter {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    l0TanObj a b w d lam x y t = smoothTanObj a b w d t +
      lam * (∑ i : Fin m with y i ≠ 0, if x i + t * y i = 0 then (0 : ℝ) else 1) +
      l0ZeroSlopeConst lam x y := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun i ↦ y i ≠ 0) (fun i ↦ if x i + t * y i = 0 then (0 : ℝ) else 1)).symm
  have hf : (Finset.univ.filter fun i : Fin m ↦ ¬ y i ≠ 0) =
      Finset.univ.filter fun i : Fin m ↦ y i = 0 := by ext i; simp
  have hz : (∑ i : Fin m with y i = 0, if x i + t * y i = 0 then (0 : ℝ) else 1) =
      ∑ i : Fin m with y i = 0, if x i = 0 then (0 : ℝ) else 1 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [l0TanObj_def, l0ZeroSlopeConst, hsplit, hf, hz]; ring

/-- Candidate breakpoint finset for `l0TanObj`: `linearCrossingFinset x y ∪ quartic roots`. -/
noncomputable def l0CandidateFinset {m : ℕ} (a b w d : ℝ) (x y : Fin m → ℝ) : Finset ℝ :=
  linearCrossingFinset x y ∪ (smoothTanQuarticPoly a b w d).roots.toFinset

/-- Cardinality bound `(l0CandidateFinset a b w d x y).card ≤ m + 4`. -/
theorem card_l0CandidateFinset_le {m : ℕ} (a b w d : ℝ) (x y : Fin m → ℝ) :
    (l0CandidateFinset a b w d x y).card ≤ m + 4 :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_linearCrossingFinset_le x y) (card_roots_smoothTanQuarticPoly_le a b w d))

/-- Optimality membership for `l0TanObj`. -/
theorem mem_l0_candidates_of_isLocalMin {m : ℕ} {a b w d lam : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (hmin : IsLocalMin (l0TanObj a b w d lam x y) t₀) :
    (∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)) ∨
      (smoothTanQuarticPoly a b w d).eval t₀ = 0 := by
  by_cases hcross : ∃ i : Fin m, y i ≠ 0 ∧ x i + t₀ * y i = 0
  · rcases hcross with ⟨i, hy, hz⟩; exact Or.inl ⟨i, hy, (breakpoint_linear_eq_zero_iff hy).mp hz⟩
  · right; push Not at hcross
    have hall : ∀ᶠ t in nhds t₀, ∀ i : Fin m, y i ≠ 0 → x i + t * y i ≠ 0 := by
      classical
      rw [Filter.eventually_all]; intro i
      by_cases hy : y i ≠ 0
      · exact ((show ContinuousAt (fun t : ℝ ↦ x i + t * y i) t₀ by fun_prop).eventually_ne
          (hcross i hy)).mono fun _ ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ h ↦ (hy h).elim
    let c₀ : ℝ := lam * (∑ i : Fin m with y i ≠ 0, (1 : ℝ)) + l0ZeroSlopeConst lam x y
    have hev : l0TanObj a b w d lam x y =ᶠ[nhds t₀] fun t ↦ smoothTanObj a b w d t + c₀ :=
      hall.mono fun t ht ↦ by
        rw [l0TanObj_eq_add_filter, Finset.sum_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h0 ↦ (ht i (Finset.mem_filter.mp hi).2 h0).elim]; ring
    have hmin_sm : IsLocalMin (fun t ↦ smoothTanObj a b w d t + c₀) t₀ := by
      change ∀ᶠ t in nhds t₀, smoothTanObj a b w d t₀ + c₀ ≤ smoothTanObj a b w d t + c₀
      have := hev.eq_of_nhds; filter_upwards [hmin, hev] with t ht hteq; linarith
    have h1 := hasDerivAt_smoothTanObj a b w d t₀
    rw [eval_smoothTanQuarticPoly]; exact quartic_eq_zero_of_deriv_smoothTanObj_eq_zero
      (by rw [h1.deriv, ← (h1.add_const c₀).deriv]; exact hmin_sm.deriv_eq_zero)

/-- Global minimality membership for `l0TanObj`. -/
theorem mem_l0_candidates_of_isMinOn {m : ℕ} {a b w d lam : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (hmin : IsMinOn (l0TanObj a b w d lam x y) Set.univ t₀) :
    (∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)) ∨
      (smoothTanQuarticPoly a b w d).eval t₀ = 0 :=
  mem_l0_candidates_of_isLocalMin (hmin.isLocalMin Filter.univ_mem)

/-- When `(a, b, w, d) ≠ 0`, every local minimizer of `l0TanObj` lies in `l0CandidateFinset`. -/
theorem mem_l0CandidateFinset_of_isLocalMin {m : ℕ} {a b w d lam : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0) {x y : Fin m → ℝ} {t₀ : ℝ}
    (hmin : IsLocalMin (l0TanObj a b w d lam x y) t₀) :
    t₀ ∈ l0CandidateFinset a b w d x y := by
  rcases mem_l0_candidates_of_isLocalMin hmin with hlin | hq
  · exact Finset.mem_union_left _ ((mem_linearCrossingFinset_iff x y t₀).mpr hlin)
  · exact Finset.mem_union_right _ ((mem_roots_smoothTanQuarticPoly_iff hne t₀).mpr hq)

/-! #### 2.2 The `ℓ₁` Tangent Subproblem (`iclr2026_conference.tex:2162–2169`) -/

/-- $\ell_1$ tangent-substituted objective `smoothTanObj + lam * ‖x + t • y‖₁ / √(1 + t²)`. -/
noncomputable def l1TanObj {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  smoothTanObj a b w d t + lam * (∑ i : Fin m, |x i + t * y i|) / Real.sqrt (1 + t ^ 2)

/-- Definitional expansion of `l1TanObj`. -/
theorem l1TanObj_def {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    l1TanObj a b w d lam x y t =
      smoothTanObj a b w d t + lam * (∑ i : Fin m, |x i + t * y i|) / Real.sqrt (1 + t ^ 2) := by
  unfold l1TanObj; rfl

/-- `tanPosERealObj` with `l1RowPenalty lam` equals `(l1TanObj a b w d lam x y t : EReal)`. -/
theorem tanPosERealObj_l1RowPenalty_eq {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    tanPosERealObj a b w d (l1RowPenalty lam) x y t = (l1TanObj a b w d lam x y t : EReal) := by
  rw [tanPosERealObj_def, l1RowPenalty_def, l1TanObj_def, smoothTanObj_def, ← EReal.coe_add]
  congr 1; have hinv_pos : 0 < 1 / Real.sqrt (1 + t ^ 2) := by positivity
  rw [show (∑ j : Fin m, |((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y)) j|) =
      (1 / Real.sqrt (1 + t ^ 2)) * ∑ j : Fin m, |x j + t * y j| by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_pos hinv_pos]]; ring

/-- Folding constant `lam * ∑ i with y i = 0, |x i|` absorbed into `a` in the $\ell_1$ case. -/
noncomputable def l1ZeroSlopeFoldConst {m : ℕ} (lam : ℝ) (x y : Fin m → ℝ) : ℝ :=
  lam * ∑ i : Fin m with y i = 0, |x i|

/-- Exact `y i = 0` folding for `l1TanObj`: coordinates with `y i = 0` fold into `a`. -/
theorem l1TanObj_eq_fold_zero_slope {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    l1TanObj a b w d lam x y t = smoothTanObj (a + l1ZeroSlopeFoldConst lam x y) b w d t +
      lam * (∑ i : Fin m with y i ≠ 0, |x i + t * y i|) / Real.sqrt (1 + t ^ 2) := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun i ↦ y i ≠ 0) (fun i ↦ |x i + t * y i|)).symm
  have hf : (Finset.univ.filter fun i : Fin m ↦ ¬ y i ≠ 0) =
      Finset.univ.filter fun i : Fin m ↦ y i = 0 := by ext i; simp
  have hz : (∑ i : Fin m with y i = 0, |x i + t * y i|) = ∑ i : Fin m with y i = 0, |x i| :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [l1TanObj_def, smoothTanObj_def, smoothTanObj_def, l1ZeroSlopeFoldConst, hsplit, hf, hz]; ring

/-- Counterexample refuting naive removal of `y i = 0` terms in $\ell_1$
(`iclr2026_conference.tex:2136`). -/
theorem counterexample_l1_drop_zero_slope :
    let x : Fin 1 → ℝ := ![1]; let y : Fin 1 → ℝ := ![0]
    let x0 : Fin 0 → ℝ := Fin.elim0; let y0 : Fin 0 → ℝ := Fin.elim0
    IsMinOn (l1TanObj 0 0 (-1) 0 10 x0 y0) Set.univ 0 ∧
    (∀ t : ℝ, t ≠ 0 → l1TanObj 0 0 (-1) 0 10 x0 y0 0 < l1TanObj 0 0 (-1) 0 10 x0 y0 t) ∧
    l1TanObj 0 0 (-1) 0 10 x y 3 < l1TanObj 0 0 (-1) 0 10 x y 0 ∧
    ¬ IsMinOn (l1TanObj 0 0 (-1) 0 10 x y) Set.univ 0 := by
  intro x y x0 y0
  have hdrop : ∀ t, l1TanObj 0 0 (-1) 0 10 x0 y0 t = -1 / (1 + t ^ 2) := fun t ↦ by
    simp [l1TanObj_def, smoothTanObj_def]
  have hstrict : ∀ t ≠ 0, l1TanObj 0 0 (-1) 0 10 x0 y0 0 < l1TanObj 0 0 (-1) 0 10 x0 y0 t :=
    fun t ht ↦ by
      rw [hdrop, hdrop]; have hpos : 0 < 1 + t ^ 2 := by positivity
      norm_num; rw [neg_div, neg_lt_neg_iff, div_lt_one hpos]; nlinarith [sq_pos_of_ne_zero ht]
  have hmin0 : IsMinOn (l1TanObj 0 0 (-1) 0 10 x0 y0) Set.univ 0 := fun t _ ↦
    (eq_or_ne t 0).elim (fun h ↦ h ▸ le_rfl) fun ht ↦ (hstrict t ht).le
  have hlt3 : l1TanObj 0 0 (-1) 0 10 x y 3 < l1TanObj 0 0 (-1) 0 10 x y 0 := by
    rw [show l1TanObj 0 0 (-1) 0 10 x y 0 = 9 by
        simp [l1TanObj_def, smoothTanObj_def, x, y]; norm_num,
      show l1TanObj 0 0 (-1) 0 10 x y 3 = -1 / 10 + 10 / Real.sqrt 10 by
        simp [l1TanObj_def, smoothTanObj_def, x, y]; norm_num]
    have hsq : (3 : ℝ) < Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hdiv : 10 / Real.sqrt 10 < 10 / 3 :=
      (div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)).mpr (by linarith)
    linarith
  exact ⟨hmin0, hstrict, hlt3, fun hmin ↦ by
    have hle := hmin (Set.mem_univ 3)
    change l1TanObj 0 0 (-1) 0 10 x y 0 ≤ l1TanObj 0 0 (-1) 0 10 x y 3 at hle; linarith⟩

/-- Sign vector `o_i(t) ∈ {-1, 0, 1}` of `x + t • y`. -/
noncomputable def l1SignVec {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ if x i + t * y i = 0 then 0 else if 0 < x i + t * y i then 1 else -1

/-- Every entry of `l1SignVec x y t` lies in `{-1, 0, 1}` and satisfies
`|x i + t * y i| = l1SignVec x y t i * (x i + t * y i)`. -/
theorem l1SignVec_spec {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    l1SignVec x y t i ∈ ({-1, 0, 1} : Set ℝ) ∧
      |x i + t * y i| = l1SignVec x y t i * (x i + t * y i) := by
  dsimp only [l1SignVec]; by_cases hz : x i + t * y i = 0
  · simp [hz]
  · by_cases hp : 0 < x i + t * y i
    · simp [hz, hp, abs_of_pos hp]
    · simp [hz, hp, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hz)]

private lemma l1TanObj_eq_smoothTanObj_of_signs {m : ℕ} (a b w d lam : ℝ)
    {x y o : Fin m → ℝ} {t : ℝ} (hsgn : ∀ i : Fin m, |x i + t * y i| = o i * (x i + t * y i)) :
    l1TanObj a b w d lam x y t =
      smoothTanObj (a + lam * dotProduct o x) (b + lam * dotProduct o y) w d t := by
  have h1 : ∀ i : Fin m, |x i + t * y i| = o i * x i + t * (o i * y i) :=
    fun i ↦ (hsgn i).trans (by ring)
  rw [l1TanObj_def, smoothTanObj_def, smoothTanObj_def,
    show (∑ i : Fin m, |x i + t * y i|) = dotProduct o x + t * dotProduct o y by
      simp_rw [dotProduct, h1, Finset.sum_add_distrib, ← Finset.mul_sum]]; ring

/-- On any preconnected open set `I` disjoint from `linearCrossingFinset x y`, `l1TanObj` agrees
with `smoothTanObj (a + lam * (o ⬝ᵥ x)) (b + lam * (o ⬝ᵥ y)) w d` for a constant sign vector
`o`, yielding the open-interval derivative identity (`iclr2026_conference.tex:2169`). -/
theorem hasDerivAt_l1TanObj_on_open {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hI_disj : ∀ t ∈ I, t ∉ linearCrossingFinset x y) :
    ∃ o : Fin m → ℝ,
      (∀ i, o i ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ t ∈ I, l1TanObj a b w d lam x y t =
        smoothTanObj (a + lam * dotProduct o x) (b + lam * dotProduct o y) w d t) ∧
      (∀ t ∈ I, HasDerivAt (l1TanObj a b w d lam x y)
        (((b + lam * dotProduct o y - (a + lam * dotProduct o x) * t) * Real.sqrt (1 + t ^ 2) +
          (d * (1 - t ^ 2) - 2 * w * t)) / (1 + t ^ 2) ^ 2) t) ∧
      (∀ t ∈ I, deriv (l1TanObj a b w d lam x y) t = 0 ↔
        (a * t - b) * Real.sqrt (1 + t ^ 2) -
          lam * Real.sqrt (1 + t ^ 2) * dotProduct o (y - t • x) =
          d * (1 - t ^ 2) - 2 * w * t) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  let o := l1SignVec x y t₀
  have ho_eq : ∀ t ∈ I, ∀ i : Fin m, |x i + t * y i| = o i * (x i + t * y i) := fun t ht i ↦ by
    by_cases hy : y i = 0
    · simpa [hy] using (l1SignVec_spec x y t₀ i).2
    · have hno0 : ∀ s ∈ I, x i + s * y i ≠ 0 := fun s hs h0 ↦ hI_disj s hs
        ((mem_linearCrossingFinset_iff x y s).mpr ⟨i, hy, (breakpoint_linear_eq_zero_iff hy).mp h0⟩)
      have hne := hno0 t₀ ht₀; have hc : ContinuousOn (fun s : ℝ ↦ x i + s * y i) I := by fun_prop
      have hsame : (x i + t₀ * y i < 0 → x i + t * y i < 0) ∧
          (0 < x i + t₀ * y i → 0 < x i + t * y i) :=
        ⟨fun hlt0 ↦ lt_of_not_ge fun hge ↦
          let ⟨s, hs, hs0⟩ := hI_conn.intermediate_value₂ ht₀ ht hc continuousOn_const hlt0.le hge
          hno0 s hs (by linarith),
         fun hgt0 ↦ lt_of_not_ge fun hle ↦
          let ⟨s, hs, hs0⟩ := hI_conn.intermediate_value₂ ht ht₀ hc continuousOn_const hle hgt0.le
          hno0 s hs (by linarith)⟩
      rcases lt_or_gt_of_ne hne with hlt0 | hgt0
      · rw [show o i = -1 by simp [o, l1SignVec, hne, hlt0.not_gt], abs_of_neg (hsame.1 hlt0)]; ring
      · rw [show o i = 1 by simp [o, l1SignVec, hne, hgt0], abs_of_pos (hsame.2 hgt0)]; ring
  let a' := a + lam * dotProduct o x; let b' := b + lam * dotProduct o y
  have hfun_eq : ∀ t ∈ I, l1TanObj a b w d lam x y t = smoothTanObj a' b' w d t :=
    fun t ht ↦ l1TanObj_eq_smoothTanObj_of_signs a b w d lam (ho_eq t ht)
  have hderiv : ∀ t ∈ I, HasDerivAt (l1TanObj a b w d lam x y)
      (((b' - a' * t) * Real.sqrt (1 + t ^ 2) + (d * (1 - t ^ 2) - 2 * w * t)) /
        (1 + t ^ 2) ^ 2) t := fun t ht ↦
    (hasDerivAt_smoothTanObj a' b' w d t).congr_of_eventuallyEq
      (Filter.Eventually.mono (hI_open.mem_nhds ht) fun s hs ↦ hfun_eq s hs)
  refine ⟨o, fun i ↦ (l1SignVec_spec x y t₀ i).1, hfun_eq, hderiv, fun t ht ↦ ?_⟩
  rw [(hderiv t ht).deriv, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (by positivity))]
  have h1 : ∀ i : Fin m, o i * (y i - t * x i) = o i * y i - t * (o i * x i) := fun _ ↦ by ring
  have hdot : dotProduct o (y - t • x) = dotProduct o y - t * dotProduct o x := by
    simp_rw [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hid : (b' - a' * t) * Real.sqrt (1 + t ^ 2) = -((a * t - b) * Real.sqrt (1 + t ^ 2) -
      lam * Real.sqrt (1 + t ^ 2) * dotProduct o (y - t • x)) := by
    dsimp only [a', b']; rw [hdot]; ring
  rw [hid]; constructor <;> intro h <;> linarith

private lemma signVec_eq_of_lt_iff {m : ℕ} {x y : Fin m → ℝ} {t ξ : ℝ}
    (ht : t ∉ linearCrossingFinset x y) (hξ : ξ ∉ linearCrossingFinset x y)
    (hord : ∀ c ∈ linearCrossingFinset x y, c < t ↔ c < ξ) :
    l1SignVec x y t = l1SignVec x y ξ := by
  ext i; by_cases hy : y i = 0
  · simp [l1SignVec, hy]
  · have hcm : -(x i / y i) ∈ linearCrossingFinset x y :=
      (mem_linearCrossingFinset_iff x y _).mpr ⟨i, hy, rfl⟩
    have hco := hord (-(x i / y i)) hcm
    have hnet : x i + t * y i ≠ 0 := fun h0 ↦ ht ((breakpoint_linear_eq_zero_iff hy).mp h0 ▸ hcm)
    have hneξ : x i + ξ * y i ≠ 0 := fun h0 ↦ hξ ((breakpoint_linear_eq_zero_iff hy).mp h0 ▸ hcm)
    have hlt_iff : t < -(x i / y i) ↔ ξ < -(x i / y i) :=
      ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ by linarith [hco.mpr h]) fun h ↦ hξ (h ▸ hcm),
       fun _ ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ by linarith [hco.mp h]) fun h ↦ ht (h ▸ hcm)⟩
    rcases lt_or_gt_of_ne hy with hy_n | hy_p
    · have hpos : ∀ u, 0 < x i + u * y i ↔ u < -(x i / y i) := fun u ↦ by
        rw [show -(x i / y i) = x i / (-y i) by ring, lt_div_iff₀ (neg_pos.mpr hy_n)]
        constructor <;> intro h <;> linarith
      simp [l1SignVec, hnet, hneξ, hpos, hlt_iff]
    · have hpos : ∀ u, 0 < x i + u * y i ↔ -(x i / y i) < u := fun u ↦ by
        rw [← neg_div, div_lt_iff₀ hy_p]; constructor <;> intro h <;> linarith
      simp [l1SignVec, hnet, hneξ, hpos, hco]

private noncomputable def l1IntervalRep {m : ℕ} (x y : Fin m → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, t ∉ linearCrossingFinset x y ∧
      ((linearCrossingFinset x y).filter (· < t)).card = k then h.choose else 0

private lemma l1IntervalRep_spec {m : ℕ} {x y : Fin m → ℝ} {k : ℕ}
    (hex : ∃ t : ℝ, t ∉ linearCrossingFinset x y ∧
      ((linearCrossingFinset x y).filter (· < t)).card = k) :
    l1IntervalRep x y k ∉ linearCrossingFinset x y ∧
      ((linearCrossingFinset x y).filter (· < l1IntervalRep x y k)).card = k := by
  classical
  have heq : l1IntervalRep x y k = hex.choose := by
    dsimp only [l1IntervalRep]; split_ifs; rfl
  simpa only [heq] using hex.choose_spec

/-- Candidate breakpoint finset for `l1TanObj` (`card ≤ m + 4 * (m + 1)`). -/
noncomputable def l1CandidateFinset {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) : Finset ℝ :=
  linearCrossingFinset x y ∪
    (Finset.range ((linearCrossingFinset x y).card + 1)).biUnion fun k ↦
      let o := l1SignVec x y (l1IntervalRep x y k)
      (smoothTanQuarticPoly
        (a + lam * dotProduct o x) (b + lam * dotProduct o y) w d).roots.toFinset

/-- Cardinality bound `(l1CandidateFinset a b w d lam x y).card ≤ m + 4 * (m + 1)`. -/
theorem card_l1CandidateFinset_le {m : ℕ} (a b w d lam : ℝ) (x y : Fin m → ℝ) :
    (l1CandidateFinset a b w d lam x y).card ≤ m + 4 * (m + 1) := by
  classical
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_linearCrossingFinset_le x y) ?_)
  exact (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦
    card_roots_smoothTanQuarticPoly_le _ _ _ _).trans (by
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm _ 4] using
      Nat.mul_le_mul_left 4 (Nat.add_le_add_right (card_linearCrossingFinset_le x y) 1)))

/-- Optimality membership for `l1TanObj`. -/
theorem mem_l1_candidates_of_isLocalMin {m : ℕ} {a b w d lam : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (hmin : IsLocalMin (l1TanObj a b w d lam x y) t₀) :
    (∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)) ∨
      (smoothTanQuarticPoly
        (a + lam * dotProduct (l1SignVec x y t₀) x)
        (b + lam * dotProduct (l1SignVec x y t₀) y) w d).eval t₀ = 0 := by
  by_cases hcross : t₀ ∈ linearCrossingFinset x y
  · exact Or.inl ((mem_linearCrossingFinset_iff x y t₀).mp hcross)
  · right; let o := l1SignVec x y t₀
    have hall : ∀ᶠ t in nhds t₀, ∀ i : Fin m, |x i + t * y i| = o i * (x i + t * y i) := by
      classical
      rw [Filter.eventually_all]; intro i
      by_cases hy : y i = 0
      · exact Filter.Eventually.of_forall fun _ ↦ by simpa [o, hy] using (l1SignVec_spec x y t₀ i).2
      · have hne0 : x i + t₀ * y i ≠ 0 := fun h0 ↦ hcross ((mem_linearCrossingFinset_iff x y t₀).mpr
          ⟨i, hy, (breakpoint_linear_eq_zero_iff hy).mp h0⟩)
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact ((show ContinuousAt (fun t : ℝ ↦ x i + t * y i) t₀ by fun_prop).eventually
            (isOpen_Iio.mem_nhds hlt)).mono fun t ht ↦ by
              rw [show o i = -1 by simp [o, l1SignVec, hne0, hlt.not_gt], abs_of_neg ht]; ring
        · exact ((show ContinuousAt (fun t : ℝ ↦ x i + t * y i) t₀ by fun_prop).eventually
            (isOpen_Ioi.mem_nhds hgt)).mono fun t ht ↦ by
              rw [show o i = 1 by simp [o, l1SignVec, hne0, hgt], abs_of_pos ht]; ring
    let a' := a + lam * dotProduct o x; let b' := b + lam * dotProduct o y
    have hev : l1TanObj a b w d lam x y =ᶠ[nhds t₀] smoothTanObj a' b' w d :=
      hall.mono fun t ht ↦ l1TanObj_eq_smoothTanObj_of_signs a b w d lam ht
    have hmin_sm : IsLocalMin (smoothTanObj a' b' w d) t₀ := by
      change ∀ᶠ t in nhds t₀, smoothTanObj a' b' w d t₀ ≤ smoothTanObj a' b' w d t
      have := hev.eq_of_nhds; filter_upwards [hmin, hev] with t ht hteq; linarith
    rw [eval_smoothTanQuarticPoly]
    exact quartic_eq_zero_of_deriv_smoothTanObj_eq_zero hmin_sm.deriv_eq_zero

/-- Global minimality membership for `l1TanObj`. -/
theorem mem_l1_candidates_of_isMinOn {m : ℕ} {a b w d lam : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (hmin : IsMinOn (l1TanObj a b w d lam x y) Set.univ t₀) :
    (∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)) ∨
      (smoothTanQuarticPoly
        (a + lam * dotProduct (l1SignVec x y t₀) x)
        (b + lam * dotProduct (l1SignVec x y t₀) y) w d).eval t₀ = 0 :=
  mem_l1_candidates_of_isLocalMin (hmin.isLocalMin Filter.univ_mem)

/-- Under the exact quartic non-degeneracy hypothesis on `t₀`'s sign interval
(`a + lam * (o ⬝ᵥ x) ≠ 0 ∨ b + lam * (o ⬝ᵥ y) ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0` for `o = l1SignVec x y t₀`),
every local minimizer of `l1TanObj` lies in `l1CandidateFinset`
(`iclr2026_conference.tex:2169`). -/
theorem mem_l1CandidateFinset_of_isLocalMin {m : ℕ} {a b w d lam : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (hne₀ : a + lam * dotProduct (l1SignVec x y t₀) x ≠ 0 ∨
      b + lam * dotProduct (l1SignVec x y t₀) y ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0)
    (hmin : IsLocalMin (l1TanObj a b w d lam x y) t₀) :
    t₀ ∈ l1CandidateFinset a b w d lam x y := by
  classical
  by_cases ht₀ : t₀ ∈ linearCrossingFinset x y
  · exact Finset.mem_union_left _ ht₀
  · have hq := (mem_l1_candidates_of_isLocalMin hmin).resolve_left
      (mt (mem_linearCrossingFinset_iff x y t₀).mpr ht₀)
    let S := linearCrossingFinset x y; let k := (S.filter (· < t₀)).card
    let ξ := l1IntervalRep x y k
    obtain ⟨hξ_not, hξ_card⟩ := l1IntervalRep_spec (x := x) (y := y) (k := k) ⟨t₀, ht₀, rfl⟩
    have hsub : ∀ u v : ℝ, u ≤ v → S.filter (· < u) ⊆ S.filter (· < v) := fun _ _ huv _ hc ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hc).2 huv⟩
    have hfeq : S.filter (· < t₀) = S.filter (· < ξ) := (le_total t₀ ξ).elim
      (fun h ↦ Finset.eq_of_subset_of_card_le (hsub _ _ h) (by rw [hξ_card]))
      fun h ↦ (Finset.eq_of_subset_of_card_le (hsub _ _ h) (by rw [hξ_card])).symm
    have hsign := signVec_eq_of_lt_iff ht₀ hξ_not fun c hc ↦ by
      dsimp only [S, ξ] at hfeq
      simpa only [Finset.mem_filter, hc, true_and] using Finset.ext_iff.mp hfeq c
    have hne : a + lam * dotProduct (l1SignVec x y ξ) x ≠ 0 ∨
        b + lam * dotProduct (l1SignVec x y ξ) y ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0 := by
      rw [← hsign]; exact hne₀
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), ?_⟩)
    rw [mem_roots_smoothTanQuarticPoly_iff hne]; dsimp only [ξ] at hsign ⊢; rwa [← hsign]

/-! #### 2.3 The Nonnegativity Indicator Tangent Subproblem (`iclr2026_conference.tex:2172–2178`) -/

/-- Feasible set `{t : ℝ | ∀ i, 0 ≤ x i + t * y i}` for `nonnegRowIndicator`. -/
def nonnegFeasibleSet {m : ℕ} (x y : Fin m → ℝ) : Set ℝ :=
  {t : ℝ | ∀ i : Fin m, 0 ≤ x i + t * y i}

/-- Definitional expansion of `nonnegFeasibleSet`. -/
theorem nonnegFeasibleSet_def {m : ℕ} (x y : Fin m → ℝ) :
    nonnegFeasibleSet x y = {t : ℝ | ∀ i : Fin m, 0 ≤ x i + t * y i} := by
  unfold nonnegFeasibleSet; rfl

/-- `tanPosERealObj` with `nonnegRowIndicator` equals
`(smoothTanObj a b w d t : EReal) + charIndicator (nonnegFeasibleSet x y) t`. -/
theorem tanPosERealObj_nonnegRowIndicator_eq {m : ℕ} (a b w d : ℝ) (x y : Fin m → ℝ) (t : ℝ) :
    tanPosERealObj a b w d nonnegRowIndicator x y t = (smoothTanObj a b w d t : EReal) +
      VariationalAnalysis.charIndicator (nonnegFeasibleSet x y) t := by
  rw [tanPosERealObj_def, nonnegRowIndicator_def, smoothTanObj_def]
  have hinv_pos : 0 < 1 / Real.sqrt (1 + t ^ 2) := by positivity
  have hmem_iff : ((1 / Real.sqrt (1 + t ^ 2)) • (x + t • y) ∈
      {z : Fin m → ℝ | ∀ j, 0 ≤ z j}) ↔ t ∈ nonnegFeasibleSet x y := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_nonneg_iff_of_pos_left hinv_pos, nonnegFeasibleSet_def]
  by_cases ht : t ∈ nonnegFeasibleSet x y
  · rw [VariationalAnalysis.charIndicator_of_mem (hmem_iff.mpr ht),
      VariationalAnalysis.charIndicator_of_mem ht]
  · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mp ht),
      VariationalAnalysis.charIndicator_of_notMem ht]

/-- Positive-slope coordinate set `I = {i | 0 < y i}`. -/
noncomputable def posSlopeFinset {m : ℕ} (y : Fin m → ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ 0 < y i

/-- Negative-slope coordinate set `J = {i | y i < 0}`. -/
noncomputable def negSlopeFinset {m : ℕ} (y : Fin m → ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ y i < 0

@[simp] theorem mem_posSlopeFinset {m : ℕ} {y : Fin m → ℝ} {i : Fin m} :
    i ∈ posSlopeFinset y ↔ 0 < y i := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

@[simp] theorem mem_negSlopeFinset {m : ℕ} {y : Fin m → ℝ} {i : Fin m} :
    i ∈ negSlopeFinset y ↔ y i < 0 := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- Lower bound `lb = max_{i ∈ I} (-x i / y i)` when `I = {i | 0 < y i}` is nonempty. -/
noncomputable def nonnegLB {m : ℕ} (x y : Fin m → ℝ) (hI : (posSlopeFinset y).Nonempty) : ℝ :=
  (posSlopeFinset y).sup' hI fun i ↦ -(x i / y i)

/-- Upper bound `ub = min_{i ∈ J} (-x i / y i)` when `J = {i | y i < 0}` is nonempty. -/
noncomputable def nonnegUB {m : ℕ} (x y : Fin m → ℝ) (hJ : (negSlopeFinset y).Nonempty) : ℝ :=
  (negSlopeFinset y).inf' hJ fun i ↦ -(x i / y i)

/-- Universal membership characterization of `nonnegFeasibleSet x y` across all sign cases. -/
theorem mem_nonnegFeasibleSet_iff {m : ℕ} (x y : Fin m → ℝ) (t : ℝ) :
    t ∈ nonnegFeasibleSet x y ↔
      (∀ i : Fin m, y i = 0 → 0 ≤ x i) ∧
      (∀ hI : (posSlopeFinset y).Nonempty, nonnegLB x y hI ≤ t) ∧
      (∀ hJ : (negSlopeFinset y).Nonempty, t ≤ nonnegUB x y hJ) := by
  rw [nonnegFeasibleSet_def, Set.mem_ofPred_eq, nonneg_add_mul_iff_bounds]
  exact ⟨fun ⟨hz, hp, hn⟩ ↦ ⟨hz,
      fun hI ↦ Finset.sup'_le hI _ fun i hi ↦ hp i (mem_posSlopeFinset.mp hi),
      fun hJ ↦ Finset.le_inf' hJ _ fun i hi ↦ hn i (mem_negSlopeFinset.mp hi)⟩,
    fun ⟨hz, hp, hn⟩ ↦ ⟨hz,
      fun i hy ↦ (Finset.le_sup' (fun j ↦ -(x j / y j)) (mem_posSlopeFinset.mpr hy)).trans
        (hp ⟨i, mem_posSlopeFinset.mpr hy⟩),
      fun i hy ↦ (hn ⟨i, mem_negSlopeFinset.mpr hy⟩).trans
        (Finset.inf'_le (fun j ↦ -(x j / y j)) (mem_negSlopeFinset.mpr hy))⟩⟩

/-- Case 1 (both `I` and `J` nonempty): `nonnegFeasibleSet x y = Icc lb ub`. -/
theorem nonnegFeasibleSet_eq_Icc {m : ℕ} {x y : Fin m → ℝ} (hz : ∀ i : Fin m, y i = 0 → 0 ≤ x i)
    (hI : (posSlopeFinset y).Nonempty) (hJ : (negSlopeFinset y).Nonempty) :
    nonnegFeasibleSet x y = Set.Icc (nonnegLB x y hI) (nonnegUB x y hJ) :=
  Set.ext fun t ↦ (mem_nonnegFeasibleSet_iff x y t).trans
    ⟨fun ⟨_, hp, hn⟩ ↦ ⟨hp hI, hn hJ⟩, fun ⟨hl, hu⟩ ↦ ⟨hz, fun _ ↦ hl, fun _ ↦ hu⟩⟩

/-- Case 2 (`I` nonempty, `J` empty): `nonnegFeasibleSet x y = Ici lb`. -/
theorem nonnegFeasibleSet_eq_Ici {m : ℕ} {x y : Fin m → ℝ} (hz : ∀ i : Fin m, y i = 0 → 0 ≤ x i)
    (hI : (posSlopeFinset y).Nonempty) (hJ : negSlopeFinset y = ∅) :
    nonnegFeasibleSet x y = Set.Ici (nonnegLB x y hI) :=
  Set.ext fun t ↦ (mem_nonnegFeasibleSet_iff x y t).trans
    ⟨fun ⟨_, hp, _⟩ ↦ hp hI, fun hl ↦ ⟨hz, fun _ ↦ hl, fun hne ↦ by simp [hJ] at hne⟩⟩

/-- Case 3 (`I` empty, `J` nonempty): `nonnegFeasibleSet x y = Iic ub`. -/
theorem nonnegFeasibleSet_eq_Iic {m : ℕ} {x y : Fin m → ℝ} (hz : ∀ i : Fin m, y i = 0 → 0 ≤ x i)
    (hI : posSlopeFinset y = ∅) (hJ : (negSlopeFinset y).Nonempty) :
    nonnegFeasibleSet x y = Set.Iic (nonnegUB x y hJ) :=
  Set.ext fun t ↦ (mem_nonnegFeasibleSet_iff x y t).trans
    ⟨fun ⟨_, _, hn⟩ ↦ hn hJ, fun hu ↦ ⟨hz, fun hne ↦ by simp [hI] at hne, fun _ ↦ hu⟩⟩

/-- Case 4 (both `I` and `J` empty): `nonnegFeasibleSet x y = Set.univ`. -/
theorem nonnegFeasibleSet_eq_univ {m : ℕ} {x y : Fin m → ℝ} (hz : ∀ i : Fin m, y i = 0 → 0 ≤ x i)
    (hI : posSlopeFinset y = ∅) (hJ : negSlopeFinset y = ∅) :
    nonnegFeasibleSet x y = Set.univ :=
  Set.ext fun t ↦ (mem_nonnegFeasibleSet_iff x y t).trans
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨hz, fun h ↦ by simp [hI] at h, fun h ↦ by simp [hJ] at h⟩⟩

/-- Empty-domain detection when `∃ i, y i = 0 ∧ x i < 0`. -/
theorem nonnegFeasibleSet_eq_empty_of_zero_slope_neg {m : ℕ} (a b w d : ℝ) {x y : Fin m → ℝ}
    (hneg : ∃ i : Fin m, y i = 0 ∧ x i < 0) :
    nonnegFeasibleSet x y = ∅ ∧
      ∀ t : ℝ, tanPosERealObj a b w d nonnegRowIndicator x y t = ⊤ := by
  have hem : nonnegFeasibleSet x y = ∅ := by
    ext t; simp only [Set.mem_empty_iff_false, iff_false, mem_nonnegFeasibleSet_iff]
    rintro ⟨hz, _⟩; rcases hneg with ⟨i, hy, hx⟩; linarith [hz i hy]
  exact ⟨hem, fun t ↦ by simp [tanPosERealObj_nonnegRowIndicator_eq, hem]⟩

/-- Empty-domain detection when `nonnegUB x y hJ < nonnegLB x y hI` (`lb > ub`). -/
theorem nonnegFeasibleSet_eq_empty_of_ub_lt_lb {m : ℕ} (a b w d : ℝ) {x y : Fin m → ℝ}
    {hI : (posSlopeFinset y).Nonempty} {hJ : (negSlopeFinset y).Nonempty}
    (hlt : nonnegUB x y hJ < nonnegLB x y hI) :
    nonnegFeasibleSet x y = ∅ ∧
      ∀ t : ℝ, tanPosERealObj a b w d nonnegRowIndicator x y t = ⊤ := by
  have hem : nonnegFeasibleSet x y = ∅ := by
    ext t; simp only [Set.mem_empty_iff_false, iff_false, mem_nonnegFeasibleSet_iff]
    rintro ⟨_, hp, hn⟩; linarith [hp hI, hn hJ]
  exact ⟨hem, fun t ↦ by simp [tanPosERealObj_nonnegRowIndicator_eq, hem]⟩

/-- Clamping onto `[lb, ub]`: `clampInterval lb ub t = min ub (max t lb)`. -/
def clampInterval (lb ub t : ℝ) : ℝ := min ub (max t lb)

/-- For `lb ≤ ub`, `clampInterval lb ub t ∈ Set.Icc lb ub`. -/
theorem clampInterval_mem_Icc {lb ub : ℝ} (hle : lb ≤ ub) (t : ℝ) :
    clampInterval lb ub t ∈ Set.Icc lb ub :=
  ⟨le_min hle (le_max_right t lb), min_le_left ub (max t lb)⟩

/-- On `Set.Icc lb ub`, `clampInterval lb ub t = t`. -/
theorem clampInterval_eq_self {lb ub t : ℝ} (ht : t ∈ Set.Icc lb ub) :
    clampInterval lb ub t = t := by
  rw [clampInterval, max_eq_left ht.1, min_eq_right ht.2]

/-- Candidate breakpoint finset for bounded `nonneg`: `{lb, ub} ∪ clamped quartic roots`. -/
noncomputable def nonnegCandidateFinset (a b w d lb ub : ℝ) : Finset ℝ :=
  {lb, ub} ∪ (smoothTanQuarticPoly a b w d).roots.toFinset.image (clampInterval lb ub)

/-- Cardinality bound `(nonnegCandidateFinset a b w d lb ub).card ≤ 6`. -/
theorem card_nonnegCandidateFinset_le (a b w d lb ub : ℝ) :
    (nonnegCandidateFinset a b w d lb ub).card ≤ 6 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two
    (Finset.card_image_le.trans (card_roots_smoothTanQuarticPoly_le a b w d)))

private lemma continuous_smoothTanObj (a b w d : ℝ) : Continuous (smoothTanObj a b w d) := by
  rw [show smoothTanObj a b w d = fun t ↦
      (a + b * t) / Real.sqrt (1 + t ^ 2) + (w + d * t) / (1 + t ^ 2) from
    funext (smoothTanObj_def a b w d)]
  exact ((by fun_prop : Continuous fun t : ℝ ↦ a + b * t).div (by fun_prop) fun _ ↦
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))).add
    ((by fun_prop : Continuous fun t : ℝ ↦ w + d * t).div (by fun_prop) fun _ ↦
      ne_of_gt (by positivity))

/-- Bounded-interval global existence for `nonneg` via `IsCompact.exists_isMinOn`. -/
theorem exists_isMinOn_nonneg_bounded {m : ℕ} (a b w d : ℝ) {x y : Fin m → ℝ}
    (hz : ∀ i : Fin m, y i = 0 → 0 ≤ x i)
    (hI : (posSlopeFinset y).Nonempty) (hJ : (negSlopeFinset y).Nonempty)
    (hle : nonnegLB x y hI ≤ nonnegUB x y hJ) :
    ∃ t₀ ∈ Set.Icc (nonnegLB x y hI) (nonnegUB x y hJ),
      IsMinOn (smoothTanObj a b w d) (Set.Icc (nonnegLB x y hI) (nonnegUB x y hJ)) t₀ ∧
      IsMinOn (tanPosERealObj a b w d nonnegRowIndicator x y) Set.univ t₀ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle)
    (continuous_smoothTanObj a b w d).continuousOn
  have hfeas_eq := nonnegFeasibleSet_eq_Icc hz hI hJ
  refine ⟨t₀, ht₀, hmin, fun t _ ↦ ?_⟩
  change tanPosERealObj a b w d nonnegRowIndicator x y t₀ ≤
    tanPosERealObj a b w d nonnegRowIndicator x y t
  rw [tanPosERealObj_nonnegRowIndicator_eq, tanPosERealObj_nonnegRowIndicator_eq, hfeas_eq,
    VariationalAnalysis.charIndicator_of_mem ht₀, add_zero]
  by_cases ht : t ∈ Set.Icc (nonnegLB x y hI) (nonnegUB x y hJ)
  · rw [VariationalAnalysis.charIndicator_of_mem ht, add_zero, EReal.coe_le_coe_iff]; exact hmin ht
  · rw [VariationalAnalysis.charIndicator_of_notMem ht, EReal.coe_add_top]; exact le_top

/-- Bounded optimality membership for `nonneg`. -/
theorem mem_nonneg_bounded_candidates_of_isMinOn {a b w d lb ub t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc lb ub) (hmin : IsMinOn (smoothTanObj a b w d) (Set.Icc lb ub) t₀) :
    t₀ = lb ∨ t₀ = ub ∨
      ∃ t : ℝ, (smoothTanQuarticPoly a b w d).eval t = 0 ∧ t₀ = clampInterval lb ub t := by
  by_cases hlb : t₀ = lb
  · exact Or.inl hlb
  · by_cases hub : t₀ = ub
    · exact Or.inr (Or.inl hub)
    · have hloc := hmin.isLocalMin
        (Icc_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm hlb)) (lt_of_le_of_ne ht₀.2 hub))
      have hq : (smoothTanQuarticPoly a b w d).eval t₀ = 0 := by
        rw [eval_smoothTanQuarticPoly]; exact quartic_eq_zero_of_deriv_smoothTanObj_eq_zero
          hloc.deriv_eq_zero
      exact Or.inr (Or.inr ⟨t₀, hq, (clampInterval_eq_self ht₀).symm⟩)

/-- When `(a, b, w, d) ≠ 0`, every bounded minimizer lies in `nonnegCandidateFinset` (`≤ 6`). -/
theorem mem_nonnegCandidateFinset_of_isMinOn {a b w d lb ub t₀ : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ w ≠ 0 ∨ d ≠ 0) (ht₀ : t₀ ∈ Set.Icc lb ub)
    (hmin : IsMinOn (smoothTanObj a b w d) (Set.Icc lb ub) t₀) :
    t₀ ∈ nonnegCandidateFinset a b w d lb ub := by
  rcases mem_nonneg_bounded_candidates_of_isMinOn ht₀ hmin with rfl | rfl | ⟨t, hq, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨t, (mem_roots_smoothTanQuarticPoly_iff hne t).mpr hq, rfl⟩)

/-- General `nonneg` optimality membership covering bounded and unbounded domains. -/
theorem mem_nonneg_candidates_of_isMinOn {m : ℕ} {a b w d : ℝ} {x y : Fin m → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ nonnegFeasibleSet x y)
    (hmin : IsMinOn (smoothTanObj a b w d) (nonnegFeasibleSet x y) t₀) :
    (∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)) ∨
      (smoothTanQuarticPoly a b w d).eval t₀ = 0 := by
  by_cases hcross : ∃ i : Fin m, y i ≠ 0 ∧ t₀ = -(x i / y i)
  · exact Or.inl hcross
  · right; push Not at hcross
    have hnhds : nonnegFeasibleSet x y ∈ nhds t₀ := by
      classical
      rw [nonnegFeasibleSet_def]; change ∀ᶠ t in nhds t₀, ∀ i : Fin m, 0 ≤ x i + t * y i
      rw [Filter.eventually_all]; intro i
      by_cases hy : y i = 0
      · exact Filter.Eventually.of_forall fun _ ↦ by simpa [hy] using ht₀ i
      · have hpos0 : 0 < x i + t₀ * y i :=
          lt_of_le_of_ne (ht₀ i) (Ne.symm (mt (breakpoint_linear_eq_zero_iff hy).mp (hcross i hy)))
        exact ((show ContinuousAt (fun t : ℝ ↦ x i + t * y i) t₀ by fun_prop).eventually
          (isOpen_Ioi.mem_nhds hpos0)).mono fun _ ht ↦ ht.le
    rw [eval_smoothTanQuarticPoly]
    exact quartic_eq_zero_of_deriv_smoothTanObj_eq_zero (hmin.isLocalMin hnhds).deriv_eq_zero

end BreakpointSearchingMethod

end Papers.arxiv_2304_03641
