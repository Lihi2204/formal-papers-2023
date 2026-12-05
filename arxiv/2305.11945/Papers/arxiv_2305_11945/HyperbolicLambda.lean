module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.HyperbolicHorocycle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penner $\lambda$-Lengths, Hyperbolic Ptolemy Identity, and Ideal Triangles

Formalization of Penner's $\lambda$-lengths $\lambda_{AB} = e^{l_{AB}/2}$ on horocycles in the
hyperbolic upper half-plane $\mathbb{H}^2$, $\mathrm{SL}(2, \mathbb{R})$ invariance of
$\lambda$-lengths and cyclic order, the hyperbolic Ptolemy identity
(`\eqref{eq:hyperbolic-Ptolemy}`), ideal hyperbolic $n$-gons (`IdealPolygon`), and existence
and uniqueness up to $\mathrm{SL}(2, \mathbb{R})$ isometry of ideal triangles with prescribed
positive $\lambda$-lengths in Section 2 of Manturov and Wan (`arXiv:2305.11945`).

## Main declarations

* `Papers.arxiv_2305_11945.lambdaLength`, `Papers.arxiv_2305_11945.lambdaLength_pos`,
  `Papers.arxiv_2305_11945.lambdaLength_symm`, `Papers.arxiv_2305_11945.lambdaLength_smul`:
  Penner's $\lambda$-length $\lambda_{AB} = e^{l_{AB}/2}$, positivity, symmetry, and
  $\mathrm{SL}(2, \mathbb{R})$ invariance.
* `Papers.arxiv_2305_11945.lambdaLength_infty_coe`,
  `Papers.arxiv_2305_11945.lambdaLength_coe_infty`,
  `Papers.arxiv_2305_11945.lambdaLength_coe_coe`,
  `Papers.arxiv_2305_11945.lambdaLength_eq_one_iff`,
  `Papers.arxiv_2305_11945.lambdaLength_lt_one_iff`,
  `Papers.arxiv_2305_11945.lambdaLength_gt_one_iff`: explicit $\lambda$-length formulas on
  `OnePoint ℝ` and tangency / intersection / disjointness characterizations.
* `Papers.arxiv_2305_11945.hyperbolic_ptolemy`,
  `Papers.arxiv_2305_11945.lambdaLength_flip_eq`: the hyperbolic Ptolemy identity for ideal
  quadrilaterals (`\eqref{eq:hyperbolic-Ptolemy}`) and diagonal flip update via
  `ptolemyTransform`.
* `Papers.arxiv_2305_11945.cyclicOrder3_smul`, `Papers.arxiv_2305_11945.IdealPolygon`,
  `Papers.arxiv_2305_11945.IdealPolygon.cyclicOrder4`,
  `Papers.arxiv_2305_11945.IdealPolygon.smul`: $\mathrm{SL}(2, \mathbb{R})$ invariance of strict
  cyclic order and ideal hyperbolic $n$-gons.
* `Papers.arxiv_2305_11945.idealTriangleOfLengths`,
  `Papers.arxiv_2305_11945.exists_sl2R_standardize_triple`,
  `Papers.arxiv_2305_11945.idealTriangle_unique_up_to_isometry`: existence and uniqueness up to
  $\mathrm{SL}(2, \mathbb{R})$ isometry of ideal triangles with prescribed positive
  $\lambda$-lengths.
-/

namespace Papers.arxiv_2305_11945

open Complex UpperHalfPlane OnePoint
open scoped MatrixGroups

public section

/-! ### Penner $\lambda$-lengths and $\mathrm{SL}(2, \mathbb{R})$ invariance -/

section LambdaLengths

/-- Penner's $\lambda$-length $\lambda_{AB} = e^{l_{AB}/2}$ of the ideal geodesic joining
horocycles `hA` and `hB`. -/
noncomputable def lambdaLength (hA hB : Horocycle) : ℝ :=
  Real.exp (signedHorocycleDist hA hB / 2)

/-- Unfolding lemma for `lambdaLength`. -/
theorem lambdaLength_def (hA hB : Horocycle) :
    lambdaLength hA hB = Real.exp (signedHorocycleDist hA hB / 2) := by
  rfl

/-- Every $\lambda$-length is strictly positive. -/
theorem lambdaLength_pos (hA hB : Horocycle) : 0 < lambdaLength hA hB :=
  Real.exp_pos _

/-- Symmetry of $\lambda$-lengths: $\lambda_{AB} = \lambda_{BA}$. -/
theorem lambdaLength_symm (hA hB : Horocycle) : lambdaLength hA hB = lambdaLength hB hA := by
  simp only [lambdaLength_def, signedHorocycleDist_symm]

/-- $\mathrm{SL}(2, \mathbb{R})$ invariance of $\lambda$-lengths:
`lambdaLength (g • hA) (g • hB) = lambdaLength hA hB`. -/
@[simp]
theorem lambdaLength_smul (g : SL(2, ℝ)) (hA hB : Horocycle) :
    lambdaLength (g • hA) (g • hB) = lambdaLength hA hB := by
  simp only [lambdaLength_def, signedHorocycleDist_smul]

/-- Explicit formula $\lambda_{\infty, r} = \sqrt{y_0 / d}$ for a horocycle at height $y_0 > 0$
centered at $\infty$ and a horocycle of diameter $d > 0$ centered at $r \in \mathbb{R}$. -/
theorem lambdaLength_infty_coe (y₀ : ℝ) (hy₀ : 0 < y₀) (r : ℝ) {d : ℝ} (hd : 0 < d) :
    lambdaLength ⟨∞, y₀, hy₀⟩ ⟨(r : ℝ), d, hd⟩ = Real.sqrt (y₀ / d) := by
  have hpos : 0 < y₀ / d := div_pos hy₀ hd
  rw [lambdaLength_def, signedHorocycleDist_infty_coe hy₀ r hd,
    ← Real.log_sqrt hpos.le, Real.exp_log (Real.sqrt_pos.mpr hpos)]

/-- Explicit formula $\lambda_{r, \infty} = \sqrt{y_0 / d}$ for a horocycle of diameter $d > 0$
centered at $r \in \mathbb{R}$ and a horocycle at height $y_0 > 0$ centered at $\infty$. -/
theorem lambdaLength_coe_infty (r : ℝ) {d : ℝ} (hd : 0 < d) (y₀ : ℝ) (hy₀ : 0 < y₀) :
    lambdaLength ⟨(r : ℝ), d, hd⟩ ⟨∞, y₀, hy₀⟩ = Real.sqrt (y₀ / d) := by
  rw [lambdaLength_symm, lambdaLength_infty_coe y₀ hy₀ r hd]

/-- Explicit formula $\lambda_{r_1, r_2} = |r_1 - r_2| / \sqrt{d_1 d_2}$ for two horocycles
centered at distinct points $r_1 \neq r_2 \in \mathbb{R}$ with diameters $d_1, d_2 > 0$. -/
theorem lambdaLength_coe_coe (r₁ r₂ : ℝ) (hr : r₁ ≠ r₂) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    lambdaLength ⟨(r₁ : ℝ), d₁, hd₁⟩ ⟨(r₂ : ℝ), d₂, hd₂⟩ =
      |r₁ - r₂| / Real.sqrt (d₁ * d₂) := by
  have hnum : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr)
  have hden : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  have hq : 0 < (r₁ - r₂) ^ 2 / (d₁ * d₂) := div_pos hnum hden
  rw [lambdaLength_def, signedHorocycleDist_coe_coe hr hd₁ hd₂,
    ← Real.log_sqrt hq.le, Real.exp_log (Real.sqrt_pos.mpr hq),
    Real.sqrt_div hnum.le, Real.sqrt_sq_eq_abs]

private lemma lambdaLength_eq_one_iff_dist (hA hB : Horocycle) :
    lambdaLength hA hB = 1 ↔ signedHorocycleDist hA hB = 0 := by
  simp [lambdaLength_def, Real.exp_eq_one_iff]

private lemma lambdaLength_lt_one_iff_dist (hA hB : Horocycle) :
    lambdaLength hA hB < 1 ↔ signedHorocycleDist hA hB < 0 := by
  rw [lambdaLength_def, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

private lemma lambdaLength_gt_one_iff_dist (hA hB : Horocycle) :
    1 < lambdaLength hA hB ↔ 0 < signedHorocycleDist hA hB := by
  rw [lambdaLength_def, Real.one_lt_exp_iff]
  constructor <;> intro h <;> linarith

/-- $\lambda_{AB} = 1$ if and only if the horocycles `hA` and `hB` are tangent (meet at a unique
point of $\mathbb{H}^2$). -/
theorem lambdaLength_eq_one_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    lambdaLength hA hB = 1 ↔
      ∃! z : UpperHalfPlane, memHorocycle hA z ∧ memHorocycle hB z :=
  (lambdaLength_eq_one_iff_dist hA hB).trans (signedHorocycleDist_eq_zero_iff hne)

/-- $\lambda_{AB} < 1$ if and only if the horocycles `hA` and `hB` intersect at two distinct points
of $\mathbb{H}^2$. -/
theorem lambdaLength_lt_one_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    lambdaLength hA hB < 1 ↔
      ∃ z₁ z₂ : UpperHalfPlane, z₁ ≠ z₂ ∧
        memHorocycle hA z₁ ∧ memHorocycle hB z₁ ∧
        memHorocycle hA z₂ ∧ memHorocycle hB z₂ :=
  (lambdaLength_lt_one_iff_dist hA hB).trans (signedHorocycleDist_lt_zero_iff hne)

/-- $1 < \lambda_{AB}$ if and only if the closed horoballs bounded by `hA` and `hB` are
disjoint. -/
theorem lambdaLength_gt_one_iff {hA hB : Horocycle} (hne : hA.center ≠ hB.center) :
    1 < lambdaLength hA hB ↔
      Disjoint {z : UpperHalfPlane | memClosedHoroball hA z}
        {z : UpperHalfPlane | memClosedHoroball hB z} :=
  (lambdaLength_gt_one_iff_dist hA hB).trans (signedHorocycleDist_gt_zero_iff hne)

end LambdaLengths

/-! ### The hyperbolic Ptolemy identity (`\eqref{eq:hyperbolic-Ptolemy}`) -/

section HyperbolicPtolemy

private lemma hyperbolic_ptolemy_fin_inc {r₁ r₂ r₃ r₄ d₁ d₂ d₃ d₄ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h34 : r₃ < r₄)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) :
    lambdaLength ⟨(r₁ : ℝ), d₁, hd₁⟩ ⟨(r₂ : ℝ), d₂, hd₂⟩ *
      lambdaLength ⟨(r₃ : ℝ), d₃, hd₃⟩ ⟨(r₄ : ℝ), d₄, hd₄⟩ +
    lambdaLength ⟨(r₂ : ℝ), d₂, hd₂⟩ ⟨(r₃ : ℝ), d₃, hd₃⟩ *
      lambdaLength ⟨(r₄ : ℝ), d₄, hd₄⟩ ⟨(r₁ : ℝ), d₁, hd₁⟩ =
    lambdaLength ⟨(r₁ : ℝ), d₁, hd₁⟩ ⟨(r₃ : ℝ), d₃, hd₃⟩ *
      lambdaLength ⟨(r₂ : ℝ), d₂, hd₂⟩ ⟨(r₄ : ℝ), d₄, hd₄⟩ := by
  rw [lambdaLength_coe_coe r₁ r₂ (by linarith) hd₁ hd₂,
    lambdaLength_coe_coe r₃ r₄ (by linarith) hd₃ hd₄,
    lambdaLength_coe_coe r₂ r₃ (by linarith) hd₂ hd₃,
    lambdaLength_coe_coe r₄ r₁ (by linarith) hd₄ hd₁,
    lambdaLength_coe_coe r₁ r₃ (by linarith) hd₁ hd₃,
    lambdaLength_coe_coe r₂ r₄ (by linarith) hd₂ hd₄,
    abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith),
    abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
  have hS : Real.sqrt (d₁ * d₂) * Real.sqrt (d₃ * d₄) = Real.sqrt (d₁ * d₂ * d₃ * d₄) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hS' : Real.sqrt (d₂ * d₃) * Real.sqrt (d₄ * d₁) = Real.sqrt (d₁ * d₂ * d₃ * d₄) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  have hS'' : Real.sqrt (d₁ * d₃) * Real.sqrt (d₂ * d₄) = Real.sqrt (d₁ * d₂ * d₃ * d₄) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hS, hS', hS'', ← add_div]
  congr 1
  ring

private lemma hyperbolic_ptolemy_infty_last {r₁ r₂ r₃ d₁ d₂ d₃ y₀ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hy₀ : 0 < y₀) :
    lambdaLength ⟨(r₁ : ℝ), d₁, hd₁⟩ ⟨(r₂ : ℝ), d₂, hd₂⟩ *
      lambdaLength ⟨(r₃ : ℝ), d₃, hd₃⟩ ⟨∞, y₀, hy₀⟩ +
    lambdaLength ⟨(r₂ : ℝ), d₂, hd₂⟩ ⟨(r₃ : ℝ), d₃, hd₃⟩ *
      lambdaLength ⟨∞, y₀, hy₀⟩ ⟨(r₁ : ℝ), d₁, hd₁⟩ =
    lambdaLength ⟨(r₁ : ℝ), d₁, hd₁⟩ ⟨(r₃ : ℝ), d₃, hd₃⟩ *
      lambdaLength ⟨(r₂ : ℝ), d₂, hd₂⟩ ⟨∞, y₀, hy₀⟩ := by
  rw [lambdaLength_coe_coe r₁ r₂ (by linarith) hd₁ hd₂,
    lambdaLength_coe_infty r₃ hd₃ y₀ hy₀,
    lambdaLength_coe_coe r₂ r₃ (by linarith) hd₂ hd₃,
    lambdaLength_infty_coe y₀ hy₀ r₁ hd₁,
    lambdaLength_coe_coe r₁ r₃ (by linarith) hd₁ hd₃,
    lambdaLength_coe_infty r₂ hd₂ y₀ hy₀,
    abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith),
    Real.sqrt_div hy₀.le, Real.sqrt_div hy₀.le, Real.sqrt_div hy₀.le,
    Real.sqrt_mul hd₁.le, Real.sqrt_mul hd₂.le, Real.sqrt_mul hd₁.le]
  have hs1 : Real.sqrt d₁ ≠ 0 := (Real.sqrt_pos.mpr hd₁).ne'
  have hs2 : Real.sqrt d₂ ≠ 0 := (Real.sqrt_pos.mpr hd₂).ne'
  have hs3 : Real.sqrt d₃ ≠ 0 := (Real.sqrt_pos.mpr hd₃).ne'
  field_simp [hs1, hs2, hs3]
  ring

private lemma hyperbolic_ptolemy_shift1 (hA hB hC hD : Horocycle)
    (h : lambdaLength hB hC * lambdaLength hD hA + lambdaLength hC hD * lambdaLength hA hB =
      lambdaLength hB hD * lambdaLength hC hA) :
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA =
      lambdaLength hA hC * lambdaLength hB hD := by
  calc
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA
      = lambdaLength hB hC * lambdaLength hD hA + lambdaLength hC hD * lambdaLength hA hB := by
        ring
    _ = lambdaLength hB hD * lambdaLength hC hA := h
    _ = lambdaLength hA hC * lambdaLength hB hD := by
        rw [lambdaLength_symm hC hA, mul_comm]

private lemma hyperbolic_ptolemy_shift2 (hA hB hC hD : Horocycle)
    (h : lambdaLength hC hD * lambdaLength hA hB + lambdaLength hD hA * lambdaLength hB hC =
      lambdaLength hC hA * lambdaLength hD hB) :
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA =
      lambdaLength hA hC * lambdaLength hB hD := by
  calc
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA
      = lambdaLength hC hD * lambdaLength hA hB + lambdaLength hD hA * lambdaLength hB hC := by
        ring
    _ = lambdaLength hC hA * lambdaLength hD hB := h
    _ = lambdaLength hA hC * lambdaLength hB hD := by
        rw [lambdaLength_symm hC hA, lambdaLength_symm hD hB]

private lemma hyperbolic_ptolemy_shift3 (hA hB hC hD : Horocycle)
    (h : lambdaLength hD hA * lambdaLength hB hC + lambdaLength hA hB * lambdaLength hC hD =
      lambdaLength hD hB * lambdaLength hA hC) :
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA =
      lambdaLength hA hC * lambdaLength hB hD := by
  calc
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA
      = lambdaLength hD hA * lambdaLength hB hC + lambdaLength hA hB * lambdaLength hC hD := by
        ring
    _ = lambdaLength hD hB * lambdaLength hA hC := h
    _ = lambdaLength hA hC * lambdaLength hB hD := by
        rw [lambdaLength_symm hD hB, mul_comm]

/-- **Hyperbolic Ptolemy identity** (`\eqref{eq:hyperbolic-Ptolemy}`): for any ideal
quadrilateral `ABCD` in $\mathbb{H}^2$ whose ideal vertices are in strict counterclockwise
cyclic order and equipped with horocycles $h_A, h_B, h_C, h_D$,
$$\lambda_{AB}\lambda_{CD} + \lambda_{BC}\lambda_{DA} = \lambda_{AC}\lambda_{BD}.$$ -/
theorem hyperbolic_ptolemy {hA hB hC hD : Horocycle}
    (hcyc : CyclicOrder4 hA.center hB.center hC.center hD.center) :
    lambdaLength hA hB * lambdaLength hC hD + lambdaLength hB hC * lambdaLength hD hA =
      lambdaLength hA hC * lambdaLength hB hD := by
  rcases hA with ⟨cA, pA, hpA⟩
  rcases hB with ⟨cB, pB, hpB⟩
  rcases hC with ⟨cC, pC, hpC⟩
  rcases hD with ⟨cD, pD, hpD⟩
  rw [cyclicOrder4_def] at hcyc
  induction cA using OnePoint.rec <;>
    induction cB using OnePoint.rec <;>
    induction cC using OnePoint.rec <;>
    induction cD using OnePoint.rec
  all_goals dsimp only at hcyc
  all_goals first
    | (rename_i r₂ r₃ r₄
       exact hyperbolic_ptolemy_shift1 _ _ _ _
         (hyperbolic_ptolemy_infty_last hcyc.1 hcyc.2 hpB hpC hpD hpA))
    | (rename_i r₁ r₃ r₄
       exact hyperbolic_ptolemy_shift2 _ _ _ _
         (hyperbolic_ptolemy_infty_last hcyc.1 hcyc.2 hpC hpD hpA hpB))
    | (rename_i r₁ r₂ r₄
       exact hyperbolic_ptolemy_shift3 _ _ _ _
         (hyperbolic_ptolemy_infty_last hcyc.1 hcyc.2 hpD hpA hpB hpC))
    | (rename_i r₁ r₂ r₃
       exact hyperbolic_ptolemy_infty_last hcyc.1 hcyc.2 hpA hpB hpC hpD)
    | (rename_i r₁ r₂ r₃ r₄
       rcases hcyc with ⟨h12, h23, h34⟩ | ⟨h23, h34, h41⟩ | ⟨h34, h41, h12⟩ | ⟨h41, h12, h23⟩
       · exact hyperbolic_ptolemy_fin_inc h12 h23 h34 hpA hpB hpC hpD
       · exact hyperbolic_ptolemy_shift1 _ _ _ _
           (hyperbolic_ptolemy_fin_inc h23 h34 h41 hpB hpC hpD hpA)
       · exact hyperbolic_ptolemy_shift2 _ _ _ _
           (hyperbolic_ptolemy_fin_inc h34 h41 h12 hpC hpD hpA hpB)
       · exact hyperbolic_ptolemy_shift3 _ _ _ _
           (hyperbolic_ptolemy_fin_inc h41 h12 h23 hpD hpA hpB hpC))

/-- Diagonal flip formula for an ideal quadrilateral `ABCD`: flipping the diagonal $AC$ to $BD$
transforms the $\lambda$-length via `ptolemyTransform`. -/
theorem lambdaLength_flip_eq {hA hB hC hD : Horocycle}
    (hcyc : CyclicOrder4 hA.center hB.center hC.center hD.center) :
    lambdaLength hB hD =
      ptolemyTransform (lambdaLength hA hB) (lambdaLength hB hC)
        (lambdaLength hC hD) (lambdaLength hD hA) (lambdaLength hA hC) := by
  rw [ptolemyTransform_def, hyperbolic_ptolemy hcyc,
    mul_div_cancel_left₀ _ (lambdaLength_pos hA hC).ne']

end HyperbolicPtolemy

/-! ### $\mathrm{SL}(2, \mathbb{R})$ invariance of cyclic order and `IdealPolygon` -/

section CyclicOrderAndIdealPolygons

private def boundaryVec : IdealBoundary → ℝ × ℝ
  | ∞ => (1, 0)
  | (r : ℝ) => (r, 1)

private def vecDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - v.1 * u.2

private lemma cyclicOrder3_iff_tripleDet_pos (A B C : IdealBoundary) :
    CyclicOrder3 A B C ↔
      0 < vecDet (boundaryVec A) (boundaryVec B) *
        vecDet (boundaryVec B) (boundaryVec C) *
        vecDet (boundaryVec C) (boundaryVec A) := by
  rw [cyclicOrder3_def]
  induction A using OnePoint.rec <;>
    induction B using OnePoint.rec <;>
    induction C using OnePoint.rec <;>
    dsimp only <;>
    simp only [boundaryVec, vecDet]
  · norm_num
  · norm_num
  · norm_num
  · constructor <;> intro h <;> linarith
  · norm_num
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · rename_i r₁ r₂ r₃
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have a1 : 0 < r₂ - r₁ := sub_pos.mpr h1
        have a2 : 0 < r₃ - r₂ := sub_pos.mpr h2
        have a3 : 0 < r₃ - r₁ := by linarith
        nlinarith [mul_pos a1 a2]
      · have a1 : 0 < r₃ - r₂ := sub_pos.mpr h1
        have a2 : 0 < r₁ - r₃ := sub_pos.mpr h2
        have a3 : 0 < r₁ - r₂ := by linarith
        nlinarith [mul_pos a1 a2]
      · have a1 : 0 < r₁ - r₃ := sub_pos.mpr h1
        have a2 : 0 < r₂ - r₁ := sub_pos.mpr h2
        have a3 : 0 < r₂ - r₃ := by linarith
        nlinarith [mul_pos a1 a2]
    · intro hpos
      have h12_ne : r₁ ≠ r₂ := by rintro rfl; simp at hpos
      have h23_ne : r₂ ≠ r₃ := by rintro rfl; simp at hpos
      have h31_ne : r₃ ≠ r₁ := by rintro rfl; simp at hpos
      rcases lt_or_gt_of_ne h12_ne with h12 | h21 <;>
        rcases lt_or_gt_of_ne h23_ne with h23 | h32 <;>
        rcases lt_or_gt_of_ne h31_ne with h31 | h13
      · linarith
      · exact Or.inl ⟨h12, h23⟩
      · exact Or.inr (Or.inr ⟨h31, h12⟩)
      · have a1 : 0 < r₂ - r₁ := sub_pos.mpr h12
        have a2 : 0 < r₂ - r₃ := sub_pos.mpr h32
        have a3 : 0 < r₃ - r₁ := sub_pos.mpr h13
        nlinarith [mul_pos a1 a2]
      · exact Or.inr (Or.inl ⟨h23, h31⟩)
      · have a1 : 0 < r₁ - r₂ := sub_pos.mpr h21
        have a2 : 0 < r₃ - r₂ := sub_pos.mpr h23
        have a3 : 0 < r₃ - r₁ := sub_pos.mpr h13
        nlinarith [mul_pos a1 a2]
      · have a1 : 0 < r₁ - r₂ := sub_pos.mpr h21
        have a2 : 0 < r₂ - r₃ := sub_pos.mpr h32
        have a3 : 0 < r₁ - r₃ := sub_pos.mpr h31
        nlinarith [mul_pos a1 a2]
      · linarith

/-- Action of `g : SL(2, ℝ)` on the ideal boundary point `∞ : OnePoint ℝ`. -/
theorem sl2R_smul_infty (g : SL(2, ℝ)) :
    (g : PSL(2, ℝ)) • (∞ : IdealBoundary) =
      if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℝ) : IdealBoundary) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  rfl

/-- Action of `g : SL(2, ℝ)` on a finite ideal boundary point `(r : OnePoint ℝ)`. -/
theorem sl2R_smul_coe (g : SL(2, ℝ)) (r : ℝ) :
    (g : PSL(2, ℝ)) • (r : IdealBoundary) =
      if g 1 0 * r + g 1 1 = 0 then ∞
      else (((g 0 0 * r + g 0 1) / (g 1 0 * r + g 1 1) : ℝ) : IdealBoundary) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  rfl

private lemma sl2R_mulVec_boundaryVec (g : SL(2, ℝ)) (A : IdealBoundary) :
    ∃ c : ℝ, c ≠ 0 ∧
      (g 0 0 * (boundaryVec A).1 + g 0 1 * (boundaryVec A).2,
       g 1 0 * (boundaryVec A).1 + g 1 1 * (boundaryVec A).2) =
        (c * (boundaryVec ((g : PSL(2, ℝ)) • A)).1,
         c * (boundaryVec ((g : PSL(2, ℝ)) • A)).2) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have hg := g.2
    simp only [Matrix.det_fin_two] at hg
    exact hg
  induction A using OnePoint.rec with
  | infty =>
    rw [sl2R_smul_infty]
    by_cases h10 : g 1 0 = 0
    · have h00 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, h10] at hdet
        norm_num at hdet
      refine ⟨g 0 0, h00, ?_⟩
      simp only [h10, ↓reduceIte, boundaryVec, mul_one, mul_zero, add_zero]
    · refine ⟨g 1 0, h10, ?_⟩
      simp only [h10, ↓reduceIte, boundaryVec, mul_one, mul_zero, add_zero]
      exact Prod.ext (mul_div_cancel₀ _ h10).symm rfl
  | coe r =>
    rw [sl2R_smul_coe]
    by_cases hden : g 1 0 * r + g 1 1 = 0
    · have hnum : g 0 0 * r + g 0 1 ≠ 0 := by
        intro h0
        have h1 : (g 0 0 * r + g 0 1) * g 1 0 - (g 1 0 * r + g 1 1) * g 0 0 = -1 := by
          linear_combination -hdet
        rw [h0, hden] at h1
        norm_num at h1
      refine ⟨g 0 0 * r + g 0 1, hnum, ?_⟩
      simp only [hden, ↓reduceIte, boundaryVec, mul_one, mul_zero]
    · refine ⟨g 1 0 * r + g 1 1, hden, ?_⟩
      simp only [hden, ↓reduceIte, boundaryVec, mul_one]
      exact Prod.ext (mul_div_cancel₀ _ hden).symm rfl

private lemma vecDet_sl2R (g : SL(2, ℝ)) (u v : ℝ × ℝ) :
    vecDet (g 0 0 * u.1 + g 0 1 * u.2, g 1 0 * u.1 + g 1 1 * u.2)
      (g 0 0 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 1 1 * v.2) = vecDet u v := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have hg := g.2
    simp only [Matrix.det_fin_two] at hg
    exact hg
  simp only [vecDet]
  linear_combination (u.1 * v.2 - v.1 * u.2) * hdet

private lemma vecDet_smul_pair (g : SL(2, ℝ)) (X Y : IdealBoundary)
    {cX cY : ℝ} (hcX : cX ≠ 0) (hcY : cY ≠ 0)
    (hX : (g 0 0 * (boundaryVec X).1 + g 0 1 * (boundaryVec X).2,
      g 1 0 * (boundaryVec X).1 + g 1 1 * (boundaryVec X).2) =
      (cX * (boundaryVec ((g : PSL(2, ℝ)) • X)).1,
       cX * (boundaryVec ((g : PSL(2, ℝ)) • X)).2))
    (hY : (g 0 0 * (boundaryVec Y).1 + g 0 1 * (boundaryVec Y).2,
      g 1 0 * (boundaryVec Y).1 + g 1 1 * (boundaryVec Y).2) =
      (cY * (boundaryVec ((g : PSL(2, ℝ)) • Y)).1,
       cY * (boundaryVec ((g : PSL(2, ℝ)) • Y)).2)) :
    vecDet (boundaryVec ((g : PSL(2, ℝ)) • X)) (boundaryVec ((g : PSL(2, ℝ)) • Y)) =
      vecDet (boundaryVec X) (boundaryVec Y) / (cX * cY) := by
  have hdet := vecDet_sl2R g (boundaryVec X) (boundaryVec Y)
  rw [hX, hY] at hdet
  simp only [vecDet] at hdet ⊢
  rw [eq_div_iff (mul_ne_zero hcX hcY)]
  linear_combination hdet

/-- $\mathrm{SL}(2, \mathbb{R})$ preserves strict counterclockwise cyclic order on
`IdealBoundary`. -/
theorem cyclicOrder3_smul (g : SL(2, ℝ)) (A B C : IdealBoundary) :
    CyclicOrder3 ((g : PSL(2, ℝ)) • A) ((g : PSL(2, ℝ)) • B) ((g : PSL(2, ℝ)) • C) ↔
      CyclicOrder3 A B C := by
  rw [cyclicOrder3_iff_tripleDet_pos, cyclicOrder3_iff_tripleDet_pos]
  obtain ⟨cA, hcA, hA⟩ := sl2R_mulVec_boundaryVec g A
  obtain ⟨cB, hcB, hB⟩ := sl2R_mulVec_boundaryVec g B
  obtain ⟨cC, hcC, hC⟩ := sl2R_mulVec_boundaryVec g C
  rw [vecDet_smul_pair g A B hcA hcB hA hB,
    vecDet_smul_pair g B C hcB hcC hB hC,
    vecDet_smul_pair g C A hcC hcA hC hA]
  have hid :
      (vecDet (boundaryVec A) (boundaryVec B) / (cA * cB)) *
        (vecDet (boundaryVec B) (boundaryVec C) / (cB * cC)) *
        (vecDet (boundaryVec C) (boundaryVec A) / (cC * cA)) =
      (1 / (cA * cB * cC) ^ 2) *
        (vecDet (boundaryVec A) (boundaryVec B) *
          vecDet (boundaryVec B) (boundaryVec C) *
          vecDet (boundaryVec C) (boundaryVec A)) := by
    field_simp [hcA, hcB, hcC]
  rw [hid]
  exact mul_pos_iff_of_pos_left (by positivity)

private lemma cyclicOrder4_iff_cyclicOrder3 {A B C D : IdealBoundary} :
    CyclicOrder4 A B C D ↔
      CyclicOrder3 A B C ∧ CyclicOrder3 A B D ∧ CyclicOrder3 A C D ∧ CyclicOrder3 B C D := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => cyclicOrder4_of_cyclicOrder3 h1 h2 h3 h4⟩
  rw [cyclicOrder4_def] at h
  induction A using OnePoint.rec <;>
    induction B using OnePoint.rec <;>
    induction C using OnePoint.rec <;>
    induction D using OnePoint.rec <;>
    dsimp only at h
  · exact ⟨by simpa using h.1, by simpa using h.1.trans h.2, by simpa using h.2,
      by simp [Or.inl h]⟩
  · exact ⟨by simpa using h.1.trans h.2, by simpa using h.2,
      by simp [Or.inr (Or.inl h)], by simpa using h.1⟩
  · exact ⟨by simpa using h.2, by simp [Or.inr (Or.inr h)],
      by simpa using h.1, by simpa using h.1.trans h.2⟩
  · exact ⟨by simp [Or.inl h], by simpa using h.1,
      by simpa using h.1.trans h.2, by simpa using h.2⟩
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp only [cyclicOrder3_coe_coe_coe]
    · exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨h1, h2.trans h3⟩,
        Or.inl ⟨h1.trans h2, h3⟩, Or.inl ⟨h2, h3⟩⟩
    · exact ⟨Or.inr (Or.inl ⟨h1, h2.trans h3⟩), Or.inr (Or.inl ⟨h1.trans h2, h3⟩),
        Or.inr (Or.inl ⟨h2, h3⟩), Or.inl ⟨h1, h2⟩⟩
    · exact ⟨Or.inr (Or.inr ⟨h1.trans h2, h3⟩), Or.inr (Or.inr ⟨h2, h3⟩),
        Or.inr (Or.inl ⟨h1, h2⟩), Or.inr (Or.inl ⟨h1, h2.trans h3⟩)⟩
    · exact ⟨Or.inl ⟨h2, h3⟩, Or.inr (Or.inr ⟨h1, h2⟩),
        Or.inr (Or.inr ⟨h1, h2.trans h3⟩), Or.inr (Or.inr ⟨h1.trans h2, h3⟩)⟩

/-- $\mathrm{SL}(2, \mathbb{R})$ preserves strict counterclockwise cyclic order on quadruples of
`IdealBoundary`. -/
theorem cyclicOrder4_smul (g : SL(2, ℝ)) (A B C D : IdealBoundary) :
    CyclicOrder4 ((g : PSL(2, ℝ)) • A) ((g : PSL(2, ℝ)) • B)
        ((g : PSL(2, ℝ)) • C) ((g : PSL(2, ℝ)) • D) ↔
      CyclicOrder4 A B C D := by
  simp only [cyclicOrder4_iff_cyclicOrder3, cyclicOrder3_smul]

/-- An ideal hyperbolic $n$-gon equipped with a horocycle at each vertex, whose ideal centers
are pairwise distinct and in strict counterclockwise cyclic order around $\partial \mathbb{H}^2$. -/
@[ext]
structure IdealPolygon (n : ℕ) where
  /-- Horocycle assigned to each vertex `i : Fin n`. -/
  horocycles : Fin n → Horocycle
  /-- Distinctness of the ideal centers of all vertices. -/
  injective_centers : Function.Injective (fun i => (horocycles i).center)
  /-- Strict counterclockwise cyclic order on every increasing triple of vertices. -/
  cyclic_centers : ∀ (i j k : Fin n), i < j → j < k →
    CyclicOrder3 (horocycles i).center (horocycles j).center (horocycles k).center

/-- Every increasing quadruple of vertices of an `IdealPolygon n` satisfies `CyclicOrder4`. -/
theorem IdealPolygon.cyclicOrder4 {n : ℕ} (P : IdealPolygon n) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    CyclicOrder4 (P.horocycles i).center (P.horocycles j).center
      (P.horocycles k).center (P.horocycles l).center :=
  cyclicOrder4_of_cyclicOrder3
    (P.cyclic_centers i j k hij hjk)
    (P.cyclic_centers i j l hij (hjk.trans hkl))
    (P.cyclic_centers i k l (hij.trans hjk) hkl)
    (P.cyclic_centers j k l hjk hkl)

/-- Left action of `g : SL(2, ℝ)` on `IdealPolygon n`, acting vertexwise on horocycles. -/
noncomputable def IdealPolygon.smul {n : ℕ} (g : SL(2, ℝ)) (P : IdealPolygon n) :
    IdealPolygon n where
  horocycles i := g • P.horocycles i
  injective_centers := by
    intro i j hij
    simp only [Horocycle.center_smul] at hij
    exact P.injective_centers (MulAction.injective (g : PSL(2, ℝ)) hij)
  cyclic_centers := by
    intro i j k hij hjk
    simp only [Horocycle.center_smul]
    exact (cyclicOrder3_smul g _ _ _).mpr (P.cyclic_centers i j k hij hjk)

noncomputable instance instMulActionSL2RIdealPolygon (n : ℕ) :
    MulAction SL(2, ℝ) (IdealPolygon n) where
  smul := IdealPolygon.smul
  one_smul P := by
    refine IdealPolygon.ext (funext fun i => ?_)
    change (IdealPolygon.smul 1 P).horocycles i = P.horocycles i
    simp [IdealPolygon.smul]
  mul_smul g₁ g₂ P := by
    refine IdealPolygon.ext (funext fun i => ?_)
    change (IdealPolygon.smul (g₁ * g₂) P).horocycles i =
      (IdealPolygon.smul g₁ (IdealPolygon.smul g₂ P)).horocycles i
    simp [IdealPolygon.smul, mul_smul]

/-- Vertex horocycles under `g • P` are given by `g • P.horocycles i`. -/
@[simp]
theorem IdealPolygon.horocycles_smul {n : ℕ} (g : SL(2, ℝ)) (P : IdealPolygon n) (i : Fin n) :
    (g • P).horocycles i = g • P.horocycles i := by
  rfl

/-- Unfolding lemma for `IdealPolygon.smul`. -/
theorem IdealPolygon.smul_def {n : ℕ} (g : SL(2, ℝ)) (P : IdealPolygon n) :
    IdealPolygon.smul g P = g • P := by
  rfl

/-- `SL(2, ℝ)` preserves all pairwise $\lambda$-lengths of an `IdealPolygon n`. -/
theorem IdealPolygon.lambdaLength_smul {n : ℕ} (g : SL(2, ℝ)) (P : IdealPolygon n)
    (i j : Fin n) :
    lambdaLength ((g • P).horocycles i) ((g • P).horocycles j) =
      lambdaLength (P.horocycles i) (P.horocycles j) := by
  rw [IdealPolygon.horocycles_smul, IdealPolygon.horocycles_smul,
    Papers.arxiv_2305_11945.lambdaLength_smul]

end CyclicOrderAndIdealPolygons

/-! ### Ideal triangles: existence and uniqueness up to $\mathrm{SL}(2, \mathbb{R})$ isometry -/

section IdealTriangles

/-- Explicit realization of an ideal hyperbolic triangle with prescribed positive $\lambda$-lengths
$a = \lambda_{12}$, $b = \lambda_{02}$, and $c = \lambda_{01}$, placing vertices at $0, 1, \infty$
with horocycle parameters $d_0 = a / (bc)$, $d_1 = b / (ac)$, and $y_2 = ab / c$. -/
noncomputable def idealTriangleOfLengths {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IdealPolygon 3 where
  horocycles
    | ⟨0, _⟩ => ⟨((0 : ℝ) : IdealBoundary), a / (b * c), by positivity⟩
    | ⟨1, _⟩ => ⟨((1 : ℝ) : IdealBoundary), b / (a * c), by positivity⟩
    | ⟨2, _⟩ => ⟨∞, a * b / c, by positivity⟩
  injective_centers := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  cyclic_centers := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk
    simp

@[simp]
private lemma idealTriangleOfLengths_horocycle_0 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (idealTriangleOfLengths ha hb hc).horocycles 0 =
      ⟨((0 : ℝ) : IdealBoundary), a / (b * c), by positivity⟩ :=
  rfl

@[simp]
private lemma idealTriangleOfLengths_horocycle_1 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (idealTriangleOfLengths ha hb hc).horocycles 1 =
      ⟨((1 : ℝ) : IdealBoundary), b / (a * c), by positivity⟩ :=
  rfl

@[simp]
private lemma idealTriangleOfLengths_horocycle_2 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (idealTriangleOfLengths ha hb hc).horocycles 2 = ⟨∞, a * b / c, by positivity⟩ :=
  rfl

/-- Edge `(1, 2)` of `idealTriangleOfLengths ha hb hc` has $\lambda$-length $a$. -/
theorem idealTriangleOfLengths_lambda_12 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lambdaLength ((idealTriangleOfLengths ha hb hc).horocycles 1)
      ((idealTriangleOfLengths ha hb hc).horocycles 2) = a := by
  rw [idealTriangleOfLengths_horocycle_1, idealTriangleOfLengths_horocycle_2,
    lambdaLength_coe_infty]
  have hq : (a * b / c) / (b / (a * c)) = a ^ 2 := by
    field_simp [ha.ne', hb.ne', hc.ne']
  rw [hq, Real.sqrt_sq ha.le]

/-- Edge `(0, 2)` of `idealTriangleOfLengths ha hb hc` has $\lambda$-length $b$. -/
theorem idealTriangleOfLengths_lambda_02 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lambdaLength ((idealTriangleOfLengths ha hb hc).horocycles 0)
      ((idealTriangleOfLengths ha hb hc).horocycles 2) = b := by
  rw [idealTriangleOfLengths_horocycle_0, idealTriangleOfLengths_horocycle_2,
    lambdaLength_coe_infty]
  have hq : (a * b / c) / (a / (b * c)) = b ^ 2 := by
    field_simp [ha.ne', hb.ne', hc.ne']
  rw [hq, Real.sqrt_sq hb.le]

/-- Edge `(0, 1)` of `idealTriangleOfLengths ha hb hc` has $\lambda$-length $c$. -/
theorem idealTriangleOfLengths_lambda_01 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lambdaLength ((idealTriangleOfLengths ha hb hc).horocycles 0)
      ((idealTriangleOfLengths ha hb hc).horocycles 1) = c := by
  rw [idealTriangleOfLengths_horocycle_0, idealTriangleOfLengths_horocycle_1,
    lambdaLength_coe_coe 0 1 zero_ne_one]
  have hprod : (a / (b * c)) * (b / (a * c)) = (1 / c) ^ 2 := by
    field_simp [ha.ne', hb.ne', hc.ne']
  rw [hprod, Real.sqrt_sq (by positivity), zero_sub, abs_neg, abs_one]
  field_simp [hc.ne']

private def sl2RRot3 : SL(2, ℝ) :=
  ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩

private lemma sl2RRot3_smul_zero :
    (sl2RRot3 : PSL(2, ℝ)) • ((0 : ℝ) : IdealBoundary) = ((1 : ℝ) : IdealBoundary) := by
  rw [sl2R_smul_coe]
  simp [sl2RRot3]

private lemma sl2RRot3_smul_one :
    (sl2RRot3 : PSL(2, ℝ)) • ((1 : ℝ) : IdealBoundary) = ∞ := by
  rw [sl2R_smul_coe]
  simp [sl2RRot3]

private lemma sl2RRot3_smul_infty :
    (sl2RRot3 : PSL(2, ℝ)) • (∞ : IdealBoundary) = ((0 : ℝ) : IdealBoundary) := by
  rw [sl2R_smul_infty]
  simp [sl2RRot3]

private lemma exists_sl2R_standardize_coe_coe_infty {a b : ℝ} (hab : a < b) :
    ∃ g : SL(2, ℝ),
      (g : PSL(2, ℝ)) • (a : IdealBoundary) = ((0 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • (b : IdealBoundary) = ((1 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • (∞ : IdealBoundary) = ∞ := by
  let t := Real.sqrt (b - a)
  have ht : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have ht2 : t ^ 2 = b - a := Real.sq_sqrt (sub_pos.mpr hab).le
  let g : SL(2, ℝ) :=
    ⟨!![1 / t, -a / t; 0, t], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
      field_simp [ht.ne']
      ring⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [sl2R_smul_coe]
    simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul, zero_add, ht.ne', ↓reduceIte,
      OnePoint.coe_eq_coe]
    field_simp [ht.ne']
    ring
  · rw [sl2R_smul_coe]
    simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul, zero_add, ht.ne', ↓reduceIte,
      OnePoint.coe_eq_coe]
    field_simp [ht.ne']
    linarith [ht2]
  · rw [sl2R_smul_infty]
    simp [g]

private lemma exists_sl2R_standardize_coe_coe_coe_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ g : SL(2, ℝ),
      (g : PSL(2, ℝ)) • (a : IdealBoundary) = ((0 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • (b : IdealBoundary) = ((1 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • (c : IdealBoundary) = ∞ := by
  have hp : 0 < (b - a) * (c - b) * (c - a) :=
    mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)) (sub_pos.mpr (hab.trans hbc))
  let t := Real.sqrt ((b - a) * (c - b) * (c - a))
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have ht2 : t ^ 2 = (b - a) * (c - b) * (c - a) := Real.sq_sqrt hp.le
  let g : SL(2, ℝ) :=
    ⟨!![(b - c) / t, -(a * (b - c)) / t; (b - a) / t, -(c * (b - a)) / t], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
      field_simp [ht.ne']
      rw [ht2]
      ring⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [sl2R_smul_coe]
    have hden : g 1 0 * a + g 1 1 ≠ 0 := by
      simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val']
      have hne : (b - a) / t * a + -(c * (b - a)) / t = (b - a) * (a - c) / t := by ring
      rw [hne]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.ne')
        (sub_ne_zero.mpr (hab.trans hbc).ne)) ht.ne'
    rw [ite_eq_right_iff.mpr (fun h => absurd h hden), OnePoint.coe_eq_coe]
    simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val']
    have hnum : (b - c) / t * a + -(a * (b - c)) / t = 0 := by ring
    rw [hnum, zero_div]
  · rw [sl2R_smul_coe]
    have hden : g 1 0 * b + g 1 1 ≠ 0 := by
      simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val']
      have hne : (b - a) / t * b + -(c * (b - a)) / t = (b - a) * (b - c) / t := by ring
      rw [hne]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.ne') (sub_ne_zero.mpr hbc.ne)) ht.ne'
    rw [ite_eq_right_iff.mpr (fun h => absurd h hden), OnePoint.coe_eq_coe, div_eq_one_iff_eq hden]
    simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val']
    ring
  · rw [sl2R_smul_coe]
    have hden : g 1 0 * c + g 1 1 = 0 := by
      simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val']
      ring
    exact ite_eq_left_iff.mpr (fun h => absurd hden h)

/-- Every strictly cyclically ordered triple `(A, B, C)` on `IdealBoundary` can be carried to
`((0 : ℝ), (1 : ℝ), ∞)` by an element `g : SL(2, ℝ)`. -/
theorem exists_sl2R_standardize_triple {A B C : IdealBoundary} (h : CyclicOrder3 A B C) :
    ∃ g : SL(2, ℝ),
      (g : PSL(2, ℝ)) • A = ((0 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • B = ((1 : ℝ) : IdealBoundary) ∧
      (g : PSL(2, ℝ)) • C = ∞ := by
  rw [cyclicOrder3_def] at h
  induction A using OnePoint.rec <;>
    induction B using OnePoint.rec <;>
    induction C using OnePoint.rec <;>
    dsimp only at h
  · obtain ⟨g, hb, hc, hinf⟩ := exists_sl2R_standardize_coe_coe_infty h
    refine ⟨sl2RRot3 * g, ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, mul_smul, hinf, sl2RRot3_smul_infty]
    · rw [QuotientGroup.mk_mul, mul_smul, hb, sl2RRot3_smul_zero]
    · rw [QuotientGroup.mk_mul, mul_smul, hc, sl2RRot3_smul_one]
  · obtain ⟨g, hc, ha, hinf⟩ := exists_sl2R_standardize_coe_coe_infty h
    refine ⟨sl2RRot3 * (sl2RRot3 * g), ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, ha,
        sl2RRot3_smul_one, sl2RRot3_smul_infty]
    · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, hinf,
        sl2RRot3_smul_infty, sl2RRot3_smul_zero]
    · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, hc,
        sl2RRot3_smul_zero, sl2RRot3_smul_one]
  · exact exists_sl2R_standardize_coe_coe_infty h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_sl2R_standardize_coe_coe_coe_lt h1 h2
    · obtain ⟨g, hb, hc, ha⟩ := exists_sl2R_standardize_coe_coe_coe_lt h1 h2
      refine ⟨sl2RRot3 * g, ?_, ?_, ?_⟩
      · rw [QuotientGroup.mk_mul, mul_smul, ha, sl2RRot3_smul_infty]
      · rw [QuotientGroup.mk_mul, mul_smul, hb, sl2RRot3_smul_zero]
      · rw [QuotientGroup.mk_mul, mul_smul, hc, sl2RRot3_smul_one]
    · obtain ⟨g, hc, ha, hb⟩ := exists_sl2R_standardize_coe_coe_coe_lt h1 h2
      refine ⟨sl2RRot3 * (sl2RRot3 * g), ?_, ?_, ?_⟩
      · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, ha,
          sl2RRot3_smul_one, sl2RRot3_smul_infty]
      · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, hb,
          sl2RRot3_smul_infty, sl2RRot3_smul_zero]
      · rw [QuotientGroup.mk_mul, mul_smul, QuotientGroup.mk_mul, mul_smul, hc,
          sl2RRot3_smul_zero, sl2RRot3_smul_one]

private lemma idealTriangle_eq_of_standard_centers (P : IdealPolygon 3)
    (h0 : (P.horocycles 0).center = ((0 : ℝ) : IdealBoundary))
    (h1 : (P.horocycles 1).center = ((1 : ℝ) : IdealBoundary))
    (h2 : (P.horocycles 2).center = ∞) :
    ∀ i : Fin 3, P.horocycles i =
      (idealTriangleOfLengths
        (lambdaLength_pos (P.horocycles 1) (P.horocycles 2))
        (lambdaLength_pos (P.horocycles 0) (P.horocycles 2))
        (lambdaLength_pos (P.horocycles 0) (P.horocycles 1))).horocycles i := by
  rcases hP0 : P.horocycles 0 with ⟨c₀, p₀, hp₀⟩
  rcases hP1 : P.horocycles 1 with ⟨c₁, p₁, hp₁⟩
  rcases hP2 : P.horocycles 2 with ⟨c₂, p₂, hp₂⟩
  rw [hP0] at h0
  rw [hP1] at h1
  rw [hP2] at h2
  dsimp only at h0 h1 h2
  subst h0 h1 h2
  set a := lambdaLength ⟨((1 : ℝ) : IdealBoundary), p₁, hp₁⟩ ⟨∞, p₂, hp₂⟩
  set b := lambdaLength ⟨((0 : ℝ) : IdealBoundary), p₀, hp₀⟩ ⟨∞, p₂, hp₂⟩
  set c := lambdaLength ⟨((0 : ℝ) : IdealBoundary), p₀, hp₀⟩ ⟨((1 : ℝ) : IdealBoundary), p₁, hp₁⟩
  have ha_pos : 0 < a := lambdaLength_pos _ _
  have hb_pos : 0 < b := lambdaLength_pos _ _
  have hc_pos : 0 < c := lambdaLength_pos _ _
  have ha2 : a ^ 2 = p₂ / p₁ := by
    dsimp [a]
    rw [lambdaLength_coe_infty, Real.sq_sqrt (div_pos hp₂ hp₁).le]
  have hb2 : b ^ 2 = p₂ / p₀ := by
    dsimp [b]
    rw [lambdaLength_coe_infty, Real.sq_sqrt (div_pos hp₂ hp₀).le]
  have hc2 : c ^ 2 = 1 / (p₀ * p₁) := by
    dsimp [c]
    rw [lambdaLength_coe_coe 0 1 zero_ne_one, zero_sub, abs_neg, abs_one,
      div_pow, one_pow, Real.sq_sqrt (mul_pos hp₀ hp₁).le]
  have hp2_sq : p₂ ^ 2 = (a * b / c) ^ 2 := by
    rw [div_pow, mul_pow, ha2, hb2, hc2]
    field_simp [hp₀.ne', hp₁.ne', hp₂.ne']
  have hp2 : p₂ = a * b / c := by
    have hmul : (p₂ - a * b / c) * (p₂ + a * b / c) = 0 := by linarith
    have hsum : 0 < p₂ + a * b / c := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum.ne')
  have hp0 : p₀ = a / (b * c) := by
    have hb2' : p₀ = p₂ / b ^ 2 := by
      rw [hb2]
      field_simp [hp₀.ne', hp₂.ne']
    rw [hb2', hp2]
    field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne']
  have hp1 : p₁ = b / (a * c) := by
    have ha2' : p₁ = p₂ / a ^ 2 := by
      rw [ha2]
      field_simp [hp₁.ne', hp₂.ne']
    rw [ha2', hp2]
    field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne']
  intro i
  fin_cases i
  · change P.horocycles 0 = (idealTriangleOfLengths _ _ _).horocycles 0
    rw [idealTriangleOfLengths_horocycle_0, hP0]
    exact Horocycle.ext rfl hp0
  · change P.horocycles 1 = (idealTriangleOfLengths _ _ _).horocycles 1
    rw [idealTriangleOfLengths_horocycle_1, hP1]
    exact Horocycle.ext rfl hp1
  · change P.horocycles 2 = (idealTriangleOfLengths _ _ _).horocycles 2
    rw [idealTriangleOfLengths_horocycle_2, hP2]
    exact Horocycle.ext rfl hp2

/-- **Uniqueness of ideal hyperbolic triangles up to $\mathrm{SL}(2, \mathbb{R})$ isometry**:
any two ideal triangles `P, Q : IdealPolygon 3` with equal $\lambda$-lengths on `(1, 2)`,
`(0, 2)`, and `(0, 1)` are related by an element `g : SL(2, ℝ)`. -/
theorem idealTriangle_unique_up_to_isometry (P Q : IdealPolygon 3)
    (h12 : lambdaLength (P.horocycles 1) (P.horocycles 2) =
      lambdaLength (Q.horocycles 1) (Q.horocycles 2))
    (h02 : lambdaLength (P.horocycles 0) (P.horocycles 2) =
      lambdaLength (Q.horocycles 0) (Q.horocycles 2))
    (h01 : lambdaLength (P.horocycles 0) (P.horocycles 1) =
      lambdaLength (Q.horocycles 0) (Q.horocycles 1)) :
    ∃ g : SL(2, ℝ), ∀ i : Fin 3, g • P.horocycles i = Q.horocycles i := by
  obtain ⟨gP, hP0, hP1, hP2⟩ :=
    exists_sl2R_standardize_triple (P.cyclic_centers 0 1 2 (by decide) (by decide))
  obtain ⟨gQ, hQ0, hQ1, hQ2⟩ :=
    exists_sl2R_standardize_triple (Q.cyclic_centers 0 1 2 (by decide) (by decide))
  let P' := gP • P
  let Q' := gQ • Q
  have hP'_eq := idealTriangle_eq_of_standard_centers P'
    (by simp [P', Horocycle.center_smul, hP0])
    (by simp [P', Horocycle.center_smul, hP1])
    (by simp [P', Horocycle.center_smul, hP2])
  have hQ'_eq := idealTriangle_eq_of_standard_centers Q'
    (by simp [Q', Horocycle.center_smul, hQ0])
    (by simp [Q', Horocycle.center_smul, hQ1])
    (by simp [Q', Horocycle.center_smul, hQ2])
  have ha_eq : lambdaLength (P'.horocycles 1) (P'.horocycles 2) =
      lambdaLength (Q'.horocycles 1) (Q'.horocycles 2) := by
    simpa [P', Q'] using h12
  have hb_eq : lambdaLength (P'.horocycles 0) (P'.horocycles 2) =
      lambdaLength (Q'.horocycles 0) (Q'.horocycles 2) := by
    simpa [P', Q'] using h02
  have hc_eq : lambdaLength (P'.horocycles 0) (P'.horocycles 1) =
      lambdaLength (Q'.horocycles 0) (Q'.horocycles 1) := by
    simpa [P', Q'] using h01
  have htri :
      idealTriangleOfLengths
        (lambdaLength_pos (P'.horocycles 1) (P'.horocycles 2))
        (lambdaLength_pos (P'.horocycles 0) (P'.horocycles 2))
        (lambdaLength_pos (P'.horocycles 0) (P'.horocycles 1)) =
      idealTriangleOfLengths
        (lambdaLength_pos (Q'.horocycles 1) (Q'.horocycles 2))
        (lambdaLength_pos (Q'.horocycles 0) (Q'.horocycles 2))
        (lambdaLength_pos (Q'.horocycles 0) (Q'.horocycles 1)) := by
    simp only [ha_eq, hb_eq, hc_eq]
  refine ⟨gQ⁻¹ * gP, fun i => ?_⟩
  have hi' : gP • P.horocycles i = gQ • Q.horocycles i := by
    have h1 : P'.horocycles i = Q'.horocycles i := by
      rw [hP'_eq i, hQ'_eq i, htri]
    simpa only [P', Q', IdealPolygon.horocycles_smul] using h1
  rw [mul_smul, hi', inv_smul_smul]

end IdealTriangles

end

end Papers.arxiv_2305_11945
