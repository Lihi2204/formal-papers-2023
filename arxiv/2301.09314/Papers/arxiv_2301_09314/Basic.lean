module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Basic Definitions and Unconstrained Hooke Energy of Tripod Spiders (`arXiv:2301.09314v1`)

This module sets up the planar Euclidean geometry and unconstrained / weighted Hooke potential
functions for tripod (3-leg) spider linkages from Section 2.1 and Section 2.4 of
Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and Coulomb Energy of Tripod Spiders"*
(`arXiv:2301.09314v1`).

## Main declarations

- `Papers.arxiv_2301_09314.Plane`: canonical planar carrier `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2301_09314.closedDisc`, `openDisc`, `boundaryCircle`, `annulus`,
  `maxDiscWorkspace`, `threeHoleWorkspace`: planar discs, circles, annuli, and spider workspaces
  built from `Metric.closedBall`, `Metric.ball`, and `Metric.sphere`.
- `Papers.arxiv_2301_09314.circleRayPoint`, `circleOppRayPoint`: the two intersection points
  of the line through `P` and `Z` with `boundaryCircle P R`.
- `Papers.arxiv_2301_09314.centroid`, `weightedBarycenter`: equal-weight and weighted centers of
  gravity of the three foot points `A, B, C`.
- `Papers.arxiv_2301_09314.hookeEnergy`, `weightedHookeEnergy`: unweighted and weighted Hooke
  potential functions of the spider center `x`.
- `Papers.arxiv_2301_09314.hookeEnergy_eq_three_norm_sq_add`,
  `Papers.arxiv_2301_09314.hookeEnergy_levelSet_eq_boundaryCircle`: completion-of-squares
  identity $H(x) = 3\|x - z\|^2 + H(z)$ and circular level sets.
- `Papers.arxiv_2301_09314.hookeEnergy_strict_globalMin`,
  `Papers.arxiv_2301_09314.fderiv_hookeEnergy_eq_zero_iff`,
  `Papers.arxiv_2301_09314.hookeEnergy_isNondegenerateCriticalPoint_centroid`,
  `Papers.arxiv_2301_09314.hookeEnergy_morseIndex_centroid`: critical point and Morse index
  analysis of $H$.
- `Papers.arxiv_2301_09314.weightedHookeEnergy_eq_weightedBarycenter`,
  `Papers.arxiv_2301_09314.weightedHookeEnergy_morseIndex_barycenter`,
  `Papers.arxiv_2301_09314.mem_triangle_interior_iff_barycentric`,
  `Papers.arxiv_2301_09314.weightedHookeControl_exists`,
  `Papers.arxiv_2301_09314.weightedHookeControl_triangle_interior`: weighted Hooke potential
  analysis and robust control to any point in the open base triangle.

## Source correspondence

- Section 2.1 (`Spider3Leg_Jan12.tex`, lines 126–142): unconstrained Hooke energy $H(x)$, unique
  stationary point $z = \frac{1}{3}(a + b + c)$, completion of squares, and circular level sets.
- Section 2.4 (`Spider3Leg_Jan12.tex`, lines 214–224): weighted Hooke energy
  $H_{\alpha,\beta,\gamma}$, barycentric minimum $Z = (\alpha : \beta : \gamma)$, and robust
  control inside $\triangle ABC$.

## Formalization Notes

In `Spider3Leg_Jan12.tex` line 141, the expansion is written $H(X) = \|x - z\|^2 + K$ with
$K = \|a\|^2 + \|b\|^2 + \|c\|^2 - \|z\|^2$; the exact identity proved in
`hookeEnergy_eq_three_norm_sq_add` has a factor of $3$ in front of both $\|x - z\|^2$ and
$\|z\|^2$.
-/

public section

open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

/-- The Euclidean plane $\mathbb{R}^2$ equipped with its canonical inner product structure. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Closed disc of center `P` and radius `R` in the plane. -/
@[expose] noncomputable def closedDisc (P : Plane) (R : ℝ) : Set Plane :=
  Metric.closedBall P R

/-- Open disc of center `P` and radius `R` in the plane. -/
@[expose] noncomputable def openDisc (P : Plane) (R : ℝ) : Set Plane :=
  Metric.ball P R

/-- Circle of center `P` and radius `R` in the plane. -/
@[expose] noncomputable def boundaryCircle (P : Plane) (R : ℝ) : Set Plane :=
  Metric.sphere P R

/-- Closed annulus of center `P`, inner radius `r`, and outer radius `R`. -/
@[expose] noncomputable def annulus (P : Plane) (r R : ℝ) : Set Plane :=
  Metric.closedBall P R \ Metric.ball P r

@[simp]
theorem mem_closedDisc_iff {P x : Plane} {R : ℝ} :
    x ∈ closedDisc P R ↔ dist x P ≤ R :=
  Metric.mem_closedBall

@[simp]
theorem mem_openDisc_iff {P x : Plane} {R : ℝ} :
    x ∈ openDisc P R ↔ dist x P < R :=
  Metric.mem_ball

@[simp]
theorem mem_boundaryCircle_iff {P x : Plane} {R : ℝ} :
    x ∈ boundaryCircle P R ↔ dist x P = R :=
  Metric.mem_sphere

@[simp]
theorem mem_annulus_iff {P x : Plane} {r R : ℝ} :
    x ∈ annulus P r R ↔ r ≤ dist x P ∧ dist x P ≤ R := by
  simp [annulus, not_lt, and_comm]

/-- Maximal-length constraint workspace $W = D_A \cap D_B \cap D_C$. -/
@[expose] noncomputable def maxDiscWorkspace (A B C : Plane) (R_A R_B R_C : ℝ) : Set Plane :=
  closedDisc A R_A ∩ closedDisc B R_B ∩ closedDisc C R_C

/-- Exact defining characterization of membership in `maxDiscWorkspace`. -/
@[simp]
theorem mem_maxDiscWorkspace_iff {A B C x : Plane} {R_A R_B R_C : ℝ} :
    x ∈ maxDiscWorkspace A B C R_A R_B R_C ↔
      dist x A ≤ R_A ∧ dist x B ≤ R_B ∧ dist x C ≤ R_C := by
  simp [maxDiscWorkspace, and_assoc]

/-- Two-sided length constraint workspace
$W = (D_A \cap D_B \cap D_C) \setminus (B(A, r_A) \cup B(B, r_B) \cup B(C, r_C))$. -/
@[expose] noncomputable def threeHoleWorkspace (A B C : Plane)
    (R_A R_B R_C r_A r_B r_C : ℝ) : Set Plane :=
  maxDiscWorkspace A B C R_A R_B R_C \ (openDisc A r_A ∪ openDisc B r_B ∪ openDisc C r_C)

/-- Exact defining characterization of membership in `threeHoleWorkspace`. -/
@[simp]
theorem mem_threeHoleWorkspace_iff {A B C x : Plane} {R_A R_B R_C r_A r_B r_C : ℝ} :
    x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ↔
      r_A ≤ dist x A ∧ dist x A ≤ R_A ∧ r_B ≤ dist x B ∧ dist x B ≤ R_B ∧
        r_C ≤ dist x C ∧ dist x C ≤ R_C := by
  simp [threeHoleWorkspace, not_or, not_lt]
  tauto

/-- Point on `boundaryCircle P R` in the direction from `P` toward `Z`:
$P + \frac{R}{\|Z - P\|}(Z - P)$. -/
noncomputable def circleRayPoint (P Z : Plane) (R : ℝ) : Plane :=
  P + (R / dist Z P) • (Z - P)

/-- Exact defining formula for `circleRayPoint`. -/
theorem circleRayPoint_def (P Z : Plane) (R : ℝ) :
    circleRayPoint P Z R = P + (R / dist Z P) • (Z - P) := by
  rfl

/-- Point on `boundaryCircle P R` in the direction opposite `Z - P`:
$P - \frac{R}{\|Z - P\|}(Z - P)$. -/
noncomputable def circleOppRayPoint (P Z : Plane) (R : ℝ) : Plane :=
  P - (R / dist Z P) • (Z - P)

/-- Exact defining formula for `circleOppRayPoint`. -/
theorem circleOppRayPoint_def (P Z : Plane) (R : ℝ) :
    circleOppRayPoint P Z R = P - (R / dist Z P) • (Z - P) := by
  rfl

/-- `circleRayPoint P Z R` lies on `boundaryCircle P R` when `0 ≤ R` and `Z ≠ P`. -/
theorem circleRayPoint_mem_boundaryCircle {P Z : Plane} {R : ℝ} (hR : 0 ≤ R) (hZP : Z ≠ P) :
    circleRayPoint P Z R ∈ boundaryCircle P R := by
  rw [mem_boundaryCircle_iff, circleRayPoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR dist_nonneg), ← dist_eq_norm,
    div_mul_cancel₀ _ (dist_ne_zero.mpr hZP)]

/-- `circleOppRayPoint P Z R` lies on `boundaryCircle P R` when `0 ≤ R` and `Z ≠ P`. -/
theorem circleOppRayPoint_mem_boundaryCircle {P Z : Plane} {R : ℝ} (hR : 0 ≤ R) (hZP : Z ≠ P) :
    circleOppRayPoint P Z R ∈ boundaryCircle P R := by
  rw [mem_boundaryCircle_iff, circleOppRayPoint_def, dist_eq_norm, sub_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR dist_nonneg),
    ← dist_eq_norm, div_mul_cancel₀ _ (dist_ne_zero.mpr hZP)]

/-- `circleRayPoint P Z R` and `circleOppRayPoint P Z R` are distinct when `0 < R` and `Z ≠ P`. -/
theorem circleRayPoint_ne_circleOppRayPoint {P Z : Plane} {R : ℝ} (hR : 0 < R) (hZP : Z ≠ P) :
    circleRayPoint P Z R ≠ circleOppRayPoint P Z R := by
  intro heq
  rw [circleRayPoint_def, circleOppRayPoint_def] at heq
  have h0 : ((2 : ℝ) * (R / dist Z P)) • (Z - P) = 0 := by
    have hdiff : P + (R / dist Z P) • (Z - P) - (P - (R / dist Z P) • (Z - P)) = 0 :=
      sub_eq_zero.mpr heq
    calc
      ((2 : ℝ) * (R / dist Z P)) • (Z - P)
          = P + (R / dist Z P) • (Z - P) - (P - (R / dist Z P) • (Z - P)) := by module
      _ = 0 := hdiff
  rcases smul_eq_zero.mp h0 with hcoef | hvec
  · have hpos : 0 < 2 * (R / dist Z P) := mul_pos two_pos (div_pos hR (dist_pos.mpr hZP))
    exact hpos.ne' hcoef
  · exact hZP (sub_eq_zero.mp hvec)

/-- Center of gravity (centroid) $z = \frac{1}{3}(a + b + c)$ of three points $A, B, C$. -/
@[expose] noncomputable def centroid (A B C : Plane) : Plane :=
  ((3 : ℝ)⁻¹) • (A + B + C)

/-- Exact defining formula for `centroid`. -/
theorem centroid_def (A B C : Plane) :
    centroid A B C = ((3 : ℝ)⁻¹) • (A + B + C) :=
  rfl

/-- Weighted barycenter $Z_{\alpha,\beta,\gamma} = \frac{\alpha A + \beta B + \gamma C}
{\alpha + \beta + \gamma}$ for weights $\alpha, \beta, \gamma$. -/
@[expose] noncomputable def weightedBarycenter (A B C : Plane) (α β γ : ℝ) : Plane :=
  (α + β + γ)⁻¹ • (α • A + β • B + γ • C)

/-- Exact defining formula for `weightedBarycenter`. -/
theorem weightedBarycenter_def (A B C : Plane) (α β γ : ℝ) :
    weightedBarycenter A B C α β γ = (α + β + γ)⁻¹ • (α • A + β • B + γ • C) :=
  rfl

/-- Unconstrained Hooke potential energy $H(x) = \|x - a\|^2 + \|x - b\|^2 + \|x - c\|^2$ of a
tripod spider with foot points $A, B, C$ and center $x$. -/
@[expose] noncomputable def hookeEnergy (A B C x : Plane) : ℝ :=
  ‖x - A‖ ^ 2 + ‖x - B‖ ^ 2 + ‖x - C‖ ^ 2

/-- Exact defining formula for `hookeEnergy`. -/
theorem hookeEnergy_def (A B C x : Plane) :
    hookeEnergy A B C x = ‖x - A‖ ^ 2 + ‖x - B‖ ^ 2 + ‖x - C‖ ^ 2 :=
  rfl

/-- Weighted Hooke potential energy
$H_{\alpha,\beta,\gamma}(x) = \alpha\|x - a\|^2 + \beta\|x - b\|^2 + \gamma\|x - c\|^2$. -/
@[expose] noncomputable def weightedHookeEnergy (A B C : Plane) (α β γ : ℝ) (x : Plane) : ℝ :=
  α * ‖x - A‖ ^ 2 + β * ‖x - B‖ ^ 2 + γ * ‖x - C‖ ^ 2

/-- Exact defining formula for `weightedHookeEnergy`. -/
theorem weightedHookeEnergy_def (A B C : Plane) (α β γ : ℝ) (x : Plane) :
    weightedHookeEnergy A B C α β γ x = α * ‖x - A‖ ^ 2 + β * ‖x - B‖ ^ 2 + γ * ‖x - C‖ ^ 2 :=
  rfl

/-- Unit weights recover the unweighted Hooke energy. -/
@[simp]
theorem weightedHookeEnergy_one (A B C x : Plane) :
    weightedHookeEnergy A B C 1 1 1 x = hookeEnergy A B C x := by
  simp [weightedHookeEnergy, hookeEnergy]

/-- Equal weights recover the centroid. -/
@[simp]
theorem weightedBarycenter_one (A B C : Plane) :
    weightedBarycenter A B C 1 1 1 = centroid A B C := by
  simp only [weightedBarycenter, centroid, one_smul]
  norm_num

/-- Vector identity $(A - Z) + (B - Z) + (C - Z) = 0$ for the centroid $Z$. -/
theorem sub_centroid_sum_eq_zero (A B C : Plane) :
    (A - centroid A B C) + (B - centroid A B C) + (C - centroid A B C) = 0 := by
  simp only [centroid_def]
  module

/-- Exact completion-of-squares expansion for the unweighted Hooke energy:
$H(x) = 3\|x - z\|^2 + H(z)$, where $z = \frac{1}{3}(a + b + c)$. -/
theorem hookeEnergy_eq_three_norm_sq_add (A B C x : Plane) :
    hookeEnergy A B C x = 3 * ‖x - centroid A B C‖ ^ 2 + hookeEnergy A B C (centroid A B C) := by
  set z := centroid A B C
  have hsum : (z - A) + (z - B) + (z - C) = 0 := by
    have h0 := sub_centroid_sum_eq_zero A B C
    calc
      (z - A) + (z - B) + (z - C) = -((A - z) + (B - z) + (C - z)) := by abel
      _ = 0 := by rw [h0, neg_zero]
  have hA : ‖x - A‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, z - A⟫ + ‖z - A‖ ^ 2 := by
    have hsplit : x - A = (x - z) + (z - A) := by abel
    rw [hsplit, norm_add_sq_real]
  have hB : ‖x - B‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, z - B⟫ + ‖z - B‖ ^ 2 := by
    have hsplit : x - B = (x - z) + (z - B) := by abel
    rw [hsplit, norm_add_sq_real]
  have hC : ‖x - C‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, z - C⟫ + ‖z - C‖ ^ 2 := by
    have hsplit : x - C = (x - z) + (z - C) := by abel
    rw [hsplit, norm_add_sq_real]
  have hinner : ⟪x - z, z - A⟫ + ⟪x - z, z - B⟫ + ⟪x - z, z - C⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
  simp only [hookeEnergy_def, hA, hB, hC]
  linarith

/-- Explicit value of $H(z)$ at the centroid:
$H(z) = \|a\|^2 + \|b\|^2 + \|c\|^2 - 3\|z\|^2$. -/
theorem hookeEnergy_centroid_eq (A B C : Plane) :
    hookeEnergy A B C (centroid A B C) =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - 3 * ‖centroid A B C‖ ^ 2 := by
  have h0 := hookeEnergy_eq_three_norm_sq_add A B C 0
  have hz0 : ‖(0 : Plane) - centroid A B C‖ ^ 2 = ‖centroid A B C‖ ^ 2 := by
    rw [zero_sub, norm_neg]
  have hH0 : hookeEnergy A B C 0 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
    simp [hookeEnergy_def]
  rw [hH0, hz0] at h0
  linarith

/-- The centroid $z = \frac{1}{3}(a + b + c)$ is the strict global minimum of the Hooke energy
on $\mathbb{R}^2$. -/
theorem hookeEnergy_strict_globalMin (A B C x : Plane) (hx : x ≠ centroid A B C) :
    hookeEnergy A B C (centroid A B C) < hookeEnergy A B C x := by
  rw [hookeEnergy_eq_three_norm_sq_add A B C x]
  have hpos : 0 < ‖x - centroid A B C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  linarith

/-- Non-strict global minimality of the centroid for the Hooke energy. -/
theorem hookeEnergy_le_of_centroid (A B C x : Plane) :
    hookeEnergy A B C (centroid A B C) ≤ hookeEnergy A B C x := by
  by_cases hx : x = centroid A B C
  · subst hx; exact le_rfl
  · exact (hookeEnergy_strict_globalMin A B C x hx).le

/-- Level sets of the Hooke energy are circles centered at the centroid:
$H(x) = c \iff 3\|x - z\|^2 = c - H(z)$. -/
theorem hookeEnergy_eq_iff (A B C x : Plane) (c : ℝ) :
    hookeEnergy A B C x = c ↔
      3 * ‖x - centroid A B C‖ ^ 2 = c - hookeEnergy A B C (centroid A B C) := by
  rw [hookeEnergy_eq_three_norm_sq_add A B C x]
  constructor <;> intro h <;> linarith

/-- Each nonempty level set $\{x \mid H(x) = c\}$ of the Hooke energy is the circle centered at the
centroid of radius $\sqrt{(c - H(z))/3}$. -/
theorem hookeEnergy_levelSet_eq_boundaryCircle (A B C : Plane) {c : ℝ}
    (hc : hookeEnergy A B C (centroid A B C) ≤ c) :
    {x : Plane | hookeEnergy A B C x = c} =
      boundaryCircle (centroid A B C)
        (Real.sqrt ((c - hookeEnergy A B C (centroid A B C)) / 3)) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_boundaryCircle_iff, dist_eq_norm, hookeEnergy_eq_iff]
  have hdiff : 0 ≤ (c - hookeEnergy A B C (centroid A B C)) / 3 := by linarith
  constructor
  · intro hx
    have hsq : ‖x - centroid A B C‖ ^ 2 = (c - hookeEnergy A B C (centroid A B C)) / 3 := by
      linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · intro hx
    have hsq := congrArg (· ^ 2) hx
    rw [Real.sq_sqrt hdiff] at hsq
    linarith

/-- The Fréchet derivative of $x \mapsto \|x - P\|^2$ is $v \mapsto 2\langle x - P, v\rangle$. -/
theorem hasFDerivAt_norm_sq_sub (P x : Plane) :
    HasFDerivAt (fun y : Plane ↦ ‖y - P‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (x - P))) x := by
  have h1 : HasFDerivAt (fun y : Plane ↦ y - P) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const P
  convert h1.norm_sq using 1
  ext v
  simp [two_smul]

/-- Exact Fréchet derivative of `hookeEnergy A B C` at `x`:
$DH(x)(v) = 6 \langle x - z, v \rangle = \langle 6x - 2(a + b + c), v \rangle$. -/
theorem hasFDerivAt_hookeEnergy (A B C x : Plane) :
    HasFDerivAt (hookeEnergy A B C)
      ((6 : ℝ) • innerSL ℝ (x - centroid A B C)) x := by
  have hA := hasFDerivAt_norm_sq_sub A x
  have hB := hasFDerivAt_norm_sq_sub B x
  have hC := hasFDerivAt_norm_sq_sub C x
  refine ((hA.add hB).add hC).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, centroid_def]
  have hid : (x - A) + (x - B) + (x - C) = (3 : ℝ) • (x - ((3 : ℝ)⁻¹) • (A + B + C)) := by
    module
  have hlin : ⟪x - A, v⟫ + ⟪x - B, v⟫ + ⟪x - C, v⟫ =
      3 * ⟪x - ((3 : ℝ)⁻¹) • (A + B + C), v⟫ := by
    rw [← inner_add_left, ← inner_add_left, hid, real_inner_smul_left]
  linarith

/-- `hookeEnergy A B C` is smooth ($C^\infty$) on the plane. -/
theorem contDiff_hookeEnergy (A B C : Plane) :
    ContDiff ℝ ∞ (hookeEnergy A B C) := by
  have hid : ContDiff ℝ ∞ (id : Plane → Plane) := contDiff_id
  have hA : ContDiff ℝ ∞ (fun x : Plane ↦ ‖x - A‖ ^ 2) :=
    ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const)
  have hB : ContDiff ℝ ∞ (fun x : Plane ↦ ‖x - B‖ ^ 2) :=
    ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const)
  have hC : ContDiff ℝ ∞ (fun x : Plane ↦ ‖x - C‖ ^ 2) :=
    ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const)
  exact (hA.add hB).add hC

/-- Characterization of stationary points of `hookeEnergy A B C`:
$\nabla H(x) = 0 \iff x = \frac{1}{3}(a + b + c)$. -/
theorem fderiv_hookeEnergy_eq_zero_iff (A B C x : Plane) :
    fderiv ℝ (hookeEnergy A B C) x = 0 ↔ x = centroid A B C := by
  rw [(hasFDerivAt_hookeEnergy A B C x).fderiv]
  constructor
  · intro h
    have hv := DFunLike.congr_fun h (x - centroid A B C)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_apply, real_inner_self_eq_norm_sq, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hv
    exact hv
  · intro hx
    subst hx
    ext v
    simp

/-- At any point `x`, the Hessian quadratic form of `hookeEnergy A B C` is $v \mapsto 6\|v\|^2$. -/
theorem hessianQuadraticForm_hookeEnergy (A B C x v : Plane) :
    TauCeti.hessianQuadraticForm (hookeEnergy A B C) x v = 6 * ‖v‖ ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply]
  have hfd : fderiv ℝ (hookeEnergy A B C) =
      fun y ↦ (6 : ℝ) • innerSL ℝ (y - centroid A B C) := by
    ext y w
    rw [(hasFDerivAt_hookeEnergy A B C y).fderiv]
  rw [hfd]
  have hlin : HasFDerivAt (fun y : Plane ↦ (6 : ℝ) • innerSL ℝ (y - centroid A B C))
      ((6 : ℝ) • (innerSL ℝ).toContinuousLinearMap) x := by
    have hsub : HasFDerivAt (fun y : Plane ↦ y - centroid A B C)
        (ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).sub_const (centroid A B C)
    have hinner : HasFDerivAt (fun u : Plane ↦ innerSL ℝ u)
        (innerSL ℝ).toContinuousLinearMap (x - centroid A B C) :=
      (innerSL ℝ).hasFDerivAt
    exact (hinner.comp x hsub).const_smul (6 : ℝ)
  rw [hlin.fderiv]
  simp

/-- The centroid $z$ is a nondegenerate critical point of `hookeEnergy A B C` with Morse
index $0$. -/
theorem hookeEnergy_isNondegenerateCriticalPoint_centroid (A B C : Plane) :
    TauCeti.IsNondegenerateCriticalPoint (hookeEnergy A B C) (centroid A B C) := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
  refine ⟨(contDiff_hookeEnergy A B C).contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞),
    (fderiv_hookeEnergy_eq_zero_iff A B C (centroid A B C)).mpr rfl, ?_⟩
  have haniso :
      (TauCeti.hessianQuadraticForm (hookeEnergy A B C) (centroid A B C)).Anisotropic := by
    intro v hv
    rw [hessianQuadraticForm_hookeEnergy] at hv
    have hsq : ‖v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact haniso.nondegenerate

section
open TauCeti (morseIndex_eq_zero_of_posDef)

/-- The Morse index of `hookeEnergy A B C` at the centroid $z$ is $0$. -/
theorem hookeEnergy_morseIndex_centroid (A B C : Plane) :
    TauCeti.morseIndex (hookeEnergy A B C) (centroid A B C) = 0 := by
  apply morseIndex_eq_zero_of_posDef
  intro v hv
  rw [hessianQuadraticForm_hookeEnergy]
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))

end

/-- Weighted barycenter equilibrium identity:
$\alpha(Z - A) + \beta(Z - B) + \gamma(Z - C) = 0$ when $\alpha + \beta + \gamma \ne 0$. -/
theorem weighted_sub_barycenter_sum_eq_zero (A B C : Plane) {α β γ : ℝ}
    (hsum : α + β + γ ≠ 0) :
    α • (weightedBarycenter A B C α β γ - A) +
      β • (weightedBarycenter A B C α β γ - B) +
      γ • (weightedBarycenter A B C α β γ - C) = 0 := by
  set Z := weightedBarycenter A B C α β γ
  have hZ : (α + β + γ) • Z = α • A + β • B + γ • C := by
    simp only [Z, weightedBarycenter_def, smul_smul, mul_inv_cancel₀ hsum, one_smul]
  calc
    α • (Z - A) + β • (Z - B) + γ • (Z - C)
        = (α + β + γ) • Z - (α • A + β • B + γ • C) := by module
    _ = 0 := by rw [hZ, sub_self]

/-- Exact completion-of-squares expansion for the weighted Hooke energy (Section 2.4):
$H_{\alpha,\beta,\gamma}(x) = (\alpha + \beta + \gamma)\|x - Z\|^2 + H_{\alpha,\beta,\gamma}(Z)$
where $Z = (\alpha + \beta + \gamma)^{-1}(\alpha A + \beta B + \gamma C)$ and
$\alpha + \beta + \gamma \ne 0$. -/
theorem weightedHookeEnergy_eq_weightedBarycenter (A B C x : Plane) {α β γ : ℝ}
    (hsum : α + β + γ ≠ 0) :
    weightedHookeEnergy A B C α β γ x =
      (α + β + γ) * ‖x - weightedBarycenter A B C α β γ‖ ^ 2 +
        weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) := by
  set Z := weightedBarycenter A B C α β γ
  have hvec := weighted_sub_barycenter_sum_eq_zero A B C hsum
  have hA : ‖x - A‖ ^ 2 = ‖x - Z‖ ^ 2 + 2 * ⟪x - Z, Z - A⟫ + ‖Z - A‖ ^ 2 := by
    have hsplit : x - A = (x - Z) + (Z - A) := by abel
    rw [hsplit, norm_add_sq_real]
  have hB : ‖x - B‖ ^ 2 = ‖x - Z‖ ^ 2 + 2 * ⟪x - Z, Z - B⟫ + ‖Z - B‖ ^ 2 := by
    have hsplit : x - B = (x - Z) + (Z - B) := by abel
    rw [hsplit, norm_add_sq_real]
  have hC : ‖x - C‖ ^ 2 = ‖x - Z‖ ^ 2 + 2 * ⟪x - Z, Z - C⟫ + ‖Z - C‖ ^ 2 := by
    have hsplit : x - C = (x - Z) + (Z - C) := by abel
    rw [hsplit, norm_add_sq_real]
  have hinner : α * ⟪x - Z, Z - A⟫ + β * ⟪x - Z, Z - B⟫ + γ * ⟪x - Z, Z - C⟫ = 0 := by
    have h1 : α * ⟪x - Z, Z - A⟫ = ⟪x - Z, α • (Z - A)⟫ := by rw [inner_smul_right]
    have h2 : β * ⟪x - Z, Z - B⟫ = ⟪x - Z, β • (Z - B)⟫ := by rw [inner_smul_right]
    have h3 : γ * ⟪x - Z, Z - C⟫ = ⟪x - Z, γ • (Z - C)⟫ := by rw [inner_smul_right]
    rw [h1, h2, h3, ← inner_add_right, ← inner_add_right, hvec, inner_zero_right]
  simp only [weightedHookeEnergy_def, hA, hB, hC]
  linarith

/-- For positive weights $\alpha, \beta, \gamma > 0$, the weighted barycenter
$Z_{\alpha,\beta,\gamma}$ is the strict global minimum of $H_{\alpha,\beta,\gamma}$ on
$\mathbb{R}^2$. -/
theorem weightedHookeEnergy_strict_globalMin (A B C x : Plane) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hx : x ≠ weightedBarycenter A B C α β γ) :
    weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) <
      weightedHookeEnergy A B C α β γ x := by
  have hsum : 0 < α + β + γ := by linarith
  rw [weightedHookeEnergy_eq_weightedBarycenter A B C x hsum.ne']
  have hpos : 0 < ‖x - weightedBarycenter A B C α β γ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hmul : 0 < (α + β + γ) * ‖x - weightedBarycenter A B C α β γ‖ ^ 2 :=
    mul_pos hsum hpos
  linarith

/-- Level sets of the weighted Hooke energy with $\alpha + \beta + \gamma \ne 0$ satisfy
$H_{\alpha,\beta,\gamma}(x) = c \iff
(\alpha + \beta + \gamma)\|x - Z\|^2 = c - H_{\alpha,\beta,\gamma}(Z)$. -/
theorem weightedHookeEnergy_eq_iff (A B C x : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0)
    (c : ℝ) :
    weightedHookeEnergy A B C α β γ x = c ↔
      (α + β + γ) * ‖x - weightedBarycenter A B C α β γ‖ ^ 2 =
        c - weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) := by
  rw [weightedHookeEnergy_eq_weightedBarycenter A B C x hsum]
  constructor <;> intro h <;> linarith

/-- Each nonempty level set of a positively-weighted Hooke energy is a circle centered at the
weighted barycenter $Z_{\alpha,\beta,\gamma}$. -/
theorem weightedHookeEnergy_levelSet_eq_boundaryCircle (A B C : Plane) {α β γ c : ℝ}
    (hsum : 0 < α + β + γ)
    (hc : weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ) ≤ c) :
    {x : Plane | weightedHookeEnergy A B C α β γ x = c} =
      boundaryCircle (weightedBarycenter A B C α β γ)
        (Real.sqrt ((c - weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ)) /
          (α + β + γ))) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_boundaryCircle_iff, dist_eq_norm,
    weightedHookeEnergy_eq_iff A B C x hsum.ne' c]
  have hdiff :
      0 ≤ (c - weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ)) /
        (α + β + γ) :=
    div_nonneg (sub_nonneg.mpr hc) hsum.le
  constructor
  · intro hx
    have hsq :
        ‖x - weightedBarycenter A B C α β γ‖ ^ 2 =
          (c - weightedHookeEnergy A B C α β γ (weightedBarycenter A B C α β γ)) /
            (α + β + γ) := by
      exact (eq_div_iff hsum.ne').mpr (by linarith)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · intro hx
    have hsq := congrArg (· ^ 2) hx
    rw [Real.sq_sqrt hdiff] at hsq
    have hmul := congrArg ((α + β + γ) * ·) hsq
    rw [mul_div_cancel₀ _ hsum.ne'] at hmul
    exact hmul

/-- Exact Fréchet derivative of `weightedHookeEnergy A B C α β γ` at `x`:
$D H_{\alpha,\beta,\gamma}(x)(v) = 2(\alpha + \beta + \gamma)\langle x - Z, v\rangle$ when
$\alpha + \beta + \gamma \ne 0$. -/
theorem hasFDerivAt_weightedHookeEnergy (A B C x : Plane) {α β γ : ℝ} (hsum : α + β + γ ≠ 0) :
    HasFDerivAt (weightedHookeEnergy A B C α β γ)
      ((2 * (α + β + γ)) • innerSL ℝ (x - weightedBarycenter A B C α β γ)) x := by
  have hA := (hasFDerivAt_norm_sq_sub A x).const_mul α
  have hB := (hasFDerivAt_norm_sq_sub B x).const_mul β
  have hC := (hasFDerivAt_norm_sq_sub C x).const_mul γ
  refine ((hA.add hB).add hC).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hZ : (α + β + γ) • weightedBarycenter A B C α β γ = α • A + β • B + γ • C := by
    simp only [weightedBarycenter_def, smul_smul, mul_inv_cancel₀ hsum, one_smul]
  have hid :
      α • (x - A) + β • (x - B) + γ • (x - C) =
        (α + β + γ) • (x - weightedBarycenter A B C α β γ) := by
    calc
      α • (x - A) + β • (x - B) + γ • (x - C)
          = (α + β + γ) • x - (α • A + β • B + γ • C) := by module
      _ = (α + β + γ) • x - (α + β + γ) • weightedBarycenter A B C α β γ := by rw [hZ]
      _ = (α + β + γ) • (x - weightedBarycenter A B C α β γ) := by module
  have hlin :
      α * ⟪x - A, v⟫ + β * ⟪x - B, v⟫ + γ * ⟪x - C, v⟫ =
        (α + β + γ) * ⟪x - weightedBarycenter A B C α β γ, v⟫ := by
    rw [← real_inner_smul_left (x - A), ← real_inner_smul_left (x - B),
      ← real_inner_smul_left (x - C), ← inner_add_left, ← inner_add_left, hid,
      real_inner_smul_left]
  linarith

/-- `weightedHookeEnergy A B C α β γ` is smooth ($C^\infty$) on the plane. -/
theorem contDiff_weightedHookeEnergy (A B C : Plane) (α β γ : ℝ) :
    ContDiff ℝ ∞ (weightedHookeEnergy A B C α β γ) := by
  have hid : ContDiff ℝ ∞ (id : Plane → Plane) := contDiff_id
  have hA : ContDiff ℝ ∞ (fun x : Plane ↦ α * ‖x - A‖ ^ 2) :=
    contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const))
  have hB : ContDiff ℝ ∞ (fun x : Plane ↦ β * ‖x - B‖ ^ 2) :=
    contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const))
  have hC : ContDiff ℝ ∞ (fun x : Plane ↦ γ * ‖x - C‖ ^ 2) :=
    contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) (hid.sub contDiff_const))
  exact (hA.add hB).add hC

/-- Characterization of stationary points of `weightedHookeEnergy A B C α β γ` for
$\alpha + \beta + \gamma \ne 0$: $\nabla H_{\alpha,\beta,\gamma}(x) = 0 \iff x = Z$. -/
theorem fderiv_weightedHookeEnergy_eq_zero_iff (A B C x : Plane) {α β γ : ℝ}
    (hsum : α + β + γ ≠ 0) :
    fderiv ℝ (weightedHookeEnergy A B C α β γ) x = 0 ↔
      x = weightedBarycenter A B C α β γ := by
  rw [(hasFDerivAt_weightedHookeEnergy A B C x hsum).fderiv]
  constructor
  · intro h
    have hv := DFunLike.congr_fun h (x - weightedBarycenter A B C α β γ)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_apply, real_inner_self_eq_norm_sq, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, hsum, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hv
    exact hv
  · intro hx
    subst hx
    ext v
    simp

/-- At any point `x`, when $\alpha + \beta + \gamma \ne 0$, the Hessian quadratic form of
`weightedHookeEnergy A B C α β γ` is $v \mapsto 2(\alpha + \beta + \gamma)\|v\|^2$. -/
theorem hessianQuadraticForm_weightedHookeEnergy (A B C x v : Plane) {α β γ : ℝ}
    (hsum : α + β + γ ≠ 0) :
    TauCeti.hessianQuadraticForm (weightedHookeEnergy A B C α β γ) x v =
      2 * (α + β + γ) * ‖v‖ ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply]
  have hfd : fderiv ℝ (weightedHookeEnergy A B C α β γ) =
      fun y ↦ (2 * (α + β + γ)) • innerSL ℝ (y - weightedBarycenter A B C α β γ) := by
    ext y w
    rw [(hasFDerivAt_weightedHookeEnergy A B C y hsum).fderiv]
  rw [hfd]
  have hlin :
      HasFDerivAt
        (fun y : Plane ↦ (2 * (α + β + γ)) • innerSL ℝ (y - weightedBarycenter A B C α β γ))
        ((2 * (α + β + γ)) • (innerSL ℝ).toContinuousLinearMap) x := by
    have hsub : HasFDerivAt (fun y : Plane ↦ y - weightedBarycenter A B C α β γ)
        (ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).sub_const (weightedBarycenter A B C α β γ)
    have hinner : HasFDerivAt (fun u : Plane ↦ innerSL ℝ u)
        (innerSL ℝ).toContinuousLinearMap (x - weightedBarycenter A B C α β γ) :=
      (innerSL ℝ).hasFDerivAt
    exact (hinner.comp x hsub).const_smul (2 * (α + β + γ))
  rw [hlin.fderiv]
  simp [mul_assoc]

/-- When $\alpha + \beta + \gamma \ne 0$, the weighted barycenter $Z_{\alpha,\beta,\gamma}$ is a
nondegenerate critical point of `weightedHookeEnergy A B C α β γ`. -/
theorem weightedHookeEnergy_isNondegenerateCriticalPoint_barycenter (A B C : Plane) {α β γ : ℝ}
    (hsum : α + β + γ ≠ 0) :
    TauCeti.IsNondegenerateCriticalPoint (weightedHookeEnergy A B C α β γ)
      (weightedBarycenter A B C α β γ) := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
  refine ⟨(contDiff_weightedHookeEnergy A B C α β γ).contDiffAt.of_le
      (by norm_num : (2 : ℕ∞ω) ≤ ∞),
    (fderiv_weightedHookeEnergy_eq_zero_iff A B C _ hsum).mpr rfl, ?_⟩
  have haniso :
      (TauCeti.hessianQuadraticForm (weightedHookeEnergy A B C α β γ)
        (weightedBarycenter A B C α β γ)).Anisotropic := by
    intro v hv
    rw [hessianQuadraticForm_weightedHookeEnergy A B C _ v hsum] at hv
    have hmul : (2 * (α + β + γ)) ≠ 0 := mul_ne_zero two_ne_zero hsum
    have hsq : ‖v‖ ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left hmul
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact haniso.nondegenerate

section
open TauCeti (morseIndex_eq_zero_of_posDef)

/-- When $0 < \alpha + \beta + \gamma$, the Morse index of `weightedHookeEnergy A B C α β γ` at
the weighted barycenter $Z_{\alpha,\beta,\gamma}$ is $0$. -/
theorem weightedHookeEnergy_morseIndex_barycenter (A B C : Plane) {α β γ : ℝ}
    (hsum : 0 < α + β + γ) :
    TauCeti.morseIndex (weightedHookeEnergy A B C α β γ)
      (weightedBarycenter A B C α β γ) = 0 := by
  apply morseIndex_eq_zero_of_posDef
  intro v hv
  rw [hessianQuadraticForm_weightedHookeEnergy A B C _ v hsum.ne']
  exact mul_pos (mul_pos two_pos hsum) (sq_pos_of_pos (norm_pos_iff.mpr hv))

end

/-- Equivalence between `Affine.Simplex.interior` of a planar `Affine.Triangle` and positive
barycentric coordinates summing to $1$. -/
theorem mem_triangle_interior_iff_barycentric {A B C X : Plane}
    (tri : Affine.Triangle ℝ Plane) (htri : tri.points = ![A, B, C]) :
    X ∈ tri.interior ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • A + w₂ • B + w₃ • C = X := by
  constructor
  · rintro ⟨w, hwsum, hwIoo, hwX⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum, htri,
      Fin.sum_univ_three] at hwX
    rw [Fin.sum_univ_three] at hwsum
    refine ⟨w 0, w 1, w 2, (hwIoo 0).1, (hwIoo 1).1, (hwIoo 2).1, ?_, ?_⟩
    · linarith
    · simpa [add_assoc] using hwX
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hwX⟩
    refine ⟨![w₁, w₂, w₃], ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      simpa [add_assoc] using hwsum
    · intro i
      fin_cases i <;> simp <;> constructor <;> linarith
    · have h1 : ∑ i : Fin 3, (![w₁, w₂, w₃] : Fin 3 → ℝ) i = 1 := by
        rw [Fin.sum_univ_three]
        simpa [add_assoc] using hwsum
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h1, htri, Fin.sum_univ_three]
      simpa [add_assoc] using hwX

/-- Robust Hooke control (Section 2.4): any point $X_0$ in the open triangle spanned by $A, B, C$
(expressed via strict barycentric coordinates $\alpha, \beta, \gamma > 0$ with
$\alpha + \beta + \gamma = 1$) can be realized as the unique global minimum of a positively
weighted Hooke potential $H_{\alpha,\beta,\gamma}$. -/
theorem weightedHookeControl_exists (A B C X₀ : Plane)
    (hX₀ : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      α • A + β • B + γ • C = X₀) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ x : Plane, x ≠ X₀ →
        weightedHookeEnergy A B C α β γ X₀ < weightedHookeEnergy A B C α β γ x := by
  rcases hX₀ with ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩
  refine ⟨α, β, γ, hα, hβ, hγ, fun x hx ↦ ?_⟩
  have hZ : weightedBarycenter A B C α β γ = X₀ := by
    simp [weightedBarycenter_def, hsum, hcomb]
  rw [← hZ] at hx ⊢
  exact weightedHookeEnergy_strict_globalMin A B C x hα hβ hγ hx

/-- Robust Hooke control on `Affine.Triangle.interior` (Section 2.4): every point `X₀` in the
interior of `tri` with vertices `![A, B, C]` is the unique nondegenerate global minimum (with Morse
index `0`) of `weightedHookeEnergy A B C α β γ` for positive weights `α, β, γ > 0` summing to
`1`. -/
theorem weightedHookeControl_triangle_interior {A B C X₀ : Plane}
    (tri : Affine.Triangle ℝ Plane) (htri : tri.points = ![A, B, C]) (hX₀ : X₀ ∈ tri.interior) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      weightedBarycenter A B C α β γ = X₀ ∧
      TauCeti.IsNondegenerateCriticalPoint (weightedHookeEnergy A B C α β γ) X₀ ∧
      TauCeti.morseIndex (weightedHookeEnergy A B C α β γ) X₀ = 0 ∧
      ∀ x : Plane, x ≠ X₀ →
        weightedHookeEnergy A B C α β γ X₀ < weightedHookeEnergy A B C α β γ x := by
  rcases (mem_triangle_interior_iff_barycentric tri htri).mp hX₀ with
    ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩
  have hZ : weightedBarycenter A B C α β γ = X₀ := by
    simp [weightedBarycenter_def, hsum, hcomb]
  refine ⟨α, β, γ, hα, hβ, hγ, hsum, hZ, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← hZ]
    exact weightedHookeEnergy_isNondegenerateCriticalPoint_barycenter A B C (by linarith)
  · rw [← hZ]
    exact weightedHookeEnergy_morseIndex_barycenter A B C (by linarith)
  · rw [← hZ] at hx ⊢
    exact weightedHookeEnergy_strict_globalMin A B C x hα hβ hγ hx

end Papers.arxiv_2301_09314
