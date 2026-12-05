module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Francesco Bullo,
   "Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks",
   arXiv:2303.10127 (v2), https://arxiv.org/abs/2303.10127, DOI:
   https://doi.org/10.1109/LCSYS.2023.3275169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10127.ConsensusSeminorm

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Infinitesimal Semicontraction of Kuramoto–Sakaguchi Networks

Formalizes Section IV (`\label{sec:semicontraction}`) of Delabays and Bullo
(`arXiv:2303.10127v2`):

1. **Odd, even, and total Jacobian matrices** (`\label{eq:jaco}`, `\label{eq:jace}`):
   `ksOddJacobian`, `ksEvenJacobian`, and `ksJacobian = ksOddJacobian + ksEvenJacobian`, with
   exact Fréchet derivatives `hasFDerivAt_ksOddField`, `hasFDerivAt_ksEvenField`, and
   `hasFDerivAt_ksField`, zero row sums, symmetry of `ksOddJacobian`, and diagonal symmetrization
   `ksEvenJacobian + ksEvenJacobianᵀ = 2 • diagonal (diag ksEvenJacobian)`.
2. **Odd Jacobian consensus log-seminorm bound (Lemma 1, `\label{lem:jaco}`)**:
   `consensusLogNorm_ksOddJacobian_le`, proving
   `μ_{2,Π_n}(Df^o(x)) ≤ -cos φ cos γ λ_2(L_G)` on `cohesiveSet G γ` via Laplacian comparison
   and the ascending Weyl inequality (`Matrix.IsHermitian.le_eigenvaluesInc_add`).
3. **Even Jacobian consensus log-seminorm bound (Lemma 2, `\label{lem:jace}`)**:
   `consensusLogNorm_ksEvenJacobian_le`, proving
   `μ_{2,Π_n}(Df^e(x)) ≤ sin φ sin γ d_max` on `cohesiveSet G γ` via symmetrization and Poincaré
   eigenvalue interlacing (`Matrix.Interlaces.conjTranspose_mul_mul`).
4. **Local strong semicontractivity (Theorem 3, `\label{thm:max_cohes}`)**:
   critical cohesiveness bound `maxCohesivenessAngle` (`\bar{γ} = arctan(λ_2 / (d_max tan φ))`),
   positive semicontraction rate `semicontractionRate`, its exact tangent formula
   `semicontractionRate_eq_tan`, `consensusLogNorm_ksJacobian_le`, and
   `lpLogNorm_reduced_ksJacobian_le`.

## Main declarations

- `ksOddJacobian`, `ksEvenJacobian`, `ksJacobian`, `hasFDerivAt_ksOddField`,
  `hasFDerivAt_ksEvenField`, `hasFDerivAt_ksField`.
- `consensusLogNorm_ksOddJacobian_le`, `consensusLogNorm_ksEvenJacobian_le`.
- `maxCohesivenessAngle`, `semicontractionRate`, `semicontractionRate_pos`,
  `semicontractionRate_eq_tan`, `consensusLogNorm_ksJacobian_le`,
  `lpLogNorm_reduced_ksJacobian_le`.

## Source correspondence

- `\label{eq:jaco}`, `\label{eq:jace}`: `ksOddJacobian`, `ksEvenJacobian`, `ksJacobian`,
  `hasFDerivAt_ksOddField`, `hasFDerivAt_ksEvenField`, `hasFDerivAt_ksField`.
- `\label{lem:jaco}`, `\label{eq:bound_muf}`: `consensusLogNorm_ksOddJacobian_le`.
- `\label{lem:jace}`, `\label{eq:bound_mug}`: `consensusLogNorm_ksEvenJacobian_le`.
- `\label{thm:max_cohes}`, `\label{eq:max_cohes}`: `maxCohesivenessAngle`,
  `semicontractionRate`, `semicontractionRate_pos`, `semicontractionRate_eq_tan`,
  `consensusLogNorm_ksJacobian_le`, `lpLogNorm_reduced_ksJacobian_le`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2303.10127/README.md` for four minor typographical
discrepancies in Section IV:
(1) the signs in `\label{eq:jace}` (Eq. 23) are negated relative to the derivative of
    `ksEvenField`,
(2) `\label{thm:max_cohes}` requires `φ ∈ (0, π / 2)` so `tan φ` in Eq. (34) is finite/nonzero
    and `Df` is strictly semicontracting (`φ = 0` handled by
    `consensusLogNorm_ksJacobian_le_zero_frustration`),
(3) the unnumbered remark for `c` after Theorem 3 has `-λ_2` instead of `+λ_2^2` in the
    numerator and `-λ_2 tan(\bar{γ} - γ)` instead of `+λ_2 tan(\bar{γ} - γ)` in the denominator
    (repaired in `semicontractionRate_eq_tan`), and
(4) Eq. (26) (`main.tex:395`) and Eq. (29) (`main.tex:411`) omit minus signs in
    `μ_{2,Π_n}(Df^o(x)) = -λ_2(-Df^o(x))`.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped MatrixOrder

namespace Papers.arxiv_2303_10127

/-! ### 1. Odd, Even, and Total Jacobian Matrices of Kuramoto–Sakaguchi -/

section Jacobians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Odd Jacobian matrix `Df^o(x)` of the Kuramoto–Sakaguchi vector field (`\label{eq:jaco}`). -/
noncomputable def ksOddJacobian (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then -∑ k : V, (w i k * Real.cos φ) * Real.cos (x i - x k)
    else (w i j * Real.cos φ) * Real.cos (x i - x j)

/-- Entrywise evaluation of `ksOddJacobian`. -/
@[simp, grind =]
theorem ksOddJacobian_apply (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i j : V) :
    ksOddJacobian w φ x i j =
      if i = j then -∑ k : V, (w i k * Real.cos φ) * Real.cos (x i - x k)
      else (w i j * Real.cos φ) * Real.cos (x i - x j) := rfl

/-- Even Jacobian matrix `Df^e(x)` of the Kuramoto–Sakaguchi vector field, matching the exact
derivative of `ksEvenField` (`\label{eq:jace}`). -/
noncomputable def ksEvenJacobian (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then -∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)
    else (w i j * Real.sin φ) * Real.sin (x i - x j)

/-- Entrywise evaluation of `ksEvenJacobian`. -/
@[simp, grind =]
theorem ksEvenJacobian_apply (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i j : V) :
    ksEvenJacobian w φ x i j =
      if i = j then -∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)
      else (w i j * Real.sin φ) * Real.sin (x i - x j) := rfl

/-- Total Jacobian matrix `Df(x) = Df^o(x) + Df^e(x)` of the Kuramoto–Sakaguchi field. -/
noncomputable def ksJacobian (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  ksOddJacobian w φ x + ksEvenJacobian w φ x

/-- Entrywise evaluation of `ksJacobian`. -/
@[simp, grind =]
theorem ksJacobian_apply (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) (i j : V) :
    ksJacobian w φ x i j = ksOddJacobian w φ x i j + ksEvenJacobian w φ x i j := rfl

/-- Action of `ksOddJacobian w φ x` on a vector `v : V → ℝ`. -/
theorem ksOddJacobian_mulVec_apply {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x v : V → ℝ) (i : V) :
    (ksOddJacobian w φ x *ᵥ v) i =
      -∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * (v i - v j) := by
  simp only [mulVec, dotProduct, ksOddJacobian_apply]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (if i = j then -∑ k : V, (w i k * Real.cos φ) * Real.cos (x i - x k)
      else (w i j * Real.cos φ) * Real.cos (x i - x j)) * v j) (Finset.mem_univ i)]
  simp only [↓reduceIte, neg_mul, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (w i j * Real.cos φ) * Real.cos (x i - x j) * (v i - v j)) (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_add]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (w i j * Real.cos φ) * Real.cos (x i - x j) * v i) (Finset.mem_univ i)]
  rw [hw.diag_zero i, zero_mul, zero_mul, zero_mul, zero_add]
  have hsub : ∀ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * (v i - v j) =
      (w i j * Real.cos φ) * Real.cos (x i - x j) * v i -
        (w i j * Real.cos φ) * Real.cos (x i - x j) * v j := fun j ↦ by ring
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hij]

/-- Action of `ksEvenJacobian w φ x` on a vector `v : V → ℝ`. -/
theorem ksEvenJacobian_mulVec_apply {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x v : V → ℝ) (i : V) :
    (ksEvenJacobian w φ x *ᵥ v) i =
      -∑ j : V, (w i j * Real.sin φ) * Real.sin (x i - x j) * (v i - v j) := by
  simp only [mulVec, dotProduct, ksEvenJacobian_apply]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (if i = j then -∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)
      else (w i j * Real.sin φ) * Real.sin (x i - x j)) * v j) (Finset.mem_univ i)]
  simp only [↓reduceIte, neg_mul, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (w i j * Real.sin φ) * Real.sin (x i - x j) * (v i - v j)) (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_add]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (w i j * Real.sin φ) * Real.sin (x i - x j) * v i) (Finset.mem_univ i)]
  rw [hw.diag_zero i, zero_mul, zero_mul, zero_mul, zero_add]
  have hsub : ∀ j : V, (w i j * Real.sin φ) * Real.sin (x i - x j) * (v i - v j) =
      (w i j * Real.sin φ) * Real.sin (x i - x j) * v i -
        (w i j * Real.sin φ) * Real.sin (x i - x j) * v j := fun j ↦ by ring
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hij]

/-- `ksOddJacobian w φ x` has zero row sums: `Df^o(x) *ᵥ 1 = 0`. -/
theorem ksOddJacobian_mulVec_one {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    ksOddJacobian w φ x *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [ksOddJacobian_mulVec_apply hw]

/-- `ksEvenJacobian w φ x` has zero row sums: `Df^e(x) *ᵥ 1 = 0`. -/
theorem ksEvenJacobian_mulVec_one {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    ksEvenJacobian w φ x *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [ksEvenJacobian_mulVec_apply hw]

/-- `ksJacobian w φ x` has zero row sums: `Df(x) *ᵥ 1 = 0`. -/
theorem ksJacobian_mulVec_one {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    ksJacobian w φ x *ᵥ (1 : V → ℝ) = 0 := by
  rw [ksJacobian, Matrix.add_mulVec, ksOddJacobian_mulVec_one hw, ksEvenJacobian_mulVec_one hw,
    add_zero]

/-- Symmetry (`IsHermitian`) of `ksOddJacobian w φ x`. -/
theorem isHermitian_ksOddJacobian {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    (ksOddJacobian w φ x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, ksOddJacobian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, hw.symm i j]
    rw [← Real.cos_neg (x i - x j), neg_sub]

/-- Symmetrization of `ksEvenJacobian`: `Df^e(x) + Df^e(x)ᵀ = 2 • diag(Df^e(x))`. -/
theorem ksEvenJacobian_add_transpose_eq_two_smul_diagonal {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    ksEvenJacobian w φ x + (ksEvenJacobian w φ x)ᵀ =
      (2 : ℝ) • Matrix.diagonal (Matrix.diag (ksEvenJacobian w φ x)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diag_apply, smul_eq_mul, ksEvenJacobian_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, mul_zero, hw.symm i j]
    rw [← neg_sub (x i) (x j), Real.sin_neg]
    ring

/-- Fréchet differentiability of `ksOddField w φ` with Jacobian `ksOddJacobian w φ x`. -/
theorem hasFDerivAt_ksOddField {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    HasFDerivAt (ksOddField w φ) (Matrix.toLin' (ksOddJacobian w φ x)).toContinuousLinearMap x := by
  have hcoord : ∀ i : V, HasFDerivAt (fun y : V → ℝ ↦ ksOddField w φ y i)
      (-∑ j : V, (w i j * Real.cos φ * Real.cos (x i - x j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x := by
    intro i
    have hsum : HasFDerivAt
        (fun y : V → ℝ ↦ ∑ j : V, (w i j * Real.cos φ) * Real.sin (y i - y j))
        (∑ j : V, (w i j * Real.cos φ * Real.cos (x i - x j)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x := by
      convert HasFDerivAt.sum (𝕜 := ℝ) (E := V → ℝ) (F := ℝ) (u := Finset.univ)
        (A := fun j (y : V → ℝ) ↦ (w i j * Real.cos φ) * Real.sin (y i - y j)) (fun j _ ↦ ?_)
        using 1
      · ext y
        simp
      have hdiff : HasFDerivAt (fun y : V → ℝ ↦ y i - y j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.sub
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
      have hsin : HasFDerivAt (fun y : V → ℝ ↦ Real.sin (y i - y j))
          (Real.cos (x i - x j) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x :=
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) x (Real.hasDerivAt_sin (x i - x j)) hdiff
      convert hsin.const_mul (w i j * Real.cos φ) using 1
      ext v
      simp [smul_smul, mul_assoc]
    convert hsum.neg using 1
    ext y
    simp [ksOddField_apply]
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hfun : (fun y : V → ℝ ↦ fun i : V ↦ ksOddField w φ y i) = ksOddField w φ := rfl
  rw [hfun] at hpi
  refine hpi.congr_fderiv ?_
  ext v i
  simp [Matrix.toLin'_apply, ksOddJacobian_mulVec_apply hw]

/-- Fréchet differentiability of `ksEvenField w φ` with Jacobian `ksEvenJacobian w φ x`. -/
theorem hasFDerivAt_ksEvenField {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (φ : ℝ) (x : V → ℝ) :
    HasFDerivAt (ksEvenField w φ)
      (Matrix.toLin' (ksEvenJacobian w φ x)).toContinuousLinearMap x := by
  have hcoord : ∀ i : V, HasFDerivAt (fun y : V → ℝ ↦ ksEvenField w φ y i)
      (-∑ j : V, (w i j * Real.sin φ * Real.sin (x i - x j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x := by
    intro i
    have hsum : HasFDerivAt
        (fun y : V → ℝ ↦ ∑ j : V, (w i j * Real.sin φ) * (1 - Real.cos (y i - y j)))
        (∑ j : V, (w i j * Real.sin φ * Real.sin (x i - x j)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x := by
      convert HasFDerivAt.sum (𝕜 := ℝ) (E := V → ℝ) (F := ℝ) (u := Finset.univ)
        (A := fun j (y : V → ℝ) ↦ (w i j * Real.sin φ) * (1 - Real.cos (y i - y j)))
        (fun j _ ↦ ?_) using 1
      · ext y
        simp
      have hdiff : HasFDerivAt (fun y : V → ℝ ↦ y i - y j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.sub
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
      have hcos : HasFDerivAt (fun y : V → ℝ ↦ 1 - Real.cos (y i - y j))
          (Real.sin (x i - x j) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) x := by
        have hc := (HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) x
          (Real.hasDerivAt_cos (x i - x j)) hdiff).const_sub 1
        convert hc using 1
        · rfl
        · rw [neg_smul, neg_neg]
      convert hcos.const_mul (w i j * Real.sin φ) using 1
      ext v
      simp [smul_smul, mul_assoc]
    convert hsum.neg using 1
    ext y
    simp [ksEvenField_apply]
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hfun : (fun y : V → ℝ ↦ fun i : V ↦ ksEvenField w φ y i) = ksEvenField w φ := rfl
  rw [hfun] at hpi
  refine hpi.congr_fderiv ?_
  ext v i
  simp [Matrix.toLin'_apply, ksEvenJacobian_mulVec_apply hw]

/-- Fréchet differentiability of the full Kuramoto–Sakaguchi vector field `ksField w ω φ`
with total Jacobian `ksJacobian w φ x`. -/
theorem hasFDerivAt_ksField {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (ω : V → ℝ) (φ : ℝ) (x : V → ℝ) :
    HasFDerivAt (ksField w ω φ) (Matrix.toLin' (ksJacobian w φ x)).toContinuousLinearMap x := by
  have hdecomp : ksField w ω φ = fun y : V → ℝ ↦ ω + ksOddField w φ y + ksEvenField w φ y := by
    ext y i
    exact ksField_eq_add_odd_even w ω φ y i
  rw [hdecomp]
  have h := ((hasFDerivAt_const ω x).add (hasFDerivAt_ksOddField hw φ x)).add
    (hasFDerivAt_ksEvenField hw φ x)
  refine h.congr_fderiv ?_
  ext v i
  simp [ksJacobian, Matrix.toLin'_apply]

end Jacobians

/-! ### 2. Lemma 1 and Lemma 2: Consensus Logarithmic Seminorm Bounds -/

private lemma mulVec_dotProduct_real {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u v : V → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section JacobianBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 1 (`\label{lem:jaco}`)**: on `cohesiveSet G γ` with `φ, γ ∈ [0, π / 2]`,
`μ_{2,Π_n}(Df^o(x)) ≤ -cos(φ) cos(γ) λ_2(L_G)`. -/
theorem consensusLogNorm_ksOddJacobian_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi / 2) (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi / 2)
    {x : V → ℝ} (hx : x ∈ cohesiveSet G γ) :
    consensusLogNorm (ksOddJacobian w φ x) ≤
      -Real.cos φ * Real.cos γ * algebraicConnectivity hw hcard := by
  have hcosφ_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφpi⟩
  have hcosγ_nonneg : 0 ≤ Real.cos γ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγpi⟩
  have hprod_nonneg : 0 ≤ Real.cos φ * Real.cos γ := mul_nonneg hcosφ_nonneg hcosγ_nonneg
  rcases eq_or_lt_of_le hprod_nonneg with hprod0 | hprod_pos
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [neg_mul, ← hprod0, neg_zero, zero_mul]
    have hJo1 := ksOddJacobian_mulVec_one hw φ x
    rw [consensusLogNorm_le_iff_posSemidef hcard hJo1]
    have hHermJo := isHermitian_ksOddJacobian hw φ x
    have hJoT : (ksOddJacobian w φ x)ᵀ = ksOddJacobian w φ x := by simpa using hHermJo.eq
    have hHerm : ((2 * (0 : ℝ)) • consensusProj V -
        (consensusProj V * ksOddJacobian w φ x +
          (ksOddJacobian w φ x)ᵀ * consensusProj V)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_add, transpose_consensusProj, add_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
    intro v
    set u := consensusProj V *ᵥ v
    have hu_sum : ∑ j : V, u j = 0 := by
      have hdot : u ⬝ᵥ (1 : V → ℝ) = 0 := by
        rw [mulVec_dotProduct_real (consensusProj V), transpose_consensusProj,
          consensusProj_mulVec_one, dotProduct_zero]
      simpa [dotProduct] using hdot
    have hu_proj : consensusProj V *ᵥ u = u := consensusProj_mulVec_eq_self_of_sum_eq_zero hu_sum
    have hquad : star v ⬝ᵥ (((2 * (0 : ℝ)) • consensusProj V -
        (consensusProj V * ksOddJacobian w φ x +
          (ksOddJacobian w φ x)ᵀ * consensusProj V)) *ᵥ v) =
        ∑ i : V, ∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * (u i - u j) ^ 2 := by
      have hJu : ksOddJacobian w φ x *ᵥ u = ksOddJacobian w φ x *ᵥ v := by
        have hdecomp : v = u + ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j) • (1 : V → ℝ) := by
          ext j; simp [u, consensusProj_mulVec_apply]
        conv_rhs => rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hJo1, smul_zero,
          add_zero]
      have h1 : v ⬝ᵥ ((consensusProj V * ksOddJacobian w φ x) *ᵥ v) =
          u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_real (consensusProj V),
          transpose_consensusProj, ← hJu, dotProduct_comm]
      have h2 : v ⬝ᵥ (((ksOddJacobian w φ x)ᵀ * consensusProj V) *ᵥ v) =
          u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, hJoT, dotProduct_comm,
          mulVec_dotProduct_real (ksOddJacobian w φ x), hJoT, ← hJu, dotProduct_comm]
      have h3a : u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u) =
          -∑ i : V, ∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * u i * (u i - u j) := by
        simp only [dotProduct, ksOddJacobian_mulVec_apply hw, mul_neg, Finset.sum_neg_distrib,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h3b : u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u) =
          -∑ i : V, ∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * u j * (u j - u i) := by
        rw [h3a, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hw.symm j i, ← Real.cos_neg (x j - x i), neg_sub]
      have h3 : -(2 * (u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u))) =
          ∑ i : V, ∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * (u i - u j) ^ 2 := by
        calc -(2 * (u ⬝ᵥ (ksOddJacobian w φ x *ᵥ u)))
          _ = (∑ i : V, ∑ j : V, (w i j * Real.cos φ) * Real.cos (x i - x j) * u i * (u i - u j)) +
                (∑ i : V, ∑ j : V,
                  (w i j * Real.cos φ) * Real.cos (x i - x j) * u j * (u j - u i)) := by
                linarith [h3a, h3b]
          _ = ∑ i : V, ∑ j : V,
                ((w i j * Real.cos φ) * Real.cos (x i - x j) * u i * (u i - u j) +
                 (w i j * Real.cos φ) * Real.cos (x i - x j) * u j * (u j - u i)) := by
                simp_rw [← Finset.sum_add_distrib]
          _ = ∑ i : V, ∑ j : V,
                (w i j * Real.cos φ) * Real.cos (x i - x j) * (u i - u j) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, h1, h2]
      linarith [h3]
    rw [hquad]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · have hcos_ge : Real.cos γ ≤ Real.cos (x i - x j) :=
        cos_le_cos_sub_of_mem_cohesiveSet hγpi hx hadj
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw.nonneg i j) hcosφ_nonneg) (hcosγ_nonneg.trans hcos_ge))
        (sq_nonneg _)
    · simp [hw.zero_of_not_adj hadj]
  · let wOdd : V → V → ℝ := fun i j ↦ (w i j * Real.cos φ) * Real.cos (x i - x j)
    have hwOdd : IsPositiveGraphWeight G wOdd :=
      { symm := fun i j ↦ by
          dsimp [wOdd]
          rw [hw.symm i j, ← Real.cos_neg (x i - x j), neg_sub]
        pos_of_adj := fun {i j} hadj ↦ by
          have hcos_ge := cos_le_cos_sub_of_mem_cohesiveSet hγpi hx hadj
          have hcosφ_pos : 0 < Real.cos φ :=
            pos_of_mul_pos_left hprod_pos hcosγ_nonneg
          have hcos_pos : 0 < Real.cos (x i - x j) :=
            (pos_of_mul_pos_right hprod_pos hcosφ_nonneg).trans_le hcos_ge
          exact mul_pos (mul_pos (hw.pos_of_adj hadj) hcosφ_pos) hcos_pos
        zero_of_not_adj := fun {i j} hadj ↦ by
          simp [wOdd, hw.zero_of_not_adj hadj] }
    have hJo_eq : ksOddJacobian w φ x = -weightedLaplacian wOdd := by
      ext i j
      simp only [ksOddJacobian_apply, Matrix.neg_apply, weightedLaplacian_apply,
        weightedDeg_def, wOdd]
      by_cases hij : i = j <;> simp [hij]
    rw [hJo_eq, consensusLogNorm_neg_weightedLaplacian hwOdd hconn hcard, neg_mul, neg_mul]
    refine neg_le_neg ?_
    let c := Real.cos φ * Real.cos γ
    let wRem : V → V → ℝ := fun i j ↦ w i j * Real.cos φ * (Real.cos (x i - x j) - Real.cos γ)
    have hwRem_symm : ∀ i j : V, wRem i j = wRem j i := fun i j ↦ by
      dsimp [wRem]
      rw [hw.symm i j, ← Real.cos_neg (x i - x j), neg_sub]
    have hwRem_nonneg : ∀ i j : V, 0 ≤ wRem i j := fun i j ↦ by
      by_cases hadj : G.Adj i j
      · exact mul_nonneg (mul_nonneg (hw.nonneg i j) hcosφ_nonneg)
          (sub_nonneg.mpr (cos_le_cos_sub_of_mem_cohesiveSet hγpi hx hadj))
      · simp [wRem, hw.zero_of_not_adj hadj]
    have hwRem_diag : ∀ i : V, wRem i i = 0 := fun i ↦ by simp [wRem, hw.diag_zero i]
    have hL_decomp : weightedLaplacian wOdd = c • weightedLaplacian w + weightedLaplacian wRem := by
      ext i j
      simp only [weightedLaplacian_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        weightedDeg_def, wOdd, wRem, c]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · simp only [hij, ↓reduceIte]
        ring
    have hHermOdd := isHermitian_weightedLaplacian hwOdd
    have hHermW := isHermitian_weightedLaplacian hw
    have hHermCW : (c • weightedLaplacian w).IsHermitian := hHermW.smul_real c
    have hHermRem : (weightedLaplacian wRem).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, star_trivial, weightedLaplacian_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hwRem_symm i j]
    have hpsdRem : (weightedLaplacian wRem).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hHermRem fun v ↦ ?_
      have hquad : v ⬝ᵥ (weightedLaplacian wRem *ᵥ v) =
          (∑ i : V, ∑ j : V, wRem i j * (v i - v j) ^ 2) / 2 := by
        have h1 : v ⬝ᵥ (weightedLaplacian wRem *ᵥ v) =
            ∑ i : V, ∑ j : V, wRem i j * v i * (v i - v j) := by
          simp only [dotProduct, mulVec, weightedLaplacian_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ
            (fun j ↦ v i * ((if i = j then weightedDeg wRem i else -wRem i j) * v j))
            (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase Finset.univ
            (fun j ↦ wRem i j * v i * (v i - v j)) (Finset.mem_univ i)]
          simp only [↓reduceIte, sub_self, mul_zero, zero_add, weightedDeg_def]
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
            (fun j ↦ v i * (wRem i j * v i)) (Finset.mem_univ i)]
          rw [hwRem_diag i, zero_mul, mul_zero, zero_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [hij, ↓reduceIte]
          ring
        have h2 : v ⬝ᵥ (weightedLaplacian wRem *ᵥ v) =
            ∑ i : V, ∑ j : V, wRem i j * v j * (v j - v i) := by
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hwRem_symm j i]
        have hsum : 2 * (v ⬝ᵥ (weightedLaplacian wRem *ᵥ v)) =
            ∑ i : V, ∑ j : V, wRem i j * (v i - v j) ^ 2 := by
          calc 2 * (v ⬝ᵥ (weightedLaplacian wRem *ᵥ v))
            _ = (∑ i : V, ∑ j : V, wRem i j * v i * (v i - v j)) +
                  (∑ i : V, ∑ j : V, wRem i j * v j * (v j - v i)) := by linarith [h1, h2]
            _ = ∑ i : V, ∑ j : V,
                  (wRem i j * v i * (v i - v j) + wRem i j * v j * (v j - v i)) := by
                  simp_rw [← Finset.sum_add_distrib]
            _ = ∑ i : V, ∑ j : V, wRem i j * (v i - v j) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      rw [star_trivial, hquad]
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
      exact mul_nonneg (hwRem_nonneg i j) (sq_nonneg _)
    have hweyl := Matrix.IsHermitian.le_eigenvaluesInc_add hHermCW hHermRem
      (hHermCW.add hHermRem) ⟨1, by omega⟩ ⟨0, by omega⟩ (Fin.mk_le_mk.mpr zero_le_one)
    have hidx1 :
        (⟨(⟨1, by omega⟩ : Fin (Fintype.card V)).1 - (⟨0, by omega⟩ : Fin (Fintype.card V)).1,
          by omega⟩ : Fin (Fintype.card V)) = ⟨1, by omega⟩ := Fin.ext (by simp)
    rw [hidx1,
      Matrix.IsHermitian.eigenvaluesInc_congr hL_decomp.symm (hHermCW.add hHermRem) hHermOdd,
      hHermW.eigenvaluesInc_smul_real_of_nonneg hprod_nonneg hHermCW ⟨1, by omega⟩] at hweyl
    have hrem0 : 0 ≤ hHermRem.eigenvaluesInc ⟨0, by omega⟩ :=
      hpsdRem.eigenvaluesInc_nonneg ⟨0, by omega⟩
    have halg : algebraicConnectivity hw hcard = hHermW.eigenvaluesInc ⟨1, by omega⟩ := rfl
    have halgOdd : algebraicConnectivity hwOdd hcard = hHermOdd.eigenvaluesInc ⟨1, by omega⟩ := rfl
    rw [halg, halgOdd]
    linarith

/-- **Lemma 2 (`\label{lem:jace}`)**: on `cohesiveSet G γ` with `φ, γ ∈ [0, π / 2]`,
`μ_{2,Π_n}(Df^e(x)) ≤ sin(φ) sin(γ) d_max`. -/
theorem consensusLogNorm_ksEvenJacobian_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi / 2) (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi / 2)
    {x : V → ℝ} (hx : x ∈ cohesiveSet G γ) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    consensusLogNorm (ksEvenJacobian w φ x) ≤ Real.sin φ * Real.sin γ * maxWeightedDeg w := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  rw [consensusLogNorm_eq_half_maxEigenvalue b]
  let Je := ksEvenJacobian w φ x
  let D : Matrix V V ℝ := Matrix.diagonal (Matrix.diag Je)
  have hD : D.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, D, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hsym_eq : b.R * Je * b.Rᵀ + (b.R * Je * b.Rᵀ)ᵀ = (2 : ℝ) • (b.R * D * b.Rᵀ) := by
    have htr : (b.R * Je * b.Rᵀ)ᵀ = b.R * Jeᵀ * b.Rᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr, ← Matrix.add_mul, ← Matrix.mul_add,
      ksEvenJacobian_add_transpose_eq_two_smul_diagonal hw φ x, Matrix.mul_smul, Matrix.smul_mul]
  have hHermRDR : (b.R * D * b.Rᵀ).IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul b.Rᵀ hD
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hHermSum := Matrix.isHermitian_add_transpose (b.R * Je * b.Rᵀ)
  have hmax_eq : hHermSum.maxEigenvalue =
      (hHermRDR.smul_real 2).eigenvaluesInc ⟨Fintype.card (Fin (Fintype.card V - 1)) - 1, by
        simp; omega⟩ := by
    rw [hHermSum.maxEigenvalue_def, ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
      Matrix.IsHermitian.eigenvaluesInc_congr hsym_eq hHermSum (hHermRDR.smul_real 2)]
    congr 1
  rw [hmax_eq, hHermRDR.eigenvaluesInc_smul_real_of_nonneg (by norm_num) (hHermRDR.smul_real 2)]
  have hU : (b.Rᵀ)ᴴ * b.Rᵀ = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using b.orthonormal_rows
  have hinter : Matrix.Interlaces hHermRDR hD := by
    have h := Matrix.Interlaces.conjTranspose_mul_mul hD hU
    convert h using 2
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpoinc := hinter.eigenvaluesInc_le ⟨Fintype.card (Fin (Fintype.card V - 1)) - 1, by
    simp; omega⟩
  have hD_le : hD.eigenvaluesInc ⟨Fintype.card V - 1, by omega⟩ ≤
      Real.sin φ * Real.sin γ * maxWeightedDeg w := by
    have hsinφ_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_mem_Icc ⟨hφ0, hφpi.trans (by linarith [Real.pi_pos])⟩
    have hsinγ_nonneg : 0 ≤ Real.sin γ :=
      Real.sin_nonneg_of_mem_Icc ⟨hγ0, hγpi.trans (by linarith [Real.pi_pos])⟩
    have hdiag_le : ∀ i : V, Matrix.diag Je i ≤ Real.sin φ * Real.sin γ * maxWeightedDeg w := by
      intro i
      simp only [Je, Matrix.diag_apply, ksEvenJacobian_apply, ↓reduceIte]
      calc -∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)
        _ ≤ |-∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)| := le_abs_self _
        _ = |∑ k : V, (w i k * Real.sin φ) * Real.sin (x i - x k)| := abs_neg _
        _ ≤ ∑ k : V, |(w i k * Real.sin φ) * Real.sin (x i - x k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : V, (w i k * Real.sin φ) * Real.sin γ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hw.nonneg i k) hsinφ_nonneg)]
              by_cases hadj : G.Adj i k
              · exact mul_le_mul_of_nonneg_left
                  (abs_sin_sub_le_of_mem_cohesiveSet hγpi hx hadj)
                  (mul_nonneg (hw.nonneg i k) hsinφ_nonneg)
              · simp [hw.zero_of_not_adj hadj]
        _ = Real.sin φ * Real.sin γ * weightedDeg w i := by
              rw [weightedDeg_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ Real.sin φ * Real.sin γ * maxWeightedDeg w :=
              mul_le_mul_of_nonneg_left (weightedDeg_le_maxWeightedDeg w i)
                (mul_nonneg hsinφ_nonneg hsinγ_nonneg)
    have hsmul : D ≤ (Real.sin φ * Real.sin γ * maxWeightedDeg w) • (1 : Matrix V V ℝ) := by
      rw [Matrix.le_iff]
      have hHermSub : ((Real.sin φ * Real.sin γ * maxWeightedDeg w) • (1 : Matrix V V ℝ) -
          D).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [Matrix.transpose_sub, Matrix.transpose_smul, show Dᵀ = D by simpa using hD.eq]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHermSub]
      intro v
      simp only [star_trivial, dotProduct, Pi.sub_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, D, Matrix.mulVec_diagonal, Matrix.diag_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hfac : v i * (Real.sin φ * Real.sin γ * maxWeightedDeg w * v i - Je i i * v i) =
          (Real.sin φ * Real.sin γ * maxWeightedDeg w - Je i i) * (v i * v i) := by ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr (hdiag_le i)) (mul_self_nonneg (v i))
    have hlast_eq :
        hD.eigenvaluesInc ⟨Fintype.card V - 1, by omega⟩ = hD.eigenvalues₀ ⟨0, by omega⟩ := by
      rw [← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
      congr 1
    rw [hlast_eq]
    have hpsd := Matrix.le_iff.mp hsmul
    have heig0 : 0 ≤ hpsd.isHermitian.eigenvaluesInc ⟨0, by omega⟩ :=
      hpsd.eigenvaluesInc_nonneg ⟨0, by omega⟩
    have hAff := hD.smul_one_sub_smul_real (Real.sin φ * Real.sin γ * maxWeightedDeg w) 1
    have hcong := Matrix.IsHermitian.eigenvaluesInc_congr
      (by simp : (Real.sin φ * Real.sin γ * maxWeightedDeg w) • (1 : Matrix V V ℝ) - D =
        (Real.sin φ * Real.sin γ * maxWeightedDeg w) • (1 : Matrix V V ℝ) - (1 : ℝ) • D)
      hpsd.isHermitian hAff
    rw [hcong, hD.eigenvaluesInc_smul_one_sub_real_of_nonneg
      (Real.sin φ * Real.sin γ * maxWeightedDeg w) zero_le_one hAff ⟨0, by omega⟩] at heig0
    have hrev0 :
        (⟨0, by omega⟩ : Fin (Fintype.card V)).rev = ⟨Fintype.card V - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]
    rw [hrev0, hlast_eq] at heig0
    linarith
  have hidx_le :
      (⟨(⟨Fintype.card (Fin (Fintype.card V - 1)) - 1, by simp; omega⟩ :
          Fin (Fintype.card (Fin (Fintype.card V - 1)))).1 +
        (Fintype.card V - Fintype.card (Fin (Fintype.card V - 1))), by simp; omega⟩ :
        Fin (Fintype.card V)) ≤ ⟨Fintype.card V - 1, by omega⟩ := by
    rw [Fin.le_def]; simp; omega
  have hcomb := hpoinc.trans ((hD.eigenvaluesInc_mono hidx_le).trans hD_le)
  linarith

end JacobianBounds

/-! ### 3. Theorem 3: Local Strong Semicontractivity in Phase-Cohesive Sets -/

section LocalSemicontraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Critical phase cohesiveness angle `γ̄ = arctan(λ_2 / (d_max tan φ))`
(`\label{eq:max_cohes}`). -/
noncomputable def maxCohesivenessAngle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hcard : 2 ≤ Fintype.card V) (φ : ℝ) : ℝ :=
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  Real.arctan (algebraicConnectivity hw hcard / (maxWeightedDeg w * Real.tan φ))

/-- For `φ ∈ (0, π / 2)` on a connected graph with at least two vertices,
`maxCohesivenessAngle hw hcard φ ∈ (0, π / 2)`. -/
theorem maxCohesivenessAngle_mem_Ioo {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    maxCohesivenessAngle hw hcard φ ∈ Set.Ioo 0 (Real.pi / 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlam : 0 < algebraicConnectivity hw hcard := algebraicConnectivity_pos hw hconn hcard
  have hd : 0 < maxWeightedDeg w := hw.maxWeightedDeg_pos hconn hcard
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ0 hφpi
  have harg : 0 < algebraicConnectivity hw hcard / (maxWeightedDeg w * Real.tan φ) :=
    div_pos hlam (mul_pos hd htan)
  exact ⟨Real.arctan_pos.mpr harg, Real.arctan_lt_pi_div_two _⟩

/-- `tan (maxCohesivenessAngle hw hcard φ) = λ_2 / (d_max tan φ)`. -/
theorem tan_maxCohesivenessAngle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hcard : 2 ≤ Fintype.card V) (φ : ℝ) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    Real.tan (maxCohesivenessAngle hw hcard φ) =
      algebraicConnectivity hw hcard / (maxWeightedDeg w * Real.tan φ) :=
  Real.tan_arctan _

/-- Positive semicontraction rate `c = cos(φ) cos(γ) λ_2 - sin(φ) sin(γ) d_max` in Theorem 3. -/
noncomputable def semicontractionRate {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hcard : 2 ≤ Fintype.card V) (φ γ : ℝ) : ℝ :=
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  Real.cos φ * Real.cos γ * algebraicConnectivity hw hcard -
    Real.sin φ * Real.sin γ * maxWeightedDeg w

/-- Strict positivity `0 < semicontractionRate hw hcard φ γ` for `0 < γ < γ̄`. -/
theorem semicontractionRate_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ) :
    0 < semicontractionRate hw hcard φ γ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hγbar := maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi
  have hγpi : γ < Real.pi / 2 := hγlt.trans hγbar.2
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
  have hcosγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγpi⟩
  have hd : 0 < maxWeightedDeg w := hw.maxWeightedDeg_pos hconn hcard
  have htanφ : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ0 hφpi
  have htan_lt : Real.tan γ < Real.tan (maxCohesivenessAngle hw hcard φ) :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hγ0.le hγbar.2 hγlt
  rw [tan_maxCohesivenessAngle, Real.tan_eq_sin_div_cos,
    div_lt_div_iff₀ hcosγ (mul_pos hd htanφ)] at htan_lt
  rw [Real.tan_eq_sin_div_cos] at htan_lt
  have hrew : Real.sin γ * (maxWeightedDeg w * (Real.sin φ / Real.cos φ)) =
      (Real.sin γ * maxWeightedDeg w * Real.sin φ) / Real.cos φ := by ring
  rw [hrew, div_lt_iff₀ hcosφ] at htan_lt
  dsimp [semicontractionRate]
  linarith

/-- Corrected closed-form formula for the semicontraction rate `c` in terms of `tan(γ̄ - γ)`. -/
theorem semicontractionRate_eq_tan {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    semicontractionRate hw hcard φ γ =
      Real.cos φ * Real.cos γ * Real.tan (maxCohesivenessAngle hw hcard φ - γ) *
        ((maxWeightedDeg w * Real.tan φ) ^ 2 + algebraicConnectivity hw hcard ^ 2) /
        (maxWeightedDeg w * Real.tan φ +
          algebraicConnectivity hw hcard * Real.tan (maxCohesivenessAngle hw hcard φ - γ)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set γbar := maxCohesivenessAngle hw hcard φ
  have hγbar := maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi
  have hγpi : γ < Real.pi / 2 := hγlt.trans hγbar.2
  have hcosφ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
  have hcosγ_pos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγpi⟩
  have hcosγbar_pos : 0 < Real.cos γbar :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγbar.2⟩
  have hd : 0 < maxWeightedDeg w := hw.maxWeightedDeg_pos hconn hcard
  have hlam : 0 < algebraicConnectivity hw hcard := algebraicConnectivity_pos hw hconn hcard
  have htanφ : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ0 hφpi
  have htanγbar : Real.tan γbar =
      algebraicConnectivity hw hcard / (maxWeightedDeg w * Real.tan φ) :=
    tan_maxCohesivenessAngle hw hcard φ
  have htanγ_nonneg : 0 ≤ Real.tan γ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hγ0.le hγpi.le
  have htanγbar_nonneg : 0 ≤ Real.tan γbar :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hγbar.1.le hγbar.2.le
  have h1_pos : 0 < 1 + Real.tan γbar * Real.tan γ := by nlinarith
  have hcos_sub_ne : Real.cos (γbar - γ) ≠ 0 := by
    rw [Real.cos_sub]
    have hsin_nonneg : 0 ≤ Real.sin γbar * Real.sin γ :=
      mul_nonneg
        (Real.sin_nonneg_of_mem_Icc ⟨hγbar.1.le, hγbar.2.le.trans (by linarith [Real.pi_pos])⟩)
        (Real.sin_nonneg_of_mem_Icc ⟨hγ0.le, hγpi.le.trans (by linarith [Real.pi_pos])⟩)
    nlinarith
  have htansub : Real.tan (γbar - γ) =
      (Real.tan γbar - Real.tan γ) / (1 + Real.tan γbar * Real.tan γ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]
    field_simp [hcosγbar_pos.ne', hcosγ_pos.ne', hcos_sub_ne, h1_pos.ne']
  have hdt_pos : 0 < maxWeightedDeg w * Real.tan φ := mul_pos hd htanφ
  have hsub_pos : 0 < Real.tan (γbar - γ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (sub_pos.mpr hγlt) (by linarith [hγbar.2])
  have hden_pos : 0 < maxWeightedDeg w * Real.tan φ +
      algebraicConnectivity hw hcard * Real.tan (γbar - γ) := by nlinarith
  rw [eq_div_iff hden_pos.ne']
  dsimp [semicontractionRate]
  rw [htansub, htanγbar]
  set t := Real.tan φ
  set d := maxWeightedDeg w
  set l := algebraicConnectivity hw hcard
  have hden2 : 0 < 1 + l / (d * t) * Real.tan γ := by nlinarith
  have ht_eq : Real.sin φ = Real.cos φ * t := by
    rw [show t = Real.sin φ / Real.cos φ from Real.tan_eq_sin_div_cos φ,
      mul_div_cancel₀ _ hcosφ_pos.ne']
  have hγ_eq : Real.sin γ = Real.cos γ * Real.tan γ := by
    rw [Real.tan_eq_sin_div_cos γ, mul_div_cancel₀ _ hcosγ_pos.ne']
  rw [ht_eq, hγ_eq]
  field_simp [hdt_pos.ne', hden2.ne']
  ring

/-- **Theorem 3 (`\label{thm:max_cohes}`, consensus logarithmic seminorm bound)**:
for `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, every `x ∈ cohesiveSet G γ` satisfies
`μ_{2,Π_n}(Df(x)) ≤ -semicontractionRate hw hcard φ γ < 0`. -/
theorem consensusLogNorm_ksJacobian_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    {x : V → ℝ} (hx : x ∈ cohesiveSet G γ) :
    consensusLogNorm (ksJacobian w φ x) ≤ -semicontractionRate hw hcard φ γ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hγpi : γ ≤ Real.pi / 2 :=
    (hγlt.trans (maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi).2).le
  have hsub := consensusLogNorm_add_le hcard (ksOddJacobian w φ x) (ksEvenJacobian w φ x)
  have hodd := consensusLogNorm_ksOddJacobian_le hw hconn hcard hφ0.le hφpi.le hγ0.le hγpi hx
  have heven := consensusLogNorm_ksEvenJacobian_le hw hcard hφ0.le hφpi.le hγ0.le hγpi hx
  dsimp [ksJacobian, semicontractionRate]
  linarith

/-- **Theorem 3 (`\label{thm:max_cohes}`, reduced Euclidean logarithmic norm bound)**:
for any orthonormal basis matrix `b : ConsensusBasisMatrix V m` of `1_n⊥`,
`μ_2(R Df(x) Rᵀ) ≤ -semicontractionRate hw hcard φ γ` on `cohesiveSet G γ`. -/
theorem lpLogNorm_reduced_ksJacobian_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (b : ConsensusBasisMatrix V m) {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {φ γ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    {x : V → ℝ} (hx : x ∈ cohesiveSet G γ) :
    Matrix.lpLogNorm 2 (b.R * ksJacobian w φ x * b.Rᵀ) ≤ -semicontractionRate hw hcard φ γ := by
  rw [← consensusLogNorm_eq_lpLogNorm b]
  exact consensusLogNorm_ksJacobian_le hw hconn hcard hφ0 hφpi hγ0 hγlt hx

/-- **Zero-frustration Kuramoto limit (`φ = 0`)**: when `φ = 0` and `γ ∈ [0, π / 2]`, the even
Jacobian vanishes and `μ_{2,Π_n}(Df(x)) ≤ -cos(γ) λ_2(L_G)` on `cohesiveSet G γ` (strictly
negative whenever `γ < π / 2`). -/
theorem consensusLogNorm_ksJacobian_le_zero_frustration {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPositiveGraphWeight G w) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi / 2)
    {x : V → ℝ} (hx : x ∈ cohesiveSet G γ) :
    consensusLogNorm (ksJacobian w 0 x) ≤ -Real.cos γ * algebraicConnectivity hw hcard := by
  have hsub := consensusLogNorm_add_le hcard (ksOddJacobian w 0 x) (ksEvenJacobian w 0 x)
  have hodd := consensusLogNorm_ksOddJacobian_le hw hconn hcard le_rfl
    (by positivity) hγ0 hγpi hx
  have heven := consensusLogNorm_ksEvenJacobian_le hw hcard le_rfl
    (by positivity) hγ0 hγpi hx
  simp only [Real.cos_zero, Real.sin_zero, zero_mul] at hodd heven
  dsimp [ksJacobian]
  linarith

end LocalSemicontraction

end Papers.arxiv_2303_10127
