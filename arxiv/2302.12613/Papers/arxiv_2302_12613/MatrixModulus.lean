module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Constant-History Operators, Matrix Stability Modulus, and Spectral Radius

This module formalizes the constant-history operator $\hat{L}$ (`constHistory`, `constEval`,
`constEvalMatrix`), complex matrix eigenvalues (`IsComplexMatrixEigenvalue`), the finite-dimensional
stability modulus $s(A)$ (`matrixStabilityModulus`), and the spectral radius $r(A)$
(`matrixSpectralRadius`) for Section 2 of Xiao-Qiang Zhao, *The Linear Stability and Basic
Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `constHistory`, `constEval`, `constEvalMatrix`: constant-history embedding and
  $\hat{L} x = L(\hat{x})$
* `IsComplexMatrixEigenvalue`, `matrixEigenvalueReSet`, `matrixStabilityModulus`,
  `isGreatest_matrixStabilityModulus`, `matrixStabilityModulus_add_smul_one`
* `matrixToCLM`, `matrixSpectralRadius`, `le_matrixSpectralRadius_of_isComplexMatrixEigenvalue`,
  `isGreatest_norm_matrixSpectralRadius`

## Source correspondence

* `main.tex`, Section 2 (lines 110–120):
  constant-history embedding $\hat{x}$, operator $\hat{L}$, stability modulus $s(A)$, and
  spectral radius $r(A)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-! ### Constant-history embedding and operator $\hat{L}$ -/

/-- Constant-history embedding $\hat{x}(\theta) = x$ into $C([-\tau, 0], \mathbb{R}^m)$. -/
noncomputable def constHistory (τ : ℝ) (m : ℕ) :
    (Fin m → ℝ) →L[ℝ] C(Icc (-τ) 0, Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ContinuousMap.const (Icc (-τ) 0) x
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun x ↦ by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl)

theorem constHistory_def (τ : ℝ) (m : ℕ) :
    constHistory τ m =
      LinearMap.mkContinuous
        { toFun := fun x ↦ ContinuousMap.const (Icc (-τ) 0) x
          map_add' := fun _ _ ↦ by ext; rfl
          map_smul' := fun _ _ ↦ by ext; rfl }
        1 (fun x ↦ by
          rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ ↦ le_rfl) := rfl

@[simp, grind =] theorem constHistory_apply (τ : ℝ) (m : ℕ) (x : Fin m → ℝ) (θ : Icc (-τ) 0) :
    constHistory τ m x θ = x := rfl

theorem constHistory_monotone (τ : ℝ) (m : ℕ) : Monotone (constHistory τ m) :=
  fun _ _ hxy _ i ↦ hxy i

@[simp, grind =] theorem constHistory_nonneg_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} {x : Fin m → ℝ} :
    0 ≤ constHistory τ m x ↔ 0 ≤ x :=
  ⟨fun h i ↦ h ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ i, fun h ↦ constHistory_monotone τ m h⟩

theorem norm_constHistory_le (τ : ℝ) (m : ℕ) : ‖constHistory τ m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Associated finite-dimensional operator $\hat{L} x = L(\hat{x})$. -/
noncomputable def constEval {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  L.comp (constHistory τ m)

theorem constEval_def {τ : ℝ} {m : ℕ} (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEval L = L.comp (constHistory τ m) := rfl

@[simp, grind =] theorem constEval_apply {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (x : Fin m → ℝ) :
    constEval L x = L (constHistory τ m x) := rfl

@[simp] theorem constEval_add {τ : ℝ} {m : ℕ}
    (L₁ L₂ : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEval (L₁ + L₂) = constEval L₁ + constEval L₂ := by ext; simp

@[simp] theorem constEval_sub {τ : ℝ} {m : ℕ}
    (L₁ L₂ : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEval (L₁ - L₂) = constEval L₁ - constEval L₂ := by ext; simp

@[simp] theorem constEval_neg {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEval (-L) = -constEval L := by ext; simp

@[simp] theorem constEval_smul {τ : ℝ} {m : ℕ} (c : ℝ)
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEval (c • L) = c • constEval L := by ext; simp

/-- Standard $m \times m$ matrix representation of $\hat{L}$ in the canonical basis of
$\mathbb{R}^m$. -/
noncomputable def constEvalMatrix {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (constEval L).toLinearMap

theorem constEvalMatrix_def {τ : ℝ} {m : ℕ} (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEvalMatrix L = LinearMap.toMatrix' (constEval L).toLinearMap := rfl

@[simp, grind =] theorem mulVec_constEvalMatrix {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (x : Fin m → ℝ) :
    constEvalMatrix L *ᵥ x = constEval L x :=
  LinearMap.toMatrix'_mulVec (constEval L).toLinearMap x

theorem constEvalMatrix_apply {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (i j : Fin m) :
    constEvalMatrix L i j = L (constHistory τ m (Pi.single j 1)) i := rfl

@[simp] theorem constEvalMatrix_add {τ : ℝ} {m : ℕ}
    (L₁ L₂ : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEvalMatrix (L₁ + L₂) = constEvalMatrix L₁ + constEvalMatrix L₂ := by
  ext i j; simp [constEvalMatrix_apply]

@[simp] theorem constEvalMatrix_sub {τ : ℝ} {m : ℕ}
    (L₁ L₂ : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEvalMatrix (L₁ - L₂) = constEvalMatrix L₁ - constEvalMatrix L₂ := by
  ext i j; simp [constEvalMatrix_apply]

@[simp] theorem constEvalMatrix_neg {τ : ℝ} {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEvalMatrix (-L) = -constEvalMatrix L := by ext i j; simp [constEvalMatrix_apply]

@[simp] theorem constEvalMatrix_smul {τ : ℝ} {m : ℕ} (c : ℝ)
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    constEvalMatrix (c • L) = c • constEvalMatrix L := by ext i j; simp [constEvalMatrix_apply]

theorem constEvalMatrix_nonneg_of_positive {τ : ℝ} {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hL : ∀ ϕ, 0 ≤ ϕ → 0 ≤ L ϕ) :
    (constEvalMatrix L).IsEntrywiseNonneg :=
  fun i _ ↦ hL _ (constHistory_monotone τ m (Pi.single_nonneg.mpr zero_le_one)) i

/-! ### Complex matrix eigenvalues, stability modulus, and spectral radius -/

/-- Complex eigenvalue predicate for a real $m \times m$ matrix $A$. -/
def IsComplexMatrixEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) : Prop :=
  ∃ v : Fin m → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = z • v

theorem isComplexMatrixEigenvalue_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    IsComplexMatrixEigenvalue A z =
      (∃ v : Fin m → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = z • v) := rfl

@[simp, grind =] theorem isComplexMatrixEigenvalue_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {z : ℂ} :
    IsComplexMatrixEigenvalue A z ↔
      ∃ v : Fin m → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = z • v := Iff.rfl

theorem isComplexMatrixEigenvalue_iff_det_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    IsComplexMatrixEigenvalue A z ↔
      (z • (1 : Matrix (Fin m) (Fin m) ℂ) - A.map Complex.ofReal).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

private lemma isComplexMatrixEigenvalue_iff_isRoot_charpoly {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    IsComplexMatrixEigenvalue A z ↔ (A.map Complex.ofReal).charpoly.IsRoot z := by
  rw [isComplexMatrixEigenvalue_iff_det_eq_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have heq : (Matrix.scalar (Fin m)) z = z • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [heq]

theorem isComplexMatrixEigenvalue_ofReal_of_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (heq : A *ᵥ v = lam • v) :
    IsComplexMatrixEigenvalue A (lam : ℂ) := by
  refine ⟨Complex.ofReal ∘ v, fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp
    (congrFun h0 i)), funext fun i ↦ ?_⟩
  have hi := congrFun heq i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact_mod_cast hi

theorem finite_isComplexMatrixEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    {z : ℂ | IsComplexMatrixEigenvalue A z}.Finite := by
  let p := (A.map Complex.ofReal).charpoly
  refine p.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic (A.map Complex.ofReal)).ne_zero]
  exact (isComplexMatrixEigenvalue_iff_isRoot_charpoly A z).mp hz

theorem exists_isComplexMatrixEigenvalue {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ z : ℂ, IsComplexMatrixEigenvalue A z := by
  let p := (A.map Complex.ofReal).charpoly
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic (A.map Complex.ofReal)).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨z, (isComplexMatrixEigenvalue_iff_isRoot_charpoly A z).mpr hz⟩

/-- Set of real parts of complex eigenvalues of $A$. -/
def matrixEigenvalueReSet {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Set ℝ :=
  Complex.re '' {z : ℂ | IsComplexMatrixEigenvalue A z}

theorem matrixEigenvalueReSet_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixEigenvalueReSet A = Complex.re '' {z : ℂ | IsComplexMatrixEigenvalue A z} := rfl

@[simp, grind =] theorem mem_matrixEigenvalueReSet_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {r : ℝ} : r ∈ matrixEigenvalueReSet A ↔ ∃ z : ℂ, IsComplexMatrixEigenvalue A z ∧ z.re = r :=
  Iff.rfl

theorem matrixEigenvalueReSet_finite {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (matrixEigenvalueReSet A).Finite := (finite_isComplexMatrixEigenvalue A).image Complex.re

theorem matrixEigenvalueReSet_nonempty {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    (matrixEigenvalueReSet A).Nonempty :=
  let ⟨z, hz⟩ := exists_isComplexMatrixEigenvalue A; ⟨z.re, z, hz, rfl⟩

/-- Stability modulus $s(A) = \max\{\mathrm{Re}(\lambda) : \lambda \in \sigma(A)\}$. -/
noncomputable def matrixStabilityModulus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup (matrixEigenvalueReSet A)

theorem matrixStabilityModulus_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixStabilityModulus A = sSup (matrixEigenvalueReSet A) := rfl

theorem isGreatest_matrixStabilityModulus {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    IsGreatest (matrixEigenvalueReSet A) (matrixStabilityModulus A) :=
  have hcpt := (matrixEigenvalueReSet_finite A).isCompact
  ⟨hcpt.sSup_mem (matrixEigenvalueReSet_nonempty A), fun _ hr ↦ le_csSup hcpt.bddAbove hr⟩

theorem le_matrixStabilityModulus_of_isComplexMatrixEigenvalue {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {z : ℂ} (hz : IsComplexMatrixEigenvalue A z) :
    z.re ≤ matrixStabilityModulus A :=
  le_csSup (matrixEigenvalueReSet_finite A).bddAbove ⟨z, hz, rfl⟩

theorem exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ z : ℂ, IsComplexMatrixEigenvalue A z ∧ z.re = matrixStabilityModulus A :=
  (isGreatest_matrixStabilityModulus A).1

theorem isComplexMatrixEigenvalue_add_smul_one_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (z : ℂ) :
    IsComplexMatrixEigenvalue (A + c • 1) z ↔ IsComplexMatrixEigenvalue A (z - (c : ℂ)) := by
  have hmap : (A + c • (1 : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofReal =
      A.map Complex.ofReal + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  exact ⟨eq_sub_of_add_eq, add_eq_of_eq_sub⟩

theorem matrixStabilityModulus_add_smul_one {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) : matrixStabilityModulus (A + c • 1) = matrixStabilityModulus A + c := by
  obtain ⟨z₀, hz₀, hz₀_re⟩ := exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus A
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, _⟩ :=
      exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus (A + c • 1)
    have hle := le_matrixStabilityModulus_of_isComplexMatrixEigenvalue
      ((isComplexMatrixEigenvalue_add_smul_one_iff A c w).mp hw)
    simp only [Complex.sub_re, Complex.ofReal_re] at hle; linarith
  · have hz' : IsComplexMatrixEigenvalue (A + c • 1) (z₀ + (c : ℂ)) := by
      rwa [isComplexMatrixEigenvalue_add_smul_one_iff, add_sub_cancel_right]
    simpa [hz₀_re] using le_matrixStabilityModulus_of_isComplexMatrixEigenvalue hz'

/-- Continuous linear operator on $\mathbb{R}^m$ associated to $A$. -/
noncomputable def matrixToCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

theorem matrixToCLM_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixToCLM A = LinearMap.toContinuousLinearMap (Matrix.toLin' A) := rfl

@[simp, grind =] theorem matrixToCLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    matrixToCLM A x = A *ᵥ x := rfl

@[simp] theorem matrixToCLM_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext x i; simp [Matrix.smul_mulVec]

/-- Spectral radius $r(A)$ of a real $m \times m$ matrix $A$ via `gelfandRadius (matrixToCLM A)`. -/
noncomputable def matrixSpectralRadius {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  gelfandRadius (matrixToCLM A)

theorem matrixSpectralRadius_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixSpectralRadius A = gelfandRadius (matrixToCLM A) := rfl

theorem matrixSpectralRadius_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixSpectralRadius A := gelfandRadius_nonneg (matrixToCLM A)

theorem matrixSpectralRadius_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixSpectralRadius (c • A) = |c| * matrixSpectralRadius A := by
  rw [matrixSpectralRadius, matrixToCLM_smul, gelfandRadius_smul, Real.norm_eq_abs,
    matrixSpectralRadius]

private lemma equivPi_complexify_matrixToCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (w : TauCeti.Complexification (Fin m → ℝ)) :
    TauCeti.Complexification.equivPi (Fin m) ((matrixToCLM A).complexify w) =
      (A.map Complex.ofReal) *ᵥ TauCeti.Complexification.equivPi (Fin m) w := by
  ext i; apply Complex.ext <;> simp [Matrix.mulVec, dotProduct]

private lemma isComplexMatrixEigenvalue_iff_complexify {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (z : ℂ) :
    IsComplexMatrixEigenvalue A z ↔
      ∃ w : TauCeti.Complexification (Fin m → ℝ),
        w ≠ 0 ∧ (matrixToCLM A).complexify w = z • w := by
  let e := TauCeti.Complexification.equivPi (Fin m)
  exact ⟨fun ⟨v, hv0, hv⟩ ↦ ⟨e.symm v, fun h0 ↦ hv0 (by simpa using congrArg e h0),
    e.injective (by rw [equivPi_complexify_matrixToCLM, e.apply_symm_apply, hv, map_smul,
      e.apply_symm_apply])⟩,
    fun ⟨w, hw0, hw⟩ ↦ ⟨e w, fun h0 ↦ hw0 (e.injective (by simpa using h0)),
      by rw [← equivPi_complexify_matrixToCLM, hw, map_smul]⟩⟩

theorem le_matrixSpectralRadius_of_isComplexMatrixEigenvalue {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {z : ℂ} (hz : IsComplexMatrixEigenvalue A z) :
    ‖z‖ ≤ matrixSpectralRadius A := by
  obtain ⟨w, hw0, hw⟩ := (isComplexMatrixEigenvalue_iff_complexify A z).mp hz
  exact ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hw0 hw

theorem isGreatest_norm_matrixSpectralRadius {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    IsGreatest ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | IsComplexMatrixEigenvalue A z})
      (matrixSpectralRadius A) := by
  let EC := TauCeti.Complexification (Fin m → ℝ)
  let T := matrixToCLM A
  have hEnd : Nontrivial (EC →L[ℂ] EC) := by
    let x : Fin m → ℝ := fun _ ↦ 1
    have hx : x ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, NeZero.pos m⟩)
    refine ⟨1, 0, fun h10 ↦ hx ?_⟩
    simpa using congrArg (fun L : EC →L[ℂ] EC ↦ (L (TauCeti.Complexification.ofReal x)).re) h10
  obtain ⟨μ, hμ_spec, hμ_nnnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T.complexify
  rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius] at hμ_nnnorm
  have hμ_norm : ‖μ‖ = matrixSpectralRadius A := by
    simpa [matrixSpectralRadius, T, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] using
      congrArg ENNReal.toReal hμ_nnnorm
  have hμ_eig : IsComplexMatrixEigenvalue A μ := by
    rw [isComplexMatrixEigenvalue_iff_complexify]; rw [spectrum.mem_iff] at hμ_spec
    have hnot_inj : ¬ Function.Injective
        (algebraMap ℂ (EC →L[ℂ] EC) μ - T.complexify).toLinearMap := fun hinj ↦ by
      have : FiniteDimensional ℂ EC :=
        (TauCeti.Complexification.finiteDimensional_iff (Fin m → ℝ)).mpr inferInstance
      exact hμ_spec (ContinuousLinearMap.isUnit_iff_bijective.mpr
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
    obtain ⟨w, hw_ker, hw0⟩ := hnot_inj
    change (algebraMap ℂ (EC →L[ℂ] EC) μ - T.complexify) w = 0 at hw_ker
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      sub_eq_zero] at hw_ker
    exact ⟨w, hw0, hw_ker.symm⟩
  exact ⟨⟨μ, hμ_eig, hμ_norm⟩, fun _ ⟨_, hz, h⟩ ↦
    h ▸ le_matrixSpectralRadius_of_isComplexMatrixEigenvalue hz⟩

end Papers.arxiv_2302_12613
