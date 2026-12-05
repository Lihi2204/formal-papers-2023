module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2307_15596.IPGMGlobalKL
import Papers.arxiv_2307_15596.InexactPGM
import Papers.arxiv_2307_15596.Preliminaries
import Papers.arxiv_2307_15596.SurrogateKL
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Remark 3.24 and Section 4: Comparison Between IPGM and iFB, and Nonconvex Image Restoration

Formalization of `Algorithm 4`, `Remark 3.24` (`main.tex:1308-1346`), and
`Section 4` (`\label{sec:6}`, `main.tex:1348-1431`, Nonconvex Image Restoration) of
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Comparison between IPGM and iFB (`Algorithm 4`, `Remark 3.24`)**:
  `InexactFB.objective_strict_descent`, `ipgm_convex_stopping_choices`, `ipgm_convex_second_choice`.
- **Nonconvex image restoration (`Section 4`)**:
  `imageRestoreSmooth`, `imageRestoreNonsmooth`, `imageRestoreObj`, `matrixColSumMax`,
  `matrixRowSumMax`, `imageRestoreGradVec`, `imageRestoreDualSet`, `imageRestoreDualObj`,
  `imageRestoreObj_nonneg`, `analyticOnNhd_imageRestoreSmooth`,
  `hasGradientAt_imageRestoreSmooth`, `gradient_imageRestoreSmooth`,
  `lipschitzGrad_imageRestoreSmooth`, `satisfiesDescent_imageRestoreSmooth`,
  `isWeaklyConvex_zero_imageRestoreNonsmooth`, `isSemialgebraicEReal_imageRestoreNonsmooth`,
  `imageRestore_weak_duality`, `imageRestore_dualGap_primal_eq`, `imageRestore_stop_by_dual_gap`,
  `imageRestore_ipgmSurrogateConst_eq`, `imageRestore_ipgm_converges`,
  `imageRestore_ipgm_converges_rates`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace Matrix

/-! ### Part A: Comparison between IPGM and iFB (`Algorithm 4`, `Remark 3.24`) -/

section ComparisonIPGMiFB

/-- Strict sufficient-decrease property of the Bonettini–Prato–Rebegoldi inexact forward-backward
algorithm `InexactFB` (`Algorithm 4`, `Remark 3.24(i)`, `\eqref{condi less}`,
`main.tex:1318-1323, 1338-1339`): when `f` satisfies `SatisfiesDescent f L` and `g` is convex
(`IsWeaklyConvex 0 g`), every iteration satisfies `g (A.x (k + 1)) ≠ ⊤`, strict sufficient
decrease `φ (x (k + 1)) + ((1 - L * λ) / (2 * λ)) ‖x (k + 1) - x k‖ ^ 2 < φ (x k)`, and
strict objective decrease `φ (x (k + 1)) < φ (x k)`. -/
theorem InexactFB.objective_strict_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → EReal} {L : ℝ}
    (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex 0 g) (A : InexactFB f g L) (k : ℕ) :
    g (A.x (k + 1)) ≠ ⊤ ∧
      ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
          ((((1 - L * A.lam) / (2 * A.lam)) * ‖A.x (k + 1) - A.x k‖ ^ 2 : ℝ) : EReal) <
        (f (A.x k) : EReal) + g (A.x k) ∧
      (f (A.x (k + 1)) : EReal) + g (A.x (k + 1)) < (f (A.x k) : EReal) + g (A.x k) := by
  have hg_bot : ∀ z : H, g z ≠ ⊥ := (isWeaklyConvex_iff.1 hg).2.1.ne_bot
  have hdesc_step := A.descent_step k
  have hgx1_top : g (A.x (k + 1)) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_add_top] at hdesc_step; exact not_top_lt hdesc_step
  have hgx1_bot : g (A.x (k + 1)) ≠ ⊥ := hg_bot (A.x (k + 1))
  have hlam_pos : 0 < A.lam := A.lam_pos
  have hcoeff_nn : 0 ≤ ((1 - L * A.lam) / (2 * A.lam)) * ‖A.x (k + 1) - A.x k‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_pos.2 A.lam_lt).le (by linarith)) (sq_nonneg _)
  have hf_desc := (satisfiesDescent_iff.1 hf).2.2 (A.x (k + 1)) (A.x k)
  rcases eq_or_ne (g (A.x k)) ⊤ with htop_k | hntop_k
  · refine ⟨hgx1_top, ?_, ?_⟩
    · rw [htop_k, EReal.coe_add_top, lt_top_iff_ne_top]
      exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hgx1_top) (EReal.coe_ne_top _)
    · rw [htop_k, EReal.coe_add_top, lt_top_iff_ne_top]
      exact EReal.add_ne_top (EReal.coe_ne_top _) hgx1_top
  · have hgxk_bot : g (A.x k) ≠ ⊥ := hg_bot (A.x k)
    rw [← EReal.coe_toReal hgx1_top hgx1_bot, ← EReal.coe_toReal hntop_k hgxk_bot,
      ← EReal.coe_add, EReal.coe_lt_coe_iff] at hdesc_step
    have hstrict_real : (f (A.x (k + 1)) + (g (A.x (k + 1))).toReal) +
        ((1 - L * A.lam) / (2 * A.lam)) * ‖A.x (k + 1) - A.x k‖ ^ 2 <
        f (A.x k) + (g (A.x k)).toReal := by
      have hid : ((1 - L * A.lam) / (2 * A.lam)) * ‖A.x (k + 1) - A.x k‖ ^ 2 =
          ‖A.x (k + 1) - A.x k‖ ^ 2 / (2 * A.lam) - (L / 2) * ‖A.x (k + 1) - A.x k‖ ^ 2 := by
        field_simp [hlam_pos.ne']
      linarith
    refine ⟨hgx1_top, ?_, ?_⟩ <;>
      rw [← EReal.coe_toReal hgx1_top hgx1_bot, ← EReal.coe_toReal hntop_k hgxk_bot,
        ← EReal.coe_add, ← EReal.coe_add]
    · rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hstrict_real
    · rw [EReal.coe_lt_coe_iff]; linarith

/-- Comparison identities and adaptive monotonic descent for `InexactPGM` in the convex case
`ϱ = 0` (`Remark 3.24(i)`, `\eqref{1st choice}`, `\eqref{2nd choie}`, `main.tex:1332-1339`). -/
theorem ipgm_convex_stopping_choices {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g : H → EReal} {L : ℝ} (A : InexactPGM f g L 0) :
    (∀ k : ℕ, min (A.lam * (1 - A.lam * 0) * A.eps k ^ 2 / 2) (A.rho k) =
        min (A.lam * A.eps k ^ 2 / 2) (A.rho k)) ∧
      (ipgmC1 L 0 A.lam = A.lam * (1 - A.lam * L)) ∧
      (ipgmC2 0 A.lam = 4 * Real.sqrt (2 * A.lam)) ∧
      (∀ [FiniteDimensional ℝ H], SatisfiesDescent f L → IsWeaklyConvex 0 g →
        A.eps 0 ≤ A.r 0 → A.theta ≤ A.mu →
        (∀ k : ℕ, A.rho k = ipgmConst L 0 A.lam * A.eps k ^ 2) →
        ∀ k : ℕ,
          ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
              (((ipgmC1 L 0 A.lam / 4) * ‖A.dir k‖ ^ 2 : ℝ) : EReal) ≤
            (f (A.x k) : EReal) + g (A.x k)) := by
  refine ⟨fun k ↦ by simp only [mul_zero, sub_zero, mul_one], ?_, ?_, ?_⟩
  · rw [ipgmC1_def, add_zero]
  · rw [ipgmC2_def, sub_zero, div_inv_eq_mul, mul_comm 2 A.lam]; ring
  · intro _ hf hg heps htheta hrho k
    exact A.adaptive_descent_ereal hf hg heps htheta hrho k

/-- Second error selection `\eqref{2nd choie}` of `Remark 3.24(i)` (`main.tex:1335-1337`): in
the convex case `ϱ = 0`, `ipgmSurrogateConst L 0 A.lam = min (A.lam / 2) (ipgmConst L 0 A.lam)`,
and the subproblem error tolerance satisfies
`min (A.lam * (1 - A.lam * 0) * A.eps k ^ 2 / 2) (ipgmConst L 0 A.lam * A.eps k ^ 2) =
ipgmSurrogateConst L 0 A.lam * A.eps k ^ 2` for every `k : ℕ`. -/
theorem ipgm_convex_second_choice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g : H → EReal} {L : ℝ} (A : InexactPGM f g L 0) :
    ipgmSurrogateConst L 0 A.lam = min (A.lam / 2) (ipgmConst L 0 A.lam) ∧
      ∀ k : ℕ,
        min (A.lam * (1 - A.lam * 0) * A.eps k ^ 2 / 2)
            (ipgmConst L 0 A.lam * A.eps k ^ 2) =
          ipgmSurrogateConst L 0 A.lam * A.eps k ^ 2 := by
  have hsur : ipgmSurrogateConst L 0 A.lam = min (A.lam / 2) (ipgmConst L 0 A.lam) := by
    rw [ipgmSurrogateConst_def, mul_zero, sub_zero, mul_one]
  refine ⟨hsur, fun k ↦ ?_⟩
  rw [hsur, min_mul_of_nonneg _ _ (sq_nonneg (A.eps k))]
  simp only [mul_zero, sub_zero, mul_one]
  ring_nf

end ComparisonIPGMiFB

/-! ### Part B: Nonconvex Image Restoration (`Section 4`) -/

section ImageRestorationDefs

/-- Smooth data-fidelity term for nonconvex image restoration (`Section 4`, `\eqref{ncvimage}`,
`main.tex:1351-1357`): `f(x) = ∑ i, log (1 + ((A x - b) i) ^ 2)`. -/
noncomputable def imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.log (1 + (A.toEuclideanLin x i - b i) ^ 2)

/-- Definitional unfolding of `imageRestoreSmooth`. -/
theorem imageRestoreSmooth_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    imageRestoreSmooth A b = fun x ↦ ∑ i : Fin n, Real.log (1 + (A.toEuclideanLin x i - b i) ^ 2) :=
  by rfl

/-- Evaluation formula for `imageRestoreSmooth`. -/
@[simp, grind =]
theorem imageRestoreSmooth_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    imageRestoreSmooth A b x =
      ∑ i : Fin n, Real.log (1 + (A.toEuclideanLin x i - b i) ^ 2) := by rfl

/-- Nonsmooth `ℓ₁` regularization term for nonconvex image restoration (`Section 4`,
`\eqref{ncvimage}`, `main.tex:1351-1357`): `g(x) = γ * ∑ i, |(B x) i|` valued in `EReal`. -/
noncomputable def imageRestoreNonsmooth {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((γ * ∑ i : Fin m, |B.toEuclideanLin x i| : ℝ) : EReal)

/-- Definitional unfolding of `imageRestoreNonsmooth`. -/
theorem imageRestoreNonsmooth_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    imageRestoreNonsmooth B γ =
      fun x ↦ ((γ * ∑ i : Fin m, |B.toEuclideanLin x i| : ℝ) : EReal) := by rfl

/-- Evaluation formula for `imageRestoreNonsmooth`. -/
@[simp, grind =]
theorem imageRestoreNonsmooth_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    imageRestoreNonsmooth B γ x = ((γ * ∑ i : Fin m, |B.toEuclideanLin x i| : ℝ) : EReal) := by
  rfl

/-- Composite objective `φ(x) = f(x) + g(x)` for nonconvex image restoration (`\eqref{ncvimage}`,
`main.tex:1352`). -/
noncomputable def imageRestoreObj {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (imageRestoreSmooth A b x : EReal) + imageRestoreNonsmooth B γ x

/-- Definitional unfolding of `imageRestoreObj`. -/
theorem imageRestoreObj_def {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    imageRestoreObj A b B γ = fun x ↦
      (imageRestoreSmooth A b x : EReal) + imageRestoreNonsmooth B γ x := by rfl

/-- Evaluation formula for `imageRestoreObj`. -/
@[simp, grind =]
theorem imageRestoreObj_apply {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    imageRestoreObj A b B γ x =
      (imageRestoreSmooth A b x : EReal) + imageRestoreNonsmooth B γ x := by rfl

/-- Induced `ℓ₁` matrix norm `‖A‖₁ = max_j ∑_i |A_{ij}|` (`main.tex:1363`). -/
noncomputable def matrixColSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun j ↦ ∑ i : Fin m, |A i j|)
  else 0

/-- Definitional unfolding of `matrixColSumMax`. -/
theorem matrixColSumMax_def {m n : ℕ} :
    (matrixColSumMax : Matrix (Fin m) (Fin n) ℝ → ℝ) = fun A ↦
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun j ↦ ∑ i : Fin m, |A i j|)
      else 0 := by rfl

/-- Evaluation formula for `matrixColSumMax`. -/
@[simp, grind =]
theorem matrixColSumMax_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixColSumMax A =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun j ↦ ∑ i : Fin m, |A i j|)
      else 0 := by rfl

/-- Induced `ℓ_∞` matrix norm `‖A‖_∞ = max_i ∑_j |A_{ij}|` (`main.tex:1363`). -/
noncomputable def matrixRowSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (fun i ↦ ∑ j : Fin n, |A i j|)
  else 0

/-- Definitional unfolding of `matrixRowSumMax`. -/
theorem matrixRowSumMax_def {m n : ℕ} :
    (matrixRowSumMax : Matrix (Fin m) (Fin n) ℝ → ℝ) = fun A ↦
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h (fun i ↦ ∑ j : Fin n, |A i j|)
      else 0 := by rfl

/-- Evaluation formula for `matrixRowSumMax`. -/
@[simp, grind =]
theorem matrixRowSumMax_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixRowSumMax A =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.sup' h (fun i ↦ ∑ j : Fin n, |A i j|)
      else 0 := by rfl

/-- Residual score vector `u(x)` with components `(Ax - b)_i / (1 + (Ax - b)_i ^ 2)`
(`main.tex:1359`). -/
noncomputable def imageRestoreGradVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (A.toEuclideanLin x i - b i) / (1 + (A.toEuclideanLin x i - b i) ^ 2))

/-- Definitional unfolding of `imageRestoreGradVec`. -/
theorem imageRestoreGradVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    imageRestoreGradVec A b = fun x ↦
      WithLp.toLp 2
        (fun i ↦ (A.toEuclideanLin x i - b i) / (1 + (A.toEuclideanLin x i - b i) ^ 2)) := by rfl

/-- Evaluation formula for `imageRestoreGradVec`. -/
@[simp, grind =]
theorem imageRestoreGradVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    imageRestoreGradVec A b x =
      WithLp.toLp 2
        (fun i ↦ (A.toEuclideanLin x i - b i) / (1 + (A.toEuclideanLin x i - b i) ^ 2)) := by rfl

/-- Dual feasible box `γ 𝔹^∞ = {y ∈ ℝ^m | ∀ i, |y_i| ≤ γ}` (`main.tex:1414`). -/
def imageRestoreDualSet (m : ℕ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ i : Fin m, |y i| ≤ γ}

/-- Definitional unfolding of `imageRestoreDualSet`. -/
theorem imageRestoreDualSet_def (m : ℕ) (γ : ℝ) :
    imageRestoreDualSet m γ = {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |y i| ≤ γ} := by rfl

/-- Membership characterization for `imageRestoreDualSet`. -/
@[simp, grind =]
theorem mem_imageRestoreDualSet_iff {m : ℕ} {γ : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ imageRestoreDualSet m γ ↔ ∀ i : Fin m, |y i| ≤ γ := by rfl

/-- Dual proximal subproblem objective `Ψ_{λ, z}(y)` (`\eqref{dual problem num}`,
`main.tex:1412`), written with `EReal` indicator `δ_{γ 𝔹^∞}` as a maximization concave objective. -/
noncomputable def imageRestoreDualObj {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (lam γ : ℝ) (z : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((-(lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 + ⟪B.toEuclideanLin z, y⟫_ℝ : ℝ) : EReal) -
    VariationalAnalysis.charIndicator (imageRestoreDualSet m γ) y

/-- Definitional unfolding of `imageRestoreDualObj`. -/
theorem imageRestoreDualObj_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (lam γ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    imageRestoreDualObj B lam γ z = fun y ↦
      ((-(lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 + ⟪B.toEuclideanLin z, y⟫_ℝ : ℝ) : EReal) -
        VariationalAnalysis.charIndicator (imageRestoreDualSet m γ) y := by rfl

/-- Evaluation formula for `imageRestoreDualObj`. -/
@[simp, grind =]
theorem imageRestoreDualObj_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (lam γ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    imageRestoreDualObj B lam γ z y =
      ((-(lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 + ⟪B.toEuclideanLin z, y⟫_ℝ : ℝ) : EReal) -
        VariationalAnalysis.charIndicator (imageRestoreDualSet m γ) y := by rfl

end ImageRestorationDefs

section ImageRestorationTheory

private lemma matrixColSumMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixColSumMax A := by
  rw [matrixColSumMax_apply]
  split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ∑ i : Fin m, |A i j|) hj₀)
  · exact le_rfl

private lemma matrixRowSumMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixRowSumMax A := by
  rw [matrixRowSumMax_apply]
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j : Fin n, |A i j|) hi₀)
  · exact le_rfl

private lemma col_sum_abs_le_matrixColSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : ∑ i : Fin m, |A i j| ≤ matrixColSumMax A := by
  rw [matrixColSumMax_apply]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ ∑ i : Fin m, |A i k|) (Finset.mem_univ j)

private lemma row_sum_abs_le_matrixRowSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : ∑ j : Fin n, |A i j| ≤ matrixRowSumMax A := by
  rw [matrixRowSumMax_apply]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ ∑ j : Fin n, |A k j|) (Finset.mem_univ i)

private lemma matrixColSumMax_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixColSumMax Aᵀ = matrixRowSumMax A := by
  rw [matrixColSumMax_apply, matrixRowSumMax_apply]; simp only [Matrix.transpose_apply]

private lemma matrixRowSumMax_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixRowSumMax Aᵀ = matrixColSumMax A := by
  rw [matrixRowSumMax_apply, matrixColSumMax_apply]; simp only [Matrix.transpose_apply]

/-- Nonnegativity `0 ≤ imageRestoreObj A b B γ x` for `0 ≤ γ` (`main.tex:1365`). -/
theorem imageRestoreObj_nonneg {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ imageRestoreObj A b B γ x := by
  rw [imageRestoreObj_apply, imageRestoreSmooth_apply, imageRestoreNonsmooth_apply,
    ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  linarith [sq_nonneg (A.toEuclideanLin x i - b i)]

/-- Real-analyticity of `imageRestoreSmooth A b` everywhere on `EuclideanSpace ℝ (Fin n)`
(`main.tex:1365`), hence `AnalyticAt` at every point and `ContDiff ℝ 2`. -/
theorem analyticOnNhd_imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℝ (imageRestoreSmooth A b) Set.univ := by
  rw [imageRestoreSmooth_def]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ ?_
  let Li : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap
  have harg : AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + (A.toEuclideanLin x i - b i) ^ 2) Set.univ :=
    analyticOnNhd_const.add (((Li.analyticOnNhd Set.univ).sub analyticOnNhd_const).pow 2)
  intro x hx
  have hpos : 0 < 1 + (A.toEuclideanLin x i - b i) ^ 2 := by
    linarith [sq_nonneg (A.toEuclideanLin x i - b i)]
  exact AnalyticAt.comp (g := Real.log)
    (f := fun z : EuclideanSpace ℝ (Fin n) ↦ 1 + (A.toEuclideanLin z i - b i) ^ 2)
    (analyticAt_log hpos) (harg x hx)

/-- Explicit gradient formula for `imageRestoreSmooth A b` (`main.tex:1358-1360`):
`HasGradientAt (imageRestoreSmooth A b) ((2 : ℝ) • Aᵀ.toEuclideanLin u)` where
`u = imageRestoreGradVec A b x`. -/
theorem hasGradientAt_imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (imageRestoreSmooth A b)
      ((2 : ℝ) • Aᵀ.toEuclideanLin (imageRestoreGradVec A b x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, imageRestoreSmooth_def]
  let φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ Real.log (1 + (A.toEuclideanLin z i - b i) ^ 2)
  let φ' : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦
    (2 * imageRestoreGradVec A b x i) •
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (φ i) (φ' i) x := fun i _ ↦ by
    let Li : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap
    have hLi : HasFDerivAt (fun z ↦ A.toEuclideanLin z i - b i) Li x := by
      refine (Li.hasFDerivAt.sub (hasFDerivAt_const (b i) x)).congr_fderiv ?_
      ext v; simp
    have hsq : HasFDerivAt (fun z ↦ 1 + (A.toEuclideanLin z i - b i) ^ 2)
        ((2 * (A.toEuclideanLin x i - b i)) • Li) x := by
      refine ((hasFDerivAt_const (1 : ℝ) x).add (hLi.pow 2)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have hpos : 1 + (A.toEuclideanLin x i - b i) ^ 2 ≠ 0 := by
      linarith [sq_nonneg (A.toEuclideanLin x i - b i)]
    refine (hsq.log hpos).congr_fderiv ?_
    ext v; simp only [φ', smul_apply, smul_eq_mul, imageRestoreGradVec_apply, PiLp.toLp_apply, Li]
    ring
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  ext v
  simp only [φ', sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', PiLp.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  have hadj : ⟪Aᵀ.toEuclideanLin (imageRestoreGradVec A b x), v⟫_ℝ =
      ⟪imageRestoreGradVec A b x, A.toEuclideanLin v⟫_ℝ := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1; rw [h1, LinearMap.adjoint_inner_left]
  rw [real_inner_smul_left, hadj, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Gradient evaluation formula for `imageRestoreSmooth A b` (`main.tex:1358-1360`). -/
theorem gradient_imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    gradient (imageRestoreSmooth A b) x =
      (2 : ℝ) • Aᵀ.toEuclideanLin (imageRestoreGradVec A b x) :=
  (hasGradientAt_imageRestoreSmooth A b x).gradient

private lemma norm_sq_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ matrixColSumMax A * matrixRowSumMax A * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hrow : ∀ i : Fin m, (A.toEuclideanLin x i) ^ 2 ≤
      matrixRowSumMax A * ∑ j : Fin n, |A i j| * x j ^ 2 := fun i ↦ by
    have hax : A.toEuclideanLin x i = ∑ j : Fin n, A i j * x j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hax]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin n ↦ Real.sqrt |A i j|)
      (fun j : Fin n ↦ Real.sqrt |A i j| * x j * (if 0 ≤ A i j then 1 else -1))
    have hlhs : (∑ j : Fin n,
        Real.sqrt |A i j| * (Real.sqrt |A i j| * x j * (if 0 ≤ A i j then 1 else -1))) ^ 2 =
        (∑ j : Fin n, A i j * x j) ^ 2 := by
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq := Real.mul_self_sqrt (abs_nonneg (A i j))
      have hsgn : |A i j| * (if 0 ≤ A i j then (1 : ℝ) else -1) = A i j := by
        split_ifs with h <;>
          [rw [abs_of_nonneg h, mul_one]; rw [abs_of_neg (lt_of_not_ge h), mul_neg_one, neg_neg]]
      calc Real.sqrt |A i j| * (Real.sqrt |A i j| * x j * (if 0 ≤ A i j then 1 else -1))
          = (Real.sqrt |A i j| * Real.sqrt |A i j|) *
              (if 0 ≤ A i j then 1 else -1) * x j := by ring
        _ = A i j * x j := by rw [hsq, hsgn]
    have hrhs1 : (∑ j : Fin n, (Real.sqrt |A i j|) ^ 2) = ∑ j : Fin n, |A i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : (∑ j : Fin n,
        (Real.sqrt |A i j| * x j * (if 0 ≤ A i j then 1 else -1)) ^ 2) =
        ∑ j : Fin n, |A i j| * x j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsgn2 : (if 0 ≤ A i j then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      calc (Real.sqrt |A i j| * x j * (if 0 ≤ A i j then 1 else -1)) ^ 2
          = (Real.sqrt |A i j|) ^ 2 * x j ^ 2 * (if 0 ≤ A i j then 1 else -1) ^ 2 := by ring
        _ = |A i j| * x j ^ 2 := by rw [Real.sq_sqrt (abs_nonneg _), hsgn2, mul_one]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (row_sum_abs_le_matrixRowSumMax A i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ i : Fin m, (A.toEuclideanLin x i) ^ 2
      ≤ ∑ i : Fin m, (matrixRowSumMax A * ∑ j : Fin n, |A i j| * x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = matrixRowSumMax A * ∑ i : Fin m, ∑ j : Fin n, |A i j| * x j ^ 2 := by rw [Finset.mul_sum]
    _ = matrixRowSumMax A * ∑ j : Fin n, (∑ i : Fin m, |A i j|) * x j ^ 2 := by
        rw [Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    _ ≤ matrixRowSumMax A * ∑ j : Fin n, matrixColSumMax A * x j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (col_sum_abs_le_matrixColSumMax A j) (sq_nonneg _))
          (matrixRowSumMax_nonneg A)
    _ = matrixColSumMax A * matrixRowSumMax A * ∑ j : Fin n, x j ^ 2 := by
        rw [← Finset.mul_sum]; ring

private lemma abs_div_one_add_sq_sub_le (s t : ℝ) :
    |s / (1 + s ^ 2) - t / (1 + t ^ 2)| ≤ |s - t| := by
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hden : 0 < (1 + s ^ 2) * (1 + t ^ 2) := mul_pos hs ht
  have hid : s / (1 + s ^ 2) - t / (1 + t ^ 2) =
      (s - t) * (1 - s * t) / ((1 + s ^ 2) * (1 + t ^ 2)) := by
    field_simp [hs.ne', ht.ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |1 - s * t| ≤ (1 + s ^ 2) * (1 + t ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t), sq_nonneg (s * t)]
  exact mul_le_mul_of_nonneg_left hnum (abs_nonneg (s - t))

/-- Global Lipschitz continuity of `gradient (imageRestoreSmooth A b)` with constant
`L = 2 * matrixColSumMax A * matrixRowSumMax A` (`main.tex:1361-1364`). -/
theorem lipschitzGrad_imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad (2 * matrixColSumMax A * matrixRowSumMax A)
      (imageRestoreSmooth A b) (gradient (imageRestoreSmooth A b)) := by
  have hL_nn : 0 ≤ 2 * matrixColSumMax A * matrixRowSumMax A :=
    mul_nonneg (mul_nonneg two_pos.le (matrixColSumMax_nonneg A)) (matrixRowSumMax_nonneg A)
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨hL_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasGradientAt_imageRestoreSmooth A b x).gradient ▸
      (hasGradientAt_imageRestoreSmooth A b x).hasFDerivAt
  · rw [gradient_imageRestoreSmooth, gradient_imageRestoreSmooth, ← smul_sub, ← map_sub]
    let d := imageRestoreGradVec A b x - imageRestoreGradVec A b y
    have hnorm_smul : ‖(2 : ℝ) • Aᵀ.toEuclideanLin d‖ = 2 * ‖Aᵀ.toEuclideanLin d‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]
    have hsq_Atd : ‖Aᵀ.toEuclideanLin d‖ ^ 2 ≤
        matrixColSumMax A * matrixRowSumMax A * ‖d‖ ^ 2 := by
      have h1 := norm_sq_toEuclideanLin_le Aᵀ d
      rwa [matrixColSumMax_transpose, matrixRowSumMax_transpose, mul_comm (matrixRowSumMax A)] at h1
    have hsq_d : ‖d‖ ^ 2 ≤ ‖A.toEuclideanLin (x - y)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : d i = (A.toEuclideanLin x i - b i) / (1 + (A.toEuclideanLin x i - b i) ^ 2) -
          (A.toEuclideanLin y i - b i) / (1 + (A.toEuclideanLin y i - b i) ^ 2) := by
        simp [d, imageRestoreGradVec_apply]
      have hdiff : (A.toEuclideanLin x i - b i) - (A.toEuclideanLin y i - b i) =
          A.toEuclideanLin (x - y) i := by rw [map_sub]; simp only [PiLp.sub_apply]; ring
      rw [hi]
      have habs := abs_div_one_add_sq_sub_le (A.toEuclideanLin x i - b i)
        (A.toEuclideanLin y i - b i)
      rw [hdiff] at habs; exact sq_le_sq.2 habs
    have hsq_Axy := norm_sq_toEuclideanLin_le A (x - y)
    have hsq_total : ‖(2 : ℝ) • Aᵀ.toEuclideanLin d‖ ^ 2 ≤
        (2 * matrixColSumMax A * matrixRowSumMax A * ‖x - y‖) ^ 2 := by
      rw [hnorm_smul, mul_pow]
      have hc := mul_nonneg (matrixColSumMax_nonneg A) (matrixRowSumMax_nonneg A)
      calc (2 : ℝ) ^ 2 * ‖Aᵀ.toEuclideanLin d‖ ^ 2
          ≤ 2 ^ 2 * (matrixColSumMax A * matrixRowSumMax A * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_Atd (by positivity)
        _ ≤ 2 ^ 2 * (matrixColSumMax A * matrixRowSumMax A * ‖A.toEuclideanLin (x - y)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_d hc) (by positivity)
        _ ≤ 2 ^ 2 * (matrixColSumMax A * matrixRowSumMax A *
              (matrixColSumMax A * matrixRowSumMax A * ‖x - y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_Axy hc) (by positivity)
        _ = (2 * matrixColSumMax A * matrixRowSumMax A * ‖x - y‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).1 hsq_total

/-- Descent condition `SatisfiesDescent` for `imageRestoreSmooth A b` when
`0 < 2 * matrixColSumMax A * matrixRowSumMax A` (`main.tex:1361-1365`). -/
theorem satisfiesDescent_imageRestoreSmooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (hL : 0 < 2 * matrixColSumMax A * matrixRowSumMax A) :
    SatisfiesDescent (imageRestoreSmooth A b) (2 * matrixColSumMax A * matrixRowSumMax A) :=
  SatisfiesDescent.of_hasLipschitzGrad hL
    ((analyticOnNhd_imageRestoreSmooth A b).contDiff.of_le le_top)
    (lipschitzGrad_imageRestoreSmooth A b)

/-- Convexity (`IsWeaklyConvex 0`) of `imageRestoreNonsmooth B γ` when `0 ≤ γ` (`main.tex:1357`). -/
theorem isWeaklyConvex_zero_imageRestoreNonsmooth {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    IsWeaklyConvex 0 (imageRestoreNonsmooth B γ) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      γ * ∑ i : Fin m, |B.toEuclideanLin x i|) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
        B.toEuclideanLin.toContinuousLinearMap.continuous).abs))
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      γ * ∑ i : Fin m, |B.toEuclideanLin x i|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ∑ i : Fin m, |B.toEuclideanLin (a • x + b • y) i| ≤
        a * ∑ i : Fin m, |B.toEuclideanLin x i| + b * ∑ i : Fin m, |B.toEuclideanLin y i| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc |a * B.toEuclideanLin x i + b * B.toEuclideanLin y i|
          ≤ |a * B.toEuclideanLin x i| + |b * B.toEuclideanLin y i| := abs_add_le _ _
        _ = a * |B.toEuclideanLin x i| + b * |B.toEuclideanLin y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  refine isWeaklyConvex_of_convex le_rfl ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous ?_
  convert hconv.convex_epigraph using 1
  ext ⟨x, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, imageRestoreNonsmooth_apply,
    EReal.coe_le_coe_iff]

/-- Semialgebraicity `VariationalAnalysis.IsSemialgebraicEReal` of `imageRestoreNonsmooth B γ` in
Euclidean coordinates (`main.tex:1365`). -/
theorem isSemialgebraicEReal_imageRestoreNonsmooth {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (imageRestoreNonsmooth B γ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) := by
  let absScaled : (Fin 1 → ℝ) → EReal := fun u ↦ ((γ * |u 0| : ℝ) : EReal)
  have habs_sa : VariationalAnalysis.IsSemialgebraicEReal absScaled := by
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
    have hpos : TauCeti.IsSemialgebraic {z : Fin 2 → ℝ |
        0 ≤ MvPolynomial.eval z (MvPolynomial.X 0) ∧
          MvPolynomial.eval z (MvPolynomial.C γ * MvPolynomial.X 0 - MvPolynomial.X 1) = 0} :=
      (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)
    have hneg : TauCeti.IsSemialgebraic {z : Fin 2 → ℝ |
        MvPolynomial.eval z (MvPolynomial.X 0) < 0 ∧
          MvPolynomial.eval z (-(MvPolynomial.C γ * MvPolynomial.X 0) - MvPolynomial.X 1) = 0} :=
      (TauCeti.isSemialgebraic_eval_neg _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)
    convert hpos.union hneg using 1
    ext z
    simp only [absScaled, mem_ofPred_eq, mem_union, MvPolynomial.eval_X, map_sub, map_mul,
      map_neg, MvPolynomial.eval_C, sub_eq_zero, EReal.coe_eq_coe_iff, Fin.init_def,
      show Fin.last 1 = (1 : Fin 2) from rfl, show Fin.castSucc (0 : Fin 1) = (0 : Fin 2) from rfl]
    rcases le_or_gt 0 (z 0) with h | h
    · simp only [h, true_and, not_lt.mpr h, false_and, or_false, abs_of_nonneg h]
    · simp only [not_le.mpr h, false_and, h, true_and, false_or, abs_of_neg h, mul_neg]
  have hsum_sa : ∀ s : Finset (Fin m),
      VariationalAnalysis.IsSemialgebraicEReal
        (fun v : Fin m → ℝ ↦ ((∑ i ∈ s, γ * |v i| : ℝ) : EReal)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using VariationalAnalysis.isSemialgebraicEReal_const (n := m) 0
    | insert a s ha ih =>
      have ha_sa : VariationalAnalysis.IsSemialgebraicEReal
          (fun v : Fin m → ℝ ↦ ((γ * |v a| : ℝ) : EReal)) := by
        simpa [absScaled] using
          VariationalAnalysis.isSemialgebraicEReal_preimage_coord habs_sa (fun _ : Fin 1 ↦ a)
      simpa only [Finset.sum_insert ha, EReal.coe_add] using
        VariationalAnalysis.isSemialgebraicEReal_add ha_sa ih
  have hcomp := VariationalAnalysis.isSemialgebraicEReal_comp_linearMap (hsum_sa Finset.univ)
    (B.mulVecLin : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  refine VariationalAnalysis.isSemialgebraicEReal_iff.2 ?_
  have heq : (imageRestoreNonsmooth B γ ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) =
      fun x : Fin n → ℝ ↦ ((∑ i : Fin m, γ * |(B.mulVecLin x) i| : ℝ) : EReal) := by
    ext x
    simp only [Function.comp_apply, imageRestoreNonsmooth_apply, EReal.coe_eq_coe_iff,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply]
  rw [heq]; exact VariationalAnalysis.isSemialgebraicEReal_iff.1 hcomp

/-- Weak duality between the primal proximal subproblem `\eqref{primalncv}` and the dual box
subproblem `\eqref{dual problem num}` (`main.tex:1408-1417`): for `0 < lam` and every `p`,
`y ∈ imageRestoreDualSet m γ`,
`imageRestoreDualObj B lam γ z y ≤ highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p`. -/
theorem imageRestore_weak_duality {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {lam γ : ℝ}
    (hlam : 0 < lam) (z p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ imageRestoreDualSet m γ) :
    imageRestoreDualObj B lam γ z y ≤
      VariationalAnalysis.highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p := by
  rw [imageRestoreDualObj_apply, VariationalAnalysis.charIndicator_of_mem hy, sub_zero,
    VariationalAnalysis.highOrderProxObj_apply, imageRestoreNonsmooth_apply, Real.rpow_two,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hy_bound : ∀ i : Fin m, |y i| ≤ γ := mem_imageRestoreDualSet_iff.1 hy
  have hinner_le : ⟪B.toEuclideanLin p, y⟫_ℝ ≤ γ * ∑ i : Fin m, |B.toEuclideanLin p i| := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    calc y i * B.toEuclideanLin p i
        ≤ |y i * B.toEuclideanLin p i| := le_abs_self _
      _ = |y i| * |B.toEuclideanLin p i| := abs_mul _ _
      _ ≤ γ * |B.toEuclideanLin p i| := mul_le_mul_of_nonneg_right (hy_bound i) (abs_nonneg _)
  have hadj : ⟪B.toEuclideanLin (z - p), y⟫_ℝ = ⟪z - p, Bᵀ.toEuclideanLin y⟫_ℝ := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1; rw [h1, LinearMap.adjoint_inner_right]
  have hdiff_inner : ⟪B.toEuclideanLin z, y⟫_ℝ =
      ⟪B.toEuclideanLin p, y⟫_ℝ + ⟪z - p, Bᵀ.toEuclideanLin y⟫_ℝ := by
    rw [← hadj, ← inner_add_left, ← map_add, add_sub_cancel]
  have hsq : 0 ≤ (2 * lam)⁻¹ * ‖(p - z) + lam • Bᵀ.toEuclideanLin y‖ ^ 2 := by positivity
  have hexpand : (2 * lam)⁻¹ * ‖(p - z) + lam • Bᵀ.toEuclideanLin y‖ ^ 2 =
      ‖z - p‖ ^ 2 / (2 * lam) + (lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 -
        ⟪z - p, Bᵀ.toEuclideanLin y⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, real_inner_smul_right,
      norm_sub_rev p z, show p - z = -(z - p) by module, inner_neg_left]
    field_simp [hlam.ne']; ring
  linarith

/-- Explicit duality gap identity at the FISTA primal-from-dual iterate
`p = z - lam • Bᵀ.toEuclideanLin y` (`main.tex:1414-1417`) for `y ∈ imageRestoreDualSet m γ`. -/
theorem imageRestore_dualGap_primal_eq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {lam γ : ℝ}
    (hlam : 0 < lam) (z p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ imageRestoreDualSet m γ)
    (hp : p = z - lam • Bᵀ.toEuclideanLin y) :
    VariationalAnalysis.highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p -
        imageRestoreDualObj B lam γ z y =
      ((γ * ∑ i : Fin m, |B.toEuclideanLin p i| - ⟪B.toEuclideanLin p, y⟫_ℝ : ℝ) : EReal) := by
  rw [imageRestoreDualObj_apply, VariationalAnalysis.charIndicator_of_mem hy, sub_zero,
    VariationalAnalysis.highOrderProxObj_apply, imageRestoreNonsmooth_apply, Real.rpow_two,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  have hadj : ⟪B.toEuclideanLin (Bᵀ.toEuclideanLin y), y⟫_ℝ = ‖Bᵀ.toEuclideanLin y‖ ^ 2 := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin B), ← h1,
      real_inner_self_eq_norm_sq]
  have hz_eq : z = p + lam • Bᵀ.toEuclideanLin y := by rw [hp, sub_add_cancel]
  have hnorm : ‖z - p‖ ^ 2 / (2 * lam) = (lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 := by
    rw [hz_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    field_simp [hlam.ne']
  have hinner : ⟪B.toEuclideanLin z, y⟫_ℝ =
      ⟪B.toEuclideanLin p, y⟫_ℝ + lam * ‖Bᵀ.toEuclideanLin y‖ ^ 2 := by
    rw [hz_eq, map_add, map_smul, inner_add_left, real_inner_smul_left, hadj]
  linarith

/-- Stopping criterion via duality gap (`\eqref{stop by dual gap}`, `main.tex:1414-1417`): if
`y ∈ imageRestoreDualSet m γ` and
`highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p - imageRestoreDualObj B lam γ z y ≤ ω`,
then `highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p ≤
highOrderMoreauEnv (imageRestoreNonsmooth B γ) 2 lam z + ω`. -/
theorem imageRestore_stop_by_dual_gap {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {lam γ ω : ℝ}
    (hlam : 0 < lam) (z p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ imageRestoreDualSet m γ)
    (hgap : VariationalAnalysis.highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p -
        imageRestoreDualObj B lam γ z y ≤ (ω : EReal)) :
    VariationalAnalysis.highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p ≤
      VariationalAnalysis.highOrderMoreauEnv (imageRestoreNonsmooth B γ) 2 lam z + (ω : EReal) := by
  let dualVal : ℝ := -(lam / 2) * ‖Bᵀ.toEuclideanLin y‖ ^ 2 + ⟪B.toEuclideanLin z, y⟫_ℝ
  have hdual_eq : imageRestoreDualObj B lam γ z y = (dualVal : EReal) := by
    rw [imageRestoreDualObj_apply, VariationalAnalysis.charIndicator_of_mem hy, sub_zero]
  let proxVal : ℝ := γ * ∑ i : Fin m, |B.toEuclideanLin p i| + ‖z - p‖ ^ 2 / (2 * lam)
  have hprox_eq : VariationalAnalysis.highOrderProxObj (imageRestoreNonsmooth B γ) 2 lam z p =
      (proxVal : EReal) := by
    rw [VariationalAnalysis.highOrderProxObj_apply, imageRestoreNonsmooth_apply, Real.rpow_two,
      ← EReal.coe_add]
  have hdual_le_env : (dualVal : EReal) ≤
      VariationalAnalysis.highOrderMoreauEnv (imageRestoreNonsmooth B γ) 2 lam z :=
    VariationalAnalysis.le_highOrderMoreauEnv_iff.2 fun q ↦ by
      rw [← hdual_eq]; exact imageRestore_weak_duality B hlam z q hy
  have hgap_real : proxVal - dualVal ≤ ω := by
    rwa [hprox_eq, hdual_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hgap
  have hle_sum : (proxVal : EReal) ≤ (dualVal : EReal) + (ω : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  rw [hprox_eq]; exact hle_sum.trans (add_le_add_left hdual_le_env (ω : EReal))

/-- Exact evaluation of the IPGM constants for convex `g` (`ϱ = 0`) and `λ = (2 L)⁻¹`
(`main.tex:1422-1425`): `C₁ = λ / 2`, `C₂ = 4 √(2 λ)`, `C = λ / 512`, and `𝒞 = λ / 512`. -/
theorem imageRestore_ipgmSurrogateConst_eq {L : ℝ} (hL : 0 < L) :
    let lam : ℝ := (2 * L)⁻¹
    ipgmC1 L 0 lam = lam / 2 ∧
      ipgmC2 0 lam = 4 * Real.sqrt (2 * lam) ∧
      ipgmConst L 0 lam = lam / 512 ∧
      ipgmSurrogateConst L 0 lam = lam / 512 := by
  intro lam
  have hlam : 0 < lam := inv_pos.2 (mul_pos two_pos hL)
  have hlam_L : lam * L = 1 / 2 := by dsimp only [lam]; field_simp [hL.ne']
  have hc1 : ipgmC1 L 0 lam = lam / 2 := by rw [ipgmC1_def, add_zero, hlam_L]; ring
  have hc2 : ipgmC2 0 lam = 4 * Real.sqrt (2 * lam) := by
    rw [ipgmC2_def, sub_zero, div_inv_eq_mul, mul_comm 2 lam]; ring
  have hratio : ipgmC1 L 0 lam ^ 2 / (4 * ipgmC2 0 lam ^ 2) = lam / 512 := by
    rw [hc1, hc2, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hlam.ne']; ring
  have hconst : ipgmConst L 0 lam = lam / 512 := by
    rw [ipgmConst_def, hratio, hc1, show lam / 2 / 4 = lam / 8 by ring]
    exact min_eq_left (by linarith)
  have hsur : ipgmSurrogateConst L 0 lam = lam / 512 := by
    rw [ipgmSurrogateConst_def, hconst, mul_zero, sub_zero, mul_one]
    exact min_eq_right (by linarith)
  exact ⟨hc1, hc2, hconst, hsur⟩

/-- Applicability of `Theorem 3.22` (`convergence_rate_ipgm`) and `Remark 3.23(i)`
(`remark_kl_surrogate_analytic_semialgebraic`) to the nonconvex image restoration problem
`\eqref{ncvimage}` (`Section 4`, `main.tex:1365`): when
`0 < 2 * matrixColSumMax A * matrixRowSumMax A` and `0 ≤ γ`, every `InexactPGM` run with adaptive
errors `Alg.rho k = ipgmConst L 0 Alg.lam * Alg.eps k ^ 2`, `Alg.eps 0 ≤ Alg.r 0`,
`Alg.theta ≤ Alg.mu`, infinitely many non-null steps, and a cluster point `xBar` converges
globally to a stationary point `xBar` with finite length, and the augmented surrogate satisfies the
power-law KL property at `(xBar, 0)`. -/
theorem imageRestore_ipgm_converges {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hL : 0 < 2 * matrixColSumMax A * matrixRowSumMax A)
    (Alg : InexactPGM (imageRestoreSmooth A b) (imageRestoreNonsmooth B γ)
      (2 * matrixColSumMax A * matrixRowSumMax A) 0)
    (heps_le : Alg.eps 0 ≤ Alg.r 0) (htheta_le : Alg.theta ≤ Alg.mu)
    (hrho : ∀ k : ℕ, Alg.rho k =
      ipgmConst (2 * matrixColSumMax A * matrixRowSumMax A) 0 Alg.lam * Alg.eps k ^ 2)
    (hinf : (nullIterSet Alg.x)ᶜ.Infinite) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ Optimization.clusterSet Alg.x) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingSubdiff (imageRestoreObj A b B γ) xBar ∧
      Tendsto Alg.x atTop (𝓝 xBar) ∧
      Summable (fun k : ℕ ↦ ‖Alg.x (k + 1) - Alg.x k‖) ∧
      ∃ M > (0 : ℝ), ∃ q ∈ Set.Ico (0 : ℝ) 1,
        HasDesingularizedKLAt
          (forwardBackwardSurrogate (imageRestoreSmooth A b) (imageRestoreNonsmooth B γ)
            (2 * matrixColSumMax A * matrixRowSumMax A) 0 Alg.lam)
          (xBar, 0) (klPowerFun M q) := by
  have hf_an_all := analyticOnNhd_imageRestoreSmooth A b
  have hf_c2 : ContDiff ℝ 2 (imageRestoreSmooth A b) := hf_an_all.contDiff.of_le le_top
  have hf_lip := lipschitzGrad_imageRestoreSmooth A b
  have hg_wc := isWeaklyConvex_zero_imageRestoreNonsmooth B hγ
  have hg_sa := isSemialgebraicEReal_imageRestoreNonsmooth B γ
  have hrl : (0 : ℝ) * Alg.lam < 1 := by simp
  have hkl_res := remark_kl_surrogate_analytic_semialgebraic
    (L := 2 * matrixColSumMax A * matrixRowSumMax A) (ϱ := 0) (0 : ℝ) Alg.lam_pos hrl
    (hf_an_all xBar trivial) hg_wc hg_sa
  have hconv := convergence_rate_ipgm hf_c2 hL hf_lip hg_wc Alg heps_le htheta_le hrho hinf hxBar
    hkl_res.1
  rw [imageRestoreObj_def]
  exact ⟨hconv.1, hconv.2.1, hconv.2.2, hkl_res.2⟩

private lemma klPowerFun_upgrade_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {p : E} {M : ℝ} (hM : 0 < M)
    (hkl : HasDesingularizedKLAt φ p (klPowerFun M 0)) :
    HasDesingularizedKLAt φ p (klPowerFun (2 * M) (1 / 2)) := by
  obtain ⟨hne, η, U, hU, hKL, hineq⟩ := hasDesingularizedKLAt_iff.1 hkl
  refine hasDesingularizedKLAt_iff.2 ⟨hne, min η 1, U, hU, isKLDesingularizer_klPowerFun
    (by linarith) (by norm_num) (lt_min (isKLDesingularizer_iff.1 hKL).1 zero_lt_one),
    fun x hx hbot htop hlt hη ξ hξ ↦ ?_⟩
  have h1 := hineq x hx hbot htop hlt (lt_of_lt_of_le hη (min_le_left _ _)) ξ hξ
  set t : ℝ := (φ x).toReal - (φ p).toReal
  have ht_pos : 0 < t := sub_pos.2 hlt
  have ht_lt1 : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1
    (lt_of_lt_of_le hη (by simp only [ENNReal.ofReal_one]; exact min_le_right η 1))
  have hd0 : deriv (klPowerFun M 0) t = M := by
    rw [show klPowerFun M 0 = fun s : ℝ ↦ M * s from
      funext fun s ↦ by rw [klPowerFun_apply, sub_zero, Real.rpow_one]]
    exact ((hasDerivAt_id t).const_mul M).congr_deriv (by ring) |>.deriv
  have hd_half : deriv (klPowerFun (2 * M) (1 / 2)) t = M * t ^ (-(1 / 2 : ℝ)) := by
    have h1d := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - (1 / 2 : ℝ))
      (Or.inl ht_pos.ne')).const_mul (2 * M)
    rw [show 2 * M * ((1 - (1 / 2 : ℝ)) * t ^ (1 - (1 / 2 : ℝ) - 1)) =
        M * t ^ (-(1 / 2 : ℝ)) by norm_num; ring] at h1d
    rw [klPowerFun_def]; exact h1d.deriv
  have hrpow_ge : 1 ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
    exact (one_le_inv₀ (Real.sqrt_pos.2 ht_pos)).2 (Real.sqrt_le_one.2 ht_lt1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (by rw [hd0, hd_half]; exact le_mul_of_one_le_right hM.le hrpow_ge) (norm_nonneg ξ))

/-- Convergence rate disjunction of `Theorem 3.22(ii)` (`convergence_rate_ipgm_rates`) for the
nonconvex image restoration problem `\eqref{ncvimage}` (`Section 4`, `main.tex:1365`): under the
hypotheses of `imageRestore_ipgm_converges`, the non-null subsequence `nonNullSeq Alg.x` either
converges R-linearly to `xBar` or satisfies
`‖nonNullSeq Alg.x k - xBar‖ ≤ C * k ^ (-(1 - q) / (2 * q - 1))` for some `q ∈ (1 / 2, 1)`,
`C > 0`, and all sufficiently large `k`. -/
theorem imageRestore_ipgm_converges_rates {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hL : 0 < 2 * matrixColSumMax A * matrixRowSumMax A)
    (Alg : InexactPGM (imageRestoreSmooth A b) (imageRestoreNonsmooth B γ)
      (2 * matrixColSumMax A * matrixRowSumMax A) 0)
    (heps_le : Alg.eps 0 ≤ Alg.r 0) (htheta_le : Alg.theta ≤ Alg.mu)
    (hrho : ∀ k : ℕ, Alg.rho k =
      ipgmConst (2 * matrixColSumMax A * matrixRowSumMax A) 0 Alg.lam * Alg.eps k ^ 2)
    (hinf : (nullIterSet Alg.x)ᶜ.Infinite) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ Optimization.clusterSet Alg.x) :
    Optimization.ConvergesRLinearlyTo (nonNullSeq Alg.x) xBar ∨
      ∃ q ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
        ‖nonNullSeq Alg.x k - xBar‖ ≤ C * (k : ℝ) ^ (-(1 - q) / (2 * q - 1)) := by
  have hf_c2 : ContDiff ℝ 2 (imageRestoreSmooth A b) :=
    (analyticOnNhd_imageRestoreSmooth A b).contDiff.of_le le_top
  have hf_lip := lipschitzGrad_imageRestoreSmooth A b
  have hg_wc := isWeaklyConvex_zero_imageRestoreNonsmooth B hγ
  obtain ⟨_, _, _, M, hM, q, hq, hdes⟩ :=
    imageRestore_ipgm_converges A b B hγ hL Alg heps_le htheta_le hrho hinf hxBar
  obtain ⟨M', hM', q', hq', hdes'⟩ : ∃ M' > (0 : ℝ), ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      HasDesingularizedKLAt
        (forwardBackwardSurrogate (imageRestoreSmooth A b) (imageRestoreNonsmooth B γ)
          (2 * matrixColSumMax A * matrixRowSumMax A) 0 Alg.lam)
        (xBar, 0) (klPowerFun M' q') := by
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · exact ⟨2 * M, by linarith, 1 / 2, by norm_num, klPowerFun_upgrade_zero hM hdes⟩
    · exact ⟨M, hM, q, ⟨hq_pos, hq.2⟩, hdes⟩
  have hrates := convergence_rate_ipgm_rates hf_c2 hL hf_lip hg_wc Alg heps_le htheta_le hrho
    hinf hxBar hM' hq' hdes'
  rcases le_or_gt q' (1 / 2 : ℝ) with hle | hgt
  · exact Or.inl (hrates.1 hle)
  · obtain ⟨C, hC_pos, K, hK⟩ := hrates.2 hgt
    refine Or.inr ⟨q', ⟨hgt, hq'.2⟩, C, hC_pos, K, fun k hk ↦ ?_⟩
    simpa only [neg_div] using hK k hk

end ImageRestorationTheory

end Papers.arxiv_2307_15596
