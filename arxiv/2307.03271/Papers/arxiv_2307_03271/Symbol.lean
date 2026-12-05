module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.HyperoctantMellin
public import PaperLib.Analysis.Matrix.SimultaneousSymmDiag
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Matrix and Scalar Symbols of Commuting Self-Adjoint Discrete Hausdorff Operators

This module formalizes Section 2 (lines 188–239) of A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`):

1. Hyperoctant sign maps $\varepsilon(\sigma, \tau) \in \{\pm 1\}^d$, eigenvalue sign-partition sets
   $\Omega_{\sigma\tau}$, logarithmic eigenvalue vectors $\log |a(k)|$, matrix symbols
   $\Phi(s) = (\varphi_{\sigma\tau}(s))$, scalar symbols $\varphi(s)$, and conjugate scalar symbols
   $\varphi^*(s)$.
2. Symmetry, continuity, uniform $N_2$ operator-norm bounds, and $L^\infty$ membership of
   `matrixSymbol c a`.
3. Unitary conjugation of `discreteHausdorffOp 2 c A` (for any simultaneously orthogonally
   diagonalizable family `A`) to `decomposableOp volume (matrixSymbol c a)` via
   `orthogonalPrecompEquiv` and `hyperoctantMellinFourier`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2307_03271

section SignIndexAndSymbols

/-- Unique Boolean sign vector `ε(σ, τ)` satisfying `ε(σ, τ) U_σ = U_τ`. -/
def octantSignDiff {d : ℕ} (σ τ : Octant d) : Octant d :=
  fun r ↦ (σ r == τ r)

/-- Evaluation of `octantSignDiff`. -/
@[simp]
theorem octantSignDiff_apply {d : ℕ} (σ τ : Octant d) (r : Fin d) :
    octantSignDiff σ τ r = (σ r == τ r) := by
  unfold octantSignDiff
  rfl

/-- Symmetry `ε(σ, τ) = ε(τ, σ)`. -/
theorem octantSignDiff_symm {d : ℕ} (σ τ : Octant d) :
    octantSignDiff σ τ = octantSignDiff τ σ := by
  ext r
  simp [Bool.beq_comm]

/-- Diagonal identity `ε(σ, σ) = (+1, ..., +1)`. -/
@[simp]
theorem octantSignDiff_self {d : ℕ} (σ : Octant d) :
    octantSignDiff σ σ = fun _ ↦ true := by
  ext r
  simp

/-- Diagonal coordinate sign reflection `x ↦ (octSign (ε r) * x r)_r` on `ℝ^d`. -/
noncomputable def octantFlip {d : ℕ} (ε : Octant d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun r ↦ octSign (ε r) * x r

/-- Coordinatewise formula for `octantFlip`. -/
@[simp]
theorem octantFlip_apply {d : ℕ} (ε : Octant d) (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    octantFlip ε x r = octSign (ε r) * x r := by
  unfold octantFlip
  rfl

/-- Action of `octantFlip (octantSignDiff σ τ)` maps `hyperoctant σ` onto `hyperoctant τ`. -/
theorem octantFlip_mem_hyperoctant_iff {d : ℕ} (σ τ : Octant d)
    (x : EuclideanSpace ℝ (Fin d)) :
    octantFlip (octantSignDiff σ τ) x ∈ hyperoctant τ ↔ x ∈ hyperoctant σ := by
  simp only [mem_hyperoctant_iff, octantFlip_apply, octantSignDiff_apply, octSign_beq]
  refine forall_congr' fun r ↦ ?_
  have hmul : octSign (τ r) * (octSign (σ r) * octSign (τ r) * x r) = octSign (σ r) * x r := by
    calc octSign (τ r) * (octSign (σ r) * octSign (τ r) * x r)
        = (octSign (τ r) * octSign (τ r)) * (octSign (σ r) * x r) := by ring
      _ = octSign (σ r) * x r := by rw [octSign_mul_self, one_mul]
  rw [hmul]

/-- Image identity `ε(σ, τ) U_σ = U_τ`. -/
theorem octantFlip_image_eq_hyperoctant {d : ℕ} (σ τ : Octant d) :
    octantFlip (octantSignDiff σ τ) '' hyperoctant σ = hyperoctant τ := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (octantFlip_mem_hyperoctant_iff σ τ x).mpr hx
  · refine ⟨octantFlip (octantSignDiff σ τ) y, ?_, ?_⟩
    · rw [octantSignDiff_symm]
      exact (octantFlip_mem_hyperoctant_iff τ σ y).mpr hy
    · ext r
      rw [octantFlip_apply, octantFlip_apply, ← mul_assoc, octSign_mul_self, one_mul]

/-- Uniqueness of `ε(σ, τ)`: if `octantFlip ε '' hyperoctant σ = hyperoctant τ`, then
`ε = octantSignDiff σ τ`. -/
theorem eq_octantSignDiff_of_image_eq {d : ℕ} {ε : Octant d} {σ τ : Octant d}
    (h : octantFlip ε '' hyperoctant σ = hyperoctant τ) :
    ε = octantSignDiff σ τ := by
  let x : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun r ↦ octSign (σ r)
  have hx : x ∈ hyperoctant σ := fun r ↦ by
    change 0 < octSign (σ r) * octSign (σ r)
    rw [octSign_mul_self]
    exact zero_lt_one
  have hy : octantFlip ε x ∈ hyperoctant τ := h ▸ ⟨x, hx, rfl⟩
  ext r
  have hr := hy r
  rw [octantFlip_apply] at hr
  change 0 < octSign (τ r) * (octSign (ε r) * octSign (σ r)) at hr
  rw [octantSignDiff_apply]
  cases hε : ε r <;> cases hσ : σ r <;> cases hτ : τ r <;> simp_all <;> linarith

/-- Sign vector `(decide (0 < a r))_r` of a real tuple `a : Fin d → ℝ`. -/
noncomputable def diagSign {d : ℕ} (a : Fin d → ℝ) : Octant d :=
  fun r ↦ decide (0 < a r)

/-- Evaluation of `diagSign`. -/
@[simp]
theorem diagSign_apply {d : ℕ} (a : Fin d → ℝ) (r : Fin d) :
    diagSign a r = decide (0 < a r) := by
  unfold diagSign
  rfl

/-- Partition index set `Ω_{σ,τ} = {k ∈ ℤ : sgn(a(k)) = ε(σ, τ)}`. -/
def signIndex {d : ℕ} (a : ℤ → Fin d → ℝ) (σ τ : Octant d) : Set ℤ :=
  {k : ℤ | diagSign (a k) = octantSignDiff σ τ}

/-- Membership characterization for `signIndex`. -/
@[simp]
theorem mem_signIndex_iff {d : ℕ} (a : ℤ → Fin d → ℝ) (σ τ : Octant d) (k : ℤ) :
    k ∈ signIndex a σ τ ↔ diagSign (a k) = octantSignDiff σ τ := by
  unfold signIndex
  rfl

/-- Symmetry `Ω_{σ,τ} = Ω_{τ,σ}`. -/
theorem signIndex_symm {d : ℕ} (a : ℤ → Fin d → ℝ) (σ τ : Octant d) :
    signIndex a σ τ = signIndex a τ σ := by
  ext k
  simp [octantSignDiff_symm]

/-- Logarithmic eigenvalue vector `(log |a r|)_r` in `ℝ^d`. -/
noncomputable def logAbsVec {d : ℕ} (a : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun r ↦ Real.log |a r|

/-- Coordinatewise formula for `logAbsVec`. -/
@[simp]
theorem logAbsVec_apply {d : ℕ} (a : Fin d → ℝ) (r : Fin d) :
    logAbsVec a r = Real.log |a r| := by
  unfold logAbsVec
  rfl

/-- Determinant weight `(Real.sqrt (∏ r, |a r|))⁻¹` associated with an eigenvalue tuple `a`. -/
noncomputable def symbolWeight {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  (Real.sqrt (∏ r : Fin d, |a r|))⁻¹

/-- Definitional unfolding of `symbolWeight`. -/
theorem symbolWeight_def {d : ℕ} (a : Fin d → ℝ) :
    symbolWeight a = (Real.sqrt (∏ r : Fin d, |a r|))⁻¹ := by
  unfold symbolWeight
  rfl

/-- Relating `symbolWeight a` to `|(Matrix.diagonal a).det| ^ (-(1 / (2 : ℝ≥0∞)).toReal)`. -/
theorem symbolWeight_eq_rpow_det_diagonal {d : ℕ} (a : Fin d → ℝ) :
    symbolWeight a = |(Matrix.diagonal a).det| ^ (-(1 / (2 : ℝ≥0∞)).toReal) := by
  have hpow : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by
    simp [ENNReal.toReal_inv]
  rw [symbolWeight_def, hpow, Matrix.det_diagonal, Finset.abs_prod,
    Real.rpow_neg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_eq_rpow]

/-- Scalar Fourier term `c(k) |a(k)|^{-1/2 - i s}` in the symbol series. -/
noncomputable def scalarSymbolTerm {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k : ℤ) : ℂ :=
  c k * ((symbolWeight (a k) : ℝ) : ℂ) *
    Complex.exp (-(⟪s, logAbsVec (a k)⟫_ℝ : ℂ) * Complex.I)

/-- Definitional unfolding of `scalarSymbolTerm`. -/
theorem scalarSymbolTerm_def {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    scalarSymbolTerm c a s k =
      c k * ((symbolWeight (a k) : ℝ) : ℂ) *
        Complex.exp (-(⟪s, logAbsVec (a k)⟫_ℝ : ℂ) * Complex.I) := by
  unfold scalarSymbolTerm
  rfl

/-- Product-of-powers identity
`c(k) |a(k)|^{-1/2} exp(-i ⟨s, log |a(k)|⟩) = c(k) ∏_r exp((-1/2 - i s_r) log |a_r(k)|)`
when all entries of `a k` are nonzero. -/
theorem scalarSymbolTerm_eq_prod {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ) {k : ℤ}
    (ha : ∀ r : Fin d, a k r ≠ 0) (s : EuclideanSpace ℝ (Fin d)) :
    scalarSymbolTerm c a s k =
      c k * ∏ r : Fin d,
        Complex.exp ((-(1 / 2 : ℂ) - (s r : ℂ) * Complex.I) * (Real.log |a k r| : ℂ)) := by
  rw [scalarSymbolTerm_def, symbolWeight_def, mul_assoc]
  congr 1
  have hprod_pos : 0 < ∏ r : Fin d, |a k r| :=
    Finset.prod_pos fun r _ ↦ abs_pos.mpr (ha r)
  have hwt : (Real.sqrt (∏ r : Fin d, |a k r|))⁻¹ =
      Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |a k r|) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le, Real.rpow_def_of_pos hprod_pos,
      Real.log_prod fun r _ ↦ (abs_pos.mpr (ha r)).ne']
    congr 1
    ring
  rw [hwt, Complex.ofReal_exp, ← Complex.exp_add]
  have hexp_sum : ∏ r : Fin d,
      Complex.exp ((-(1 / 2 : ℂ) - (s r : ℂ) * Complex.I) * (Real.log |a k r| : ℂ)) =
      Complex.exp (∑ r : Fin d,
        (-(1 / 2 : ℂ) - (s r : ℂ) * Complex.I) * (Real.log |a k r| : ℂ)) := by
    rw [Complex.exp_sum]
  rw [hexp_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, logAbsVec_apply]
  push_cast
  rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Matrix symbol entry `(Φ(s))_{σ,τ} = φ_{σ,τ}(s)`. -/
noncomputable def matrixSymbolEntry {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (σ τ : Octant d) (s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : ℤ, (signIndex a σ τ).indicator (scalarSymbolTerm c a s) k

/-- Definitional unfolding of `matrixSymbolEntry`. -/
theorem matrixSymbolEntry_def {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (σ τ : Octant d) (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbolEntry c a σ τ s =
      ∑' k : ℤ, (signIndex a σ τ).indicator (scalarSymbolTerm c a s) k := by
  unfold matrixSymbolEntry
  rfl

/-- Matrix-valued symbol `Φ(s) ∈ Mat_{2^d}(ℂ)`. -/
noncomputable def matrixSymbolMatrix {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : Matrix (Octant d) (Octant d) ℂ :=
  fun σ τ ↦ matrixSymbolEntry c a σ τ s

/-- Evaluation of `matrixSymbolMatrix`. -/
@[simp]
theorem matrixSymbolMatrix_apply {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (σ τ : Octant d) :
    matrixSymbolMatrix c a s σ τ = matrixSymbolEntry c a σ τ s := by
  unfold matrixSymbolMatrix
  rfl

/-- Symmetry `Φ(s)ᵀ = Φ(s)` (`φ_{σ,τ} = φ_{τ,σ}`). -/
theorem matrixSymbolMatrix_isSymm {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    (matrixSymbolMatrix c a s).IsSymm := by
  ext σ τ
  simp only [Matrix.transpose_apply, matrixSymbolMatrix_apply, matrixSymbolEntry_def,
    signIndex_symm]

/-- Operator-valued matrix symbol `Φ(s) : ℂ^{2^d} →L[ℂ] ℂ^{2^d}` on
`EuclideanSpace ℂ (Octant d)`. -/
noncomputable def matrixSymbol {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d) :=
  (Matrix.toEuclideanLin (matrixSymbolMatrix c a s)).toContinuousLinearMap

/-- Definitional unfolding of `matrixSymbol`. -/
theorem matrixSymbol_def {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c a s =
      (Matrix.toEuclideanLin (matrixSymbolMatrix c a s)).toContinuousLinearMap := by
  unfold matrixSymbol
  rfl

/-- Scalar symbol `φ(s) = ∑_{k ∈ ℤ} c(k) |det A(k)|^{-1/2} exp(-i s · log |a(k)|)`. -/
noncomputable def scalarSymbol {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : ℤ, scalarSymbolTerm c a s k

/-- Definitional unfolding of `scalarSymbol`. -/
theorem scalarSymbol_def {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    scalarSymbol c a s = ∑' k : ℤ, scalarSymbolTerm c a s k := by
  unfold scalarSymbol
  rfl

/-- Conjugate scalar symbol `φ*(s) = ∑_{k ∈ ℤ} c(k) sgn(a(k)) |a(k)|^{-d/2} e^{-i log|a(k)| ∑ s_j}`
for scalar-dilation discrete Hausdorff operators `A(k) = a(k) I_d`. -/
noncomputable def conjScalarSymbol {d : ℕ} (c : ℤ → ℂ) (a : ℤ → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : ℤ,
    ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c (fun j _ ↦ a j) s k

/-- Definitional unfolding of `conjScalarSymbol`. -/
theorem conjScalarSymbol_def {d : ℕ} (c : ℤ → ℂ) (a : ℤ → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    conjScalarSymbol c a s =
      ∑' k : ℤ,
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c (fun j _ ↦ a j) s k := by
  unfold conjScalarSymbol
  rfl

end SignIndexAndSymbols

section ContinuityAndBounds

private def octantPermEquiv {d : ℕ} (sgn : Octant d) : Octant d ≃ Octant d where
  toFun τ := fun r ↦ (τ r == sgn r)
  invFun σ := fun r ↦ (σ r == sgn r)
  left_inv τ := by
    ext r
    dsimp
    cases τ r <;> cases sgn r <;> rfl
  right_inv σ := by
    ext r
    dsimp
    cases σ r <;> cases sgn r <;> rfl

/-- Unitary hyperoctant permutation operator `(P_sgn w)_τ = w(τ == sgn)` on `ℂ^{2^d}`. -/
noncomputable def octantPermIsometry {d : ℕ} (sgn : Octant d) :
    EuclideanSpace ℂ (Octant d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Octant d) where
  toFun w := (EuclideanSpace.equiv (Octant d) ℂ).symm fun τ ↦ w (octantPermEquiv sgn τ)
  invFun w := (EuclideanSpace.equiv (Octant d) ℂ).symm fun τ ↦ w (octantPermEquiv sgn τ)
  left_inv w := by
    ext τ
    exact congrArg w.ofLp ((octantPermEquiv sgn).left_inv τ)
  right_inv w := by
    ext τ
    exact congrArg w.ofLp ((octantPermEquiv sgn).right_inv τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' w := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (octantPermEquiv sgn) _ _ fun _ ↦ rfl

/-- Bounded linear operator version of `octantPermIsometry`. -/
noncomputable def octantPermCLM {d : ℕ} (sgn : Octant d) :
    EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d) :=
  (octantPermIsometry sgn).toLinearIsometry.toContinuousLinearMap

/-- Coordinatewise action of `octantPermCLM`. -/
@[simp]
theorem octantPermCLM_apply {d : ℕ} (sgn : Octant d) (w : EuclideanSpace ℂ (Octant d))
    (τ : Octant d) :
    octantPermCLM sgn w τ = w fun r ↦ (τ r == sgn r) := by
  unfold octantPermCLM octantPermIsometry octantPermEquiv
  rfl

/-- Norm bound `‖octantPermCLM sgn‖ ≤ 1`. -/
theorem norm_octantPermCLM_le {d : ℕ} (sgn : Octant d) :
    ‖octantPermCLM sgn‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]
    exact ((octantPermIsometry sgn).norm_map w).le

/-- Exact operator norm `‖octantPermCLM sgn‖ = 1` (since `Octant d` is nonempty). -/
@[simp]
theorem norm_octantPermCLM {d : ℕ} (sgn : Octant d) :
    ‖octantPermCLM sgn‖ = 1 := by
  refine le_antisymm (norm_octantPermCLM_le sgn) ?_
  let v : EuclideanSpace ℂ (Octant d) :=
    (EuclideanSpace.equiv (Octant d) ℂ).symm fun _ ↦ (1 : ℂ)
  have hnorm : 0 < ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_pos.mpr (Finset.sum_pos (fun _ _ ↦ by simp [v]) ⟨fun _ ↦ false, by simp⟩)
  have hmap : ‖octantPermCLM sgn v‖ = ‖v‖ := (octantPermIsometry sgn).norm_map v
  exact le_of_mul_le_mul_right (by simpa [hmap] using (octantPermCLM sgn).le_opNorm v) hnorm

/-- `octantPermCLM (fun _ ↦ true) = 1`. -/
@[simp]
theorem octantPermCLM_true {d : ℕ} :
    octantPermCLM (fun _ : Fin d ↦ true) = 1 := by
  ext w τ
  change w.ofLp (fun r ↦ τ r == true) = w.ofLp τ
  refine congrArg w.ofLp (funext fun r ↦ ?_)
  cases τ r <;> rfl

/-- Involution property `octantPermCLM sgn * octantPermCLM sgn = 1`. -/
@[simp]
theorem octantPermCLM_mul_self {d : ℕ} (sgn : Octant d) :
    octantPermCLM sgn * octantPermCLM sgn = 1 := by
  ext w τ
  change octantPermCLM sgn (octantPermCLM sgn w) τ = w τ
  rw [octantPermCLM_apply, octantPermCLM_apply]
  refine congrArg w.ofLp (funext fun r ↦ ?_)
  cases τ r <;> cases sgn r <;> rfl

/-- Norm bound `‖scalarSymbolTerm c a s k‖ ≤ ‖c k‖ * symbolWeight (a k)`. -/
theorem norm_scalarSymbolTerm_le {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    ‖scalarSymbolTerm c a s k‖ ≤ ‖c k‖ * symbolWeight (a k) := by
  rw [scalarSymbolTerm_def, norm_mul, norm_mul, Complex.norm_real, symbolWeight_def,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Summability of `scalarSymbolTerm` norms under `HasFiniteHausdorffNorm 2 c (diagonal ∘ a)`. -/
theorem summable_norm_scalarSymbolTerm {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (s : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : ℤ ↦ ‖scalarSymbolTerm c a s k‖ := by
  have hwt : Summable fun k : ℤ ↦ ‖c k‖ * symbolWeight (a k) := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by rw [symbolWeight_eq_rpow_det_diagonal]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_scalarSymbolTerm_le c a s) hwt

/-- Summability of the series defining `matrixSymbolEntry` under `N_2 < ∞`. -/
theorem summable_matrixSymbolEntry_term {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (σ τ : Octant d) (s : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : ℤ ↦ (signIndex a σ τ).indicator (scalarSymbolTerm c a s) k := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_norm_scalarSymbolTerm hc s)).of_norm
  by_cases hk : k ∈ signIndex a σ τ <;> simp [hk]

/-- Operator-norm summability of `scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))`. -/
theorem summable_norm_matrixSymbol_term {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (s : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : ℤ ↦ ‖scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_norm_scalarSymbolTerm hc s)
  rw [norm_smul, norm_octantPermCLM, mul_one]

/-- Norm-convergent series decomposition of `matrixSymbol c a s` into signed permutations. -/
theorem matrixSymbol_eq_tsum {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c a s =
      ∑' k : ℤ, scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k)) := by
  ext w σ
  have hs_op : Summable fun k : ℤ ↦ scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k)) :=
    (summable_norm_matrixSymbol_term hc s).of_norm
  let evσ : (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) σ).comp
      ((EuclideanSpace.equiv (Octant d) ℂ :
        EuclideanSpace ℂ (Octant d) →L[ℂ] (Octant d → ℂ)).comp
        (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Octant d)) w))
  have h_eval : (∑' k : ℤ, scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) w σ =
      ∑' k : ℤ, scalarSymbolTerm c a s k * w (fun r ↦ (σ r == diagSign (a k) r)) := by
    have hev := ((hs_op.hasSum.map evσ evσ.continuous).tsum_eq).symm
    change evσ (∑' k : ℤ, scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) = _
    rw [hev]
    refine tsum_congr fun k ↦ ?_
    simp [evσ]
  rw [h_eval, matrixSymbol_def]
  change (∑ τ : Octant d, matrixSymbolMatrix c a s σ τ * w τ) = _
  have hterm : ∀ k : ℤ, scalarSymbolTerm c a s k * w (fun r ↦ (σ r == diagSign (a k) r)) =
      ∑ τ : Octant d, (signIndex a σ τ).indicator (scalarSymbolTerm c a s) k * w τ := by
    intro k
    let τ₀ : Octant d := fun r ↦ (σ r == diagSign (a k) r)
    have hiff : ∀ τ : Octant d, k ∈ signIndex a σ τ ↔ τ = τ₀ := fun τ ↦ by
      rw [mem_signIndex_iff]
      constructor
      · intro h
        funext r
        have hr := congrFun h r
        rw [diagSign_apply, octantSignDiff_apply] at hr
        dsimp only [τ₀]
        rw [diagSign_apply]
        cases hσ : σ r <;> cases hτ : τ r <;> cases hd : decide (0 < a k r) <;>
          simp_all
      · rintro rfl
        funext r
        rw [diagSign_apply, octantSignDiff_apply]
        dsimp only [τ₀]
        rw [diagSign_apply]
        cases hσ : σ r <;> cases hd : decide (0 < a k r) <;> rfl
    rw [Finset.sum_eq_single τ₀]
    · rw [Set.indicator_of_mem ((hiff τ₀).mpr rfl)]
    · intro τ _ hne
      rw [Set.indicator_of_notMem (mt (hiff τ).mp hne), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ τ₀) hmem
  rw [tsum_congr hterm]
  have hs_τ : ∀ τ : Octant d, Summable fun k : ℤ ↦
      (signIndex a σ τ).indicator (scalarSymbolTerm c a s) k * w τ := fun τ ↦
    (summable_matrixSymbolEntry_term hc σ τ s).mul_right (w τ)
  rw [(hasSum_sum fun τ _ ↦ (hs_τ τ).hasSum).tsum_eq]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [matrixSymbolMatrix_apply, matrixSymbolEntry_def, tsum_mul_right]

/-- Uniform operator-norm bound `‖matrixSymbol c a s‖ ≤ N_2(c, diag ∘ a)`. -/
theorem norm_matrixSymbol_le {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖matrixSymbol c a s‖ ≤ hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
  rw [matrixSymbol_eq_tsum hc s, hausdorffNorm_two]
  refine (norm_tsum_le_tsum_norm (summable_norm_matrixSymbol_term hc s)).trans ?_
  have hs_diag : Summable fun k : ℤ ↦ ‖c k‖ * (Real.sqrt |(Matrix.diagonal (a k)).det|)⁻¹ := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by
      rw [← symbolWeight_eq_rpow_det_diagonal, symbolWeight_def, Matrix.det_diagonal,
        Finset.abs_prod]
  refine (summable_norm_matrixSymbol_term hc s).tsum_le_tsum (fun k ↦ ?_) hs_diag
  rw [norm_smul, norm_octantPermCLM, mul_one, Matrix.det_diagonal, Finset.abs_prod,
    ← symbolWeight_def]
  exact norm_scalarSymbolTerm_le c a s k

/-- Continuity of `s ↦ matrixSymbol c a s` on `ℝ^d` under `N_2 < ∞`. -/
theorem continuous_matrixSymbol {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) :
    Continuous (matrixSymbol c a) := by
  have heq : matrixSymbol c a =
      fun s ↦ ∑' k : ℤ, scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k)) :=
    funext (matrixSymbol_eq_tsum hc)
  rw [heq]
  have hu : Summable fun k : ℤ ↦ ‖c k‖ * symbolWeight (a k) := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by rw [symbolWeight_eq_rpow_det_diagonal]
  refine continuous_tsum (fun k ↦ ?_) hu fun k s ↦ ?_
  · have hc_s : Continuous fun s : EuclideanSpace ℝ (Fin d) ↦ scalarSymbolTerm c a s k := by
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      exact ((Complex.continuous_ofReal.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).neg).mul continuous_const
    exact hc_s.smul continuous_const
  · rw [norm_smul, norm_octantPermCLM, mul_one]
    exact norm_scalarSymbolTerm_le c a s k

/-- `matrixSymbol c a` belongs to `L^∞(ℝ^d; B(ℂ^{2^d}))` under `N_2 < ∞`. -/
theorem memLp_top_matrixSymbol {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) :
    MemLp (matrixSymbol c a) ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [MemLp, eLpNorm_exponent_top (continuous_matrixSymbol hc).aestronglyMeasurable]
  exact (eLpNormEssSup_le_of_ae_bound
    (.of_forall fun s ↦ norm_matrixSymbol_le hc s)).trans_lt ENNReal.ofReal_lt_top

/-- Continuity of `scalarSymbol c a` on `ℝ^d` under `N_2 < ∞`. -/
theorem continuous_scalarSymbol {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) :
    Continuous (scalarSymbol c a) := by
  have heq : scalarSymbol c a = fun s ↦ ∑' k : ℤ, scalarSymbolTerm c a s k :=
    funext (scalarSymbol_def c a)
  rw [heq]
  have hu : Summable fun k : ℤ ↦ ‖c k‖ * symbolWeight (a k) := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by rw [symbolWeight_eq_rpow_det_diagonal]
  refine continuous_tsum (fun k ↦ ?_) hu fun k s ↦ norm_scalarSymbolTerm_le c a s k
  exact continuous_const.mul (Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const))).neg).mul continuous_const))

/-- Uniform bound `‖scalarSymbol c a s‖ ≤ N_2(c, diag ∘ a)`. -/
theorem norm_scalarSymbol_le {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖scalarSymbol c a s‖ ≤ hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
  rw [scalarSymbol_def, hausdorffNorm_two]
  have hs := summable_norm_scalarSymbolTerm hc s
  have hs_diag : Summable fun k : ℤ ↦ ‖c k‖ * (Real.sqrt |(Matrix.diagonal (a k)).det|)⁻¹ := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by
      rw [← symbolWeight_eq_rpow_det_diagonal, symbolWeight_def, Matrix.det_diagonal,
        Finset.abs_prod]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k ↦ ?_) hs_diag)
  rw [Matrix.det_diagonal, Finset.abs_prod, ← symbolWeight_def]
  exact norm_scalarSymbolTerm_le c a s k

/-- Continuity of `conjScalarSymbol c a` on `ℝ^d` under `N_2 < ∞`. -/
theorem continuous_conjScalarSymbol {d : ℕ} {c : ℤ → ℂ} {a : ℤ → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal fun _ : Fin d ↦ a k)) :
    Continuous (conjScalarSymbol (d := d) c a) := by
  have heq : conjScalarSymbol (d := d) c a =
      fun s ↦ ∑' k : ℤ,
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c (fun j _ ↦ a j) s k :=
    funext (conjScalarSymbol_def c a)
  rw [heq]
  have hu : Summable fun k : ℤ ↦ ‖c k‖ * symbolWeight (fun _ : Fin d ↦ a k) := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by rw [symbolWeight_eq_rpow_det_diagonal]
  refine continuous_tsum (fun k ↦ ?_) hu fun k s ↦ ?_
  · exact continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).neg).mul continuous_const)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_octSign, one_mul]
    exact norm_scalarSymbolTerm_le c (fun j _ ↦ a j) s k

/-- Uniform bound `‖conjScalarSymbol c a s‖ ≤ N_2(c, diag ∘ a)`. -/
theorem norm_conjScalarSymbol_le {d : ℕ} {c : ℤ → ℂ} {a : ℤ → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal fun _ : Fin d ↦ a k))
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖conjScalarSymbol c a s‖ ≤
      hausdorffNorm 2 c (fun k ↦ Matrix.diagonal fun _ : Fin d ↦ a k) := by
  rw [conjScalarSymbol_def, hausdorffNorm_two]
  have hs_n : Summable fun k : ℤ ↦
      ‖((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c (fun j _ ↦ a j) s k‖ := by
    refine (summable_norm_scalarSymbolTerm hc s).congr fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_octSign, one_mul]
  have hs_diag : Summable fun k : ℤ ↦
      ‖c k‖ * (Real.sqrt |(Matrix.diagonal fun _ : Fin d ↦ a k).det|)⁻¹ := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by
      rw [← symbolWeight_eq_rpow_det_diagonal, symbolWeight_def, Matrix.det_diagonal,
        Finset.abs_prod]
  refine (norm_tsum_le_tsum_norm hs_n).trans (hs_n.tsum_le_tsum (fun k ↦ ?_) hs_diag)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_octSign, one_mul, Matrix.det_diagonal,
    Finset.abs_prod, ← symbolWeight_def]
  exact norm_scalarSymbolTerm_le c (fun j _ ↦ a j) s k

/-- Positive-definite specialization: `matrixSymbol c a s = scalarSymbol c a s • 1` when all
`a k r > 0`. -/
theorem matrixSymbol_posDef {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (ha_pos : ∀ (k : ℤ) (r : Fin d), 0 < a k r) (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c a s = scalarSymbol c a s • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] _) := by
  rw [matrixSymbol_eq_tsum hc s, scalarSymbol_def]
  have hdiag : ∀ k : ℤ, diagSign (a k) = fun _ ↦ true := fun k ↦ by
    ext r
    simp [ha_pos k r]
  have heq : (fun k : ℤ ↦ scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) =
      fun k ↦ scalarSymbolTerm c a s k • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] _) := by
    ext1 k
    rw [hdiag k, octantPermCLM_true]
  rw [heq]
  have hs : Summable fun k : ℤ ↦ scalarSymbolTerm c a s k :=
    (summable_norm_scalarSymbolTerm hc s).of_norm
  let sm : ℂ →L[ℂ] (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip 1
  simpa [sm] using (hs.hasSum.map sm sm.continuous).tsum_eq

/-- Negative-definite specialization: `matrixSymbol c a s = scalarSymbol c a s • J_oct` when all
`a k r < 0`. -/
theorem matrixSymbol_negDef {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (ha_neg : ∀ (k : ℤ) (r : Fin d), a k r < 0) (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c a s =
      scalarSymbol c a s • octantPermCLM (fun _ : Fin d ↦ false) := by
  rw [matrixSymbol_eq_tsum hc s, scalarSymbol_def]
  have hdiag : ∀ k : ℤ, diagSign (a k) = fun _ ↦ false := fun k ↦ by
    ext r
    simp [not_lt.mpr (ha_neg k r).le]
  have heq : (fun k : ℤ ↦ scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) =
      fun k ↦ scalarSymbolTerm c a s k • octantPermCLM (fun _ : Fin d ↦ false) := by
    ext1 k
    rw [hdiag k]
  rw [heq]
  have hs : Summable fun k : ℤ ↦ scalarSymbolTerm c a s k :=
    (summable_norm_scalarSymbolTerm hc s).of_norm
  let sm : ℂ →L[ℂ] (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip (octantPermCLM (fun _ : Fin d ↦ false))
  simpa [sm] using (hs.hasSum.map sm sm.continuous).tsum_eq

/-- Block decomposition `Φ(s) = ((φ(s) + φ*(s))/2) • 1 + ((φ(s) - φ*(s))/2) • J_oct` for
scalar-dilation families `A(k) = a(k) I_d`. -/
theorem matrixSymbol_scalarDilation {d : ℕ} {c : ℤ → ℂ} {a : ℤ → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal fun _ : Fin d ↦ a k))
    (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c (fun k _ ↦ a k) s =
      ((2 : ℂ)⁻¹ * (scalarSymbol c (fun k _ ↦ a k) s + conjScalarSymbol c a s)) •
          (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] _) +
        ((2 : ℂ)⁻¹ * (scalarSymbol c (fun k _ ↦ a k) s - conjScalarSymbol c a s)) •
          octantPermCLM (fun _ : Fin d ↦ false) := by
  let a' : ℤ → Fin d → ℝ := fun k _ ↦ a k
  have hs1 : Summable fun k : ℤ ↦ scalarSymbolTerm c a' s k :=
    (summable_norm_scalarSymbolTerm hc s).of_norm
  have hs2 : Summable fun k : ℤ ↦
      ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k := by
    refine Summable.of_norm ((summable_norm_scalarSymbolTerm hc s).congr fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_octSign, one_mul]
  rw [matrixSymbol_eq_tsum hc s, scalarSymbol_def, conjScalarSymbol_def,
    ← hs1.tsum_add hs2, ← hs1.tsum_sub hs2]
  let sm1 : ℂ →L[ℂ] (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip 1
  let sm2 : ℂ →L[ℂ] (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip (octantPermCLM (fun _ : Fin d ↦ false))
  have hs_add : Summable fun k : ℤ ↦
      (2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k +
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k) :=
    (hs1.add hs2).mul_left _
  have hs_sub : Summable fun k : ℤ ↦
      (2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k -
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k) :=
    (hs1.sub hs2).mul_left _
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hsm1 : (∑' k : ℤ, (2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k +
      ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
      (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) =
      ∑' k : ℤ, ((2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k +
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
        (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) := by
    simpa [sm1] using ((hs_add.hasSum.map sm1 sm1.continuous).tsum_eq).symm
  have hsm2 : (∑' k : ℤ, (2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k -
      ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
      octantPermCLM (fun _ : Fin d ↦ false) =
      ∑' k : ℤ, ((2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k -
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
        octantPermCLM (fun _ : Fin d ↦ false) := by
    simpa [sm2] using ((hs_sub.hasSum.map sm2 sm2.continuous).tsum_eq).symm
  rw [hsm1, hsm2]
  have hs_tot1 : Summable fun k : ℤ ↦
      ((2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k +
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
        (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    hs_add.smul_const _
  have hs_tot2 : Summable fun k : ℤ ↦
      ((2 : ℂ)⁻¹ * (scalarSymbolTerm c a' s k -
        ((octSign (decide (0 < a k)) : ℝ) : ℂ) * scalarSymbolTerm c a' s k)) •
        octantPermCLM (fun _ : Fin d ↦ false) :=
    hs_sub.smul_const _
  rw [← hs_tot1.tsum_add hs_tot2]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 0 < a k
  · have hd : diagSign (a' k) = fun _ ↦ true := by
      ext r; simp [a', hk]
    change scalarSymbolTerm c a' s k • octantPermCLM (diagSign (a' k)) = _
    rw [hd, octantPermCLM_true, decide_eq_true hk, octSign_true]
    simp only [Complex.ofReal_one, one_mul, sub_self, mul_zero, zero_smul, add_zero]
    congr 1
    ring
  · have hd : diagSign (a' k) = fun _ ↦ false := by
      ext r; simp [a', hk]
    change scalarSymbolTerm c a' s k • octantPermCLM (diagSign (a' k)) = _
    rw [hd, decide_eq_false hk, octSign_false]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, add_neg_cancel, mul_zero,
      zero_smul, zero_add, sub_neg_eq_add]
    congr 1
    ring

end ContinuityAndBounds

section UnitaryEquivalence

private lemma abs_det_eq_one_of_mem_orthogonalGroup {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    |Q.det| = 1 := by
  have hmul : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hdet_sq : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Q.det * Qᵀ.det := by rw [sq, Matrix.det_transpose]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = 1 := by rw [hmul, Matrix.det_one]
  rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]

/-- Unitary precomposition equivalence `U_Q f(x) = f(Q x)` for an orthogonal matrix `Q`. -/
noncomputable def orthogonalPrecompEquiv {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := matrixPrecomp 2 Q (by
    intro h0
    have := abs_det_eq_one_of_mem_orthogonalGroup hQ
    simp [h0] at this)
  invFun := matrixPrecomp 2 Qᵀ (by
    intro h0
    have := abs_det_eq_one_of_mem_orthogonalGroup hQ
    rw [Matrix.det_transpose] at h0
    simp [h0] at this)
  left_inv f := by
    have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
      have := abs_det_eq_one_of_mem_orthogonalGroup hQ
      simp [h0] at this
    have hdetQt : Qᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    change (matrixPrecomp 2 Qᵀ hdetQt).comp (matrixPrecomp 2 Q hdetQ) f = f
    rw [← matrixPrecomp_mul 2 hdetQt hdetQ]
    have h1 : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    simp only [h1, matrixPrecomp_one]
    rfl
  right_inv f := by
    have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
      have := abs_det_eq_one_of_mem_orthogonalGroup hQ
      simp [h0] at this
    have hdetQt : Qᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    change (matrixPrecomp 2 Q hdetQ).comp (matrixPrecomp 2 Qᵀ hdetQt) f = f
    rw [← matrixPrecomp_mul 2 hdetQ hdetQt]
    have h2 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    simp only [h2, matrixPrecomp_one]
    rfl
  map_add' f g := map_add _ f g
  map_smul' c f := map_smul _ c f
  norm_map' f := by
    have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
      have := abs_det_eq_one_of_mem_orthogonalGroup hQ
      simp [h0] at this
    have hdetQt : Qᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have h1 : ‖matrixPrecomp 2 Q hdetQ f‖ ≤ ‖f‖ := by
      have hn := norm_matrixPrecomp_le 2 Q hdetQ
      rw [abs_det_eq_one_of_mem_orthogonalGroup hQ, Real.one_rpow] at hn
      exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    have h2 : ‖f‖ ≤ ‖matrixPrecomp 2 Q hdetQ f‖ := by
      have hback : matrixPrecomp 2 Qᵀ hdetQt (matrixPrecomp 2 Q hdetQ f) = f := by
        change (matrixPrecomp 2 Qᵀ hdetQt).comp (matrixPrecomp 2 Q hdetQ) f = f
        rw [← matrixPrecomp_mul 2 hdetQt hdetQ]
        simp only [(Matrix.mem_orthogonalGroup_iff _ _).mp hQ, matrixPrecomp_one]
        rfl
      have hn := norm_matrixPrecomp_le 2 Qᵀ hdetQt
      rw [Matrix.det_transpose, abs_det_eq_one_of_mem_orthogonalGroup hQ, Real.one_rpow] at hn
      calc ‖f‖ = ‖matrixPrecomp 2 Qᵀ hdetQt (matrixPrecomp 2 Q hdetQ f)‖ := by rw [hback]
        _ ≤ ‖matrixPrecomp 2 Qᵀ hdetQt‖ * ‖matrixPrecomp 2 Q hdetQ f‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖matrixPrecomp 2 Q hdetQ f‖ :=
            mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ = ‖matrixPrecomp 2 Q hdetQ f‖ := one_mul _
    exact le_antisymm h1 h2

/-- Conjugation by `orthogonalPrecompEquiv` turns `A(k)` into `Qᵀ * A(k) * Q`. -/
theorem orthogonalPrecompEquiv_conj_matrixPrecomp {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    (orthogonalPrecompEquiv Q hQ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        matrixPrecomp 2 M hM ∘L
        (orthogonalPrecompEquiv Q hQ).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      matrixPrecomp 2 (Qᵀ * M * Q) (by
        have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
          have := abs_det_eq_one_of_mem_orthogonalGroup hQ
          simp [h0] at this
        simp [Matrix.det_mul, Matrix.det_transpose, hM, hdetQ]) := by
  have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
    have := abs_det_eq_one_of_mem_orthogonalGroup hQ
    simp [h0] at this
  have hdetQt : Qᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  change (matrixPrecomp 2 Q hdetQ).comp
      ((matrixPrecomp 2 M hM).comp (matrixPrecomp 2 Qᵀ hdetQt)) = _
  rw [← matrixPrecomp_mul 2 hM hdetQt, ← matrixPrecomp_mul 2 hdetQ]

private lemma toEuclideanLin_diagonal_expOctant {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ r : Fin d, v r ≠ 0) (τ : Octant d) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (Matrix.diagonal v) (expOctant τ u) =
      expOctant (fun r ↦ (τ r == diagSign v r)) (u - logAbsVec v) := by
  ext r
  change (Matrix.diagonal v *ᵥ (⇑(expOctant τ u))) r = _
  rw [Matrix.mulVec_diagonal, expOctant_apply, expOctant_apply, PiLp.sub_apply, logAbsVec_apply]
  have hlog : Real.exp (-(u r - Real.log |v r|)) = |v r| * Real.exp (-u r) := by
    rw [show -(u r - Real.log |v r|) = Real.log |v r| + -u r by ring, Real.exp_add,
      Real.exp_log (abs_pos.mpr (hv r))]
  rw [hlog, diagSign_apply, octSign_beq]
  by_cases hpos : 0 < v r
  · rw [decide_eq_true hpos, octSign_true, mul_one, abs_of_pos hpos]
    ring
  · have hneg : v r < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hv r)
    rw [decide_eq_false hpos, octSign_false, abs_of_neg hneg]
    ring

private lemma hyperoctantMellinEquiv_comp_diagPrecomp {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ r : Fin d, v r ≠ 0) :
    (hyperoctantMellinEquiv d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        matrixPrecomp 2 (Matrix.diagonal v) (by
          rw [Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hv r) ∘L
        (hyperoctantMellinEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      ((symbolWeight v : ℝ) : ℂ) •
        (translateLp (logAbsVec v)).comp (constFiberOp (octantPermCLM (diagSign v))) := by
  let hD : (Matrix.diagonal v).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hv r
  ext1 G
  apply (hyperoctantMellinEquiv d).symm.injective
  have h_eq : hyperoctantMellinEquiv d
      (matrixPrecomp 2 (Matrix.diagonal v) hD ((hyperoctantMellinEquiv d).symm G)) =
      (((symbolWeight v : ℝ) : ℂ) •
        (translateLp (logAbsVec v)).comp (constFiberOp (octantPermCLM (diagSign v)))) G := by
    refine Lp.ext ?_
    let f := (hyperoctantMellinEquiv d).symm G
    have hL_ae : ∀ τ : Octant d, ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume,
        ((hyperoctantMellinEquiv d (matrixPrecomp 2 (Matrix.diagonal v) hD f)) u).ofLp τ =
          ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, u r) : ℝ) : ℂ) *
            f (Matrix.toEuclideanLin (Matrix.diagonal v) (expOctant τ u)) := by
      intro τ
      have hae1 := coeFn_hyperoctantMellinEquiv_apply_ae
        (matrixPrecomp 2 (Matrix.diagonal v) hD f) τ
      have hae2 := (quasiMeasurePreserving_expOctant τ).ae_eq_comp
        (coeFn_matrixPrecomp 2 (Matrix.diagonal v) hD f)
      filter_upwards [hae1, hae2] with u hu1 hu2
      rw [hu1]
      dsimp only [Function.comp_apply] at hu2
      rw [hu2]
    have hG_ae : ∀ σ : Octant d, ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume,
        ((hyperoctantMellinEquiv d f) (u - logAbsVec v)).ofLp σ =
          ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, (u - logAbsVec v) r) : ℝ) : ℂ) *
            f (expOctant σ (u - logAbsVec v)) := by
      intro σ
      have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (logAbsVec v)
      exact hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_hyperoctantMellinEquiv_apply_ae f σ)
    have hR_ae :
        (⇑((((symbolWeight v : ℝ) : ℂ) •
          (translateLp (logAbsVec v)).comp (constFiberOp (octantPermCLM (diagSign v)))) G) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)) =ᵐ[volume]
          fun u ↦ ((symbolWeight v : ℝ) : ℂ) •
            octantPermCLM (diagSign v) (G (u - logAbsVec v)) := by
      have h1 := Lp.coeFn_smul ((symbolWeight v : ℝ) : ℂ)
        (translateLp (logAbsVec v) (constFiberOp (octantPermCLM (diagSign v)) G))
      have h2 := coeFn_translateLp (logAbsVec v) (constFiberOp (octantPermCLM (diagSign v)) G)
      have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (logAbsVec v)
      have h3 := hmp.quasiMeasurePreserving.ae_eq_comp
        (constFiberOp_apply_ae (μ := volume) (octantPermCLM (diagSign v)) G)
      filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
      change (((symbolWeight v : ℝ) : ℂ) •
        translateLp (logAbsVec v) (constFiberOp (octantPermCLM (diagSign v)) G) :
          _ → EuclideanSpace ℂ (Octant d)) u = _
      rw [hu1, Pi.smul_apply, hu2]
      dsimp only [Function.comp_apply] at hu3
      rw [hu3]
    have hL_all : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, ∀ τ : Octant d,
        ((hyperoctantMellinEquiv d (matrixPrecomp 2 (Matrix.diagonal v) hD f)) u).ofLp τ =
          ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, u r) : ℝ) : ℂ) *
            f (Matrix.toEuclideanLin (Matrix.diagonal v) (expOctant τ u)) :=
      ae_all_iff.mpr hL_ae
    have hG_all : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, ∀ σ : Octant d,
        ((hyperoctantMellinEquiv d f) (u - logAbsVec v)).ofLp σ =
          ((Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, (u - logAbsVec v) r) : ℝ) : ℂ) *
            f (expOctant σ (u - logAbsVec v)) :=
      ae_all_iff.mpr hG_ae
    have hf_G : hyperoctantMellinEquiv d f = G := (hyperoctantMellinEquiv d).apply_symm_apply G
    have hG_sub : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume,
        (hyperoctantMellinEquiv d f) (u - logAbsVec v) = G (u - logAbsVec v) := by
      have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (logAbsVec v)
      have hev : (⇑(hyperoctantMellinEquiv d f) : _ → EuclideanSpace ℂ (Octant d)) =ᵐ[volume]
          ⇑G := by
        rw [hf_G]
      exact hmp.quasiMeasurePreserving.ae_eq_comp hev
    filter_upwards [hL_all, hG_all, hR_ae, hG_sub] with u huL huG huR huGf
    rw [huR]
    ext τ
    rw [huL τ, toEuclideanLin_diagonal_expOctant v hv τ u]
    have hprod_pos : 0 < ∏ r : Fin d, |v r| :=
      Finset.prod_pos fun r _ ↦ abs_pos.mpr (hv r)
    have hwt : symbolWeight v = Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, Real.log |v r|) := by
      rw [symbolWeight_def, Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le,
        Real.rpow_def_of_pos hprod_pos, Real.log_prod fun r _ ↦ (abs_pos.mpr (hv r)).ne']
      congr 1
      ring
    have hmel : Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, u r) =
        symbolWeight v * Real.exp (-(1 / 2 : ℝ) * ∑ r : Fin d, (u - logAbsVec v) r) := by
      rw [hwt, ← Real.exp_add]
      congr 1
      simp only [PiLp.sub_apply, logAbsVec_apply, Finset.sum_sub_distrib]
      ring
    change _ = ((((symbolWeight v : ℝ) : ℂ) •
      octantPermCLM (diagSign v) (G (u - logAbsVec v))).ofLp τ)
    rw [PiLp.smul_apply, octantPermCLM_apply, ← huGf]
    have hG_eval := huG (fun r ↦ (τ r == diagSign v r))
    rw [hG_eval, hmel, Complex.ofReal_mul, smul_eq_mul, mul_assoc]
  exact congrArg (hyperoctantMellinEquiv d).symm h_eq

private lemma hyperoctantMellinFourier_comp_diagPrecomp {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ r : Fin d, v r ≠ 0) :
    (hyperoctantMellinFourier d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        matrixPrecomp 2 (Matrix.diagonal v) (by
          rw [Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hv r) ∘L
        (hyperoctantMellinFourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      decomposableOp volume (fun s : EuclideanSpace ℝ (Fin d) ↦
          (((symbolWeight v : ℝ) : ℂ) *
            Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I)) • octantPermCLM (diagSign v))
        (by
          have hcont : Continuous fun s : EuclideanSpace ℝ (Fin d) ↦
              (((symbolWeight v : ℝ) : ℂ) *
                Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I)) •
                octantPermCLM (diagSign v) :=
            (continuous_const.mul (Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.comp (continuous_inner.comp
                (continuous_id.prodMk continuous_const))).neg).mul
                continuous_const))).smul continuous_const
          rw [MemLp, eLpNorm_exponent_top hcont.aestronglyMeasurable]
          refine (eLpNormEssSup_le_of_ae_bound (C := symbolWeight v)
            (.of_forall fun s ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
          rw [norm_smul, norm_octantPermCLM, mul_one, norm_mul, Complex.norm_real,
            symbolWeight_def, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]) := by
  let hD : (Matrix.diagonal v).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hv r
  let F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ] _ :=
    hyperoctantMellinEquiv d
  let P : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d)) ≃ₗᵢ[ℂ] _ :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Octant d))
  have hW_symm : ∀ G, (hyperoctantMellinFourier d).symm G = F.symm (P.symm G) := fun G ↦ by
    apply (hyperoctantMellinFourier d).injective
    rw [(hyperoctantMellinFourier d).apply_symm_apply, hyperoctantMellinFourier_apply]
    dsimp only [F, P]
    simp
  have hW_conj : (hyperoctantMellinFourier d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      matrixPrecomp 2 (Matrix.diagonal v) hD ∘L
      (hyperoctantMellinFourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      P.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (F.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          matrixPrecomp 2 (Matrix.diagonal v) hD ∘L
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        P.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 G
    change (hyperoctantMellinFourier d) (matrixPrecomp 2 (Matrix.diagonal v) hD
      ((hyperoctantMellinFourier d).symm G)) =
      P (F (matrixPrecomp 2 (Matrix.diagonal v) hD (F.symm (P.symm G))))
    rw [hyperoctantMellinFourier_apply, hW_symm G]
  rw [hW_conj, hyperoctantMellinEquiv_comp_diagPrecomp v hv, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]
  have hcomp2 :
      P.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          ((translateLp (logAbsVec v)).comp (constFiberOp (octantPermCLM (diagSign v)))) ∘L
        P.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (diagonalisableOp volume
          (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
          (memLp_charMul (logAbsVec v))).comp (constFiberOp (octantPermCLM (diagSign v))) := by
    ext1 G
    have h1 : P (translateLp (logAbsVec v)
        (constFiberOp (octantPermCLM (diagSign v)) (P.symm G))) =
        diagonalisableOp volume
          (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
          (memLp_charMul (logAbsVec v))
          (P (constFiberOp (octantPermCLM (diagSign v)) (P.symm G))) :=
      DFunLike.congr_fun
        (bochnerPlancherelEquiv_comp_translateLp (E := EuclideanSpace ℝ (Fin d))
          (H := EuclideanSpace ℂ (Octant d)) (logAbsVec v))
        (constFiberOp (octantPermCLM (diagSign v)) (P.symm G))
    have h2 : P (constFiberOp (octantPermCLM (diagSign v)) (P.symm G)) =
        constFiberOp (octantPermCLM (diagSign v)) (P (P.symm G)) :=
      DFunLike.congr_fun
        (bochnerPlancherelEquiv_comp_constFiberOp (E := EuclideanSpace ℝ (Fin d))
          (octantPermCLM (diagSign v)))
        (P.symm G)
    change P (translateLp (logAbsVec v) (constFiberOp (octantPermCLM (diagSign v)) (P.symm G))) =
      diagonalisableOp volume
        (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
        (memLp_charMul (logAbsVec v)) (constFiberOp (octantPermCLM (diagSign v)) G)
    rw [h1, h2, P.apply_symm_apply]
  rw [hcomp2]
  ext1 G
  refine Lp.ext ?_
  have h_smul := Lp.coeFn_smul ((symbolWeight v : ℝ) : ℂ)
    ((diagonalisableOp volume
      (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
      (memLp_charMul (logAbsVec v))).comp (constFiberOp (octantPermCLM (diagSign v))) G)
  have h_diag := diagonalisableOp_apply_ae (μ := volume)
    (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
    (memLp_charMul (logAbsVec v)) (constFiberOp (octantPermCLM (diagSign v)) G)
  have h_const := constFiberOp_apply_ae (μ := volume) (octantPermCLM (diagSign v)) G
  have h_dec := decomposableOp_apply_ae (μ := volume)
    (fun s : EuclideanSpace ℝ (Fin d) ↦
      (((symbolWeight v : ℝ) : ℂ) * Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I)) •
        octantPermCLM (diagSign v))
    (by
      have hcont : Continuous fun s : EuclideanSpace ℝ (Fin d) ↦
          (((symbolWeight v : ℝ) : ℂ) *
            Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I)) •
            octantPermCLM (diagSign v) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const))).neg).mul
            continuous_const))).smul continuous_const
      rw [MemLp, eLpNorm_exponent_top hcont.aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := symbolWeight v)
        (.of_forall fun s ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
      rw [norm_smul, norm_octantPermCLM, mul_one, norm_mul, Complex.norm_real,
        symbolWeight_def, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one])
    G
  filter_upwards [h_smul, h_diag, h_const, h_dec] with s hs1 hs2 hs3 hs4
  change ((((symbolWeight v : ℝ) : ℂ) •
    ((diagonalisableOp volume
      (fun s : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(⟪s, logAbsVec v⟫_ℝ : ℂ) * Complex.I))
      (memLp_charMul (logAbsVec v))).comp
      (constFiberOp (octantPermCLM (diagSign v))) G) :
    _ → EuclideanSpace ℂ (Octant d)) s) = _
  rw [hs1, Pi.smul_apply, ContinuousLinearMap.comp_apply, hs2, hs3, hs4]
  simp only [smul_apply, smul_smul]

private lemma memLp_top_finset_sum {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] (S : Finset ℤ) {g : ℤ → E → H}
    (hg : ∀ k : ℤ, MemLp (g k) ⊤ μ) :
    MemLp (fun s ↦ ∑ k ∈ S, g k s) ⊤ μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert k S hk ih =>
    have heq : (fun s ↦ ∑ j ∈ insert k S, g j s) = fun s ↦ g k s + ∑ j ∈ S, g j s :=
      funext fun s ↦ Finset.sum_insert hk
    rw [heq]
    exact (hg k).add ih

private lemma decomposableOp_finset_sum {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (S : Finset ℤ)
    (g : ℤ → E → (H →L[ℂ] H)) (hg : ∀ k : ℤ, MemLp (g k) ⊤ μ) :
    ∑ k ∈ S, decomposableOp μ (g k) (hg k) =
      decomposableOp μ (fun s ↦ ∑ k ∈ S, g k s) (memLp_top_finset_sum S hg) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact (decomposableOp_zero (μ := μ)).symm.trans
      (decomposableOp_congr_ae _ _ (.of_forall fun s ↦ by simp))
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, ih, decomposableOp_add]
    exact decomposableOp_congr_ae _ _ (.of_forall fun s ↦ by simp [Finset.sum_insert hk])

/-- **Unitary diagonalization of a diagonal discrete Hausdorff operator**:
`hyperoctantMellinFourier d` conjugates `discreteHausdorffOp 2 c (fun k ↦ Matrix.diagonal (a k))`
to `decomposableOp volume (matrixSymbol c a)`. -/
theorem hyperoctantMellinFourier_conj_diagHausdorffOp {d : ℕ} (c : ℤ → ℂ)
    (a : ℤ → Fin d → ℝ)
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (ha : ∀ (k : ℤ) (r : Fin d), a k r ≠ 0) :
    (hyperoctantMellinFourier d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        discreteHausdorffOp 2 c (fun k ↦ Matrix.diagonal (a k)) hc
          (fun k ↦ by
            rw [Matrix.det_diagonal]
            exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha k r) ∘L
        (hyperoctantMellinFourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc) := by
  let A_diag : ℤ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ Matrix.diagonal (a k)
  let hA_diag : ∀ k : ℤ, (A_diag k).det ≠ 0 := fun k ↦ by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ ha k r
  let W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) :=
    (hyperoctantMellinFourier d).toContinuousLinearEquiv.toContinuousLinearMap
  let Winv : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hyperoctantMellinFourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hterm_mem : ∀ k : ℤ, MemLp (fun s : EuclideanSpace ℝ (Fin d) ↦
      scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) ⊤ volume := fun k ↦ by
    have hcont : Continuous fun s : EuclideanSpace ℝ (Fin d) ↦
        scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const))).neg).mul
          continuous_const))).smul continuous_const
    rw [MemLp, eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := ‖c k‖ * symbolWeight (a k))
      (.of_forall fun s ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
    rw [norm_smul, norm_octantPermCLM, mul_one]
    exact norm_scalarSymbolTerm_le c a s k
  have hterm : ∀ k : ℤ,
      c k • (W ∘L matrixPrecomp 2 (A_diag k) (hA_diag k) ∘L Winv) =
        decomposableOp volume (fun s ↦
          scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k))) (hterm_mem k) := by
    intro k
    have hk := hyperoctantMellinFourier_comp_diagPrecomp (a k) (ha k)
    change c k • (W ∘L matrixPrecomp 2 (A_diag k) (hA_diag k) ∘L Winv) = _
    rw [hk, decomposableOp_smul]
    refine decomposableOp_congr_ae _ _ (.of_forall fun s ↦ ?_)
    dsimp only
    rw [smul_smul, scalarSymbolTerm_def, mul_assoc]
  have h_sum_trunc : ∀ n : ℕ,
      W ∘L discreteHausdorffTruncOp 2 n c A_diag hc hA_diag ∘L Winv =
        decomposableOp volume (matrixSymbol (truncCoeff n c) a)
          (memLp_top_matrixSymbol (hc.trunc n)) := by
    intro n
    have htr : W ∘L discreteHausdorffTruncOp 2 n c A_diag hc hA_diag ∘L Winv =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c k • (W ∘L matrixPrecomp 2 (A_diag k) (hA_diag k) ∘L Winv) := by
      rw [discreteHausdorffTruncOp_eq_sum]
      ext1 G
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul]
    rw [htr, Finset.sum_congr rfl fun k _ ↦ hterm k,
      decomposableOp_finset_sum (Finset.Icc (-(n : ℤ)) (n : ℤ)) _ hterm_mem]
    refine decomposableOp_congr_ae _ _ (.of_forall fun s ↦ ?_)
    rw [matrixSymbol_eq_tsum (hc.trunc n) s,
      tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have habs : |k| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      have htr_k : truncCoeff n c k = c k := ite_eq_left_iff.mpr fun h ↦ absurd habs h
      simp [scalarSymbolTerm_def, htr_k]
    · intro k hk
      have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
      have htr_k : truncCoeff n c k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h nhk
      simp [scalarSymbolTerm_def, htr_k]
  have htend1 : Tendsto (fun n : ℕ ↦
      decomposableOp volume (matrixSymbol (truncCoeff n c) a)
        (memLp_top_matrixSymbol (hc.trunc n))) atTop
      (𝓝 (W ∘L discreteHausdorffOp 2 c A_diag hc hA_diag ∘L Winv)) := by
    have ht_op : Tendsto (fun n : ℕ ↦
        W ∘L discreteHausdorffTruncOp 2 n c A_diag hc hA_diag ∘L Winv) atTop
        (𝓝 (W ∘L discreteHausdorffOp 2 c A_diag hc hA_diag ∘L Winv)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_norm_discreteHausdorffOp_sub_truncOp 2 c A_diag hc hA_diag)
      rw [norm_sub_rev]
      refine opNorm_le_bound _ (norm_nonneg _) fun G ↦ ?_
      have hsub :
          (W ∘L discreteHausdorffOp 2 c A_diag hc hA_diag ∘L Winv -
          W ∘L discreteHausdorffTruncOp 2 n c A_diag hc hA_diag ∘L Winv) G =
          (hyperoctantMellinFourier d) ((discreteHausdorffOp 2 c A_diag hc hA_diag -
            discreteHausdorffTruncOp 2 n c A_diag hc hA_diag)
            ((hyperoctantMellinFourier d).symm G)) := by
        simp [W, Winv, sub_apply]
      rw [hsub, (hyperoctantMellinFourier d).norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
        (by rw [(hyperoctantMellinFourier d).symm.norm_map])
    exact ht_op.congr h_sum_trunc
  have htend2 : Tendsto (fun n : ℕ ↦
      decomposableOp volume (matrixSymbol (truncCoeff n c) a)
        (memLp_top_matrixSymbol (hc.trunc n))) atTop
      (𝓝 (decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_hausdorffNorm_tail hc) ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, decomposableOp_sub]
    have hdiff_le : ‖decomposableOp volume
        (fun s ↦ matrixSymbol (truncCoeff n c) a s - matrixSymbol c a s)
        ((memLp_top_matrixSymbol (hc.trunc n)).sub (memLp_top_matrixSymbol hc))‖ ≤
        hausdorffNorm 2 (tailCoeff n c) A_diag := by
      refine (norm_decomposableOp_le _ _).trans ?_
      have he : eLpNorm (fun s ↦ matrixSymbol (truncCoeff n c) a s - matrixSymbol c a s) ⊤
          (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (hausdorffNorm 2 (tailCoeff n c) A_diag) := by
        have hmeas : AEStronglyMeasurable
            (fun s ↦ matrixSymbol (truncCoeff n c) a s - matrixSymbol c a s) volume :=
          ((continuous_matrixSymbol (hc.trunc n)).sub
            (continuous_matrixSymbol hc)).aestronglyMeasurable
        rw [eLpNorm_exponent_top hmeas]
        refine eLpNormEssSup_le_of_ae_bound (.of_forall fun s ↦ ?_)
        have hsub_eq : matrixSymbol (truncCoeff n c) a s - matrixSymbol c a s =
            -matrixSymbol (tailCoeff n c) a s := by
          rw [matrixSymbol_eq_tsum (hc.trunc n) s, matrixSymbol_eq_tsum hc s,
            matrixSymbol_eq_tsum (hc.tail n) s]
          have hst : Summable fun k : ℤ ↦
              scalarSymbolTerm (truncCoeff n c) a s k • octantPermCLM (diagSign (a k)) :=
            (summable_norm_matrixSymbol_term (hc.trunc n) s).of_norm
          have hsc : Summable fun k : ℤ ↦
              scalarSymbolTerm c a s k • octantPermCLM (diagSign (a k)) :=
            (summable_norm_matrixSymbol_term hc s).of_norm
          rw [← hst.tsum_sub hsc, ← tsum_neg]
          refine tsum_congr fun k ↦ ?_
          rw [← neg_smul, ← sub_smul]
          congr 1
          rw [scalarSymbolTerm_def, scalarSymbolTerm_def, scalarSymbolTerm_def,
            ← sub_mul, ← sub_mul, ← neg_mul, ← neg_mul]
          congr 2
          rw [← truncCoeff_add_tailCoeff n c k]
          ring
        rw [hsub_eq, norm_neg]
        exact norm_matrixSymbol_le (hc.tail n) s
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (ENNReal.toReal_ofReal (hausdorffNorm_nonneg 2 _ _))
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffNorm_nonneg 2 _ _)] at hdist
    exact hdiff_le.trans_lt hdist
  exact tendsto_nhds_unique htend1 htend2

/-- Helper lemma: `hausdorffNorm` and `HasFiniteHausdorffNorm` are invariant under simultaneous
orthogonal conjugation `Qᵀ * A k * Q = diagonal (a k)`. -/
theorem hasFiniteHausdorffNorm_diagonal_of_orthogonal {d : ℕ} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} {a : ℤ → Fin d → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (hc : HasFiniteHausdorffNorm 2 c A) :
    HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
  rw [hasFiniteHausdorffNorm_iff] at hc ⊢
  refine hc.congr fun k ↦ ?_
  have hdet : |(Matrix.diagonal (a k)).det| = |(A k).det| := by
    rw [← hdiag k, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul,
      abs_det_eq_one_of_mem_orthogonalGroup hQ, mul_one, one_mul]
  rw [hdet]

/-- Helper lemma: `a k r ≠ 0` when `(A k).det ≠ 0` and `Qᵀ * A k * Q = diagonal (a k)`. -/
theorem diag_ne_zero_of_orthogonal {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {a : ℤ → Fin d → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (k : ℤ) (r : Fin d) :
    a k r ≠ 0 := by
  have hdet_ne : (Matrix.diagonal (a k)).det ≠ 0 := by
    rw [← hdiag k, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hq : Q.det ≠ 0 := fun h0 ↦ by
      have := abs_det_eq_one_of_mem_orthogonalGroup hQ
      simp [h0] at this
    exact mul_ne_zero (mul_ne_zero hq (hA k)) hq
  rw [Matrix.det_diagonal] at hdet_ne
  exact Finset.prod_ne_zero_iff.mp hdet_ne r (Finset.mem_univ r)

/-- **Full unitary equivalence to multiplication by the matrix symbol**: given
`Q ∈ O(d, ℝ)` diagonalizing `A(k)` to `diag(a(k))`, the unitary equivalence
`W = hyperoctantMellinFourier d ∘ orthogonalPrecompEquiv Q` conjugates
`discreteHausdorffOp 2 c A` to `decomposableOp volume (matrixSymbol c a)`. -/
theorem conj_discreteHausdorffOp_eq_decomposableOp_of_orthogonal_diag {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    let W := (orthogonalPrecompEquiv Q hQ).trans (hyperoctantMellinFourier d)
    let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
    W.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        discreteHausdorffOp 2 c A hc hA ∘L
        W.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc') := by
  intro W hc'
  let UQ := orthogonalPrecompEquiv Q hQ
  let HF := hyperoctantMellinFourier d
  let A_diag : ℤ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ Matrix.diagonal (a k)
  let hA_diag : ∀ k : ℤ, (A_diag k).det ≠ 0 := fun k ↦ by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ diag_ne_zero_of_orthogonal hQ hdiag hA k r
  have hUQ_conj : UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      discreteHausdorffOp 2 c A hc hA ∘L
      UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      discreteHausdorffOp 2 c A_diag hc' hA_diag := by
    have h_trunc : ∀ n : ℕ,
        UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            discreteHausdorffTruncOp 2 n c A hc hA ∘L
            UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          discreteHausdorffTruncOp 2 n c A_diag hc' hA_diag := fun n ↦ by
      rw [discreteHausdorffTruncOp_eq_sum, discreteHausdorffTruncOp_eq_sum]
      ext1 f
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, sum_apply, smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hk := DFunLike.congr_fun
        (orthogonalPrecompEquiv_conj_matrixPrecomp Q hQ (A k) (hA k)) f
      change UQ (matrixPrecomp 2 (A k) (hA k) (UQ.symm f)) = _ at hk
      rw [hk]
      simp only [hdiag k, A_diag]
    have ht1 : Tendsto (fun n : ℕ ↦
        UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          discreteHausdorffTruncOp 2 n c A hc hA ∘L
          UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap) atTop
        (𝓝 (UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          discreteHausdorffOp 2 c A hc hA ∘L
          UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_norm_discreteHausdorffOp_sub_truncOp 2 c A hc hA)
      rw [norm_sub_rev]
      refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      have hsub :
          (UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            discreteHausdorffOp 2 c A hc hA ∘L
            UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap -
          UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            discreteHausdorffTruncOp 2 n c A hc hA ∘L
            UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap) f =
          UQ ((discreteHausdorffOp 2 c A hc hA -
            discreteHausdorffTruncOp 2 n c A hc hA) (UQ.symm f)) := by
        simp [sub_apply]
      rw [hsub, UQ.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [UQ.symm.norm_map])
    have ht2 : Tendsto (fun n : ℕ ↦ discreteHausdorffTruncOp 2 n c A_diag hc' hA_diag) atTop
        (𝓝 (discreteHausdorffOp 2 c A_diag hc' hA_diag)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [norm_sub_rev] using
        tendsto_norm_discreteHausdorffOp_sub_truncOp 2 c A_diag hc' hA_diag
    exact tendsto_nhds_unique (ht1.congr fun n ↦ h_trunc n) ht2
  have hW_split : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      discreteHausdorffOp 2 c A hc hA ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      HF.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (UQ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          discreteHausdorffOp 2 c A hc hA ∘L
          UQ.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        HF.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 G
    rfl
  rw [hW_split, hUQ_conj]
  exact hyperoctantMellinFourier_conj_diagHausdorffOp c a hc'
    (diag_ne_zero_of_orthogonal hQ hdiag hA)

/-- Existence of a simultaneous orthogonal diagonalization `(Q, a)` for any commuting family of
real symmetric matrices `A : ℤ → Matrix (Fin d) (Fin d) ℝ`. -/
theorem exists_orthogonal_diag_of_isSymm_commute {d : ℕ}
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hSymm : ∀ k : ℤ, (A k).IsSymm) (hcomm : ∀ j k : ℤ, Commute (A j) (A k)) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k) := by
  obtain ⟨Q, hQ, hdiag⟩ := Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute
    A hSymm fun j k _ ↦ hcomm j k
  choose a ha using hdiag
  exact ⟨Q, a, hQ, ha⟩

/-- Any matrices simultaneously diagonalized by `Q ∈ O(d, ℝ)` are symmetric and commute pairwise. -/
theorem isSymm_and_commute_of_orthogonal_diag {d : ℕ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} {a : ℤ → Fin d → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    (∀ k : ℤ, (A k).IsSymm) ∧ (∀ j k : ℤ, Commute (A j) (A k)) := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hA_eq : ∀ k : ℤ, A k = Q * Matrix.diagonal (a k) * Qᵀ := fun k ↦ by
    calc A k = (Q * Qᵀ) * A k * (Q * Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A k * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (a k) * Qᵀ := by rw [hdiag k]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_⟩
  · rw [Matrix.IsSymm, hA_eq k, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [commute_iff_eq, hA_eq j, hA_eq k]
    have hd_comm : Matrix.diagonal (a j) * Matrix.diagonal (a k) =
        Matrix.diagonal (a k) * Matrix.diagonal (a j) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i l
      by_cases hil : i = l <;> simp [hil, mul_comm]
    calc (Q * Matrix.diagonal (a j) * Qᵀ) * (Q * Matrix.diagonal (a k) * Qᵀ)
        = Q * Matrix.diagonal (a j) * (Qᵀ * Q) * Matrix.diagonal (a k) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (a j) * Matrix.diagonal (a k)) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (a k) * Matrix.diagonal (a j)) * Qᵀ := by rw [hd_comm]
      _ = Q * Matrix.diagonal (a k) * (Qᵀ * Q) * Matrix.diagonal (a j) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * Matrix.diagonal (a k) * Qᵀ) * (Q * Matrix.diagonal (a j) * Qᵀ) := by
            simp only [Matrix.mul_assoc]

/-- Positive-definite matrices `A` are symmetric and have strictly positive simultaneous eigenvalues
`0 < a k r`. -/
theorem posDef_eigenvalues_pos_of_orthogonal_diag {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : Qᵀ * A * Q = Matrix.diagonal v) (hPos : A.PosDef) (r : Fin d) :
    0 < v r := by
  let x : Fin d → ℝ := Q *ᵥ Pi.single r 1
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hx_ne : x ≠ 0 := by
    intro h0
    have hmul : Qᵀ *ᵥ x = 0 := by simp [h0]
    have hsingle : (Pi.single r (1 : ℝ) : Fin d → ℝ) = 0 := by
      calc (Pi.single r (1 : ℝ) : Fin d → ℝ) = (Qᵀ * Q) *ᵥ Pi.single r (1 : ℝ) := by
              rw [hQtQ, Matrix.one_mulVec]
        _ = Qᵀ *ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = 0 := hmul
    have h1 : (Pi.single r (1 : ℝ) : Fin d → ℝ) r = 1 := by simp
    rw [hsingle, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hdot := hPos.re_dotProduct_pos hx_ne
  have hval : star x ⬝ᵥ (A *ᵥ x) = v r := by
    calc star x ⬝ᵥ (A *ᵥ x)
        = (Q *ᵥ Pi.single r (1 : ℝ)) ⬝ᵥ (A *ᵥ (Q *ᵥ Pi.single r (1 : ℝ))) := rfl
      _ = (Pi.single r (1 : ℝ) ᵥ* Qᵀ) ⬝ᵥ (A *ᵥ (Q *ᵥ Pi.single r (1 : ℝ))) := by
          rw [← Matrix.vecMul_transpose]
      _ = Pi.single r (1 : ℝ) ⬝ᵥ (Qᵀ *ᵥ (A *ᵥ (Q *ᵥ Pi.single r (1 : ℝ)))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = Pi.single r (1 : ℝ) ⬝ᵥ ((Qᵀ * A * Q) *ᵥ Pi.single r (1 : ℝ)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Pi.single r (1 : ℝ) ⬝ᵥ (Matrix.diagonal v *ᵥ Pi.single r (1 : ℝ)) := by rw [hdiag]
      _ = v r := by simp
  rw [RCLike.re_to_real] at hdot
  rwa [← hval]

end UnitaryEquivalence

end Papers.arxiv_2307_03271
