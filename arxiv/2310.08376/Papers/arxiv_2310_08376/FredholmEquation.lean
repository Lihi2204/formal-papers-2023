module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.Defs
import Papers.arxiv_2310_08376.LorentzFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Difference Fredholm Representation, Liouville–Neumann Series, and Adjoint Exchange Lemma

This module formalizes Section 2.2.2, Appendix A, and Appendix B of Clemens Etl, Mauro Ballicchia,
Mihail Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic fields*
(`arXiv:2310.08376v2`):

* Properties of the 15-point central finite-difference phase-space stencil on `stencilPairs`:
  exact count of `15` active scattering transitions, unit total weight `∑ α_{i,j} = 1`, total
  absolute weight `∑ |α_{i,j}| = 41`, the explicit 15-term Appendix A kernel expansion, and exact
  algebraic reduction of the damped finite-difference Wigner operator to `γ` times the stencil sum.
* Exact consistency between the discrete operators `centralDiffPy2X`, `centralDiffPxPyY` and the
  differential operators `mixedPartialPy2X`, `mixedPartialPxPyY` on the cubic monomials `p_y² x`
  and `p_x p_y y`.
* Transformation of any `C¹` solution of the semi-discrete Wigner PDE
  `IsFiniteDiffWignerPDESolutionOn` along a continuous backward Newtonian trajectory of
  `linearLorentzForce2D` into the damped 15-term stencil integral equation,
  together with the converse derivation from the Fredholm integral equation on `[0, T]` and an
  explicit stationary Hamiltonian witness.
* General Fredholm integral equations of the second kind and their adjoint equations on measure
  spaces, iterated Liouville–Neumann resolvent terms, series solution theorems, weak-form
  Fubini duality (`fredholm_exchange_lemma` and its compact-interval specialization), pointwise
  kernel recovery, and term-by-term resolvent duality.

## Main declarations

* `Papers.arxiv_2310_08376.card_filter_wignerStencilAlphaInt_ne_zero`,
  `Papers.arxiv_2310_08376.sum_wignerStencilAlpha`,
  `Papers.arxiv_2310_08376.sum_abs_wignerStencilAlpha`,
  `Papers.arxiv_2310_08376.sum_wignerStencilAlpha_mul_eq_writtenOut`,
  `Papers.arxiv_2310_08376.finiteDiff_wignerRHS_add_gamma_eq_sum_stencil`
* `Papers.arxiv_2310_08376.mixedPartialPy2X_sq_mul`,
  `Papers.arxiv_2310_08376.centralDiffPy2X_sq_mul`,
  `Papers.arxiv_2310_08376.mixedPartialPxPyY_mul_mul`,
  `Papers.arxiv_2310_08376.centralDiffPxPyY_mul_mul`,
  `Papers.arxiv_2310_08376.linearField_finiteDiff_integralForm_eq`,
  `Papers.arxiv_2310_08376.isFiniteDiffWignerPDESolutionOn_hamiltonian`,
  `Papers.arxiv_2310_08376.isFiniteDiffWignerPDESolutionOn_of_fredholm`,
  `Papers.arxiv_2310_08376.linearField_finiteDiff_integralForm_witness`
* `Papers.arxiv_2310_08376.IsFredholmSecondKindSolution`,
  `Papers.arxiv_2310_08376.IsAdjointFredholmSolution`,
  `Papers.arxiv_2310_08376.fredholmResolventTerm`,
  `Papers.arxiv_2310_08376.adjointResolventTerm`,
  `Papers.arxiv_2310_08376.isFredholmSecondKindSolution_tsum_resolvent`,
  `Papers.arxiv_2310_08376.isAdjointFredholmSolution_tsum_resolvent`,
  `Papers.arxiv_2310_08376.fredholm_exchange_lemma`,
  `Papers.arxiv_2310_08376.fredholm_exchange_lemma_Icc`,
  `Papers.arxiv_2310_08376.eval_eq_of_isAdjointFredholmSolution_kernel`,
  `integral_fredholmResolventTerm_mul_eq_integral_mul_adjointResolventTerm`

## Source correspondence

* Section 2.2.2 (`\label{gamma}`, lines 439–455 of `arXiv:2310.08376v2`):
  `finiteDiff_wignerRHS_add_gamma_eq_sum_stencil`, `linearField_finiteDiff_integralForm_eq`,
  `isFiniteDiffWignerPDESolutionOn_hamiltonian`, `isFiniteDiffWignerPDESolutionOn_of_fredholm`,
  `linearField_finiteDiff_integralForm_witness`, `mixedPartialPy2X_sq_mul`,
  `centralDiffPy2X_sq_mul`, `mixedPartialPxPyY_mul_mul`, `centralDiffPxPyY_mul_mul`.
* Appendix A (`\label{writtenOut}`, lines 951–989 of `arXiv:2310.08376v2`):
  `card_filter_wignerStencilAlphaInt_ne_zero`, `sum_wignerStencilAlphaInt`,
  `sum_wignerStencilAlpha`, `sum_abs_wignerStencilAlphaInt`, `sum_abs_wignerStencilAlpha`,
  `sum_wignerStencilAlpha_mul_eq_writtenOut`.
* Appendix B (`\label{RE}`, lines 990–1031 of
  `arXiv:2310.08376v2`): `IsFredholmSecondKindSolution`, `IsAdjointFredholmSolution`,
  `fredholmResolventTerm`, `adjointResolventTerm`, `isFredholmSecondKindSolution_tsum_resolvent`,
  `isAdjointFredholmSolution_tsum_resolvent`, `fredholm_exchange_lemma`,
  `fredholm_exchange_lemma_Icc`, `eval_eq_of_isAdjointFredholmSolution_kernel`,
  `integral_fredholmResolventTerm_mul_eq_integral_mul_adjointResolventTerm`.

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2310_08376

/-! ### Central finite-difference stencil, Appendix A kernel, and characteristic integral form -/

section FiniteDifferenceStencil

private lemma vecPair_injective :
    Function.Injective (fun q : ℤ × ℤ ↦ (![q.1, q.2] : Fin 2 → ℤ)) := by
  intro q₁ q₂ h
  ext
  · exact congr_fun h 0
  · exact congr_fun h 1

private lemma sum_stencil1D {M : Type*} [AddCommMonoid M] (h : ℤ → M) :
    ∑ k ∈ stencil1D, h k = h (-1) + h 0 + h 1 := by
  rw [stencil1D_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma sum_stencilGrid2D {M : Type*} [AddCommMonoid M] (h : (Fin 2 → ℤ) → M) :
    ∑ v ∈ stencilGrid2D, h v =
      ∑ a ∈ stencil1D, ∑ b ∈ stencil1D, h ![a, b] := by
  rw [stencilGrid2D_def, Finset.sum_image vecPair_injective.injOn, Finset.sum_product]

private lemma sum_stencilPairs {M : Type*} [AddCommMonoid M]
    (h : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → M) :
    ∑ ij ∈ stencilPairs, h ij =
      ∑ i₀ ∈ stencil1D, ∑ i₁ ∈ stencil1D,
        ∑ j₀ ∈ stencil1D, ∑ j₁ ∈ stencil1D, h (![i₀, i₁], ![j₀, j₁]) := by
  rw [stencilPairs_def, Finset.sum_product, sum_stencilGrid2D]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
  exact sum_stencilGrid2D (fun j ↦ h (![i₀, i₁], j))

private lemma phaseShift1D_vecPair (Δ : ℝ) (v : Fin 2 → ℝ) (a b : ℤ) :
    phaseShift1D Δ v ![a, b] = ![v 0 + (a : ℝ) * Δ, v 1 + (b : ℝ) * Δ] := by
  ext k
  fin_cases k <;> simp

private lemma vecPair_eta (v : Fin 2 → ℝ) : ![v 0, v 1] = v := by
  ext k
  fin_cases k <;> rfl

/-- Exactly 15 index pairs in `stencilPairs` have nonzero stencil weight `α_{i, j} ≠ 0`
(Section 2.2.2, line 440; Appendix A `\label{eq:kernel}`). -/
theorem card_filter_wignerStencilAlphaInt_ne_zero :
    (stencilPairs.filter (fun ij ↦ wignerStencilAlphaInt ij.1 ij.2 ≠ 0)).card = 15 := by
  rw [Finset.card_filter, sum_stencilPairs]
  simp only [sum_stencil1D, wignerStencilAlphaInt_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The integer stencil weights `α_{i, j}` sum to `1` over `stencilPairs`. -/
theorem sum_wignerStencilAlphaInt :
    ∑ ij ∈ stencilPairs, wignerStencilAlphaInt ij.1 ij.2 = 1 := by
  rw [sum_stencilPairs]
  simp only [sum_stencil1D, wignerStencilAlphaInt_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The real stencil weights `α_{i, j}` sum to `1` over `stencilPairs`. -/
theorem sum_wignerStencilAlpha :
    ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 = 1 := by
  simp only [wignerStencilAlpha_def, ← Int.cast_sum, sum_wignerStencilAlphaInt, Int.cast_one]

/-- The `ℓ¹` norm `|α| = ∑_{i, j} |α_{i, j}|` of the integer stencil weights equals `41`. -/
theorem sum_abs_wignerStencilAlphaInt :
    ∑ ij ∈ stencilPairs, |wignerStencilAlphaInt ij.1 ij.2| = 41 := by
  rw [sum_stencilPairs]
  simp only [sum_stencil1D, wignerStencilAlphaInt_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The `ℓ¹` norm `|α| = ∑_{i, j} |α_{i, j}|` of the real stencil weights equals `41`. -/
theorem sum_abs_wignerStencilAlpha :
    ∑ ij ∈ stencilPairs, |wignerStencilAlpha ij.1 ij.2| = 41 := by
  simp only [wignerStencilAlpha_def, ← Int.cast_abs, ← Int.cast_sum,
    sum_abs_wignerStencilAlphaInt]
  norm_num

/-- Explicit 15-term expansion of `∑_{i, j} α_{i, j} g(p + i ΔP, x + j ΔX)`, matching the
written-out Fredholm kernel in Appendix A (`\label{writtenOut}`,
lines 970–989). -/
theorem sum_wignerStencilAlpha_mul_eq_writtenOut (ΔP ΔX : ℝ)
    (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    ∑ ij ∈ stencilPairs,
        wignerStencilAlpha ij.1 ij.2 *
          g (phaseShift1D ΔP p ij.1) (phaseShift1D ΔX x ij.2) =
      4 * g ![p 0, p 1 + ΔP] ![x 0 + ΔX, x 1] -
        8 * g ![p 0, p 1] ![x 0 + ΔX, x 1] +
        4 * g ![p 0, p 1 - ΔP] ![x 0 + ΔX, x 1] -
        4 * g ![p 0, p 1 + ΔP] ![x 0 - ΔX, x 1] +
        8 * g ![p 0, p 1] ![x 0 - ΔX, x 1] -
        4 * g ![p 0, p 1 - ΔP] ![x 0 - ΔX, x 1] -
        g ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] +
        g ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX] +
        g ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 + ΔX] -
        g ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 + ΔX] +
        g ![p 0 + ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] -
        g ![p 0 + ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX] -
        g ![p 0 - ΔP, p 1 + ΔP] ![x 0, x 1 - ΔX] +
        g ![p 0 - ΔP, p 1 - ΔP] ![x 0, x 1 - ΔX] +
        g ![p 0, p 1] ![x 0, x 1] := by
  rw [sum_stencilPairs]
  simp only [sum_stencil1D, wignerStencilAlpha_def, wignerStencilAlphaInt_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero, zero_add]
  simp only [phaseShift1D_vecPair]
  push_cast
  simp only [zero_mul, one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg]
  ring

/-- Exact algebraic reduction of the damped central finite-difference quantum Wigner operator to
`γ` times the 15-point stencil sum over `stencilPairs`. -/
theorem finiteDiff_wignerRHS_add_gamma_eq_sum_stencil (B₁ hbar m e ΔP ΔX : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    (B₁ * hbar ^ 2 / m) * (e / 12) *
        (centralDiffPy2X ΔP ΔX f p x - centralDiffPxPyY ΔP ΔX f p x) +
      wignerDampingGamma B₁ hbar m e ΔP ΔX * f p x =
    wignerDampingGamma B₁ hbar m e ΔP ΔX *
      ∑ ij ∈ stencilPairs,
        wignerStencilAlpha ij.1 ij.2 *
          f (phaseShift1D ΔP p ij.1) (phaseShift1D ΔX x ij.2) := by
  rw [sum_wignerStencilAlpha_mul_eq_writtenOut, centralDiffPy2X_def, centralDiffPxPyY_def,
    wignerDampingGamma_def, vecPair_eta p, vecPair_eta x]
  ring

/-- Evaluation of the differential operator `mixedPartialPy2X` on the cubic monomial `p_y² x`:
`(∂² / ∂p_y²)(∂ / ∂x) (p_y² x) = 2`. -/
theorem mixedPartialPy2X_sq_mul (p x : Fin 2 → ℝ) :
    mixedPartialPy2X (fun p x ↦ p 1 ^ 2 * x 0) p x = 2 := by
  rw [mixedPartialPy2X_def]
  have h₁ : ∀ p₁' : ℝ,
      deriv (fun x₀ ↦ Function.update p 1 p₁' 1 ^ 2 * Function.update x 0 x₀ 0) (x 0) =
        p₁' ^ 2 := by
    intro p₁'
    simp only [Function.update_self]
    have hd := ((hasDerivAt_id (x 0)).const_mul (p₁' ^ 2)).deriv
    simp at hd ⊢
  simp_rw [h₁]
  have h₂ : ∀ p₁ : ℝ, deriv (fun p₁' : ℝ ↦ p₁' ^ 2) p₁ = 2 * p₁ := by
    intro p₁
    have hsq : HasDerivAt (fun p₁' : ℝ ↦ p₁' * p₁') (1 * p₁ + p₁ * 1) p₁ :=
      (hasDerivAt_id p₁).mul (hasDerivAt_id p₁)
    have hd := hsq.deriv
    simp [sq, two_mul] at hd ⊢
  simp_rw [h₂]
  have hd := ((hasDerivAt_id (p 1)).const_mul 2).deriv
  simp at hd ⊢

/-- Polynomial consistency of `centralDiffPy2X` with `mixedPartialPy2X` on the cubic monomial
`p_y² x`: for nonzero grid steps `ΔP ≠ 0` and `ΔX ≠ 0`, `centralDiffPy2X` reproduces the exact
mixed third partial derivative. -/
theorem centralDiffPy2X_sq_mul {ΔP ΔX : ℝ} (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0) (p x : Fin 2 → ℝ) :
    centralDiffPy2X ΔP ΔX (fun p x ↦ p 1 ^ 2 * x 0) p x =
      mixedPartialPy2X (fun p x ↦ p 1 ^ 2 * x 0) p x := by
  rw [mixedPartialPy2X_sq_mul, centralDiffPy2X_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Explicit value `2` of `centralDiffPy2X` on the cubic monomial `p_y² x` for `ΔP ≠ 0` and
`ΔX ≠ 0`. -/
theorem centralDiffPy2X_sq_mul_eq_two {ΔP ΔX : ℝ} (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0)
    (p x : Fin 2 → ℝ) :
    centralDiffPy2X ΔP ΔX (fun p x ↦ p 1 ^ 2 * x 0) p x = 2 := by
  rw [centralDiffPy2X_sq_mul hΔP hΔX, mixedPartialPy2X_sq_mul]

/-- Evaluation of the differential operator `mixedPartialPxPyY` on the cubic monomial `p_x p_y y`:
`(∂ / ∂p_x)(∂ / ∂p_y)(∂ / ∂y) (p_x p_y y) = 1`. -/
theorem mixedPartialPxPyY_mul_mul (p x : Fin 2 → ℝ) :
    mixedPartialPxPyY (fun p x ↦ p 0 * p 1 * x 1) p x = 1 := by
  rw [mixedPartialPxPyY_def]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h₁ : ∀ p₀ p₁ : ℝ,
      deriv (fun x₁ ↦
        Function.update (Function.update p 0 p₀) 1 p₁ 0 *
          Function.update (Function.update p 0 p₀) 1 p₁ 1 *
          Function.update x 1 x₁ 1) (x 1) = p₀ * p₁ := by
    intro p₀ p₁
    simp only [Function.update_self, Function.update_of_ne h01]
    simp
  simp_rw [h₁]
  have h₂ : ∀ p₀ : ℝ, deriv (fun p₁ : ℝ ↦ p₀ * p₁) (p 1) = p₀ := fun p₀ ↦ by simp
  simp_rw [h₂]
  exact (hasDerivAt_id (p 0)).deriv

/-- Polynomial consistency of `centralDiffPxPyY` with `mixedPartialPxPyY` on the cubic monomial
`p_x p_y y`: for nonzero grid steps `ΔP ≠ 0` and `ΔX ≠ 0`, `centralDiffPxPyY` reproduces the exact
mixed third partial derivative. -/
theorem centralDiffPxPyY_mul_mul {ΔP ΔX : ℝ} (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0) (p x : Fin 2 → ℝ) :
    centralDiffPxPyY ΔP ΔX (fun p x ↦ p 0 * p 1 * x 1) p x =
      mixedPartialPxPyY (fun p x ↦ p 0 * p 1 * x 1) p x := by
  rw [mixedPartialPxPyY_mul_mul, centralDiffPxPyY_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Explicit value `1` of `centralDiffPxPyY` on the cubic monomial `p_x p_y y` for `ΔP ≠ 0` and
`ΔX ≠ 0`. -/
theorem centralDiffPxPyY_mul_mul_eq_one {ΔP ΔX : ℝ} (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0)
    (p x : Fin 2 → ℝ) :
    centralDiffPxPyY ΔP ΔX (fun p x ↦ p 0 * p 1 * x 1) p x = 1 := by
  rw [centralDiffPxPyY_mul_mul hΔP hΔX, mixedPartialPxPyY_mul_mul]

private lemma hasDerivAt_update_fin2 (v : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun u : ℝ ↦ Function.update v i u) (Pi.single i 1) (v i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (v j)
  · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (v i) (v j)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

private lemma hasDerivAt_fw_along_backwardTrajectory {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    {p x : Fin 2 → ℝ} {t τ : ℝ} {P X : ℝ → (Fin 2 → ℝ)}
    (hfw : DifferentiableAt ℝ
      (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) ((P τ, X τ), τ))
    (hP : Continuous P) (hFX : Continuous (fun s ↦ F (P s) (X s)))
    (htraj : IsBackwardNewtonianTrajectory m F p x t P X) :
    HasDerivAt (fun s ↦ fw (P s) (X s) s) (liouvilleOperator m F fw (P τ) (X τ) τ) τ := by
  rcases isBackwardNewtonianTrajectory_iff.mp htraj with ⟨hXeq, hPeq⟩
  have hX_deriv : HasDerivAt X (fun i ↦ P τ i / m) τ := by
    rw [hasDerivAt_pi]
    intro i
    have hPi : Continuous (fun s ↦ P s i / m) := ((continuous_apply i).comp hP).div_const m
    have hint : HasDerivAt (fun s ↦ ∫ u in s..t, P u i / m) (-(P τ i / m)) τ :=
      intervalIntegral.integral_hasDerivAt_left (hPi.intervalIntegrable (μ := volume) τ t)
        hPi.aestronglyMeasurable.stronglyMeasurableAtFilter hPi.continuousAt
    have hsub : HasDerivAt (fun s ↦ x i - ∫ u in s..t, P u i / m) (P τ i / m) τ :=
      ((hasDerivAt_const τ (x i)).sub hint).congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hXeq s i)
  have hP_deriv : HasDerivAt P (F (P τ) (X τ)) τ := by
    rw [hasDerivAt_pi]
    intro i
    have hFi : Continuous (fun s ↦ F (P s) (X s) i) := (continuous_apply i).comp hFX
    have hint : HasDerivAt (fun s ↦ ∫ u in s..t, F (P u) (X u) i) (-(F (P τ) (X τ) i)) τ :=
      intervalIntegral.integral_hasDerivAt_left (hFi.intervalIntegrable (μ := volume) τ t)
        hFi.aestronglyMeasurable.stronglyMeasurableAtFilter hFi.continuousAt
    have hsub : HasDerivAt (fun s ↦ p i - ∫ u in s..t, F (P u) (X u) i) (F (P τ) (X τ) i) τ :=
      ((hasDerivAt_const τ (p i)).sub hint).congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hPeq s i)
  let Φ_fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ → ℝ := fun z ↦ fw z.1.1 z.1.2 z.2
  let L := fderiv ℝ Φ_fw ((P τ, X τ), τ)
  have hL : HasFDerivAt Φ_fw L ((P τ, X τ), τ) := hfw.hasFDerivAt
  have hdt : deriv (fun s ↦ fw (P τ) (X τ) s) τ = L ((0, 0), 1) := by
    have hc : HasDerivAt (fun s : ℝ ↦ ((P τ, X τ), s)) ((0, 0), 1) τ :=
      (hasDerivAt_const τ (P τ, X τ)).prodMk (hasDerivAt_id τ)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((P τ, X τ), s)) τ hL hc).deriv
  have hdx : ∀ i : Fin 2,
      deriv (fun xᵢ ↦ fw (P τ) (Function.update (X τ) i xᵢ) τ) (X τ i) =
        L ((0, Pi.single i 1), 0) := by
    intro i
    have hc : HasDerivAt (fun xᵢ : ℝ ↦ ((P τ, Function.update (X τ) i xᵢ), τ))
        ((0, Pi.single i 1), 0) (X τ i) :=
      ((hasDerivAt_const (X τ i) (P τ)).prodMk (hasDerivAt_update_fin2 (X τ) i)).prodMk
        (hasDerivAt_const (X τ i) τ)
    have hL' : HasFDerivAt Φ_fw L ((P τ, Function.update (X τ) i (X τ i)), τ) := by
      rwa [Function.update_eq_self]
    exact (HasFDerivAt.comp_hasDerivAt
      (f := fun xᵢ : ℝ ↦ ((P τ, Function.update (X τ) i xᵢ), τ)) (X τ i) hL' hc).deriv
  have hdp : ∀ i : Fin 2,
      deriv (fun pᵢ ↦ fw (Function.update (P τ) i pᵢ) (X τ) τ) (P τ i) =
        L ((Pi.single i 1, 0), 0) := by
    intro i
    have hc : HasDerivAt (fun pᵢ : ℝ ↦ ((Function.update (P τ) i pᵢ, X τ), τ))
        ((Pi.single i 1, 0), 0) (P τ i) :=
      ((hasDerivAt_update_fin2 (P τ) i).prodMk (hasDerivAt_const (P τ i) (X τ))).prodMk
        (hasDerivAt_const (P τ i) τ)
    have hL' : HasFDerivAt Φ_fw L ((Function.update (P τ) i (P τ i), X τ), τ) := by
      rwa [Function.update_eq_self]
    exact (HasFDerivAt.comp_hasDerivAt
      (f := fun pᵢ : ℝ ↦ ((Function.update (P τ) i pᵢ, X τ), τ)) (P τ i) hL' hc).deriv
  have hcurve : HasDerivAt (fun s : ℝ ↦ ((P s, X s), s))
      ((F (P τ) (X τ), fun i ↦ P τ i / m), 1) τ :=
    (hP_deriv.prodMk hX_deriv).prodMk (hasDerivAt_id τ)
  refine (HasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ ↦ ((P s, X s), s)) τ hL hcurve).congr_deriv ?_
  have hdecomp :
      (((F (P τ) (X τ), fun i ↦ P τ i / m), (1 : ℝ)) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) =
        ((0, 0), 1) +
          ∑ i : Fin 2, (P τ i / m) • (((0 : Fin 2 → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ)) +
          ∑ i : Fin 2, F (P τ) (X τ) i • ((Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ)), (0 : ℝ)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ext j
    · fin_cases j <;> simp
    · fin_cases j <;> simp
    · simp
  rw [liouvilleOperator_def, hdt]
  simp_rw [hdx, hdp]
  rw [hdecomp, map_add, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Semi-discrete characteristic integral equation (`\label{eq:fh1}`, Section 2.2.2): any `C¹`
solution `fw` of `IsFiniteDiffWignerPDESolutionOn` on `Set.uIcc 0 t` satisfies the damped 15-term
stencil integral equation along every continuous backward Newtonian trajectory `(P, X)` of
`linearLorentzForce2D`. -/
theorem linearField_finiteDiff_integralForm_eq {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)}
    (hpde : IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw (Set.uIcc 0 t))
    (hfw : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    (hP : Continuous P) (hX : Continuous X)
    (htraj : IsBackwardNewtonianTrajectory m
      (linearLorentzForce2D e m B₀ B₁ E_x E_y) p x t P X) :
    fw p x t =
      Real.exp (-wignerDampingGamma B₁ hbar m e ΔP ΔX * t) * fw (P 0) (X 0) 0 +
        ∫ t' in (0 : ℝ)..t,
          Real.exp (-wignerDampingGamma B₁ hbar m e ΔP ΔX * (t - t')) *
            (wignerDampingGamma B₁ hbar m e ΔP ΔX *
              ∑ ij ∈ stencilPairs,
                wignerStencilAlpha ij.1 ij.2 *
                  fw (phaseShift1D ΔP (P t') ij.1) (phaseShift1D ΔX (X t') ij.2) t') := by
  let γ := wignerDampingGamma B₁ hbar m e ΔP ΔX
  let F := linearLorentzForce2D e m B₀ B₁ E_x E_y
  have hFX : Continuous (fun s ↦ F (P s) (X s)) := by
    rw [continuous_pi_iff, Fin.forall_fin_two]
    constructor
    · simp only [F, linearLorentzForce2D_zero]
      fun_prop
    · simp only [F, linearLorentzForce2D_one]
      fun_prop
  let H : ℝ → ℝ := fun t' ↦ Real.exp (-γ * (t - t')) * fw (P t') (X t') t'
  let S : ℝ → ℝ := fun t' ↦
    Real.exp (-γ * (t - t')) *
      (γ * ∑ ij ∈ stencilPairs,
        wignerStencilAlpha ij.1 ij.2 *
          fw (phaseShift1D ΔP (P t') ij.1) (phaseShift1D ΔX (X t') ij.2) t')
  have hderiv : ∀ t' ∈ Set.uIcc 0 t, HasDerivAt H (S t') t' := by
    intro t' ht'
    have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * (t - s)))
        (Real.exp (-γ * (t - t')) * γ) t' := by
      have hlin : HasDerivAt (fun s ↦ -γ * (t - s)) (-γ * (0 - 1)) t' :=
        ((hasDerivAt_const t' t).sub (hasDerivAt_id t')).const_mul (-γ)
      exact (hlin.congr_deriv (by ring)).exp
    have hFw : HasDerivAt (fun s ↦ fw (P s) (X s) s)
        (liouvilleOperator m F fw (P t') (X t') t') t' :=
      hasDerivAt_fw_along_backwardTrajectory
        (hfw.differentiable one_ne_zero ((P t', X t'), t')) hP hFX htraj
    have hpde_t' := (isFiniteDiffWignerPDESolutionOn_iff.mp hpde).2.2.2 t' ht' (P t') (X t')
    refine (hexp.mul hFw).congr_deriv ?_
    simp only [S, γ]
    rw [← finiteDiff_wignerRHS_add_gamma_eq_sum_stencil B₁ hbar m e ΔP ΔX
      (fun q y ↦ fw q y t') (P t') (X t'), ← hpde_t']
    ring
  have hS_cont : Continuous S := by
    refine (by fun_prop : Continuous fun t' ↦ Real.exp (-γ * (t - t'))).mul ?_
    refine continuous_const.mul (continuous_sum_finset stencilPairs fun ij _ ↦ ?_)
    refine continuous_const.mul ?_
    have hshiftP : Continuous (fun t' ↦ phaseShift1D ΔP (P t') ij.1) := by
      refine continuous_pi fun a ↦ ?_
      simp only [phaseShift1D_apply]
      exact (((continuous_apply a).comp hP).add continuous_const :
        Continuous fun t' ↦ P t' a + (ij.1 a : ℝ) * ΔP)
    have hshiftX : Continuous (fun t' ↦ phaseShift1D ΔX (X t') ij.2) := by
      refine continuous_pi fun a ↦ ?_
      simp only [phaseShift1D_apply]
      exact (((continuous_apply a).comp hX).add continuous_const :
        Continuous fun t' ↦ X t' a + (ij.2 a : ℝ) * ΔX)
    exact hfw.continuous.comp ((hshiftP.prodMk hshiftX).prodMk continuous_id)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hS_cont.intervalIntegrable (μ := volume) 0 t)
  rcases isBackwardNewtonianTrajectory_iff.mp htraj with ⟨hXeq, hPeq⟩
  have hPt : P t = p := funext fun i ↦ by simpa [intervalIntegral.integral_same] using hPeq t i
  have hXt : X t = x := funext fun i ↦ by simpa [intervalIntegral.integral_same] using hXeq t i
  have hHt : H t = fw p x t := by simp [H, hPt, hXt]
  have hH0 : H 0 = Real.exp (-γ * t) * fw (P 0) (X 0) 0 := by simp [H]
  dsimp only [S, γ] at hint hH0
  linarith [hint, hHt, hH0]

private lemma hasDerivAt_sq_real (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
  have h : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := by funext t; ring
  rw [h]
  exact ((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_deriv (by dsimp only [id]; ring)

/-- The stationary classical electromagnetic Hamiltonian `linearPlanarHamiltonian` solves the
semi-discrete Wigner transport PDE `IsFiniteDiffWignerPDESolutionOn` on every time set `I`
when `m ≠ 0`, `ΔP ≠ 0`, and `ΔX ≠ 0`. -/
theorem isFiniteDiffWignerPDESolutionOn_hamiltonian {e m B₀ B₁ E_x E_y hbar ΔP ΔX : ℝ}
    (hm : m ≠ 0) (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0) (I : Set ℝ) :
    IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX
      (fun p x _ ↦ linearPlanarHamiltonian e m E_x E_y p x) I := by
  refine isFiniteDiffWignerPDESolutionOn_iff.mpr ⟨hm, hΔP, hΔX, fun τ _ p x ↦ ?_⟩
  have hdx0 :
      deriv (fun x₀ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 0 x₀)) (x 0) =
        -(e * E_x * x 0) := by
    have hfun :
        (fun x₀ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 0 x₀)) =
          fun x₀ ↦ (p 0 ^ 2 + p 1 ^ 2) / (2 * m) -
            e * (E_x * x₀ ^ 2 + E_y * x 1 ^ 2) / 2 := by
      funext x₀
      simp [linearPlanarHamiltonian_apply]
    have hd : HasDerivAt (fun x₀ : ℝ ↦
        (p 0 ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x₀ ^ 2 + E_y * x 1 ^ 2) / 2)
        (-(e * E_x * x 0)) (x 0) := by
      have hlin := (((hasDerivAt_sq_real (x 0)).const_mul E_x).add
        (hasDerivAt_const (x 0) (E_y * x 1 ^ 2))).const_mul e
      have hdiv :=
        (hasDerivAt_const (x 0) ((p 0 ^ 2 + p 1 ^ 2) / (2 * m))).sub (hlin.div_const 2)
      exact hdiv.congr_deriv (by ring)
    rw [hfun]
    exact hd.deriv
  have hdx1 :
      deriv (fun x₁ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 1 x₁)) (x 1) =
        -(e * E_y * x 1) := by
    have hfun :
        (fun x₁ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 1 x₁)) =
          fun x₁ ↦ (p 0 ^ 2 + p 1 ^ 2) / (2 * m) -
            e * (E_x * x 0 ^ 2 + E_y * x₁ ^ 2) / 2 := by
      funext x₁
      simp [linearPlanarHamiltonian_apply]
    have hd : HasDerivAt (fun x₁ : ℝ ↦
        (p 0 ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x₁ ^ 2) / 2)
        (-(e * E_y * x 1)) (x 1) := by
      have hlin := ((hasDerivAt_const (x 1) (E_x * x 0 ^ 2)).add
        ((hasDerivAt_sq_real (x 1)).const_mul E_y)).const_mul e
      have hdiv :=
        (hasDerivAt_const (x 1) ((p 0 ^ 2 + p 1 ^ 2) / (2 * m))).sub (hlin.div_const 2)
      exact hdiv.congr_deriv (by ring)
    rw [hfun]
    exact hd.deriv
  have hdp0 :
      deriv (fun p₀ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 0 p₀) x) (p 0) =
        p 0 / m := by
    have hfun :
        (fun p₀ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 0 p₀) x) =
          fun p₀ ↦ (p₀ ^ 2 + p 1 ^ 2) / (2 * m) -
            e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2 := by
      funext p₀
      simp [linearPlanarHamiltonian_apply]
    have hd : HasDerivAt (fun p₀ : ℝ ↦
        (p₀ ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2)
        (p 0 / m) (p 0) := by
      have hdiv :=
        (((hasDerivAt_sq_real (p 0)).add (hasDerivAt_const (p 0) (p 1 ^ 2))).div_const
          (2 * m)).sub (hasDerivAt_const (p 0) (e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2))
      exact hdiv.congr_deriv (by ring)
    rw [hfun]
    exact hd.deriv
  have hdp1 :
      deriv (fun p₁ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 1 p₁) x) (p 1) =
        p 1 / m := by
    have hfun :
        (fun p₁ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 1 p₁) x) =
          fun p₁ ↦ (p 0 ^ 2 + p₁ ^ 2) / (2 * m) -
            e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2 := by
      funext p₁
      simp [linearPlanarHamiltonian_apply]
    have hd : HasDerivAt (fun p₁ : ℝ ↦
        (p 0 ^ 2 + p₁ ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2)
        (p 1 / m) (p 1) := by
      have hdiv :=
        (((hasDerivAt_const (p 1) (p 0 ^ 2)).add (hasDerivAt_sq_real (p 1))).div_const
          (2 * m)).sub (hasDerivAt_const (p 1) (e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2))
      exact hdiv.congr_deriv (by ring)
    rw [hfun]
    exact hd.deriv
  have hliouv :
      liouvilleOperator m (linearLorentzForce2D e m B₀ B₁ E_x E_y)
        (fun p x _ ↦ linearPlanarHamiltonian e m E_x E_y p x) p x τ = 0 := by
    rw [liouvilleOperator_def, deriv_const, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hdx0, hdx1, hdp0, hdp1, linearLorentzForce2D_zero, linearLorentzForce2D_one]
    ring
  have hpy2x :
      centralDiffPy2X ΔP ΔX (fun q y ↦ linearPlanarHamiltonian e m E_x E_y q y) p x = 0 := by
    rw [centralDiffPy2X_def]
    let A : (Fin 2 → ℝ) → ℝ := fun q ↦ (q 0 ^ 2 + q 1 ^ 2) / (2 * m)
    let B : (Fin 2 → ℝ) → ℝ := fun y ↦ -(e * (E_x * y 0 ^ 2 + E_y * y 1 ^ 2) / 2)
    have hsep : ∀ q y, linearPlanarHamiltonian e m E_x E_y q y = A q + B y := fun q y ↦ by
      rw [linearPlanarHamiltonian_apply]
      dsimp only [A, B]
      ring
    simp only [hsep]
    ring
  have hpxpyy :
      centralDiffPxPyY ΔP ΔX (fun q y ↦ linearPlanarHamiltonian e m E_x E_y q y) p x = 0 := by
    rw [centralDiffPxPyY_def]
    let A : (Fin 2 → ℝ) → ℝ := fun q ↦ (q 0 ^ 2 + q 1 ^ 2) / (2 * m)
    let B : (Fin 2 → ℝ) → ℝ := fun y ↦ -(e * (E_x * y 0 ^ 2 + E_y * y 1 ^ 2) / 2)
    have hsep : ∀ q y, linearPlanarHamiltonian e m E_x E_y q y = A q + B y := fun q y ↦ by
      rw [linearPlanarHamiltonian_apply]
      dsimp only [A, B]
      ring
    simp only [hsep]
    ring
  rw [hliouv, hpy2x, hpxpyy]
  ring

private lemma liouvilleOperator_eq_fderiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    {p x : Fin 2 → ℝ} {τ : ℝ}
    (hfw : DifferentiableAt ℝ
      (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) ((p, x), τ)) :
    let Φ_fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ → ℝ := fun z ↦ fw z.1.1 z.1.2 z.2
    let L := fderiv ℝ Φ_fw ((p, x), τ)
    liouvilleOperator m F fw p x τ =
      L ((0, 0), 1) +
        ∑ i : Fin 2, (p i / m) * L ((0, Pi.single i 1), 0) +
        ∑ i : Fin 2, F p x i * L ((Pi.single i 1, 0), 0) := by
  intro Φ_fw L
  have hL : HasFDerivAt Φ_fw L ((p, x), τ) := hfw.hasFDerivAt
  have hdt : deriv (fun s ↦ fw p x s) τ = L ((0, 0), 1) := by
    have hc : HasDerivAt (fun s : ℝ ↦ ((p, x), s)) ((0, 0), 1) τ :=
      (hasDerivAt_const τ (p, x)).prodMk (hasDerivAt_id τ)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((p, x), s)) τ hL hc).deriv
  have hdx : ∀ i : Fin 2,
      deriv (fun xᵢ ↦ fw p (Function.update x i xᵢ) τ) (x i) = L ((0, Pi.single i 1), 0) := by
    intro i
    have hc : HasDerivAt (fun xᵢ : ℝ ↦ ((p, Function.update x i xᵢ), τ))
        ((0, Pi.single i 1), 0) (x i) :=
      ((hasDerivAt_const (x i) p).prodMk (hasDerivAt_update_fin2 x i)).prodMk
        (hasDerivAt_const (x i) τ)
    have hL' : HasFDerivAt Φ_fw L ((p, Function.update x i (x i)), τ) := by
      rwa [Function.update_eq_self]
    exact (HasFDerivAt.comp_hasDerivAt
      (f := fun xᵢ : ℝ ↦ ((p, Function.update x i xᵢ), τ)) (x i) hL' hc).deriv
  have hdp : ∀ i : Fin 2,
      deriv (fun pᵢ ↦ fw (Function.update p i pᵢ) x τ) (p i) = L ((Pi.single i 1, 0), 0) := by
    intro i
    have hc : HasDerivAt (fun pᵢ : ℝ ↦ ((Function.update p i pᵢ, x), τ))
        ((Pi.single i 1, 0), 0) (p i) :=
      ((hasDerivAt_update_fin2 p i).prodMk (hasDerivAt_const (p i) x)).prodMk
        (hasDerivAt_const (p i) τ)
    have hL' : HasFDerivAt Φ_fw L ((Function.update p i (p i), x), τ) := by
      rwa [Function.update_eq_self]
    exact (HasFDerivAt.comp_hasDerivAt
      (f := fun pᵢ : ℝ ↦ ((Function.update p i pᵢ, x), τ)) (p i) hL' hc).deriv
  rw [liouvilleOperator_def, hdt]
  simp_rw [hdx, hdp]

private lemma continuous_liouvilleOperator_time {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    (hfw : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    (p x : Fin 2 → ℝ) :
    Continuous (fun τ ↦ liouvilleOperator m F fw p x τ) := by
  let Φ_fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ → ℝ := fun z ↦ fw z.1.1 z.1.2 z.2
  have hfderiv : Continuous (fderiv ℝ Φ_fw) := hfw.continuous_fderiv one_ne_zero
  have hL : Continuous (fun τ : ℝ ↦ fderiv ℝ Φ_fw ((p, x), τ)) :=
    hfderiv.comp (continuous_const.prodMk continuous_id)
  have hveval : ∀ v : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ,
      Continuous (fun τ : ℝ ↦ fderiv ℝ Φ_fw ((p, x), τ) v) :=
    fun v ↦ hL.clm_apply continuous_const
  have hfun : (fun τ ↦ liouvilleOperator m F fw p x τ) =
      fun τ ↦ fderiv ℝ Φ_fw ((p, x), τ) ((0, 0), 1) +
        ∑ i : Fin 2, (p i / m) * fderiv ℝ Φ_fw ((p, x), τ) ((0, Pi.single i 1), 0) +
        ∑ i : Fin 2, F p x i * fderiv ℝ Φ_fw ((p, x), τ) ((Pi.single i 1, 0), 0) := by
    funext τ
    exact liouvilleOperator_eq_fderiv (hfw.differentiable one_ne_zero ((p, x), τ))
  rw [hfun]
  exact ((hveval ((0, 0), 1)).add
    (continuous_sum_finset Finset.univ fun i _ ↦
      continuous_const.mul (hveval ((0, Pi.single i 1), 0)))).add
    (continuous_sum_finset Finset.univ fun i _ ↦
      continuous_const.mul (hveval ((Pi.single i 1, 0), 0)))

/-- Converse characteristic theorem (`\label{eq:fh1}`, Section 2.2.2): any `C¹` function `fw`
satisfying the damped 15-term stencil Fredholm integral equation on `Set.Icc 0 T` (`0 < T`) along
a time-continuous `NewtonianPhaseFlow` of `linearLorentzForce2D` solves
`IsFiniteDiffWignerPDESolutionOn` on `Set.Icc 0 T`. -/
theorem isFiniteDiffWignerPDESolutionOn_of_fredholm
    {e m B₀ B₁ E_x E_y hbar ΔP ΔX T : ℝ}
    (hm : m ≠ 0) (hΔP : ΔP ≠ 0) (hΔX : ΔX ≠ 0) (hT : 0 < T)
    (Φ : NewtonianPhaseFlow m (linearLorentzForce2D e m B₀ B₁ E_x E_y))
    (hflow_t : ∀ t z, Continuous (fun τ ↦ Φ.flow τ t z))
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    (hfw : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    (hsol : ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), ∀ s ∈ Set.Icc (0 : ℝ) T,
      fw z.1 z.2 s =
        Real.exp (-wignerDampingGamma B₁ hbar m e ΔP ΔX * s) * fw₀ (bwFlow Φ 0 z.1 z.2 s) +
          ∫ t' in (0 : ℝ)..s,
            wignerDampingGamma B₁ hbar m e ΔP ΔX *
              Real.exp (-wignerDampingGamma B₁ hbar m e ΔP ΔX * (s - t')) *
              ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 *
                fw (phaseShift1D ΔP (bwFlow Φ t' z.1 z.2 s).1 ij.1)
                  (phaseShift1D ΔX (bwFlow Φ t' z.1 z.2 s).2 ij.2) t') :
    IsFiniteDiffWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar ΔP ΔX fw (Set.Icc 0 T) := by
  refine isFiniteDiffWignerPDESolutionOn_iff.mpr ⟨hm, hΔP, hΔX, ?_⟩
  let γ := wignerDampingGamma B₁ hbar m e ΔP ΔX
  let F := linearLorentzForce2D e m B₀ B₁ E_x E_y
  have hIoo : ∀ τ ∈ Set.Ioo (0 : ℝ) T, ∀ p x : Fin 2 → ℝ,
      liouvilleOperator m F fw p x τ =
        (B₁ * hbar ^ 2 / m) * (e / 12) *
          (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y τ) p x -
            centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y τ) p x) := by
    intro τ hτ p x
    let P : ℝ → (Fin 2 → ℝ) := fun s ↦ (Φ.flow s τ (p, x)).1
    let X : ℝ → (Fin 2 → ℝ) := fun s ↦ (Φ.flow s τ (p, x)).2
    have hPτ : P τ = p := by simp [P, Φ.flow_self]
    have hXτ : X τ = x := by simp [X, Φ.flow_self]
    have hP_cont : Continuous P := continuous_fst.comp (hflow_t τ (p, x))
    have hX_cont : Continuous X := continuous_snd.comp (hflow_t τ (p, x))
    have hFX : Continuous (fun s ↦ F (P s) (X s)) := by
      rw [continuous_pi_iff, Fin.forall_fin_two]
      constructor
      · simp only [F, linearLorentzForce2D_zero]
        fun_prop
      · simp only [F, linearLorentzForce2D_one]
        fun_prop
    have hderiv_pde : HasDerivAt (fun s ↦ fw (P s) (X s) s)
        (liouvilleOperator m F fw p x τ) τ := by
      have hdiff := hfw.differentiable one_ne_zero ((P τ, X τ), τ)
      simpa [hPτ, hXτ] using
        hasDerivAt_fw_along_backwardTrajectory hdiff hP_cont hFX (Φ.isBackward_flow τ (p, x))
    let c₀ : ℝ := fw₀ (Φ.flow 0 τ (p, x))
    let g : ℝ → ℝ := fun t' ↦
      ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 *
        fw (phaseShift1D ΔP (P t') ij.1) (phaseShift1D ΔX (X t') ij.2) t'
    let k : ℝ → ℝ := fun t' ↦ γ * Real.exp (γ * t') * g t'
    let G : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * (c₀ + ∫ t' in (0 : ℝ)..s, k t')
    have hg_cont : Continuous g := by
      refine continuous_sum_finset stencilPairs fun ij _ ↦ continuous_const.mul ?_
      have hshiftP : Continuous (fun t' ↦ phaseShift1D ΔP (P t') ij.1) := by
        refine continuous_pi fun a ↦ ?_
        simp only [phaseShift1D_apply]
        exact ((continuous_apply a).comp hP_cont).add continuous_const
      have hshiftX : Continuous (fun t' ↦ phaseShift1D ΔX (X t') ij.2) := by
        refine continuous_pi fun a ↦ ?_
        simp only [phaseShift1D_apply]
        exact ((continuous_apply a).comp hX_cont).add continuous_const
      exact hfw.continuous.comp ((hshiftP.prodMk hshiftX).prodMk continuous_id)
    have hk_cont : Continuous k :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        hg_cont
    have hbw : ∀ t' s : ℝ, bwFlow Φ t' (P s) (X s) s = (P t', X t') := by
      intro t' s
      rw [bwFlow_def]
      change Φ.flow t' s (Φ.flow s τ (p, x)) = (P t', X t')
      rw [Φ.flow_trans, Prod.mk.eta]
    have hIcc_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, fw (P s) (X s) s = G s := by
      intro s hs
      have hs_eq := hsol (P s, X s) s hs
      have hbw0 : bwFlow Φ 0 (P s) (X s) s = Φ.flow 0 τ (p, x) := by
        rw [hbw 0 s, Prod.mk.eta]
      have hcongr :
          (∫ t' in (0 : ℝ)..s,
            γ * Real.exp (-γ * (s - t')) *
              ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 *
                fw (phaseShift1D ΔP (bwFlow Φ t' (P s) (X s) s).1 ij.1)
                  (phaseShift1D ΔX (bwFlow Φ t' (P s) (X s) s).2 ij.2) t') =
          ∫ t' in (0 : ℝ)..s, Real.exp (-γ * s) * k t' := by
        refine intervalIntegral.integral_congr fun t' _ ↦ ?_
        rw [hbw t' s]
        have hexp_eq : -γ * (s - t') = -γ * s + γ * t' := by ring
        rw [hexp_eq, Real.exp_add]
        dsimp only [g, k]
        ring
      dsimp only [γ] at hcongr
      rw [hs_eq, hbw0, hcongr]
      change Real.exp (-γ * s) * c₀ +
          ∫ t' in (0 : ℝ)..s, Real.exp (-γ * s) * k t' = G s
      rw [intervalIntegral.integral_const_mul]
      dsimp only [G]
      ring
    have hI_deriv : HasDerivAt (fun s ↦ ∫ t' in (0 : ℝ)..s, k t') (k τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        (hk_cont.intervalIntegrable (μ := volume) 0 τ)
        hk_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hk_cont.continuousAt
    have hadd_deriv : HasDerivAt (fun s ↦ c₀ + ∫ t' in (0 : ℝ)..s, k t') (k τ) τ :=
      hI_deriv.const_add c₀
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (Real.exp (-γ * τ) * (-γ)) τ := by
      have hlin : HasDerivAt (fun s ↦ -γ * s) (-γ) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-γ)
      exact hlin.exp
    have hG_deriv : HasDerivAt G (-γ * fw p x τ + γ * g τ) τ := by
      have hτ_eq : fw p x τ = G τ := by
        simpa [hPτ, hXτ] using hIcc_eq τ (Set.Ioo_subset_Icc_self hτ)
      refine (hexp_deriv.mul hadd_deriv).congr_deriv ?_
      have hexp_cancel : Real.exp (-γ * τ) * Real.exp (γ * τ) = 1 := by
        rw [← Real.exp_add, show -γ * τ + γ * τ = 0 by ring, Real.exp_zero]
      have hterm1 :
          Real.exp (-γ * τ) * (-γ) * (c₀ + ∫ t' in (0 : ℝ)..τ, k t') = -γ * fw p x τ := by
        rw [hτ_eq]
        dsimp only [G]
        ring
      have hterm2 : Real.exp (-γ * τ) * k τ = γ * g τ := by
        dsimp only [k]
        calc
          Real.exp (-γ * τ) * (γ * Real.exp (γ * τ) * g τ)
            = γ * (Real.exp (-γ * τ) * Real.exp (γ * τ)) * g τ := by ring
          _ = γ * 1 * g τ := by rw [hexp_cancel]
          _ = γ * g τ := by ring
      rw [hterm1, hterm2]
    have hderiv_int : HasDerivAt (fun s ↦ fw (P s) (X s) s) (-γ * fw p x τ + γ * g τ) τ :=
      hG_deriv.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs ↦
          hIcc_eq s (Set.Ioo_subset_Icc_self hs))
    have hderiv_eq : liouvilleOperator m F fw p x τ = -γ * fw p x τ + γ * g τ :=
      hderiv_pde.unique hderiv_int
    have hgτ : g τ = ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 *
        fw (phaseShift1D ΔP p ij.1) (phaseShift1D ΔX x ij.2) τ := by
      simp only [g, hPτ, hXτ]
    have hred := finiteDiff_wignerRHS_add_gamma_eq_sum_stencil B₁ hbar m e ΔP ΔX
      (fun q y ↦ fw q y τ) p x
    dsimp only [γ] at hderiv_eq hred
    rw [hgτ] at hderiv_eq
    linarith [hderiv_eq, hred]
  intro τ hτ p x
  have heval : ∀ q y : Fin 2 → ℝ, Continuous (fun t ↦ fw q y t) :=
    fun q y ↦ hfw.continuous.comp ((continuous_const (y := (q, y))).prodMk continuous_id)
  have hrhs_cont : Continuous (fun t ↦
      (B₁ * hbar ^ 2 / m) * (e / 12) *
        (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y t) p x -
          centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y t) p x)) := by
    simp only [centralDiffPy2X_def, centralDiffPxPyY_def]
    refine continuous_const.mul (Continuous.sub ?_ ?_)
    · refine (((((((heval _ _).sub (continuous_const.mul (heval _ _))).add
        (heval _ _)).sub (((heval _ _).sub (continuous_const.mul (heval _ _))).add
        (heval _ _)))).div_const _))
    · refine (((((((((heval _ _).sub (heval _ _)).sub (heval _ _)).add
        (heval _ _)).sub ((((heval _ _).sub (heval _ _)).sub (heval _ _)).add
        (heval _ _)))).div_const _)))
  have hclosed : IsClosed {t : ℝ |
      liouvilleOperator m F fw p x t =
        (B₁ * hbar ^ 2 / m) * (e / 12) *
          (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y t) p x -
            centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y t) p x)} :=
    isClosed_eq (continuous_liouvilleOperator_time hfw p x) hrhs_cont
  have hsub : Set.Ioo (0 : ℝ) T ⊆ {t : ℝ |
      liouvilleOperator m F fw p x t =
        (B₁ * hbar ^ 2 / m) * (e / 12) *
          (centralDiffPy2X ΔP ΔX (fun q y ↦ fw q y t) p x -
            centralDiffPxPyY ΔP ΔX (fun q y ↦ fw q y t) p x)} :=
    fun t ht ↦ hIoo t ht p x
  have hmem : τ ∈ closure (Set.Ioo (0 : ℝ) T) := by
    rwa [closure_Ioo hT.ne]
  exact hclosed.closure_subset_iff.mpr hsub hmem

/-- Non-vacuous witness instantiating `linearField_finiteDiff_integralForm_eq` at unit parameters
using the stationary Hamiltonian `linearPlanarHamiltonian` and the global trajectory flow
`linearLorentzPhaseFlow`. -/
theorem linearField_finiteDiff_integralForm_witness :
    let fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
      fun p x _ ↦ linearPlanarHamiltonian 1 1 1 1 p x
    let γ : ℝ := wignerDampingGamma 1 1 1 1 1 1
    ∃ P X : ℝ → (Fin 2 → ℝ),
      IsFiniteDiffWignerPDESolutionOn 1 1 1 1 1 1 1 1 1 fw (Set.uIcc 0 1) ∧
      ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) ∧
      Continuous P ∧ Continuous X ∧
      IsBackwardNewtonianTrajectory 1 (linearLorentzForce2D 1 1 1 1 1 1)
        ![1, 2] ![3, 4] 1 P X ∧
      γ ≠ 0 ∧
      fw ![1, 2] ![3, 4] 1 =
        Real.exp (-γ * 1) * fw (P 0) (X 0) 0 +
          ∫ t' in (0 : ℝ)..1,
            Real.exp (-γ * (1 - t')) *
              (γ * ∑ ij ∈ stencilPairs, wignerStencilAlpha ij.1 ij.2 *
                fw (phaseShift1D 1 (P t') ij.1) (phaseShift1D 1 (X t') ij.2) t') := by
  intro fw γ
  let Φ := linearLorentzPhaseFlow 1 1 1 1 1 1
  let P : ℝ → (Fin 2 → ℝ) := fun τ ↦ (Φ.flow τ 1 (![1, 2], ![3, 4])).1
  let X : ℝ → (Fin 2 → ℝ) := fun τ ↦ (Φ.flow τ 1 (![1, 2], ![3, 4])).2
  have hpde : IsFiniteDiffWignerPDESolutionOn 1 1 1 1 1 1 1 1 1 fw (Set.uIcc 0 1) :=
    isFiniteDiffWignerPDESolutionOn_hamiltonian one_ne_zero one_ne_zero one_ne_zero (Set.uIcc 0 1)
  have hfw : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) := by
    have hp0 : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_fst)
    have hp1 : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_fst)
    have hx0 : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_snd.comp contDiff_fst)
    have hx1 : ContDiff ℝ 1 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_snd.comp contDiff_fst)
    simp only [fw, linearPlanarHamiltonian_apply, one_mul, mul_one]
    exact (((hp0.pow 2).add (hp1.pow 2)).div_const 2).sub
      (((hx0.pow 2).add (hx1.pow 2)).div_const 2)
  have hflow : Continuous (fun τ ↦ Φ.flow τ 1 (![1, 2], ![3, 4])) :=
    continuous_linearLorentzPhaseFlow_traj 1 1 1 1 1 1 1 (![1, 2], ![3, 4])
  have hP : Continuous P := continuous_fst.comp hflow
  have hX : Continuous X := continuous_snd.comp hflow
  have htraj : IsBackwardNewtonianTrajectory 1 (linearLorentzForce2D 1 1 1 1 1 1)
      ![1, 2] ![3, 4] 1 P X := Φ.isBackward_flow 1 (![1, 2], ![3, 4])
  have hγ : γ ≠ 0 := by
    simp only [γ, wignerDampingGamma_def]
    norm_num
  exact ⟨P, X, hpde, hfw, hP, hX, htraj, hγ,
    linearField_finiteDiff_integralForm_eq hpde hfw hP hX htraj⟩

end FiniteDifferenceStencil

/-! ### Fredholm integral equation, resolvent series, adjoint equation, and exchange lemma -/

section FredholmTheory

variable {S : Type*} [MeasurableSpace S]

/-- Predicate stating that `f : S → ℝ` solves the Fredholm integral equation of the second kind
`f(s) = f_i(s) + ∫ K(s, s') f(s') dμ(s')` everywhere on `S` (Appendix B, line 992). -/
def IsFredholmSecondKindSolution (μ : Measure S) (K : S → S → ℝ) (f_i f : S → ℝ) : Prop :=
  ∀ s, f s = f_i s + ∫ s', K s s' * f s' ∂μ

/-- Unfolding equation for `IsFredholmSecondKindSolution`. -/
theorem isFredholmSecondKindSolution_def (μ : Measure S) (K : S → S → ℝ) (f_i f : S → ℝ) :
    IsFredholmSecondKindSolution μ K f_i f =
      ∀ s, f s = f_i s + ∫ s', K s s' * f s' ∂μ := by rfl

@[simp, grind =]
theorem isFredholmSecondKindSolution_iff {μ : Measure S} {K : S → S → ℝ} {f_i f : S → ℝ} :
    IsFredholmSecondKindSolution μ K f_i f ↔
      ∀ s, f s = f_i s + ∫ s', K s s' * f s' ∂μ := by rfl

/-- Predicate stating that `g : S → ℝ` solves the adjoint Fredholm integral equation
`g(s') = g_i(s') + ∫ K(s, s') g(s) dμ(s)` everywhere on `S` (Appendix B, Eq. B.2, line 1001). -/
def IsAdjointFredholmSolution (μ : Measure S) (K : S → S → ℝ) (g_i g : S → ℝ) : Prop :=
  ∀ s', g s' = g_i s' + ∫ s, K s s' * g s ∂μ

/-- Unfolding equation for `IsAdjointFredholmSolution`. -/
theorem isAdjointFredholmSolution_def (μ : Measure S) (K : S → S → ℝ) (g_i g : S → ℝ) :
    IsAdjointFredholmSolution μ K g_i g =
      ∀ s', g s' = g_i s' + ∫ s, K s s' * g s ∂μ := by rfl

@[simp, grind =]
theorem isAdjointFredholmSolution_iff {μ : Measure S} {K : S → S → ℝ} {g_i g : S → ℝ} :
    IsAdjointFredholmSolution μ K g_i g ↔
      ∀ s', g s' = g_i s' + ∫ s, K s s' * g s ∂μ := by rfl

/-- Iterated Liouville–Neumann resolvent terms `f_n` for
`IsFredholmSecondKindSolution`, defined by `f_0 = f_i` and
`f_{n + 1}(s) = ∫ K(s, t₁) f_n(t₁) dμ(t₁)`. -/
noncomputable def fredholmResolventTerm (μ : Measure S) (K : S → S → ℝ) (f_i : S → ℝ) :
    ℕ → S → ℝ
  | 0, s => f_i s
  | n + 1, s => ∫ t₁, K s t₁ * fredholmResolventTerm μ K f_i n t₁ ∂μ

/-- Recursive unfolding equation for `fredholmResolventTerm`. -/
theorem fredholmResolventTerm_def (μ : Measure S) (K : S → S → ℝ) (f_i : S → ℝ)
    (n : ℕ) (s : S) :
    fredholmResolventTerm μ K f_i n s =
      match n with
      | 0 => f_i s
      | m + 1 => ∫ t₁, K s t₁ * fredholmResolventTerm μ K f_i m t₁ ∂μ := by
  cases n <;> rfl

@[simp, grind =]
theorem fredholmResolventTerm_zero (μ : Measure S) (K : S → S → ℝ) (f_i : S → ℝ) (s : S) :
    fredholmResolventTerm μ K f_i 0 s = f_i s := by rfl

@[simp, grind =]
theorem fredholmResolventTerm_succ (μ : Measure S) (K : S → S → ℝ) (f_i : S → ℝ)
    (n : ℕ) (s : S) :
    fredholmResolventTerm μ K f_i (n + 1) s =
      ∫ t₁, K s t₁ * fredholmResolventTerm μ K f_i n t₁ ∂μ := by rfl

/-- Iterated Liouville–Neumann resolvent terms `g_n` for
`IsAdjointFredholmSolution`, defined by `g_0 = g_i` and
`g_{n + 1}(s) = ∫ K(t₁, s) g_n(t₁) dμ(t₁)`. -/
noncomputable def adjointResolventTerm (μ : Measure S) (K : S → S → ℝ) (g_i : S → ℝ) :
    ℕ → S → ℝ
  | 0, s => g_i s
  | n + 1, s => ∫ t₁, K t₁ s * adjointResolventTerm μ K g_i n t₁ ∂μ

/-- Recursive unfolding equation for `adjointResolventTerm`. -/
theorem adjointResolventTerm_def (μ : Measure S) (K : S → S → ℝ) (g_i : S → ℝ)
    (n : ℕ) (s : S) :
    adjointResolventTerm μ K g_i n s =
      match n with
      | 0 => g_i s
      | m + 1 => ∫ t₁, K t₁ s * adjointResolventTerm μ K g_i m t₁ ∂μ := by
  cases n <;> rfl

@[simp, grind =]
theorem adjointResolventTerm_zero (μ : Measure S) (K : S → S → ℝ) (g_i : S → ℝ) (s : S) :
    adjointResolventTerm μ K g_i 0 s = g_i s := by rfl

@[simp, grind =]
theorem adjointResolventTerm_succ (μ : Measure S) (K : S → S → ℝ) (g_i : S → ℝ)
    (n : ℕ) (s : S) :
    adjointResolventTerm μ K g_i (n + 1) s =
      ∫ t₁, K t₁ s * adjointResolventTerm μ K g_i n t₁ ∂μ := by rfl

/-- Liouville–Neumann series solution theorem: if `∑' n, f_n(s)`
converges pointwise and `s' ↦ K s s' * f_n s'` has summable `L¹(μ)` norms for every `s`, then
`s ↦ ∑' n, fredholmResolventTerm μ K f_i n s` solves `IsFredholmSecondKindSolution`. -/
theorem isFredholmSecondKindSolution_tsum_resolvent (μ : Measure S) (K : S → S → ℝ)
    (f_i : S → ℝ)
    (hsum : ∀ s, Summable (fun n ↦ fredholmResolventTerm μ K f_i n s))
    (hint : ∀ s n, Integrable (fun s' ↦ K s s' * fredholmResolventTerm μ K f_i n s') μ)
    (hnorm : ∀ s, Summable (fun n ↦ ∫ s', ‖K s s' * fredholmResolventTerm μ K f_i n s'‖ ∂μ)) :
    IsFredholmSecondKindSolution μ K f_i
      (fun s ↦ ∑' n, fredholmResolventTerm μ K f_i n s) := by
  intro s
  dsimp only
  rw [(hsum s).tsum_eq_zero_add]
  simp only [fredholmResolventTerm_zero, fredholmResolventTerm_succ]
  congr 1
  rw [integral_tsum_of_summable_integral_norm (hint s) (hnorm s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  exact tsum_mul_left

/-- Adjoint Liouville–Neumann series solution theorem: if
`∑' n, g_n(s)` converges pointwise and `s ↦ K s s' * g_n s` has summable `L¹(μ)` norms for every
`s'`, then `s' ↦ ∑' n, adjointResolventTerm μ K g_i n s'` solves `IsAdjointFredholmSolution`. -/
theorem isAdjointFredholmSolution_tsum_resolvent (μ : Measure S) (K : S → S → ℝ)
    (g_i : S → ℝ)
    (hsum : ∀ s, Summable (fun n ↦ adjointResolventTerm μ K g_i n s))
    (hint : ∀ s' n, Integrable (fun s ↦ K s s' * adjointResolventTerm μ K g_i n s) μ)
    (hnorm : ∀ s', Summable (fun n ↦ ∫ s, ‖K s s' * adjointResolventTerm μ K g_i n s‖ ∂μ)) :
    IsAdjointFredholmSolution μ K g_i
      (fun s' ↦ ∑' n, adjointResolventTerm μ K g_i n s') := by
  intro s'
  dsimp only
  rw [(hsum s').tsum_eq_zero_add]
  simp only [adjointResolventTerm_zero, adjointResolventTerm_succ]
  congr 1
  rw [integral_tsum_of_summable_integral_norm (hint s') (hnorm s')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact tsum_mul_left

/-- Fredholm exchange lemma on an `SFinite` measure space: if `f` solves the Fredholm equation
with initial term `f_i`, `g` solves
the adjoint equation with initial term `g_i`, `f * g` is `μ`-integrable, and
`(s, s') ↦ K(s, s') f(s') g(s)` is `(μ × μ)`-integrable, then
`∫ f_i(s) g(s) dμ(s) = ∫ f(s) g_i(s) dμ(s)`. -/
theorem fredholm_exchange_lemma {μ : Measure S} [SFinite μ]
    {K : S → S → ℝ} {f_i f g_i g : S → ℝ}
    (hf : IsFredholmSecondKindSolution μ K f_i f)
    (hg : IsAdjointFredholmSolution μ K g_i g)
    (hfg : Integrable (fun s ↦ f s * g s) μ)
    (hKfg : Integrable (fun p : S × S ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ)) :
    ∫ s, f_i s * g s ∂μ = ∫ s, f s * g_i s ∂μ := by
  have h_lhs : ∀ s, f_i s * g s = f s * g s - ∫ s', K s s' * f s' * g s ∂μ := by
    intro s
    have hfs : f_i s = f s - ∫ s', K s s' * f s' ∂μ := eq_sub_of_add_eq (hf s).symm
    rw [hfs, sub_mul, ← integral_mul_const]
  have h_rhs : ∀ s', f s' * g_i s' = f s' * g s' - ∫ s, K s s' * f s' * g s ∂μ := by
    intro s'
    have hgs : g_i s' = g s' - ∫ s, K s s' * g s ∂μ := eq_sub_of_add_eq (hg s').symm
    have hpull : ∫ s, K s s' * f s' * g s ∂μ = f s' * ∫ s, K s s' * g s ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
    rw [hgs, mul_sub, hpull]
  calc
    ∫ s, f_i s * g s ∂μ
      = ∫ s, (f s * g s - ∫ s', K s s' * f s' * g s ∂μ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall h_lhs)
    _ = (∫ s, f s * g s ∂μ) - ∫ s, (∫ s', K s s' * f s' * g s ∂μ) ∂μ :=
        integral_sub hfg hKfg.integral_prod_left
    _ = (∫ s', f s' * g s' ∂μ) - ∫ s', (∫ s, K s s' * f s' * g s ∂μ) ∂μ := by
        rw [integral_integral_swap hKfg]
    _ = ∫ s', (f s' * g s' - ∫ s, K s s' * f s' * g s ∂μ) ∂μ :=
        (integral_sub hfg hKfg.integral_prod_right).symm
    _ = ∫ s', f s' * g_i s' ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ (h_rhs s').symm)

/-- Pointwise recovery of `f(s₀)` via the adjoint resolvent equation:
if `h` solves the adjoint Fredholm equation with initial term `s' ↦ K s₀ s'`, then
`f s₀ = f_i s₀ + ∫ f_i(s') h(s') dμ(s')`. -/
theorem eval_eq_of_isAdjointFredholmSolution_kernel {μ : Measure S} [SFinite μ]
    {K : S → S → ℝ} {f_i f h : S → ℝ} (s₀ : S)
    (hf : IsFredholmSecondKindSolution μ K f_i f)
    (hh : IsAdjointFredholmSolution μ K (K s₀) h)
    (hfh : Integrable (fun s ↦ f s * h s) μ)
    (hKfh : Integrable (fun p : S × S ↦ K p.1 p.2 * f p.2 * h p.1) (μ.prod μ)) :
    f s₀ = f_i s₀ + ∫ s', f_i s' * h s' ∂μ := by
  rw [fredholm_exchange_lemma hf hh hfh hKfh]
  have hcomm : ∫ s', f s' * K s₀ s' ∂μ = ∫ s', K s₀ s' * f s' ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ mul_comm (f s') (K s₀ s'))
  rw [hcomm, ← hf s₀]

private lemma integral_resolvent_step {μ : Measure S} [SFinite μ]
    {K : S → S → ℝ} {f_i g_i : S → ℝ} {k m : ℕ}
    (hInt : Integrable
      (fun p : S × S ↦ K p.1 p.2 *
        fredholmResolventTerm μ K f_i k p.2 *
        adjointResolventTerm μ K g_i m p.1) (μ.prod μ)) :
    ∫ s, fredholmResolventTerm μ K f_i k s *
        adjointResolventTerm μ K g_i (m + 1) s ∂μ =
      ∫ s, fredholmResolventTerm μ K f_i (k + 1) s *
        adjointResolventTerm μ K g_i m s ∂μ := by
  simp only [fredholmResolventTerm_succ, adjointResolventTerm_succ]
  have h1 : ∀ s, fredholmResolventTerm μ K f_i k s *
      (∫ t₁, K t₁ s * adjointResolventTerm μ K g_i m t₁ ∂μ) =
      ∫ t₁, K t₁ s * fredholmResolventTerm μ K f_i k s *
        adjointResolventTerm μ K g_i m t₁ ∂μ := by
    intro s
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ by ring)
  have h2 : ∀ t₁, (∫ s, K t₁ s * fredholmResolventTerm μ K f_i k s ∂μ) *
      adjointResolventTerm μ K g_i m t₁ =
      ∫ s, K t₁ s * fredholmResolventTerm μ K f_i k s *
        adjointResolventTerm μ K g_i m t₁ ∂μ :=
    fun t₁ ↦ (integral_mul_const _ _).symm
  simp_rw [h1, h2]
  exact (integral_integral_swap hInt).symm

private lemma integral_resolvent_shift {μ : Measure S} [SFinite μ]
    {K : S → S → ℝ} {f_i g_i : S → ℝ} (n : ℕ)
    (hInt : ∀ a b, a + b + 1 = n → Integrable
      (fun p : S × S ↦ K p.1 p.2 *
        fredholmResolventTerm μ K f_i a p.2 *
        adjointResolventTerm μ K g_i b p.1) (μ.prod μ)) :
    ∀ k m, k + m = n →
      ∫ s, fredholmResolventTerm μ K f_i k s *
          adjointResolventTerm μ K g_i m s ∂μ =
        ∫ s, fredholmResolventTerm μ K f_i n s * g_i s ∂μ := by
  intro k m
  induction m generalizing k with
  | zero =>
    intro hkm
    subst hkm
    simp
  | succ m ih =>
    intro hkm
    rw [integral_resolvent_step (hInt k m (by omega))]
    exact ih (k + 1) (by omega)

/-- Term-by-term Liouville–Neumann resolvent duality: for every `n : ℕ`,
`∫ f_i(s) g_n(s) dμ(s) = ∫ f_n(s) g_i(s) dμ(s)` whenever the intermediate product integrands are
`(μ × μ)`-integrable. -/
theorem integral_fredholmResolventTerm_mul_eq_integral_mul_adjointResolventTerm
    {μ : Measure S} [SFinite μ] {K : S → S → ℝ} {f_i g_i : S → ℝ} (n : ℕ)
    (hInt : ∀ k m, k + m + 1 = n → Integrable
      (fun p : S × S ↦ K p.1 p.2 *
        fredholmResolventTerm μ K f_i k p.2 *
        adjointResolventTerm μ K g_i m p.1) (μ.prod μ)) :
    ∫ s, f_i s * adjointResolventTerm μ K g_i n s ∂μ =
      ∫ s, fredholmResolventTerm μ K f_i n s * g_i s ∂μ := by
  simpa using integral_resolvent_shift n hInt 0 n (Nat.zero_add n)

end FredholmTheory

section IntervalFredholm

/-- Specialization of `fredholm_exchange_lemma` to a compact real
interval `Set.Icc a b` equipped with restricted Lebesgue measure. -/
theorem fredholm_exchange_lemma_Icc {a b : ℝ} {K : ℝ → ℝ → ℝ} {f_i f g_i g : ℝ → ℝ}
    (hf : IsFredholmSecondKindSolution (volume.restrict (Set.Icc a b)) K f_i f)
    (hg : IsAdjointFredholmSolution (volume.restrict (Set.Icc a b)) K g_i g)
    (hfg : IntegrableOn (fun s ↦ f s * g s) (Set.Icc a b) volume)
    (hKfg : IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * f p.2 * g p.1)
      (Set.Icc a b ×ˢ Set.Icc a b) volume) :
    ∫ s in Set.Icc a b, f_i s * g s = ∫ s in Set.Icc a b, f s * g_i s := by
  refine fredholm_exchange_lemma hf hg hfg ?_
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hKfg

end IntervalFredholm

end Papers.arxiv_2310_08376
