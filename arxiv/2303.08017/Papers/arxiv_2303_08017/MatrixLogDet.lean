module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Complex Hermitian Log-Determinant Convexity, Matrix Jensen, and Matrix Calculus

This module provides complex Hermitian matrix log-determinant concavity, matrix Jensen's
inequality, real-parameter matrix calculus (`HasDerivAt` for determinant, log-determinant, and
matrix inversion), and difference-of-convex (DC) first-order Taylor lower bounds needed for
C. K. Thomas and W. Saad, *"Reliable Beamforming at Terahertz Bands: Are Causal Representations
the Way Forward?"* (`arXiv:2303.08017v1`).

All results are proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` complex matrix carriers.

## Main declarations

- **Log-determinant concavity and Matrix Jensen's inequality**:
  `Papers.arxiv_2303_08017.posDef_re_det_pos`,
  `Papers.arxiv_2303_08017.posDef_det_eq_ofReal_re`,
  `Papers.arxiv_2303_08017.posDef_isUnit_det`,
  `Papers.arxiv_2303_08017.log_re_det_inv_mul_eq_sub`,
  `Papers.arxiv_2303_08017.log_re_det_le_add_re_trace_inv_mul_sub`,
  `Papers.arxiv_2303_08017.posDef_weighted_sum`,
  `Papers.arxiv_2303_08017.sum_mul_log_re_det_le_log_re_det_sum`,
  `Papers.arxiv_2303_08017.concaveOn_log_re_det_posDef`,
  `Papers.arxiv_2303_08017.expected_log_re_det_inv_mul_le`,
  `Papers.arxiv_2303_08017.concaveOn_log_re_det_signal_posSemidef`.
- **Real-parameter matrix calculus (`HasDerivAt`)**:
  `Papers.arxiv_2303_08017.hasDerivAt_det_of_hasDerivAt`,
  `Papers.arxiv_2303_08017.hasDerivAt_log_re_det_of_hermitian`,
  `Papers.arxiv_2303_08017.hasDerivAt_inv_of_hasDerivAt`.
- **DC convexity and first-order Taylor lower bound for interference log-det ratios**:
  `Papers.arxiv_2303_08017.posSemidef_inv_sub_inv_of_posDef_add`,
  `Papers.arxiv_2303_08017.log_re_det_ratio_ge_firstOrder_taylor`,
  `Papers.arxiv_2303_08017.convexOn_log_re_det_ratio_posSemidef`.

## Source correspondence

- Equation (5), step `(a)` (lines 415–420) ↔
  `Papers.arxiv_2303_08017.sum_mul_log_re_det_le_log_re_det_sum`,
  `Papers.arxiv_2303_08017.expected_log_re_det_inv_mul_le`
- Equation (7),  (lines 435–442) ↔
  `Papers.arxiv_2303_08017.concaveOn_log_re_det_signal_posSemidef`,
  `Papers.arxiv_2303_08017.convexOn_log_re_det_ratio_posSemidef`
- Equation (9),  (lines 459–465) ↔
  `Papers.arxiv_2303_08017.posSemidef_inv_sub_inv_of_posDef_add`,
  `Papers.arxiv_2303_08017.log_re_det_ratio_ge_firstOrder_taylor`
- Theorem 1,  and Equations (8)–(10) (lines 443–470) ↔
  `Papers.arxiv_2303_08017.hasDerivAt_det_of_hasDerivAt`,
  `Papers.arxiv_2303_08017.hasDerivAt_log_re_det_of_hermitian`,
  `Papers.arxiv_2303_08017.hasDerivAt_inv_of_hasDerivAt`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix Set
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.Operator

/-! ### Complex Hermitian Log-Determinant Concavity and Matrix Jensen's Inequality -/

section LogDetConcavity

/-- The real part of the determinant of a complex positive definite matrix is strictly positive. -/
theorem posDef_re_det_pos {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℂ}
    (hA : A.PosDef) : 0 < A.det.re := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- The determinant of a complex positive definite matrix equals the complex coercion of its real
part. -/
theorem posDef_det_eq_ofReal_re {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℂ}
    (hA : A.PosDef) : A.det = (A.det.re : ℂ) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- The determinant of a complex positive definite matrix is a unit in `ℂ`. -/
theorem posDef_isUnit_det {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℂ}
    (hA : A.PosDef) : IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro h0
  have hpos : 0 < A.det.re := posDef_re_det_pos hA
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For complex positive definite matrices `A` and `B`, the log-determinant of `A⁻¹ * B` equals
`log (det B).re - log (det A).re`. -/
theorem log_re_det_inv_mul_eq_sub {r : Type*} [Fintype r] [DecidableEq r] {A B : Matrix r r ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (A⁻¹ * B).det.re = Real.log B.det.re - Real.log A.det.re := by
  have hdet : (A⁻¹ * B).det = ((B.det.re / A.det.re : ℝ) : ℂ) := by
    calc
      (A⁻¹ * B).det = (A.det)⁻¹ * B.det := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      _ = ((A.det.re : ℂ))⁻¹ * (B.det.re : ℂ) := by
        rw [← posDef_det_eq_ofReal_re hA, ← posDef_det_eq_ofReal_re hB]
      _ = ((B.det.re / A.det.re : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, div_eq_inv_mul]
  have hre : (A⁻¹ * B).det.re = B.det.re / A.det.re := by
    rw [hdet, Complex.ofReal_re]
  rw [hre, Real.log_div (posDef_re_det_pos hB).ne' (posDef_re_det_pos hA).ne']

/-- First-order tangent upper bound for complex Hermitian `log det`: for positive definite matrices
`X` and `Y`, `log (det X).re ≤ log (det Y).re + re (tr (Y⁻¹ * (X - Y)))`. -/
theorem log_re_det_le_add_re_trace_inv_mul_sub {r : Type*} [Fintype r] [DecidableEq r]
    {X Y : Matrix r r ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    Real.log X.det.re ≤ Real.log Y.det.re + (Y⁻¹ * (X - Y)).trace.re := by
  have hYinv : Y⁻¹.PosDef := hY.inv
  let R : Matrix r r ℂ := CFC.sqrt Y⁻¹
  let A : Matrix r r ℂ := R * X * R
  have hR_sq : R * R = Y⁻¹ := CFC.sqrt_mul_sqrt_self Y⁻¹ hYinv.posSemidef.nonneg
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y⁻¹)).isHermitian
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have hYinv_det : Y⁻¹.det ≠ 0 := (posDef_isUnit_det hYinv).ne_zero
    apply hYinv_det
    rw [← hR_sq, Matrix.det_mul, h0, mul_zero]
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR_det_ne)
  have hA_pd : A.PosDef := by
    have hA_eq : A = star R * X * R := by
      simp only [A, Matrix.star_eq_conjTranspose, hR_herm.eq]
    rw [hA_eq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hR_unit).mpr hX
  have hA_det : A.det = (Y⁻¹ * X).det := by
    calc
      A.det = R.det * X.det * R.det := by simp only [A, Matrix.det_mul]
      _ = (R * R).det * X.det := by rw [Matrix.det_mul]; ring
      _ = (Y⁻¹ * X).det := by rw [hR_sq, Matrix.det_mul]
  have hA_tr : A.trace = (Y⁻¹ * X).trace := by
    simp only [A]
    rw [Matrix.trace_mul_cycle, hR_sq]
  have hlogA : Real.log A.det.re = ∑ i, Real.log (hA_pd.isHermitian.eigenvalues i) := by
    rw [hA_pd.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact Real.log_prod fun i _ ↦ (hA_pd.eigenvalues_pos i).ne'
  have htrA : A.trace.re = ∑ i, hA_pd.isHermitian.eigenvalues i := by
    rw [hA_pd.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hineq : Real.log A.det.re ≤ A.trace.re - (Fintype.card r : ℝ) := by
    rw [hlogA, htrA]
    calc
      ∑ i, Real.log (hA_pd.isHermitian.eigenvalues i)
          ≤ ∑ i, (hA_pd.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hA_pd.eigenvalues_pos i)
      _ = (∑ i, hA_pd.isHermitian.eigenvalues i) - (Fintype.card r : ℝ) := by
        simp [Finset.sum_sub_distrib]
  have hsub_tr : (Y⁻¹ * (X - Y)).trace.re = A.trace.re - (Fintype.card r : ℝ) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul Y (posDef_isUnit_det hY), Matrix.trace_sub,
      Matrix.trace_one, Complex.sub_re, Complex.natCast_re, ← hA_tr]
  have hlog_eq : Real.log A.det.re = Real.log X.det.re - Real.log Y.det.re := by
    rw [hA_det, log_re_det_inv_mul_eq_sub hY hX]
  linarith

private lemma posSemidef_ofReal_smul {r : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix r r ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  have hsmul : (c : ℂ) • A = c • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hA.smul hc

private lemma posDef_ofReal_smul {r : Type*} {c : ℝ} (hc : 0 < c)
    {A : Matrix r r ℂ} (hA : A.PosDef) : ((c : ℂ) • A).PosDef := by
  have hsmul : (c : ℂ) • A = c • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hA.smul hc

private lemma convex_setOf_posSemidef {m : Type*} :
    Convex ℝ {Q : Matrix m m ℂ | Q.PosSemidef} := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb _
  exact (hQ₁.smul ha).add (hQ₂.smul hb)

/-- A convex combination of complex positive definite matrices with nonnegative real weights summing
to `1` is positive definite. -/
theorem posDef_weighted_sum {Ω r : Type*} [Fintype Ω]
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1)
    {X : Ω → Matrix r r ℂ} (hX : ∀ ω, (X ω).PosDef) :
    (∑ ω, (q ω : ℂ) • X ω).PosDef := by
  classical
  let s : Finset Ω := Finset.univ.filter (fun ω ↦ 0 < q ω)
  have hs_nonempty : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ ω : Ω, q ω = 0 := by
      intro ω
      have hnot : ω ∉ s := by simp [hne]
      have hle : ¬ 0 < q ω := by simpa [s] using hnot
      exact le_antisymm (not_lt.mp hle) (hq ω)
    have hsum0 : ∑ ω, q ω = 0 := Finset.sum_eq_zero (fun ω _ ↦ hzero ω)
    linarith
  have hsum_eq : ∑ ω, (q ω : ℂ) • X ω = ∑ ω ∈ s, (q ω : ℂ) • X ω := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ω _ hnot
    have hle : ¬ 0 < q ω := by simpa [s] using hnot
    have hq0 : q ω = 0 := le_antisymm (not_lt.mp hle) (hq ω)
    simp [hq0]
  rw [hsum_eq]
  refine Matrix.PosDef.finset_sum hs_nonempty ?_
  intro ω hω
  have hpos : 0 < q ω := (Finset.mem_filter.mp hω).2
  exact posDef_ofReal_smul hpos (hX ω)

/-- Complex matrix Jensen's inequality for `log det`: the weighted average of `log (det (X ω)).re`
is bounded above by `log (det (∑ ω, q ω • X ω)).re`. -/
theorem sum_mul_log_re_det_le_log_re_det_sum {Ω r : Type*} [Fintype Ω] [Fintype r]
    [DecidableEq r] {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1)
    {X : Ω → Matrix r r ℂ} (hX : ∀ ω, (X ω).PosDef) :
    ∑ ω, q ω * Real.log (X ω).det.re ≤ Real.log (∑ ω, (q ω : ℂ) • X ω).det.re := by
  let Y : Matrix r r ℂ := ∑ ω, (q ω : ℂ) • X ω
  have hY : Y.PosDef := posDef_weighted_sum hq hsum hX
  have hpt : ∀ ω, q ω * Real.log (X ω).det.re ≤
      q ω * Real.log Y.det.re + q ω * (Y⁻¹ * (X ω - Y)).trace.re := by
    intro ω
    have hle := log_re_det_le_add_re_trace_inv_mul_sub (hX ω) hY
    have hmul := mul_le_mul_of_nonneg_left hle (hq ω)
    linarith
  have hsum_le : ∑ ω, q ω * Real.log (X ω).det.re ≤
      (∑ ω, q ω * Real.log Y.det.re) + ∑ ω, q ω * (Y⁻¹ * (X ω - Y)).trace.re := by
    calc
      ∑ ω, q ω * Real.log (X ω).det.re
          ≤ ∑ ω, (q ω * Real.log Y.det.re + q ω * (Y⁻¹ * (X ω - Y)).trace.re) :=
            Finset.sum_le_sum (fun ω _ ↦ hpt ω)
      _ = (∑ ω, q ω * Real.log Y.det.re) + ∑ ω, q ω * (Y⁻¹ * (X ω - Y)).trace.re :=
            Finset.sum_add_distrib
  have hfirst : ∑ ω, q ω * Real.log Y.det.re = Real.log Y.det.re := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsecond : ∑ ω, q ω * (Y⁻¹ * (X ω - Y)).trace.re = 0 := by
    have hterm : ∀ ω, q ω * (Y⁻¹ * (X ω - Y)).trace.re =
        ((q ω : ℂ) • (Y⁻¹ * (X ω - Y))).trace.re := by
      intro ω
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hterm]
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    have hmat : ∑ ω, (q ω : ℂ) • (Y⁻¹ * (X ω - Y)) = 0 := by
      simp_rw [← Matrix.mul_smul, ← Finset.mul_sum, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hqsumC : (∑ ω, (q ω : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
      rw [hqsumC, one_smul]
      simp [Y]
    rw [hmat, Matrix.trace_zero, Complex.zero_re]
  linarith

/-- The map `A ↦ log (det A).re` is concave on the cone of complex positive definite matrices. -/
theorem concaveOn_log_re_det_posDef {r : Type*} [Fintype r] [DecidableEq r] :
    ConcaveOn ℝ {A : Matrix r r ℂ | A.PosDef} (fun A ↦ Real.log A.det.re) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro X hX Y hY a b ha hb hab
  let q : Bool → ℝ := fun c ↦ if c then a else b
  let M : Bool → Matrix r r ℂ := fun c ↦ if c then X else Y
  have hq : ∀ c, 0 ≤ q c := by
    intro c; cases c <;> simp [q, ha, hb]
  have hsum : ∑ c, q c = 1 := by
    simp [q, hab]
  have hM : ∀ c, (M c).PosDef := by
    intro c
    cases c
    · exact hY
    · exact hX
  have hj := sum_mul_log_re_det_le_log_re_det_sum hq hsum hM
  have hMsum : ∑ c, (q c : ℂ) • M c = a • X + b • Y := by
    simp [q, M]
  have hL : ∑ c, q c * Real.log (M c).det.re = a * Real.log X.det.re + b * Real.log Y.det.re := by
    simp [q, M]
  rw [hL, hMsum] at hj
  simpa [smul_eq_mul] using hj

/-- Matrix Jensen's inequality for expected normalized log-determinant capacities: for positive
definite `R_kbar` and positive semidefinite signal covariance matrices `S ω`,
`∑ ω, q ω * log (det (R_kbar⁻¹ * (S ω + R_kbar))).re` is bounded above by
`log (det (R_kbar⁻¹ * ((∑ ω, q ω • S ω) + R_kbar))).re`. -/
theorem expected_log_re_det_inv_mul_le {Ω r : Type*} [Fintype Ω] [Fintype r] [DecidableEq r]
    {R_kbar : Matrix r r ℂ} (hRbar : R_kbar.PosDef)
    {S : Ω → Matrix r r ℂ} (hS : ∀ ω, (S ω).PosSemidef)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1) :
    ∑ ω, q ω * Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re ≤
      Real.log (R_kbar⁻¹ * ((∑ ω, (q ω : ℂ) • S ω) + R_kbar)).det.re := by
  have hSR : ∀ ω, (S ω + R_kbar).PosDef := fun ω ↦ by
    rw [add_comm]
    exact hRbar.add_posSemidef (hS ω)
  have hSsum_psd : (∑ ω, (q ω : ℂ) • S ω).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix r r ℂ ↦ M.PosSemidef)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero ?_
    intro ω _
    exact posSemidef_ofReal_smul (hq ω) (hS ω)
  have hSsumR : ((∑ ω, (q ω : ℂ) • S ω) + R_kbar).PosDef := by
    rw [add_comm]
    exact hRbar.add_posSemidef hSsum_psd
  have hcomb : ∑ ω, (q ω : ℂ) • (S ω + R_kbar) = (∑ ω, (q ω : ℂ) • S ω) + R_kbar := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hqsumC : (∑ ω, (q ω : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    rw [hqsumC, one_smul]
  have hL : ∑ ω, q ω * Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re =
      (∑ ω, q ω * Real.log (S ω + R_kbar).det.re) - Real.log R_kbar.det.re := by
    have hpt : ∀ ω, q ω * Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re =
        q ω * Real.log (S ω + R_kbar).det.re - q ω * Real.log R_kbar.det.re := by
      intro ω
      rw [log_re_det_inv_mul_eq_sub hRbar (hSR ω), mul_sub]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hL, log_re_det_inv_mul_eq_sub hRbar hSsumR, ← hcomb]
  have hj := sum_mul_log_re_det_le_log_re_det_sum hq hsum hSR
  linarith

/-- For a complex positive definite noise-plus-interference matrix `A` and channel matrix `H`, the
signal log-determinant map `Q ↦ log (det (A⁻¹ * (A + H * Q * Hᴴ))).re` is concave on the positive
semidefinite cone. -/
theorem concaveOn_log_re_det_signal_posSemidef {r m : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] {A : Matrix r r ℂ} (hA : A.PosDef) (H : Matrix r m ℂ) :
    ConcaveOn ℝ {Q : Matrix m m ℂ | Q.PosSemidef}
      (fun Q ↦ Real.log (A⁻¹ * (A + H * Q * Hᴴ)).det.re) := by
  refine ⟨convex_setOf_posSemidef, ?_⟩
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  have hHQ₁ : (H * Q₁ * Hᴴ).PosSemidef := hQ₁.mul_mul_conjTranspose_same H
  have hHQ₂ : (H * Q₂ * Hᴴ).PosSemidef := hQ₂.mul_mul_conjTranspose_same H
  have hA₁ : (A + H * Q₁ * Hᴴ).PosDef := hA.add_posSemidef hHQ₁
  have hA₂ : (A + H * Q₂ * Hᴴ).PosDef := hA.add_posSemidef hHQ₂
  have hQcomb : (a • Q₁ + b • Q₂).PosSemidef := (hQ₁.smul ha).add (hQ₂.smul hb)
  have hAcomb : (A + H * (a • Q₁ + b • Q₂) * Hᴴ).PosDef :=
    hA.add_posSemidef (hQcomb.mul_mul_conjTranspose_same H)
  have hlin : A + H * (a • Q₁ + b • Q₂) * Hᴴ =
      a • (A + H * Q₁ * Hᴴ) + b • (A + H * Q₂ * Hᴴ) := by
    have hA_split : a • A + b • A = A := by
      rw [← add_smul, hab, one_smul]
    calc
      A + H * (a • Q₁ + b • Q₂) * Hᴴ
          = (a • A + b • A) + (a • (H * Q₁ * Hᴴ) + b • (H * Q₂ * Hᴴ)) := by
            rw [hA_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul]
      _ = a • (A + H * Q₁ * Hᴴ) + b • (A + H * Q₂ * Hᴴ) := by
            simp only [smul_add]
            abel
  have hconc := concaveOn_log_re_det_posDef.2 hA₁ hA₂ ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  rw [log_re_det_inv_mul_eq_sub hA hA₁, log_re_det_inv_mul_eq_sub hA hA₂,
    log_re_det_inv_mul_eq_sub hA hAcomb, hlin]
  have hsub : a * Real.log A.det.re + b * Real.log A.det.re = Real.log A.det.re := by
    rw [← add_mul, hab, one_mul]
  linarith

end LogDetConcavity

/-! ### Real-Parameter Matrix Calculus (`HasDerivAt`) -/

section MatrixCalculus

/-- Jacobi's formula along a real-differentiable curve of complex matrices: if `M` has derivative
`M'` at `t₀` and `(M t₀).det` is a unit, then `t ↦ (M t).det` has derivative
`(M t₀).det * ((M t₀)⁻¹ * M').trace` at `t₀`. -/
theorem hasDerivAt_det_of_hasDerivAt {r : Type*} [Fintype r] [DecidableEq r]
    {M : ℝ → Matrix r r ℂ} {M' : Matrix r r ℂ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) (hUnit : IsUnit (M t₀).det) :
    HasDerivAt (fun t ↦ (M t).det) ((M t₀).det * ((M t₀)⁻¹ * M').trace) t₀ := by
  have hF := (Matrix.hasFDerivAt_det hUnit).restrictScalars ℝ
  have hcomp := hF.comp_hasDerivAt t₀ hM
  have hd : (((M t₀).det •
      (⟨Matrix.traceLinearMap r ℂ ℂ, continuous_id.matrix_trace⟩ : Matrix r r ℂ →L[ℂ] ℂ).comp
        (ContinuousLinearMap.mul ℂ (Matrix r r ℂ) (M t₀)⁻¹)).restrictScalars ℝ) M' =
      (M t₀).det * ((M t₀)⁻¹ * M').trace := by
    change (M t₀).det • (Matrix.traceLinearMap r ℂ ℂ ((M t₀)⁻¹ * M')) = _
    simp [smul_eq_mul]
  rw [← hd]
  exact hcomp

/-- Real-parameter derivative of `t ↦ log (det (M t)).re` along a Hermitian matrix curve `M` that is
positive definite at `t₀`. -/
theorem hasDerivAt_log_re_det_of_hermitian {r : Type*} [Fintype r] [DecidableEq r]
    {M : ℝ → Matrix r r ℂ} {M' : Matrix r r ℂ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) (hPD : (M t₀).PosDef) (hHerm : ∀ t, (M t).IsHermitian) :
    HasDerivAt (fun t ↦ Real.log (M t).det.re) (((M t₀)⁻¹ * M').trace.re) t₀ := by
  have hUnit : IsUnit (M t₀).det := posDef_isUnit_det hPD
  have hdet := hasDerivAt_det_of_hasDerivAt hM hUnit
  have hre : HasDerivAt (fun t ↦ (M t).det.re)
      (((M t₀).det * ((M t₀)⁻¹ * M').trace).re) t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hdet
  have hdet_conj : star (M t₀).det = (M t₀).det := by
    rw [← Matrix.det_conjTranspose, (hHerm t₀).eq]
  have him : (M t₀).det.im = 0 := by
    have h := congrArg Complex.im hdet_conj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hpos : 0 < (M t₀).det.re := posDef_re_det_pos hPD
  have hlog := hre.log hpos.ne'
  have hd : ((M t₀).det * ((M t₀)⁻¹ * M').trace).re / (M t₀).det.re =
      ((M t₀)⁻¹ * M').trace.re := by
    rw [Complex.mul_re, him, zero_mul, sub_zero, mul_div_cancel_left₀ _ hpos.ne']
  rw [← hd]
  exact hlog

/-- Real-parameter derivative of matrix inversion along a differentiable curve `M` that is
invertible at `t₀`: `t ↦ (M t)⁻¹` has derivative `-(M t₀)⁻¹ * M' * (M t₀)⁻¹` at `t₀`. -/
theorem hasDerivAt_inv_of_hasDerivAt {r : Type*} [Fintype r] [DecidableEq r]
    {M : ℝ → Matrix r r ℂ} {M' : Matrix r r ℂ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) (hUnit : IsUnit (M t₀).det) :
    HasDerivAt (fun t ↦ (M t)⁻¹) (-(M t₀)⁻¹ * M' * (M t₀)⁻¹) t₀ := by
  have hU : IsUnit (M t₀) := (Matrix.isUnit_iff_isUnit_det (M t₀)).mpr hUnit
  have hF := (Matrix.hasFDerivAt_inv_of_isUnit hU).restrictScalars ℝ
  have hcomp := hF.comp_hasDerivAt t₀ hM
  have hd : ((-ContinuousLinearMap.mulLeftRight ℂ (Matrix r r ℂ)
      (M t₀)⁻¹ (M t₀)⁻¹).restrictScalars ℝ) M' = -(M t₀)⁻¹ * M' * (M t₀)⁻¹ := by
    change -(ContinuousLinearMap.mulLeftRight ℂ (Matrix r r ℂ) (M t₀)⁻¹ (M t₀)⁻¹ M') = _
    rw [ContinuousLinearMap.mulLeftRight_apply, neg_mul, neg_mul]
  rw [← hd]
  exact hcomp

end MatrixCalculus

/-! ### DC Convexity and First-Order Taylor Lower Bound for Interference Log-Det Term -/

section DCConvexity

/-- Operator antitonicity difference: for positive definite `A` and positive semidefinite `S`, the
difference `A⁻¹ - (A + S)⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_sub_inv_of_posDef_add {r : Type*} [Fintype r] [DecidableEq r]
    {A S : Matrix r r ℂ} (hA : A.PosDef) (hS : S.PosSemidef) :
    (A⁻¹ - (A + S)⁻¹).PosSemidef := by
  have hle : A ≤ A + S := by
    rw [Matrix.le_iff]
    simpa [add_sub_cancel_left] using hS
  have hinv_le : (A + S)⁻¹ ≤ A⁻¹ := hA.inv_le_inv hle
  rwa [Matrix.le_iff] at hinv_le

private lemma re_trace_mul_right_hasDerivAt {r : Type*} [Fintype r]
    {F : ℝ → Matrix r r ℂ} {F' E : Matrix r r ℂ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) :
    HasDerivAt (fun t ↦ (F t * E).trace.re) ((F' * E).trace.re) t₀ := by
  let L₁ : Matrix r r ℂ →L[ℂ] Matrix r r ℂ :=
    (ContinuousLinearMap.mul ℂ (Matrix r r ℂ)).flip E
  let L₂ : Matrix r r ℂ →L[ℂ] ℂ :=
    ⟨Matrix.traceLinearMap r ℂ ℂ, continuous_id.matrix_trace⟩
  let L : Matrix r r ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((L₂.comp L₁).restrictScalars ℝ)
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t₀ hF
  have hfun : (fun t ↦ (F t * E).trace.re) = L ∘ F := by
    funext t
    rfl
  have hval : (F' * E).trace.re = L F' := rfl
  rw [hfun, hval]
  exact hcomp

private lemma hasDerivAt_const_add_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s • v) v t := by
  have h : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
  rw [one_smul] at h
  exact h.const_add a

/-- First-order Taylor lower bound for the difference-of-convex interference log-determinant ratio:
for positive definite `A`, positive semidefinite `S`, channel `H`, and positive semidefinite
`Q₀, Q`, the function `Q ↦ log (det ((A + H * Q * Hᴴ)⁻¹ * (A + S + H * Q * Hᴴ))).re` lies above
its first-order Taylor expansion at `Q₀`. -/
theorem log_re_det_ratio_ge_firstOrder_taylor {r m : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] {A S : Matrix r r ℂ} (hA : A.PosDef) (hS : S.PosSemidef)
    (H : Matrix r m ℂ) {Q₀ Q : Matrix m m ℂ} (hQ₀ : Q₀.PosSemidef) (hQ : Q.PosSemidef) :
    Real.log ((A + H * Q₀ * Hᴴ)⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re -
      (Hᴴ * ((A + H * Q₀ * Hᴴ)⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀)).trace.re ≤
      Real.log ((A + H * Q * Hᴴ)⁻¹ * (A + S + H * Q * Hᴴ)).det.re := by
  let A₀ : Matrix r r ℂ := A + H * Q₀ * Hᴴ
  let A₁ : Matrix r r ℂ := A + H * Q * Hᴴ
  let E : Matrix r r ℂ := H * (Q - Q₀) * Hᴴ
  have hA₀ : A₀.PosDef := hA.add_posSemidef (hQ₀.mul_mul_conjTranspose_same H)
  have hA₁ : A₁.PosDef := hA.add_posSemidef (hQ.mul_mul_conjTranspose_same H)
  have hE_herm : E.IsHermitian := by
    change (H * (Q - Q₀) * Hᴴ)ᴴ = H * (Q - Q₀) * Hᴴ
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hQ.isHermitian.eq,
      hQ₀.isHermitian.eq, Matrix.mul_assoc]
  have hA₁_eq : A₀ + E = A₁ := by
    simp only [A₀, A₁, E, Matrix.mul_sub, Matrix.sub_mul]
    abel
  let M : ℝ → Matrix r r ℂ := fun t ↦ A₀ + t • E
  let N : ℝ → Matrix r r ℂ := fun t ↦ M t + S
  have hM_herm : ∀ t : ℝ, (M t).IsHermitian := by
    intro t
    have hsmul : (t • E).IsHermitian := by
      change (t • E)ᴴ = t • E
      rw [Matrix.conjTranspose_smul, star_trivial, hE_herm.eq]
    exact hA₀.isHermitian.add hsmul
  have hN_herm : ∀ t : ℝ, (N t).IsHermitian := fun t ↦ (hM_herm t).add hS.isHermitian
  have hM_pd : ∀ t ∈ Icc (0 : ℝ) 1, (M t).PosDef := by
    intro t ht
    have hMt : M t = (1 - t) • A₀ + t • A₁ := by
      have hE : E = A₁ - A₀ := eq_sub_of_add_eq' hA₁_eq
      simp only [M, hE, sub_smul, one_smul, smul_sub]
      abel
    rw [hMt]
    exact hA₀.one_sub_smul_add_smul hA₁ ht
  have hN_pd : ∀ t ∈ Icc (0 : ℝ) 1, (N t).PosDef := fun t ht ↦ (hM_pd t ht).add_posSemidef hS
  let f : ℝ → ℝ := fun t ↦ Real.log (N t).det.re - Real.log (M t).det.re
  let f' : ℝ → ℝ := fun t ↦ (((N t)⁻¹ - (M t)⁻¹) * E).trace.re
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have hMd : HasDerivAt M E t := hasDerivAt_const_add_real_smul A₀ E t
    have hNd : HasDerivAt N E t := hMd.add_const S
    have hlogN := hasDerivAt_log_re_det_of_hermitian hNd (hN_pd t ht) hN_herm
    have hlogM := hasDerivAt_log_re_det_of_hermitian hMd (hM_pd t ht) hM_herm
    have hsub := hlogN.sub hlogM
    convert hsub using 1
    simp only [f', Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f' ((((M t)⁻¹ * E * (M t)⁻¹ - (N t)⁻¹ * E * (N t)⁻¹) * E).trace.re) t := by
    intro t ht
    have hMd : HasDerivAt M E t := hasDerivAt_const_add_real_smul A₀ E t
    have hNd : HasDerivAt N E t := hMd.add_const S
    have hNinv := hasDerivAt_inv_of_hasDerivAt hNd (posDef_isUnit_det (hN_pd t ht))
    have hMinv := hasDerivAt_inv_of_hasDerivAt hMd (posDef_isUnit_det (hM_pd t ht))
    have hdiff : HasDerivAt (fun s ↦ (N s)⁻¹ - (M s)⁻¹)
        ((M t)⁻¹ * E * (M t)⁻¹ - (N t)⁻¹ * E * (N t)⁻¹) t := by
      have hsub := hNinv.sub hMinv
      have hd : (-(N t)⁻¹ * E * (N t)⁻¹) - (-(M t)⁻¹ * E * (M t)⁻¹) =
          (M t)⁻¹ * E * (M t)⁻¹ - (N t)⁻¹ * E * (N t)⁻¹ := by
        simp only [neg_mul]
        abel
      rw [← hd]
      exact hsub
    exact re_trace_mul_right_hasDerivAt hdiff
  have hf''_nonneg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ (((M t)⁻¹ * E * (M t)⁻¹ - (N t)⁻¹ * E * (N t)⁻¹) * E).trace.re := by
    intro t ht
    let P : Matrix r r ℂ := (M t)⁻¹
    let R : Matrix r r ℂ := (N t)⁻¹
    let D : Matrix r r ℂ := P - R
    have hP_psd : P.PosSemidef := (hM_pd t ht).inv.posSemidef
    have hR_psd : R.PosSemidef := (hN_pd t ht).inv.posSemidef
    have hD_psd : D.PosSemidef := posSemidef_inv_sub_inv_of_posDef_add (hM_pd t ht) hS
    have hEPE_psd : (E * P * E).PosSemidef := by
      have h := hP_psd.mul_mul_conjTranspose_same E
      rwa [hE_herm.eq] at h
    have hEDE_psd : (E * D * E).PosSemidef := by
      have h := hD_psd.mul_mul_conjTranspose_same E
      rwa [hE_herm.eq] at h
    have h1 : 0 ≤ (D * (E * P * E)).trace.re := hD_psd.re_trace_mul_nonneg hEPE_psd
    have h2 : 0 ≤ (R * (E * D * E)).trace.re := hR_psd.re_trace_mul_nonneg hEDE_psd
    have hfact : (P * E * P - R * E * R) * E = D * (E * P * E) + R * (E * D * E) := by
      simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [show (((M t)⁻¹ * E * (M t)⁻¹ - (N t)⁻¹ * E * (N t)⁻¹) * E) =
        D * (E * P * E) + R * (E * D * E) from hfact,
      Matrix.trace_add, Complex.add_re]
    linarith
  have hf'_mono : MonotoneOn f' (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf'_deriv t (interior_subset ht)).deriv]
      exact hf''_nonneg t (interior_subset ht)
  let g : ℝ → ℝ := fun t ↦ f t - f 0 - f' 0 * t
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (f' t - f' 0) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ f' 0 * s) (f' 0) t := by
      simpa using (hasDerivAt_id t).const_mul (f' 0)
    exact ((hf_deriv t ht).sub_const (f 0)).sub hlin
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t (interior_subset ht)).deriv]
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      have htmem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hle : f' 0 ≤ f' t := hf'_mono h0mem htmem htmem.1
      linarith
  have hg01 : g 0 ≤ g 1 := hg_mono (by simp) (by simp) (by norm_num)
  have hf0 : f 0 = Real.log (A₀⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re := by
    have hN0 : N 0 = A + S + H * Q₀ * Hᴴ := by
      simp only [N, M, A₀, zero_smul, add_zero]
      abel
    have hM0 : M 0 = A₀ := by simp [M]
    have hAS₀ : (A + S + H * Q₀ * Hᴴ).PosDef := by
      rw [← hN0]; exact hN_pd 0 (by simp)
    rw [log_re_det_inv_mul_eq_sub hA₀ hAS₀]
    simp [f, hN0, hM0]
  have hf1 : f 1 = Real.log (A₁⁻¹ * (A + S + H * Q * Hᴴ)).det.re := by
    have hM1 : M 1 = A₁ := by simp [M, hA₁_eq]
    have hN1 : N 1 = A + S + H * Q * Hᴴ := by
      simp only [N, hM1, A₁]
      abel
    have hAS₁ : (A + S + H * Q * Hᴴ).PosDef := by
      rw [← hN1]; exact hN_pd 1 (by simp)
    rw [log_re_det_inv_mul_eq_sub hA₁ hAS₁]
    simp [f, hN1, hM1]
  have hf'0 : f' 0 =
      -(Hᴴ * (A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀)).trace.re := by
    have hN0 : N 0 = A + S + H * Q₀ * Hᴴ := by
      simp only [N, M, A₀, zero_smul, add_zero]
      abel
    have hM0 : M 0 = A₀ := by simp [M]
    have htr : (((A + S + H * Q₀ * Hᴴ)⁻¹ - A₀⁻¹) * (H * (Q - Q₀) * Hᴴ)).trace =
        -(Hᴴ * (A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀)).trace := by
      have hneg : (A + S + H * Q₀ * Hᴴ)⁻¹ - A₀⁻¹ = -(A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) := by
        abel
      rw [hneg, Matrix.neg_mul, Matrix.trace_neg]
      congr 1
      calc
        ((A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * (H * (Q - Q₀) * Hᴴ)).trace
            = (((A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀)) * Hᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Hᴴ * ((A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Hᴴ * (A₀⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H * (Q - Q₀)).trace := by
              simp only [Matrix.mul_assoc]
    simp only [f', hN0, hM0, E, htr, Complex.neg_re]
  simp only [g, mul_zero, sub_zero, mul_one] at hg01
  linarith

/-- Convexity of the interference log-determinant ratio on the positive semidefinite cone: for
positive definite `A`, positive semidefinite `S`, and channel `H`, the map
`Q ↦ log (det ((A + H * Q * Hᴴ)⁻¹ * (A + S + H * Q * Hᴴ))).re` is convex on
`{Q | Q.PosSemidef}`. -/
theorem convexOn_log_re_det_ratio_posSemidef {r m : Type*} [Fintype r] [DecidableEq r]
    [Fintype m] {A S : Matrix r r ℂ} (hA : A.PosDef) (hS : S.PosSemidef)
    (H : Matrix r m ℂ) :
    ConvexOn ℝ {Q : Matrix m m ℂ | Q.PosSemidef}
      (fun Q ↦ Real.log ((A + H * Q * Hᴴ)⁻¹ * (A + S + H * Q * Hᴴ)).det.re) := by
  refine ⟨convex_setOf_posSemidef, ?_⟩
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  let Q₀ : Matrix m m ℂ := a • Q₁ + b • Q₂
  have hQ₀ : Q₀.PosSemidef := (hQ₁.smul ha).add (hQ₂.smul hb)
  let G : Matrix m m ℂ := Hᴴ * ((A + H * Q₀ * Hᴴ)⁻¹ - (A + S + H * Q₀ * Hᴴ)⁻¹) * H
  have h1 := log_re_det_ratio_ge_firstOrder_taylor hA hS H hQ₀ hQ₁
  have h2 := log_re_det_ratio_ge_firstOrder_taylor hA hS H hQ₀ hQ₂
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hlin : a * (G * (Q₁ - Q₀)).trace.re + b * (G * (Q₂ - Q₀)).trace.re = 0 := by
    have hsm : ∀ (c : ℝ) (M : Matrix m m ℂ), c * (G * M).trace.re = (G * (c • M)).trace.re := by
      intro c M
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsm a (Q₁ - Q₀), hsm b (Q₂ - Q₀), ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
    have hzero : a • (Q₁ - Q₀) + b • (Q₂ - Q₀) = 0 := by
      have hQ₀sum : a • Q₀ + b • Q₀ = Q₀ := by rw [← add_smul, hab, one_smul]
      calc
        a • (Q₁ - Q₀) + b • (Q₂ - Q₀)
            = (a • Q₁ + b • Q₂) - (a • Q₀ + b • Q₀) := by
              simp only [smul_sub]
              abel
        _ = Q₀ - Q₀ := by rw [hQ₀sum]
        _ = 0 := sub_self Q₀
    rw [hzero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  simp only [smul_eq_mul]
  change Real.log ((A + H * Q₀ * Hᴴ)⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re ≤ _
  have hcomb : a * Real.log ((A + H * Q₀ * Hᴴ)⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re +
      b * Real.log ((A + H * Q₀ * Hᴴ)⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re =
      Real.log ((A + H * Q₀ * Hᴴ)⁻¹ * (A + S + H * Q₀ * Hᴴ)).det.re := by
    rw [← add_mul, hab, one_mul]
  linarith

end DCConvexity

end Papers.arxiv_2303_08017
