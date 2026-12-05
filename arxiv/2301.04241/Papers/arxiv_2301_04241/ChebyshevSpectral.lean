module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2301_04241.Geometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Chebyshev Spectral Interpolation, Calculus, and Open-Curve Filtering

Formalization of §2.3, §2.3.1, §2.5 (Chebyshev filtering), §3.2.1, and §3.3.1 of *A Continuation
Method for Fitting a Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`) in Lean with
standard Lean axioms:

1. **Chebyshev polynomials and practical Lobatto nodes**: trigonometric characterization
   `eval_T_eq_cos_arccos_Icc`, finite expansions `chebyshevExpansion` backed by
   `Polynomial.Chebyshev.chebyshevSeries`, and affine rescaling `cglNodeInterval` /
   `toUnitInterval` / `fromUnitInterval` between `[0, L]` and `[-1, 1]`.
2. **Discrete Chebyshev-Lobatto Transform**: exact transform `discreteChebyshevCoeff`, discrete
   cosine orthogonality at Lobatto nodes via exponential sums on `ZMod (2 * (n - 1))`, exact
   collocation inversion `chebyshevSeries_discreteChebyshevCoeff`, uniqueness
   `discreteChebyshevCoeff_eq_of_collocation`, and counterexamples for the misparenthesized
   boundary-factor formulas in the source.
3. **Chebyshev spectral differentiation and integration**: formal derivative identities for `T_k`,
   the backward-recurrence differentiation operator `chebyshevDiffCoeffs` with exact derivative
   theorem `chebyshevSeries_chebyshevDiffCoeffs`, the spectral integration operator
   `chebyshevIntCoeffs` with exact integral theorem `chebyshevSeries_chebyshevIntCoeffs` (and
   affine `[0, L]` variants), plus counterexamples to the source algorithms.
4. **Cosine-to-Fourier filtering and smooth open-curve reconstruction**: exact cosine-to-Fourier
   identity `chebyshevSeries_cos_two_pi_eq_symm_fourier`, Gaussian spectral filter
   `chebyshevGaussianFilter`, filtered samples `filteredOpenSamples`, `C^∞` curve reconstruction
   `filteredOpenCurve`, and a concrete open-curve benchmark witness.

## Main declarations

- `eval_T_eq_cos_arccos_Icc`, `padFinCoeffs`, `chebyshevExpansion`, `toUnitInterval`,
  `fromUnitInterval`, `cglNodeInterval`, `chebyshevExpansionInterval`.
- `lobattoTrapWeight`, `discreteChebyshevCoeff`, `chebyshevSeries_discreteChebyshevCoeff`,
  `chebyshevExpansion_discreteChebyshevCoeff`, `discreteChebyshevCoeff_eq_of_collocation`.
- `printedChebCoef0`, `printedChebCoef`, `printedChebCoefParensFixed`,
  `erratum_printedChebCoef0_counterexample`, `erratum_printedChebCoef_counterexample`.
- `two_mul_T_eq_derivative_sub`, `two_mul_T_one_eq_derivative`, `T_zero_eq_derivative_T_one`,
  `chebyshevDiffCoeffs`, `hasDerivAt_chebyshevExpansion`, `deriv_chebyshevExpansion`,
  `chebyshevSeries_chebyshevDiffCoeffs`, `hasDerivAt_chebyshevExpansionInterval`,
  `printedChebDiffCoeffs`, `erratum_printedChebDiff_missing_zero_mode`,
  `erratum_printedChebDiff_unnormalized_zero_mode`.
- `two_mul_integral_T`, `integral_T_one`, `integral_T_zero`, `chebyshevIntCoeffs`,
  `chebyshevSeries_chebyshevIntCoeffs`, `integral_chebyshevExpansionInterval`,
  `printedChebIntCoeffs`, `erratum_printedChebInt_counterexample`.
- `symmChebCoeff`, `chebyshevSeries_cos_theta_eq_symm_fourier`,
  `chebyshevSeries_cos_two_pi_eq_symm_fourier`, `chebyshevGaussianFilter`,
  `filteredOpenSamples`, `filteredOpenFunction`, `filteredOpenCurve`,
  `contDiff_filteredOpenCurve`, `parabola_open_chebyshev_witness`.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`):
- §2.3 (lines 705–738): `eval_T_eq_cos_arccos_Icc` (line 719), `chebyshevExpansion` (`eq:cheb1`,
  line 712), `cglNodeInterval` (`eq:chebnodes`, line 735), `discreteChebyshevCoeff` and
  `chebyshevSeries_discreteChebyshevCoeff` (`eq:chebcoefsdef`, line 728).
- §2.3 (lines 741–757): `printedChebCoef0` (`eq:chebcoefs0`, line 743), `printedChebCoef`
  (`eq:chebcoefs`, line 751).
- §2.3.1 (lines 759–819): `two_mul_T_eq_derivative_sub` (line 763), `chebyshevDiffCoeffs` and
  `chebyshevSeries_chebyshevDiffCoeffs` (`eq:chebdiff`, line 777), `two_mul_integral_T`
  (line 787), `chebyshevIntCoeffs` and `chebyshevSeries_chebyshevIntCoeffs` (`eq:chebint`,
  lines 795, 802).
- §2.5 (lines 975–1007): `chebyshevSeries_cos_theta_eq_symm_fourier` (`eq:filtercheb0`, line 989)
  and `chebyshevSeries_cos_two_pi_eq_symm_fourier` (`eq:filtercheb`, line 997).
- §3.2.1 (lines 1086–1106) and §3.3.1 (lines 1165–1201): `cglNodeInterval`, `toUnitInterval`
  (line 1192), `chebyshevGaussianFilter` (lines 1176, 1182), `filteredOpenSamples` (lines 1189,
  1195), and `filteredOpenCurve` (lines 1198–1200).

## Formalization Notes

1. In §2.3 (`eq:chebcoefs0`, line 743, and `eq:chebcoefs`, line 751), the outer parentheses around
   the trapezoidal boundary term close before the interior sum, leaving `1 / (n - 1)` and
   `2 / (n - 1)` unapplied to the interior sum; additionally, `eq:chebcoefs` applies `2 / (n - 1)`
   at `k = n - 1` instead of `1 / (n - 1)`. Formalized in
   `erratum_printedChebCoef0_counterexample` and `erratum_printedChebCoef_counterexample`.
2. In §2.3.1:
   (a) The differentiation loop (lines 780–782) iterates `k = n - 1, ..., 2`, dividing by
   `k - 2 = 0` at `k = 2`, omitting the `k = 1` step needed for mode `0`, and omitting the `1 / 2`
   normalization on mode `0`. Formalized in `erratum_printedChebDiff_missing_zero_mode` and
   `erratum_printedChebDiff_unnormalized_zero_mode`.
   (b) The integration formula (`eq:chebint`, line 805) and loop (lines 810–818) divide by
   `k - 1 = 0` at `k = 1`, and mutating `f̂_1 ← f̂_1 + f̂_0` before the loop causes `f̂_0` to be
   integrated a second time into `f̂_2`. Formalized in `erratum_printedChebInt_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04241

open scoped ContDiff Polynomial

/-! ### Section 1: Chebyshev Polynomials, Finite Expansions, and Rescaled Lobatto Nodes -/

section ChebyshevBasics

/-- Trigonometric characterization of `T_k(x)` on `[-1, 1]`. -/
theorem eval_T_eq_cos_arccos_Icc (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x = Real.cos ((k : ℝ) * Real.arccos x) := by
  simpa using Polynomial.Chebyshev.eval_T_eq_cos_arccos k hx

/-- Extend a finite coefficient vector `c : Fin n → ℝ` to `ℕ → ℝ` by zero outside `Fin n`. -/
def padFinCoeffs {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ := if hk : k < n then c ⟨k, hk⟩ else 0

theorem padFinCoeffs_def {n : ℕ} (c : Fin n → ℝ) :
    padFinCoeffs c = fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0 := by rfl
@[simp, grind =] theorem padFinCoeffs_lt {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    padFinCoeffs c k = c ⟨k, hk⟩ := by simp [padFinCoeffs_def, hk]
@[simp, grind =] theorem padFinCoeffs_ge {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    padFinCoeffs c k = 0 := by simp [padFinCoeffs_def, not_lt.mpr hk]
@[simp] theorem padFinCoeffs_zero (n : ℕ) : padFinCoeffs (0 : Fin n → ℝ) = 0 := by
  ext k; by_cases hk : k < n <;> simp [padFinCoeffs_def, hk]
@[simp] theorem padFinCoeffs_add {n : ℕ} (c₁ c₂ : Fin n → ℝ) :
    padFinCoeffs (c₁ + c₂) = padFinCoeffs c₁ + padFinCoeffs c₂ := by
  ext k; by_cases hk : k < n <;> simp [padFinCoeffs_def, hk]
@[simp] theorem padFinCoeffs_smul {n : ℕ} (α : ℝ) (c : Fin n → ℝ) :
    padFinCoeffs (α • c) = α • padFinCoeffs c := by
  ext k; by_cases hk : k < n <;> simp [padFinCoeffs_def, hk]

/-- Finite Chebyshev expansion of degree at most `n - 1` from `c : Fin n → ℝ`. -/
def chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  Polynomial.Chebyshev.chebyshevSeries (Finset.range n) (padFinCoeffs c) x

theorem chebyshevExpansion_def {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    chebyshevExpansion c x =
      Polynomial.Chebyshev.chebyshevSeries (Finset.range n) (padFinCoeffs c) x := by rfl

theorem chebyshevExpansion_eq_sum {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    chebyshevExpansion c x = ∑ k : Fin n, c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval x := by
  rw [chebyshevExpansion_def, Polynomial.Chebyshev.chebyshevSeries_def,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [padFinCoeffs_lt c k.isLt]

@[simp] theorem chebyshevExpansion_zero (n : ℕ) (x : ℝ) :
    chebyshevExpansion (0 : Fin n → ℝ) x = 0 := by simp [chebyshevExpansion_def]
@[simp] theorem chebyshevExpansion_add {n : ℕ} (c₁ c₂ : Fin n → ℝ) (x : ℝ) :
    chebyshevExpansion (c₁ + c₂) x = chebyshevExpansion c₁ x + chebyshevExpansion c₂ x := by
  simp [chebyshevExpansion_def]
@[simp] theorem chebyshevExpansion_smul {n : ℕ} (α : ℝ) (c : Fin n → ℝ) (x : ℝ) :
    chebyshevExpansion (α • c) x = α * chebyshevExpansion c x := by
  simp [chebyshevExpansion_def]
@[fun_prop] theorem contDiff_chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (chebyshevExpansion c) :=
  Polynomial.Chebyshev.contDiff_chebyshevSeries (Finset.range n) (padFinCoeffs c) m
@[fun_prop] theorem differentiable_chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) :
    Differentiable ℝ (chebyshevExpansion c) :=
  Polynomial.Chebyshev.differentiable_chebyshevSeries (Finset.range n) (padFinCoeffs c)

theorem chebyshevExpansion_eq_iff {n : ℕ} (c₁ c₂ : Fin n → ℝ) :
    (∀ x : ℝ, chebyshevExpansion c₁ x = chebyshevExpansion c₂ x) ↔ c₁ = c₂ := by
  simp only [chebyshevExpansion_def, Polynomial.Chebyshev.chebyshevSeries_eq_iff]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h _ _ ↦ by subst h; rfl⟩
  simpa [padFinCoeffs_lt _ k.isLt] using h k.val (Finset.mem_range.mpr k.isLt)

/-- Affine map sending `[0, L]` to `[-1, 1]`: `t ↦ (2 / L) * t - 1`. -/
def toUnitInterval (L t : ℝ) : ℝ := (2 / L) * t - 1

/-- Affine inverse map sending `[-1, 1]` to `[0, L]`: `s ↦ (L / 2) * (s + 1)`. -/
def fromUnitInterval (L s : ℝ) : ℝ := (L / 2) * (s + 1)

theorem toUnitInterval_def (L t : ℝ) : toUnitInterval L t = (2 / L) * t - 1 := by rfl
theorem fromUnitInterval_def (L s : ℝ) : fromUnitInterval L s = (L / 2) * (s + 1) := by rfl
@[simp, grind =] theorem toUnitInterval_fromUnitInterval {L : ℝ} (hL : L ≠ 0) (s : ℝ) :
    toUnitInterval L (fromUnitInterval L s) = s := by
  rw [toUnitInterval_def, fromUnitInterval_def]; field_simp [hL]; ring
@[simp, grind =] theorem fromUnitInterval_toUnitInterval {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    fromUnitInterval L (toUnitInterval L t) = t := by
  rw [fromUnitInterval_def, toUnitInterval_def]; field_simp [hL]; ring
theorem toUnitInterval_zero (L : ℝ) : toUnitInterval L 0 = -1 := by simp [toUnitInterval_def]
theorem toUnitInterval_right {L : ℝ} (hL : L ≠ 0) : toUnitInterval L L = 1 := by
  rw [toUnitInterval_def]; field_simp [hL]; norm_num

theorem toUnitInterval_mem_Icc_iff {L : ℝ} (hL : 0 < L) {t : ℝ} :
    toUnitInterval L t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc 0 L := by
  rw [Set.mem_Icc, Set.mem_Icc, toUnitInterval_def]; have hL0 : L ≠ 0 := hL.ne'
  constructor
  · rintro ⟨h1, h2⟩; have hid : (L / 2) * ((2 / L) * t) = t := by field_simp [hL0]
    have hle :=
      mul_le_mul_of_nonneg_left (by linarith : (2 / L) * t ≤ 2) (div_nonneg hL.le zero_le_two)
    exact ⟨nonneg_of_mul_nonneg_right (by linarith) (div_pos two_pos hL), by linarith⟩
  · rintro ⟨ht0, htL⟩; have hpos : 0 ≤ 2 / L := div_nonneg zero_le_two hL.le
    have hid : (2 / L) * L = 2 := by field_simp [hL0]
    exact ⟨by nlinarith, by have := mul_le_mul_of_nonneg_left htL hpos; linarith⟩

/-- Practical Chebyshev-Gauss-Lobatto nodes translated to `[0, L]`. -/
def cglNodeInterval (L : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (L / 2) * (Polynomial.Chebyshev.cglNode n j + 1)

@[grind =] theorem cglNodeInterval_apply (L : ℝ) (n : ℕ) (j : Fin n) :
    cglNodeInterval L n j = (L / 2) * (Polynomial.Chebyshev.cglNode n j + 1) := by rfl
@[simp, grind =] theorem toUnitInterval_cglNodeInterval {L : ℝ} (hL : L ≠ 0) (n : ℕ) (j : Fin n) :
    toUnitInterval L (cglNodeInterval L n j) = Polynomial.Chebyshev.cglNode n j :=
  toUnitInterval_fromUnitInterval hL _
theorem cglNodeInterval_zero (L : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    cglNodeInterval L n ⟨0, by omega⟩ = 0 := by
  rw [cglNodeInterval_apply, Polynomial.Chebyshev.cglNode_zero hn]; norm_num
theorem cglNodeInterval_last (L : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    cglNodeInterval L n ⟨n - 1, by omega⟩ = L := by
  rw [cglNodeInterval_apply, Polynomial.Chebyshev.cglNode_last hn]; ring
theorem cglNodeInterval_mem_Icc {L : ℝ} (hL : 0 ≤ L) (n : ℕ) (j : Fin n) :
    cglNodeInterval L n j ∈ Set.Icc 0 L := by
  have hm := Polynomial.Chebyshev.cglNode_mem_Icc n j
  exact ⟨by rw [cglNodeInterval_apply]; nlinarith [hm.1],
    by rw [cglNodeInterval_apply]; nlinarith [hm.2]⟩
theorem strictMono_cglNodeInterval {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (cglNodeInterval L n) := fun _ _ hij ↦ by
  have hlt := Polynomial.Chebyshev.strictMono_cglNode hn hij
  rw [cglNodeInterval_apply, cglNodeInterval_apply]; nlinarith
theorem injective_cglNodeInterval {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (cglNodeInterval L n) := (strictMono_cglNodeInterval hL hn).injective

/-- Finite Chebyshev expansion rescaled to `[0, L]`: `t ↦ chebyshevExpansion c (2t/L - 1)`. -/
def chebyshevExpansionInterval (L : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  chebyshevExpansion c (toUnitInterval L t)
theorem chebyshevExpansionInterval_def (L : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    chebyshevExpansionInterval L c t = chebyshevExpansion c (toUnitInterval L t) := by rfl
@[fun_prop] theorem contDiff_chebyshevExpansionInterval (L : ℝ) {n : ℕ} (c : Fin n → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (chebyshevExpansionInterval L c) :=
  (contDiff_chebyshevExpansion c m).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
@[simp] theorem chebyshevExpansionInterval_cglNodeInterval {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (c : Fin n → ℝ) (j : Fin n) :
    chebyshevExpansionInterval L c (cglNodeInterval L n j) =
      chebyshevExpansion c (Polynomial.Chebyshev.cglNode n j) := by
  rw [chebyshevExpansionInterval_def, toUnitInterval_cglNodeInterval hL]

end ChebyshevBasics

/-! ### Section 2: Discrete Chebyshev-Lobatto Transform & Collocation Inversion -/

section DiscreteChebyshevTransform

/-- Trapezoidal-Lobatto quadrature weight on `Fin n`: `1 / 2` at endpoints, `1` inside. -/
def lobattoTrapWeight (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 1
theorem lobattoTrapWeight_def (n : ℕ) (i : Fin n) :
    lobattoTrapWeight n i = if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 1 := by rfl
@[simp, grind =] theorem lobattoTrapWeight_zero {n : ℕ} (hn : 1 ≤ n) :
    lobattoTrapWeight n ⟨0, hn⟩ = 1 / 2 := by simp [lobattoTrapWeight_def]
@[simp, grind =] theorem lobattoTrapWeight_last {n : ℕ} (hn : 1 ≤ n) :
    lobattoTrapWeight n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 / 2 := by
  simp [lobattoTrapWeight_def]
@[simp, grind =] theorem lobattoTrapWeight_interior {n : ℕ} {i : Fin n}
    (hi0 : 0 < i.val) (hiN : i.val < n - 1) : lobattoTrapWeight n i = 1 := by
  simp [lobattoTrapWeight_def, hi0.ne', hiN.ne]

/-- Exact Discrete Chebyshev-Lobatto Transform (`eq:chebcoefsdef`, line 728 of `test131.tex`). -/
def discreteChebyshevCoeff {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  (if k.val = 0 ∨ k.val = n - 1 then 1 / ((n : ℝ) - 1) else 2 / ((n : ℝ) - 1)) *
    ((1 / 2 : ℝ) * (f ⟨0, by omega⟩ * (-1 : ℝ) ^ k.val + f ⟨n - 1, by omega⟩) +
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
        f i * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i))

theorem discreteChebyshevCoeff_def {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (k : Fin n) :
    discreteChebyshevCoeff hn f k =
      (if k.val = 0 ∨ k.val = n - 1 then 1 / ((n : ℝ) - 1) else 2 / ((n : ℝ) - 1)) *
        ((1 / 2 : ℝ) * (f ⟨0, by omega⟩ * (-1 : ℝ) ^ k.val + f ⟨n - 1, by omega⟩) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
            f i * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval
              (Polynomial.Chebyshev.cglNode n i)) := by rfl

private lemma sum_lobatto_split {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, lobattoTrapWeight n i * g i =
      (1 / 2 : ℝ) * (g ⟨0, by omega⟩ + g ⟨n - 1, by omega⟩) +
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
          g i := by
  let i₀ : Fin n := ⟨0, by omega⟩; let iN : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1)
  have hi_ne : i₀ ≠ iN := fun h ↦ by have := congrArg Fin.val h; simp [i₀, iN] at this; omega
  have huniv : (Finset.univ : Finset (Fin n)) = insert i₀ (insert iN S) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_filter, true_and, true_iff]
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · rcases lt_trichotomy i.val (n - 1) with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hpos, hlt⟩)
      · exact Or.inr (Or.inl (Fin.ext heq))
      · omega
  have hsum : ∑ i : Fin n, lobattoTrapWeight n i * g i =
      ∑ i ∈ insert i₀ (insert iN S), lobattoTrapWeight n i * g i := by rw [← huniv]
  rw [hsum, Finset.sum_insert (by simp [S, i₀, hi_ne]), Finset.sum_insert (by simp [S, iN])]
  have hS : ∑ i ∈ S, lobattoTrapWeight n i * g i = ∑ i ∈ S, g i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hm := (Finset.mem_filter.mp hi).2; rw [lobattoTrapWeight_interior hm.1 hm.2, one_mul]
  rw [lobattoTrapWeight_zero (by omega), lobattoTrapWeight_last (by omega), hS]; ring

theorem discreteChebyshevCoeff_eq_sum_lobattoTrapWeight {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → ℝ) (k : Fin n) :
    discreteChebyshevCoeff hn f k =
      (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n k *
        ∑ i : Fin n, lobattoTrapWeight n i * f i *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) := by
  have hscale :
      (if k.val = 0 ∨ k.val = n - 1 then 1 / ((n : ℝ) - 1) else 2 / ((n : ℝ) - 1)) =
        (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n k := by
    rw [lobattoTrapWeight_def]; split_ifs <;> ring
  rw [discreteChebyshevCoeff_def, hscale]; congr 1; simp_rw [mul_assoc]
  rw [sum_lobatto_split hn (fun i ↦ f i *
    (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)),
    Polynomial.Chebyshev.cglNode_zero hn, Polynomial.Chebyshev.T_eval_neg_one_nat,
    Polynomial.Chebyshev.cglNode_last hn, Polynomial.Chebyshev.T_eval_one]; ring

private lemma eval_T_cglNode_eq_negOnePow_mul_cos {n : ℕ} (hn : 2 ≤ n) (k j : Fin n) :
    (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) =
      (-1 : ℝ) ^ k.val * Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) := by
  have hcos : Polynomial.Chebyshev.cglNode n j =
      Real.cos (Real.pi - (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) := by
    rw [Polynomial.Chebyshev.cglNode_of_two_le hn, Real.cos_pi_sub]; ring_nf
  rw [hcos, Polynomial.Chebyshev.T_real_cos,
    show ((k.val : ℤ) : ℝ) * (Real.pi - (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) =
      (k.val : ℝ) * Real.pi - (k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1) by
      push_cast; ring,
    Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero, mul_comm]

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (m : ZMod N) :
    ∑ r : ZMod N, ZMod.stdAddChar (r * m) = if m = 0 then (N : ℂ) else 0 := by
  split_ifs with hm
  · simp [hm, ZMod.card]
  · simp_rw [mul_comm _ m]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hm)

private lemma finEquiv_toEquiv_apply {N : ℕ} [NeZero N] (j : Fin N) :
    (ZMod.finEquiv N).toEquiv j = (j.val : ZMod N) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ r =>
    change (j : ZMod (r + 1)) = (j.val : ZMod (r + 1))
    apply Fin.ext; exact (Nat.mod_eq_of_lt j.isLt).symm

private lemma sum_lobatto_cos_eq_ite {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    ∑ k : Fin (M + 1), lobattoTrapWeight (M + 1) k *
        Real.cos ((k.val : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)) =
      if (2 * M : ℤ) ∣ m then (M : ℝ) else 0 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0C : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLHS :
      (2 * ∑ k : Fin (M + 1), lobattoTrapWeight (M + 1) k *
          Real.cos ((k.val : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)) : ℂ) =
        (1 : ℂ) + (-1 : ℂ) ^ m + ∑ k ∈ Finset.Ico 1 M,
          (Complex.exp (Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) +
            Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ))) := by
    have hsplit := sum_lobatto_split (n := M + 1) (by omega)
      (fun k ↦ Real.cos ((k.val : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)))
    have hcosM : Real.cos (((M : ℕ) : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)) = (-1 : ℝ) ^ m := by
      rw [show (M : ℝ) * (m : ℝ) * Real.pi / (M : ℝ) = (m : ℝ) * Real.pi by field_simp [hM0],
        Real.cos_int_mul_pi]
    have hIco : ∑ k ∈ (Finset.univ : Finset (Fin (M + 1))).filter (fun k ↦ 0 < k.val ∧ k.val < M),
          Real.cos ((k.val : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)) =
        ∑ k ∈ Finset.Ico 1 M, Real.cos ((k : ℝ) * (m : ℝ) * Real.pi / (M : ℝ)) :=
      Finset.sum_bij (fun k _ ↦ k.val)
        (fun _ hk ↦ Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := Finset.mem_Ico.mp hk; dsimp; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Nat.add_sub_cancel] at hsplit
    rw [hcosM, hIco] at hsplit; rw [hsplit]; push_cast
    rw [mul_add, show (2 : ℂ) * ((1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ m)) = 1 + (-1 : ℂ) ^ m by ring,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 2 <;> ring
  have hRHS :
      ∑ r : ZMod (2 * M), ZMod.stdAddChar (r * (m : ZMod (2 * M))) =
        (1 : ℂ) + (-1 : ℂ) ^ m + ∑ k ∈ Finset.Ico 1 M,
          (Complex.exp (Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) +
            Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ))) := by
    have hrange : ∑ r : ZMod (2 * M), ZMod.stdAddChar (r * (m : ZMod (2 * M))) =
        ∑ r ∈ Finset.range (2 * M), ZMod.stdAddChar ((r : ZMod (2 * M)) * (m : ZMod (2 * M))) := by
      rw [← Equiv.sum_comp (ZMod.finEquiv (2 * M)).toEquiv
          (fun r : ZMod (2 * M) ↦ ZMod.stdAddChar (r * (m : ZMod (2 * M))))]
      simp_rw [finEquiv_toEquiv_apply]
      exact Fin.sum_univ_eq_sum_range
        (fun r ↦ ZMod.stdAddChar ((r : ZMod (2 * M)) * (m : ZMod (2 * M)))) _
    have hsr : Finset.range (2 * M) =
        insert 0 (insert M (Finset.Ico 1 M ∪ Finset.Ico (M + 1) (2 * M))) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hrange, hsr, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1 h2; omega)]
    have h0 : ZMod.stdAddChar (((0 : ℕ) : ZMod (2 * M)) * (m : ZMod (2 * M))) = 1 := by simp
    have hM_term : ZMod.stdAddChar ((M : ZMod (2 * M)) * (m : ZMod (2 * M))) = (-1 : ℂ) ^ m := by
      rw [show (M : ZMod (2 * M)) * (m : ZMod (2 * M)) = (((M : ℤ) * m : ℤ) : ZMod (2 * M)) by
          push_cast; rfl,
        ZMod.stdAddChar_coe,
        show 2 * (Real.pi : ℂ) * Complex.I * (((M : ℤ) * m : ℤ) : ℂ) / ((2 * M : ℕ) : ℂ) =
          (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hM0C],
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hpair : ∑ k ∈ Finset.Ico (M + 1) (2 * M),
          ZMod.stdAddChar ((k : ZMod (2 * M)) * (m : ZMod (2 * M))) =
        ∑ k ∈ Finset.Ico 1 M,
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) := by
      refine Finset.sum_bij (fun r _ ↦ 2 * M - r)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun k hk ↦ ⟨2 * M - k, by rw [Finset.mem_Ico] at hk ⊢; omega, by
          rw [Finset.mem_Ico] at hk; omega⟩)
        (fun r hr ↦ ?_)
      rw [Finset.mem_Ico] at hr
      have hzero : (((2 * (M : ℤ) : ℤ) : ZMod (2 * M))) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by omega⟩
      have hz : ((r : ZMod (2 * M)) * (m : ZMod (2 * M))) =
          (((-(((2 * M - r : ℕ) : ℤ) * m) : ℤ)) : ZMod (2 * M)) := by
        push_cast [Nat.cast_sub (by omega : r ≤ 2 * M)]
        calc (r : ZMod (2 * M)) * (m : ZMod (2 * M))
            = (r : ZMod (2 * M)) * (m : ZMod (2 * M)) -
                ((2 * (M : ℤ) : ℤ) : ZMod (2 * M)) * (m : ZMod (2 * M)) := by
              rw [hzero, zero_mul, sub_zero]
          _ = _ := by push_cast; ring
      rw [hz, ZMod.stdAddChar_coe]; congr 1; push_cast; field_simp [hM0C]
    have hpos : ∑ k ∈ Finset.Ico 1 M, ZMod.stdAddChar ((k : ZMod (2 * M)) * (m : ZMod (2 * M))) =
        ∑ k ∈ Finset.Ico 1 M, Complex.exp (Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show (k : ZMod (2 * M)) * (m : ZMod (2 * M)) = (((k : ℤ) * m : ℤ) : ZMod (2 * M)) by
            push_cast; rfl, ZMod.stdAddChar_coe]
        congr 1; push_cast; field_simp [hM0C]
    rw [h0, hM_term, hpair, hpos, ← Finset.sum_add_distrib]; ring
  have hC := hLHS.trans hRHS.symm
  rw [sum_stdAddChar_mul_eq_ite] at hC; simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hC
  rw [show ((2 * M : ℕ) : ℤ) = 2 * (M : ℤ) by push_cast; rfl] at hC
  have hre2 (x : ℝ) : ((2 : ℂ) * (x : ℂ)).re = 2 * x := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hd : (2 * M : ℤ) ∣ m
  · simp only [hd, ↓reduceIte] at hC ⊢
    have hR := congrArg Complex.re hC; rw [hre2] at hR
    have hre_rhs : ((2 * M : ℕ) : ℂ).re = 2 * (M : ℝ) := by simp
    rw [hre_rhs] at hR; linarith
  · simp only [hd, ↓reduceIte] at hC ⊢
    have hR := congrArg Complex.re hC; rw [hre2] at hR; simp at hR; linarith

private lemma sum_lobatto_cos_mul_cos {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    ∑ k : Fin n, lobattoTrapWeight n k *
        Real.cos ((k.val : ℝ) * (i.val : ℝ) * Real.pi / ((n : ℝ) - 1)) *
        Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) =
      if i = j then
        if i.val = 0 ∨ i.val = n - 1 then (n : ℝ) - 1 else ((n : ℝ) - 1) / 2
      else 0 := by
  let M : ℕ := n - 1; have hM : 1 ≤ M := by omega
  have hMcast : (M : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  let e : Fin (M + 1) ≃ Fin n := finCongr (by omega)
  have hsum :
      ∑ k : Fin n, lobattoTrapWeight n k *
          Real.cos ((k.val : ℝ) * (i.val : ℝ) * Real.pi / ((n : ℝ) - 1)) *
          Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) =
        (1 / 2 : ℝ) *
          (∑ k : Fin (M + 1), lobattoTrapWeight (M + 1) k *
              Real.cos ((k.val : ℝ) * (((i.val : ℤ) + j.val : ℤ) : ℝ) * Real.pi / (M : ℝ)) +
            ∑ k : Fin (M + 1), lobattoTrapWeight (M + 1) k *
              Real.cos ((k.val : ℝ) * (((i.val : ℤ) - j.val : ℤ) : ℝ) * Real.pi / (M : ℝ))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hew : lobattoTrapWeight n (e k) = lobattoTrapWeight (M + 1) k := by
      simp [lobattoTrapWeight_def, e, show n = M + 1 by omega]
    rw [hew, show ((e k).val : ℝ) = (k.val : ℝ) by simp [e], ← hMcast]
    have ha : (k.val : ℝ) * (((i.val : ℤ) + j.val : ℤ) : ℝ) * Real.pi / (M : ℝ) =
        (k.val : ℝ) * (i.val : ℝ) * Real.pi / (M : ℝ) +
          (k.val : ℝ) * (j.val : ℝ) * Real.pi / (M : ℝ) := by push_cast; ring
    have hs : (k.val : ℝ) * (((i.val : ℤ) - j.val : ℤ) : ℝ) * Real.pi / (M : ℝ) =
        (k.val : ℝ) * (i.val : ℝ) * Real.pi / (M : ℝ) -
          (k.val : ℝ) * (j.val : ℝ) * Real.pi / (M : ℝ) := by push_cast; ring
    rw [ha, hs, Real.cos_add, Real.cos_sub]; ring
  rw [hsum, sum_lobatto_cos_eq_ite hM, sum_lobatto_cos_eq_ite hM, ← hMcast]
  have hd_sub : (2 * M : ℤ) ∣ ((i.val : ℤ) - j.val) ↔ i = j := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hi : i.val ≤ M := by omega
    have hj : j.val ≤ M := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; exact Fin.ext (by omega)
  have hd_add : (2 * M : ℤ) ∣ ((i.val : ℤ) + j.val) ↔
      i = j ∧ (i.val = 0 ∨ i.val = n - 1) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨h, hbd⟩ ↦ ?_⟩
    · have hi : i.val ≤ M := by omega
      have hj : j.val ≤ M := by omega
      have h0 : 0 ≤ q := by nlinarith
      have h1 : q ≤ 1 := by nlinarith
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact ⟨Fin.ext (by omega), Or.inl (by omega)⟩
      · exact ⟨Fin.ext (by omega), Or.inr (by omega)⟩
    · subst h; rcases hbd with h0 | hN
      · simp [h0]
      · exact ⟨1, by omega⟩
  split_ifs <;> simp_all <;> ring

/-- Discrete orthogonality of Chebyshev polynomials at the CGL nodes under `lobattoTrapWeight`. -/
theorem sum_lobatto_T_cglNode_mul {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    ∑ k : Fin n, lobattoTrapWeight n k *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) =
      if i = j then
        if i.val = 0 ∨ i.val = n - 1 then (n : ℝ) - 1 else ((n : ℝ) - 1) / 2
      else 0 := by
  have heq :
      ∑ k : Fin n, lobattoTrapWeight n k *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) =
        ∑ k : Fin n, lobattoTrapWeight n k *
          Real.cos ((k.val : ℝ) * (i.val : ℝ) * Real.pi / ((n : ℝ) - 1)) *
          Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_T_cglNode_eq_negOnePow_mul_cos hn k i, eval_T_cglNode_eq_negOnePow_mul_cos hn k j]
    have hsq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc lobattoTrapWeight n k *
          ((-1 : ℝ) ^ k.val * Real.cos ((k.val : ℝ) * (i.val : ℝ) * Real.pi / ((n : ℝ) - 1))) *
          ((-1 : ℝ) ^ k.val * Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)))
        = lobattoTrapWeight n k * ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) *
            Real.cos ((k.val : ℝ) * (i.val : ℝ) * Real.pi / ((n : ℝ) - 1)) *
            Real.cos ((k.val : ℝ) * (j.val : ℝ) * Real.pi / ((n : ℝ) - 1)) := by ring
      _ = _ := by rw [hsq, mul_one]
  rw [heq, sum_lobatto_cos_mul_cos hn i j]

private lemma sum_lobatto_T_swap {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n, (2 / ((n : ℝ) - 1) * lobattoTrapWeight n k *
        ∑ j : Fin n, lobattoTrapWeight n j * g j *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j)) *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) = g i := by
  have hs1 : ∀ k : Fin n, (2 / ((n : ℝ) - 1) * lobattoTrapWeight n k *
        ∑ j : Fin n, lobattoTrapWeight n j * g j *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j)) *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) =
      ∑ j : Fin n, (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n j * g j * (lobattoTrapWeight n k *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)) :=
    fun k ↦ by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hs1]; rw [Finset.sum_comm]
  have hs2 : ∀ j : Fin n, ∑ k : Fin n, (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n j * g j *
        (lobattoTrapWeight n k *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)) =
      (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n j * g j * ∑ k : Fin n, lobattoTrapWeight n k *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n j) *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) :=
    fun j ↦ (Finset.mul_sum ..).symm
  simp_rw [hs2, sum_lobatto_T_cglNode_mul hn]; rw [Finset.sum_eq_single i]
  · have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
    simp only [↓reduceIte]
    by_cases hbd : i.val = 0 ∨ i.val = n - 1 <;>
      simp [lobattoTrapWeight_def, hbd] <;> field_simp [hn1]
  · intro j _ hji; simp [hji]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Exact collocation inversion for the Discrete Chebyshev Transform (`eq:chebcoefsdef`). -/
theorem chebyshevSeries_discreteChebyshevCoeff {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (i : Fin n) :
    Polynomial.Chebyshev.chebyshevSeries (Finset.range n)
      (padFinCoeffs (discreteChebyshevCoeff hn f)) (Polynomial.Chebyshev.cglNode n i) = f i := by
  change chebyshevExpansion (discreteChebyshevCoeff hn f) (Polynomial.Chebyshev.cglNode n i) = f i
  rw [chebyshevExpansion_eq_sum]; simp_rw [discreteChebyshevCoeff_eq_sum_lobattoTrapWeight hn f]
  exact sum_lobatto_T_swap hn f i

theorem chebyshevExpansion_discreteChebyshevCoeff {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (i : Fin n) :
    chebyshevExpansion (discreteChebyshevCoeff hn f) (Polynomial.Chebyshev.cglNode n i) = f i :=
  chebyshevSeries_discreteChebyshevCoeff hn f i

theorem chebyshevExpansionInterval_discreteChebyshevCoeff {L : ℝ} (hL : L ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (f : Fin n → ℝ) (i : Fin n) :
    chebyshevExpansionInterval L (discreteChebyshevCoeff hn f) (cglNodeInterval L n i) = f i := by
  rw [chebyshevExpansionInterval_cglNodeInterval hL, chebyshevExpansion_discreteChebyshevCoeff]

/-- Uniqueness of Chebyshev collocation coefficients at CGL nodes (`eq:chebcoefsdef`). -/
theorem discreteChebyshevCoeff_eq_of_collocation {n : ℕ} (hn : 2 ≤ n) (f c : Fin n → ℝ)
    (hcol : ∀ i : Fin n, chebyshevExpansion c (Polynomial.Chebyshev.cglNode n i) = f i) :
    c = discreteChebyshevCoeff hn f := by
  ext m
  have h1 : discreteChebyshevCoeff hn f m = (2 / ((n : ℝ) - 1)) * lobattoTrapWeight n m *
      ∑ i : Fin n, lobattoTrapWeight n i *
        chebyshevExpansion c (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) := by
    rw [discreteChebyshevCoeff_eq_sum_lobattoTrapWeight]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol i]
  rw [h1]; simp_rw [chebyshevExpansion_eq_sum]
  have hs1 : ∀ i : Fin n, lobattoTrapWeight n i * (∑ k : Fin n, c k *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)) *
      (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) =
      ∑ k : Fin n, c k * (lobattoTrapWeight n i *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)) :=
    fun i ↦ by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hs1]; rw [Finset.sum_comm]
  have hs2 : ∀ k : Fin n, ∑ i : Fin n, c k * (lobattoTrapWeight n i *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)) =
      c k * ∑ i : Fin n, lobattoTrapWeight n i *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) :=
    fun k ↦ (Finset.mul_sum ..).symm
  have hTorth : ∀ k : Fin n, ∑ i : Fin n, lobattoTrapWeight n i *
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
        (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) =
      if k = m then
        if m.val = 0 ∨ m.val = n - 1 then (n : ℝ) - 1 else ((n : ℝ) - 1) / 2
      else 0 := fun k ↦ by
    have heq : ∑ i : Fin n, lobattoTrapWeight n i *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) *
          (Polynomial.Chebyshev.T ℝ (m.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i) =
        (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ m.val * ∑ i : Fin n, lobattoTrapWeight n i *
          Real.cos ((i.val : ℝ) * (k.val : ℝ) * Real.pi / ((n : ℝ) - 1)) *
          Real.cos ((i.val : ℝ) * (m.val : ℝ) * Real.pi / ((n : ℝ) - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_T_cglNode_eq_negOnePow_mul_cos hn k i, eval_T_cglNode_eq_negOnePow_mul_cos hn m i]
      ring_nf
    rw [heq, sum_lobatto_cos_mul_cos hn k m]
    by_cases hkm : k = m
    · subst hkm; have hsq : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      simp [hsq]
    · simp [hkm]
  simp_rw [hs2, hTorth]; rw [Finset.sum_eq_single m]
  · have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
    simp only [↓reduceIte]; by_cases hbd : m.val = 0 ∨ m.val = n - 1 <;>
      simp [lobattoTrapWeight_def, hbd] <;> field_simp [hn1]
  · intro k _ hkm; simp [hkm]
  · intro hnot; exact absurd (Finset.mem_univ m) hnot

/-- Literal printed zero-mode formula `eq:chebcoefs0` (line 743 of `test131.tex`). -/
def printedChebCoef0 {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ((1 / 2 : ℝ) * (f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩)) +
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
      f i * (Polynomial.Chebyshev.T ℝ 0).eval (Polynomial.Chebyshev.cglNode n i)

/-- Literal printed positive-mode formula `eq:chebcoefs` (line 751 of `test131.tex`). -/
def printedChebCoef {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val = 0 then printedChebCoef0 hn f else
    (2 / ((n : ℝ) - 1)) *
        ((1 / 2 : ℝ) * (f ⟨0, by omega⟩ * (-1 : ℝ) ^ k.val + f ⟨n - 1, by omega⟩)) +
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
        f i * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i)

/-- Parenthesis-repaired version of `eq:chebcoefs` still using `2 / (n - 1)` at `k = n - 1`. -/
def printedChebCoefParensFixed {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val = 0 then discreteChebyshevCoeff hn f k else
    (2 / ((n : ℝ) - 1)) *
      ((1 / 2 : ℝ) * (f ⟨0, by omega⟩ * (-1 : ℝ) ^ k.val + f ⟨n - 1, by omega⟩) +
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ 0 < i.val ∧ i.val < n - 1),
          f i * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (Polynomial.Chebyshev.cglNode n i))

/-- Erratum 1a counterexample (`eq:chebcoefs0`, line 743): for `n = 3` and `f = 1`,
`printedChebCoef0` gives `3 / 2 ≠ 1` and fails collocation at all nodes. -/
theorem erratum_printedChebCoef0_counterexample :
    let hn : 2 ≤ 3 := by omega
    let f : Fin 3 → ℝ := fun _ ↦ 1
    let c := printedChebCoef hn f
    printedChebCoef0 hn f = 3 / 2 ∧ discreteChebyshevCoeff hn f 0 = 1 ∧
      printedChebCoef0 hn f ≠ discreteChebyshevCoeff hn f 0 ∧
      ∀ i : Fin 3, chebyshevExpansion c (Polynomial.Chebyshev.cglNode 3 i) ≠ f i := by
  intro hn f c
  have hS : (Finset.univ : Finset (Fin 3)).filter (fun i ↦ 0 < i.val ∧ i.val < 3 - 1) = {1} := by
    decide
  have h1 : Polynomial.Chebyshev.cglNode 3 1 = 0 := by
    rw [Polynomial.Chebyshev.cglNode_three_eq.1]; rfl
  have hc0 : printedChebCoef0 hn f = 3 / 2 := by
    rw [printedChebCoef0, hS, Finset.sum_singleton]; simp [f]; norm_num
  have hd0 : discreteChebyshevCoeff hn f 0 = 1 := by
    rw [discreteChebyshevCoeff_def, hS, Finset.sum_singleton]; simp [f]; norm_num
  have hc1 : c 1 = 0 := by
    change printedChebCoef hn f 1 = 0
    rw [printedChebCoef, hS, Finset.sum_singleton, h1]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, f]; norm_num
  have hc2 : c 2 = 0 := by
    change printedChebCoef hn f 2 = 0
    rw [printedChebCoef, hS, Finset.sum_singleton, h1]
    simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, f]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]; simp; norm_num
  refine ⟨hc0, hd0, by linarith, fun i ↦ ?_⟩
  have h0' : c 0 = 3 / 2 := hc0
  rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, h0', hc1, hc2]; simp [f]; norm_num

/-- Erratum 1b counterexample (`eq:chebcoefs`, line 751): even with outer parentheses repaired,
using `2 / (n - 1)` at `k = n - 1 = 2` for `n = 3` and `f(x) = T_2(x)` gives `ĉ_2 = 2 ≠ 1` and
evaluates to `2 T_2(x) ≠ f(x)` at every CGL node. -/
theorem erratum_printedChebCoef_counterexample :
    let hn : 2 ≤ 3 := by omega
    let f : Fin 3 → ℝ := fun i ↦
      (Polynomial.Chebyshev.T ℝ 2).eval (Polynomial.Chebyshev.cglNode 3 i)
    let c := printedChebCoefParensFixed hn f
    c 2 = 2 ∧ discreteChebyshevCoeff hn f 2 = 1 ∧ c 2 ≠ discreteChebyshevCoeff hn f 2 ∧
      chebyshevExpansion c (Polynomial.Chebyshev.cglNode 3 0) = 2 ∧ f 0 = 1 ∧
      chebyshevExpansion c (Polynomial.Chebyshev.cglNode 3 1) = -2 ∧ f 1 = -1 ∧
      chebyshevExpansion c (Polynomial.Chebyshev.cglNode 3 2) = 2 ∧ f 2 = 1 := by
  intro hn f c
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq
  have hS : (Finset.univ : Finset (Fin 3)).filter (fun i ↦ 0 < i.val ∧ i.val < 3 - 1) = {1} := by
    decide
  have h0 : Polynomial.Chebyshev.cglNode 3 0 = -1 := by rw [hcgl.1]; rfl
  have h1 : Polynomial.Chebyshev.cglNode 3 1 = 0 := by rw [hcgl.1]; rfl
  have h2 : Polynomial.Chebyshev.cglNode 3 2 = 1 := by rw [hcgl.1]; rfl
  have hf0 : f 0 = 1 := hcgl.2.1
  have hf1 : f 1 = -1 := hcgl.2.2.1
  have hf2 : f 2 = 1 := hcgl.2.2.2
  have hc0 : c 0 = 0 := by
    change printedChebCoefParensFixed hn f 0 = 0
    rw [printedChebCoefParensFixed, discreteChebyshevCoeff_def, hS, Finset.sum_singleton]
    simp only [Fin.val_zero, ↓reduceIte, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hf0, hf1, hf2, Nat.cast_zero, pow_zero,
      mul_one, Polynomial.Chebyshev.T_zero, Polynomial.eval_one]; norm_num
  have hc1 : c 1 = 0 := by
    change printedChebCoefParensFixed hn f 1 = 0
    rw [printedChebCoefParensFixed, hS, Finset.sum_singleton]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hf0, hf2, h1, Nat.cast_one, pow_one,
      Polynomial.Chebyshev.T_one, Polynomial.eval_X, mul_zero, add_zero]; norm_num
  have hc2 : c 2 = 2 := by
    change printedChebCoefParensFixed hn f 2 = 2
    rw [printedChebCoefParensFixed, hS, Finset.sum_singleton]
    simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hf0, hf1, hf2, h1, Nat.cast_ofNat,
      Polynomial.Chebyshev.T_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; norm_num
  have hd2 : discreteChebyshevCoeff hn f 2 = 1 := by
    rw [discreteChebyshevCoeff_def, hS, Finset.sum_singleton]
    simp only [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hf0, hf1, hf2, h1, Fin.val_two,
      Nat.cast_ofNat, Polynomial.Chebyshev.T_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; norm_num
  refine ⟨hc2, hd2, by linarith, ?_, hf0, ?_, hf1, ?_, hf2⟩ <;>
  · rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hc0, hc1, hc2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one,
      Polynomial.Chebyshev.T_two, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, h0, h1, h2]; norm_num

end DiscreteChebyshevTransform

/-! ### Section 3: Chebyshev Spectral Differentiation and Integration (§2.3.1) -/

section ChebyshevCalculus

/-- Derivative identity for `T_k` (`k ≥ 2`, line 763 of `test131.tex`). -/
theorem two_mul_T_eq_derivative_sub {k : ℕ} (hk : 2 ≤ k) :
    2 * Polynomial.Chebyshev.T ℝ (k : ℤ) =
      (1 / ((k : ℝ) + 1)) • (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).derivative -
        (1 / ((k : ℝ) - 1)) • (Polynomial.Chebyshev.T ℝ ((k : ℤ) - 1)).derivative := by
  rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.Chebyshev.T_derivative_eq_U,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
    show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring, show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by ring]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc1 : Polynomial.C (1 / ((k : ℝ) + 1)) * (((k : ℤ) + 1 : ℤ) : ℝ[X]) = 1 := by
    rw [← Polynomial.C_eq_intCast, ← map_mul]
    rw [show (1 / ((k : ℝ) + 1)) * (((k : ℤ) + 1 : ℤ) : ℝ) = 1 by push_cast; field_simp [hk1],
      map_one]
  have hc2 : Polynomial.C (1 / ((k : ℝ) - 1)) * (((k : ℤ) - 1 : ℤ) : ℝ[X]) = 1 := by
    rw [← Polynomial.C_eq_intCast, ← map_mul]
    rw [show (1 / ((k : ℝ) - 1)) * (((k : ℤ) - 1 : ℤ) : ℝ) = 1 by push_cast; field_simp [hk2],
      map_one]
  rw [← mul_assoc, hc1, one_mul, ← mul_assoc, hc2, one_mul]
  simpa [show (k : ℤ) - 2 + 2 = (k : ℤ) by ring] using
    (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ ((k : ℤ) - 2))

/-- Repaired `k = 1` derivative identity: `2 * T_1 = (1 / 2) • T'_2`. -/
theorem two_mul_T_one_eq_derivative :
    2 * Polynomial.Chebyshev.T ℝ 1 = (1 / 2 : ℝ) • (Polynomial.Chebyshev.T ℝ 2).derivative := by
  rw [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two, Polynomial.smul_eq_C_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp_rw [← Polynomial.C_ofNat]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  norm_num

/-- `k = 0` derivative identity: `T_0 = T'_1`. -/
theorem T_zero_eq_derivative_T_one :
    Polynomial.Chebyshev.T ℝ 0 = (Polynomial.Chebyshev.T ℝ 1).derivative := by simp

private def chebyshevDerivModePoly (j : ℕ) : ℝ[X] :=
  if j = 0 then 0 else (1 / (2 * (j : ℝ))) • (Polynomial.Chebyshev.T ℝ (j : ℤ)).derivative

private lemma half_T_zero_eq_modePoly_one :
    (1 / 2 : ℝ) • Polynomial.Chebyshev.T ℝ 0 = chebyshevDerivModePoly 1 := by
  simp [chebyshevDerivModePoly, Polynomial.smul_eq_C_mul]

private lemma T_eq_modePoly_sub {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.Chebyshev.T ℝ (m : ℤ) =
      chebyshevDerivModePoly (m + 1) - chebyshevDerivModePoly (m - 1) := by
  have h12 : ∀ z : ℤ, (1 / 2 : ℝ) • (2 * Polynomial.Chebyshev.T ℝ z) =
      Polynomial.Chebyshev.T ℝ z := fun z ↦ by
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul]; norm_num
  rcases Nat.lt_or_eq_of_le hm with hgt | rfl
  · have hsm := congrArg ((1 / 2 : ℝ) • ·) (two_mul_T_eq_derivative_sub (k := m) hgt)
    rw [h12 (m : ℤ), smul_sub, smul_smul, smul_smul] at hsm; rw [hsm]
    simp only [chebyshevDerivModePoly, show m + 1 ≠ 0 by omega, show m - 1 ≠ 0 by omega, ↓reduceIte]
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
      show (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) = 1 / (2 * ((m + 1 : ℕ) : ℝ)) by
        push_cast; field_simp,
      show (1 / 2 : ℝ) * (1 / ((m : ℝ) - 1)) = 1 / (2 * ((m - 1 : ℕ) : ℝ)) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp]
  · have hsm := congrArg ((1 / 2 : ℝ) • ·) two_mul_T_one_eq_derivative
    rw [h12 1, smul_smul] at hsm
    simpa [chebyshevDerivModePoly, show (1 / 2 : ℝ) * (1 / 2) = 1 / (2 * 2) by norm_num] using hsm

/-- Backward-recurrence helper `b_k` for Chebyshev spectral differentiation. -/
def chebyshevDiffAux {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    chebyshevDiffAux c (k + 2) + 2 * ((k : ℝ) + 1) * c ⟨k + 1, hk⟩
  else 0
termination_by n - k

theorem chebyshevDiffAux_ge {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : n ≤ k + 1) :
    chebyshevDiffAux c k = 0 := by rw [chebyshevDiffAux]; simp [not_lt.mpr hk]

theorem chebyshevDiffAux_lt {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    chebyshevDiffAux c k =
      chebyshevDiffAux c (k + 2) + 2 * ((k : ℝ) + 1) * c ⟨k + 1, hk⟩ := by
  rw [chebyshevDiffAux]; simp [hk]

/-- Exact Chebyshev spectral differentiation operator (`1 / 2` scaling at mode `0`). -/
def chebyshevDiffCoeffs {n : ℕ} (c : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val = 0 then (1 / 2 : ℝ) * chebyshevDiffAux c 0 else chebyshevDiffAux c k.val

theorem chebyshevDiffCoeffs_def {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    chebyshevDiffCoeffs c k =
      if k.val = 0 then (1 / 2 : ℝ) * chebyshevDiffAux c 0 else chebyshevDiffAux c k.val := by rfl

@[simp, grind =] theorem chebyshevDiffCoeffs_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) :
    chebyshevDiffCoeffs c ⟨0, hn⟩ = (1 / 2 : ℝ) * chebyshevDiffAux c 0 := by
  simp [chebyshevDiffCoeffs_def]

@[simp, grind =] theorem chebyshevDiffCoeffs_pos {n : ℕ} (c : Fin n → ℝ) {k : Fin n}
    (hk : 0 < k.val) : chebyshevDiffCoeffs c k = chebyshevDiffAux c k.val := by
  simp [chebyshevDiffCoeffs_def, hk.ne']

private lemma poly_chebyshevDiffCoeffs_eq_derivative {n : ℕ} (c : Fin n → ℝ) :
    (∑ m : Fin n, Polynomial.C (chebyshevDiffCoeffs c m) *
        Polynomial.Chebyshev.T ℝ (m.val : ℤ)) =
      (∑ k : Fin n, Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ (k.val : ℤ)).derivative := by
  rcases n with _ | m
  · simp
  · have hsplit :
        (∑ j : Fin (m + 1), Polynomial.C (chebyshevDiffCoeffs c j) *
            Polynomial.Chebyshev.T ℝ (j.val : ℤ)) =
          chebyshevDiffAux c 0 • chebyshevDerivModePoly 1 +
            ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j •
              (chebyshevDerivModePoly (j + 1) - chebyshevDerivModePoly (j - 1)) := by
      rw [Fin.sum_univ_succ]
      have hz : Polynomial.C (chebyshevDiffCoeffs c (0 : Fin (m + 1))) *
          Polynomial.Chebyshev.T ℝ ((0 : Fin (m + 1)).val : ℤ) =
          chebyshevDiffAux c 0 • chebyshevDerivModePoly 1 := by
        simp only [Nat.cast_zero,
          show (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ from rfl,
          chebyshevDiffCoeffs_zero (Nat.zero_lt_succ m) c, ← half_T_zero_eq_modePoly_one,
          Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
          mul_comm (chebyshevDiffAux c 0) (1 / 2 : ℝ)]
      rw [hz]; congr 1
      refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.val + 1)
        (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Ico.mp hj; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_Ico.mp hj; dsimp; omega⟩)
        (fun j _ ↦ by
          rw [chebyshevDiffCoeffs_pos c (by simp), Fin.val_succ, ← Polynomial.smul_eq_C_mul,
            T_eq_modePoly_sub (by omega)])
    have hreidx1 :
        chebyshevDiffAux c 0 • chebyshevDerivModePoly 1 +
          ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j • chebyshevDerivModePoly (j + 1) =
          ∑ k ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c (k - 1) • chebyshevDerivModePoly k := by
      have hsub :
          chebyshevDiffAux c 0 • chebyshevDerivModePoly 1 +
            ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j • chebyshevDerivModePoly (j + 1) =
            ∑ k ∈ Finset.Ico 1 (m + 2), chebyshevDiffAux c (k - 1) • chebyshevDerivModePoly k := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show m + 2 - 1 = (m + 1 - 1) + 1 by omega, Finset.sum_range_succ']
        simp [add_comm]
      rw [hsub, Finset.sum_Ico_succ_top (by omega), show m + 1 - 1 = m by omega,
        chebyshevDiffAux_ge c (k := m) (by omega), zero_smul, add_zero]
    have hreidx2 :
        ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j • chebyshevDerivModePoly (j - 1) =
          ∑ k ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c (k + 1) • chebyshevDerivModePoly k := by
      have hsub :
          ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j • chebyshevDerivModePoly (j - 1) =
            ∑ k ∈ Finset.Ico 0 m, chebyshevDiffAux c (k + 1) • chebyshevDerivModePoly k :=
        Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by omega⟩)
          (fun j hj ↦ by have := Finset.mem_Ico.mp hj; rw [show j - 1 + 1 = j by omega])
      rw [hsub]
      rcases m with _ | m'
      · simp
      · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),
          show chebyshevDerivModePoly 0 = 0 from by simp [chebyshevDerivModePoly],
          smul_zero, zero_add]
        have htop : chebyshevDiffAux c (m' + 1 + 1) • chebyshevDerivModePoly (m' + 1) = 0 := by
          rw [chebyshevDiffAux_ge c (k := m' + 1 + 1) (by omega), zero_smul]
        rw [← add_zero (∑ k ∈ Finset.Ico 1 (m' + 1), _), ← htop,
          ← Finset.sum_Ico_succ_top (by omega)]
    have htel :
        chebyshevDiffAux c 0 • chebyshevDerivModePoly 1 +
          ∑ j ∈ Finset.Ico 1 (m + 1), chebyshevDiffAux c j •
            (chebyshevDerivModePoly (j + 1) - chebyshevDerivModePoly (j - 1)) =
          ∑ k ∈ Finset.Ico 1 (m + 1),
            (chebyshevDiffAux c (k - 1) - chebyshevDiffAux c (k + 1)) •
              chebyshevDerivModePoly k := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← add_sub_assoc, hreidx1, hreidx2,
        ← Finset.sum_sub_distrib, sub_smul]
    rw [hsplit, htel, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one,
      Polynomial.derivative_C, zero_add]
    have hrhs :
        ∑ i : Fin m,
            (Polynomial.C (c i.succ) * Polynomial.Chebyshev.T ℝ ((i.succ : ℕ) : ℤ)).derivative =
          ∑ k ∈ Finset.Ico 1 (m + 1),
            Polynomial.C (padFinCoeffs c k) * (Polynomial.Chebyshev.T ℝ (k : ℤ)).derivative :=
      Finset.sum_bij (fun (i : Fin m) _ ↦ i.val + 1)
        (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Ico.mp hk; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_Ico.mp hk; dsimp; omega⟩)
        (fun i _ ↦ by
          rw [Polynomial.derivative_C_mul, ← Fin.val_succ i, padFinCoeffs_lt c i.succ.isLt])
    rw [hrhs]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Ico.mp hk; have hk1 : 1 ≤ k := hk_mem.1
    have h1 : k - 1 + 1 < m + 1 := by omega
    have hdiff : chebyshevDiffAux c (k - 1) - chebyshevDiffAux c (k + 1) =
        2 * (k : ℝ) * padFinCoeffs c k := by
      rw [chebyshevDiffAux_lt c h1, show k - 1 + 2 = k + 1 by omega,
        show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by rw [Nat.cast_sub hk1, Nat.cast_one]; ring,
        padFinCoeffs_lt c hk_mem.2]
      have hfin : (⟨k - 1 + 1, h1⟩ : Fin (m + 1)) = ⟨k, hk_mem.2⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; ring
    rw [hdiff]
    simp only [chebyshevDerivModePoly, show k ≠ 0 by omega, ↓reduceIte,
      Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (2 * (k : ℝ) * padFinCoeffs c k) * (1 / (2 * (k : ℝ))) = padFinCoeffs c k by
      field_simp [hk0]]

theorem hasDerivAt_chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (chebyshevExpansion c) (chebyshevExpansion (chebyshevDiffCoeffs c) x) x := by
  let p : ℝ[X] := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ (k.val : ℤ)
  have hp : chebyshevExpansion c = fun y ↦ p.eval y := by
    ext y; rw [chebyshevExpansion_eq_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hp' : chebyshevExpansion (chebyshevDiffCoeffs c) x = p.derivative.eval x := by
    rw [chebyshevExpansion_eq_sum, ← poly_chebyshevDiffCoeffs_eq_derivative,
      Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hp, hp']; exact p.hasDerivAt x

theorem deriv_chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    deriv (chebyshevExpansion c) x = chebyshevExpansion (chebyshevDiffCoeffs c) x :=
  (hasDerivAt_chebyshevExpansion c x).deriv

/-- Exact Chebyshev spectral differentiation (`eq:chebdiff`, line 777). -/
theorem chebyshevSeries_chebyshevDiffCoeffs {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    deriv (Polynomial.Chebyshev.chebyshevSeries (Finset.range n) (padFinCoeffs c)) x =
      Polynomial.Chebyshev.chebyshevSeries (Finset.range n)
        (padFinCoeffs (chebyshevDiffCoeffs c)) x :=
  deriv_chebyshevExpansion c x

theorem hasDerivAt_chebyshevExpansionInterval (L : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (chebyshevExpansionInterval L c)
      (chebyshevExpansionInterval L ((2 / L) • chebyshevDiffCoeffs c) t) t := by
  have hlin : HasDerivAt (toUnitInterval L) (2 / L) t := by
    have hd := ((hasDerivAt_id t).const_mul (2 / L)).sub_const 1
    exact hd.congr_deriv (by ring)
  exact ((hasDerivAt_chebyshevExpansion c (toUnitInterval L t)).comp t hlin).congr_deriv (by
    rw [chebyshevExpansionInterval_def, chebyshevExpansion_smul, mul_comm (2 / L)])

theorem deriv_chebyshevExpansionInterval (L : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    deriv (chebyshevExpansionInterval L c) t =
      chebyshevExpansionInterval L ((2 / L) • chebyshevDiffCoeffs c) t :=
  (hasDerivAt_chebyshevExpansionInterval L c t).deriv

/-- Literal differentiation step from §2.3.1 (lines 780–782 of `test131.tex`). -/
def printedChebDiffStep {n : ℕ} (k : ℕ) (state : (Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  let c := state.1; let cp := state.2
  if hk : k < n then
    (fun j ↦ if j.val + 2 = k then ((k : ℝ) / ((k : ℝ) - 2)) * c ⟨k, hk⟩ + c j else c j,
     fun j ↦ if j.val + 1 = k then 2 * (k : ℝ) * c ⟨k, hk⟩ else cp j)
  else state

/-- Iterated backward loop of `printedChebDiffStep`. -/
def printedChebDiffLoop {n : ℕ} (c : Fin n → ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (c, 0)
  | m + 1 => printedChebDiffStep (n - 1 - m) (printedChebDiffLoop c m)

/-- Literal derivative coefficients produced by the `k = n - 1, ..., 2` loop in §2.3.1. -/
def printedChebDiffCoeffs {n : ℕ} (c : Fin n → ℝ) : Fin n → ℝ :=
  (printedChebDiffLoop c (n - 2)).2

/-- Erratum 2a(i) counterexample (lines 780–782): stopping the loop at `k = 2` leaves `c'_0 = 0`
on `n = 3, f(x) = T_1(x) + T_2(x)` (`4x` instead of `1 + 4x`), and `2 - 2 = 0` at `k = 2`. -/
theorem erratum_printedChebDiff_missing_zero_mode :
    let c : Fin 3 → ℝ := ![0, 1, 1]
    ((2 : ℝ) - 2 = 0) ∧
      chebyshevDiffCoeffs c 0 = 1 ∧ chebyshevDiffCoeffs c 1 = 4 ∧
      printedChebDiffCoeffs c 0 = 0 ∧ printedChebDiffCoeffs c 0 ≠ chebyshevDiffCoeffs c 0 ∧
      ∀ x : ℝ, chebyshevExpansion (printedChebDiffCoeffs c) x = 4 * x ∧
        deriv (chebyshevExpansion c) x = 1 + 4 * x := by
  intro c
  have hd0 : chebyshevDiffCoeffs c 0 = 1 := by simp [chebyshevDiffCoeffs, chebyshevDiffAux, c]
  have hd1 : chebyshevDiffCoeffs c 1 = 4 := by
    simp [chebyshevDiffCoeffs, chebyshevDiffAux, c]; norm_num
  have hd2 : chebyshevDiffCoeffs c 2 = 0 := by simp [chebyshevDiffCoeffs, chebyshevDiffAux]
  have hp0 : printedChebDiffCoeffs c 0 = 0 := by
    simp [printedChebDiffCoeffs, printedChebDiffLoop, printedChebDiffStep]
  have hp1 : printedChebDiffCoeffs c 1 = 4 := by
    simp [printedChebDiffCoeffs, printedChebDiffLoop, printedChebDiffStep, c]; norm_num
  have hp2 : printedChebDiffCoeffs c 2 = 0 := by
    simp [printedChebDiffCoeffs, printedChebDiffLoop, printedChebDiffStep]
  refine ⟨by norm_num, hd0, hd1, hp0, by linarith, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hp0, hp1, hp2]; simp
  · rw [deriv_chebyshevExpansion, chebyshevExpansion_eq_sum, Fin.sum_univ_three, hd0, hd1, hd2]
    simp

/-- Variant of lines 780–782 extended down to `k = 1` without the `1 / 2` factor on `T_0`. -/
def printedChebDiffNoHalfZero {n : ℕ} (c : Fin n → ℝ) : Fin n → ℝ :=
  (printedChebDiffLoop c (n - 1)).2

/-- Erratum 2a(ii) counterexample (lines 780–782): even continuing down to `k = 1`, omitting the
`1 / 2` normalization on `T_0` on `n = 4, f(x) = T_3(x)` gives `ĉ'_0 = 6 ≠ 3` and evaluates to
`12 x^2 ≠ 12 x^2 - 3`. -/
theorem erratum_printedChebDiff_unnormalized_zero_mode :
    let c : Fin 4 → ℝ := ![0, 0, 0, 1]
    chebyshevDiffCoeffs c 0 = 3 ∧
      printedChebDiffNoHalfZero c 0 = 6 ∧ printedChebDiffNoHalfZero c 0 ≠ chebyshevDiffCoeffs c 0 ∧
      ∀ x : ℝ, chebyshevExpansion (printedChebDiffNoHalfZero c) x = 12 * x ^ 2 ∧
        deriv (chebyshevExpansion c) x = 12 * x ^ 2 - 3 := by
  intro c
  have hd0 : chebyshevDiffCoeffs c 0 = 3 := by
    simp [chebyshevDiffCoeffs, chebyshevDiffAux, c]; norm_num
  have hd1 : chebyshevDiffCoeffs c 1 = 0 := by simp [chebyshevDiffCoeffs, chebyshevDiffAux, c]
  have hd2 : chebyshevDiffCoeffs c 2 = 6 := by
    simp [chebyshevDiffCoeffs, chebyshevDiffAux, c]; norm_num
  have hd3 : chebyshevDiffCoeffs c 3 = 0 := by simp [chebyshevDiffCoeffs, chebyshevDiffAux]
  have hp_eval : ∀ k : Fin 4, printedChebDiffNoHalfZero c k =
      if k.val = 0 then 6 else if k.val = 2 then 6 else 0 := by
    intro k; fin_cases k <;>
      simp [printedChebDiffNoHalfZero, printedChebDiffLoop, printedChebDiffStep, c] <;> norm_num
  refine ⟨hd0, by simp [hp_eval], by simp [hp_eval, hd0], fun x ↦ ⟨?_, ?_⟩⟩
  · rw [chebyshevExpansion_eq_sum, Fin.sum_univ_four, hp_eval 0, hp_eval 1, hp_eval 2, hp_eval 3]
    simp [Polynomial.Chebyshev.T_two]; ring
  · rw [deriv_chebyshevExpansion, chebyshevExpansion_eq_sum, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    simp [Polynomial.Chebyshev.T_two]; ring

/-- Integral identity for `T_k` (`k ≥ 2`, line 787 of `test131.tex`). -/
theorem two_mul_integral_T {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    2 * ∫ x in (-1 : ℝ)..t, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x =
      (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval t / ((k : ℝ) + 1) -
        (Polynomial.Chebyshev.T ℝ ((k : ℤ) - 1)).eval t / ((k : ℝ) - 1) -
        (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) +
        (-1 : ℝ) ^ (k - 1) / ((k : ℝ) - 1) := by
  let P : ℝ[X] :=
    (1 / ((k : ℝ) + 1)) • Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
      (1 / ((k : ℝ) - 1)) • Polynomial.Chebyshev.T ℝ ((k : ℤ) - 1)
  have hPderiv : P.derivative = 2 * Polynomial.Chebyshev.T ℝ (k : ℤ) := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_smul]
    exact (two_mul_T_eq_derivative_sub hk).symm
  have hftc : ∫ x in (-1 : ℝ)..t, (2 * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x) =
      P.eval t - P.eval (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa [hPderiv] using P.hasDerivAt x)
      ((Continuous.const_mul (Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous _).intervalIntegrable
        _ _)
  rw [intervalIntegral.integral_const_mul] at hftc; rw [hftc]
  have hTp : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (-1) = (-1 : ℝ) ^ (k + 1) := by
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      Polynomial.Chebyshev.T_eval_neg_one_nat]
  have hTm : (Polynomial.Chebyshev.T ℝ ((k : ℤ) - 1)).eval (-1) = (-1 : ℝ) ^ (k - 1) := by
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, Polynomial.Chebyshev.T_eval_neg_one_nat]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, hTp, hTm]; ring

/-- Repaired `k = 1` integral identity: `∫_{-1}^t T_1(x) dx = (T_2(t) - T_0(t)) / 4`. -/
theorem integral_T_one (t : ℝ) :
    ∫ x in (-1 : ℝ)..t, (Polynomial.Chebyshev.T ℝ 1).eval x =
      ((Polynomial.Chebyshev.T ℝ 2).eval t - (Polynomial.Chebyshev.T ℝ 0).eval t) / 4 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := t)
    (f := fun x ↦ ((Polynomial.Chebyshev.T ℝ 2).eval x - (Polynomial.Chebyshev.T ℝ 0).eval x) / 4)
    (f' := fun x ↦ (Polynomial.Chebyshev.T ℝ 1).eval x)
    (fun x _ ↦ by
      have hd := (((hasDerivAt_pow 2 x).const_mul 2).sub_const 2).div_const 4
      have hc : (fun y : ℝ ↦ (2 * y ^ 2 - 2) / 4) =
          fun y ↦
            ((Polynomial.Chebyshev.T ℝ 2).eval y - (Polynomial.Chebyshev.T ℝ 0).eval y) / 4 :=
        funext fun y ↦ by simp [Polynomial.Chebyshev.T_two]; ring
      rw [hc] at hd; exact hd.congr_deriv (by simp; ring))
    ((Polynomial.Chebyshev.T ℝ 1).continuous.intervalIntegrable _ _)
  rw [hftc]; simp [Polynomial.Chebyshev.T_two]; ring

/-- `k = 0` integral identity: `∫_{-1}^t T_0(x) dx = T_1(t) + T_0(t)`. -/
theorem integral_T_zero (t : ℝ) :
    ∫ x in (-1 : ℝ)..t, (Polynomial.Chebyshev.T ℝ 0).eval x =
      (Polynomial.Chebyshev.T ℝ 1).eval t + (Polynomial.Chebyshev.T ℝ 0).eval t := by simp

/-- Positive-mode integrated Chebyshev coefficients (`m ≥ 1`). -/
def chebyshevIntPosCoeff {n : ℕ} (c : Fin n → ℝ) (m : ℕ) : ℝ :=
  if m = 1 then padFinCoeffs c 0 - padFinCoeffs c 2 / 2
  else (padFinCoeffs c (m - 1) - padFinCoeffs c (m + 1)) / (2 * (m : ℝ))

/-- Exact Chebyshev spectral integration operator (`∫_{-1}^t chebyshevExpansion c x dx`). -/
def chebyshevIntCoeffs {n : ℕ} (c : Fin n → ℝ) (m : Fin (n + 1)) : ℝ :=
  if m.val = 0 then -∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ k * chebyshevIntPosCoeff c k
  else chebyshevIntPosCoeff c m.val

theorem chebyshevIntCoeffs_def {n : ℕ} (c : Fin n → ℝ) (m : Fin (n + 1)) :
    chebyshevIntCoeffs c m =
      if m.val = 0 then -∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ k * chebyshevIntPosCoeff c k
      else chebyshevIntPosCoeff c m.val := by rfl

@[simp] theorem chebyshevIntCoeffs_pos {n : ℕ} (c : Fin n → ℝ) {m : Fin (n + 1)}
    (hm : 0 < m.val) : chebyshevIntCoeffs c m = chebyshevIntPosCoeff c m.val := by
  simp [chebyshevIntCoeffs_def, hm.ne']

@[simp] theorem chebyshevExpansion_chebyshevIntCoeffs_neg_one {n : ℕ} (c : Fin n → ℝ) :
    chebyshevExpansion (chebyshevIntCoeffs c) (-1) = 0 := by
  rw [chebyshevExpansion_eq_sum, Fin.sum_univ_succ]
  have h0 : chebyshevIntCoeffs c 0 *
      (Polynomial.Chebyshev.T ℝ ((0 : Fin (n + 1)).val : ℤ)).eval (-1) =
      -∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ k * chebyshevIntPosCoeff c k := by
    simp [chebyshevIntCoeffs_def]
  have hsum : ∑ k : Fin n, chebyshevIntCoeffs c k.succ *
        (Polynomial.Chebyshev.T ℝ ((k.succ : Fin (n + 1)).val : ℤ)).eval (-1) =
      ∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ k * chebyshevIntPosCoeff c k :=
    Finset.sum_bij (fun (k : Fin n) _ ↦ k.val + 1)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := k.isLt; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Ico.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Ico.mp hk; dsimp; omega⟩)
      (fun k _ ↦ by
        rw [chebyshevIntCoeffs_pos c (by simp), Fin.val_succ,
          Polynomial.Chebyshev.T_eval_neg_one_nat, mul_comm])
  rw [h0, hsum, neg_add_cancel]

private lemma chebyshevDiffAux_chebyshevIntCoeffs {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    chebyshevDiffAux (chebyshevIntCoeffs c) k =
      if k = 0 then 2 * padFinCoeffs c 0 else padFinCoeffs c k := by
  have hk_ind : ∀ d k : ℕ, n + 1 - k = d →
      chebyshevDiffAux (chebyshevIntCoeffs c) k =
        if k = 0 then 2 * padFinCoeffs c 0 else padFinCoeffs c k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hd
      by_cases hlt : k + 1 < n + 1
      · have hih := ih (n + 1 - (k + 2)) (by omega) (k + 2) rfl
        rw [chebyshevDiffAux_lt _ hlt, hih]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          chebyshevIntCoeffs_pos _ (by dsimp; omega : 0 < (⟨k + 1, hlt⟩ : Fin (n + 1)).val)]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [chebyshevIntPosCoeff]; ring
        · simp only [hk0, ↓reduceIte, chebyshevIntPosCoeff, show k + 1 ≠ 1 by omega,
            Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]; ring
      · rw [chebyshevDiffAux_ge _ (by omega)]
        by_cases hk0 : k = 0
        · subst hk0; obtain rfl : n = 0 := by omega
          simp
        · simp only [hk0, ↓reduceIte]; rw [padFinCoeffs_ge c (by omega)]
  exact hk_ind (n + 1 - k) k rfl

theorem chebyshevDiffCoeffs_chebyshevIntCoeffs {n : ℕ} (c : Fin n → ℝ) (k : Fin (n + 1)) :
    chebyshevDiffCoeffs (chebyshevIntCoeffs c) k = padFinCoeffs c k.val := by
  by_cases hk0 : k.val = 0 <;>
    simp [chebyshevDiffCoeffs_def, hk0, chebyshevDiffAux_chebyshevIntCoeffs]

theorem hasDerivAt_chebyshevIntCoeffs {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (chebyshevExpansion (chebyshevIntCoeffs c)) (chebyshevExpansion c t) t := by
  have h := hasDerivAt_chebyshevExpansion (chebyshevIntCoeffs c) t
  have heq : chebyshevExpansion (chebyshevDiffCoeffs (chebyshevIntCoeffs c)) t =
      chebyshevExpansion c t := by
    rw [chebyshevExpansion_eq_sum, chebyshevExpansion_eq_sum, Fin.sum_univ_castSucc,
      chebyshevDiffCoeffs_chebyshevIntCoeffs, Fin.val_last, padFinCoeffs_ge c le_rfl, zero_mul,
      add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [chebyshevDiffCoeffs_chebyshevIntCoeffs, Fin.val_castSucc, padFinCoeffs_lt c k.isLt]
  rwa [heq] at h

/-- Exact Chebyshev spectral integration (`eq:chebint`, lines 795, 802). -/
theorem integral_chebyshevExpansion {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    ∫ x in (-1 : ℝ)..t, chebyshevExpansion c x = chebyshevExpansion (chebyshevIntCoeffs c) t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := t)
    (fun x _ ↦ hasDerivAt_chebyshevIntCoeffs c x)
    ((contDiff_chebyshevExpansion c 0).continuous.intervalIntegrable _ _)
  rwa [chebyshevExpansion_chebyshevIntCoeffs_neg_one, sub_zero] at hftc

theorem chebyshevSeries_chebyshevIntCoeffs {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    ∫ x in (-1 : ℝ)..t,
        Polynomial.Chebyshev.chebyshevSeries (Finset.range n) (padFinCoeffs c) x =
      Polynomial.Chebyshev.chebyshevSeries (Finset.range (n + 1))
        (padFinCoeffs (chebyshevIntCoeffs c)) t := integral_chebyshevExpansion c t

theorem integral_chebyshevExpansionInterval {L : ℝ} (hL : L ≠ 0) {n : ℕ} (c : Fin n → ℝ)
    (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, chebyshevExpansionInterval L c τ =
      chebyshevExpansionInterval L ((L / 2) • chebyshevIntCoeffs c) t := by
  have hsub := intervalIntegral.integral_comp_mul_sub (chebyshevExpansion c) (a := (0 : ℝ))
    (b := t) (div_ne_zero two_ne_zero hL) 1
  simp only [mul_zero, zero_sub, chebyshevExpansionInterval_def, toUnitInterval_def, smul_eq_mul,
    inv_div, chebyshevExpansion_smul, integral_chebyshevExpansion] at hsub ⊢; exact hsub

/-- Literal in-place spectral integration step from §2.3.1 (lines 810–818 of `test131.tex`). -/
def printedChebIntStep {n : ℕ} (k : ℕ) (fhat : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if hk : k < n + 1 then
    fun m ↦ if m.val = k + 1 then fhat m + fhat ⟨k, hk⟩ / (2 * ((k : ℝ) + 1))
      else if k ≠ 1 ∧ m.val = k - 1 then fhat m - fhat ⟨k, hk⟩ / (2 * ((k : ℝ) - 1))
      else if k ≠ 1 ∧ m.val = 0 then fhat m - fhat ⟨k, hk⟩ *
          ((-1 : ℝ) ^ (k + 1) / (2 * ((k : ℝ) + 1)) - (-1 : ℝ) ^ (k - 1) / (2 * ((k : ℝ) - 1)))
      else fhat m
  else fhat

/-- Iterated backward loop of `printedChebIntStep`. -/
def printedChebIntLoop {n : ℕ} (init : Fin (n + 1) → ℝ) : ℕ → Fin (n + 1) → ℝ
  | 0 => init | j + 1 => printedChebIntStep (n - 1 - j) (printedChebIntLoop init j)

/-- Literal integral coefficients produced by the in-place procedure in §2.3.1. -/
def printedChebIntCoeffs {n : ℕ} (c : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  if 2 ≤ n then
    let init : Fin (n + 1) → ℝ := fun m ↦
      if m.val = 1 then padFinCoeffs c 1 + padFinCoeffs c 0 else padFinCoeffs c m.val
    printedChebIntLoop init (n - 1)
  else 0

/-- Erratum 2b counterexample (`eq:chebint`, lines 804–818): at `k = 1`, `2 * (k - 1) = 0`, and
mutating `f̂_1 ← f̂_1 + f̂_0` before the loop integrates `f̂_0` a second time into `f̂_2`; for
`n = 2, f(x) = T_0(x) = 1`, `printedChebIntCoeffs ![1, 0] 2 = 1 / 4 ≠ 0`. -/
theorem erratum_printedChebInt_counterexample :
    let c : Fin 2 → ℝ := ![1, 0]
    (2 * ((1 : ℝ) - 1) = 0) ∧
      chebyshevIntCoeffs c 0 = 1 ∧ chebyshevIntCoeffs c 1 = 1 ∧ chebyshevIntCoeffs c 2 = 0 ∧
      printedChebIntCoeffs c 2 = 1 / 4 ∧ printedChebIntCoeffs c 2 ≠ chebyshevIntCoeffs c 2 ∧
      ∀ t : ℝ, ∫ x in (-1 : ℝ)..t, chebyshevExpansion c x = t + 1 ∧
        chebyshevExpansion (printedChebIntCoeffs c) t = t + 1 + (2 * t ^ 2 - 1) / 4 := by
  intro c
  have hi0 : chebyshevIntCoeffs c 0 = 1 := by
    simp [chebyshevIntCoeffs_def, Finset.sum_Ico_succ_top, chebyshevIntPosCoeff, c]
  have hi1 : chebyshevIntCoeffs c 1 = 1 := by
    rw [chebyshevIntCoeffs_pos c (by decide)]; norm_num [chebyshevIntPosCoeff, c]
  have hi2 : chebyshevIntCoeffs c 2 = 0 := by
    rw [chebyshevIntCoeffs_pos c (by decide)]; norm_num [chebyshevIntPosCoeff, c]
  have hp0 : printedChebIntCoeffs c 0 = 1 := by
    simp [printedChebIntCoeffs, printedChebIntLoop, printedChebIntStep, c]
  have hp1 : printedChebIntCoeffs c 1 = 1 := by
    simp [printedChebIntCoeffs, printedChebIntLoop, printedChebIntStep, c]
  have hp2 : printedChebIntCoeffs c 2 = 1 / 4 := by
    simp [printedChebIntCoeffs, printedChebIntLoop, printedChebIntStep, c]; norm_num
  refine ⟨by norm_num, hi0, hi1, hi2, hp2, by linarith, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [integral_chebyshevExpansion, chebyshevExpansion_eq_sum, Fin.sum_univ_three, hi0, hi1, hi2]
    simp; ring
  · rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hp0, hp1, hp2]
    simp [Polynomial.Chebyshev.T_two]; ring

end ChebyshevCalculus

/-! ### Section 4: Cosine-to-Fourier Identity, Gaussian Filtering, and Open-Curve Reconstruction -/

section OpenCurveFiltering

/-- Symmetric extension `ĉ_{-k} = ĉ_k` of `c : Fin n → ℝ` to `ℤ`. -/
def symmChebCoeff {n : ℕ} (c : Fin n → ℝ) (k : ℤ) : ℝ :=
  if hk : k.natAbs < n then c ⟨k.natAbs, hk⟩ else 0

theorem symmChebCoeff_def {n : ℕ} (c : Fin n → ℝ) (k : ℤ) :
    symmChebCoeff c k = if hk : k.natAbs < n then c ⟨k.natAbs, hk⟩ else 0 := by rfl

@[simp, grind =] theorem symmChebCoeff_neg {n : ℕ} (c : Fin n → ℝ) (k : ℤ) :
    symmChebCoeff c (-k) = symmChebCoeff c k := by simp [symmChebCoeff_def]

@[simp, grind =] theorem symmChebCoeff_natCast {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    symmChebCoeff c (k : ℤ) = c ⟨k, hk⟩ := by simp [symmChebCoeff_def, hk]

private lemma symmChebCoeff_of_nonneg {n : ℕ} (c : Fin n → ℝ) {k : ℤ}
    (hk0 : 0 ≤ k) (hkn : k < n) : symmChebCoeff c k = c ⟨k.toNat, by omega⟩ := by
  simp only [symmChebCoeff_def, show k.natAbs < n by omega, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-- Chebyshev cosine-to-Fourier identity in angle `θ` (`eq:filtercheb0`, line 989). -/
theorem chebyshevSeries_cos_theta_eq_symm_fourier {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → ℝ) (θ : ℝ) :
    chebyshevExpansion c (Real.cos θ) =
      (1 / 2 : ℝ) *
          (∑ k ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
            (symmChebCoeff c k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re +
        (1 / 2 : ℝ) * c ⟨0, hn⟩ := by
  have hIcc : Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) =
      insert (0 : ℤ) (Finset.Icc 1 ((n : ℤ) - 1) ∪ Finset.Icc (-((n : ℤ) - 1)) (-1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)) (Finset.Icc (-((n : ℤ) - 1)) (-1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hsumC :
      ∑ k ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
          (symmChebCoeff c k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        (c ⟨0, hn⟩ : ℂ) + ∑ k ∈ Finset.Ico 1 n,
          ((2 * padFinCoeffs c k : ℝ) : ℂ) * (Real.cos ((k : ℝ) * θ) : ℂ) := by
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_union hdisj]
    have h0 : (symmChebCoeff c 0 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) =
        (c ⟨0, hn⟩ : ℂ) := by
      simpa using congrArg ((↑) : ℝ → ℂ) (symmChebCoeff_natCast c hn (k := 0))
    have hneg :
        ∑ k ∈ Finset.Icc (-((n : ℤ) - 1)) (-1),
            (symmChebCoeff c k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
          ∑ k ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1),
            (symmChebCoeff c k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) :=
      Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
        (fun k _ ↦ by rw [symmChebCoeff_neg]; congr 2; push_cast; ring)
    rw [h0, hneg, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k.toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨(k : ℤ), by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega, by simp⟩)
      (fun k hk ↦ ?_)
    have hk_mem := Finset.mem_Icc.mp hk
    rw [symmChebCoeff_of_nonneg c (by omega) (by omega), ← mul_add, padFinCoeffs_lt c (by omega)]
    have hkc : (k : ℂ) = (k.toNat : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        2 * (Real.cos ((k.toNat : ℝ) * θ) : ℂ) := by
      rw [hkc, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_natCast,
        show Complex.I * (k.toNat : ℂ) * (θ : ℂ) = ((k.toNat : ℂ) * (θ : ℂ)) * Complex.I by ring,
        show -Complex.I * (k.toNat : ℂ) * (θ : ℂ) = (-((k.toNat : ℂ) * (θ : ℂ))) * Complex.I by
          ring]
      simp only [neg_mul]; ring
    rw [hexp]; push_cast; ring
  rw [hsumC]
  have hre : ((c ⟨0, hn⟩ : ℂ) + ∑ k ∈ Finset.Ico 1 n,
        ((2 * padFinCoeffs c k : ℝ) : ℂ) * (Real.cos ((k : ℝ) * θ) : ℂ)).re =
      c ⟨0, hn⟩ + ∑ k ∈ Finset.Ico 1 n, 2 * padFinCoeffs c k * Real.cos ((k : ℝ) * θ) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, ← Complex.ofReal_mul]
  have htail : ∑ k ∈ Finset.Ico 1 n, (1 / 2 : ℝ) *
      (2 * padFinCoeffs c k * Real.cos ((k : ℝ) * θ)) =
      ∑ k ∈ Finset.Ico 1 n, padFinCoeffs c k * Real.cos ((k : ℝ) * θ) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hico : ∑ k ∈ Finset.Ico 1 n,
      padFinCoeffs c k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ) =
      ∑ k ∈ Finset.Ico 1 n, padFinCoeffs c k * Real.cos ((k : ℝ) * θ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  rw [hre, chebyshevExpansion_def, Polynomial.Chebyshev.chebyshevSeries_def,
    ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, mul_add, Finset.mul_sum,
    htail, hico]
  simp only [Nat.cast_zero, padFinCoeffs_lt c hn, Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one, mul_one]; ring

/-- Chebyshev cosine-to-Fourier identity in `φ` (`eq:filtercheb`, line 997). -/
theorem chebyshevSeries_cos_two_pi_eq_symm_fourier {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → ℝ) (φ : ℝ) :
    chebyshevExpansion c (Real.cos (2 * Real.pi * φ)) =
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (symmChebCoeff c k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (φ : ℂ))).re +
        (1 / 2 : ℝ) * c ⟨0, hn⟩ := by
  refine (chebyshevSeries_cos_theta_eq_symm_fourier hn c (2 * Real.pi * φ)).trans ?_
  congr 2; refine congrArg Complex.re (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 2; push_cast; ring

/-- Gaussian spectral filter on Chebyshev coefficients (`lines 1176, 1182`). -/
def chebyshevGaussianFilter (a : ℝ) {N : ℕ} (c : Fin N → ℝ) (k : Fin N) : ℝ :=
  Real.exp (-Real.pi * (k.val : ℝ) ^ 2 / a ^ 2) * c k

@[simp, grind =] theorem chebyshevGaussianFilter_apply (a : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (k : Fin N) :
    chebyshevGaussianFilter a c k = Real.exp (-Real.pi * (k.val : ℝ) ^ 2 / a ^ 2) * c k := by rfl

theorem chebyshevGaussianFilter_zero_mode (a : ℝ) {N : ℕ} (hN : 1 ≤ N) (c : Fin N → ℝ) :
    chebyshevGaussianFilter a c ⟨0, hN⟩ = c ⟨0, hN⟩ := by simp [chebyshevGaussianFilter_apply]

/-- Filtered open-curve Chebyshev nodal values (lines 1189, 1195). -/
def filteredOpenSamples (a : ℝ) {N : ℕ} (c : Fin N → ℝ) (j : Fin N) : ℝ :=
  chebyshevExpansion (chebyshevGaussianFilter a c) (Polynomial.Chebyshev.cglNode N j)

/-- Continuous filtered Chebyshev expansion on `[0, L]`. -/
def filteredOpenFunction (L a : ℝ) {N : ℕ} (c : Fin N → ℝ) (t : ℝ) : ℝ :=
  chebyshevExpansionInterval L (chebyshevGaussianFilter a c) t

theorem filteredOpenFunction_def (L a : ℝ) {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    filteredOpenFunction L a c t =
      chebyshevExpansionInterval L (chebyshevGaussianFilter a c) t := by rfl

@[simp] theorem filteredOpenFunction_cglNodeInterval {L : ℝ} (hL : L ≠ 0) (a : ℝ) {N : ℕ}
    (c : Fin N → ℝ) (j : Fin N) :
    filteredOpenFunction L a c (cglNodeInterval L N j) = filteredOpenSamples a c j := by
  rw [filteredOpenFunction, chebyshevExpansionInterval_cglNodeInterval hL, filteredOpenSamples]

@[fun_prop] theorem contDiff_filteredOpenFunction (L a : ℝ) {N : ℕ} (c : Fin N → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (filteredOpenFunction L a c) :=
  contDiff_chebyshevExpansionInterval L (chebyshevGaussianFilter a c) m

/-- Open-curve spectral reconstruction from filtered speed and angle Chebyshev coefficients. -/
def filteredOpenCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L a : ℝ) {N : ℕ}
    (shat θhat : Fin N → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  reconstructCurve p₀ 0 (filteredOpenFunction L a shat) (filteredOpenFunction L a θhat) t

theorem filteredOpenCurve_def (p₀ : EuclideanSpace ℝ (Fin 2)) (L a : ℝ) {N : ℕ}
    (shat θhat : Fin N → ℝ) (t : ℝ) : filteredOpenCurve p₀ L a shat θhat t =
      reconstructCurve p₀ 0 (filteredOpenFunction L a shat)
        (filteredOpenFunction L a θhat) t := by rfl

@[simp] theorem filteredOpenCurve_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (L a : ℝ) {N : ℕ}
    (shat θhat : Fin N → ℝ) : filteredOpenCurve p₀ L a shat θhat 0 = p₀ := by
  rw [filteredOpenCurve, reconstructCurve_self]

/-- Every filtered open curve is globally `C^∞` smooth on `ℝ`. -/
@[fun_prop] theorem contDiff_filteredOpenCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L a : ℝ) {N : ℕ}
    (shat θhat : Fin N → ℝ) : ContDiff ℝ ∞ (filteredOpenCurve p₀ L a shat θhat) :=
  contDiff_reconstructCurve_infty
    (contDiff_filteredOpenFunction L a shat ∞) (contDiff_filteredOpenFunction L a θhat ∞)

theorem tangentVec_filteredOpenCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L a : ℝ) {N : ℕ}
    (shat θhat : Fin N → ℝ) (t : ℝ) : tangentVec (filteredOpenCurve p₀ L a shat θhat) t =
      filteredOpenFunction L a shat t • unitVec (filteredOpenFunction L a θhat t) :=
  tangentVec_reconstructCurve (contDiff_filteredOpenFunction L a shat 0).continuous
    (contDiff_filteredOpenFunction L a θhat 0).continuous t
end OpenCurveFiltering

/-! ### Section 5: Non-Degenerate Open-Curve Chebyshev Benchmark Witness -/
section Witnesses
/-- Concrete non-degenerate open-curve witness on `[0, 1]` (`L = 1`, `N = 3`) for
`γ(t) = (t, t^2)`. -/
theorem parabola_open_chebyshev_witness :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint t (t ^ 2)
    let xSamp : Fin 3 → ℝ := fun j ↦ coordX (γ (cglNodeInterval 1 3 j))
    let ySamp : Fin 3 → ℝ := fun j ↦ coordY (γ (cglNodeInterval 1 3 j))
    let xHat := discreteChebyshevCoeff (n := 3) (by omega) xSamp
    let yHat := discreteChebyshevCoeff (n := 3) (by omega) ySamp
    let dxHat := (2 / 1 : ℝ) • chebyshevDiffCoeffs xHat
    let dyHat := (2 / 1 : ℝ) • chebyshevDiffCoeffs yHat
    xHat = ![1 / 2, 1 / 2, 0] ∧ yHat = ![3 / 8, 1 / 2, 1 / 8] ∧
      (∀ t : ℝ, chebyshevExpansionInterval 1 xHat t = t) ∧
      (∀ t : ℝ, chebyshevExpansionInterval 1 yHat t = t ^ 2) ∧
      (∀ t : ℝ, chebyshevExpansionInterval 1 dxHat t = 1) ∧
      (∀ t : ℝ, chebyshevExpansionInterval 1 dyHat t = 2 * t) ∧
      ContDiff ℝ ∞ (filteredOpenCurve (γ 0) 1 1 dxHat dyHat) := by
  intro γ xSamp ySamp xHat yHat dxHat dyHat
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have hnodes : cglNodeInterval 1 3 = ![0, 1 / 2, 1] := by
    ext j; rw [cglNodeInterval_apply, hcgl]; fin_cases j <;> norm_num
  have hx_samp : xSamp = ![0, 1 / 2, 1] := by ext j; simp [xSamp, hnodes, γ]
  have hy_samp : ySamp = ![0, 1 / 4, 1] := by
    ext j; simp only [ySamp, hnodes, γ, coordY_planarPoint]; fin_cases j <;> norm_num
  have hxHat : xHat = ![1 / 2, 1 / 2, 0] := by
    symm; apply discreteChebyshevCoeff_eq_of_collocation (by omega)
    intro i; rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hcgl, hx_samp]
    fin_cases i <;> simp [Polynomial.Chebyshev.T_two]; norm_num
  have hyHat : yHat = ![3 / 8, 1 / 2, 1 / 8] := by
    symm; apply discreteChebyshevCoeff_eq_of_collocation (by omega)
    intro i; rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hcgl, hy_samp]
    fin_cases i <;> simp [Polynomial.Chebyshev.T_two] <;> norm_num
  have hx_id : ∀ t : ℝ, chebyshevExpansionInterval 1 xHat t = t := fun t ↦ by
    rw [chebyshevExpansionInterval_def, chebyshevExpansion_eq_sum, Fin.sum_univ_three, hxHat,
      toUnitInterval_def]; simp; ring
  have hy_id : ∀ t : ℝ, chebyshevExpansionInterval 1 yHat t = t ^ 2 := fun t ↦ by
    rw [chebyshevExpansionInterval_def, chebyshevExpansion_eq_sum, Fin.sum_univ_three, hyHat,
      toUnitInterval_def]; simp [Polynomial.Chebyshev.T_two]; ring
  exact ⟨hxHat, hyHat, hx_id, hy_id,
    fun t ↦ by rw [← deriv_chebyshevExpansionInterval 1 xHat t,
      show chebyshevExpansionInterval 1 xHat = id from funext hx_id, deriv_id],
    fun t ↦ by
      rw [← deriv_chebyshevExpansionInterval 1 yHat t,
        show chebyshevExpansionInterval 1 yHat = fun τ : ℝ ↦ τ ^ 2 from funext hy_id]
      simp [mul_comm],
    contDiff_filteredOpenCurve (γ 0) 1 1 dxHat dyHat⟩
end Witnesses
end Papers.arxiv_2301_04241
