module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Detlefs, Wolfdieter Lang, "Improved
   Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence",
   arXiv:2304.12937, https://arxiv.org/abs/2304.12937. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Multisection
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.List.Sublists
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multi-Section of a Sequence and Vandermonde Root-of-Unity Inversion

This module formalizes Section 2 (Multi-Section of a sequence, Eqs. 1–13 and Example 1) of
Gary Detlefs and Wolfdieter Lang, *"Improved Formula for the Multi-Section of the Linear
Three-Term Recurrence Sequence"* (`arXiv:2304.12937`), building on
`PaperLib.RingTheory.PowerSeries.Multisection`.

## Main declarations

* `Papers.arxiv_2304_12937.sectionOgf`, `Papers.arxiv_2304_12937.sectionOgf_decomposition`,
  `Papers.arxiv_2304_12937.sectionPoly`, `Papers.arxiv_2304_12937.sectionPoly_decomposition`:
  the $l$-th part of the $m$-section ordinary generating function `G(m, l, x)` and section
  polynomial, together with the fundamental $m$-section decomposition.
* `Papers.arxiv_2304_12937.rootOfUnity`, `Papers.arxiv_2304_12937.isPrimitiveRoot_rootOfUnity`,
  `Papers.arxiv_2304_12937.vandermondeMat`,
  `Papers.arxiv_2304_12937.vandermondeMat_sectionOgf_eq`,
  `Papers.arxiv_2304_12937.vandermondeMat_sectionPoly_eval`,
  `Papers.arxiv_2304_12937.vandermondeMat_tsum_sectionOgf_eq`: complex $m$-th roots of unity
  $w(m, k) = e^{2\pi i k/m}$, the scaled Vandermonde matrix $V_m(x)$, and the linear system
  for $m$-sections.
* `Papers.arxiv_2304_12937.deletedRootList`, `Papers.arxiv_2304_12937.chooseSublists`,
  `Papers.arxiv_2304_12937.vandermondeNum`, `Papers.arxiv_2304_12937.vandermondeDenom`,
  `Papers.arxiv_2304_12937.vandermondeInv`,
  `Papers.arxiv_2304_12937.vandermondeNum_eq_cofactorNum`,
  `Papers.arxiv_2304_12937.vandermondeDenom_eq_cofactorDenom`,
  `Papers.arxiv_2304_12937.vandermondeInv_entry_eq`: explicit deleted-root elementary
  symmetric list construction of $V_m^{-1}(x) = N(m, l, j, x) / DN(m, j, x)$, bridge lemmas
  to `Matrix.vandermondeCofactorInv`, two-sided matrix inversion, and entrywise closed form.
* `Papers.arxiv_2304_12937.sectionOgf_eq_sum_vandermondeInv`,
  `Papers.arxiv_2304_12937.sectionOgf_expand_eq_sum_vandermondeInv`,
  `Papers.arxiv_2304_12937.sectionPoly_eval_eq_sum_vandermondeInv`,
  `Papers.arxiv_2304_12937.tsum_sectionOgf_eq_sum_vandermondeInv`: multi-section recovery
  formulas for formal power series, polynomials, and convergent complex power series.
* `Papers.arxiv_2304_12937.omega3`, `Papers.arxiv_2304_12937.vandermondeInv_three_eq`,
  `Papers.arxiv_2304_12937.trisection_part0_ogf`,
  `Papers.arxiv_2304_12937.trisection_part1_ogf`,
  `Papers.arxiv_2304_12937.trisection_part2_ogf`: Example 1 ($m = 3$ trisection), including
  the hand-computed $V_3^{-1}(x)$ entries and trisection formulas for formal power series,
  polynomials, and convergent complex series.

## Source correspondence

Formalization of `main.tex`, Section 2 (lines 112–168):

* Eq. (1): `sectionOgf`, `sectionOgf_decomposition`, `sectionPoly_decomposition`.
* Eq. (2): `rootOfUnity`, `rootOfUnity_eq_pow`, `isPrimitiveRoot_rootOfUnity`, `vandermondeMat`,
  `vandermondeMat_apply`.
* Eq. (3): `vandermondeMat_sectionOgf_eq`, `vandermondeMat_one_sectionOgf_eq`,
  `vandermondeMat_sectionPoly_eval`, `vandermondeMat_tsum_sectionOgf_eq`.
* Eqs. (4)–(8): `vandermondeInv` (Eq. 4), `vandermondeDenom` (Eq. 5), `vandermondeNum` (Eq. 6),
  `chooseSublists` (Eq. 7), `deletedRootList` (Eq. 8), `length_deletedRootList`,
  `length_chooseSublists`, `length_mem_chooseSublists`, `vandermondeNum_eq_cofactorNum`,
  `vandermondeDenom_eq_cofactorDenom`, `vandermondeInv_eq_cofactorInv`,
  `vandermondeMat_mul_vandermondeInv`, `vandermondeInv_mul_vandermondeMat`,
  `vandermondeInv_entry_eq`.
* Eq. (9): `sectionOgf_eq_sum_vandermondeInv`, `sectionOgf_expand_eq_sum_vandermondeInv`,
  `sectionPoly_eval_eq_sum_vandermondeInv`, `tsum_sectionOgf_eq_sum_vandermondeInv`.
* Example 1, Eq. (10): `omega3`, `omega3_eq_rootOfUnity`, `star_omega3_eq`, `star_omega3_sq`,
  `isPrimitiveRoot_omega3`, `vandermondeDenom_three_two`, `vandermondeNum_three_one_two`,
  `vandermondeInv_three_one_two`, `vandermondeInv_three_eq`.
* Example 1, Eqs. (11)–(13): `trisection_part0_ogf`, `trisection_part1_ogf`,
  `trisection_part2_ogf`, `trisection_part0_expand_ogf`, `trisection_part1_expand_ogf`,
  `trisection_part2_expand_ogf`, `trisection_part0_poly`, `trisection_part1_poly`,
  `trisection_part2_poly`, `trisection_part0_tsum`, `trisection_part1_tsum`,
  `trisection_part2_tsum`, `trisection_part1_source_discrepancy`,
  `trisection_part2_source_discrepancy`.

## Formalization Notes

1. In `main.tex` (line 118), the $m$-th roots of unity are
   written as $w(m, k) = e^{2\pi k/m}$ with the imaginary unit $i$ omitted from the exponent
   $e^{2\pi i k/m}$ (whereas Example 1 on line 155 uses
   $w(3, 1) = \frac{1}{2}(-1 + \sqrt{3}\,i) = e^{2\pi i/3}$). Here `rootOfUnity m k` uses
   `Complex.exp (2 * Real.pi * Complex.I * k / m)`.
2. In `main.tex` (lines 163–164, Eqs. 12–13), substituting
   $x \mapsto x^{1/3}$ into Eq. (10) via Eq. (9) yields prefactors $\frac{1}{3 x^{1/3}}$ and
   $\frac{1}{3 x^{2/3}}$ (i.e., $\frac{1}{3u}$ and $\frac{1}{3u^2}$ for $u^3 = x$) rather than
   $\frac{1}{3x}$ and $\frac{1}{3x^2}$; see `trisection_part1_source_discrepancy` and
   `trisection_part2_source_discrepancy` for explicit counterexamples at $x = 8$, $u = 2$.
3. In `main.tex` (lines 130, 151, 158), the inverse matrix
   $V_m^{-1}(x)$ requires $x \neq 0$, which is stated explicitly in the inversion and recovery
   lemmas below.
-/

@[expose] public section

namespace Papers.arxiv_2304_12937

open scoped PowerSeries

/-! ### 1. Multi-Section Ordinary Generating Function and Section Polynomials -/

section SectionOgf

variable {R : Type*} [CommSemiring R]

/-- The `l`-th part of the `m`-section ordinary generating function of a formal power series
`f : R⟦X⟧`, defined by `∑ n ≥ 0, coeff (m * n + l) f * X ^ n`. -/
noncomputable def sectionOgf (m l : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  f.multisection m l

/-- Unfolding formula for `sectionOgf`. -/
theorem sectionOgf_def (m l : ℕ) (f : R⟦X⟧) :
    sectionOgf m l f = f.multisection m l :=
  rfl

/-- Coefficient formula for `sectionOgf`: the `n`-th coefficient of `sectionOgf m l f` is the
`(m * n + l)`-th coefficient of `f`. -/
@[simp, grind =]
theorem coeff_sectionOgf (m l n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (sectionOgf m l f) = PowerSeries.coeff (m * n + l) f := by
  rw [sectionOgf_def, PowerSeries.coeff_multisection]

/-- Extensionality for `sectionOgf`. -/
theorem sectionOgf_ext {m l : ℕ} {f g : R⟦X⟧}
    (h : ∀ n, PowerSeries.coeff (m * n + l) f = PowerSeries.coeff (m * n + l) g) :
    sectionOgf m l f = sectionOgf m l g := by
  ext n
  simp [h n]

/-- Additivity of `sectionOgf`. -/
theorem sectionOgf_add (m l : ℕ) (f g : R⟦X⟧) :
    sectionOgf m l (f + g) = sectionOgf m l f + sectionOgf m l g := by
  ext n
  simp

/-- Finite-sum compatibility of `sectionOgf`. -/
theorem sectionOgf_sum {ι : Type*} (s : Finset ι) (m l : ℕ) (f : ι → R⟦X⟧) :
    sectionOgf m l (∑ i ∈ s, f i) = ∑ i ∈ s, sectionOgf m l (f i) := by
  ext n
  simp

/-- Constant-series multiplication compatibility of `sectionOgf`. -/
theorem sectionOgf_C_mul (m l : ℕ) (a : R) (f : R⟦X⟧) :
    sectionOgf m l (PowerSeries.C a * f) = PowerSeries.C a * sectionOgf m l f := by
  ext n
  simp

end SectionOgf

section SectionOgfRing

variable {R : Type*} [CommRing R]

/-- **Fundamental `m`-section decomposition** of a formal power series: for any `m ≠ 0`,
`∑ l ∈ Finset.range m, X ^ l * PowerSeries.expand m hm (sectionOgf m l f) = f`. -/
theorem sectionOgf_decomposition {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    ∑ l ∈ Finset.range m, PowerSeries.X ^ l * PowerSeries.expand m hm (sectionOgf m l f) = f := by
  simp_rw [sectionOgf_def]
  exact PowerSeries.sum_X_pow_mul_expand_multisection hm f

/-- `Fin m`-indexed version of `sectionOgf_decomposition`. -/
theorem sectionOgf_decomposition_fin {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    ∑ l : Fin m, PowerSeries.X ^ (l : ℕ) * PowerSeries.expand m hm (sectionOgf m l f) = f := by
  rw [Fin.sum_univ_eq_sum_range fun l ↦
    PowerSeries.X ^ l * PowerSeries.expand m hm (sectionOgf m l f)]
  exact sectionOgf_decomposition hm f

/-- Left-shifted orthogonality of `PowerSeries.expand` and `sectionOgf`. -/
theorem sectionOgf_X_pow_mul_expand {m : ℕ} (hm : m ≠ 0) {l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    sectionOgf m l (PowerSeries.X ^ l * PowerSeries.expand m hm f) = f := by
  rw [sectionOgf_def]
  exact PowerSeries.multisection_X_pow_mul_expand hm hl f

end SectionOgfRing

section SectionPoly

/-- The `l`-th part of the `m`-section of a polynomial `P : Polynomial R`, extracting the
coefficients `P.coeff (m * n + l)`. -/
noncomputable def sectionPoly {R : Type*} [Semiring R] (P : Polynomial R) (m l : ℕ) :
    Polynomial R :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff (m * n + l)) * Polynomial.X ^ n

/-- Unfolding formula for `sectionPoly`. -/
theorem sectionPoly_def {R : Type*} [Semiring R] (P : Polynomial R) (m l : ℕ) :
    sectionPoly P m l =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff (m * n + l)) * Polynomial.X ^ n :=
  rfl

/-- Coefficient formula for `sectionPoly`: for `m ≠ 0`, the `n`-th coefficient of
`sectionPoly P m l` equals `P.coeff (m * n + l)`. -/
@[simp, grind =]
theorem coeff_sectionPoly {R : Type*} [Semiring R] {m : ℕ} (hm : m ≠ 0) (P : Polynomial R)
    (l n : ℕ) :
    (sectionPoly P m l).coeff n = P.coeff (m * n + l) := by
  rw [sectionPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < P.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _hk hkn
      exact ite_eq_right hkn.symm
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hn)).elim
  · have hsum0 : ∑ k ∈ Finset.range (P.natDegree + 1),
        (if n = k then P.coeff (m * k + l) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact ite_eq_right (by omega)
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hmn : n ≤ m * n := Nat.le_mul_of_pos_left n hm_pos
    have hdeg : P.natDegree < m * n + l := by omega
    rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]

/-- Coercing `sectionPoly P m l` to `R⟦X⟧` yields `sectionOgf m l (P : R⟦X⟧)` for `m ≠ 0`. -/
theorem coe_sectionPoly_eq_sectionOgf {R : Type*} [CommSemiring R] {m : ℕ} (hm : m ≠ 0)
    (P : Polynomial R) (l : ℕ) :
    ((sectionPoly P m l : Polynomial R) : R⟦X⟧) = sectionOgf m l (P : R⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_sectionPoly hm, coeff_sectionOgf, Polynomial.coeff_coe]

/-- Polynomial `m`-section decomposition: for `m ≠ 0`,
`∑ l ∈ Finset.range m, Polynomial.X ^ l * Polynomial.expand R m (sectionPoly P m l) = P`. -/
theorem sectionPoly_decomposition {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (P : Polynomial R) :
    ∑ l ∈ Finset.range m,
        Polynomial.X ^ l * Polynomial.expand R m (sectionPoly P m l) =
      P := by
  apply Polynomial.coe_injective
  have hcoe_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial R),
      ((∑ i ∈ s, g i : Polynomial R) : R⟦X⟧) = ∑ i ∈ s, ((g i : Polynomial R) : R⟦X⟧) := by
    intro s g
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hcoe_sum]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hexp : ∀ l : ℕ,
      ((Polynomial.expand R m (sectionPoly P m l) : Polynomial R) : R⟦X⟧) =
        PowerSeries.expand m hm ((sectionPoly P m l : Polynomial R) : R⟦X⟧) := by
    intro l
    ext n
    rw [Polynomial.coeff_coe]
    by_cases hdvd : m ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      rw [PowerSeries.coeff_expand_mul, Polynomial.coeff_coe,
        Polynomial.coeff_expand_mul' hm_pos]
    · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hdvd, Polynomial.coeff_expand hm_pos,
        ite_eq_right hdvd]
  have hsum :
      ∑ l ∈ Finset.range m,
          ((Polynomial.X ^ l * Polynomial.expand R m (sectionPoly P m l) : Polynomial R) :
            R⟦X⟧) =
        ∑ l ∈ Finset.range m,
          PowerSeries.X ^ l * PowerSeries.expand m hm (sectionOgf m l (P : R⟦X⟧)) := by
    refine Finset.sum_congr rfl fun l _hl ↦ ?_
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hexp l,
      coe_sectionPoly_eq_sectionOgf hm]
  rw [hsum]
  exact sectionOgf_decomposition hm (P : R⟦X⟧)

end SectionPoly

/-! ### 2. Complex Roots of Unity, Vandermonde Matrix, and Linear System -/

section VandermondeSystem

/-- The `k`-th complex `m`-th root of unity `w(m, k) = exp(2 * π * I * k / m)`. -/
noncomputable def rootOfUnity (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / m)

/-- Unfolding formula for `rootOfUnity`. -/
theorem rootOfUnity_def (m k : ℕ) :
    rootOfUnity m k = Complex.exp (2 * Real.pi * Complex.I * k / m) :=
  rfl

/-- At `k = 0`, `rootOfUnity m 0 = 1`. -/
@[simp]
theorem rootOfUnity_zero (m : ℕ) : rootOfUnity m 0 = 1 := by
  simp [rootOfUnity_def]

/-- Power formula `rootOfUnity m k = (rootOfUnity m 1) ^ k`. -/
theorem rootOfUnity_eq_pow (m k : ℕ) : rootOfUnity m k = (rootOfUnity m 1) ^ k := by
  rw [rootOfUnity_def, rootOfUnity_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Every `rootOfUnity m k` satisfies `(rootOfUnity m k) ^ m = 1`. -/
theorem rootOfUnity_pow_self (m k : ℕ) : (rootOfUnity m k) ^ m = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [rootOfUnity_def, ← Complex.exp_nat_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * k / m) = k * (2 * Real.pi * Complex.I) := by
      field_simp [hmC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- For `m ≠ 0`, `rootOfUnity m 1` is a primitive `m`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_rootOfUnity {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (rootOfUnity m 1) m := by
  rw [rootOfUnity_def]
  simpa using Complex.isPrimitiveRoot_exp m hm

/-- Every `rootOfUnity m k` has complex norm `1`. -/
theorem norm_rootOfUnity (m k : ℕ) : ‖rootOfUnity m k‖ = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [rootOfUnity_def]
  · exact Complex.norm_eq_one_of_pow_eq_one (rootOfUnity_pow_self m k) hm

/-- The `m × m` scaled Vandermonde matrix `V_m(ζ, x)` with `(k, l)` entry `(ζ ^ k * x) ^ l`. -/
def vandermondeMat {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.vandermondeScaled ζ x m

/-- Unfolding formula for `vandermondeMat`. -/
theorem vandermondeMat_def {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) :
    vandermondeMat ζ x m = Matrix.vandermondeScaled ζ x m :=
  rfl

/-- Entry formula for `vandermondeMat`: `[V_m(ζ, x)]_{k, l} = (ζ ^ k * x) ^ l`. -/
@[simp, grind =]
theorem vandermondeMat_apply {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) (k l : Fin m) :
    vandermondeMat ζ x m k l = (ζ ^ (k : ℕ) * x) ^ (l : ℕ) :=
  rfl

/-- Rescaling commutes with `PowerSeries.expand`:
`(PowerSeries.expand m hm g).rescale x = PowerSeries.expand m hm (g.rescale (x ^ m))`. -/
theorem rescale_expand {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (x : R) (g : R⟦X⟧) :
    (PowerSeries.expand m hm g).rescale x = PowerSeries.expand m hm (g.rescale (x ^ m)) := by
  ext n
  rw [PowerSeries.coeff_rescale]
  by_cases hdvd : m ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale,
      pow_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hdvd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hdvd, mul_zero]

private lemma rescale_C_eq {R : Type*} [CommRing R] (x c : R) :
    PowerSeries.rescale x (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [PowerSeries.coeff_rescale]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C, ite_eq_right hn, mul_zero]

private lemma rescale_X_eq {R : Type*} [CommRing R] (x : R) :
    PowerSeries.rescale x PowerSeries.X = PowerSeries.C x * PowerSeries.X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [PowerSeries.coeff_X, hn]

/-- **Vandermonde linear system for `m`-section o.g.f.s**: for `ζ ^ m = 1`, `m ≠ 0`, and
`k : Fin m`, the weighted sum of `X ^ l * expand m hm ((sectionOgf m l f).rescale (x ^ m))`
with weights `vandermondeMat ζ x m k l` equals `f.rescale (ζ ^ k * x)`. -/
theorem vandermondeMat_sectionOgf_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : ζ ^ m = 1) (x : R) (f : R⟦X⟧) (k : Fin m) :
    ∑ l : Fin m, PowerSeries.C (vandermondeMat ζ x m k l) * PowerSeries.X ^ (l : ℕ) *
        PowerSeries.expand m hm ((sectionOgf m l f).rescale (x ^ m)) =
      f.rescale (ζ ^ (k : ℕ) * x) := by
  have hbase := congrArg (PowerSeries.rescale x)
    (PowerSeries.sum_fin_X_pow_mul_expand_multisection_rescale hm hζ f k)
  rw [map_sum, PowerSeries.rescale_rescale] at hbase
  refine Eq.trans ?_ hbase
  refine Finset.sum_congr rfl fun l _hl ↦ ?_
  simp only [map_mul, map_pow, rescale_C_eq, rescale_X_eq,
    rescale_expand hm x (f.multisection m l), vandermondeMat_apply, sectionOgf_def, mul_pow]
  ring

/-- Unrescaled (`x = 1`) Vandermonde linear system for `m`-section o.g.f.s. -/
theorem vandermondeMat_one_sectionOgf_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : ζ ^ m = 1) (f : R⟦X⟧) (k : Fin m) :
    ∑ l : Fin m, PowerSeries.C (vandermondeMat ζ 1 m k l) * PowerSeries.X ^ (l : ℕ) *
        PowerSeries.expand m hm (sectionOgf m l f) =
      f.rescale (ζ ^ (k : ℕ)) := by
  have h := vandermondeMat_sectionOgf_eq hm hζ (1 : R) f k
  simpa using h

/-- **Polynomial evaluation form of the Vandermonde linear system**: for `ζ ^ m = 1`, `m ≠ 0`,
and `k : Fin m`,
`∑ l : Fin m, vandermondeMat ζ x m k l * (sectionPoly P m l).eval (x ^ m) = P.eval (ζ ^ k * x)`. -/
theorem vandermondeMat_sectionPoly_eval {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : ζ ^ m = 1) (x : R) (P : Polynomial R) (k : Fin m) :
    ∑ l : Fin m, vandermondeMat ζ x m k l * (sectionPoly P m l).eval (x ^ m) =
      P.eval (ζ ^ (k : ℕ) * x) := by
  have hdec := congrArg (Polynomial.eval (ζ ^ (k : ℕ) * x)) (sectionPoly_decomposition hm P)
  rw [← Polynomial.coe_evalRingHom, map_sum, ← Fin.sum_univ_eq_sum_range] at hdec
  refine Eq.trans ?_ hdec
  refine Finset.sum_congr rfl fun l _hl ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.expand_eval, vandermondeMat_apply]
  have hpow : (ζ ^ (k : ℕ) * x) ^ m = x ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) m, pow_mul, hζ, one_pow, one_mul]
  rw [hpow]

/-- Constant-polynomial composition form of `vandermondeMat_sectionPoly_eval`. -/
theorem vandermondeMat_sectionPoly_comp {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : ζ ^ m = 1) (x : R) (P : Polynomial R) (k : Fin m) :
    P.comp (Polynomial.C (ζ ^ (k : ℕ) * x)) =
      Polynomial.C (∑ l : Fin m, vandermondeMat ζ x m k l * (sectionPoly P m l).eval (x ^ m)) := by
  rw [vandermondeMat_sectionPoly_eval hm hζ x P k, Polynomial.comp_C]

private def finProdNatEquiv {m : ℕ} (hm : 0 < m) : Fin m × ℕ ≃ ℕ where
  toFun p := m * p.2 + (p.1 : ℕ)
  invFun n := (⟨n % m, Nat.mod_lt n hm⟩, n / m)
  left_inv p := by
    ext
    · simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.mul_add_div hm, Nat.div_eq_of_lt p.1.isLt]
  right_inv n := Nat.div_add_mod n m

private lemma tsum_split_mod {m : ℕ} (hm : 0 < m) {g : ℕ → ℂ} (hg : Summable g) :
    ∑' n : ℕ, g n = ∑ r : Fin m, ∑' q : ℕ, g (m * q + (r : ℕ)) := by
  have hprod : Summable (fun p : Fin m × ℕ ↦ g (m * p.2 + (p.1 : ℕ))) :=
    (finProdNatEquiv hm).summable_iff.mpr hg
  have hfib : ∀ r : Fin m, Summable (fun q : ℕ ↦ g (m * q + (r : ℕ))) := by
    intro r
    refine hg.comp_injective fun q₁ q₂ hq ↦ ?_
    exact Nat.mul_left_cancel hm (Nat.add_right_cancel hq)
  have hts : ∑' n : ℕ, g n = ∑' p : Fin m × ℕ, g (m * p.2 + (p.1 : ℕ)) :=
    ((finProdNatEquiv hm).tsum_eq g).symm
  rw [hts, hprod.tsum_prod' hfib, tsum_fintype]

private lemma tsum_rescale_eq_sum_vandermondeMat {ζ u : ℂ} {m : ℕ} (hm : m ≠ 0)
    (hζ : ζ ^ m = 1) (f : ℂ⟦X⟧) (hf : Summable fun n : ℕ ↦ PowerSeries.coeff n f * u ^ n)
    (k : Fin m) :
    ∑' n : ℕ, PowerSeries.coeff n f * (ζ ^ (k : ℕ) * u) ^ n =
      ∑ r : Fin m, vandermondeMat ζ u m k r *
        ∑' q : ℕ, PowerSeries.coeff q (sectionOgf m r f) * (u ^ m) ^ q := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hm
  have hsum_k : Summable fun n : ℕ ↦ PowerSeries.coeff n f * (ζ ^ (k : ℕ) * u) ^ n := by
    refine Summable.of_norm_bounded hf.norm fun n ↦ ?_
    simp only [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, le_rfl]
  rw [tsum_split_mod hm_pos hsum_k]
  refine Finset.sum_congr rfl fun r _hr ↦ ?_
  have hzu : (ζ ^ (k : ℕ) * u) ^ m = u ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) m, pow_mul, hζ, one_pow, one_mul]
  have hpow : ∀ q : ℕ,
      PowerSeries.coeff (m * q + (r : ℕ)) f * (ζ ^ (k : ℕ) * u) ^ (m * q + (r : ℕ)) =
        vandermondeMat ζ u m k r *
          (PowerSeries.coeff q (sectionOgf m r f) * (u ^ m) ^ q) := by
    intro q
    rw [vandermondeMat_apply, coeff_sectionOgf, pow_add, pow_mul, hzu]
    ring
  simp_rw [hpow, tsum_mul_left]

/-- **Convergent complex power series form of the Vandermonde linear system**: for `ζ ^ m = 1`,
`m ≠ 0`, `k : Fin m`, and `Summable (fun n ↦ PowerSeries.coeff n f * x ^ n)`,
`∑ l : Fin m, vandermondeMat ζ x m k l * ∑' n, coeff n (sectionOgf m l f) * (x ^ m) ^ n =`
`∑' n, coeff n f * (ζ ^ k * x) ^ n`. -/
theorem vandermondeMat_tsum_sectionOgf_eq {ζ x : ℂ} {m : ℕ} (hm : m ≠ 0) (hζ : ζ ^ m = 1)
    (f : ℂ⟦X⟧) (hf : Summable fun n : ℕ ↦ PowerSeries.coeff n f * x ^ n) (k : Fin m) :
    ∑ l : Fin m, vandermondeMat ζ x m k l *
        ∑' n : ℕ, PowerSeries.coeff n (sectionOgf m l f) * (x ^ m) ^ n =
      ∑' n : ℕ, PowerSeries.coeff n f * (ζ ^ (k : ℕ) * x) ^ n :=
  (tsum_rescale_eq_sum_vandermondeMat hm hζ f hf k).symm

end VandermondeSystem

/-! ### 3. Deleted-Root Elementary Symmetric Vandermonde Inverse -/

section VandermondeInverse

/-- The ordered list `P(m, j) = [ζ^0, ..., ζ^(j-1), ζ^(j+1), ..., ζ^(m-1)]` of `m`-th roots of
unity with the `j`-th entry deleted. -/
def deletedRootList {R : Type*} [Monoid R] (ζ : R) (m : ℕ) (j : Fin m) : List R :=
  ((List.finRange m).erase j).map (fun i : Fin m ↦ ζ ^ (i : ℕ))

/-- Unfolding formula for `deletedRootList`. -/
theorem deletedRootList_def {R : Type*} [Monoid R] (ζ : R) (m : ℕ) (j : Fin m) :
    deletedRootList ζ m j = ((List.finRange m).erase j).map (fun i : Fin m ↦ ζ ^ (i : ℕ)) :=
  rfl

/-- Length formula `#P(m, j) = m - 1` for `deletedRootList`. -/
@[simp]
theorem length_deletedRootList {R : Type*} [Monoid R] (ζ : R) (m : ℕ) (j : Fin m) :
    (deletedRootList ζ m j).length = m - 1 := by
  simp [deletedRootList_def, List.length_erase_of_mem (List.mem_finRange j)]

/-- Order-preserving list `choose(L, k)` of all length-`k` sublists of `L`. -/
def chooseSublists {α : Type*} (L : List α) (k : ℕ) : List (List α) :=
  L.sublistsLen k

/-- Unfolding formula for `chooseSublists`. -/
theorem chooseSublists_def {α : Type*} (L : List α) (k : ℕ) :
    chooseSublists L k = L.sublistsLen k :=
  rfl

/-- Length formula `#choose(L, k) = Nat.choose L.length k` for `chooseSublists`. -/
@[simp]
theorem length_chooseSublists {α : Type*} (L : List α) (k : ℕ) :
    (chooseSublists L k).length = Nat.choose L.length k :=
  List.length_sublistsLen k L

/-- Every sublist in `chooseSublists L k` has length `k`. -/
theorem length_mem_chooseSublists {α : Type*} {L : List α} {k : ℕ} {s : List α}
    (hs : s ∈ chooseSublists L k) :
    s.length = k :=
  List.length_of_sublistsLen hs

/-- Length formula `#Ch(m, l, j) = Nat.choose (m - 1) l` for `chooseSublists` on
`deletedRootList` when `l ≤ m - 1`. -/
theorem length_chooseSublists_deletedRootList {R : Type*} [Monoid R] (ζ : R) {m : ℕ}
    (j : Fin m) {l : ℕ} (hl : l ≤ m - 1) :
    (chooseSublists (deletedRootList ζ m j) (m - 1 - l)).length = Nat.choose (m - 1) l := by
  rw [length_chooseSublists, length_deletedRootList, Nat.choose_symm hl]

/-- `Fin m`-indexed length formula `#Ch(m, l, j) = Nat.choose (m - 1) l`. -/
theorem length_chooseSublists_deletedRootList_fin {R : Type*} [Monoid R] (ζ : R) {m : ℕ}
    (l j : Fin m) :
    (chooseSublists (deletedRootList ζ m j) (m - 1 - (l : ℕ))).length =
      Nat.choose (m - 1) (l : ℕ) :=
  length_chooseSublists_deletedRootList ζ j (Nat.le_sub_one_of_lt l.isLt)

/-- Deleted-root elementary symmetric numerator `N(m, l, j, x)` of `V_m^{-1}(x)`:
`(-1) ^ l * x ^ (m - 1 - l) * ∑ s ∈ choose(P(m, j), m - 1 - l), s.prod`. -/
def vandermondeNum {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (l j : Fin m) : R :=
  (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) *
    ((chooseSublists (deletedRootList ζ m j) (m - 1 - (l : ℕ))).map List.prod).sum

/-- Unfolding formula for `vandermondeNum`. -/
theorem vandermondeNum_def {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (l j : Fin m) :
    vandermondeNum ζ x l j =
      (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) *
        ((chooseSublists (deletedRootList ζ m j) (m - 1 - (l : ℕ))).map List.prod).sum :=
  rfl

/-- Deleted-root product denominator `DN(m, j, x)` of `V_m^{-1}(x)`:
`x ^ (m - 1) * ∏ i ≠ j, (ζ ^ i - ζ ^ j)`. -/
def vandermondeDenom {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (j : Fin m) : R :=
  x ^ (m - 1) * ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))

/-- Unfolding formula for `vandermondeDenom`. -/
theorem vandermondeDenom_def {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (j : Fin m) :
    vandermondeDenom ζ x j =
      x ^ (m - 1) *
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)) :=
  rfl

private lemma prod_X_add_C_list_eq_sum_sublistsLen {R : Type*} [CommRing R] (L : List R) :
    ((L.map fun r : R ↦ Polynomial.X + Polynomial.C r) : Multiset (Polynomial R)).prod =
      ∑ d ∈ Finset.range (L.length + 1),
        Polynomial.C (((L.sublistsLen d).map List.prod).sum) * Polynomial.X ^ (L.length - d) := by
  induction L with
  | nil =>
    simp
  | cons a L ih =>
    have hcons :
        (((Polynomial.X + Polynomial.C a) ::
            (L.map fun r : R ↦ Polynomial.X + Polynomial.C r) : List (Polynomial R)) :
          Multiset (Polynomial R)) =
        (Polynomial.X + Polynomial.C a) ::ₘ
          ((L.map fun r : R ↦ Polynomial.X + Polynomial.C r) : Multiset (Polynomial R)) :=
      rfl
    rw [List.map_cons, hcons, Multiset.prod_cons, ih]
    set n := L.length
    have hsplit :
        (Polynomial.X + Polynomial.C a) *
          ∑ d ∈ Finset.range (n + 1),
            Polynomial.C (((L.sublistsLen d).map List.prod).sum) * Polynomial.X ^ (n - d) =
          (∑ d ∈ Finset.range (n + 1),
            Polynomial.C (((L.sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ (n + 1 - d)) +
          (∑ d ∈ Finset.range (n + 1),
            Polynomial.C (a * ((L.sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ (n - d)) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        have hexp : n + 1 - d = (n - d) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      · refine Finset.sum_congr rfl fun d _hd ↦ ?_
        rw [map_mul]
        ring
    rw [hsplit]
    have hfirst :
        ∑ d ∈ Finset.range (n + 1),
            Polynomial.C (((L.sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ (n + 1 - d) =
          Polynomial.C (((L.sublistsLen 0).map List.prod).sum) * Polynomial.X ^ (n + 1) +
            ∑ d ∈ Finset.range n,
              Polynomial.C (((L.sublistsLen (d + 1)).map List.prod).sum) *
                Polynomial.X ^ (n - d) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      rw [add_comm]
    have hsecond :
        ∑ d ∈ Finset.range (n + 1),
            Polynomial.C (a * ((L.sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ (n - d) =
          (∑ d ∈ Finset.range n,
            Polynomial.C (a * ((L.sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ (n - d)) +
            Polynomial.C (a * ((L.sublistsLen n).map List.prod).sum) * Polynomial.X ^ 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have hrhs :
        ∑ d ∈ Finset.range ((a :: L).length + 1),
            Polynomial.C ((((a :: L).sublistsLen d).map List.prod).sum) *
              Polynomial.X ^ ((a :: L).length - d) =
          Polynomial.C ((((a :: L).sublistsLen 0).map List.prod).sum) * Polynomial.X ^ (n + 1) +
            (∑ d ∈ Finset.range n,
              Polynomial.C ((((a :: L).sublistsLen (d + 1)).map List.prod).sum) *
                Polynomial.X ^ (n - d)) +
            Polynomial.C ((((a :: L).sublistsLen (n + 1)).map List.prod).sum) *
              Polynomial.X ^ 0 := by
      have hlen : (a :: L).length = n + 1 := List.length_cons
      rw [hlen, Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      ring
    rw [hfirst, hsecond, hrhs]
    have h0 :
        (((a :: L).sublistsLen 0).map List.prod).sum =
          ((L.sublistsLen 0).map List.prod).sum := by
      simp
    have hmid :
        ∀ d ∈ Finset.range n,
          (((a :: L).sublistsLen (d + 1)).map List.prod).sum =
            ((L.sublistsLen (d + 1)).map List.prod).sum +
              a * ((L.sublistsLen d).map List.prod).sum := by
      intro d _hd
      rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, List.map_map]
      congr 1
      have hmap :
          ((L.sublistsLen d).map (List.prod ∘ (a :: ·))) =
            ((L.sublistsLen d).map List.prod).map (a * ·) := by
        rw [List.map_map]
        refine List.map_congr_left fun s _hs ↦ ?_
        simp
      rw [hmap, List.sum_map_mul_left, List.map_id']
    have hlast :
        (((a :: L).sublistsLen (n + 1)).map List.prod).sum =
          a * ((L.sublistsLen n).map List.prod).sum := by
      have hlen : (a :: L).length = n + 1 := List.length_cons
      rw [← hlen, List.sublistsLen_length]
      have hL : L.length = n := rfl
      rw [← hL, List.sublistsLen_length]
      simp
    rw [h0, hlast]
    have hsum_eq :
        ∑ d ∈ Finset.range n,
            Polynomial.C ((((a :: L).sublistsLen (d + 1)).map List.prod).sum) *
              Polynomial.X ^ (n - d) =
          (∑ d ∈ Finset.range n,
            Polynomial.C (((L.sublistsLen (d + 1)).map List.prod).sum) *
              Polynomial.X ^ (n - d)) +
            ∑ d ∈ Finset.range n,
              Polynomial.C (a * ((L.sublistsLen d).map List.prod).sum) *
                Polynomial.X ^ (n - d) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hmid d hd, map_add, add_mul]
    rw [hsum_eq]
    ring

private lemma sum_map_prod_sublistsLen_eq_esymm {R : Type*} [CommRing R] (L : List R) (k : ℕ) :
    ((L.sublistsLen k).map List.prod).sum = (L : Multiset R).esymm k := by
  by_cases hk : k ≤ L.length
  · have h1 := prod_X_add_C_list_eq_sum_sublistsLen L
    have h2 := Multiset.prod_X_add_C_eq_sum_esymm (L : Multiset R)
    have hmult :
        ((L : Multiset R).map fun r : R ↦ Polynomial.X + Polynomial.C r).prod =
          ((L.map fun r : R ↦ Polynomial.X + Polynomial.C r) : Multiset (Polynomial R)).prod := by
      rw [Multiset.map_coe]
    have hcard : (L : Multiset R).card = L.length := Multiset.coe_card L
    rw [hmult, h1, hcard] at h2
    have hcoeff := congrArg (fun P : Polynomial R ↦ P.coeff (L.length - k)) h2
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    have hlhs :
        ∑ d ∈ Finset.range (L.length + 1),
            (if L.length - k = L.length - d then
              ((L.sublistsLen d).map List.prod).sum
            else 0) =
          ((L.sublistsLen k).map List.prod).sum := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro d hd hdk
        rw [Finset.mem_range] at hd
        exact ite_eq_right (by omega)
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (by omega))).elim
    have hrhs :
        ∑ d ∈ Finset.range (L.length + 1),
            (if L.length - k = L.length - d then (L : Multiset R).esymm d else 0) =
          (L : Multiset R).esymm k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro d hd hdk
        rw [Finset.mem_range] at hd
        exact ite_eq_right (by omega)
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (by omega))).elim
    exact hlhs.symm.trans (hcoeff.trans hrhs)
  · have hlt : L.length < k := Nat.lt_of_not_ge hk
    have hcard : (L : Multiset R).card < k := by
      rw [Multiset.coe_card]
      exact hlt
    rw [List.sublistsLen_of_length_lt hlt, List.map_nil, List.sum_nil,
      Multiset.esymm_of_card_lt hcard]

/-- Bridge theorem connecting the list-based numerator `vandermondeNum` to
`Matrix.vandermondeCofactorNum`. -/
theorem vandermondeNum_eq_cofactorNum {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (l j : Fin m) :
    vandermondeNum ζ x l j = Matrix.vandermondeCofactorNum ζ x l j := by
  rw [vandermondeNum_def, Matrix.vandermondeCofactorNum_def, chooseSublists_def,
    sum_map_prod_sublistsLen_eq_esymm]
  have hms :
      (deletedRootList ζ m j : Multiset R) =
        ((Finset.univ : Finset (Fin m)).erase j).val.map (fun i : Fin m ↦ ζ ^ (i : ℕ)) := by
    have huniv : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := rfl
    have hmap :
        (((List.finRange m).erase j).map (fun i : Fin m ↦ ζ ^ (i : ℕ)) : Multiset R) =
          Multiset.map (fun i : Fin m ↦ ζ ^ (i : ℕ)) ↑((List.finRange m).erase j) :=
      rfl
    rw [deletedRootList_def, hmap, Finset.erase_val, huniv, Multiset.coe_erase]
  rw [hms]

/-- Bridge theorem connecting `vandermondeDenom` to `Matrix.vandermondeCofactorDenom`. -/
theorem vandermondeDenom_eq_cofactorDenom {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (j : Fin m) :
    vandermondeDenom ζ x j = Matrix.vandermondeCofactorDenom ζ x j :=
  (Matrix.vandermondeCofactorDenom_def ζ x j).symm

/-- Explicit deleted-root Vandermonde inverse matrix `V_m^{-1}(ζ, x)` with `(l, j)` entry
`vandermondeNum ζ x l j / vandermondeDenom ζ x j`. -/
def vandermondeInv {K : Type*} [Field K] (ζ x : K) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun l j : Fin m ↦ vandermondeNum ζ x l j / vandermondeDenom ζ x j

/-- Unfolding formula for `vandermondeInv`. -/
theorem vandermondeInv_def {K : Type*} [Field K] (ζ x : K) (m : ℕ) :
    vandermondeInv ζ x m =
      Matrix.of fun l j : Fin m ↦ vandermondeNum ζ x l j / vandermondeDenom ζ x j :=
  rfl

/-- Entry formula for `vandermondeInv`. -/
@[simp, grind =]
theorem vandermondeInv_apply {K : Type*} [Field K] (ζ x : K) (m : ℕ) (l j : Fin m) :
    vandermondeInv ζ x m l j = vandermondeNum ζ x l j / vandermondeDenom ζ x j :=
  rfl

/-- Bridge theorem identifying `vandermondeInv` with `Matrix.vandermondeCofactorInv`. -/
theorem vandermondeInv_eq_cofactorInv {K : Type*} [Field K] (ζ x : K) (m : ℕ) :
    vandermondeInv ζ x m = Matrix.vandermondeCofactorInv ζ x m := by
  ext l j
  rw [vandermondeInv_apply, Matrix.vandermondeCofactorInv_apply,
    vandermondeNum_eq_cofactorNum, vandermondeDenom_eq_cofactorDenom]

/-- Non-vanishing of `vandermondeDenom` when `ζ` is a primitive `m`-th root of unity (`m ≠ 0`),
`NeZero (m : K)`, and `x ≠ 0`. -/
theorem vandermondeDenom_ne_zero {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0) (j : Fin m) :
    vandermondeDenom ζ x j ≠ 0 := by
  rw [vandermondeDenom_eq_cofactorDenom]
  exact Matrix.vandermondeCofactorDenom_ne_zero x hζ (Nat.pos_of_ne_zero hm) hx j

/-- Right-inverse identity `vandermondeMat ζ x m * vandermondeInv ζ x m = 1`. -/
theorem vandermondeMat_mul_vandermondeInv {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0) :
    vandermondeMat ζ x m * vandermondeInv ζ x m = 1 := by
  rw [vandermondeMat_def, vandermondeInv_eq_cofactorInv]
  exact Matrix.vandermondeScaled_mul_cofactorInv_eq_one x hζ (Nat.pos_of_ne_zero hm) hx

/-- Left-inverse identity `vandermondeInv ζ x m * vandermondeMat ζ x m = 1`. -/
theorem vandermondeInv_mul_vandermondeMat {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0) :
    vandermondeInv ζ x m * vandermondeMat ζ x m = 1 := by
  rw [vandermondeMat_def, vandermondeInv_eq_cofactorInv]
  exact Matrix.cofactorInv_mul_vandermondeScaled_eq_one x hζ (Nat.pos_of_ne_zero hm) hx

/-- Entrywise closed form for `vandermondeInv`:
`vandermondeInv ζ x m l j = (m : K)⁻¹ * x⁻¹ ^ l * (ζ⁻¹) ^ (j * l)`. -/
theorem vandermondeInv_entry_eq {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0) (l j : Fin m) :
    vandermondeInv ζ x m l j = (m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) := by
  rw [vandermondeInv_apply, vandermondeNum_eq_cofactorNum, vandermondeDenom_eq_cofactorDenom]
  exact Matrix.vandermondeCofactorNum_div_denom_eq x hζ (Nat.pos_of_ne_zero hm) hx l j

end VandermondeInverse

/-! ### 4. Multi-Section Recovery Formula -/

section RecoveryFormula

/-- Shifted expansion recovery of `sectionOgf m l f` from rescaled series `f.rescale (ζ ^ j)`
via `vandermondeInv`. -/
theorem X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv {K : Type*} [Field K] {ζ : K} (x : K)
    {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0)
    (l : Fin m) (f : K⟦X⟧) :
    PowerSeries.X ^ (l : ℕ) * PowerSeries.expand m hm (sectionOgf m l f) =
      ∑ j : Fin m, PowerSeries.C (x ^ (l : ℕ) * vandermondeInv ζ x m l j) *
        f.rescale (ζ ^ (j : ℕ)) := by
  simp_rw [vandermondeInv_eq_cofactorInv, sectionOgf_def]
  exact (PowerSeries.vandermondeCofactorInv_sum_rescale x hζ (Nat.pos_of_ne_zero hm) hx l f).symm

/-- **Formal power series `m`-section recovery formula**: expresses `sectionOgf m l f` as a
linear combination of `sectionOgf m l (f.rescale (ζ ^ j))`. -/
theorem sectionOgf_eq_sum_vandermondeInv {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hx : x ≠ 0) (l : Fin m)
    (f : K⟦X⟧) :
    sectionOgf m l f =
      ∑ j : Fin m, PowerSeries.C (x ^ (l : ℕ) * vandermondeInv ζ x m l j) *
        sectionOgf m l (f.rescale (ζ ^ (j : ℕ))) := by
  have h := congrArg (sectionOgf m l)
    (X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv x hζ hm hx l f)
  rw [sectionOgf_X_pow_mul_expand hm l.isLt, sectionOgf_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _hj ↦ ?_)
  rw [sectionOgf_C_mul]

/-- **Rescaled `u ^ m = x` expansion recovery formula**: for `u ^ m = x` with `x ≠ 0` and `m ≠ 0`,
`X ^ l * expand m hm ((sectionOgf m l f).rescale x)` equals
`∑ j : Fin m, C (vandermondeInv ζ u m l j) * f.rescale (ζ ^ j * u)`. -/
theorem sectionOgf_expand_eq_sum_vandermondeInv {K : Type*} [Field K] {ζ u x : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hu : u ^ m = x)
    (hx : x ≠ 0) (l : Fin m) (f : K⟦X⟧) :
    PowerSeries.X ^ (l : ℕ) * PowerSeries.expand m hm ((sectionOgf m l f).rescale x) =
      ∑ j : Fin m, PowerSeries.C (vandermondeInv ζ u m l j) *
        f.rescale (ζ ^ (j : ℕ) * u) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow hm])
  have hbase := congrArg (PowerSeries.rescale u)
    (X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv u hζ hm hu0 l f)
  rw [map_mul, map_pow, rescale_X_eq, rescale_expand hm u (sectionOgf m l f), hu,
    mul_pow, ← map_pow, mul_assoc] at hbase
  rw [map_sum] at hbase
  have hmul :
      PowerSeries.C (u ^ (l : ℕ)) *
          (PowerSeries.X ^ (l : ℕ) * PowerSeries.expand m hm ((sectionOgf m l f).rescale x)) =
        PowerSeries.C (u ^ (l : ℕ)) *
          ∑ j : Fin m, PowerSeries.C (vandermondeInv ζ u m l j) *
            f.rescale (ζ ^ (j : ℕ) * u) := by
    refine hbase.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [map_mul, rescale_C_eq, PowerSeries.rescale_rescale, ← mul_assoc, ← map_mul]
  have hunit : IsUnit (PowerSeries.C (u ^ (l : ℕ))) :=
    RingHom.isUnit_map PowerSeries.C (Ne.isUnit (pow_ne_zero (l : ℕ) hu0))
  exact hunit.mul_left_cancel hmul

/-- Rescaled `u ^ m = x` recovery formula for `(sectionOgf m l f).rescale x`. -/
theorem sectionOgf_rescale_eq_sum_vandermondeInv {K : Type*} [Field K] {ζ u x : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hu : u ^ m = x)
    (hx : x ≠ 0) (l : Fin m) (f : K⟦X⟧) :
    (sectionOgf m l f).rescale x =
      ∑ j : Fin m, PowerSeries.C (vandermondeInv ζ u m l j) *
        sectionOgf m l (f.rescale (ζ ^ (j : ℕ) * u)) := by
  have h := congrArg (sectionOgf m l)
    (sectionOgf_expand_eq_sum_vandermondeInv hζ hm hu hx l f)
  rw [sectionOgf_X_pow_mul_expand hm l.isLt, sectionOgf_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _hj ↦ ?_)
  rw [sectionOgf_C_mul]

/-- General field version of polynomial `m`-section recovery for `u ^ m = x` (`x ≠ 0`). -/
theorem sectionPoly_eval_eq_sum_vandermondeInv_of_neZero {K : Type*} [Field K] {ζ u x : K}
    {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) [NeZero (m : K)] (hu : u ^ m = x)
    (hx : x ≠ 0) (l : Fin m) (P : Polynomial K) :
    (sectionPoly P m l).eval x =
      ∑ j : Fin m, vandermondeInv ζ u m l j * P.eval (ζ ^ (j : ℕ) * u) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow hm])
  have heval : ∀ j : Fin m,
      P.eval (ζ ^ (j : ℕ) * u) =
        ∑ r : Fin m, vandermondeMat ζ u m j r * (sectionPoly P m r).eval x := by
    intro j
    rw [← hu]
    exact (vandermondeMat_sectionPoly_eval hm hζ.pow_eq_one u P j).symm
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmat : ∀ r : Fin m,
      ∑ j : Fin m, vandermondeInv ζ u m l j * vandermondeMat ζ u m j r =
        if l = r then 1 else 0 := by
    intro r
    have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M l r)
      (vandermondeInv_mul_vandermondeMat u hζ hm hu0)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hsimp :
      ∑ r : Fin m, ∑ j : Fin m,
          vandermondeInv ζ u m l j * (vandermondeMat ζ u m j r * (sectionPoly P m r).eval x) =
        ∑ r : Fin m,
          (∑ j : Fin m, vandermondeInv ζ u m l j * vandermondeMat ζ u m j r) *
            (sectionPoly P m r).eval x := by
    refine Finset.sum_congr rfl fun r _hr ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    ring
  rw [hsimp]
  simp_rw [hmat]
  simp

/-- **Complex polynomial `m`-section recovery formula**: for `u ^ m = x` with `x ≠ 0` and
`m ≠ 0` in `ℂ`,
`(sectionPoly P m l).eval x = ∑ j : Fin m, vandermondeInv ζ u m l j * P.eval (ζ ^ j * u)`. -/
theorem sectionPoly_eval_eq_sum_vandermondeInv {ζ u x : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hu : u ^ m = x) (hx : x ≠ 0)
    (l : Fin m) (P : Polynomial ℂ) :
    (sectionPoly P m l).eval x =
      ∑ j : Fin m, vandermondeInv ζ u m l j * P.eval (ζ ^ (j : ℕ) * u) := by
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm⟩
  exact sectionPoly_eval_eq_sum_vandermondeInv_of_neZero hζ hm hu hx l P

/-- **Convergent complex power series `m`-section recovery formula**: for `u ^ m = x` with `x ≠ 0`,
`m ≠ 0`, and `Summable (fun n ↦ coeff n f * u ^ n)`,
`∑' n, coeff n (sectionOgf m l f) * x ^ n` equals
`∑ j : Fin m, vandermondeInv ζ u m l j * ∑' n, coeff n f * (ζ ^ j * u) ^ n`. -/
theorem tsum_sectionOgf_eq_sum_vandermondeInv {ζ u x : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hu : u ^ m = x) (hx : x ≠ 0)
    (l : Fin m) (f : ℂ⟦X⟧) (hf : Summable fun n : ℕ ↦ PowerSeries.coeff n f * u ^ n) :
    ∑' n : ℕ, PowerSeries.coeff n (sectionOgf m l f) * x ^ n =
      ∑ j : Fin m, vandermondeInv ζ u m l j *
        ∑' n : ℕ, PowerSeries.coeff n f * (ζ ^ (j : ℕ) * u) ^ n := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow hm])
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm⟩
  have hterm_j : ∀ j : Fin m,
      ∑' n : ℕ, PowerSeries.coeff n f * (ζ ^ (j : ℕ) * u) ^ n =
        ∑ r : Fin m, vandermondeMat ζ u m j r *
          ∑' q : ℕ, PowerSeries.coeff q (sectionOgf m r f) * x ^ q := by
    intro j
    simpa [hu] using tsum_rescale_eq_sum_vandermondeMat hm hζ.pow_eq_one f hf j
  simp_rw [hterm_j, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmat : ∀ r : Fin m,
      ∑ j : Fin m, vandermondeInv ζ u m l j * vandermondeMat ζ u m j r =
        if l = r then 1 else 0 := by
    intro r
    have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M l r)
      (vandermondeInv_mul_vandermondeMat u hζ hm hu0)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hsimp :
      ∑ r : Fin m, ∑ j : Fin m,
          vandermondeInv ζ u m l j *
            (vandermondeMat ζ u m j r *
              ∑' q : ℕ, PowerSeries.coeff q (sectionOgf m r f) * x ^ q) =
        ∑ r : Fin m,
          (∑ j : Fin m, vandermondeInv ζ u m l j * vandermondeMat ζ u m j r) *
            ∑' q : ℕ, PowerSeries.coeff q (sectionOgf m r f) * x ^ q := by
    refine Finset.sum_congr rfl fun r _hr ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    ring
  rw [hsimp]
  simp_rw [hmat]
  simp

end RecoveryFormula

/-! ### 5. Example 1: Trisection (m = 3) -/

section TrisectionExample

/-- The principal complex primitive cube root of unity `w = (-1 + i * sqrt 3) / 2`. -/
noncomputable def omega3 : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

/-- Unfolding formula for `omega3`. -/
theorem omega3_def : omega3 = (-1 + Complex.I * Real.sqrt 3) / 2 :=
  rfl

/-- Identification `omega3 = rootOfUnity 3 1`. -/
theorem omega3_eq_rootOfUnity : omega3 = rootOfUnity 3 1 := by
  rw [omega3_def, rootOfUnity_def]
  have harg : (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ) : ℂ) =
      ↑(2 * Real.pi / 3) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2pi3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [h2pi3, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [h2pi3, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

/-- Complex conjugate formula `star omega3 = -(1 + i * sqrt 3) / 2`. -/
theorem star_omega3_eq : star omega3 = -(1 + Complex.I * Real.sqrt 3) / 2 := by
  simp [omega3_def]
  ring

/-- Square of the conjugate cube root of unity: `(star omega3) ^ 2 = omega3`. -/
theorem star_omega3_sq : star omega3 ^ 2 = omega3 := by
  rw [star_omega3_eq, omega3_def]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    (-(1 + Complex.I * Real.sqrt 3) / 2) ^ 2
      = (1 + 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 + 2 * Complex.I * Real.sqrt 3 + (-1) * 3) / 4 := by rw [Complex.I_sq, hsq]
    _ = (-1 + Complex.I * Real.sqrt 3) / 2 := by ring

/-- `omega3` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_omega3 : IsPrimitiveRoot omega3 3 := by
  rw [omega3_eq_rootOfUnity]
  exact isPrimitiveRoot_rootOfUnity (by decide)

/-- Square of `omega3`: `omega3 ^ 2 = star omega3`. -/
theorem omega3_sq : omega3 ^ 2 = star omega3 := by
  rw [star_omega3_eq, omega3_def]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2
      = (1 - 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 - 2 * Complex.I * Real.sqrt 3 + (-1) * 3) / 4 := by rw [Complex.I_sq, hsq]
    _ = -(1 + Complex.I * Real.sqrt 3) / 2 := by ring

/-- Cube of `omega3`: `omega3 ^ 3 = 1`. -/
theorem omega3_cube : omega3 ^ 3 = 1 :=
  isPrimitiveRoot_omega3.pow_eq_one

/-- Sum of cube roots of unity: `1 + omega3 + star omega3 = 0`. -/
theorem one_add_omega3_add_star : 1 + omega3 + star omega3 = 0 := by
  rw [star_omega3_eq, omega3_def]
  ring

/-- Product `omega3 * star omega3 = 1`. -/
theorem omega3_mul_star : omega3 * star omega3 = 1 := by
  rw [← omega3_sq, ← pow_succ', omega3_cube]

/-- Inverse `omega3⁻¹ = star omega3`. -/
theorem omega3_inv : omega3⁻¹ = star omega3 :=
  (eq_inv_of_mul_eq_one_right omega3_mul_star).symm

/-- Cube of `star omega3`: `(star omega3) ^ 3 = 1`. -/
theorem star_omega3_cube : star omega3 ^ 3 = 1 := by
  rw [← omega3_inv]
  exact isPrimitiveRoot_omega3.inv.pow_eq_one

/-- Non-vanishing `omega3 ≠ 0`. -/
theorem omega3_ne_zero : omega3 ≠ 0 :=
  isPrimitiveRoot_omega3.ne_zero (by decide)

/-- Hand-computed denominator `DN(3, 2, x) = 3 * omega3 * x ^ 2`. -/
theorem vandermondeDenom_three_two (x : ℂ) :
    vandermondeDenom omega3 x (2 : Fin 3) = 3 * omega3 * x ^ 2 := by
  rw [vandermondeDenom_def]
  have herase : ((Finset.univ : Finset (Fin 3)).erase 2) = {0, 1} := by decide
  rw [herase, Finset.prod_pair (by decide)]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, omega3_sq]
  have h1 : (1 - star omega3) * (omega3 - star omega3) =
      omega3 - star omega3 - omega3 * star omega3 + star omega3 ^ 2 := by ring
  rw [mul_comm (x ^ (3 - 1)), h1, omega3_mul_star, star_omega3_sq]
  have h2 : omega3 - star omega3 - 1 + omega3 = 3 * omega3 := by
    linear_combination -one_add_omega3_add_star
  rw [h2]

/-- Hand-computed numerator `N(3, 1, 2, x) = x * star omega3`. -/
theorem vandermondeNum_three_one_two (x : ℂ) :
    vandermondeNum omega3 x (1 : Fin 3) (2 : Fin 3) = x * star omega3 := by
  rw [vandermondeNum_def]
  have herase : (List.finRange 3).erase (2 : Fin 3) = [0, 1] := rfl
  have hlist : deletedRootList omega3 3 (2 : Fin 3) = [1, omega3] := by
    rw [deletedRootList_def, herase]
    simp
  have hsub : (3 - 1 - ((1 : Fin 3) : ℕ)) = 1 := rfl
  have hch : chooseSublists [1, omega3] 1 = [[omega3], [1]] := rfl
  rw [hlist, hsub, hch]
  simp only [Fin.val_one, pow_one, List.map_cons, List.prod_cons, List.prod_nil, mul_one,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum : (omega3 + 1 : ℂ) = -star omega3 := by
    linear_combination one_add_omega3_add_star
  rw [hsum]
  ring

/-- Hand-computed entry `[V_3^{-1}(x)]_{1, 2} = omega3 / (3 * x)`. -/
theorem vandermondeInv_three_one_two {x : ℂ} (hx : x ≠ 0) :
    vandermondeInv omega3 x 3 (1 : Fin 3) (2 : Fin 3) = omega3 / (3 * x) := by
  rw [vandermondeInv_apply, vandermondeNum_three_one_two, vandermondeDenom_three_two]
  have hstar : star omega3 / omega3 = omega3 := by
    rw [div_eq_iff omega3_ne_zero, ← pow_two, omega3_sq]
  calc
    (x * star omega3) / (3 * omega3 * x ^ 2)
      = (star omega3 / omega3) * (x / (3 * x ^ 2)) := by ring
    _ = omega3 * (x / (3 * x ^ 2)) := by rw [hstar]
    _ = omega3 / (3 * x) := by
      field_simp [hx]

private lemma vandermondeInv_three_entries {x : ℂ} (hx : x ≠ 0) :
    vandermondeInv omega3 x 3 0 0 = 1 / 3 ∧
      vandermondeInv omega3 x 3 0 1 = 1 / 3 ∧
      vandermondeInv omega3 x 3 0 2 = 1 / 3 ∧
      vandermondeInv omega3 x 3 1 0 = 1 / (3 * x) ∧
      vandermondeInv omega3 x 3 1 1 = (1 / (3 * x)) * star omega3 ∧
      vandermondeInv omega3 x 3 1 2 = (1 / (3 * x)) * omega3 ∧
      vandermondeInv omega3 x 3 2 0 = 1 / (3 * x ^ 2) ∧
      vandermondeInv omega3 x 3 2 1 = (1 / (3 * x ^ 2)) * omega3 ∧
      vandermondeInv omega3 x 3 2 2 = (1 / (3 * x ^ 2)) * star omega3 := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have h4 : star omega3 ^ 4 = star omega3 := by
    calc
      star omega3 ^ 4 = star omega3 ^ 3 * star omega3 := by ring
      _ = star omega3 := by rw [star_omega3_cube, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [vandermondeInv_entry_eq x isPrimitiveRoot_omega3 (by decide) hx, omega3_inv]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_zero, mul_one,
      one_mul, star_omega3_sq, h4]
    ring

/-- Explicit `3 × 3` inverse Vandermonde matrix `V_3^{-1}(x)` for `x ≠ 0`. -/
theorem vandermondeInv_three_eq {x : ℂ} (hx : x ≠ 0) :
    vandermondeInv omega3 x 3 =
      (1 / 3 : ℂ) • Matrix.of
        ![![1, 1, 1],
          ![1 / x, star omega3 / x, omega3 / x],
          ![1 / x ^ 2, omega3 / x ^ 2, star omega3 / x ^ 2]] := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := vandermondeInv_three_entries hx
  have hf0 : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have hf1 : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hf2 : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  ext l j
  rcases l with ⟨l, hl⟩
  rcases j with ⟨j, hj⟩
  interval_cases l <;> interval_cases j <;>
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] <;>
    simp only [hf0, hf1, hf2, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  · exact h00.trans (by ring)
  · exact h01.trans (by ring)
  · exact h02.trans (by ring)
  · exact h10.trans (by ring)
  · exact h11.trans (by ring)
  · exact h12.trans (by ring)
  · exact h20.trans (by ring)
  · exact h21.trans (by ring)
  · exact h22.trans (by ring)

/-- **Trisection part 0 (formal power series)**:
`expand 3 hm (sectionOgf 3 0 G) = C (1 / 3) * (G + G.rescale omega3 + G.rescale (star omega3))`. -/
theorem trisection_part0_ogf (G : ℂ⟦X⟧) :
    PowerSeries.expand 3 (by decide) (sectionOgf 3 0 G) =
      PowerSeries.C (1 / 3 : ℂ) * (G + G.rescale omega3 + G.rescale (star omega3)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have h := X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv (1 : ℂ)
    isPrimitiveRoot_omega3 (by decide) one_ne_zero (0 : Fin 3) G
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.sum_univ_three, Fin.val_one, pow_one,
    Fin.val_two, PowerSeries.rescale_one, RingHom.id_apply, omega3_sq] at h
  obtain ⟨h00, h01, h02, _⟩ := vandermondeInv_three_entries one_ne_zero
  rw [h00, h01, h02] at h
  rw [h]
  ring

/-- **Trisection part 1 (formal power series)**:
`X * expand 3 hm (sectionOgf 3 1 G)` equals
`C (1 / 3) * (G + C (star omega3) * G.rescale omega3 + C omega3 * G.rescale (star omega3))`. -/
theorem trisection_part1_ogf (G : ℂ⟦X⟧) :
    PowerSeries.X * PowerSeries.expand 3 (by decide) (sectionOgf 3 1 G) =
      PowerSeries.C (1 / 3 : ℂ) *
        (G + PowerSeries.C (star omega3) * G.rescale omega3 +
          PowerSeries.C omega3 * G.rescale (star omega3)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have h := X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv (1 : ℂ)
    isPrimitiveRoot_omega3 (by decide) one_ne_zero (1 : Fin 3) G
  simp only [Fin.val_one, pow_one, one_mul, Fin.sum_univ_three, Fin.val_zero, pow_zero,
    Fin.val_two, PowerSeries.rescale_one, RingHom.id_apply, omega3_sq] at h
  obtain ⟨_, _, _, h10, h11, h12, _⟩ := vandermondeInv_three_entries one_ne_zero
  have h13 : (1 : ℂ) / (3 * 1) = 1 / 3 := by norm_num
  rw [h10, h11, h12, h13] at h
  rw [h]
  simp only [map_mul]
  ring

/-- **Trisection part 2 (formal power series)**:
`X ^ 2 * expand 3 hm (sectionOgf 3 2 G)` equals
`C (1 / 3) * (G + C omega3 * G.rescale omega3 + C (star omega3) * G.rescale (star omega3))`. -/
theorem trisection_part2_ogf (G : ℂ⟦X⟧) :
    PowerSeries.X ^ 2 * PowerSeries.expand 3 (by decide) (sectionOgf 3 2 G) =
      PowerSeries.C (1 / 3 : ℂ) *
        (G + PowerSeries.C omega3 * G.rescale omega3 +
          PowerSeries.C (star omega3) * G.rescale (star omega3)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have h := X_pow_mul_expand_sectionOgf_eq_sum_vandermondeInv (1 : ℂ)
    isPrimitiveRoot_omega3 (by decide) one_ne_zero (2 : Fin 3) G
  simp only [Fin.val_two, one_pow, one_mul, Fin.sum_univ_three, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, PowerSeries.rescale_one, RingHom.id_apply, omega3_sq] at h
  obtain ⟨_, _, _, _, _, _, h20, h21, h22⟩ := vandermondeInv_three_entries one_ne_zero
  have h13 : (1 : ℂ) / (3 * 1 ^ 2) = 1 / 3 := by norm_num
  rw [h20, h21, h22, h13] at h
  rw [h]
  simp only [map_mul]
  ring

/-- Rescaled `u ^ 3 = x` (`x ≠ 0`) formal power series trisection, part 0. -/
theorem trisection_part0_expand_ogf {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧) :
    PowerSeries.expand 3 (by decide) ((sectionOgf 3 0 G).rescale x) =
      PowerSeries.C (1 / 3 : ℂ) *
        (G.rescale u + G.rescale (omega3 * u) + G.rescale (star omega3 * u)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionOgf_expand_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 0 G
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.sum_univ_three, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨h00, h01, h02, _⟩ := vandermondeInv_three_entries hu0
  rw [h00, h01, h02] at h
  rw [h]
  ring

/-- Rescaled `u ^ 3 = x` (`x ≠ 0`) formal power series trisection, part 1. -/
theorem trisection_part1_expand_ogf {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧) :
    PowerSeries.X * PowerSeries.expand 3 (by decide) ((sectionOgf 3 1 G).rescale x) =
      PowerSeries.C (1 / (3 * u)) *
        (G.rescale u + PowerSeries.C (star omega3) * G.rescale (omega3 * u) +
          PowerSeries.C omega3 * G.rescale (star omega3 * u)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionOgf_expand_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 1 G
  simp only [Fin.val_one, pow_one, Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul,
    Fin.val_two, omega3_sq] at h
  obtain ⟨_, _, _, h10, h11, h12, _⟩ := vandermondeInv_three_entries hu0
  rw [h10, h11, h12] at h
  rw [h]
  simp only [map_mul]
  ring

/-- Rescaled `u ^ 3 = x` (`x ≠ 0`) formal power series trisection, part 2. -/
theorem trisection_part2_expand_ogf {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧) :
    PowerSeries.X ^ 2 * PowerSeries.expand 3 (by decide) ((sectionOgf 3 2 G).rescale x) =
      PowerSeries.C (1 / (3 * u ^ 2)) *
        (G.rescale u + PowerSeries.C omega3 * G.rescale (omega3 * u) +
          PowerSeries.C (star omega3) * G.rescale (star omega3 * u)) := by
  have : NeZero ((3 : ℕ) : ℂ) := ⟨by norm_num⟩
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionOgf_expand_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 2 G
  simp only [Fin.val_two, Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, omega3_sq] at h
  obtain ⟨_, _, _, _, _, _, h20, h21, h22⟩ := vandermondeInv_three_entries hu0
  rw [h20, h21, h22] at h
  rw [h]
  simp only [map_mul]
  ring

/-- Polynomial evaluation trisection, part 0, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part0_poly {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (P : Polynomial ℂ) :
    (sectionPoly P 3 0).eval x =
      (1 / 3 : ℂ) * (P.eval u + P.eval (omega3 * u) + P.eval (star omega3 * u)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionPoly_eval_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 0 P
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨h00, h01, h02, _⟩ := vandermondeInv_three_entries hu0
  rw [h00, h01, h02] at h
  rw [h]
  ring

/-- Polynomial evaluation trisection, part 1, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part1_poly {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (P : Polynomial ℂ) :
    (sectionPoly P 3 1).eval x =
      (1 / (3 * u)) *
        (P.eval u + star omega3 * P.eval (omega3 * u) + omega3 * P.eval (star omega3 * u)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionPoly_eval_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 1 P
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨_, _, _, h10, h11, h12, _⟩ := vandermondeInv_three_entries hu0
  rw [h10, h11, h12] at h
  rw [h]
  ring

/-- Polynomial evaluation trisection, part 2, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part2_poly {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (P : Polynomial ℂ) :
    (sectionPoly P 3 2).eval x =
      (1 / (3 * u ^ 2)) *
        (P.eval u + omega3 * P.eval (omega3 * u) + star omega3 * P.eval (star omega3 * u)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := sectionPoly_eval_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 2 P
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨_, _, _, _, _, _, h20, h21, h22⟩ := vandermondeInv_three_entries hu0
  rw [h20, h21, h22] at h
  rw [h]
  ring

/-- Convergent complex power series trisection, part 0, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part0_tsum {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧)
    (hG : Summable fun n : ℕ ↦ PowerSeries.coeff n G * u ^ n) :
    ∑' n : ℕ, PowerSeries.coeff n (sectionOgf 3 0 G) * x ^ n =
      (1 / 3 : ℂ) *
        ((∑' n : ℕ, PowerSeries.coeff n G * u ^ n) +
          (∑' n : ℕ, PowerSeries.coeff n G * (omega3 * u) ^ n) +
          (∑' n : ℕ, PowerSeries.coeff n G * (star omega3 * u) ^ n)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := tsum_sectionOgf_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 0 G hG
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨h00, h01, h02, _⟩ := vandermondeInv_three_entries hu0
  rw [h00, h01, h02] at h
  rw [h]
  ring

/-- Convergent complex power series trisection, part 1, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part1_tsum {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧)
    (hG : Summable fun n : ℕ ↦ PowerSeries.coeff n G * u ^ n) :
    ∑' n : ℕ, PowerSeries.coeff n (sectionOgf 3 1 G) * x ^ n =
      (1 / (3 * u)) *
        ((∑' n : ℕ, PowerSeries.coeff n G * u ^ n) +
          star omega3 * (∑' n : ℕ, PowerSeries.coeff n G * (omega3 * u) ^ n) +
          omega3 * (∑' n : ℕ, PowerSeries.coeff n G * (star omega3 * u) ^ n)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := tsum_sectionOgf_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 1 G hG
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨_, _, _, h10, h11, h12, _⟩ := vandermondeInv_three_entries hu0
  rw [h10, h11, h12] at h
  rw [h]
  ring

/-- Convergent complex power series trisection, part 2, at `u ^ 3 = x` (`x ≠ 0`). -/
theorem trisection_part2_tsum {u x : ℂ} (hu : u ^ 3 = x) (hx : x ≠ 0) (G : ℂ⟦X⟧)
    (hG : Summable fun n : ℕ ↦ PowerSeries.coeff n G * u ^ n) :
    ∑' n : ℕ, PowerSeries.coeff n (sectionOgf 3 2 G) * x ^ n =
      (1 / (3 * u ^ 2)) *
        ((∑' n : ℕ, PowerSeries.coeff n G * u ^ n) +
          omega3 * (∑' n : ℕ, PowerSeries.coeff n G * (omega3 * u) ^ n) +
          star omega3 * (∑' n : ℕ, PowerSeries.coeff n G * (star omega3 * u) ^ n)) := by
  have hu0 : u ≠ 0 := fun h ↦ hx (by rw [← hu, h, zero_pow (by decide)])
  have h := tsum_sectionOgf_eq_sum_vandermondeInv isPrimitiveRoot_omega3 (by decide) hu hx 2 G hG
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, omega3_sq] at h
  obtain ⟨_, _, _, _, _, _, h20, h21, h22⟩ := vandermondeInv_three_entries hu0
  rw [h20, h21, h22] at h
  rw [h]
  ring

/-- Concrete witness for the trisection prefactor discrepancy at `G(X) = X`, `x = 8`, `u = 2`:
`sectionPoly X 3 1 = 1` evaluates to `1` at `x = 8`, matching `(1 / (3 * 2)) * ... = 1`,
whereas using `1 / (3 * 8)` yields `1 / 4 ≠ 1`. -/
theorem trisection_part1_source_discrepancy :
    let P : Polynomial ℂ := Polynomial.X
    let x : ℂ := 8
    let u : ℂ := 2
    u ^ 3 = x ∧
      (sectionPoly P 3 1).eval x = 1 ∧
      (1 / (3 * u)) *
          (P.eval u + star omega3 * P.eval (omega3 * u) + omega3 * P.eval (star omega3 * u)) =
        1 ∧
      (1 / (3 * x)) *
          (P.eval u + star omega3 * P.eval (omega3 * u) + omega3 * P.eval (star omega3 * u)) ≠
        (sectionPoly P 3 1).eval x := by
  intro P x u
  have hsec : sectionPoly P 3 1 = 1 := by
    ext n
    rw [coeff_sectionPoly (by decide)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [P]
    · simp only [P, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [ite_eq_right (by omega), ite_eq_right hn]
  have hsum : P.eval u + star omega3 * P.eval (omega3 * u) + omega3 * P.eval (star omega3 * u) =
      6 := by
    simp only [P, Polynomial.eval_X, u]
    calc
      (2 : ℂ) + star omega3 * (omega3 * 2) + omega3 * (star omega3 * 2)
        = 2 + 2 * (star omega3 * omega3) + 2 * (omega3 * star omega3) := by ring
      _ = 6 := by rw [mul_comm (star omega3) omega3, omega3_mul_star]; norm_num
  refine ⟨by norm_num, by simp [hsec], ?_, ?_⟩
  · rw [hsum]
    norm_num [u]
  · rw [hsum]
    simp [hsec, x]
    norm_num

/-- Concrete witness for the part-2 trisection prefactor discrepancy at `G(X) = X ^ 2`, `x = 8`,
`u = 2`: `sectionPoly (X ^ 2) 3 2 = 1` evaluates to `1` at `x = 8`, matching
`(1 / (3 * 2 ^ 2)) * ... = 1`, whereas using `1 / (3 * 8 ^ 2)` yields `1 / 16 ≠ 1`. -/
theorem trisection_part2_source_discrepancy :
    let P : Polynomial ℂ := Polynomial.X ^ 2
    let x : ℂ := 8
    let u : ℂ := 2
    u ^ 3 = x ∧
      (sectionPoly P 3 2).eval x = 1 ∧
      (1 / (3 * u ^ 2)) *
          (P.eval u + omega3 * P.eval (omega3 * u) + star omega3 * P.eval (star omega3 * u)) =
        1 ∧
      (1 / (3 * x ^ 2)) *
          (P.eval u + omega3 * P.eval (omega3 * u) + star omega3 * P.eval (star omega3 * u)) ≠
        (sectionPoly P 3 2).eval x := by
  intro P x u
  have hsec : sectionPoly P 3 2 = 1 := by
    ext n
    rw [coeff_sectionPoly (by decide)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [P]
    · simp only [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      rw [ite_eq_right (by omega), ite_eq_right hn]
  have hsum : P.eval u + omega3 * P.eval (omega3 * u) + star omega3 * P.eval (star omega3 * u) =
      12 := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X, u]
    calc
      (2 : ℂ) ^ 2 + omega3 * (omega3 * 2) ^ 2 + star omega3 * (star omega3 * 2) ^ 2
        = 4 + 4 * omega3 ^ 3 + 4 * star omega3 ^ 3 := by ring
      _ = 12 := by rw [omega3_cube, star_omega3_cube]; norm_num
  refine ⟨by norm_num, by simp [hsec], ?_, ?_⟩
  · rw [hsum]
    norm_num [u]
  · rw [hsum]
    simp [hsec, x]
    norm_num

end TrisectionExample

end Papers.arxiv_2304_12937
