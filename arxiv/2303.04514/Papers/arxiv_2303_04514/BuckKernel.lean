module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Papers.arxiv_2303_04514.GeneratingSeries

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Regularized Buck Kernels $G_K(\zeta, z)$ and $H_K(\zeta, z)$

This module formalizes the regularized kernels $G_K(\zeta, z)$ and $H_K(\zeta, z)$, their
partial-fraction decompositions, holomorphy on $|\zeta| < (K + 1)\pi$, and Taylor expansions in
Section 8 (, lines 865–900 and 969–981) of Michel
Waldschmidt's *"Lidstone interpolation I. One variable"* (`arXiv:2303.04514v1`):

- `Lidstone.partialFraction_sinh_pole_pair`: residue pairing
  $(-1)^k i \sin(k\pi z) / (\zeta - k\pi i) - (-1)^k i \sin(k\pi z) / (\zeta + k\pi i)
  = 2\pi (-1)^{k+1} k\sin(k\pi z) / (\zeta^2 + k^2\pi^2)$ (incorporating the factor $2$ noted in
  Footnote 1 of Section 8).
- `Lidstone.buckPrincipalSum`, `Lidstone.buckKernelG`, `Lidstone.buckPoly`: the principal-part
  sum, the holomorphic regularized kernel $G_K(\zeta, z)$ on $|\zeta| < (K + 1)\pi$, its
  parity symmetries, and its Taylor series $G_K(\zeta, z) = \sum_{n=0}^\infty g_{K, 2n}(z)
  \zeta^{2n}$ with $g_{K, 2n}(z) = \Lambda_{2n, 1}(z) + 2(-1)^n \sum_{k=1}^K (-1)^k
  (k\pi)^{-2n-1} \sin(k\pi z)$ of exponential type $\le K\pi$.
- `Lidstone.cexp_mul_eq_buckKernelG`: decomposition `\eqref{Equation:expzetazAvecgt}` of
  $e^{\zeta z}$ in terms of $G_K(\zeta, 1 - z)$, $G_K(\zeta, z)$, and the trigonometric
  principal parts.
- `Lidstone.buckKernelH`, `Lidstone.sinh_mul_coth_eq_add_buckKernelH`: the companion kernel
  $H_K(\zeta, z) = \cosh(\zeta z) - G_K(\zeta, 1 - z)$ of `\eqref{Equation:HK}`, holomorphic on
  $|\zeta| < (K + 1)\pi$.

## Main declarations

- `Lidstone.partialFraction_sinh_pole_pair`
- `Lidstone.buckPrincipalSum`, `Lidstone.buckKernelG`, `Lidstone.buckPoly`
- `Lidstone.differentiable_buckKernelG_right`, `Lidstone.differentiableOn_buckKernelG_prod`,
  `Lidstone.differentiableOn_buckKernelG`, `Lidstone.hasSum_inv_sq_add_nat_pi_sq`,
  `Lidstone.hasSum_buckKernelG`, `Lidstone.summable_norm_buckKernelG`,
  `Lidstone.hasSumUniformlyOn_buckKernelG`
- `Lidstone.sinh_div_sinh_eq_buckPrincipalSum_add`, `Lidstone.cexp_mul_eq_buckKernelG`,
  `Lidstone.buckTrigKernel`, `Lidstone.differentiable_buckTrigKernel`,
  `Lidstone.buckTrigKernel_eq_div`, `Lidstone.cexp_mul_eq_buckKernelG_on_ball`
- `Lidstone.buckKernelH`, `Lidstone.differentiable_buckKernelH_right`,
  `Lidstone.differentiableOn_buckKernelH_prod`, `Lidstone.differentiableOn_buckKernelH`,
  `Lidstone.sinh_mul_coth_eq_add_buckKernelH`

## Source correspondence

Corresponds to the kernel definitions, holomorphy claims, and identities in Section 8
(, lines 865–900 and 969–981) of Michel Waldschmidt,
*"Lidstone interpolation I. One variable"*, `arXiv:2303.04514v1`:
- Partial-fraction identity (lines 867–872, Footnote 1): `Lidstone.partialFraction_sinh_pole_pair`.
- `\eqref{Equation:GK}` and Taylor expansion of $G_K(\zeta, z)$ (lines 873–894):
  `Lidstone.buckPrincipalSum`, `Lidstone.buckKernelG`, `Lidstone.buckPoly`,
  `Lidstone.differentiable_buckKernelG_right`, `Lidstone.differentiableOn_buckKernelG_prod`,
  `Lidstone.differentiableOn_buckKernelG`, `Lidstone.hasSum_inv_sq_add_nat_pi_sq`,
  `Lidstone.hasSum_buckKernelG`.
- `\eqref{Equation:expzetazAvecgt}` (lines 895–900): `Lidstone.cexp_mul_eq_buckKernelG`,
  `Lidstone.buckTrigKernel`, `Lidstone.cexp_mul_eq_buckKernelG_on_ball`.
- `\eqref{Equation:HK}` (lines 970–981): `Lidstone.buckKernelH`,
  `Lidstone.differentiable_buckKernelH_right`, `Lidstone.differentiableOn_buckKernelH_prod`,
  `Lidstone.differentiableOn_buckKernelH`, `Lidstone.sinh_mul_coth_eq_add_buckKernelH`.

## Formalization notes

None (Footnote 1 on line 868 already notes the missing factor of $2$ in Buck 1955 / Boas--Buck
1964).
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open scoped Polynomial Topology Filter NNReal Real
open Filter PaperLib

/-! ### Partial-fraction residue pairing (lines 867–872) -/

/-- Partial-fraction combination of the simple-pole principal parts of
$\zeta \mapsto \sinh(\zeta z)/\sinh(\zeta)$ at $\zeta = k\pi i$ and $\zeta = -k\pi i$ ($k \ge 1$):
$\frac{(-1)^k i \sin(k\pi z)}{\zeta - k\pi i} - \frac{(-1)^k i \sin(k\pi z)}{\zeta + k\pi i}
= 2\pi (-1)^{k+1} \frac{k\sin(k\pi z)}{\zeta^2 + k^2\pi^2}$. -/
theorem partialFraction_sinh_pole_pair (k : ℕ) (z : ℂ) {ζ : ℂ}
    (h1 : ζ - (k : ℂ) * Real.pi * Complex.I ≠ 0)
    (h2 : ζ + (k : ℂ) * Real.pi * Complex.I ≠ 0) :
    (-1 : ℂ) ^ k * Complex.I * Complex.sin ((k : ℂ) * Real.pi * z) /
        (ζ - (k : ℂ) * Real.pi * Complex.I) -
      (-1 : ℂ) ^ k * Complex.I * Complex.sin ((k : ℂ) * Real.pi * z) /
        (ζ + (k : ℂ) * Real.pi * Complex.I) =
      2 * Real.pi * (-1 : ℂ) ^ (k + 1) *
        ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
          (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) := by
  have hprod : (ζ - (k : ℂ) * Real.pi * Complex.I) * (ζ + (k : ℂ) * Real.pi * Complex.I) =
      ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 := by
    calc (ζ - (k : ℂ) * Real.pi * Complex.I) * (ζ + (k : ℂ) * Real.pi * Complex.I)
        = ζ ^ 2 - ((k : ℂ) * Real.pi) ^ 2 * Complex.I ^ 2 := by ring
      _ = ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 := by rw [Complex.I_sq]; ring
  have hdenom : ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 ≠ 0 := hprod ▸ mul_ne_zero h1 h2
  rw [div_sub_div _ _ h1 h2, hprod, ← mul_div_assoc, div_eq_div_iff hdenom hdenom, pow_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Principal-part sum, regularized kernel `G_K(ζ, z)`, and Taylor coefficients `g_{K,2n}(z)` -/

/-- The finite principal-part rational sum subtracted from $\sinh(\zeta z)/\sinh(\zeta)$ in
`\eqref{Equation:GK}`:
$2\pi \sum_{k=1}^K \frac{(-1)^{k+1} k \sin(k\pi z)}{\zeta^2 + k^2\pi^2}$. -/
noncomputable def buckPrincipalSum (K : ℕ) (ζ z : ℂ) : ℂ :=
  2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
    (-1 : ℂ) ^ (k + 1) * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
      (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)

/-- Unfolding lemma for `buckPrincipalSum`. -/
theorem buckPrincipalSum_def (K : ℕ) (ζ z : ℂ) :
    buckPrincipalSum K ζ z =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
        (-1 : ℂ) ^ (k + 1) * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
          (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) := by
  rfl

@[simp]
theorem buckPrincipalSum_zero (ζ z : ℂ) : buckPrincipalSum 0 ζ z = 0 := by
  simp [buckPrincipalSum]

theorem buckPrincipalSum_neg_left (K : ℕ) (ζ z : ℂ) :
    buckPrincipalSum K (-ζ) z = buckPrincipalSum K ζ z := by
  simp [buckPrincipalSum]

theorem buckPrincipalSum_neg_right (K : ℕ) (ζ z : ℂ) :
    buckPrincipalSum K ζ (-z) = -buckPrincipalSum K ζ z := by
  simp only [buckPrincipalSum, mul_neg, Complex.sin_neg, neg_div, Finset.sum_neg_distrib]

/-- The $m$-th pole $m\pi i$ of $\sinh(\zeta)$. -/
noncomputable def polePoint (m : ℤ) : ℂ :=
  (m : ℂ) * Real.pi * Complex.I

/-- The residue $(-1)^m i \sin(m\pi z)$ of $\sinh(\zeta z)/\sinh(\zeta)$ at $\zeta = m\pi i$. -/
noncomputable def poleRes (m : ℤ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * Complex.I * Complex.sin ((m : ℂ) * Real.pi * z)

/-- The holomorphic numerator
$\sinh(\zeta z) - \mathrm{Res}_m(z)\,\mathrm{dslope}(\sinh, m\pi i)(\zeta)$
vanishing at $\zeta = m\pi i$. -/
noncomputable def poleRemNum (m : ℤ) (z ζ : ℂ) : ℂ :=
  Complex.sinh (ζ * z) - poleRes m z * dslope Complex.sinh (polePoint m) ζ

/-- The finite set of nonzero pole indices $\{-K, \dots, K\} \setminus \{0\}$. -/
noncomputable def nonzeroPoleSet (K : ℕ) : Finset ℤ :=
  (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

private lemma polePoint_injective : Function.Injective polePoint := by
  intro a b hab
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have h1 : (a : ℂ) * ((Real.pi : ℂ) * Complex.I) = (b : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    dsimp [polePoint] at hab
    linear_combination hab
  exact Int.cast_injective (mul_right_cancel₀ hpiI h1)

private lemma norm_polePoint (m : ℤ) : ‖polePoint m‖ = |(m : ℝ)| * Real.pi := by
  dsimp [polePoint]
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma sinh_polePoint (m : ℤ) : Complex.sinh (polePoint m) = 0 := by
  dsimp [polePoint]
  rw [Complex.sinh_mul_I]
  have hsin : Complex.sin ((m : ℂ) * Real.pi) = 0 := by
    have h1 : ((m : ℂ) * Real.pi) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  rw [hsin, zero_mul]

private lemma cosh_polePoint (m : ℤ) : Complex.cosh (polePoint m) = (-1 : ℂ) ^ m := by
  dsimp [polePoint]
  rw [Complex.cosh_mul_I]
  have h1 : ((m : ℂ) * Real.pi) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_cos, Real.cos_int_mul_pi, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one]

private lemma dslope_sinh_polePoint_self (m : ℤ) :
    dslope Complex.sinh (polePoint m) (polePoint m) = (-1 : ℂ) ^ m := by
  rw [dslope_same, Complex.deriv_sinh, cosh_polePoint]

private lemma dslope_sinh_polePoint_of_ne (m : ℤ) {ζ : ℂ} (hζ : ζ ≠ polePoint m) :
    dslope Complex.sinh (polePoint m) ζ = Complex.sinh ζ / (ζ - polePoint m) := by
  rw [dslope_of_ne _ hζ, slope_def_field, sinh_polePoint, sub_zero]

private lemma poleRemNum_self (m : ℤ) (z : ℂ) : poleRemNum m z (polePoint m) = 0 := by
  dsimp [poleRemNum]
  rw [dslope_sinh_polePoint_self]
  dsimp [polePoint, poleRes]
  rw [mul_assoc ((m : ℂ) * Real.pi), mul_comm Complex.I z, ← mul_assoc ((m : ℂ) * Real.pi),
    Complex.sinh_mul_I]
  calc Complex.sin ((m : ℂ) * Real.pi * z) * Complex.I -
        (-1 : ℂ) ^ m * Complex.I * Complex.sin ((m : ℂ) * Real.pi * z) * (-1 : ℂ) ^ m
      = (1 - (-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          (Complex.sin ((m : ℂ) * Real.pi * z) * Complex.I) := by ring
    _ = 0 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
          show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
        ring

private lemma differentiable_dslope_sinh_polePoint (m : ℤ) :
    Differentiable ℂ (dslope Complex.sinh (polePoint m)) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sinh.differentiableOn

private lemma lidstoneKernelOne_sub_pole_eq_dslope {m : ℤ} (_hm : m ≠ 0) (z : ℂ) {ζ : ℂ}
    (hζm : ζ ≠ polePoint m) (hsinh : Complex.sinh ζ ≠ 0) :
    lidstoneKernelOne ζ z - poleRes m z / (ζ - polePoint m) =
      dslope (poleRemNum m z) (polePoint m) ζ / dslope Complex.sinh (polePoint m) ζ := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    subst h0
    exact hsinh Complex.sinh_zero
  have hsub : ζ - polePoint m ≠ 0 := sub_ne_zero.mpr hζm
  rw [lidstoneKernelOne_of_ne_zero hζ0, dslope_of_ne _ hζm, slope_def_field, poleRemNum_self,
    sub_zero, dslope_sinh_polePoint_of_ne m hζm, div_div_div_cancel_right₀ hsub]
  dsimp [poleRemNum]
  rw [dslope_sinh_polePoint_of_ne m hζm]
  field_simp [hsub, hsinh]

private lemma buckPrincipalSum_eq_sum_nonzeroPoleSet (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m) :
    buckPrincipalSum K ζ z =
      ∑ m ∈ nonzeroPoleSet K, poleRes m z / (ζ - polePoint m) := by
  have hsplit : nonzeroPoleSet K =
      Finset.image Int.ofNat (Finset.Icc 1 K) ∪
        Finset.image (fun k : ℕ ↦ -(k : ℤ)) (Finset.Icc 1 K) := by
    ext m
    simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_image, Int.ofNat_eq_natCast]
    constructor
    · rintro ⟨hm0, hlo, hhi⟩
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · right; refine ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
      · exact absurd rfl hm0
      · left; refine ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint (Finset.image Int.ofNat (Finset.Icc 1 K))
      (Finset.image (fun k : ℕ ↦ -(k : ℤ)) (Finset.Icc 1 K)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_image, Finset.mem_Icc, Int.ofNat_eq_natCast] at hm1 hm2
    rcases hm1 with ⟨a, ⟨ha1, _⟩, rfl⟩
    rcases hm2 with ⟨b, ⟨hb1, _⟩, hb_eq⟩
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Int.ofNat.inj h),
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    ← Finset.sum_add_distrib, buckPrincipalSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem : (k : ℤ) ∈ nonzeroPoleSet K := by
    simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc] at hk ⊢
    omega
  have hnk_mem : -(k : ℤ) ∈ nonzeroPoleSet K := by
    simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc] at hk ⊢
    omega
  have h1 : ζ - (k : ℂ) * Real.pi * Complex.I ≠ 0 :=
    sub_ne_zero.mpr (hnot (k : ℤ) hk_mem)
  have h2 : ζ + (k : ℂ) * Real.pi * Complex.I ≠ 0 := by
    intro hEq
    refine hnot (-(k : ℤ)) hnk_mem ?_
    dsimp [polePoint]
    push_cast
    calc (ζ : ℂ) = (ζ + (k : ℂ) * Real.pi * Complex.I) - (k : ℂ) * Real.pi * Complex.I := by ring
      _ = 0 - (k : ℂ) * Real.pi * Complex.I := by rw [hEq]
      _ = -(k : ℂ) * Real.pi * Complex.I := by ring
  have hpair := partialFraction_sinh_pole_pair k z h1 h2
  have hneg_term : poleRes (-(k : ℤ)) z / (ζ - polePoint (-(k : ℤ))) =
      -((-1 : ℂ) ^ k * Complex.I * Complex.sin ((k : ℂ) * Real.pi * z) /
        (ζ + (k : ℂ) * Real.pi * Complex.I)) := by
    dsimp [poleRes, polePoint]
    have hm1 : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hm1, Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul, Complex.sin_neg,
      mul_neg, neg_div]
    congr 1
    ring
  have hpos_term : poleRes (Int.ofNat k) z / (ζ - polePoint (Int.ofNat k)) =
      (-1 : ℂ) ^ k * Complex.I * Complex.sin ((k : ℂ) * Real.pi * z) /
        (ζ - (k : ℂ) * Real.pi * Complex.I) := by
    simp [poleRes, polePoint]
  rw [hpos_term, hneg_term, ← sub_eq_add_neg, hpair]
  ring

/-- Explicit removable-singularity formula for $G_K(\zeta, z)$ near the pole $\zeta = m\pi i$. -/
noncomputable def buckKernelGAtPole (K : ℕ) (m : ℤ) (ζ z : ℂ) : ℂ :=
  dslope (poleRemNum m z) (polePoint m) ζ / dslope Complex.sinh (polePoint m) ζ -
    ∑ j ∈ (nonzeroPoleSet K).erase m, poleRes j z / (ζ - polePoint j)

/-- The regularized kernel $G_K(\zeta, z)$ of `\eqref{Equation:GK}` (lines 873–878), equal to
$\frac{\sinh(\zeta z)}{\sinh(\zeta)} -
2\pi \sum_{k=1}^K \frac{(-1)^{k+1} k\sin(k\pi z)}{\zeta^2 + k^2\pi^2}$
for $\zeta \notin \pi i \mathbb{Z}$ and extended holomorphically across $\zeta = 0$ and
$\zeta = \pm k\pi i$ ($1 \le k \le K$) to the open disc $|\zeta| < (K + 1)\pi$. -/
noncomputable def buckKernelG (K : ℕ) (ζ z : ℂ) : ℂ := by
  classical
  exact if h : ∃ m ∈ nonzeroPoleSet K, ζ = polePoint m then
    buckKernelGAtPole K (Classical.choose h) ζ z
  else
    lidstoneKernelOne ζ z - buckPrincipalSum K ζ z

theorem buckKernelG_of_not_pole (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m) :
    buckKernelG K ζ z = lidstoneKernelOne ζ z - buckPrincipalSum K ζ z := by
  classical
  have hno : ¬ ∃ m ∈ nonzeroPoleSet K, ζ = polePoint m := by
    rintro ⟨m, hm, rfl⟩
    exact hnot m hm rfl
  simp [buckKernelG, hno]

theorem buckKernelG_at_pole (K : ℕ) {m : ℤ} (hm : m ∈ nonzeroPoleSet K) (z : ℂ) :
    buckKernelG K (polePoint m) z = buckKernelGAtPole K m (polePoint m) z := by
  classical
  have hex : ∃ m' ∈ nonzeroPoleSet K, polePoint m = polePoint m' := ⟨m, hm, rfl⟩
  have hch : Classical.choose hex = m := (polePoint_injective (Classical.choose_spec hex).2).symm
  simp [buckKernelG, hex, hch]

private theorem buckKernelG_eq_buckKernelGAtPole {K : ℕ} {m : ℤ} (hm : m ∈ nonzeroPoleSet K)
    (z : ℂ) {ζ : ℂ} (hnot_other : ∀ j : ℤ, j ≠ m → ζ ≠ polePoint j) :
    buckKernelG K ζ z = buckKernelGAtPole K m ζ z := by
  by_cases hζm : ζ = polePoint m
  · subst hζm
    exact buckKernelG_at_pole K hm z
  · have hnot : ∀ j ∈ nonzeroPoleSet K, ζ ≠ polePoint j := by
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact hζm
      · exact hnot_other j hjm
    have hsinh : Complex.sinh ζ ≠ 0 := by
      intro h0
      rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨j, rfl⟩
      by_cases hjm : j = m
      · subst hjm; exact hζm rfl
      · exact hnot_other j hjm rfl
    rw [buckKernelG_of_not_pole K z hnot, buckPrincipalSum_eq_sum_nonzeroPoleSet K z hnot,
      ← Finset.add_sum_erase (nonzeroPoleSet K) (fun j ↦ poleRes j z / (ζ - polePoint j)) hm,
      ← sub_sub, lidstoneKernelOne_sub_pole_eq_dslope (Finset.ne_of_mem_erase hm) z hζm hsinh]
    rfl

theorem buckKernelG_eq_on_ball_pi (K : ℕ) (z : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) :
    buckKernelG K ζ z = lidstoneKernelOne ζ z - buckPrincipalSum K ζ z := by
  refine buckKernelG_of_not_pole K z fun m hm hEq ↦ ?_
  subst hEq
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  rw [norm_polePoint] at hζ
  nlinarith [Real.pi_pos]

/-- **Equation `\eqref{Equation:GK}`**: for every $K \in \mathbb{N}$, $z \in \mathbb{C}$, and
$\zeta \in \mathbb{C} \setminus \pi i \mathbb{Z}$,
$\frac{\sinh(\zeta z)}{\sinh(\zeta)} =
2\pi \sum_{k=1}^K \frac{(-1)^{k+1} k\sin(k\pi z)}{\zeta^2 + k^2\pi^2} + G_K(\zeta, z)$. -/
theorem sinh_div_sinh_eq_buckPrincipalSum_add (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ∀ m : ℤ, ζ ≠ (m : ℂ) * Real.pi * Complex.I) :
    Complex.sinh (ζ * z) / Complex.sinh ζ =
      buckPrincipalSum K ζ z + buckKernelG K ζ z := by
  have hζ0 : ζ ≠ 0 := by simpa using hζ 0
  have hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m := fun m _ ↦ hζ m
  rw [buckKernelG_of_not_pole K z hnot, lidstoneKernelOne_of_ne_zero hζ0, add_sub_cancel]

private lemma not_pole_all_of_lt_succ_pi {K : ℕ} {w : ℂ} (hw0 : w ≠ 0)
    (hw_ball : ‖w‖ < ((K + 1 : ℕ) : ℝ) * Real.pi)
    (hnot : ∀ j ∈ nonzeroPoleSet K, w ≠ polePoint j) :
    ∀ m : ℤ, w ≠ (m : ℂ) * Real.pi * Complex.I := by
  intro m hm
  by_cases hm0 : m = 0
  · exact hw0 (by simpa [hm0] using hm)
  · have hnorm : ‖w‖ = |(m : ℝ)| * Real.pi := by rw [hm]; exact norm_polePoint m
    rw [hnorm] at hw_ball
    have hlt : |(m : ℝ)| < (K : ℝ) + 1 :=
      (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by push_cast at hw_ball; linarith)
    have hm_le : |m| ≤ (K : ℤ) := by
      have : |m| < (K : ℤ) + 1 := by exact_mod_cast hlt
      omega
    exact hnot m (Finset.mem_erase.mpr ⟨hm0, Finset.mem_Icc.mpr (abs_le.mp hm_le)⟩) hm

private lemma dslope_sinh_mul (p w z : ℂ) :
    dslope (fun u : ℂ ↦ Complex.sinh (u * z)) p w =
      Complex.sinh (p * z) * z * dslope Complex.cosh 0 ((w - p) * z) +
        Complex.cosh (p * z) * z * dslope Complex.sinh 0 ((w - p) * z) := by
  by_cases hwp : w = p
  · subst hwp
    have hderiv : deriv (fun u : ℂ ↦ Complex.sinh (u * z)) w = Complex.cosh (w * z) * z := by
      have h := ((Complex.hasDerivAt_sinh (w * z)).comp w ((hasDerivAt_id w).mul_const z)).deriv
      rwa [one_mul] at h
    rw [dslope_same, hderiv, sub_self, zero_mul, dslope_same, dslope_same,
      Complex.deriv_cosh, Complex.deriv_sinh, Complex.sinh_zero, Complex.cosh_zero]
    ring
  · by_cases hz : z = 0
    · subst hz; simp [dslope_of_ne _ hwp, slope_def_field]
    · have hwz : (w - p) * z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hwp) hz
      rw [dslope_of_ne _ hwp, slope_def_field, dslope_of_ne _ hwz, slope_def_field,
        dslope_of_ne _ hwz, slope_def_field, sub_zero, Complex.cosh_zero, Complex.sinh_zero,
        sub_zero]
      have hadd : Complex.sinh (w * z) =
          Complex.sinh (p * z) * Complex.cosh ((w - p) * z) +
            Complex.cosh (p * z) * Complex.sinh ((w - p) * z) := by
        rw [show w * z = p * z + (w - p) * z by ring, Complex.sinh_add]
      rw [hadd]
      have hsub : w - p ≠ 0 := sub_ne_zero.mpr hwp
      field_simp [hsub, hz]
      ring

private lemma differentiable_poleRes (m : ℤ) : Differentiable ℂ (poleRes m) :=
  (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)).const_mul _

private lemma differentiableAt_fun_div_prod {f g : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℂ (fun p ↦ f p / g p) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgx)

private lemma differentiable_dslope_poleRemNum_prod (m : ℤ) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ dslope (poleRemNum m p.2) (polePoint m) p.1) := by
  have hdslope_eq : ∀ p : ℂ × ℂ,
      dslope (poleRemNum m p.2) (polePoint m) p.1 =
        (Complex.sinh (polePoint m * p.2) * p.2 *
            dslope Complex.cosh 0 ((p.1 - polePoint m) * p.2) +
          Complex.cosh (polePoint m * p.2) * p.2 *
            dslope Complex.sinh 0 ((p.1 - polePoint m) * p.2)) -
          poleRes m p.2 * dslope (dslope Complex.sinh (polePoint m)) (polePoint m) p.1 := by
    intro p
    rw [← dslope_sinh_mul (polePoint m) p.1 p.2]
    by_cases hp : p.1 = polePoint m
    · rw [hp, dslope_same, dslope_same, dslope_same]
      have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.sinh (u * p.2)) (polePoint m) :=
        (Complex.differentiable_sinh.comp (differentiable_id.mul_const p.2)).differentiableAt
      have hd2 : DifferentiableAt ℂ (dslope Complex.sinh (polePoint m)) (polePoint m) :=
        (differentiable_dslope_sinh_polePoint m).differentiableAt
      change deriv (fun u ↦ Complex.sinh (u * p.2) -
          poleRes m p.2 * dslope Complex.sinh (polePoint m) u) (polePoint m) = _
      rw [deriv_fun_sub hd1 (hd2.const_mul _), deriv_const_mul _ hd2]
    · rw [dslope_of_ne _ hp, dslope_of_ne _ hp, dslope_of_ne _ hp,
        slope_def_field, slope_def_field, slope_def_field]
      dsimp [poleRemNum]; ring
  rw [show (fun p : ℂ × ℂ ↦ dslope (poleRemNum m p.2) (polePoint m) p.1) = _ from
    funext hdslope_eq]
  have hd_cosh : Differentiable ℂ (dslope Complex.cosh 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_cosh.differentiableOn
  have hd_sinh : Differentiable ℂ (dslope Complex.sinh 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn
  have hd_d2 : Differentiable ℂ (dslope (dslope Complex.sinh (polePoint m)) (polePoint m)) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (differentiable_dslope_sinh_polePoint m).differentiableOn
  have harg : Differentiable ℂ (fun p : ℂ × ℂ ↦ (p.1 - polePoint m) * p.2) :=
    (differentiable_fst.fun_sub (differentiable_const _)).fun_mul differentiable_snd
  have hpz : Differentiable ℂ (fun p : ℂ × ℂ ↦ polePoint m * p.2) :=
    (differentiable_const _).fun_mul differentiable_snd
  exact ((((Complex.differentiable_sinh.fun_comp hpz).fun_mul differentiable_snd).fun_mul
      (hd_cosh.fun_comp harg)).fun_add
    (((Complex.differentiable_cosh.fun_comp hpz).fun_mul differentiable_snd).fun_mul
      (hd_sinh.fun_comp harg))).fun_sub
    (((differentiable_poleRes m).fun_comp differentiable_snd).fun_mul
      (hd_d2.fun_comp differentiable_fst))

private lemma lidstoneKernelOne_eq_dslope_div {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    lidstoneKernelOne ζ z =
      (z * dslope Complex.sinh 0 (ζ * z)) / dslope Complex.sinh 0 ζ := by
  by_cases hζ0 : ζ = 0
  · subst hζ0; simp [dslope_same, Complex.deriv_sinh]
  · rw [lidstoneKernelOne_of_ne_zero hζ0, dslope_of_ne _ hζ0, slope_def_field,
      Complex.sinh_zero, sub_zero, sub_zero]
    by_cases hz : z = 0
    · subst hz; simp
    · have hζz : ζ * z ≠ 0 := mul_ne_zero hζ0 hz
      rw [dslope_of_ne _ hζz, slope_def_field, Complex.sinh_zero, sub_zero, sub_zero]
      have hsinh : Complex.sinh ζ ≠ 0 := sinh_ne_zero_of_norm_lt_pi hζ0 hζ
      field_simp [hζ0, hz, hsinh]

private lemma differentiableAt_buckPrincipalSum_prod (K : ℕ) {ζ z : ℂ}
    (hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ buckPrincipalSum K p.1 p.2) (ζ, z) := by
  dsimp only [buckPrincipalSum]
  refine (DifferentiableAt.fun_sum fun k hk ↦ ?_).const_mul _
  refine differentiableAt_fun_div_prod
    (((Complex.differentiable_sin.fun_comp
      ((differentiable_const _).fun_mul differentiable_snd)).const_mul _).differentiableAt)
    (((differentiable_fst.fun_pow 2).fun_add (differentiable_const _)).differentiableAt) ?_
  intro hden
  have hfac : (ζ - (k : ℂ) * Real.pi * Complex.I) * (ζ + (k : ℂ) * Real.pi * Complex.I) = 0 := by
    calc (ζ - (k : ℂ) * Real.pi * Complex.I) * (ζ + (k : ℂ) * Real.pi * Complex.I)
        = ζ ^ 2 - ((k : ℂ) * Real.pi) ^ 2 * Complex.I ^ 2 := by ring
      _ = ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 0 := hden
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hnot (k : ℤ)
      (by simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc] at hk ⊢; omega)
      (by dsimp [polePoint]; linear_combination h1)
  · exact hnot (-(k : ℤ))
      (by simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc] at hk ⊢; omega)
      (by dsimp [polePoint]; rw [Int.cast_neg, Int.cast_natCast]; linear_combination h2)

/-- Entireness of $z \mapsto G_K(\zeta, z)$ for every fixed $\zeta \in \mathbb{C}$. -/
theorem differentiable_buckKernelG_right (K : ℕ) (ζ : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ buckKernelG K ζ z) := by
  by_cases hpole : ∃ m ∈ nonzeroPoleSet K, ζ = polePoint m
  · rcases hpole with ⟨m, hm, rfl⟩
    rw [show (fun z : ℂ ↦ buckKernelG K (polePoint m) z) =
        fun z ↦ buckKernelGAtPole K m (polePoint m) z from
      funext fun z ↦ buckKernelG_at_pole K hm z]
    dsimp only [buckKernelGAtPole]
    refine (((differentiable_dslope_poleRemNum_prod m).comp
      ((differentiable_const _).prodMk differentiable_id)).div_const _).sub ?_
    exact Differentiable.fun_sum fun j _ ↦ (differentiable_poleRes j).div_const _
  · have hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m := fun m hm hEq ↦ hpole ⟨m, hm, hEq⟩
    rw [show (fun z : ℂ ↦ buckKernelG K ζ z) =
        fun z ↦ lidstoneKernelOne ζ z - buckPrincipalSum K ζ z from
      funext fun z ↦ buckKernelG_of_not_pole K z hnot]
    have h1 : Differentiable ℂ (fun z : ℂ ↦ lidstoneKernelOne ζ z) := by
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp
      · rw [show (fun z : ℂ ↦ lidstoneKernelOne ζ z) =
            fun z ↦ Complex.sinh (ζ * z) / Complex.sinh ζ from
          funext fun z ↦ lidstoneKernelOne_of_ne_zero hζ0 z]
        exact (Complex.differentiable_sinh.comp
          ((differentiable_const ζ).mul differentiable_id)).div_const _
    have h2 : Differentiable ℂ (fun z : ℂ ↦ buckPrincipalSum K ζ z) := by
      dsimp only [buckPrincipalSum]
      refine (Differentiable.fun_sum fun k _ ↦ ?_).const_mul _
      exact (((Complex.differentiable_sin.comp
        ((differentiable_const _).mul differentiable_id)).const_mul _).div_const _)
    exact h1.sub h2

/-- Joint holomorphy of $(\zeta, z) \mapsto G_K(\zeta, z)$ on
$\{(\zeta, z) \in \mathbb{C}^2 \mid |\zeta| < (K + 1)\pi\}$. -/
theorem differentiableOn_buckKernelG_prod (K : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ buckKernelG K p.1 p.2)
      (Metric.ball (0 : ℂ) (((K + 1 : ℕ) : ℝ) * Real.pi) ×ˢ Set.univ) := by
  rintro ⟨ζ, z⟩ ⟨hζ, _⟩
  rw [Metric.mem_ball, dist_zero_right] at hζ
  have hd_sinh0 : Differentiable ℂ (dslope Complex.sinh 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn
  by_cases hball : ‖ζ‖ < Real.pi
  · have hmem : (ζ, z) ∈ Metric.ball (0 : ℂ) Real.pi ×ˢ (Set.univ : Set ℂ) :=
      ⟨by rwa [Metric.mem_ball, dist_zero_right], trivial⟩
    have hev : (fun p : ℂ × ℂ ↦ buckKernelG K p.1 p.2) =ᶠ[𝓝 (ζ, z)]
        fun p : ℂ × ℂ ↦
          (p.2 * dslope Complex.sinh 0 (p.1 * p.2)) / dslope Complex.sinh 0 p.1 -
            buckPrincipalSum K p.1 p.2 := by
      filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem] with p hp
      have hp_lt : ‖p.1‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      rw [buckKernelG_eq_on_ball_pi K p.2 hp_lt, lidstoneKernelOne_eq_dslope_div hp_lt]
    have hden0 : dslope Complex.sinh 0 ζ ≠ 0 := by
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp [dslope_same, Complex.deriv_sinh]
      · rw [dslope_of_ne _ hζ0, slope_def_field, Complex.sinh_zero, sub_zero, sub_zero]
        exact div_ne_zero (sinh_ne_zero_of_norm_lt_pi hζ0 hball) hζ0
    have hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m := fun m hm hEq ↦ by
      subst hEq
      have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs (Finset.ne_of_mem_erase hm)
      rw [norm_polePoint] at hball; nlinarith [Real.pi_pos]
    have h1 : DifferentiableAt ℂ
        (fun p : ℂ × ℂ ↦ (p.2 * dslope Complex.sinh 0 (p.1 * p.2)) / dslope Complex.sinh 0 p.1)
        (ζ, z) :=
      differentiableAt_fun_div_prod
        (differentiable_snd.fun_mul
          (hd_sinh0.fun_comp (differentiable_fst.fun_mul differentiable_snd))).differentiableAt
        (hd_sinh0.fun_comp differentiable_fst).differentiableAt hden0
    exact (h1.sub (differentiableAt_buckPrincipalSum_prod K hnot)).congr_of_eventuallyEq hev
      |>.differentiableWithinAt
  · push Not at hball
    by_cases hpole : ∃ m ∈ nonzeroPoleSet K, ζ = polePoint m
    · rcases hpole with ⟨m, hm, rfl⟩
      have hmem : (polePoint m, z) ∈
          Metric.ball (polePoint m) (Real.pi / 2) ×ˢ (Set.univ : Set ℂ) :=
        ⟨Metric.mem_ball_self (half_pos Real.pi_pos), trivial⟩
      have hev : (fun p : ℂ × ℂ ↦ buckKernelG K p.1 p.2) =ᶠ[𝓝 (polePoint m, z)]
          fun p : ℂ × ℂ ↦ buckKernelGAtPole K m p.1 p.2 := by
        filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem] with p hp
        refine buckKernelG_eq_buckKernelGAtPole hm p.2 fun j hjm heq ↦ ?_
        have hw := hp.1
        rw [heq, Metric.mem_ball, dist_eq_norm] at hw
        have hge1 : (1 : ℝ) ≤ |((j - m : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjm)
        have hnorm : ‖polePoint j - polePoint m‖ = |((j - m : ℤ) : ℝ)| * Real.pi := by
          rw [show polePoint j - polePoint m = polePoint (j - m) by
            dsimp [polePoint]; push_cast; ring, norm_polePoint]
        rw [hnorm] at hw; nlinarith [Real.pi_pos]
      have hden_ne : dslope Complex.sinh (polePoint m) (polePoint m) ≠ 0 := by
        rw [dslope_sinh_polePoint_self]; exact zpow_ne_zero m (by norm_num)
      have h1 : DifferentiableAt ℂ
          (fun p : ℂ × ℂ ↦ dslope (poleRemNum m p.2) (polePoint m) p.1 /
            dslope Complex.sinh (polePoint m) p.1) (polePoint m, z) :=
        differentiableAt_fun_div_prod
          (differentiable_dslope_poleRemNum_prod m).differentiableAt
          ((differentiable_dslope_sinh_polePoint m).fun_comp differentiable_fst).differentiableAt
          hden_ne
      have h2 : DifferentiableAt ℂ
          (fun p : ℂ × ℂ ↦ ∑ j ∈ (nonzeroPoleSet K).erase m,
            poleRes j p.2 / (p.1 - polePoint j)) (polePoint m, z) := by
        refine DifferentiableAt.fun_sum fun j hj ↦ ?_
        exact differentiableAt_fun_div_prod
          ((differentiable_poleRes j).fun_comp differentiable_snd).differentiableAt
          (differentiable_fst.fun_sub (differentiable_const _)).differentiableAt
          (sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (polePoint_injective h.symm))
      exact (h1.sub h2).congr_of_eventuallyEq hev |>.differentiableWithinAt
    · have hnot : ∀ m ∈ nonzeroPoleSet K, ζ ≠ polePoint m := fun m hm hEq ↦ hpole ⟨m, hm, hEq⟩
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by subst h0; simp at hball; linarith [Real.pi_pos]
      have hsinh_ne : Complex.sinh ζ ≠ 0 := fun h0 ↦ by
        rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨m, hm⟩
        exact not_pole_all_of_lt_succ_pi hζ0 hζ hnot m hm
      have hopen : IsOpen (((Finset.image polePoint (nonzeroPoleSet K) : Set ℂ)ᶜ ∩
          {w : ℂ | w ≠ 0}) ×ˢ (Set.univ : Set ℂ)) :=
        (((Finset.finite_toSet _).isClosed.isOpen_compl).inter isOpen_ne).prod isOpen_univ
      have hmem : (ζ, z) ∈ ((Finset.image polePoint (nonzeroPoleSet K) : Set ℂ)ᶜ ∩
          {w : ℂ | w ≠ 0}) ×ˢ (Set.univ : Set ℂ) := by
        refine ⟨⟨?_, hζ0⟩, trivial⟩
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image]
        rintro ⟨m, hm, hEq⟩; exact hnot m hm hEq.symm
      have hev : (fun p : ℂ × ℂ ↦ buckKernelG K p.1 p.2) =ᶠ[𝓝 (ζ, z)]
          fun p : ℂ × ℂ ↦
            Complex.sinh (p.1 * p.2) / Complex.sinh p.1 - buckPrincipalSum K p.1 p.2 := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have hnot_p : ∀ m ∈ nonzeroPoleSet K, p.1 ≠ polePoint m := fun m hm hEq ↦
          hp.1.1 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, hEq.symm⟩))
        rw [buckKernelG_of_not_pole K p.2 hnot_p, lidstoneKernelOne_of_ne_zero hp.1.2]
      have h1 : DifferentiableAt ℂ
          (fun p : ℂ × ℂ ↦ Complex.sinh (p.1 * p.2) / Complex.sinh p.1) (ζ, z) :=
        differentiableAt_fun_div_prod
          (Complex.differentiable_sinh.fun_comp
            (differentiable_fst.fun_mul differentiable_snd)).differentiableAt
          (Complex.differentiable_sinh.fun_comp differentiable_fst).differentiableAt hsinh_ne
      exact (h1.sub (differentiableAt_buckPrincipalSum_prod K hnot)).congr_of_eventuallyEq hev
        |>.differentiableWithinAt

/-- Holomorphy of $\zeta \mapsto G_K(\zeta, z)$ on the open disc $|\zeta| < (K + 1)\pi$. -/
theorem differentiableOn_buckKernelG (K : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (fun ζ ↦ buckKernelG K ζ z) (Metric.ball 0 ((K + 1) * Real.pi)) :=
  (differentiableOn_buckKernelG_prod K).comp
    (differentiable_id.prodMk (differentiable_const z)).differentiableOn
    fun _ hζ ↦ ⟨by simpa [Nat.cast_add, Nat.cast_one] using hζ, trivial⟩

private lemma eq_on_ball_of_eq_off_nonzeroPoleSet (K : ℕ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 ((K + 1) * Real.pi)))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 ((K + 1) * Real.pi)))
    (heq : ∀ w : ℂ, ‖w‖ < ((K + 1 : ℕ) : ℝ) * Real.pi →
      (∀ j ∈ nonzeroPoleSet K, w ≠ polePoint j) → f₁ w = f₂ w)
    {ζ : ℂ} (hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi) : f₁ ζ = f₂ ζ := by
  by_cases hpole : ∃ m ∈ nonzeroPoleSet K, ζ = polePoint m
  · rcases hpole with ⟨m, hm, rfl⟩
    have hm_abs : |(m : ℝ)| ≤ K := by
      have : |m| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2)
      exact_mod_cast this
    have hball_m : polePoint m ∈ Metric.ball (0 : ℂ) (((K : ℝ) + 1) * Real.pi) := by
      rw [Metric.mem_ball, dist_zero_right, norm_polePoint]
      exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    have hcont1 : ContinuousAt f₁ (polePoint m) :=
      hf₁.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hball_m)
    have hcont2 : ContinuousAt f₂ (polePoint m) :=
      hf₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hball_m)
    have hev : f₁ =ᶠ[𝓝[≠] (polePoint m)] f₂ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos Real.pi_pos)))]
        with w hw1 hw2
      have hw_ball : ‖w‖ < ((K + 1 : ℕ) : ℝ) * Real.pi := by
        rw [Metric.mem_ball, dist_eq_norm] at hw2
        have htri : ‖w‖ ≤ ‖polePoint m‖ + ‖w - polePoint m‖ := norm_le_insert' w (polePoint m)
        rw [norm_polePoint] at htri
        push_cast
        nlinarith [Real.pi_pos]
      refine heq w hw_ball fun j hj heq_j ↦ ?_
      subst heq_j
      by_cases hjm : j = m
      · exact hw1 (by simp [hjm])
      · rw [Metric.mem_ball, dist_eq_norm] at hw2
        have hge1 : (1 : ℝ) ≤ |((j - m : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjm)
        have hnorm : ‖polePoint j - polePoint m‖ = |((j - m : ℤ) : ℝ)| * Real.pi := by
          have : polePoint j - polePoint m = polePoint (j - m) := by
            dsimp [polePoint]; push_cast; ring
          rw [this, norm_polePoint]
        rw [hnorm] at hw2
        nlinarith [Real.pi_pos]
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · exact heq ζ hζ fun m hm hEq ↦ hpole ⟨m, hm, hEq⟩

private lemma eq_of_eq_off_nonzeroPoleSet (K : ℕ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 ((K + 1) * Real.pi)))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 ((K + 1) * Real.pi)))
    (heq : ∀ w : ℂ, (∀ j ∈ nonzeroPoleSet K, w ≠ polePoint j) → f₁ w = f₂ w)
    (ζ : ℂ) : f₁ ζ = f₂ ζ := by
  by_cases hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi
  · exact eq_on_ball_of_eq_off_nonzeroPoleSet K hf₁ hf₂ (fun w _ hnot ↦ heq w hnot) hζ
  · refine heq ζ fun m hm hEq ↦ hζ ?_
    subst hEq
    rw [norm_polePoint]
    have hm_abs : |(m : ℝ)| ≤ K := by
      have : |m| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2)
      exact_mod_cast this
    push_cast
    nlinarith [Real.pi_pos]

theorem buckKernelG_neg_left (K : ℕ) (ζ z : ℂ) :
    buckKernelG K (-ζ) z = buckKernelG K ζ z := by
  refine eq_of_eq_off_nonzeroPoleSet K
    ((differentiableOn_buckKernelG K z).comp differentiable_neg.differentiableOn
      fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw)
    (differentiableOn_buckKernelG K z) (fun w hnot_w ↦ ?_) ζ
  dsimp only [Function.comp_apply]
  have hnot_nw : ∀ j ∈ nonzeroPoleSet K, -w ≠ polePoint j := by
    intro j hj heq
    apply hnot_w (-j)
      (by simp only [nonzeroPoleSet, Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega)
    have h1 : w = -polePoint j := neg_eq_iff_eq_neg.mp heq
    rw [h1]
    dsimp [polePoint]; push_cast; ring
  rw [buckKernelG_of_not_pole K z hnot_nw, buckKernelG_of_not_pole K z hnot_w,
    lidstoneKernelOne_neg, buckPrincipalSum_neg_left]

theorem buckKernelG_neg_right (K : ℕ) (ζ z : ℂ) :
    buckKernelG K ζ (-z) = -buckKernelG K ζ z := by
  refine eq_of_eq_off_nonzeroPoleSet K
    (differentiableOn_buckKernelG K (-z))
    (differentiableOn_buckKernelG K z).neg (fun w hnot_w ↦ ?_) ζ
  dsimp only [Pi.neg_apply]
  rw [buckKernelG_of_not_pole K (-z) hnot_w, buckKernelG_of_not_pole K z hnot_w,
    lidstoneKernelOne_eval_neg, buckPrincipalSum_neg_right]
  ring

/-! ### Taylor coefficients `g_{K, 2n}(z)` and Taylor series of `G_K(ζ, z)` (lines 879–894) -/

/-- The Taylor coefficients $g_{K, 2n}(z)$ of
$G_K(\zeta, z) = \sum_{n=0}^\infty g_{K, 2n}(z)\zeta^{2n}$ (line 892):
$g_{K, 2n}(z) = \Lambda_{2n, 1}(z) + 2(-1)^n \sum_{k=1}^K (-1)^k (k\pi)^{-2n-1} \sin(k\pi z)$. -/
noncomputable def buckPoly (K n : ℕ) (z : ℂ) : ℂ :=
  (lidstonePolyOne n).eval z +
    2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
      (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
        Complex.sin ((k : ℂ) * Real.pi * z)

theorem buckPoly_def (K n : ℕ) (z : ℂ) :
    buckPoly K n z =
      (lidstonePolyOne n).eval z +
        2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
          (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z) := by
  rfl

@[simp]
theorem buckPoly_zero (n : ℕ) (z : ℂ) : buckPoly 0 n z = (lidstonePolyOne n).eval z := by
  simp [buckPoly]

theorem buckPoly_neg (K n : ℕ) (z : ℂ) : buckPoly K n (-z) = -buckPoly K n z := by
  dsimp [buckPoly]
  rw [lidstonePolyOne_eval_neg]
  have hsum :
      (∑ k ∈ Finset.Icc 1 K,
        (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * -z)) =
      -(∑ k ∈ Finset.Icc 1 K,
        (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_neg, Complex.sin_neg]
    ring
  rw [hsum]
  ring

theorem differentiable_buckPoly (K n : ℕ) : Differentiable ℂ (buckPoly K n) := by
  unfold buckPoly
  refine (lidstonePolyOne n).differentiable.add ((Differentiable.fun_sum fun k _ ↦ ?_).const_mul _)
  exact (Complex.differentiable_sin.comp
    ((differentiable_const _).mul differentiable_id)).const_mul _

/-- Each Taylor coefficient $z \mapsto g_{K, 2n}(z)$ has exponential type at most $K\pi$. -/
theorem exponentialType_buckPoly_le (K n : ℕ) :
    Complex.exponentialType (buckPoly K n) ≤ ENNReal.ofReal ((K : ℝ) * Real.pi) := by
  have hpoly : Complex.exponentialType (fun z : ℂ ↦ (lidstonePolyOne n).eval z) = 0 :=
    Complex.exponentialType_polynomial_eval (lidstonePolyOne n)
  have hsum : Complex.exponentialType
      (fun z : ℂ ↦ 2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
        (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * z)) ≤ ENNReal.ofReal ((K : ℝ) * Real.pi) := by
    refine (Complex.exponentialType_const_mul_le _ _).trans ?_
    let F : ℕ → ℂ → ℂ := fun k z ↦
      (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
        Complex.sin ((k : ℂ) * Real.pi * z)
    have hF_cont : ∀ k ∈ Finset.Icc 1 K, Continuous (F k) := fun k _ ↦
      ((Complex.differentiable_sin.comp
        ((differentiable_const _).mul differentiable_id)).const_mul _).continuous
    refine (Complex.exponentialType_sum_le (Finset.Icc 1 K) hF_cont).trans ?_
    refine Finset.sup_le fun k hk ↦ ?_
    refine (Complex.exponentialType_const_mul_le _ _).trans ?_
    rw [Complex.exponentialType_sin_pi_mul_nat k]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) Real.pi_pos.le)
  have hc1 : Continuous (fun z : ℂ ↦ (lidstonePolyOne n).eval z) :=
    (lidstonePolyOne n).differentiable.continuous
  have hc2 : Continuous (fun z : ℂ ↦ 2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
      (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
        Complex.sin ((k : ℂ) * Real.pi * z)) :=
    ((Differentiable.fun_sum fun k _ ↦ (Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).const_mul _).const_mul _).continuous
  have hadd := Complex.exponentialType_add_le hc1 hc2
  have hfn : buckPoly K n =
      (fun z : ℂ ↦ (lidstonePolyOne n).eval z) +
        (fun z : ℂ ↦ 2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
          (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z)) := rfl
  rw [hfn]
  refine hadd.trans ?_
  rw [hpoly]
  exact max_le zero_le hsum

/-- Power-series expansion of $(\zeta^2 + k^2\pi^2)^{-1}$ on the sharp disc $|\zeta| < k\pi$
for $k \ge 1$:
$\frac{1}{\zeta^2 + k^2\pi^2} = \sum_{n=0}^{\infty} (-1)^n (k\pi)^{-2n-2} \zeta^{2n}$. -/
theorem hasSum_inv_sq_add_nat_pi_sq {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ}
    (hζ : ‖ζ‖ < (k : ℝ) * Real.pi) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 2)) * ζ ^ (2 * n))
      ((ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)⁻¹) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_w : ‖-(ζ / ((k : ℂ) * Real.pi)) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hlt : ‖ζ‖ / ((k : ℝ) * Real.pi) < 1 :=
      (div_lt_one (mul_pos hk_pos Real.pi_pos)).mpr hζ
    have hnn : 0 ≤ ‖ζ‖ / ((k : ℝ) * Real.pi) := by positivity
    nlinarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_w).mul_left (((k : ℂ) * Real.pi) ^ 2)⁻¹
  have hval : (((k : ℂ) * Real.pi) ^ 2)⁻¹ * (1 - -(ζ / ((k : ℂ) * Real.pi)) ^ 2)⁻¹ =
      (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)⁻¹ := by
    have hden1 : 1 - -(ζ / ((k : ℂ) * Real.pi)) ^ 2 ≠ 0 := by
      intro h0
      have h1 : -(ζ / ((k : ℂ) * Real.pi)) ^ 2 = 1 := by linear_combination -h0
      rw [h1, norm_one] at hnorm_w
      linarith
    have hden2 : ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 ≠ 0 := by
      intro h0
      apply hden1
      have hsq : ζ ^ 2 = -(((k : ℂ) * Real.pi) ^ 2) := eq_neg_of_add_eq_zero_left h0
      calc 1 - -(ζ / ((k : ℂ) * Real.pi)) ^ 2
          = 1 + ζ ^ 2 / ((k : ℂ) * Real.pi) ^ 2 := by ring
        _ = 1 + (-(((k : ℂ) * Real.pi) ^ 2)) / ((k : ℂ) * Real.pi) ^ 2 := by rw [hsq]
        _ = 0 := by field_simp [hk_ne, hpi_ne]; ring
    rw [← mul_inv, inv_inj]
    field_simp [hk_ne, hpi_ne]
    ring
  rw [hval] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [neg_pow, pow_mul, div_pow, ← pow_mul, mul_comm (2 : ℕ) n]
  have hzpow : ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 2)) =
      (((k : ℂ) * Real.pi) ^ 2)⁻¹ * (((k : ℂ) * Real.pi) ^ (2 * n))⁻¹ := by
    rw [show (-(2 * (n : ℤ) + 2)) = -((2 + 2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_add, mul_inv]
  rw [hzpow]
  ring

private lemma hasSum_buckKernelG_on_ball_pi (K : ℕ) (z : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ buckPoly K n z * ζ ^ (2 * n)) (buckKernelG K ζ z) := by
  have hs1 := hasSum_lidstoneGenSeriesOne hζ z
  have hs2 : HasSum
      (fun n : ℕ ↦ (2 * (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 K,
        (-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * z)) * ζ ^ (2 * n))
      (-buckPrincipalSum K ζ z) := by
    have hsum_k : HasSum
        (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 K,
          (-(2 * Real.pi * (-1 : ℂ) ^ (k + 1) * (k : ℂ) *
            Complex.sin ((k : ℂ) * Real.pi * z))) *
            ((-1 : ℂ) ^ n * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 2)) * ζ ^ (2 * n)))
        (∑ k ∈ Finset.Icc 1 K,
          (-(2 * Real.pi * (-1 : ℂ) ^ (k + 1) * (k : ℂ) *
            Complex.sin ((k : ℂ) * Real.pi * z))) *
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)⁻¹) := by
      refine hasSum_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hζk : ‖ζ‖ < (k : ℝ) * Real.pi :=
        lt_of_lt_of_le hζ (le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast hk1))
      exact (hasSum_inv_sq_add_nat_pi_sq hk1 hζk).mul_left _
    have hsum_val :
        (∑ k ∈ Finset.Icc 1 K,
          (-(2 * Real.pi * (-1 : ℂ) ^ (k + 1) * (k : ℂ) *
            Complex.sin ((k : ℂ) * Real.pi * z))) *
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)⁻¹) = -buckPrincipalSum K ζ z := by
      simp only [buckPrincipalSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_val] at hsum_k
    refine hsum_k.congr_fun fun n ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpi_ne : (k : ℂ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hzpow : ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 2)) =
        ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) * ((k : ℂ) * Real.pi)⁻¹ := by
      rw [show (-(2 * (n : ℤ) + 2)) = (-(2 * (n : ℤ) + 1)) + (-1 : ℤ) by ring,
        zpow_add₀ hkpi_ne, zpow_neg_one]
    rw [hzpow, pow_succ]
    calc (2 * (-1 : ℂ) ^ n * ((-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z))) * ζ ^ (2 * n)
        = (2 * (-1 : ℂ) ^ n * ((-1 : ℂ) ^ k * ((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z)) * ζ ^ (2 * n)) *
          (((k : ℂ) * Real.pi) * ((k : ℂ) * Real.pi)⁻¹) := by
          rw [mul_inv_cancel₀ hkpi_ne, mul_one]
      _ = (-(2 * (Real.pi : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ)) * (k : ℂ) *
            Complex.sin ((k : ℂ) * Real.pi * z))) *
          ((-1 : ℂ) ^ n * (((k : ℂ) * Real.pi) ^ (-(2 * (n : ℤ) + 1)) *
            ((k : ℂ) * Real.pi)⁻¹) * ζ ^ (2 * n)) := by ring
  have hadd := hs1.add hs2
  rw [← sub_eq_add_neg, ← buckKernelG_eq_on_ball_pi K z hζ] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  dsimp [buckPoly]
  ring

private theorem iteratedDeriv_buckKernelG_zero_odd (K : ℕ) (z : ℂ) (n : ℕ) :
    iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0 = 0 := by
  have hneg := iteratedDeriv_comp_neg (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0
  have hfun : (fun ζ ↦ buckKernelG K (-ζ) z) = (fun ζ ↦ buckKernelG K ζ z) :=
    funext fun ζ ↦ buckKernelG_neg_left K ζ z
  rw [hfun, neg_zero, smul_eq_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    at hneg
  have h2 : (2 : ℂ) * iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0 = 0 := by
    calc (2 : ℂ) * iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0
        = iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0 +
          iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0 := by ring
      _ = iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0 +
          (-iteratedDeriv (2 * n + 1) (fun ζ ↦ buckKernelG K ζ z) 0) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem iteratedDeriv_buckKernelG_zero_even (K : ℕ) (z : ℂ) (n : ℕ) :
    iteratedDeriv (2 * n) (fun ζ ↦ buckKernelG K ζ z) 0 =
      ((2 * n).factorial : ℂ) * buckPoly K n z := by
  have hR_pos : 0 < ((K : ℝ) + 1) * Real.pi := by positivity
  let a : ℕ → ℂ := fun m ↦ if Even m then buckPoly K (m / 2) z else 0
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun i j hij ↦ by dsimp at hij; omega
  have ha_hasSum : ∀ ζ ∈ Metric.ball (0 : ℂ) Real.pi,
      HasSum (fun m : ℕ ↦ a m * ζ ^ m) (buckKernelG K ζ z) := by
    intro ζ hζ
    have hnorm : ‖ζ‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hs := hasSum_buckKernelG_on_ball_pi K z hnorm
    have hzero : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ 2 * k) → a m * ζ ^ m = 0 := by
      intro m hm
      have hnot_ev : ¬ Even m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, by dsimp; omega⟩
      simp [a, hnot_ev]
    have hcomp : HasSum ((fun m : ℕ ↦ a m * ζ ^ m) ∘ (fun k : ℕ ↦ 2 * k))
        (buckKernelG K ζ z) := by
      refine hs.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply, a]
      split_ifs with hev
      · rw [Nat.mul_div_cancel_left k (by omega : 0 < 2)]
      · exact absurd ⟨k, by omega⟩ hev
    exact (hinj.hasSum_iff hzero).mp hcomp
  let rHalf : ℝ≥0 := ⟨Real.pi / 2, (half_pos Real.pi_pos).le⟩
  have hfps : HasFPowerSeriesOnBall (fun ζ ↦ buckKernelG K ζ z)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (rHalf : ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr (half_pos Real.pi_pos), ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) (r := rHalf) ?_
      have hpt := ha_hasSum ((Real.pi / 2 : ℝ) : ℂ) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (half_pos Real.pi_pos).le]
        linarith [Real.pi_pos])
      exact hpt.summable.norm.tendsto_atTop_zero.congr fun m ↦ by
        simp only [FormalMultilinearSeries.ofScalars_norm, rHalf, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (half_pos Real.pi_pos).le]
        rfl
    · intro y hy
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq] at hy
      have hy_lt : ‖y‖ < (rHalf : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos Real.pi_pos)).mp hy
      have hy_lt' : ‖y‖ < Real.pi / 2 := hy_lt
      have hy_ball : y ∈ Metric.ball (0 : ℂ) Real.pi := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [Real.pi_pos]
      simpa [FormalMultilinearSeries.ofScalars] using ha_hasSum y hy_ball
  have hcoeff := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((differentiableOn_buckKernelG K z).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))).hasFPowerSeriesAt
  have h2n := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p (2 * n) fun _ ↦ 1) hcoeff
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, mul_one, smul_eq_mul, a,
    even_two, Even.mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left n (by omega : 0 < 2)] at h2n
  have hfac_ne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h2n, mul_div_cancel₀ _ hfac_ne]

/-- **Taylor expansion of $G_K(\zeta, z)$ on $|\zeta| < (K + 1)\pi$ (lines 887–894)**:
$G_K(\zeta, z) = \sum_{n=0}^\infty g_{K, 2n}(z)\,\zeta^{2n}$ on $|\zeta| < (K + 1)\pi$. -/
theorem hasSum_buckKernelG (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi) :
    HasSum (fun n : ℕ ↦ buckPoly K n z * ζ ^ (2 * n)) (buckKernelG K ζ z) := by
  have htaylor := Complex.hasSum_taylorSeries_on_ball (differentiableOn_buckKernelG K z)
    (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
  have hterm : ∀ n : ℕ,
      (((2 * n).factorial : ℂ)⁻¹ • (ζ - 0) ^ (2 * n) •
        iteratedDeriv (2 * n) (fun w ↦ buckKernelG K w z) 0) =
      buckPoly K n z * ζ ^ (2 * n) := by
    intro n
    rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_buckKernelG_zero_even]
    have hfac_ne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((2 * n).factorial : ℂ)⁻¹ *
          (ζ ^ (2 * n) * (((2 * n).factorial : ℂ) * buckPoly K n z))
        = (((2 * n).factorial : ℂ)⁻¹ * ((2 * n).factorial : ℂ)) *
            (buckPoly K n z * ζ ^ (2 * n)) := by ring
      _ = buckPoly K n z * ζ ^ (2 * n) := by rw [inv_mul_cancel₀ hfac_ne, one_mul]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 2 * n) →
      ((m.factorial : ℂ)⁻¹ • (ζ - 0) ^ m •
        iteratedDeriv m (fun w ↦ buckKernelG K w z) 0) = 0 := by
    intro m hm
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact absurd ⟨n, by dsimp; omega⟩ hm
    · rw [iteratedDeriv_buckKernelG_zero_odd, smul_zero, smul_zero]
  have heven := (hinj.hasSum_iff hzero).mpr htaylor
  simpa only [Function.comp_def, hterm] using heven

private lemma exists_summable_majorant_buckKernelG (K : ℕ) (z : ℂ) {r : ℝ}
    (hr : r < ((K + 1 : ℕ) : ℝ) * Real.pi) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (n : ℕ) (ζ : ℂ), ζ ∈ Metric.closedBall (0 : ℂ) r →
        ‖buckPoly K n z * ζ ^ (2 * n)‖ ≤ u n := by
  let r₀ : ℝ := max r 0
  have hr₀_nonneg : 0 ≤ r₀ := le_max_right r 0
  have hr₀_lt : r₀ < ((K + 1 : ℕ) : ℝ) * Real.pi := max_lt hr (by positivity)
  obtain ⟨r', hr₀_lt_r', hr'_lt_pi⟩ := exists_between hr₀_lt
  have hr'_pos : 0 < r' := lt_of_le_of_lt hr₀_nonneg hr₀_lt_r'
  have hnorm_r' : ‖(r' : ℂ)‖ < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
    exact hr'_lt_pi
  have hsumm := (hasSum_buckKernelG K z hnorm_r').summable
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ‖buckPoly K n z * (r' : ℂ) ^ (2 * n)‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hsumm.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  refine ⟨fun n ↦ C * ((r₀ / r') ^ 2) ^ n, ?_, ?_⟩
  · apply Summable.mul_left
    apply summable_geometric_of_lt_one (sq_nonneg _)
    have hq_nonneg : 0 ≤ r₀ / r' := div_nonneg hr₀_nonneg hr'_pos.le
    have hq_lt : r₀ / r' < 1 := (div_lt_one hr'_pos).mpr hr₀_lt_r'
    nlinarith
  · intro n ζ hζ
    have hζ_le : ‖ζ‖ ≤ r₀ := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
      (le_max_left r 0)
    have hbound : ‖buckPoly K n z * (r' : ℂ) ^ (2 * n)‖ ≤ C := hC ⟨n, rfl⟩
    have hr'_pow_pos : 0 < r' ^ (2 * n) := pow_pos hr'_pos (2 * n)
    have hnorm_eq :
        ‖buckPoly K n z * (r' : ℂ) ^ (2 * n)‖ = ‖buckPoly K n z‖ * r' ^ (2 * n) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
    rw [norm_mul, norm_pow]
    have hpow_le : ‖ζ‖ ^ (2 * n) ≤ r₀ ^ (2 * n) := pow_le_pow_left₀ (norm_nonneg _) hζ_le _
    have hratio : r₀ ^ (2 * n) = r' ^ (2 * n) * ((r₀ / r') ^ 2) ^ n := by
      rw [← pow_mul, div_pow, mul_div_cancel₀ _ hr'_pow_pos.ne']
    calc ‖buckPoly K n z‖ * ‖ζ‖ ^ (2 * n)
        ≤ ‖buckPoly K n z‖ * r₀ ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = (‖buckPoly K n z‖ * r' ^ (2 * n)) * ((r₀ / r') ^ 2) ^ n := by
          rw [hratio, mul_assoc]
      _ ≤ C * ((r₀ / r') ^ 2) ^ n := by
          rw [← hnorm_eq]
          exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (sq_nonneg _) n)

/-- Absolute summability of $\sum_{n=0}^\infty g_{K, 2n}(z)\,\zeta^{2n}$ on
$|\zeta| < (K + 1)\pi$. -/
theorem summable_norm_buckKernelG (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi) :
    Summable (fun n : ℕ ↦ ‖buckPoly K n z * ζ ^ (2 * n)‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_buckKernelG K z hζ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hle n ζ ?_) hu
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Uniform convergence of $\sum_{n=0}^\infty g_{K, 2n}(z)\,\zeta^{2n}$ on every closed ball
$\overline{B}(0, r)$ with $r < (K + 1)\pi$, hence on every circle $|\zeta| = r < (K + 1)\pi$. -/
theorem hasSumUniformlyOn_buckKernelG (K : ℕ) (z : ℂ) {r : ℝ}
    (hr : r < ((K + 1 : ℕ) : ℝ) * Real.pi) :
    HasSumUniformlyOn (fun n : ℕ ↦ fun ζ : ℂ ↦ buckPoly K n z * ζ ^ (2 * n))
      (fun ζ : ℂ ↦ buckKernelG K ζ z) (Metric.closedBall 0 r) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_buckKernelG K z hr
  have htsum := HasSumUniformlyOn.of_norm_le_summable hu hle
  refine htsum.congr_right fun ζ hζ ↦ ?_
  have hnorm : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi :=
    lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ) hr
  exact (hasSum_buckKernelG K z hnorm).tsum_eq

/-! ### Kernel expansion `\eqref{Equation:expzetazAvecgt}` (lines 895–900) -/

/-- **Equation `\eqref{Equation:expzetazAvecgt}`**: for every $K \in \mathbb{N}$,
$z \in \mathbb{C}$, and $\zeta \in \mathbb{C} \setminus \pi i \mathbb{Z}$,
$e^{\zeta z} = G_K(\zeta, 1 - z) + e^\zeta G_K(\zeta, z) +
2\pi \sum_{k=1}^K \frac{k\sin(k\pi z)}{\zeta^2 + k^2\pi^2}
\bigl(1 + (-1)^{k+1} e^\zeta\bigr)$. -/
theorem cexp_mul_eq_buckKernelG (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ∀ m : ℤ, ζ ≠ (m : ℂ) * Real.pi * Complex.I) :
    Complex.exp (ζ * z) =
      buckKernelG K ζ (1 - z) + Complex.exp ζ * buckKernelG K ζ z +
        2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
          ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) *
            (1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) := by
  have hsinh_ne : Complex.sinh ζ ≠ 0 := by
    intro h0
    rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨m, hm⟩
    exact hζ m hm
  rw [cexp_mul_eq_sinh_div_add hsinh_ne z,
    sinh_div_sinh_eq_buckPrincipalSum_add K (1 - z) hζ,
    sinh_div_sinh_eq_buckPrincipalSum_add K z hζ]
  have hsum_eq :
      buckPrincipalSum K ζ (1 - z) + Complex.exp ζ * buckPrincipalSum K ζ z =
        2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
          ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) *
            (1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) := by
    dsimp [buckPrincipalSum]
    rw [mul_left_comm (Complex.exp ζ), ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin : Complex.sin ((k : ℂ) * Real.pi * (1 - z)) =
        (-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z) := by
      have harg : (k : ℂ) * Real.pi * (1 - z) =
          (k : ℂ) * Real.pi - (k : ℂ) * Real.pi * z := by ring
      rw [harg, Complex.sin_sub]
      have hsin_kpi : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
        have h1 : ((k : ℂ) * Real.pi) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
      have hcos_kpi : Complex.cos ((k : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
        have h1 : ((k : ℂ) * Real.pi) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ← Complex.ofReal_cos, Real.cos_nat_mul_pi, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_one]
      rw [hsin_kpi, hcos_kpi, pow_succ]
      ring
    rw [hsin]
    have hm1_sq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (k + 1) * (k : ℂ) *
            ((-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z)) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) +
          Complex.exp ζ *
            ((-1 : ℂ) ^ (k + 1) * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
              (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2))
        = (((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) +
            (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) *
            ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
              (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) := by ring
      _ = ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) *
            (1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) := by rw [hm1_sq]; ring
  linear_combination hsum_eq

/-- The entire removable-singularity trigonometric kernel extending
$\zeta \mapsto \frac{1 + (-1)^{k+1} e^{\zeta}}{\zeta^2 + k^2\pi^2}$ across the removable
singularities $\zeta = \pm k\pi i$. -/
noncomputable def buckTrigKernel (k : ℕ) (ζ : ℂ) : ℂ :=
  dslope (dslope (fun w : ℂ ↦ 1 + (-1 : ℂ) ^ (k + 1) * Complex.exp w) (polePoint k))
    (polePoint (-(k : ℤ))) ζ

/-- Unfolding lemma for `buckTrigKernel`. -/
theorem buckTrigKernel_def (k : ℕ) (ζ : ℂ) :
    buckTrigKernel k ζ =
      dslope (dslope (fun w : ℂ ↦ 1 + (-1 : ℂ) ^ (k + 1) * Complex.exp w) (polePoint k))
        (polePoint (-(k : ℤ))) ζ := by
  rfl

/-- Entireness of $\zeta \mapsto \mathrm{buckTrigKernel}_k(\zeta)$. -/
theorem differentiable_buckTrigKernel (k : ℕ) : Differentiable ℂ (buckTrigKernel k) := by
  let f : ℂ → ℂ := fun w ↦ 1 + (-1 : ℂ) ^ (k + 1) * Complex.exp w
  have hf : Differentiable ℂ f :=
    (differentiable_const _).add (Complex.differentiable_exp.const_mul _)
  have hf1 : Differentiable ℂ (dslope f (polePoint k)) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf1.differentiableOn

private lemma exp_polePoint (m : ℤ) : Complex.exp (polePoint m) = (-1 : ℂ) ^ m := by
  dsimp [polePoint]
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Explicit rational formula for `buckTrigKernel` away from $\zeta = \pm k\pi i$ ($k \ge 1$). -/
theorem buckTrigKernel_eq_div {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ}
    (h1 : ζ ≠ polePoint k) (h2 : ζ ≠ polePoint (-(k : ℤ))) :
    buckTrigKernel k ζ =
      (1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) / (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) := by
  let f : ℂ → ℂ := fun w ↦ 1 + (-1 : ℂ) ^ (k + 1) * Complex.exp w
  have hf_pos : f (polePoint k) = 0 := by
    dsimp [f]
    rw [exp_polePoint, zpow_natCast, pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
    ring
  have hf_neg : f (polePoint (-(k : ℤ))) = 0 := by
    dsimp [f]
    rw [exp_polePoint, ← zpow_natCast (-1 : ℂ) (k + 1),
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hexp : ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 := by omega
    rw [hexp, zpow_one]
    ring
  have hpne : polePoint (-(k : ℤ)) ≠ polePoint k := fun h ↦ by
    have hinj := polePoint_injective h
    omega
  have hd1_neg : dslope f (polePoint k) (polePoint (-(k : ℤ))) = 0 := by
    rw [dslope_of_ne f hpne, slope_def_field, hf_neg, hf_pos, sub_self, zero_div]
  have hprod : (ζ - polePoint k) * (ζ - polePoint (-(k : ℤ))) =
      ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 := by
    dsimp [polePoint]
    rw [Int.cast_neg, Int.cast_natCast]
    calc (ζ - (k : ℂ) * Real.pi * Complex.I) * (ζ - -(k : ℂ) * Real.pi * Complex.I)
        = ζ ^ 2 - ((k : ℂ) * Real.pi) ^ 2 * Complex.I ^ 2 := by ring
      _ = ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2 := by rw [Complex.I_sq]; ring
  dsimp only [buckTrigKernel]
  rw [dslope_of_ne _ h2, slope_def_field, hd1_neg, sub_zero,
    dslope_of_ne f h1, slope_def_field, hf_pos, sub_zero, div_div, hprod]

/-- Full-disc expansion of $e^{\zeta z}$ on $|\zeta| < (K + 1)\pi$ in terms of $G_K$ and the
entire trigonometric kernels `buckTrigKernel`. -/
theorem cexp_mul_eq_buckKernelG_on_ball (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi) :
    Complex.exp (ζ * z) =
      buckKernelG K ζ (1 - z) + Complex.exp ζ * buckKernelG K ζ z +
        2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
          (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ := by
  let f₁ : ℂ → ℂ := fun w ↦ Complex.exp (w * z)
  let f₂ : ℂ → ℂ := fun w ↦
    buckKernelG K w (1 - z) + Complex.exp w * buckKernelG K w z +
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
        (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k w
  have hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 ((K + 1) * Real.pi)) :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const z)).differentiableOn
  have hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 ((K + 1) * Real.pi)) := by
    refine ((differentiableOn_buckKernelG K (1 - z)).add
      (Complex.differentiable_exp.differentiableOn.mul (differentiableOn_buckKernelG K z))).add ?_
    refine (DifferentiableOn.fun_sum fun k _ ↦ ?_).const_mul _
    exact ((differentiable_buckTrigKernel k).const_mul _).differentiableOn
  have heq_ne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ((K + 1 : ℕ) : ℝ) * Real.pi →
      (∀ j ∈ nonzeroPoleSet K, w ≠ polePoint j) → f₁ w = f₂ w := by
    intro w hw0 hw_ball hnot
    have hnot_all := not_pole_all_of_lt_succ_pi hw0 hw_ball hnot
    dsimp only [f₁, f₂]
    rw [cexp_mul_eq_buckKernelG K z hnot_all]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [buckTrigKernel_eq_div (Finset.mem_Icc.mp hk).1 (hnot_all k) (hnot_all (-(k : ℤ)))]
    ring
  refine eq_on_ball_of_eq_off_nonzeroPoleSet K hf₁ hf₂ (fun w hw_ball hnot ↦ ?_) hζ
  by_cases hw0 : w = 0
  · subst hw0
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (((K : ℝ) + 1) * Real.pi) :=
      Metric.mem_ball_self (by positivity)
    have hc1 : ContinuousAt f₁ 0 :=
      hf₁.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hc2 : ContinuousAt f₂ 0 :=
      hf₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hev : f₁ =ᶠ[𝓝[≠] (0 : ℂ)] f₂ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self Real.pi_pos))]
        with u hu1 hu2
      have hu_lt : ‖u‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hu2
      have hu_ball : ‖u‖ < ((K + 1 : ℕ) : ℝ) * Real.pi :=
        lt_of_lt_of_le hu_lt
          (le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast Nat.succ_pos K))
      refine heq_ne u hu1 hu_ball fun j hj heq_j ↦ ?_
      subst heq_j
      have hge1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (Finset.ne_of_mem_erase hj)
      rw [norm_polePoint] at hu_lt
      nlinarith [Real.pi_pos]
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · exact heq_ne w hw0 hw_ball hnot

/-! ### Companion kernel `H_K(ζ, z)` (`\eqref{Equation:HK}`, lines 970–981) -/

/-- The companion holomorphic kernel $H_K(\zeta, z) = \cosh(\zeta z) - G_K(\zeta, 1 - z)$ of
`\eqref{Equation:HK}` (lines 970–981). -/
noncomputable def buckKernelH (K : ℕ) (ζ z : ℂ) : ℂ :=
  Complex.cosh (ζ * z) - buckKernelG K ζ (1 - z)

theorem buckKernelH_def (K : ℕ) (ζ z : ℂ) :
    buckKernelH K ζ z = Complex.cosh (ζ * z) - buckKernelG K ζ (1 - z) := by
  rfl

theorem differentiableOn_buckKernelH (K : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (fun ζ ↦ buckKernelH K ζ z) (Metric.ball 0 ((K + 1) * Real.pi)) :=
  (Complex.differentiable_cosh.comp (differentiable_id.mul_const z)).differentiableOn.sub
    (differentiableOn_buckKernelG K (1 - z))

theorem buckKernelH_neg_left (K : ℕ) (ζ z : ℂ) :
    buckKernelH K (-ζ) z = buckKernelH K ζ z := by
  simp only [buckKernelH, neg_mul, Complex.cosh_neg, buckKernelG_neg_left]

private lemma buckPrincipalSum_one_sub_neg (K : ℕ) (ζ z : ℂ) :
    buckPrincipalSum K ζ (1 - -z) = -buckPrincipalSum K ζ (1 - z) := by
  dsimp [buckPrincipalSum]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsin_eq : Complex.sin ((k : ℂ) * Real.pi * (1 - -z)) =
      -Complex.sin ((k : ℂ) * Real.pi * (1 - z)) := by
    have h1 : (k : ℂ) * Real.pi * (1 - -z) =
        (k : ℂ) * Real.pi + (k : ℂ) * Real.pi * z := by ring
    have h2 : (k : ℂ) * Real.pi * (1 - z) =
        (k : ℂ) * Real.pi - (k : ℂ) * Real.pi * z := by ring
    rw [h1, h2, Complex.sin_add, Complex.sin_sub]
    have hsin_kpi : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
      have h' : ((k : ℂ) * Real.pi) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h', ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    rw [hsin_kpi]
    ring
  rw [hsin_eq]
  ring

theorem buckKernelH_neg_right (K : ℕ) {ζ : ℂ}
    (hζ : ‖ζ‖ < ((K + 1 : ℕ) : ℝ) * Real.pi) (z : ℂ) :
    buckKernelH K ζ (-z) = -buckKernelH K ζ z := by
  refine eq_on_ball_of_eq_off_nonzeroPoleSet K
    (differentiableOn_buckKernelH K (-z))
    (differentiableOn_buckKernelH K z).neg (fun w hw hnot ↦ ?_) hζ
  dsimp only [Pi.neg_apply]
  by_cases hw0 : w = 0
  · subst hw0
    dsimp [buckKernelH]
    rw [buckKernelG_eq_on_ball_pi K (1 - -z) (by simpa using Real.pi_pos),
      buckKernelG_eq_on_ball_pi K (1 - z) (by simpa using Real.pi_pos),
      buckPrincipalSum_one_sub_neg]
    simp only [zero_mul, Complex.cosh_zero, lidstoneKernelOne_zero]
    ring
  · have hsinh : Complex.sinh w ≠ 0 := by
      intro h0
      rcases (sinh_eq_zero_iff w).mp h0 with ⟨m, rfl⟩
      by_cases hm0 : m = 0
      · exact hw0 (by simp [hm0])
      · have hnorm : ‖(m : ℂ) * Real.pi * Complex.I‖ = |(m : ℝ)| * Real.pi :=
          norm_polePoint m
        rw [hnorm] at hw
        have hlt : |(m : ℝ)| < (K : ℝ) + 1 := by
          have h1 : |(m : ℝ)| * Real.pi < ((K : ℝ) + 1) * Real.pi := by push_cast at hw; linarith
          exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp h1
        have hm_le : |m| ≤ (K : ℤ) := by
          have : |m| < (K : ℤ) + 1 := by exact_mod_cast hlt
          omega
        apply hnot m
        · exact Finset.mem_erase.mpr ⟨hm0, Finset.mem_Icc.mpr (abs_le.mp hm_le)⟩
        · rfl
    dsimp [buckKernelH]
    rw [buckKernelG_of_not_pole K (1 - -z) hnot, buckKernelG_of_not_pole K (1 - z) hnot,
      lidstoneKernelOne_of_ne_zero hw0, lidstoneKernelOne_of_ne_zero hw0,
      sinh_mul_one_sub_div_sinh_eq hsinh (-z), sinh_mul_one_sub_div_sinh_eq hsinh z,
      mul_neg, Complex.cosh_neg, Complex.sinh_neg, buckPrincipalSum_one_sub_neg]
    ring

/-- **Equation `\eqref{Equation:HK}`**: for every $K \in \mathbb{N}$, $z \in \mathbb{C}$, and
$\zeta \in \mathbb{C} \setminus \pi i \mathbb{Z}$,
$\sinh(\zeta z)\coth(\zeta) = -2\pi \sum_{k=1}^K \frac{k\sin(k\pi z)}{\zeta^2 + k^2\pi^2}
+ H_K(\zeta, z)$. -/
theorem sinh_mul_coth_eq_add_buckKernelH (K : ℕ) (z : ℂ) {ζ : ℂ}
    (hζ : ∀ m : ℤ, ζ ≠ (m : ℂ) * Real.pi * Complex.I) :
    Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ) =
      -2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
        (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
          (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) +
      buckKernelH K ζ z := by
  have hsinh_ne : Complex.sinh ζ ≠ 0 := by
    intro h0
    rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨m, hm⟩
    exact hζ m hm
  have h1 := sinh_mul_one_sub_div_sinh_eq hsinh_ne z
  rw [sinh_div_sinh_eq_buckPrincipalSum_add K (1 - z) hζ] at h1
  dsimp [buckKernelH]
  have hps : buckPrincipalSum K ζ (1 - z) =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
        (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
          (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) := by
    dsimp [buckPrincipalSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin : Complex.sin ((k : ℂ) * Real.pi * (1 - z)) =
        (-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z) := by
      have harg : (k : ℂ) * Real.pi * (1 - z) =
          (k : ℂ) * Real.pi - (k : ℂ) * Real.pi * z := by ring
      rw [harg, Complex.sin_sub]
      have hsin_kpi : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
        have h' : ((k : ℂ) * Real.pi) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h', ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
      have hcos_kpi : Complex.cos ((k : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
        have h' : ((k : ℂ) * Real.pi) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h', ← Complex.ofReal_cos, Real.cos_nat_mul_pi, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_one]
      rw [hsin_kpi, hcos_kpi, pow_succ]
      ring
    rw [hsin]
    have hm1_sq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (k + 1) * (k : ℂ) *
            ((-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z)) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)
        = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) *
            ((k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
              (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) := by ring
      _ = (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2) := by rw [hm1_sq, one_mul]
  linear_combination h1 - hps

/-! ### Joint holomorphy of $H_K(\zeta, z)$ -/

/-- Entireness of $z \mapsto H_K(\zeta, z)$ for every fixed $\zeta \in \mathbb{C}$. -/
theorem differentiable_buckKernelH_right (K : ℕ) (ζ : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ buckKernelH K ζ z) :=
  (Complex.differentiable_cosh.comp ((differentiable_const ζ).mul differentiable_id)).sub
    ((differentiable_buckKernelG_right K ζ).comp ((differentiable_const 1).sub differentiable_id))

/-- Joint holomorphy of $(\zeta, z) \mapsto H_K(\zeta, z)$ on
$\{(\zeta, z) \in \mathbb{C}^2 \mid |\zeta| < (K + 1)\pi\}$. -/
theorem differentiableOn_buckKernelH_prod (K : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ buckKernelH K p.1 p.2)
      (Metric.ball (0 : ℂ) (((K + 1 : ℕ) : ℝ) * Real.pi) ×ˢ Set.univ) :=
  (Complex.differentiable_cosh.fun_comp
    (differentiable_fst.fun_mul differentiable_snd)).differentiableOn.sub
    ((differentiableOn_buckKernelG_prod K).comp
      (differentiable_fst.prodMk ((differentiable_const 1).sub differentiable_snd)).differentiableOn
      fun _ hp ↦ ⟨hp.1, trivial⟩)

end Papers.arxiv_2303_04514.Lidstone
