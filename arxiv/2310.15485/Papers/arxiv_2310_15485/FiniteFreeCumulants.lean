module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio Arizmendi, Daniel Perales, "A
   Berry-Essen Type Theorem for Finite Free Convolution", arXiv:2310.15485,
   https://arxiv.org/abs/2310.15485, DOI: https://doi.org/10.1007/978-3-030-57513-7_3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.Cumulants
public import PaperLib.Probability.FiniteFreeProbability.HermiteRoots
public import PaperLib.Probability.FiniteFreeProbability.RealRoots
public import PaperLib.Probability.FiniteFreeProbability.RootDistribution

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Free Convolution Preliminaries, Standardized Polynomials, and Cumulant Bounds

This module formalizes Section 2 and Lemmas 3.1--3.2 of Octavio Arizmendi and Daniel Perales,
*A Berry-Esseen Type Theorem for Finite Free Convolution* (`arXiv:2310.15485`):

1. **Rescaled Hermite target and standardized convolutions** (`rescaledHermitePoly`,
   `standardizedConvolution`): monicity, degree, real-rootedness, root moments, and finite free
   cumulants $\kappa_1 = 0$, $\kappa_2 = 1$, $\kappa_s = 0$ ($3 \le s \le d$) for
   $h_d = D_{1/\sqrt{d}} H_d$ and $\kappa_s(q_n) = n^{1 - s/2} \kappa_s(p)$ for
   $q_n = D_{1/\sqrt{n}}(p^{\boxplus_d n})$.
2. **Section 2 finite free probability correspondences**: Lehner-type cumulant characterization
   (polynomiality in moments, homogeneity, additivity), coefficient--cumulant formula,
   moment--cumulant inversion formulas, and low-order formulas for $\kappa_1, \kappa_2, \kappa_3$
   and $m_1, m_2, m_3$.
3. **Standardized support and uniform cumulant bounds**: every real root $\lambda_i$ of a monic
   real-rooted degree-$d$ polynomial $p$ with $\kappa_1(p) = 0$ and $\kappa_2(p) = 1$ satisfies
   $|\lambda_i| < \sqrt{d - 1}$, $|m_k(p)| \le (\sqrt{d - 1})^k$, and
   $\max_{2 \le s \le d} |\kappa_s(p)| < c_d$ for an explicit positive constant
   `uniformCumulantBound d` depending only on $d$.

## Main declarations

* `Papers.arxiv_2310_15485.rescaledHermitePoly`: $h_d = D_{1/\sqrt{d}} H_d \in \mathbb{R}[X]$.
* `Papers.arxiv_2310_15485.standardizedConvolution`:
  $q_n = D_{1/\sqrt{n}}(p^{\boxplus_d n}) \in \mathbb{R}[X]$.
* `Papers.arxiv_2310_15485.abs_root_lt_sqrt_sub_one`: support bound $|\lambda_i| < \sqrt{d - 1}$
  for standardized real-rooted polynomials.
* `Papers.arxiv_2310_15485.uniformCumulantBound` and
  `Papers.arxiv_2310_15485.abs_finiteFreeCumulant_lt_uniformCumulantBound`: uniform cumulant
  bound $\max_{2 \le s \le d} |\kappa_s(p)| < c_d$.

## Source correspondence

In `Berry_Esseen_Finite_Freeness.tex` (`arXiv:2310.15485`):

* Section 2.1 (`\label{defcumfin}`, L100--136): `truncatedRTransform_coeff_eq_finiteFreeCumulant`,
  `finiteFreeCumulant_moment_polynomial_leading`, `finiteFreeCumulant_homogeneity`,
  `finiteFreeCumulant_additivity`.
* Section 2.2 (`\label{aaacum}`, L138--198):
  `signedCoeff_finpartition_cumulant`, `moment_cumulant_inversion_formulas`,
  `lowOrder_cumulants_and_moments`.
* Section 2.3 (`\label{sec:Levy}`, L201--208): `Polynomial.rootDistribution`,
  `Polynomial.polyLevyDist`.
* Section 3, Lemma 3.1 (L213--218): `abs_root_lt_sqrt_sub_one`,
  `abs_rootMoment_le_sqrt_sub_one_pow`.
* Section 3, Lemma 3.2 (L220--226): `uniformCumulantBound`, `uniformCumulantBound_pos`,
  `abs_finiteFreeCumulant_lt_uniformCumulantBound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 1.1 ($m_2 = 1$ vs.
$\kappa_2 = 1$) and Proposition 3.5 ($\alpha < 3\sqrt{n}$).
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_15485

/-! ### 1. Rescaled Hermite target polynomial `h_d = D_{1/√d}(H_d)` -/

private lemma splits_of_monic_roots_card_eq {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) : p.Splits := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hd.symm)]
  induction p.roots using Multiset.induction_on with
  | empty => simp [Splits.one]
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact Splits.mul (Splits.X_sub_C a) ih

private lemma card_roots_dilate_eq {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (a : ℝ) : (dilate d a p).roots.card = d := by
  rw [roots_dilate hp hd hcard a, Multiset.card_map, hcard]

private lemma splits_dilate_of_monic {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (a : ℝ) : (dilate d a p).Splits :=
  splits_of_monic_roots_card_eq (dilate_monic hp hd a) (natDegree_dilate hp hd a)
    (card_roots_dilate_eq hp hd hcard a)

/-- The rescaled probabilists' Hermite polynomial `h_d = D_{1/√d}(H_d)` in `ℝ[X]`, serving as the
finite free central limit attractor at degree `d`. -/
def rescaledHermitePoly (d : ℕ) : ℝ[X] :=
  dilate d (1 / Real.sqrt (d : ℝ)) (hermiteReal d)

/-- Definitional unfolding of `rescaledHermitePoly`. -/
theorem rescaledHermitePoly_def (d : ℕ) :
    rescaledHermitePoly d = dilate d (1 / Real.sqrt (d : ℝ)) (hermiteReal d) := rfl

/-- `rescaledHermitePoly d` is monic for every `d : ℕ`. -/
theorem monic_rescaledHermitePoly (d : ℕ) : (rescaledHermitePoly d).Monic :=
  dilate_monic (hermiteReal_monic d) (natDegree_hermiteReal d) _

/-- `rescaledHermitePoly d` has degree `d`. -/
theorem natDegree_rescaledHermitePoly (d : ℕ) : (rescaledHermitePoly d).natDegree = d :=
  natDegree_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) _

/-- `rescaledHermitePoly d` has `d` real roots counted with multiplicity. -/
theorem card_roots_rescaledHermitePoly (d : ℕ) : (rescaledHermitePoly d).roots.card = d :=
  card_roots_dilate_eq (hermiteReal_monic d) (natDegree_hermiteReal d) (card_roots_hermiteReal d) _

/-- `rescaledHermitePoly d` splits completely over `ℝ`. -/
theorem splits_rescaledHermitePoly (d : ℕ) : (rescaledHermitePoly d).Splits :=
  splits_dilate_of_monic (hermiteReal_monic d) (natDegree_hermiteReal d)
    (card_roots_hermiteReal d) _

/-- The roots of `rescaledHermitePoly d` are strictly increasing (`hermiteRoot d i / √d`) and
enumerate `(rescaledHermitePoly d).roots`. -/
theorem roots_rescaledHermitePoly (d : ℕ) :
    (Finset.univ : Finset (Fin d)).val.map
        (fun i : Fin d ↦ hermiteRoot d i / Real.sqrt (d : ℝ)) =
      (rescaledHermitePoly d).roots := by
  rw [rescaledHermitePoly_def,
    roots_dilate (hermiteReal_monic d) (natDegree_hermiteReal d) (card_roots_hermiteReal d),
    roots_hermiteReal, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp [div_eq_mul_inv, mul_comm]

/-- The roots of `rescaledHermitePoly d` are pairwise distinct (`Nodup`). -/
theorem nodup_roots_rescaledHermitePoly (d : ℕ) : (rescaledHermitePoly d).roots.Nodup := by
  rw [← roots_rescaledHermitePoly d]
  refine Multiset.Nodup.map (fun i j hij ↦ ?_) Finset.univ.nodup
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Fin.elim0 i
  · have hsqrt : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    exact (strictMono_hermiteRoot d).injective ((div_left_inj₀ hsqrt.ne').mp hij)

/-- First finite free cumulant of `rescaledHermitePoly d` is `0` (`1 ≤ d`). -/
theorem finiteFreeCumulant_rescaledHermitePoly_one {d : ℕ} (hd1 : 1 ≤ d) :
    finiteFreeCumulant d (rescaledHermitePoly d) 1 = 0 :=
  finiteFreeCumulant_dilate_hermiteReal_one hd1

/-- Second finite free cumulant of `rescaledHermitePoly d` is `1` (`2 ≤ d`). -/
theorem finiteFreeCumulant_rescaledHermitePoly_two {d : ℕ} (hd2 : 2 ≤ d) :
    finiteFreeCumulant d (rescaledHermitePoly d) 2 = 1 :=
  finiteFreeCumulant_dilate_hermiteReal_two hd2

/-- Higher finite free cumulants of `rescaledHermitePoly d` vanish for `3 ≤ k ≤ d`. -/
theorem finiteFreeCumulant_rescaledHermitePoly_of_three_le {d k : ℕ} (hk3 : 3 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (rescaledHermitePoly d) k = 0 :=
  finiteFreeCumulant_dilate_hermiteReal_of_three_le hk3 hkd

/-- First three root moments of `rescaledHermitePoly d` (`2 ≤ d`): `m_1 = 0`, `m_2 = (d - 1) / d`,
and `m_3 = 0`. -/
theorem rootMoments_rescaledHermitePoly {d : ℕ} (hd2 : 2 ≤ d) :
    (rescaledHermitePoly d).rootMoment 1 = 0 ∧
      (rescaledHermitePoly d).rootMoment 2 = ((d : ℝ) - 1) / (d : ℝ) ∧
      (rescaledHermitePoly d).rootMoment 3 = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hm := monic_rescaledHermitePoly d
  have hdeg := natDegree_rescaledHermitePoly d
  have hcard := card_roots_rescaledHermitePoly d
  have hk1 := finiteFreeCumulant_rescaledHermitePoly_one hd1
  have hk2 := finiteFreeCumulant_rescaledHermitePoly_two hd2
  refine ⟨?_, ?_, ?_⟩
  · rw [rootMoment_one_eq_finiteFreeCumulant hd1 hm hdeg hcard, hk1]
  · rw [rootMoment_two_eq_finiteFreeCumulant hd1 hm hdeg hcard, hk1, hk2]; ring
  · rcases lt_or_ge d 3 with hdlt | hd3
    · interval_cases d
      rw [rootMoment_three_eq_finiteFreeCumulant hd1 hm hdeg hcard, hk1, hk2]; norm_num
    · have hk3 := finiteFreeCumulant_rescaledHermitePoly_of_three_le le_rfl hd3
      rw [rootMoment_three_eq_finiteFreeCumulant hd1 hm hdeg hcard, hk1, hk2, hk3]; ring

/-! ### 2. Standardized `n`-fold finite free convolution `q_n = D_{1/√n}(p^{⊞_d n})` -/

/-- The standardized `n`-fold finite free additive convolution
`q_n = D_{1/√n}(p^{⊞_d n})` in `ℝ[X]`. -/
def standardizedConvolution (d : ℕ) (p : ℝ[X]) (n : ℕ) : ℝ[X] :=
  dilate d (1 / Real.sqrt (n : ℝ)) (finiteFreeAddConvPow d p n)

/-- Definitional unfolding of `standardizedConvolution`. -/
theorem standardizedConvolution_def (d : ℕ) (p : ℝ[X]) (n : ℕ) :
    standardizedConvolution d p n =
      dilate d (1 / Real.sqrt (n : ℝ)) (finiteFreeAddConvPow d p n) := rfl

/-- `standardizedConvolution d p n` is monic whenever `p` is monic of degree `d`. -/
theorem monic_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (n : ℕ) : (standardizedConvolution d p n).Monic :=
  dilate_monic (finiteFreeAddConvPow_monic hp hd n) (natDegree_finiteFreeAddConvPow hp hd n) _

/-- `standardizedConvolution d p n` has degree `d` whenever `p` is monic of degree `d`. -/
theorem natDegree_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (n : ℕ) : (standardizedConvolution d p n).natDegree = d :=
  natDegree_dilate (finiteFreeAddConvPow_monic hp hd n) (natDegree_finiteFreeAddConvPow hp hd n) _

/-- `standardizedConvolution d p n` has `d` real roots counted with multiplicity whenever `p` is
monic real-rooted of degree `d`. -/
theorem card_roots_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (n : ℕ) : (standardizedConvolution d p n).roots.card = d :=
  card_roots_dilate_eq (finiteFreeAddConvPow_monic hp hd n)
    (natDegree_finiteFreeAddConvPow hp hd n)
    (PaperLib.Polynomial.card_roots_finiteFreeAddConvPow hp hd
      (splits_of_monic_roots_card_eq hp hd hcard) n) _

/-- `standardizedConvolution d p n` splits completely over `ℝ` whenever `p` is monic real-rooted
of degree `d`. -/
theorem splits_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (n : ℕ) : (standardizedConvolution d p n).Splits :=
  splits_dilate_of_monic (finiteFreeAddConvPow_monic hp hd n)
    (natDegree_finiteFreeAddConvPow hp hd n)
    (PaperLib.Polynomial.card_roots_finiteFreeAddConvPow hp hd
      (splits_of_monic_roots_card_eq hp hd hcard) n) _

/-- Scaling law for finite free cumulants of `standardizedConvolution d p n`: for `1 ≤ s ≤ d`,
`κ_s(q_n) = (1 / √n) ^ s * (n * κ_s(p))`. -/
theorem finiteFreeCumulant_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (n : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    finiteFreeCumulant d (standardizedConvolution d p n) s =
      (1 / Real.sqrt (n : ℝ)) ^ s * ((n : ℝ) * finiteFreeCumulant d p s) := by
  rw [standardizedConvolution_def,
    finiteFreeCumulant_dilate (finiteFreeAddConvPow_monic hp hd n)
      (natDegree_finiteFreeAddConvPow hp hd n),
    finiteFreeCumulant_finiteFreeAddConvPow hp hd n hs1 hsd]

/-- When `1 ≤ n` and `1 ≤ s ≤ d`, `|κ_s(q_n)| = (n : ℝ) ^ (1 - (s : ℝ) / 2) * |κ_s(p)|`. -/
theorem abs_finiteFreeCumulant_standardizedConvolution {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) {n : ℕ} (hn : 1 ≤ n) {s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    |finiteFreeCumulant d (standardizedConvolution d p n) s| =
      (n : ℝ) ^ (1 - (s : ℝ) / 2) * |finiteFreeCumulant d p s| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [finiteFreeCumulant_standardizedConvolution hp hd n hs1 hsd, abs_mul, abs_mul, abs_pow,
    abs_of_pos (div_pos zero_lt_one hsqrt_pos), abs_of_pos hn_pos, ← mul_assoc]
  congr 1
  have hsqrt_rpow : (1 / Real.sqrt (n : ℝ)) ^ s = (n : ℝ) ^ (-((s : ℝ) / 2)) := by
    rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_neg hn_pos.le]
    congr 1; ring
  rw [hsqrt_rpow, mul_comm]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- When `κ_1(p) = 0` and `κ_2(p) = 1` (`2 ≤ d`, `1 ≤ n`), `q_n = standardizedConvolution d p n`
also satisfies `κ_1(q_n) = 0` and `κ_2(q_n) = 1`. -/
theorem finiteFreeCumulant_standardizedConvolution_one_two {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (hk1 : finiteFreeCumulant d p 1 = 0)
    (hk2 : finiteFreeCumulant d p 2 = 1) {n : ℕ} (hn : 1 ≤ n) :
    finiteFreeCumulant d (standardizedConvolution d p n) 1 = 0 ∧
      finiteFreeCumulant d (standardizedConvolution d p n) 2 = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rw [finiteFreeCumulant_standardizedConvolution hp hd n le_rfl (by omega), hk1, mul_zero,
      mul_zero]
  · rw [finiteFreeCumulant_standardizedConvolution hp hd n (by omega) hd2, hk2, mul_one,
      div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
    field_simp [hn_ne]

/-! ### 3. Section 2 finite free probability correspondences -/

/-- **Definition 2.1**: the `j`-th coefficient (`0 ≤ j < d`) of the truncated
finite $R$-transform $\widetilde{\mathcal{R}}_p^d(s)$ equals the `(j + 1)`-st finite free
cumulant $\kappa_{j+1}(p)$. -/
theorem truncatedRTransform_coeff_eq_finiteFreeCumulant {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (p : K[X]) {j : ℕ} (hj : j < d) :
    (finiteFreeRTransform d p).coeff j = finiteFreeCumulant d p (j + 1) := by
  rw [coeff_finiteFreeRTransform, ite_eq_left hj]

/-- **Section 2.1, Property (1) (Lehner polynomiality)**: for `1 ≤ n ≤ d`, $\kappa_n(p)$ is a
polynomial in $m_1(p), \dots, m_{n-1}(p)$ plus $\frac{d^n}{(d)_n} m_n(p)$. -/
theorem finiteFreeCumulant_moment_polynomial_leading {d n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    ∃ Q : MvPolynomial (Fin (n - 1)) ℝ,
      ∀ p : ℝ[X], p.Monic → p.natDegree = d → p.roots.card = d →
        finiteFreeCumulant d p n =
          ((d : ℝ) ^ n / (d.descFactorial n : ℝ)) * p.rootMoment n +
            MvPolynomial.eval (fun i : Fin (n - 1) ↦ p.rootMoment (i.1 + 1)) Q :=
  exists_mvPolynomial_finiteFreeCumulant_eq_leading_add hn1 hnd

/-- **Section 2.1, Property (2) (Homogeneity)**: $\kappa_n(D_\lambda p) = \lambda^n \kappa_n(p)$. -/
theorem finiteFreeCumulant_homogeneity {K : Type*} [Field K] [CharZero K] {d : ℕ} {p : K[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (lam : K) (n : ℕ) :
    finiteFreeCumulant d (dilate d lam p) n = lam ^ n * finiteFreeCumulant d p n :=
  finiteFreeCumulant_dilate hp hd lam n

/-- **Section 2.1, Property (3) (Additivity)**:
$\kappa_n(p \boxplus_d q) = \kappa_n(p) + \kappa_n(q)$ for $1 \le n \le d$. -/
theorem finiteFreeCumulant_additivity {K : Type*} [Field K] [CharZero K] {d : ℕ} {p q : K[X]}
    (hp : p.Monic) (hpd : p.natDegree = d) (hq : q.Monic) (hqd : q.natDegree = d)
    {n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    finiteFreeCumulant d (finiteFreeAddConv d p q) n =
      finiteFreeCumulant d p n + finiteFreeCumulant d q n :=
  finiteFreeCumulant_finiteFreeAddConv hp hpd hq hqd hn1 hnd

/-- **Proposition 2.3**: coefficient--cumulant formula. -/
theorem signedCoeff_finpartition_cumulant {K : Type*} [Field K] [CharZero K] {d : ℕ} {p : K[X]}
    (hp : p.Monic) (hd : p.natDegree = d) {n : ℕ} (hn : n ≤ d) :
    signedCoeff d p n =
      ((d.descFactorial n : K) / ((d : K) ^ n * (n ! : K))) *
        ∑ π : Finpartition (univ : Finset (Fin n)),
          (d : K) ^ (#π.parts) * IncidenceAlgebra.mu K ⊥ π *
            π.prodCard (finiteFreeCumulant d p) :=
  signedCoeff_eq_sum_finpartition_cumulant hp hd hn

/-- **Proposition 2.4**: moment--cumulant inversion formulas in both directions. -/
theorem moment_cumulant_inversion_formulas {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    (∀ n, 1 ≤ n → n ≤ d →
      finiteFreeCumulant d p n =
        ((-(d : ℝ)) ^ (n - 1) / ((n - 1)! : ℝ)) *
          ∑ σ : Finpartition (univ : Finset (Fin n)),
            (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment *
              ∑ π ∈ Ici σ,
                IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))) ∧
    (∀ n, 1 ≤ n →
      p.rootMoment n =
        ((-1 : ℝ) ^ n / ((d : ℝ) ^ (n + 1) * ((n - 1)! : ℝ))) *
          ∑ σ : Finpartition (univ : Finset (Fin n)),
            (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ *
              σ.prodCard (finiteFreeCumulant d p) *
              ∑ π ∈ Ici σ,
                -IncidenceAlgebra.mu ℝ π ⊤ * π.prodCard (fun k ↦ (d.descFactorial k : ℝ))) :=
  ⟨fun _ hn1 hnd ↦ finiteFreeCumulant_eq_sum_finpartition_moment hp hd hcard hn1 hnd,
   fun _ hn1 ↦ rootMoment_eq_sum_finpartition_cumulant hd1 hp hd hcard hn1⟩

/-- **Remark 2.5**: explicit low-order formulas for $\kappa_1, \kappa_2, \kappa_3$ and
$m_1, m_2, m_3$. -/
theorem lowOrder_cumulants_and_moments {d : ℕ} (hd3 : 3 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    (finiteFreeCumulant d p 1 = p.rootMoment 1 ∧
      finiteFreeCumulant d p 2 =
        ((d : ℝ) / ((d : ℝ) - 1)) * (p.rootMoment 2 - p.rootMoment 1 ^ 2) ∧
      finiteFreeCumulant d p 3 =
        ((d : ℝ) ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
          (2 * p.rootMoment 1 ^ 3 - 3 * p.rootMoment 1 * p.rootMoment 2 + p.rootMoment 3)) ∧
    (p.rootMoment 1 = finiteFreeCumulant d p 1 ∧
      p.rootMoment 2 =
        (((d : ℝ) - 1) / (d : ℝ)) * finiteFreeCumulant d p 2 + finiteFreeCumulant d p 1 ^ 2 ∧
      p.rootMoment 3 =
        (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * finiteFreeCumulant d p 3 +
          (3 * ((d : ℝ) - 1) / (d : ℝ)) * finiteFreeCumulant d p 2 * finiteFreeCumulant d p 1 +
          finiteFreeCumulant d p 1 ^ 3) :=
  ⟨⟨finiteFreeCumulant_one_eq_rootMoment (by omega) hp hd hcard,
    finiteFreeCumulant_two_eq_rootMoment (by omega) hp hd hcard,
    finiteFreeCumulant_three_eq_rootMoment hd3 hp hd hcard⟩,
   ⟨rootMoment_one_eq_finiteFreeCumulant (by omega) hp hd hcard,
    rootMoment_two_eq_finiteFreeCumulant (by omega) hp hd hcard,
    rootMoment_three_eq_finiteFreeCumulant (by omega) hp hd hcard⟩⟩

/-! ### 4. Lemmas 3.1 and 3.2: support bound and uniform cumulant bound -/

private lemma exists_roots_tuple {d : ℕ} {p : ℝ[X]} (hcard : p.roots.card = d) :
    ∃ r : Fin d → ℝ, (Finset.univ : Finset (Fin d)).val.map r = p.roots := by
  let l := p.roots.toList
  have hl : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  have h1 : (Finset.univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
  rw [h1, Multiset.map_coe]
  have hlist : (List.finRange d).map (fun i ↦ l.get (i.cast hl.symm)) = l := by
    refine List.ext_get (by simp [hl]) fun n _ _ ↦ ?_
    simp [List.getElem_finRange]
  rw [hlist, Multiset.coe_toList]

/-- **Lemma 3.1**: if `p : ℝ[X]` is monic real-rooted of degree `d ≥ 2` with `κ_1(p) = 0` and
`κ_2(p) = 1`, then every root `x ∈ p.roots` satisfies `|x| < √(d - 1)`. -/
theorem abs_root_lt_sqrt_sub_one {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    {x : ℝ} (hx : x ∈ p.roots) :
    |x| < Real.sqrt ((d : ℝ) - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_sub1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  obtain ⟨r, hr⟩ := exists_roots_tuple hcard
  have hx_mem : x ∈ (Finset.univ : Finset (Fin d)).val.map r := hr ▸ hx
  obtain ⟨i₀, _, rfl⟩ := Multiset.mem_map.mp hx_mem
  have hm1 : p.rootMoment 1 = 0 := by
    rw [rootMoment_one_eq_finiteFreeCumulant hd1 hp hd hcard, hk1]
  have hm2 : p.rootMoment 2 = ((d : ℝ) - 1) / (d : ℝ) := by
    rw [rootMoment_two_eq_finiteFreeCumulant hd1 hp hd hcard, hk1, hk2]; ring
  rw [rootMoment_eq_avg_sum hd hr 1] at hm1
  rw [rootMoment_eq_avg_sum hd hr 2] at hm2
  have hsum1 : ∑ i : Fin d, r i = 0 := by
    have h := mul_eq_zero.mp hm1
    rcases h with h0 | h0
    · exact absurd h0 (one_div_ne_zero hd_pos.ne')
    · simpa using h0
  have hsum2 : ∑ i : Fin d, (r i) ^ 2 = (d : ℝ) - 1 := by
    have h1 : (d : ℝ) * ((1 / (d : ℝ)) * ∑ i : Fin d, (r i) ^ 2) =
        (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) := congrArg ((d : ℝ) * ·) hm2
    field_simp [hd_pos.ne'] at h1
    exact h1
  have hsplit2 := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ (r i) ^ 2) (Finset.mem_univ i₀)
  have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (r i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_lt : (r i₀) ^ 2 < (d : ℝ) - 1 := by
    by_contra hge
    push Not at hge
    have hrest_zero : ∑ i ∈ Finset.univ.erase i₀, (r i) ^ 2 = 0 := by linarith
    have hall_zero : ∀ i ∈ Finset.univ.erase i₀, r i = 0 := fun i hi ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hrest_zero i hi)
    have hsplit1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)
    have hrest1_zero : ∑ i ∈ Finset.univ.erase i₀, r i = 0 :=
      Finset.sum_eq_zero hall_zero
    have hri₀_zero : r i₀ = 0 := by linarith
    rw [hri₀_zero, zero_pow two_ne_zero] at hge
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Moment corollary of Lemma 3.1: under the same hypotheses, `|m_k(p)| ≤ (√(d - 1)) ^ k`
for every `k : ℕ`. -/
theorem abs_rootMoment_le_sqrt_sub_one_pow {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1) (k : ℕ) :
    |p.rootMoment k| ≤ (Real.sqrt ((d : ℝ) - 1)) ^ k :=
  abs_rootMoment_le_pow (hd ▸ (by omega : 0 < d)) (hcard.trans hd.symm)
    (fun _ hx ↦ (abs_root_lt_sqrt_sub_one hd2 hp hd hcard hk1 hk2 hx).le) k

/-- Explicit degree-dependent uniform cumulant bound `c_d > 0` for standardized real-rooted
degree-`d` polynomials (`κ_1 = 0`, `κ_2 = 1`). -/
def uniformCumulantBound (d : ℕ) : ℝ :=
  if h : 1 ≤ d then
    ((Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun s ↦
      ((d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ)) *
        ∑ σ : Finpartition (univ : Finset (Fin s)),
          (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
            (Real.sqrt ((d : ℝ) - 1)) ^ s *
            |∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))|) + 1
  else 1

/-- Definitional unfolding of `uniformCumulantBound` for `1 ≤ d`. -/
theorem uniformCumulantBound_def {d : ℕ} (hd : 1 ≤ d) :
    uniformCumulantBound d =
      ((Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩ fun s ↦
        ((d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ)) *
          ∑ σ : Finpartition (univ : Finset (Fin s)),
            (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
              (Real.sqrt ((d : ℝ) - 1)) ^ s *
              |∑ π ∈ Ici σ,
                IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))|) + 1 :=
  dite_eq_left hd

/-- `1 ≤ uniformCumulantBound d` for every `d : ℕ`. -/
theorem one_le_uniformCumulantBound (d : ℕ) : 1 ≤ uniformCumulantBound d := by
  by_cases hd : 1 ≤ d
  · rw [uniformCumulantBound_def hd]
    have hnonneg :
        0 ≤ ((Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩ fun s ↦
          ((d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ)) *
            ∑ σ : Finpartition (univ : Finset (Fin s)),
              (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
                (Real.sqrt ((d : ℝ) - 1)) ^ s *
                |∑ π ∈ Ici σ,
                  IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))|) := by
      refine le_trans ?_ (Finset.le_sup' (fun s ↦
        ((d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ)) *
          ∑ σ : Finpartition (univ : Finset (Fin s)),
            (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
              (Real.sqrt ((d : ℝ) - 1)) ^ s *
              |∑ π ∈ Ici σ,
                IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))|)
        (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩))
      positivity
    linarith
  · simp [uniformCumulantBound, hd]

/-- `uniformCumulantBound d` is strictly positive for every `d : ℕ`. -/
theorem uniformCumulantBound_pos (d : ℕ) : 0 < uniformCumulantBound d :=
  lt_of_lt_of_le zero_lt_one (one_le_uniformCumulantBound d)

/-- **Lemma 3.2**: for every `2 ≤ d` and every monic real-rooted `p : ℝ[X]` of degree `d` with
`κ_1(p) = 0` and `κ_2(p) = 1`, `|κ_s(p)| < uniformCumulantBound d` for all `1 ≤ s ≤ d`
(in particular for all `2 ≤ s ≤ d`). -/
theorem abs_finiteFreeCumulant_lt_uniformCumulantBound {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    {s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    |finiteFreeCumulant d p s| < uniformCumulantBound d := by
  have hd1 : 1 ≤ d := by omega
  rw [finiteFreeCumulant_eq_sum_finpartition_moment hp hd hcard hs1 hsd, abs_mul,
    abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < d),
    abs_of_pos (by positivity : (0 : ℝ) < ((s - 1)! : ℝ))]
  have hsum :
      |∑ σ : Finpartition (univ : Finset (Fin s)),
          (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment *
            ∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))| ≤
        ∑ σ : Finpartition (univ : Finset (Fin s)),
          (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
            (Real.sqrt ((d : ℝ) - 1)) ^ s *
            |∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))| := by
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < d)]
    have hm_prod : |σ.prodCard p.rootMoment| ≤ (Real.sqrt ((d : ℝ) - 1)) ^ s := by
      rw [Finpartition.prodCard_def, abs_prod]
      have hterm : ∀ B ∈ σ.parts, |p.rootMoment (#B)| ≤ (Real.sqrt ((d : ℝ) - 1)) ^ (#B) :=
        fun B _ ↦ abs_rootMoment_le_sqrt_sub_one_pow hd2 hp hd hcard hk1 hk2 (#B)
      calc
        ∏ B ∈ σ.parts, |p.rootMoment (#B)|
          ≤ ∏ B ∈ σ.parts, (Real.sqrt ((d : ℝ) - 1)) ^ (#B) := by
            revert hterm
            refine Finset.induction_on σ.parts (fun _ ↦ by simp) fun B S hBS ih hterm ↦ ?_
            simp only [Finset.prod_insert hBS]
            exact mul_le_mul (hterm B (Finset.mem_insert_self B S))
              (ih fun B' hB' ↦ hterm B' (Finset.mem_insert_of_mem hB'))
              (Finset.prod_nonneg fun B' _ ↦ abs_nonneg _) (by positivity)
        _ = (Real.sqrt ((d : ℝ) - 1)) ^ (∑ B ∈ σ.parts, #B) :=
            Finset.prod_pow_eq_pow_sum σ.parts (fun B ↦ #B) (Real.sqrt ((d : ℝ) - 1))
        _ = (Real.sqrt ((d : ℝ) - 1)) ^ s := by
            have h := σ.sum_card_parts; simp only [card_univ, Fintype.card_fin] at h; rw [h]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_prod (by positivity)) (abs_nonneg _)
  have hsup :
      ((d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ)) *
        ∑ σ : Finpartition (univ : Finset (Fin s)),
          (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
            (Real.sqrt ((d : ℝ) - 1)) ^ s *
            |∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))| ≤
        uniformCumulantBound d - 1 := by
    rw [uniformCumulantBound_def hd1, add_sub_cancel_right]
    exact Finset.le_sup' (fun k ↦
      ((d : ℝ) ^ (k - 1) / ((k - 1)! : ℝ)) *
        ∑ σ : Finpartition (univ : Finset (Fin k)),
          (d : ℝ) ^ (#σ.parts) * |IncidenceAlgebra.mu ℝ ⊥ σ| *
            (Real.sqrt ((d : ℝ) - 1)) ^ k *
            |∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun j ↦ (d.descFactorial j : ℝ))|)
      (Finset.mem_Icc.mpr ⟨hs1, hsd⟩)
  have hbound := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (d : ℝ) ^ (s - 1) / ((s - 1)! : ℝ))
  linarith

end Papers.arxiv_2310_15485

end
