module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, David Callan,
   "Gaussian inequality", arXiv:2304.03395, https://arxiv.org/abs/2304.03395. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.GaussianBinomial.Basic
public import PaperLib.Combinatorics.Enumerative.GaussianBinomial.Unimodality
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Introduction and the Ordinary Binomial Case $\beta = 2$, $q = 1$

This module formalizes Sections 1 and 2 of Tewodros Amdeberhan and David Callan,
*Gaussian inequality*, arXiv:2304.03395 (`main.tex`, lines 62–199),
in Lean with standard Lean axioms.

## Main declarations

- **Section 1 — Introduction (`main.tex`, lines 62–131)**:
  - `Papers.arxiv_2304_03395.one_sub_ratFunc_X_pow_ne_zero`,
    `Papers.arxiv_2304_03395.algebraMap_polyQFactorial_ratFunc_ne_zero`,
    `Papers.arxiv_2304_03395.qFactorial_ratFunc_eq_prod`,
    `Papers.arxiv_2304_03395.qBinom_ratFunc_eq_div_qFactorial`,
    `Papers.arxiv_2304_03395.coeff_polyQBinom_nonneg`,
    `Papers.arxiv_2304_03395.isPalindromicAt_polyQBinom`,
    `Papers.arxiv_2304_03395.isLefschetzAt_polyQBinom`,
    `Papers.arxiv_2304_03395.isUnimodalFin_coeff_polyQBinom`:
    rational-function product and quotient representations of $[n]!_q$ and $\binom{n}{k}_q$ in
    $\mathbb{Q}(X)$, denominator non-vanishing guards, polynomiality, coefficient nonnegativity,
    palindromicity, and Sylvester unimodality.
  - `Papers.arxiv_2304_03395.card_ones_bitWord`,
    `Papers.arxiv_2304_03395.polyQBinom_eq_sum_bitWord`:
    combinatorial interpretation of $\binom{n}{k}_q$ via inversions of binary words in
    $\mathcal{W}_{n, k}$ with $k$ zeros and $n - k$ ones.
  - `Papers.arxiv_2304_03395.BoxLatticePath`,
    `Papers.arxiv_2304_03395.areaAbove`,
    `Papers.arxiv_2304_03395.boxLatticePathEquivBoxDiagram`,
    `Papers.arxiv_2304_03395.card_boxLatticePathEquivBoxDiagram`,
    `Papers.arxiv_2304_03395.polyQBinom_add_eq_sum_boxLatticePath`:
    combinatorial interpretation of $\binom{a + d}{a}_q$ via area above North–East lattice paths
    inside an $a \times d$ box.
  - `Papers.arxiv_2304_03395.coeffLe_iff_sub_coeff_nonneg`:
    characterization of the coefficientwise polynomial order $f(q) \ge g(q)$ by nonnegativity of
    the coefficients of $f(q) - g(q)$.
  - `Papers.arxiv_2304_03395.polyQBinom_vandermonde_chu`,
    `Papers.arxiv_2304_03395.instTopologicalSpaceLaurentInt`,
    `Papers.arxiv_2304_03395.tsum_laurent_qBinomInt_vandermonde_chu`:
    support-clean polynomial and unbounded Laurent $q$-Chu–Vandermonde identities.
  - `Papers.arxiv_2304_03395.polyQBinom_add_eq_sum_sq`,
    `Papers.arxiv_2304_03395.bergeronGaussianConjecture_iff_sum_sq`:
    diagonal square expansion of $\binom{b + c}{b}_q$ and equivalent reformulation of Bergeron's
    Gaussian positivity conjecture.

- **Section 2 — The Case $\beta = 2$ and $q = 1$ (`main.tex`, lines 132–199)**:
  - `Papers.arxiv_2304_03395.chooseInt`,
    `Papers.arxiv_2304_03395.choose_three_mul_add_one_sub`,
    `Papers.arxiv_2304_03395.choose_three_mul_add_one_sub_nat`:
    integer-lower-index ordinary binomial coefficients and the $i = 1$ identity
    $\binom{3a + 1}{a + 1} - \binom{3a + 2}{a} = \binom{3a + 1}{a - 1}$.
  - `Papers.arxiv_2304_03395.coeffC`,
    `Papers.arxiv_2304_03395.coeffC_eq_add_two_mul`,
    `Papers.arxiv_2304_03395.ratCast_coeffC_eq`,
    `Papers.arxiv_2304_03395.coeffC_table_rows`:
    the difference coefficients $c_k(i)$, equivalent binomial and rational contractions, and
    verification of rows $i = 1, \dots, 8$.
  - `Papers.arxiv_2304_03395.choose_three_mul_add_two_mul`,
    `Papers.arxiv_2304_03395.tsum_chooseInt_three_mul_add_two_mul`:
    Chu–Vandermonde expansion of $\binom{3a + 2i}{a}$.
  - `Papers.arxiv_2304_03395.wzNatF`, `Papers.arxiv_2304_03395.wzNatG`,
    `Papers.arxiv_2304_03395.wzNatF_succ_sub_eq_wzNatG_succ_sub`,
    `Papers.arxiv_2304_03395.sum_wzNatF_eq_one`,
    `Papers.arxiv_2304_03395.tsum_wzNatF_eq_one`,
    `Papers.arxiv_2304_03395.ratCast_choose_three_mul_add_eq_sum`,
    `Papers.arxiv_2304_03395.tsum_ratCast_choose_three_mul_add`,
    `Papers.arxiv_2304_03395.intCast_choose_three_mul_add_eq_sum`,
    `Papers.arxiv_2304_03395.tsum_intCast_choose_three_mul_add`:
    Wilf–Zeilberger certificate pair $(F, G)$ and rational and integer expansions of
    $\binom{3a + i}{a + i}$.
  - `Papers.arxiv_2304_03395.ratCast_choose_sub_choose_eq_sum`,
    `Papers.arxiv_2304_03395.tsum_ratCast_choose_sub_choose`,
    `Papers.arxiv_2304_03395.intCast_choose_sub_choose_eq_sum_coeffC`:
    decomposition of $\binom{3a + i}{a + i} - \binom{3a + 2i}{a}$ in terms of $c_k(i)$.
  - `Papers.arxiv_2304_03395.ratCast_coeffC_eq_two_mul_div_add`,
    `Papers.arxiv_2304_03395.choose_add_sub_one_two_mul_sub_one`,
    `Papers.arxiv_2304_03395.coeffC_eq_choose_add_sum`,
    `Papers.arxiv_2304_03395.coeffC_nonneg`,
    `Papers.arxiv_2304_03395.coeffC_pos`,
    `Papers.arxiv_2304_03395.choose_three_mul_add_two_mul_le`,
    `Papers.arxiv_2304_03395.choose_three_mul_add_two_mul_lt`:
    both nonnegativity decompositions of $c_k(i)$, strict positivity for $1 \le k \le i$, and the
    resulting ordinary binomial inequalities $\binom{3a + 2i}{a} \le \binom{3a + i}{a + i}$ and
    $\binom{3a + 2i}{a} < \binom{3a + i}{a + i}$ for $a, i \ge 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2304.03395`, Sections 1–2):
- Section 1, lines 66–67 ($q$-factorials, Gaussian polynomials, nonnegativity, symmetry, and
  unimodality): `one_sub_ratFunc_X_pow_ne_zero`, `algebraMap_polyQFactorial_ratFunc_ne_zero`,
  `qFactorial_ratFunc_eq_prod`, `qBinom_ratFunc_eq_div_qFactorial`, `coeff_polyQBinom_nonneg`,
  `isPalindromicAt_polyQBinom`, `isLefschetzAt_polyQBinom`, `isUnimodalFin_coeff_polyQBinom`.
- Section 1, lines 71–75 (binary-word inversions): `card_ones_bitWord`,
  `polyQBinom_eq_sum_bitWord`.
- Section 1, lines 79–81 (lattice paths in an $a \times d$ box): `BoxLatticePath`, `areaAbove`,
  `boxLatticePathEquivBoxDiagram`, `card_boxLatticePathEquivBoxDiagram`,
  `polyQBinom_add_eq_sum_boxLatticePath`.
- Section 1, line 85 (coefficientwise polynomial inequality): `coeffLe_iff_sub_coeff_nonneg`.
- Section 1, lines 96–118 (open positivity and unimodality conjectures): imported via
  `QAnalogue.BergeronGaussianConjecture`, `QAnalogue.ZanelloGaussianUnimodalConjecture`,
  `QAnalogue.BetaGaussianConjectureAt`, and `QAnalogue.BetaGaussianConjecture`.
- Section 1, lines 124–126 ($q$-analogue Vandermonde–Chu):
  `polyQBinom_vandermonde_chu`, `tsum_laurent_qBinomInt_vandermonde_chu`.
- Section 1, lines 127–130 (diagonal square reformulation of Bergeron's conjecture):
  `polyQBinom_add_eq_sum_sq`, `bergeronGaussianConjecture_iff_sum_sq`.
- Section 2, line 142 ($i = 1$ identity): `choose_three_mul_add_one_sub`,
  `choose_three_mul_add_one_sub_nat`.
- Section 2, lines 144–160 ($c_k(i)$ formulas and $8 \times 8$ table): `coeffC`,
  `coeffC_eq_add_two_mul`, `ratCast_coeffC_eq`, `coeffC_table_rows`.
- Section 2, lines 162–167 (Chu–Vandermonde expansion of $\binom{3a + 2i}{a}$):
  `choose_three_mul_add_two_mul`, `tsum_chooseInt_three_mul_add_two_mul`.
- Section 2, lines 169–178 (Wilf–Zeilberger proof for $\binom{3a + i}{a + i}$):
  `wzNatF`, `wzNatG`, `wzNatF_succ_sub_eq_wzNatG_succ_sub`, `sum_wzNatF_eq_one`,
  `tsum_wzNatF_eq_one`, `ratCast_choose_three_mul_add_eq_sum`, `tsum_ratCast_choose_three_mul_add`,
  `intCast_choose_three_mul_add_eq_sum`, `tsum_intCast_choose_three_mul_add`.
- Section 2, lines 183–187 (difference expansion in terms of $c_k(i)$):
  `ratCast_choose_sub_choose_eq_sum`, `tsum_ratCast_choose_sub_choose`,
  `intCast_choose_sub_choose_eq_sum_coeffC`.
- Section 2, lines 189–198 & line 140 (nonnegativity of $c_k(i)$ and ordinary $\beta = 2$
  binomial inequality): `ratCast_coeffC_eq_two_mul_div_add`,
  `choose_add_sub_one_two_mul_sub_one`, `coeffC_eq_choose_add_sum`, `coeffC_nonneg`, `coeffC_pos`,
  `choose_three_mul_add_two_mul_le`, `choose_three_mul_add_two_mul_lt`.

## Formalization Notes

None in Sections 1–2.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2304_03395

/-! ### Part A: Section 1 — Introduction -/

section RationalFunctionAndUnimodality

/-- For every positive exponent $j \ge 1$, the cyclotomic factor $1 - X^j$ is nonzero in
$\mathbb{Q}(X)$. -/
theorem one_sub_ratFunc_X_pow_ne_zero {j : ℕ} (hj : 1 ≤ j) :
    (1 : RatFunc ℚ) - RatFunc.X ^ j ≠ 0 := by
  have hmap :
      algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ j) =
        (1 : RatFunc ℚ) - RatFunc.X ^ j := by
    rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  rw [← hmap]
  refine RatFunc.algebraMap_ne_zero (fun h0 ↦ ?_)
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    ite_eq_right (by omega : ¬ 0 = j), sub_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private lemma algebraMap_polyQInt_ratFunc_eq_div (j : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ j) =
      (1 - RatFunc.X ^ j) / (1 - RatFunc.X) := by
  have hne : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
    simpa only [pow_one] using one_sub_ratFunc_X_pow_ne_zero (j := 1) le_rfl
  apply eq_div_of_mul_eq hne
  have hpoly : (QAnalogue.polyQInt ℚ j) * (1 - Polynomial.X) = 1 - Polynomial.X ^ j := by
    rw [mul_comm, QAnalogue.polyQInt_def]
    exact QAnalogue.one_sub_mul_qInt (Polynomial.X : ℚ[X]) j
  have hmap := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly
  simpa only [map_mul, map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hmap

/-- Every polynomial $q$-factorial $[m]!_X$ embeds as a nonzero element of $\mathbb{Q}(X)$. -/
theorem algebraMap_polyQFactorial_ratFunc_ne_zero (m : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ m) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (QAnalogue.monic_polyQFactorial ℚ m).ne_zero

/-- Rational-function product representation of the $q$-factorial in $\mathbb{Q}(X)$:
$[n]!_X = \prod_{j = 1}^n \frac{1 - X^j}{1 - X}$. -/
theorem qFactorial_ratFunc_eq_prod (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ n) =
      ∏ j ∈ Finset.Icc 1 n, (1 - RatFunc.X ^ j) / (1 - RatFunc.X) := by
  have hprod : QAnalogue.polyQFactorial ℚ n = ∏ j ∈ Finset.Icc 1 n, QAnalogue.polyQInt ℚ j := by
    rw [QAnalogue.polyQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc]
    rfl
  rw [hprod, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ algebraMap_polyQInt_ratFunc_eq_div j

/-- Rational-function quotient representation of the Gaussian $q$-binomial polynomial in
$\mathbb{Q}(X)$: for $k \le n$, $\binom{n}{k}_X = \frac{[n]!_X}{[k]!_X [n - k]!_X}$. -/
theorem qBinom_ratFunc_eq_div_qFactorial {n k : ℕ} (hk : k ≤ n) :
    algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQBinom ℚ n k) =
      algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ n) /
        (algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ k) *
          algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ (n - k))) := by
  have hden :
      algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ k) *
          algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQFactorial ℚ (n - k)) ≠ 0 :=
    mul_ne_zero (algebraMap_polyQFactorial_ratFunc_ne_zero k)
      (algebraMap_polyQFactorial_ratFunc_ne_zero (n - k))
  apply eq_div_of_mul_eq hden
  have hpoly :
      QAnalogue.polyQBinom ℚ n k *
          (QAnalogue.polyQFactorial ℚ k * QAnalogue.polyQFactorial ℚ (n - k)) =
        QAnalogue.polyQFactorial ℚ n := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, QAnalogue.polyQFactorial_def,
      QAnalogue.polyQFactorial_def]
    exact QAnalogue.qBinom_mul_qFactorial (Polynomial.X : ℚ[X]) hk
  simpa only [map_mul] using congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly

/-- Nonnegativity of all integer coefficients of the Gaussian polynomial $\binom{n}{k}_X$. -/
theorem coeff_polyQBinom_nonneg (n k m : ℕ) :
    0 ≤ (QAnalogue.polyQBinom ℤ n k).coeff m :=
  QAnalogue.polyQBinom_coeff_nonneg n k m

/-- Symmetry (palindromicity at formal degree $k(n - k)$) of the Gaussian polynomial
$\binom{n}{k}_X$ for $k \le n$. -/
theorem isPalindromicAt_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    PaperLib.Polynomial.IsPalindromicAt (k * (n - k)) (QAnalogue.polyQBinom ℤ n k) :=
  QAnalogue.isPalindromicAt_polyQBinom ℤ hk

/-- Lefschetz property (palindromicity, nonnegativity, and unimodality at formal degree
$k(n - k)$) of the Gaussian polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$ for $k \le n$. -/
theorem isLefschetzAt_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    PaperLib.Polynomial.IsLefschetzAt (k * (n - k)) (QAnalogue.polyQBinom ℤ n k) :=
  QAnalogue.isLefschetzAt_polyQBinom hk

/-- Unimodality of the finite coefficient sequence of the Gaussian polynomial
$\binom{n}{k}_X \in \mathbb{Z}[X]$ on $\mathrm{Fin}\,(k(n - k) + 1)$ for $k \le n$. -/
theorem isUnimodalFin_coeff_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    IsUnimodalFin (fun j : Fin (k * (n - k) + 1) ↦ (QAnalogue.polyQBinom ℤ n k).coeff j) :=
  QAnalogue.isUnimodalFin_coeff_polyQBinom hk

end RationalFunctionAndUnimodality

section CombinatorialInterpretations

/-- Every binary word $w \in \mathcal{W}_{n, k}$ with $k \le n$ has exactly $n - k$ ones. -/
theorem card_ones_bitWord {n k : ℕ} (hk : k ≤ n) (w : QAnalogue.BitWord n k) :
    (Finset.univ.filter fun i : Fin n ↦ w.1 i = 1).card = n - k := by
  have hunion :
      (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun i : Fin n ↦ w.1 i = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ w.1 i = 1) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases w.1 i with ⟨_ | _ | v, hv⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin n ↦ w.1 i = 0)
        (Finset.univ.filter fun i : Fin n ↦ w.1 i = 1) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have eq0 := (Finset.mem_filter.mp h0).2
    have eq1 := (Finset.mem_filter.mp h1).2
    rw [eq0] at eq1
    exact absurd eq1 (by decide)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_fin, Finset.card_union_of_disjoint hdisj, w.2] at hcard
  omega

/-- Binary-word inversion generating function for Gaussian polynomials:
$\binom{n}{k}_X = \sum_{w \in \mathcal{W}_{n, k}} X^{\mathrm{inv}(w)}$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_eq_sum_bitWord (n k : ℕ) :
    QAnalogue.polyQBinom ℤ n k = ∑ w : QAnalogue.BitWord n k, Polynomial.X ^ w.invCount :=
  (QAnalogue.BitWord.sum_X_pow_invCount_eq_polyQBinom ℤ n k).symm

/-- A North–East lattice path from $(0, 0)$ to $(d, a)$ inside the rectangle $[0, d] \times [0, a]$,
encoded by its monotone row-step $x$-coordinates $p : \mathrm{Fin}\,a \to \mathrm{Fin}\,(d + 1)$. -/
def BoxLatticePath (a d : ℕ) : Type :=
  {p : Fin a → Fin (d + 1) // Monotone p}

/-- Finite-type instance on `BoxLatticePath a d`. -/
instance instFintypeBoxLatticePath (a d : ℕ) : Fintype (BoxLatticePath a d) :=
  Subtype.fintype _

/-- Extensionality for `BoxLatticePath a d`. -/
@[ext] theorem BoxLatticePath.ext {a d : ℕ} {p₁ p₂ : BoxLatticePath a d}
    (h : ∀ r : Fin a, p₁.1 r = p₂.1 r) : p₁ = p₂ :=
  Subtype.ext (funext h)

/-- The area above a lattice path $T \in \mathrm{BoxLatticePath}\,a\,d$ inside the $a \times d$
box $[0, d] \times [0, a]$, equal to the sum $\sum_{r \in \mathrm{Fin}\,a} T(r)$ of horizontal
coordinates of its North steps. -/
def areaAbove {a d : ℕ} (p : BoxLatticePath a d) : ℕ :=
  ∑ r : Fin a, (p.1 r : ℕ)

/-- Definitional unfolding of `areaAbove`. -/
theorem areaAbove_def {a d : ℕ} (p : BoxLatticePath a d) :
    areaAbove p = ∑ r : Fin a, (p.1 r : ℕ) := rfl

/-- Explicit bijection between North–East lattice paths inside $[0, d] \times [0, a]$ and Young
diagrams fitting in an $a \times d$ box (`YoungDiagram.BoxDiagram a d`), reading row lengths from
top to bottom via `Fin.rev`. -/
def boxLatticePathEquivBoxDiagram (a d : ℕ) :
    BoxLatticePath a d ≃ YoungDiagram.BoxDiagram a d :=
  { toFun := fun p ↦ (YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).symm
      ⟨fun i : Fin a ↦ (p.1 (Fin.rev i) : ℕ),
        fun i j hij ↦ Fin.le_def.mp (p.2 (Fin.rev_le_rev.mpr hij)),
        fun i ↦ Nat.lt_succ_iff.mp (p.1 (Fin.rev i)).isLt⟩
    invFun := fun μ ↦
      ⟨fun r : Fin a ↦ ⟨μ.1.rowLen (Fin.rev r).val, Nat.lt_succ_of_le (μ.rowLen_le _)⟩,
        fun r₁ r₂ hr ↦ Fin.le_def.mpr (μ.1.rowLen_anti _ _ (Fin.rev_le_rev.mpr hr))⟩
    left_inv := fun p ↦ by
      ext r
      change ((YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).symm _).1.rowLen (Fin.rev r).val =
        (p.1 r : ℕ)
      rw [YoungDiagram.BoxDiagram.coe_orderIsoAntitoneFun_symm_apply,
        YoungDiagram.rowLen_ofRowLensFin]
      simp [Fin.rev_rev]
    right_inv := fun μ ↦ by
      apply (YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).injective
      ext i
      rw [YoungDiagram.BoxDiagram.coe_orderIsoAntitoneFun_apply]
      change ((YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).symm _).1.rowLen i.val = _
      rw [YoungDiagram.BoxDiagram.coe_orderIsoAntitoneFun_symm_apply,
        YoungDiagram.rowLen_ofRowLensFin]
      simp [Fin.rev_rev] }

/-- Forward evaluation of `boxLatticePathEquivBoxDiagram` on Young-diagram rows. -/
@[simp] theorem boxLatticePathEquivBoxDiagram_apply (a d : ℕ) (p : BoxLatticePath a d)
    (i : Fin a) :
    (boxLatticePathEquivBoxDiagram a d p).1.rowLen i.val = (p.1 (Fin.rev i) : ℕ) := by
  change ((YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).symm _).1.rowLen i.val = _
  rw [YoungDiagram.BoxDiagram.coe_orderIsoAntitoneFun_symm_apply, YoungDiagram.rowLen_ofRowLensFin]

/-- Inverse evaluation of `boxLatticePathEquivBoxDiagram` at path coordinate `r`. -/
@[simp] theorem boxLatticePathEquivBoxDiagram_symm_apply (a d : ℕ)
    (μ : YoungDiagram.BoxDiagram a d) (r : Fin a) :
    (((boxLatticePathEquivBoxDiagram a d).symm μ).1 r : ℕ) = μ.1.rowLen (Fin.rev r).val := rfl

/-- Under `boxLatticePathEquivBoxDiagram`, the cell count of the Young diagram above a path $p$
equals `areaAbove p`. -/
@[simp, grind =] theorem card_boxLatticePathEquivBoxDiagram (a d : ℕ) (p : BoxLatticePath a d) :
    ((boxLatticePathEquivBoxDiagram a d p).1).card = areaAbove p := by
  change ((YoungDiagram.BoxDiagram.orderIsoAntitoneFun a d).symm _).1.card = areaAbove p
  rw [YoungDiagram.BoxDiagram.coe_orderIsoAntitoneFun_symm_apply, YoungDiagram.card_ofRowLensFin,
    areaAbove_def]
  exact Equiv.sum_comp Fin.revPerm (fun r : Fin a ↦ (p.1 r : ℕ))

/-- Lattice-path area generating function for Gaussian polynomials:
$\binom{a + d}{a}_X = \sum_T X^{\mathrm{area}(T)}$ in $\mathbb{Z}[X]$, summed over all North–East
lattice paths $T$ inside an $a \times d$ box. -/
theorem polyQBinom_add_eq_sum_boxLatticePath (a d : ℕ) :
    QAnalogue.polyQBinom ℤ (a + d) a =
      ∑ T : BoxLatticePath a d, Polynomial.X ^ areaAbove T := by
  have hbox := YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (Polynomial.X : ℤ[X]) a d
  rw [add_comm d a, ← QAnalogue.polyQBinom_def] at hbox
  rw [← hbox]
  symm
  refine Fintype.sum_equiv (boxLatticePathEquivBoxDiagram a d)
    (fun T ↦ (Polynomial.X : ℤ[X]) ^ areaAbove T)
    (fun μ ↦ (Polynomial.X : ℤ[X]) ^ μ.1.card) fun T ↦ ?_
  rw [card_boxLatticePathEquivBoxDiagram]

end CombinatorialInterpretations

section CoeffOrderAndChuVandermonde

/-- Two integer polynomials satisfy $g \le_{\mathrm{coeff}} f$ if and only if $f - g$ has
nonnegative coefficients in all powers of $X$. -/
theorem coeffLe_iff_sub_coeff_nonneg (f g : ℤ[X]) :
    g.CoeffLe f ↔ ∀ m : ℕ, 0 ≤ (f - g).coeff m := by
  rw [Polynomial.coeffLe_iff]
  refine forall_congr' fun m ↦ ?_
  rw [Polynomial.coeff_sub, sub_nonneg]

/-- Support-clean polynomial $q$-analogue of the Vandermonde–Chu identity in $\mathbb{Z}[X]$:
$\sum_{j = Z - X}^{\min(Z, Y)} \binom{X}{Z - j}_q \binom{Y}{j}_q q^{j(X + j - Z)} =
\binom{X + Y}{Z}_q$. -/
theorem polyQBinom_vandermonde_chu (X Y Z : ℕ) :
    ∑ j ∈ Finset.Icc (Z - X) (min Z Y),
        QAnalogue.polyQBinom ℤ X (Z - j) * QAnalogue.polyQBinom ℤ Y j *
          Polynomial.X ^ (j * (X + j - Z)) =
      QAnalogue.polyQBinom ℤ (X + Y) Z :=
  (QAnalogue.polyQBinom_add ℤ X Y Z).symm

/-- Discrete topological space instance on $\mathbb{Z}[T; T^{-1}]$ supporting finitely supported
unbounded series `∑' j : ℕ, ...` of Laurent polynomials. -/
scoped instance instTopologicalSpaceLaurentInt : TopologicalSpace (LaurentPolynomial ℤ) := ⊥

/-- Unbounded integer-lower-index Laurent form of the $q$-Vandermonde–Chu identity in
$\mathbb{Z}[T; T^{-1}]$ (with $q = T^1$ and signed integer exponent $j(X - Z + j)$):
$\sum_{j \ge 0} \binom{X}{Z - j}_q \binom{Y}{j}_q q^{j(X - Z + j)} = \binom{X + Y}{Z}_q$. -/
theorem tsum_laurent_qBinomInt_vandermonde_chu (X Y Z : ℕ) :
    (∑' j : ℕ,
        (QAnalogue.polyQBinomInt ℤ X ((Z : ℤ) - j)).toLaurent *
          (QAnalogue.polyQBinom ℤ Y j).toLaurent *
          LaurentPolynomial.T ((j : ℤ) * ((X : ℤ) - Z + j))) =
      (QAnalogue.polyQBinom ℤ (X + Y) Z).toLaurent := by
  rw [tsum_eq_sum (s := Finset.Icc (Z - X) (min Z Y))]
  · rw [← polyQBinom_vandermonde_chu X Y Z, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hsub : (Z : ℤ) - (j : ℤ) = ((Z - j : ℕ) : ℤ) := by omega
    have hexp : (j : ℤ) * ((X : ℤ) - Z + j) = ((j * (X + j - Z) : ℕ) : ℤ) := by
      have h1 : (X : ℤ) - Z + j = ((X + j - Z : ℕ) : ℤ) := by omega
      rw [h1, Int.natCast_mul]
    rw [hsub, QAnalogue.polyQBinomInt_natCast, hexp, map_mul, map_mul, Polynomial.toLaurent_X_pow]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases lt_or_ge j (Z - X) with hlow | hlow
    · rw [QAnalogue.polyQBinomInt_eq_zero_of_gt ℤ (by omega : (X : ℤ) < (Z : ℤ) - j),
        map_zero, zero_mul, zero_mul]
    · have hjgt : min Z Y < j := by omega
      rcases lt_or_ge Z j with hZj | hjZ
      · rw [QAnalogue.polyQBinomInt_of_neg ℤ X (by omega : (Z : ℤ) - j < 0),
          map_zero, zero_mul, zero_mul]
      · have hYj : Y < j := by omega
        rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hYj, map_zero, mul_zero,
          zero_mul]

/-- Diagonal square $q$-Vandermonde–Chu identity:
$\binom{b + c}{b}_X = \sum_{k = 0}^b \binom{b}{k}_X \binom{c}{k}_X X^{k^2}$. -/
theorem polyQBinom_add_eq_sum_sq (b c : ℕ) :
    QAnalogue.polyQBinom ℤ (b + c) b =
      ∑ k ∈ Finset.range (b + 1),
        QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ c k * Polynomial.X ^ (k ^ 2) :=
  QAnalogue.polyQBinom_add_self_left ℤ b c

/-- Equivalent formulation of Bergeron's Gaussian positivity conjecture in terms of the diagonal
square $q$-Vandermonde–Chu sums. -/
theorem bergeronGaussianConjecture_iff_sum_sq :
    QAnalogue.BergeronGaussianConjecture ↔
      ∀ ⦃a b c d : ℕ⦄, 0 < a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        (∑ k ∈ Finset.range (a + 1),
            QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ d k *
              Polynomial.X ^ (k ^ 2)).CoeffLe
          (∑ k ∈ Finset.range (b + 1),
            QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ c k *
              Polynomial.X ^ (k ^ 2)) := by
  rw [QAnalogue.bergeronGaussianConjecture_iff]
  constructor
  · intro h a b c d ha hab hbc hcd hmul
    rw [← polyQBinom_add_eq_sum_sq, ← polyQBinom_add_eq_sum_sq]
    exact h ha hab hbc hcd hmul
  · intro h a b c d ha hab hbc hcd hmul
    rw [polyQBinom_add_eq_sum_sq, polyQBinom_add_eq_sum_sq]
    exact h ha hab hbc hcd hmul

end CoeffOrderAndChuVandermonde

/-! ### Part B: Section 2 — The Case $\beta = 2$ and $q = 1$ -/

section ChooseIntAndCaseOne

/-- Integer-lower-index ordinary binomial coefficient $\binom{n}{k} \in \mathbb{Z}$ for
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$, defined as `QAnalogue.qBinomInt (1 : ℤ) n k`
(vanishing for $k < 0$ and for $k > n$). -/
def chooseInt (n : ℕ) (k : ℤ) : ℤ :=
  QAnalogue.qBinomInt (1 : ℤ) n k

/-- Definitional unfolding of `chooseInt`. -/
theorem chooseInt_def (n : ℕ) (k : ℤ) :
    chooseInt n k = QAnalogue.qBinomInt (1 : ℤ) n k := rfl

@[simp, grind =] theorem chooseInt_natCast (n k : ℕ) :
    chooseInt n (k : ℤ) = (n.choose k : ℤ) := by
  simp [chooseInt_def]

@[simp, grind =] theorem chooseInt_zero_right (n : ℕ) :
    chooseInt n 0 = 1 :=
  QAnalogue.qBinomInt_zero_right (1 : ℤ) n

/-- Vanishing of `chooseInt` on negative lower indices $k < 0$. -/
theorem chooseInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) :
    chooseInt n k = 0 :=
  QAnalogue.qBinomInt_of_neg (1 : ℤ) n hk

/-- Vanishing of `chooseInt` when the lower index exceeds $n$. -/
theorem chooseInt_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    chooseInt n k = 0 :=
  QAnalogue.qBinomInt_eq_zero_of_gt (1 : ℤ) hk

/-- Global Pascal recurrence for `chooseInt` across all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$.
-/
theorem chooseInt_succ_left (n : ℕ) (k : ℤ) :
    chooseInt (n + 1) k = chooseInt n k + chooseInt n (k - 1) := by
  simpa [chooseInt_def] using QAnalogue.qBinomInt_succ_left (1 : ℤ) n k

/-- Unconditional complement symmetry $\binom{n}{n - k} = \binom{n}{k}$ for all
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$. -/
theorem chooseInt_sub_self (n : ℕ) (k : ℤ) :
    chooseInt n ((n : ℤ) - k) = chooseInt n k :=
  QAnalogue.qBinomInt_sub_self (1 : ℤ) n k

private lemma choose_three_mul_add_four_succ (m : ℕ) :
    (3 * m + 4).choose (m + 2) = (3 * m + 4).choose (m + 1) + 2 * (3 * m + 4).choose m := by
  have h1 := Nat.choose_succ_right_eq (3 * m + 4) (m + 1)
  have h2 := Nat.choose_succ_right_eq (3 * m + 4) m
  have hs1 : 3 * m + 4 - (m + 1) = (m + 2) + (m + 1) := by omega
  have hs2 : 3 * m + 4 - m = 2 * (m + 2) := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hmul :
      (3 * m + 4).choose (m + 2) * (m + 2) =
        ((3 * m + 4).choose (m + 1) + 2 * (3 * m + 4).choose m) * (m + 2) := by
    calc
      (3 * m + 4).choose (m + 2) * (m + 2)
        = (3 * m + 4).choose (m + 1) * (m + 2) + (3 * m + 4).choose (m + 1) * (m + 1) := by
            rw [h1, mul_add]
      _ = (3 * m + 4).choose (m + 1) * (m + 2) + (3 * m + 4).choose m * (2 * (m + 2)) := by
            rw [h2]
      _ = ((3 * m + 4).choose (m + 1) + 2 * (3 * m + 4).choose m) * (m + 2) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 2) hmul

/-- The $i = 1$ binomial difference identity in $\mathbb{Z}$:
$\binom{3a + 1}{a + 1} - \binom{3a + 2}{a} = \binom{3a + 1}{a - 1}$ for all $a \in \mathbb{N}$. -/
theorem choose_three_mul_add_one_sub (a : ℕ) :
    ((3 * a + 1).choose (a + 1) : ℤ) - ((3 * a + 2).choose a : ℤ) =
      chooseInt (3 * a + 1) ((a : ℤ) - 1) := by
  cases a with
  | zero =>
    simp [chooseInt_of_neg 1 (by omega : (-1 : ℤ) < 0)]
  | succ m =>
    have h1 : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
    have h2 : 3 * (m + 1) + 2 = (3 * m + 4) + 1 := by omega
    have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [h1, h2, hsub, chooseInt_natCast, Nat.choose_succ_succ (3 * m + 4) m,
      choose_three_mul_add_four_succ m]
    push_cast
    ring

/-- Natural-number form of the $i = 1$ identity for $a \ge 1$:
$\binom{3a + 1}{a + 1} - \binom{3a + 2}{a} = \binom{3a + 1}{a - 1}$. -/
theorem choose_three_mul_add_one_sub_nat {a : ℕ} (ha : 1 ≤ a) :
    (3 * a + 1).choose (a + 1) - (3 * a + 2).choose a = (3 * a + 1).choose (a - 1) := by
  have hint := choose_three_mul_add_one_sub a
  have hcast : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by omega
  rw [hcast, chooseInt_natCast] at hint
  omega

end ChooseIntAndCaseOne

section CoeffCAndTable

/-- Difference coefficients
$c_k(i) = \binom{i + k}{2k} + \binom{i + k - 1}{2k - 1} - \binom{i}{k} \in \mathbb{Z}$
for $i, k \in \mathbb{N}$. -/
def coeffC (i k : ℕ) : ℤ :=
  ((i + k).choose (2 * k) : ℤ) + chooseInt (i + k - 1) (2 * (k : ℤ) - 1) - (i.choose k : ℤ)

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (i k : ℕ) :
    coeffC i k =
      ((i + k).choose (2 * k) : ℤ) + chooseInt (i + k - 1) (2 * (k : ℤ) - 1) -
        (i.choose k : ℤ) :=
  rfl

@[simp, grind =] theorem coeffC_zero_right (i : ℕ) : coeffC i 0 = 0 := by
  rw [coeffC_def, Int.natCast_zero, chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 1 < 0)]
  simp

/-- Vanishing of $c_k(i)$ whenever $i < k$. -/
theorem coeffC_of_gt {i k : ℕ} (h : i < k) : coeffC i k = 0 := by
  rw [coeffC_def, Nat.choose_eq_zero_of_lt (by omega : i + k < 2 * k),
    chooseInt_eq_zero_of_gt (by omega : ((i + k - 1 : ℕ) : ℤ) < 2 * (k : ℤ) - 1),
    Nat.choose_eq_zero_of_lt h]
  simp

/-- Expanded binomial form of $c_k(i)$ for $i, k \ge 1$:
$c_k(i) = \binom{i + k - 1}{2k} + 2 \binom{i + k - 1}{2k - 1} - \binom{i}{k}$. -/
theorem coeffC_eq_add_two_mul {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    coeffC i k =
      ((i + k - 1).choose (2 * k) : ℤ) + 2 * ((i + k - 1).choose (2 * k - 1) : ℤ) -
        (i.choose k : ℤ) := by
  have h1 : i + k = (i + k - 1) + 1 := by omega
  have h2 : 2 * k = (2 * k - 1) + 1 := by omega
  have hcast : 2 * (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by omega
  have hpascal :
      (i + k).choose (2 * k) =
        (i + k - 1).choose (2 * k - 1) + (i + k - 1).choose (2 * k) := by
    conv_lhs => rw [h1, h2]
    rw [Nat.choose_succ_succ', ← h2]
  rw [coeffC_def, hcast, chooseInt_natCast, hpascal]
  push_cast
  ring

private lemma ratCast_choose_add_chooseInt_eq {i k : ℕ} (hik : 0 < i + k) :
    ((((i + k).choose (2 * k) : ℤ) + chooseInt (i + k - 1) (2 * (k : ℤ) - 1) : ℤ) : ℚ) =
      ((i + 3 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) := by
  have hne : (i + k : ℚ) ≠ 0 := by exact_mod_cast hik.ne'
  cases k with
  | zero =>
    have hi0 : (i : ℚ) ≠ 0 := by simpa using hne
    rw [Int.natCast_zero, chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 1 < 0)]
    simp [div_self hi0]
  | succ m =>
    have hsub1 : i + (m + 1) - 1 = i + m := by omega
    have hsub2 : 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) := by omega
    have habs := Nat.add_one_mul_choose_eq (i + m) (2 * m + 1)
    have him : i + m + 1 = i + (m + 1) := by omega
    have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [him, h2m] at habs
    have habsQ :
        ((i + (m + 1) : ℕ) : ℚ) * ((i + m).choose (2 * m + 1) : ℚ) =
          ((i + (m + 1)).choose (2 * (m + 1)) : ℚ) * ((2 * (m + 1) : ℕ) : ℚ) := by
      exact_mod_cast habs
    rw [hsub1, hsub2, chooseInt_natCast]
    push_cast at habsQ hne ⊢
    field_simp [hne]
    linarith

/-- Contracted rational form of $c_k(i)$ for $i + k > 0$:
$c_k(i) = \frac{i + 3k}{i + k} \binom{i + k}{2k} - \binom{i}{k}$. -/
theorem ratCast_coeffC_eq {i k : ℕ} (hik : 0 < i + k) :
    (coeffC i k : ℚ) =
      ((i + 3 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) - (i.choose k : ℚ) := by
  rw [coeffC_def, Int.cast_sub, ratCast_choose_add_chooseInt_eq hik, Int.cast_natCast]

/-- Explicit verification of rows $i = 1, \dots, 8$ of the table of $c_k(i)$ for
$1 \le k \le i \le 8$. -/
theorem coeffC_table_rows :
    ((List.range 8).map fun r ↦ (List.range (r + 1)).map fun c ↦ coeffC (r + 1) (c + 1)) =
      [[1],
       [3, 1],
       [6, 6, 1],
       [10, 19, 9, 1],
       [15, 45, 39, 12, 1],
       [21, 90, 120, 66, 15, 1],
       [28, 161, 301, 250, 100, 18, 1],
       [36, 266, 658, 755, 450, 141, 21, 1]] := by
  decide

end CoeffCAndTable

section ChuVandermondeAndWZ

/-- Vandermonde–Chu expansion of $\binom{3a + 2i}{a}$:
$\binom{3a + 2i}{a} = \sum_{k = 0}^a \binom{i}{k} \binom{3a + i}{a - k}$. -/
theorem choose_three_mul_add_two_mul (a i : ℕ) :
    (3 * a + 2 * i).choose a =
      ∑ k ∈ Finset.range (a + 1), i.choose k * (3 * a + i).choose (a - k) := by
  have h := QAnalogue.qBinom_add_range (1 : ℕ) (3 * a + i) i a
  rw [show (3 * a + i) + i = 3 * a + 2 * i by omega, QAnalogue.qBinom_one_left, Nat.cast_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QAnalogue.qBinom_one_left, QAnalogue.qBinom_one_left, one_pow, mul_one, Nat.cast_id,
    Nat.cast_id, mul_comm]

/-- Unbounded `∑' k : ℕ` integer-lower-index form of the Chu–Vandermonde expansion of
$\binom{3a + 2i}{a}$. -/
theorem tsum_chooseInt_three_mul_add_two_mul (a i : ℕ) :
    (∑' k : ℕ, (i.choose k : ℤ) * chooseInt (3 * a + i) ((a : ℤ) - k)) =
      ((3 * a + 2 * i).choose a : ℤ) := by
  rw [tsum_eq_sum (s := Finset.range (a + 1))]
  · rw [choose_three_mul_add_two_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : (a : ℤ) - k = ((a - k : ℕ) : ℤ) := by omega
    rw [hsub, chooseInt_natCast, Nat.cast_mul]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [chooseInt_of_neg _ (by omega : (a : ℤ) - k < 0), mul_zero]

/-- Wilf–Zeilberger rational summand
$F(i, k) = \frac{i + 3k}{i + k}
\frac{\binom{i + k}{2k} \binom{3a + i}{a - k}}{\binom{3a + i}{a + i}}$
in $\mathbb{Q}$ for $a, i \in \mathbb{N}$ and $k \in \mathbb{Z}$, vanishing on $k < 0$ and when
$i + k = 0$. -/
def wzNatF (a i : ℕ) : ℤ → ℚ
  | Int.ofNat m =>
    if i + m = 0 then 0
    else
      ((i + 3 * m : ℚ) / (i + m : ℚ)) *
        (((i + m).choose (2 * m) : ℚ) * (chooseInt (3 * a + i) ((a : ℤ) - m) : ℚ)) /
        ((3 * a + i).choose (a + i) : ℚ)
  | Int.negSucc _ => 0

/-- Definitional unfolding of `wzNatF`. -/
theorem wzNatF_def (a i : ℕ) (k : ℤ) :
    wzNatF a i k =
      match k with
      | Int.ofNat m =>
        if i + m = 0 then 0
        else
          ((i + 3 * m : ℚ) / (i + m : ℚ)) *
            (((i + m).choose (2 * m) : ℚ) * (chooseInt (3 * a + i) ((a : ℤ) - m) : ℚ)) /
            ((3 * a + i).choose (a + i) : ℚ)
      | Int.negSucc _ => 0 := by
  cases k <;> rfl

/-- Wilf–Zeilberger rational certificate
$G(i, k) = -\frac{\binom{i + k - 1}{2k - 2} \binom{3a + i}{a - k}}{\binom{3a + i}{a + i}}$
in $\mathbb{Q}$ for $a, i \in \mathbb{N}$ and $k \in \mathbb{Z}$, vanishing for $k \le 0$. -/
def wzNatG (a i : ℕ) : ℤ → ℚ
  | Int.ofNat (m + 1) =>
    -(((i + m).choose (2 * m) : ℚ) * (chooseInt (3 * a + i) ((a : ℤ) - (m + 1)) : ℚ)) /
      ((3 * a + i).choose (a + i) : ℚ)
  | _ => 0

/-- Definitional unfolding of `wzNatG`. -/
theorem wzNatG_def (a i : ℕ) (k : ℤ) :
    wzNatG a i k =
      match k with
      | Int.ofNat (m + 1) =>
        -(((i + m).choose (2 * m) : ℚ) * (chooseInt (3 * a + i) ((a : ℤ) - (m + 1)) : ℚ)) /
          ((3 * a + i).choose (a + i) : ℚ)
      | _ => 0 := by
  rcases k with (_ | _) | _ <;> rfl

/-- Explicit formula for `wzNatF` on natural indices $m$ when $0 < i + m$. -/
theorem wzNatF_natCast {a i m : ℕ} (him : 0 < i + m) :
    wzNatF a i (m : ℤ) =
      ((i + 3 * m : ℚ) / (i + m : ℚ)) *
        (((i + m).choose (2 * m) : ℚ) * (chooseInt (3 * a + i) ((a : ℤ) - m) : ℚ)) /
        ((3 * a + i).choose (a + i) : ℚ) := by
  change (if i + m = 0 then 0 else _) = _
  rw [ite_eq_right (him.ne')]

/-- Vanishing of `wzNatF` on negative lower indices $k < 0$. -/
theorem wzNatF_of_neg (a i : ℕ) {k : ℤ} (hk : k < 0) : wzNatF a i k = 0 := by
  rcases k with m | m
  · exact absurd hk (not_lt_of_ge (Int.natCast_nonneg m))
  · rfl

/-- Explicit formula for `wzNatG` on natural indices $m$ in terms of `chooseInt`. -/
theorem wzNatG_natCast (a i m : ℕ) :
    wzNatG a i (m : ℤ) =
      -((chooseInt (i + m - 1) (2 * (m : ℤ) - 2) : ℚ) *
          (chooseInt (3 * a + i) ((a : ℤ) - m) : ℚ)) /
        ((3 * a + i).choose (a + i) : ℚ) := by
  cases m with
  | zero =>
    rw [Int.natCast_zero, chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 2 < 0)]
    simp [wzNatG]
  | succ r =>
    have h1 : i + (r + 1) - 1 = i + r := by omega
    have h2 : 2 * ((r + 1 : ℕ) : ℤ) - 2 = ((2 * r : ℕ) : ℤ) := by omega
    have h3 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
    change wzNatG a i (Int.ofNat (r + 1)) = _
    rw [wzNatG, h1, h2, chooseInt_natCast, Int.cast_natCast, h3]

/-- Vanishing of `wzNatG` on nonpositive indices $k \le 0$. -/
theorem wzNatG_of_nonpos (a i : ℕ) {k : ℤ} (hk : k ≤ 0) : wzNatG a i k = 0 := by
  rcases k with (_ | m) | m
  · rfl
  · exact absurd hk (not_le_of_gt (Int.ofNat_succ_pos m))
  · rfl

private lemma choose_mul_sub_two_mul_int (i m : ℕ) :
    ((i + m + 1 : ℤ) * ((i + m).choose (2 * m) : ℤ)) =
      (i + 1 - (m : ℤ)) * ((i + m + 1).choose (2 * m) : ℤ) := by
  rcases le_or_gt m i with hle | hgt
  · have h := Nat.choose_mul_succ_eq (i + m) (2 * m)
    have hsub : ((i + m + 1 - 2 * m : ℕ) : ℤ) = i + 1 - (m : ℤ) := by omega
    have hZ : (((i + m).choose (2 * m) * (i + m + 1) : ℕ) : ℤ) =
        (((i + m + 1).choose (2 * m) * (i + m + 1 - 2 * m) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast at hZ
    rw [hsub] at hZ
    linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
    · rw [Nat.choose_eq_zero_of_lt (by omega : i + (i + 1) < 2 * (i + 1))]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : i + m < 2 * m),
        Nat.choose_eq_zero_of_lt (by omega : i + m + 1 < 2 * m)]
      simp

private lemma chooseInt_two_mul_sub_two_mul_int {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    ((i + m + 1 : ℤ) * (i + m : ℤ)) * chooseInt (i + m - 1) (2 * (m : ℤ) - 2) =
      (2 * (m : ℤ) * (2 * (m : ℤ) - 1)) * ((i + m + 1).choose (2 * m) : ℤ) := by
  cases m with
  | zero =>
    rw [Int.natCast_zero, chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 2 < 0)]
    simp
  | succ r =>
    have h1 : i + (r + 1) - 1 = i + r := by omega
    have h2 : 2 * ((r + 1 : ℕ) : ℤ) - 2 = ((2 * r : ℕ) : ℤ) := by omega
    rw [h1, h2, chooseInt_natCast]
    have stepA := Nat.add_one_mul_choose_eq (i + r) (2 * r)
    have stepB := Nat.add_one_mul_choose_eq (i + r + 1) (2 * r + 1)
    have hA : ((i + r + 1 : ℕ) : ℤ) * ((i + r).choose (2 * r) : ℤ) =
        ((i + r + 1).choose (2 * r + 1) : ℤ) * (2 * (r : ℤ) + 1) := by
      exact_mod_cast stepA
    have hB : ((i + r + 2 : ℕ) : ℤ) * ((i + r + 1).choose (2 * r + 1) : ℤ) =
        ((i + r + 2).choose (2 * r + 2) : ℤ) * (2 * (r : ℤ) + 2) := by
      exact_mod_cast stepB
    have hrew1 : i + (r + 1) + 1 = i + r + 2 := by omega
    have hrew2 : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [hrew1, hrew2]
    push_cast at hA hB ⊢
    calc
      (i + (r + 1) + 1 : ℤ) * (i + (r + 1) : ℤ) * ((i + r).choose (2 * r) : ℤ)
        = (i + r + 2 : ℤ) * (((i + r + 1 : ℤ) * ((i + r).choose (2 * r) : ℤ))) := by ring
      _ = (((i + r + 2 : ℤ) * ((i + r + 1).choose (2 * r + 1) : ℤ))) * (2 * (r : ℤ) + 1) := by
            rw [hA]; ring
      _ = (2 * ((r : ℤ) + 1) * (2 * ((r : ℤ) + 1) - 1)) *
            ((i + r + 2).choose (2 * r + 2) : ℤ) := by
            rw [hB]; ring

private lemma chooseInt_three_mul_sub_succ {a i m : ℕ} (hm : m ≤ a) :
    ((2 * a + i + m + 1 : ℤ) * chooseInt (3 * a + i) ((a : ℤ) - ((m + 1 : ℕ) : ℤ))) =
      ((a : ℤ) - m) * ((3 * a + i).choose (a - m) : ℤ) := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [chooseInt_of_neg _ (by omega : (m : ℤ) - ((m + 1 : ℕ) : ℤ) < 0)]
    simp
  · have hcast : (a : ℤ) - ((m + 1 : ℕ) : ℤ) = ((a - m - 1 : ℕ) : ℤ) := by omega
    rw [hcast, chooseInt_natCast]
    have h := Nat.choose_succ_right_eq (3 * a + i) (a - m - 1)
    have hr1 : a - m - 1 + 1 = a - m := by omega
    have hr2 : 3 * a + i - (a - m - 1) = 2 * a + i + m + 1 := by omega
    rw [hr1, hr2] at h
    have hZ : (((3 * a + i).choose (a - m) * (a - m) : ℕ) : ℤ) =
        (((3 * a + i).choose (a - m - 1) * (2 * a + i + m + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    have hsub : ((a - m : ℕ) : ℤ) = (a : ℤ) - m := by omega
    push_cast at hZ
    rw [hsub] at hZ
    linarith

/-- **Wilf–Zeilberger discrete Stokes relation**: for $i \ge 1$ and all
$k \in \mathbb{Z}$, $F(i + 1, k) - F(i, k) = G(i, k + 1) - G(i, k)$. -/
theorem wzNatF_succ_sub_eq_wzNatG_succ_sub {a i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    wzNatF a (i + 1) k - wzNatF a i k = wzNatG a i (k + 1) - wzNatG a i k := by
  rcases lt_or_ge k 0 with hneg | h0
  · rw [wzNatF_of_neg _ _ hneg, wzNatF_of_neg _ _ hneg,
      wzNatG_of_nonpos _ _ (by omega : k + 1 ≤ 0), wzNatG_of_nonpos _ _ hneg.le, sub_self]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases lt_or_ge a m with hgt | hm
    · have hc1 : chooseInt (3 * a + (i + 1)) ((a : ℤ) - m) = 0 :=
        chooseInt_of_neg _ (by omega)
      have hc2 : chooseInt (3 * a + i) ((a : ℤ) - m) = 0 :=
        chooseInt_of_neg _ (by omega)
      have hc3 : chooseInt (3 * a + i) ((a : ℤ) - ((m + 1 : ℕ) : ℤ)) = 0 :=
        chooseInt_of_neg _ (by omega)
      have hkp1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      rw [wzNatF_natCast (by omega), wzNatF_natCast (by omega), hkp1, wzNatG_natCast,
        wzNatG_natCast, hc1, hc2, hc3]
      simp
    · have hkp1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hsub : (a : ℤ) - m = ((a - m : ℕ) : ℤ) := by omega
      have hm1_sub : i + (m + 1) - 1 = i + m := by omega
      have hm1_two : 2 * ((m + 1 : ℕ) : ℤ) - 2 = ((2 * m : ℕ) : ℤ) := by omega
      rw [wzNatF_natCast (by omega), wzNatF_natCast (by omega), hkp1, wzNatG_natCast,
        wzNatG_natCast, hsub, hm1_sub, hm1_two, chooseInt_natCast, chooseInt_natCast,
        chooseInt_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      have hden0_pos : 0 < (3 * a + i).choose (a + i) := Nat.choose_pos (by omega)
      have hden0 : ((3 * a + i).choose (a + i) : ℚ) ≠ 0 := by exact_mod_cast hden0_pos.ne'
      have him0 : (i + m : ℚ) ≠ 0 := by positivity
      have him1' : (i + m + 1 : ℚ) ≠ 0 := by positivity
      have him12 : ((i + m + 1 : ℚ) * (i + m : ℚ)) ≠ 0 := mul_ne_zero him1' him0
      have hai1 : (a + i + 1 : ℚ) ≠ 0 := by positivity
      have h2a : (2 * (a : ℚ) + i + m + 1) ≠ 0 := by positivity
      have h3a : (3 * (a : ℚ) + i + 1) ≠ 0 := by positivity
      have hden_rel :
          ((3 * a + i + 1 : ℚ) * ((3 * a + i).choose (a + i) : ℚ)) =
            ((a + i + 1 : ℚ) * ((3 * a + (i + 1)).choose (a + (i + 1)) : ℚ)) := by
        have h := Nat.add_one_mul_choose_eq (3 * a + i) (a + i)
        have h1 : 3 * a + i + 1 = 3 * a + (i + 1) := by omega
        have h2 : a + i + 1 = a + (i + 1) := by omega
        have hQ : ((3 * a + i + 1 : ℕ) : ℚ) * ((3 * a + i).choose (a + i) : ℚ) =
            ((3 * a + i + 1).choose (a + i + 1) : ℚ) * ((a + i + 1 : ℕ) : ℚ) := by
          exact_mod_cast h
        rw [h1, h2] at hQ
        push_cast at hQ ⊢
        linarith
      have hnum_rel :
          ((3 * a + i + 1 : ℚ) * ((3 * a + i).choose (a - m) : ℚ)) =
            ((2 * a + i + m + 1 : ℚ) * ((3 * a + (i + 1)).choose (a - m) : ℚ)) := by
        have h := Nat.choose_mul_succ_eq (3 * a + i) (a - m)
        have h1 : 3 * a + i + 1 - (a - m) = 2 * a + i + m + 1 := by omega
        have h2 : 3 * a + i + 1 = 3 * a + (i + 1) := by omega
        rw [h1, h2] at h
        have hQ : (((3 * a + i).choose (a - m) * (3 * a + (i + 1)) : ℕ) : ℚ) =
            (((3 * a + (i + 1)).choose (a - m) * (2 * a + i + m + 1) : ℕ) : ℚ) := by
          exact_mod_cast h
        push_cast at hQ ⊢
        linarith
      have hrel_im :
          ((i + m + 1 : ℚ) * ((i + m).choose (2 * m) : ℚ)) =
            (i + 1 - (m : ℚ)) * (((i + 1) + m).choose (2 * m) : ℚ) := by
        have hZ := choose_mul_sub_two_mul_int i m
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        rw [show i + m + 1 = (i + 1) + m by omega] at hQ
        push_cast at hQ ⊢
        linarith
      have hrel_im2 :
          ((i + m + 1 : ℚ) * (i + m : ℚ)) *
              (chooseInt (i + m - 1) (2 * (m : ℤ) - 2) : ℚ) =
            (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * (((i + 1) + m).choose (2 * m) : ℚ) := by
        have hZ := chooseInt_two_mul_sub_two_mul_int hi m
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        rw [show i + m + 1 = (i + 1) + m by omega] at hQ
        push_cast at hQ ⊢
        linarith
      have hrel_3a :
          (2 * a + i + m + 1 : ℚ) *
              (chooseInt (3 * a + i) ((a : ℤ) - ((m + 1 : ℕ) : ℤ)) : ℚ) =
            ((a : ℚ) - m) * ((3 * a + i).choose (a - m) : ℚ) := by
        have hZ := chooseInt_three_mul_sub_succ (i := i) hm
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        push_cast at hQ ⊢
        linarith
      have hN1 :
          ((3 * a + (i + 1)).choose (a - m) : ℚ) =
            ((3 * a + i + 1 : ℚ) * ((3 * a + i).choose (a - m) : ℚ)) /
              (2 * a + i + m + 1 : ℚ) := by
        apply (eq_div_iff h2a).mpr
        linarith [hnum_rel]
      have hD1 :
          ((3 * a + (i + 1)).choose (a + (i + 1)) : ℚ) =
            ((3 * a + i + 1 : ℚ) * ((3 * a + i).choose (a + i) : ℚ)) / (a + i + 1 : ℚ) := by
        apply (eq_div_iff hai1).mpr
        linarith [hden_rel]
      have him_eq :
          ((i + m).choose (2 * m) : ℚ) =
            ((i + 1 - (m : ℚ)) * (((i + 1) + m).choose (2 * m) : ℚ)) / (i + m + 1 : ℚ) := by
        apply (eq_div_iff him1').mpr
        linarith [hrel_im]
      have him2_eq :
          (chooseInt (i + m - 1) (2 * (m : ℤ) - 2) : ℚ) =
            ((2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * (((i + 1) + m).choose (2 * m) : ℚ)) /
              ((i + m + 1 : ℚ) * (i + m : ℚ)) := by
        apply (eq_div_iff him12).mpr
        linarith [hrel_im2]
      have h3a_eq :
          (chooseInt (3 * a + i) ((a : ℤ) - ((m + 1 : ℕ) : ℤ)) : ℚ) =
            (((a : ℚ) - m) * ((3 * a + i).choose (a - m) : ℚ)) / (2 * a + i + m + 1 : ℚ) := by
        apply (eq_div_iff h2a).mpr
        linarith [hrel_3a]
      rw [hN1, hD1, him_eq, him2_eq, h3a_eq]
      have him1_cast : ((i + 1 : ℕ) + m : ℚ) = (i : ℚ) + m + 1 := by push_cast; ring
      have him1_3 : ((i + 1 : ℕ) + 3 * m : ℚ) = (i : ℚ) + 1 + 3 * m := by push_cast; ring
      rw [him1_cast, him1_3]
      field_simp [him0, him1', hai1, h2a, h3a, hden0]
      ring

private lemma sum_wzNatF_one (a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), wzNatF a 1 (k : ℤ) = 1 := by
  have hden_pos : 0 < (3 * a + 1).choose (a + 1) := Nat.choose_pos (by omega)
  have hden : ((3 * a + 1).choose (a + 1) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  cases a with
  | zero =>
    rw [Finset.sum_range_one, wzNatF_natCast (by omega)]
    simp
  | succ m =>
    have hsub : Finset.Icc 0 1 ⊆ Finset.range (m + 1 + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hpair : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
      rw [hpair, Finset.sum_pair (by decide), wzNatF_natCast (by omega),
        wzNatF_natCast (by omega)]
      have hc0 : (((m + 1 : ℕ) : ℤ) - (0 : ℕ)) = ((m + 1 : ℕ) : ℤ) := by omega
      have hc1 : (((m + 1 : ℕ) : ℤ) - (1 : ℕ)) = (m : ℤ) := by omega
      rw [hc0, hc1, chooseInt_natCast, chooseInt_natCast]
      have h3m : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
      have hm2 : (m + 1) + 1 = m + 2 := by omega
      rw [h3m, hm2] at hden ⊢
      have hid := choose_three_mul_add_four_succ m
      have hidQ : ((3 * m + 4).choose (m + 2) : ℚ) =
          ((3 * m + 4).choose (m + 1) : ℚ) + 2 * ((3 * m + 4).choose m : ℚ) := by
        exact_mod_cast hid
      have h10 : ((1 + 0).choose (2 * 0) : ℚ) = 1 := by norm_num
      have h11 : ((1 + 1).choose (2 * 1) : ℚ) = 1 := by norm_num
      push_cast
      rw [h10, h11]
      have hlhs :
          ((1 + 3 * (0 : ℚ)) / (1 + 0) * (1 * ((3 * m + 4).choose (m + 1) : ℚ)) /
              ((3 * m + 4).choose (m + 2) : ℚ) +
            (1 + 3 * (1 : ℚ)) / (1 + 1) * (1 * ((3 * m + 4).choose m : ℚ)) /
              ((3 * m + 4).choose (m + 2) : ℚ)) =
            (((3 * m + 4).choose (m + 1) : ℚ) + 2 * ((3 * m + 4).choose m : ℚ)) /
              ((3 * m + 4).choose (m + 2) : ℚ) := by ring
      rw [hlhs, ← hidQ, div_self hden]
    · intro k hk hnot
      rw [Finset.mem_Icc] at hnot
      have hk2 : 2 ≤ k := by omega
      rw [wzNatF_natCast (by omega), Nat.choose_eq_zero_of_lt (by omega : 1 + k < 2 * k)]
      simp

/-- **Wilf–Zeilberger constant-sum evaluation**: for all $a \in \mathbb{N}$ and $i \ge 1$,
$\sum_{k = 0}^a F(i, k) = 1$. -/
theorem sum_wzNatF_eq_one {a i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range (a + 1), wzNatF a i (k : ℤ) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
  induction d with
  | zero => exact sum_wzNatF_one a
  | succ d ih =>
    have hstep :
        ∑ k ∈ Finset.range (a + 1), (wzNatF a (d + 2) (k : ℤ) - wzNatF a (d + 1) (k : ℤ)) =
          ∑ k ∈ Finset.range (a + 1),
            (wzNatG a (d + 1) (((k + 1 : ℕ) : ℤ)) - wzNatG a (d + 1) (k : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast]
      exact wzNatF_succ_sub_eq_wzNatG_succ_sub (Nat.succ_pos d) (k : ℤ)
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ wzNatG a (d + 1) (k : ℤ))] at hstep
    have hg0 : wzNatG a (d + 1) ((0 : ℕ) : ℤ) = 0 := wzNatG_of_nonpos a (d + 1) (by omega)
    have hga : wzNatG a (d + 1) ((a + 1 : ℕ) : ℤ) = 0 := by
      rw [wzNatG_natCast, chooseInt_of_neg _ (by omega : (a : ℤ) - ((a + 1 : ℕ) : ℤ) < 0)]
      simp
    rw [hg0, hga, sub_zero] at hstep
    linarith [ih (Nat.succ_pos d)]

/-- Unbounded integer-indexed sum $\sum_{k \in \mathbb{Z}} F(i, k) = 1$ for $i \ge 1$. -/
theorem tsum_wzNatF_eq_one {a i : ℕ} (hi : 1 ≤ i) :
    (∑' k : ℤ, wzNatF a i k) = 1 := by
  let S : Finset ℤ := (Finset.range (a + 1)).map ⟨Nat.cast, Int.ofNat_injective⟩
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_map]
    exact sum_wzNatF_eq_one hi
  · intro k hk
    rcases lt_or_ge k 0 with hneg | h0
    · exact wzNatF_of_neg a i hneg
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hm_gt : a < m := by
        by_contra hle
        apply hk
        simp only [S, Finset.mem_map, Finset.mem_range]
        exact ⟨m, by omega, rfl⟩
      rw [wzNatF_natCast (by omega), chooseInt_of_neg _ (by omega : (a : ℤ) - m < 0)]
      simp

/-- Rational expansion of $\binom{3a + i}{a + i}$ for $i \ge 1$:
$\binom{3a + i}{a + i} = \sum_{k = 0}^a \frac{i + 3k}{i + k} \binom{i + k}{2k}
\binom{3a + i}{a - k}$. -/
theorem ratCast_choose_three_mul_add_eq_sum {a i : ℕ} (hi : 1 ≤ i) :
    ((3 * a + i).choose (a + i) : ℚ) =
      ∑ k ∈ Finset.range (a + 1),
        ((i + 3 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) *
          ((3 * a + i).choose (a - k) : ℚ) := by
  have hsum := congrArg (· * ((3 * a + i).choose (a + i) : ℚ)) (sum_wzNatF_eq_one (a := a) hi)
  have hden_pos : 0 < (3 * a + i).choose (a + i) := Nat.choose_pos (by omega)
  have hden : ((3 * a + i).choose (a + i) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  rw [one_mul, Finset.sum_mul] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : (a : ℤ) - k = ((a - k : ℕ) : ℤ) := by omega
  rw [wzNatF_natCast (by omega), hsub, chooseInt_natCast, Int.cast_natCast,
    div_mul_cancel₀ _ hden]
  ring

/-- Unbounded `∑' k : ℕ` rational expansion of $\binom{3a + i}{a + i}$ for $i \ge 1$. -/
theorem tsum_ratCast_choose_three_mul_add {a i : ℕ} (hi : 1 ≤ i) :
    (∑' k : ℕ,
        ((i + 3 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) *
          (chooseInt (3 * a + i) ((a : ℤ) - k) : ℚ)) =
      ((3 * a + i).choose (a + i) : ℚ) := by
  rw [tsum_eq_sum (s := Finset.range (a + 1))]
  · rw [ratCast_choose_three_mul_add_eq_sum hi]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : (a : ℤ) - k = ((a - k : ℕ) : ℤ) := by omega
    rw [hsub, chooseInt_natCast, Int.cast_natCast]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [chooseInt_of_neg _ (by omega : (a : ℤ) - k < 0)]
    simp

/-- Integer binomial expansion of $\binom{3a + i}{a + i}$ valid for all $a, i \in \mathbb{N}$:
$\binom{3a + i}{a + i} = \sum_{k = 0}^a \bigl(\binom{i + k}{2k} + \binom{i + k - 1}{2k - 1}\bigr)
\binom{3a + i}{a - k}$. -/
theorem intCast_choose_three_mul_add_eq_sum (a i : ℕ) :
    ((3 * a + i).choose (a + i) : ℤ) =
      ∑ k ∈ Finset.range (a + 1),
        (((i + k).choose (2 * k) : ℤ) + chooseInt (i + k - 1) (2 * (k : ℤ) - 1)) *
          ((3 * a + i).choose (a - k) : ℤ) := by
  cases i with
  | zero =>
    rw [add_zero, add_zero, ← Finset.sum_subset (Finset.singleton_subset_iff.mpr
      (Finset.mem_range.mpr (Nat.zero_lt_succ a)))]
    · rw [Finset.sum_singleton, Int.natCast_zero,
        chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 1 < 0)]
      simp
    · intro k _ hk0
      have hk_pos : 1 ≤ k := by
        rw [Finset.mem_singleton] at hk0
        omega
      rw [zero_add, Nat.choose_eq_zero_of_lt (by omega : k < 2 * k),
        chooseInt_eq_zero_of_gt (by omega : ((k - 1 : ℕ) : ℤ) < 2 * (k : ℤ) - 1)]
      simp
  | succ d =>
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_natCast, ratCast_choose_three_mul_add_eq_sum (Nat.succ_pos d), Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_mul, ratCast_choose_add_chooseInt_eq (by omega : 0 < d + 1 + k),
      Int.cast_natCast]

/-- Unbounded `∑' k : ℕ` integer binomial expansion of $\binom{3a + i}{a + i}$ for all
$a, i \in \mathbb{N}$. -/
theorem tsum_intCast_choose_three_mul_add (a i : ℕ) :
    (∑' k : ℕ,
        (((i + k).choose (2 * k) : ℤ) + chooseInt (i + k - 1) (2 * (k : ℤ) - 1)) *
          chooseInt (3 * a + i) ((a : ℤ) - k)) =
      ((3 * a + i).choose (a + i) : ℤ) := by
  rw [tsum_eq_sum (s := Finset.range (a + 1))]
  · rw [intCast_choose_three_mul_add_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : (a : ℤ) - k = ((a - k : ℕ) : ℤ) := by omega
    rw [hsub, chooseInt_natCast]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [chooseInt_of_neg _ (by omega : (a : ℤ) - k < 0), mul_zero]

end ChuVandermondeAndWZ

section MainDifferenceAndPositivity

/-- Rational difference identity for $\binom{3a + i}{a + i} - \binom{3a + 2i}{a}$ when $i \ge 1$.
-/
theorem ratCast_choose_sub_choose_eq_sum {a i : ℕ} (hi : 1 ≤ i) :
    ((3 * a + i).choose (a + i) : ℚ) - ((3 * a + 2 * i).choose a : ℚ) =
      ∑ k ∈ Finset.Icc 1 a,
        (((i + 3 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) - (i.choose k : ℚ)) *
          ((3 * a + i).choose (a - k) : ℚ) := by
  have h1 := ratCast_choose_three_mul_add_eq_sum (a := a) hi
  have h2 := congrArg (Nat.cast (R := ℚ)) (choose_three_mul_add_two_mul a i)
  rw [Nat.cast_sum] at h2
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hsub : Finset.Icc 1 a ⊆ Finset.range (a + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul]
    ring
  · intro k hk hnot
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hnot
    obtain rfl : k = 0 := by omega
    have hi0 : (i : ℚ) ≠ 0 := by positivity
    simp [div_self hi0]

/-- Unbounded `∑' k : ℕ` rational difference identity for
$\binom{3a + i}{a + i} - \binom{3a + 2i}{a}$ when $i \ge 1$. -/
theorem tsum_ratCast_choose_sub_choose {a i : ℕ} (hi : 1 ≤ i) :
    (∑' k : ℕ,
        (((i + 3 * (k + 1) : ℚ) / (i + (k + 1) : ℚ)) *
            ((i + (k + 1)).choose (2 * (k + 1)) : ℚ) -
          (i.choose (k + 1) : ℚ)) *
          (chooseInt (3 * a + i) ((a : ℤ) - (k + 1)) : ℚ)) =
      ((3 * a + i).choose (a + i) : ℚ) - ((3 * a + 2 * i).choose a : ℚ) := by
  rw [tsum_eq_sum (s := Finset.range a), ratCast_choose_sub_choose_eq_sum hi]
  · refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hsub : (a : ℤ) - ((k : ℤ) + 1) = ((a - (k + 1) : ℕ) : ℤ) := by omega
      rw [hsub, chooseInt_natCast, Int.cast_natCast]
      push_cast
      rfl
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [chooseInt_of_neg _ (by omega : (a : ℤ) - (k + 1) < 0)]
    simp

/-- Support-trimmed integer expansion of $\binom{3a + i}{a + i} - \binom{3a + 2i}{a}$ in terms of
$c_k(i)$ for all $a, i \in \mathbb{N}$. -/
theorem intCast_choose_sub_choose_eq_sum_coeffC (a i : ℕ) :
    ((3 * a + i).choose (a + i) : ℤ) - ((3 * a + 2 * i).choose a : ℤ) =
      ∑ k ∈ Finset.Icc 1 (min a i), coeffC i k * ((3 * a + i).choose (a - k) : ℤ) := by
  have h1 := intCast_choose_three_mul_add_eq_sum a i
  have h2 := congrArg (Nat.cast (R := ℤ)) (choose_three_mul_add_two_mul a i)
  rw [Nat.cast_sum] at h2
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hsub : Finset.Icc 1 (min a i) ⊆ Finset.range (a + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, coeffC_def]
    ring
  · intro k hk hnot
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hnot
    rcases eq_or_ne k 0 with rfl | hne
    · rw [Int.natCast_zero, chooseInt_of_neg _ (by omega : 2 * (0 : ℤ) - 1 < 0)]
      simp
    · have hik : i < k := by omega
      have hc0 := coeffC_of_gt hik
      rw [coeffC_def] at hc0
      rw [Nat.cast_mul, ← sub_mul, hc0, zero_mul]

/-- First proof decomposition of $c_k(i)$ over $\mathbb{Q}$ for $i + k > 0$:
$c_k(i) = \frac{2k}{i + k} \binom{i + k}{2k} + \binom{i + k}{i - k} - \binom{i}{i - k}$. -/
theorem ratCast_coeffC_eq_two_mul_div_add {i k : ℕ} (hik : 0 < i + k) :
    (coeffC i k : ℚ) =
      ((2 * k : ℚ) / (i + k : ℚ)) * ((i + k).choose (2 * k) : ℚ) +
        (chooseInt (i + k) ((i : ℤ) - k) : ℚ) -
        (chooseInt i ((i : ℤ) - k) : ℚ) := by
  have hne : (i + k : ℚ) ≠ 0 := by exact_mod_cast hik.ne'
  have hs1 : ((i : ℤ) - k) = ((i + k : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) := by omega
  have hc1 : chooseInt (i + k) ((i : ℤ) - k) = ((i + k).choose (2 * k) : ℤ) := by
    rw [hs1, chooseInt_sub_self, chooseInt_natCast]
  have hc2 : chooseInt i ((i : ℤ) - k) = (i.choose k : ℤ) := by
    rw [chooseInt_sub_self, chooseInt_natCast]
  rw [ratCast_coeffC_eq hik, hc1, hc2, Int.cast_natCast, Int.cast_natCast]
  have hsplit : (i + 3 * k : ℚ) / (i + k : ℚ) = (2 * k : ℚ) / (i + k : ℚ) + 1 := by
    apply (div_eq_iff hne).mpr
    rw [add_mul, div_mul_cancel₀ _ hne, one_mul]
    ring
  rw [hsplit]
  ring

private lemma choose_cascade_aux {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    ∀ s : ℕ, 1 ≤ s →
      (i + s - 1).choose (k + s - 1) =
        i.choose k + ∑ r ∈ Finset.Ico 1 s, (i + r - 1).choose (k + r)
  | 0, hs => absurd hs (by omega)
  | 1, _ => by simp
  | s + 2, _ => by
    have ih := choose_cascade_aux hi hk (s + 1) (Nat.succ_pos s)
    have h1 : i + (s + 2) - 1 = (i + (s + 1) - 1) + 1 := by omega
    have h2 : k + (s + 2) - 1 = (k + (s + 1) - 1) + 1 := by omega
    have h3 : k + (s + 1) - 1 + 1 = k + (s + 1) := by omega
    rw [h1, h2, Nat.choose_succ_succ', h3, ih, Finset.sum_Ico_succ_top (Nat.succ_pos s),
      add_assoc]

/-- Cascading Pascal identity $\binom{i + k - 1}{2k - 1} = \binom{i}{k} +
\sum_{r = 1}^{k - 1} \binom{i + r - 1}{k + r}$ for all $i \in \mathbb{N}$ and $k \ge 1$. -/
theorem choose_add_sub_one_two_mul_sub_one {i k : ℕ} (hk : 1 ≤ k) :
    (i + k - 1).choose (2 * k - 1) =
      i.choose k + ∑ r ∈ Finset.Ico 1 k, (i + r - 1).choose (k + r) := by
  rcases eq_or_ne i 0 with rfl | hne
  · rw [zero_add, Nat.choose_eq_zero_of_lt (by omega : k - 1 < 2 * k - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 < k), zero_add]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    exact Nat.choose_eq_zero_of_lt (by omega)
  · have h := choose_cascade_aux (i := i) (k := k) (by omega) hk k hk
    rwa [show k + k - 1 = 2 * k - 1 by omega] at h

/-- Second proof decomposition of $c_k(i)$ as a manifestly nonnegative sum of binomial coefficients
for $k \ge 1$:
$c_k(i) = \binom{i + k}{2k} + \sum_{r = 0}^{k - 2} \binom{i + r}{k + 1 + r}$. -/
theorem coeffC_eq_choose_add_sum {i k : ℕ} (hk : 1 ≤ k) :
    coeffC i k =
      ((i + k).choose (2 * k) : ℤ) +
        ∑ r ∈ Finset.range (k - 1), ((i + r).choose (k + 1 + r) : ℤ) := by
  have hcast : 2 * (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by omega
  rw [coeffC_def, hcast, chooseInt_natCast, choose_add_sub_one_two_mul_sub_one hk, Nat.cast_add,
    Nat.cast_sum]
  have hreindex :
      (∑ r ∈ Finset.Ico 1 k, (((i + r - 1).choose (k + r) : ℕ) : ℤ)) =
        ∑ t ∈ Finset.range (k - 1), (((i + t).choose (k + 1 + t) : ℕ) : ℤ) := by
    symm
    refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Ico]
      omega
    · intro t₁ _ t₂ _ heq
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      have h1 : i + (t + 1) - 1 = i + t := by omega
      have h2 : k + (t + 1) = k + 1 + t := by omega
      rw [h1, h2]
  rw [hreindex]
  ring

/-- Nonnegativity of $c_k(i)$ for all $i, k \in \mathbb{N}$. -/
theorem coeffC_nonneg (i k : ℕ) : 0 ≤ coeffC i k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [coeffC_eq_choose_add_sum (Nat.succ_pos m)]
    exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Strict positivity of $c_k(i)$ whenever $1 \le k \le i$. -/
theorem coeffC_pos {i k : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) : 0 < coeffC i k := by
  rw [coeffC_eq_choose_add_sum hk]
  have h1 : (0 : ℤ) < ((i + k).choose (2 * k) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ i + k)
  have h2 : (0 : ℤ) ≤ ∑ r ∈ Finset.range (k - 1), ((i + r).choose (k + 1 + r) : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- Ordinary binomial inequality for the $\beta = 2$ specialization ($q = 1$):
$\binom{3a + 2i}{a} \le \binom{3a + i}{a + i}$ for all $a, i \in \mathbb{N}$. -/
theorem choose_three_mul_add_two_mul_le (a i : ℕ) :
    (3 * a + 2 * i).choose a ≤ (3 * a + i).choose (a + i) := by
  have hdiff := intCast_choose_sub_choose_eq_sum_coeffC a i
  have hnn : (0 : ℤ) ≤
      ∑ k ∈ Finset.Icc 1 (min a i), coeffC i k * ((3 * a + i).choose (a - k) : ℤ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeffC_nonneg i k) (Nat.cast_nonneg _)
  rw [← hdiff] at hnn
  omega

/-- Strict ordinary binomial inequality for $\beta = 2$ ($q = 1$) whenever $a, i \ge 1$:
$\binom{3a + 2i}{a} < \binom{3a + i}{a + i}$. -/
theorem choose_three_mul_add_two_mul_lt {a i : ℕ} (ha : 1 ≤ a) (hi : 1 ≤ i) :
    (3 * a + 2 * i).choose a < (3 * a + i).choose (a + i) := by
  have hdiff := intCast_choose_sub_choose_eq_sum_coeffC a i
  have hmem : 1 ∈ Finset.Icc 1 (min a i) := Finset.mem_Icc.mpr ⟨le_rfl, le_min ha hi⟩
  have hterm1 : (0 : ℤ) < coeffC i 1 * ((3 * a + i).choose (a - 1) : ℤ) :=
    mul_pos (coeffC_pos le_rfl hi)
      (by exact_mod_cast Nat.choose_pos (by omega : a - 1 ≤ 3 * a + i))
  have hle_sum :
      coeffC i 1 * ((3 * a + i).choose (a - 1) : ℤ) ≤
        ∑ k ∈ Finset.Icc 1 (min a i), coeffC i k * ((3 * a + i).choose (a - k) : ℤ) :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (coeffC_nonneg i k) (Nat.cast_nonneg _)) hmem
  have hpos : (0 : ℤ) < ((3 * a + i).choose (a + i) : ℤ) - ((3 * a + 2 * i).choose a : ℤ) := by
    linarith
  omega

end MainDifferenceAndPositivity

end Papers.arxiv_2304_03395
