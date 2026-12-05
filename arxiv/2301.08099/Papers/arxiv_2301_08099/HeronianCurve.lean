module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debopam Chakraborty, Vinodkumar Ghale,
   "Heronian elliptic curves and the size of the $2$-Selmer group", arXiv:2301.08099,
   https://arxiv.org/abs/2301.08099v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.SplitTwoSelmer
public import Mathlib.Data.Nat.PrimeFin
public import TauCeti.Algebra.Squarefree

import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Heronian Elliptic Curves, Torsion Image, and Normalized Selmer Coordinates

This module formalizes the foundational definitions and Section 2 reduction lemmas of
Chakraborty and Ghale (`arXiv:2301.08099v1`):

1. **Heronian elliptic curves**: the general Heronian elliptic curve
   $E : y^2 = x(x - n\tau)(x + n\tau^{-1})$ and its specialization at $\tau = n^{-1}$,
   $E_n : y^2 = x(x - 1)(x + n^2)$, modeled via `WeierstrassCurve.splitCubic` over $\mathbb{Q}$.
2. **Prime residue counters $\Omega_{k, n}$**: the count of prime factors of $n$ congruent to
   $k \pmod 8$.
3. **Rational $2$-torsion descent image and $2$-Selmer group**: explicit computation of the
   $4$-element image of $E_n(\mathbb{Q})_{\mathrm{tors}}$ under the $2$-descent map $\mu$, the
   $2$-Selmer group $S^{(2)}(E_n/\mathbb{Q})$ containing it, and the unique normalization of
   squarefree Selmer representatives $(b_1, b_2)$ satisfying $b_1 > 0$, $b_2 > 0$, and $2 \nmid b_2$
   ($n$ odd) or $q \nmid b_2$ ($n$ even).
4. **Joint denominator valuation dichotomy**: for any $l$-adic solution $(z_1, z_2, z_3)$ of the
   homogeneous space equations $b_1 z_1^2 - b_2 z_2^2 = 1$ and $b_1 z_1^2 - b_1 b_2 z_3^2 = -n^2$,
   either $v_l(z_1), v_l(z_2), v_l(z_3) \ge 0$, or there exists a common positive integer $k > 0$
   with $z_1, z_2, z_3 \ne 0$ and $v_l(z_1) = v_l(z_2) = v_l(z_3) = -k$.

## Main declarations

- `Papers.arxiv_2301_08099.generalHeronianCurve`, `Papers.arxiv_2301_08099.heronianCurve`,
  `Papers.arxiv_2301_08099.isElliptic_heronianCurve`: the general Heronian elliptic curve and
  the specialized curve $E_n : y^2 = x(x - 1)(x + n^2)$.
- `Papers.arxiv_2301_08099.primeModEightCount`, `Papers.arxiv_2301_08099.intPrimeModEightCount`:
  prime factor counts $\Omega_{k, n}$ modulo $8$.
- `Papers.arxiv_2301_08099.heronianTorsionSubgroup`,
  `Papers.arxiv_2301_08099.map_torsion_heronianCurve_eq`,
  `Papers.arxiv_2301_08099.card_heronianTorsionSubgroup`: exact $4$-element $2$-torsion image
  of $E_n(\mathbb{Q})_{\mathrm{tors}}$ under $\mu$.
- `Papers.arxiv_2301_08099.heronianSelmerGroup`,
  `Papers.arxiv_2301_08099.heronianSelmerGroup_mul_self`,
  `Papers.arxiv_2301_08099.heronianTorsionSubgroup_le_heronianSelmerGroup`: the $2$-Selmer group
  $S^{(2)}(E_n/\mathbb{Q})$ and its containment of the $2$-torsion image.
- `Papers.arxiv_2301_08099.IsNormalizedPair`,
  `Papers.arxiv_2301_08099.existsUnique_normalizedPair_coset`: unique normalized squarefree
  coset representatives modulo the rational $2$-torsion image.
- `Papers.arxiv_2301_08099.homogSol_padic_val_z₁_eq_z₂`,
  `Papers.arxiv_2301_08099.homogSol_padic_val_cases`: joint valuation dichotomy for $l$-adic
  solutions of the Heronian homogeneous space equations.

## Source correspondence

- `main.tex` (`arXiv:2301.08099v1`):
  - Section 1 (lines 141–142): `generalHeronianCurve`, `heronianCurve`, `primeModEightCount`.
  - Section 2, equations `\eqref{eq22}`–`\eqref{eq23}` & torsion image (lines 154–159):
    `heronianTorsionSubgroup`, `map_torsion_heronianCurve_eq`, `card_heronianTorsionSubgroup`,
    `heronianSelmerGroup`.
  - Section 2, Assumptions 1–2 (lines 166–168): `IsNormalizedPair`,
    `existsUnique_normalizedPair_coset`.
  - Section 2, Lemma 2.1 (, lines 160–165): `homogSol_padic_val_cases`.
-/

public section

namespace Papers.arxiv_2301_08099

open WeierstrassCurve PaperLib.WeierstrassCurve NumberField IsDedekindDomain

/-! ### Heronian elliptic curves and prime residue counts -/

/-- The general Heronian elliptic curve $E : y^2 = x(x - n\tau)(x + n\tau^{-1})$ over $\mathbb{Q}$
associated with a Heron triangle of area $n$ and half-angle tangent $\tau = \tan(\theta/2)$. -/
@[expose] noncomputable def generalHeronianCurve (n τ : ℚ) : WeierstrassCurve ℚ :=
  splitCubic 0 (n * τ) (-n * τ⁻¹)

/-- Definitional unfolding of `generalHeronianCurve`. -/
theorem generalHeronianCurve_def (n τ : ℚ) :
    generalHeronianCurve n τ = splitCubic 0 (n * τ) (-n * τ⁻¹) :=
  rfl

/-- The specialized Heronian elliptic curve $E_n : y^2 = x(x - 1)(x + n^2)$ over $\mathbb{Q}$
corresponding to $\tau = n^{-1}$ for a positive integer $n$. -/
@[expose] noncomputable def heronianCurve (n : ℕ) : WeierstrassCurve ℚ :=
  splitCubic 0 1 (-(n : ℚ) ^ 2)

/-- Definitional unfolding of `heronianCurve`. -/
theorem heronianCurve_def (n : ℕ) :
    heronianCurve n = splitCubic 0 1 (-(n : ℚ) ^ 2) :=
  rfl

/-- Specializing `generalHeronianCurve n τ` at $\tau = n^{-1}$ ($n \ne 0$) recovers
`heronianCurve n`. -/
theorem generalHeronianCurve_inv_eq {n : ℕ} (hn : n ≠ 0) :
    generalHeronianCurve (n : ℚ) (n : ℚ)⁻¹ = heronianCurve n := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [generalHeronianCurve_def, heronianCurve_def, mul_inv_cancel₀ hnq, inv_inv]
  congr 1; ring

/-- The three $2$-torsion roots $0, 1, -n^2$ of `heronianCurve n` are pairwise distinct when
`n ≠ 0`. -/
theorem heronianCurve_roots_ne {n : ℕ} (hn : n ≠ 0) :
    (0 : ℚ) ≠ 1 ∧ (0 : ℚ) ≠ -(n : ℚ) ^ 2 ∧ (1 : ℚ) ≠ -(n : ℚ) ^ 2 := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_ne_zero hnq
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- For any nonzero natural number $n$, `heronianCurve n` is elliptic over $\mathbb{Q}$. -/
theorem isElliptic_heronianCurve {n : ℕ} (hn : n ≠ 0) :
    (heronianCurve n).toAffine.IsElliptic := by
  obtain ⟨h12, h13, h23⟩ := heronianCurve_roots_ne hn
  rw [heronianCurve_def]
  exact isElliptic_splitCubic_of_ne (by simp) h12 h13 h23

/-- The number $\Omega_{k, n}$ of prime factors of $n$ congruent to $k \pmod 8$. -/
@[expose] def primeModEightCount (k n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ p % 8 = k).card

/-- Definitional unfolding of `primeModEightCount`. -/
theorem primeModEightCount_def (k n : ℕ) :
    primeModEightCount k n = (n.primeFactors.filter fun p ↦ p % 8 = k).card :=
  rfl

@[simp]
theorem primeModEightCount_zero (k : ℕ) : primeModEightCount k 0 = 0 := by
  simp [primeModEightCount_def]

@[simp]
theorem primeModEightCount_one (k : ℕ) : primeModEightCount k 1 = 0 := by
  simp [primeModEightCount_def]

/-- Additivity of $\Omega_{k, -}$ on coprime positive integers. -/
theorem primeModEightCount_mul_of_coprime {k a b : ℕ} (hab : Nat.Coprime a b) :
    primeModEightCount k (a * b) = primeModEightCount k a + primeModEightCount k b := by
  simp only [primeModEightCount_def, Nat.Coprime.primeFactors_mul hab, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hab.disjoint_primeFactors)

/-- For a prime $p$, $\Omega_{k, p}$ is $1$ if $p \equiv k \pmod 8$ and $0$ otherwise. -/
theorem primeModEightCount_prime (k p : ℕ) [hp : Fact p.Prime] :
    primeModEightCount k p = if p % 8 = k then 1 else 0 := by
  simp only [primeModEightCount_def, hp.out.primeFactors, Finset.filter_singleton]
  split_ifs with h <;> simp

/-- The number of prime factors of $|b|$ congruent to $k \pmod 8$ for an integer $b$. -/
@[expose] def intPrimeModEightCount (k : ℕ) (b : ℤ) : ℕ :=
  primeModEightCount k b.natAbs

/-- Definitional unfolding of `intPrimeModEightCount`. -/
theorem intPrimeModEightCount_def (k : ℕ) (b : ℤ) :
    intPrimeModEightCount k b = primeModEightCount k b.natAbs :=
  rfl

@[simp]
theorem intPrimeModEightCount_natCast (k n : ℕ) :
    intPrimeModEightCount k (n : ℤ) = primeModEightCount k n :=
  rfl

@[simp]
theorem intPrimeModEightCount_one (k : ℕ) : intPrimeModEightCount k 1 = 0 :=
  primeModEightCount_one k

/-- For a prime $p$, `intPrimeModEightCount k (p : ℤ)` is $1$ if $p \equiv k \pmod 8$ and $0$
otherwise. -/
theorem intPrimeModEightCount_prime (k p : ℕ) [Fact p.Prime] :
    intPrimeModEightCount k (p : ℤ) = if p % 8 = k then 1 else 0 :=
  primeModEightCount_prime k p

/-! ### Square-class pair helper and rational $2$-torsion image -/

/-- The element of `(splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M` represented by the nonzero
rational pair `(b₁, b₂)`. -/
@[expose] noncomputable def heronianPair (n : ℕ) (hn : n ≠ 0) {b₁ b₂ : ℚ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M :=
  let h := heronianCurve_roots_ne hn
  splitCubicPair 0 1 (-(n : ℚ) ^ 2) (by simp) h.1 h.2.1 h.2.2 hb₁ hb₂

/-- Definitional unfolding of `heronianPair`. -/
theorem heronianPair_def (n : ℕ) (hn : n ≠ 0) {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    heronianPair n hn hb₁ hb₂ =
      splitCubicPair 0 1 (-(n : ℚ) ^ 2) (by simp) (heronianCurve_roots_ne hn).1
        (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2 hb₁ hb₂ :=
  rfl

@[simp]
theorem heronianPair_one_one (n : ℕ) (hn : n ≠ 0) :
    heronianPair n hn one_ne_zero one_ne_zero = 1 :=
  splitCubicPair_one_one _ _ _ _ _ _ _

theorem heronianPair_mul (n : ℕ) (hn : n ≠ 0) {b₁ b₂ c₁ c₂ : ℚ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    heronianPair n hn hb₁ hb₂ * heronianPair n hn hc₁ hc₂ =
      heronianPair n hn (mul_ne_zero hb₁ hc₁) (mul_ne_zero hb₂ hc₂) :=
  splitCubicPair_mul _ _ _ _ _ _ _ hb₁ hb₂ hc₁ hc₂

theorem heronianPair_eq_iff (n : ℕ) (hn : n ≠ 0) {b₁ b₂ c₁ c₂ : ℚ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    heronianPair n hn hb₁ hb₂ = heronianPair n hn hc₁ hc₂ ↔
      IsSquare (b₁ * c₁) ∧ IsSquare (b₂ * c₂) :=
  splitCubicPair_eq_iff _ _ _ _ _ _ _ hb₁ hb₂ hc₁ hc₂

@[simp]
theorem heronianPair_eq_one_iff (n : ℕ) (hn : n ≠ 0) {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    heronianPair n hn hb₁ hb₂ = 1 ↔ IsSquare b₁ ∧ IsSquare b₂ :=
  splitCubicPair_eq_one_iff _ _ _ _ _ _ _ hb₁ hb₂

/-- The subgroup of `(splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M` generated by the rational
$2$-torsion images `[-1, -1]` and `[1, n^2 + 1]`. -/
@[expose] noncomputable def heronianTorsionSubgroup (n : ℕ) (hn : n ≠ 0) :
    Subgroup (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M :=
  Subgroup.closure
    {heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0),
     heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0) (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0)}

private lemma rat_not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

private lemma rat_not_isSquare_nat_sq_add_one {n : ℕ} (hn : n ≠ 0) :
    ¬ IsSquare ((n : ℚ) ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  have hsq : IsSquare (n ^ 2 + 1 : ℕ) := by
    have hq : ((n ^ 2 + 1 : ℕ) : ℚ) = r ^ 2 := by push_cast; linear_combination hr
    exact (Rat.isSquare_natCast_iff).mp ⟨r, by linear_combination hq⟩
  obtain ⟨m, hm⟩ := hsq
  simp only [sq] at hm
  have h1 : n < m := by
    by_contra hle; push Not at hle
    have := Nat.mul_self_le_mul_self hle
    omega
  have h2 : m < n + 1 := by
    by_contra hle; push Not at hle
    have hmul := Nat.mul_self_le_mul_self hle
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    omega
  omega

/-- Evaluation of `μX` at the three $2$-torsion roots `0`, `1`, and `-n^2` of `heronianCurve n`. -/
theorem heronianCurve_μX_roots {n : ℕ} (hn : n ≠ 0) :
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
        (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
          (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) 0 =
      heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0) ∧
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
        (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
          (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) 1 =
      heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0) (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0) ∧
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
        (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
          (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) (-(n : ℚ) ^ 2) =
      heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0)
        (neg_ne_zero.mpr (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0)) := by
  have h := heronianCurve_roots_ne hn
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · rw [μX_root₁ 0 1 (-(n : ℚ) ^ 2) (by simp) h.1 h.2.1 h.2.2,
      heronianPair_def, splitCubicPair_eq_iff]
    exact ⟨⟨n, by ring⟩, ⟨1, by ring⟩⟩
  · rw [μX_root₂ 0 1 (-(n : ℚ) ^ 2) (by simp) h.1 h.2.1 h.2.2,
      heronianPair_def, splitCubicPair_eq_iff]
    exact ⟨⟨1, by ring⟩, ⟨(n : ℚ) ^ 2 + 1, by ring⟩⟩
  · rw [μX_root₃ 0 1 (-(n : ℚ) ^ 2) (by simp) h.1 h.2.1 h.2.2,
      heronianPair_def, splitCubicPair_eq_iff]
    exact ⟨⟨n, by ring⟩, ⟨(n : ℚ) ^ 2 + 1, by ring⟩⟩

/-- None of the three nontrivial $2$-torsion points of `heronianCurve n` maps to `1` under `μ`. -/
theorem heronianCurve_μX_roots_ne_one {n : ℕ} (hn : n ≠ 0) :
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
      (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
        (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) 0 ≠ 1 ∧
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
      (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
        (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) 1 ≠ 1 ∧
    @Affine.μX ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _
      (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
        (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2) (-(n : ℚ) ^ 2) ≠ 1 := by
  obtain ⟨h0, h1, h2⟩ := heronianCurve_μX_roots hn
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h0, heronianPair_eq_one_iff] at h; exact rat_not_isSquare_neg_one h.1
  · intro h; rw [h1, heronianPair_eq_one_iff] at h; exact rat_not_isSquare_nat_sq_add_one hn h.2
  · intro h; rw [h2, heronianPair_eq_one_iff] at h; exact rat_not_isSquare_neg_one h.1

/-- The image of `(heronianCurve n)(ℚ)_tors` under `μ` equals `heronianTorsionSubgroup n hn`
and has cardinality `4`. -/
theorem map_torsion_heronianCurve_eq {n : ℕ} (hn : n ≠ 0) :
    (AddCommGroup.torsion (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.Point).toSubgroup.map
      (@Affine.μ ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _ _
        (isElliptic_splitCubic_of_ne (by simp) (heronianCurve_roots_ne hn).1
          (heronianCurve_roots_ne hn).2.1 (heronianCurve_roots_ne hn).2.2)) =
        heronianTorsionSubgroup n hn := by
  have h := heronianCurve_roots_ne hn
  obtain ⟨hμ0, hμ1, hμ2⟩ := heronianCurve_μX_roots_ne_one hn
  obtain ⟨hr0, hr1, _⟩ := heronianCurve_μX_roots hn
  have hmap := map_torsion_splitCubic_eq 0 1 (-(n : ℚ) ^ 2)
    (by simp) h.1 h.2.1 h.2.2 hμ0 hμ1 hμ2
  rw [heronianTorsionSubgroup, ← hr0, ← hr1]
  exact hmap

/-- The rational $2$-torsion descent subgroup `heronianTorsionSubgroup n hn` has cardinality `4`. -/
theorem card_heronianTorsionSubgroup {n : ℕ} (hn : n ≠ 0) :
    Nat.card (heronianTorsionSubgroup n hn) = 4 := by
  have h := heronianCurve_roots_ne hn
  obtain ⟨hμ0, hμ1, hμ2⟩ := heronianCurve_μX_roots_ne_one hn
  rw [← map_torsion_heronianCurve_eq hn]
  exact card_map_torsion_splitCubic 0 1 (-(n : ℚ) ^ 2)
    (by simp) h.1 h.2.1 h.2.2 hμ0 hμ1 hμ2

/-- Every element of `heronianTorsionSubgroup n hn` is one of the four classes
`1`, `[-1, -1]`, `[1, n^2 + 1]`, or `[-1, -(n^2 + 1)]`. -/
theorem mem_heronianTorsionSubgroup_iff {n : ℕ} (hn : n ≠ 0)
    (m : (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M) :
    m ∈ heronianTorsionSubgroup n hn ↔
      m = 1 ∨
      m = heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0) ∨
      m = heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0) (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0) ∨
      m = heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0)
        (neg_ne_zero.mpr (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0)) := by
  set g₁ := heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0)
  set g₂ := heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0) (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0)
  set g₃ := heronianPair n hn (by norm_num : (-1 : ℚ) ≠ 0)
    (neg_ne_zero.mpr (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0))
  have hg₁₂ : g₁ * g₂ = g₃ := by
    rw [heronianPair_mul, heronianPair_eq_iff]
    exact ⟨⟨1, by ring⟩, ⟨(n : ℚ) ^ 2 + 1, by ring⟩⟩
  have hg₂₁ : g₂ * g₁ = g₃ := by rw [mul_comm, hg₁₂]
  have hg₁₃ : g₁ * g₃ = g₂ := by
    rw [← hg₁₂, ← mul_assoc, Affine.M.mul_self, one_mul]
  have hg₃₁ : g₃ * g₁ = g₂ := by rw [mul_comm, hg₁₃]
  have hg₂₃ : g₂ * g₃ = g₁ := by
    rw [← hg₁₂, mul_comm g₁, ← mul_assoc, Affine.M.mul_self, one_mul]
  have hg₃₂ : g₃ * g₂ = g₁ := by rw [mul_comm, hg₂₃]
  have hsq : ∀ x : (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M, x * x = 1 := Affine.M.mul_self
  refine ⟨fun hm ↦ ?_, fun h ↦ ?_⟩
  · change m ∈ Subgroup.closure {g₁, g₂} at hm
    induction hm using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ ihx ihy =>
      rcases ihx with rfl | rfl | rfl | rfl
      · rwa [one_mul]
      · rcases ihy with rfl | rfl | rfl | rfl
        · rw [mul_one]; exact Or.inr (Or.inl rfl)
        · rw [hsq]; exact Or.inl rfl
        · rw [hg₁₂]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hg₁₃]; exact Or.inr (Or.inr (Or.inl rfl))
      · rcases ihy with rfl | rfl | rfl | rfl
        · rw [mul_one]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hg₂₁]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hsq]; exact Or.inl rfl
        · rw [hg₂₃]; exact Or.inr (Or.inl rfl)
      · rcases ihy with rfl | rfl | rfl | rfl
        · rw [mul_one]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hg₃₁]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hg₃₂]; exact Or.inr (Or.inl rfl)
        · rw [hsq]; exact Or.inl rfl
    | inv x _ ihx => rw [Affine.M.inv_eq_self]; exact ihx
  · rcases h with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Or.inl rfl)
    · exact Subgroup.subset_closure (Or.inr rfl)
    · rw [← hg₁₂]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))

/-! ### The $2$-Selmer group of $E_n$ -/

/-- The $2$-Selmer group $S^{(2)}(E_n/\mathbb{Q})$ as a subgroup of
`(splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M`. -/
@[expose] noncomputable def heronianSelmerGroup (n : ℕ) (hn : n ≠ 0) :
    Subgroup (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M :=
  @Affine.selmerGroup₂ ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine
    (isElliptic_heronianCurve hn)
    _ (𝓞 ℚ) _ _ _ _ _ (fun w : InfinitePlace ℚ ↦ w.Completion) _ _

/-- Definitional unfolding of `heronianSelmerGroup`. -/
theorem heronianSelmerGroup_def (n : ℕ) (hn : n ≠ 0) :
    heronianSelmerGroup n hn =
      @Affine.selmerGroup₂ ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine
        (isElliptic_heronianCurve hn)
        _ (𝓞 ℚ) _ _ _ _ _ (fun w : InfinitePlace ℚ ↦ w.Completion) _ _ :=
  rfl

/-- Every element of `heronianSelmerGroup n hn` has order dividing `2`. -/
theorem heronianSelmerGroup_mul_self {n : ℕ} (hn : n ≠ 0) (x : heronianSelmerGroup n hn) :
    x * x = 1 :=
  Subtype.ext (Affine.M.mul_self x.1)

/-- The rational $2$-torsion descent subgroup `heronianTorsionSubgroup n hn` is contained in
`heronianSelmerGroup n hn`. -/
theorem heronianTorsionSubgroup_le_heronianSelmerGroup {n : ℕ} (hn : n ≠ 0) :
    heronianTorsionSubgroup n hn ≤ heronianSelmerGroup n hn := by
  have : (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.IsElliptic := isElliptic_heronianCurve hn
  rw [← map_torsion_heronianCurve_eq hn]
  rintro _ ⟨P, -, rfl⟩
  refine (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun w : InfinitePlace ℚ ↦ w.Completion) ⟨P, ?_⟩
  exact congrArg (fun inst ↦ @Affine.μ ℚ _ (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine _ inst _ P)
    (Subsingleton.elim _ _)

/-! ### Normalized squarefree representatives modulo torsion -/

/-- A pair `(b₁, b₂)` of integers is normalized for `n` when `b₁ > 0`, `b₂ > 0`, both are
squarefree, `b₂` is odd if `n` is odd, and `q ∤ b₂` if `n` is even and `n^2 + 1 = q` with `q`
prime. -/
@[expose] def IsNormalizedPair (n : ℕ) (b₁ b₂ : ℤ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ Squarefree b₁ ∧ Squarefree b₂ ∧
    (Odd n → ¬ (2 : ℤ) ∣ b₂) ∧
    (Even n → ∀ q : ℕ, q.Prime → n ^ 2 + 1 = q → ¬ (q : ℤ) ∣ b₂)

/-- Definitional unfolding of `IsNormalizedPair`. -/
theorem isNormalizedPair_def (n : ℕ) (b₁ b₂ : ℤ) :
    IsNormalizedPair n b₁ b₂ ↔
      0 < b₁ ∧ 0 < b₂ ∧ Squarefree b₁ ∧ Squarefree b₂ ∧
        (Odd n → ¬ (2 : ℤ) ∣ b₂) ∧
        (Even n → ∀ q : ℕ, q.Prime → n ^ 2 + 1 = q → ¬ (q : ℤ) ∣ b₂) :=
  Iff.rfl

private lemma squarefree_part_pos_of_pos {a : ℤ} (ha : 0 < a) :
    ∃ (b : ℤ) (c : ℚ), 0 < b ∧ Squarefree b ∧ (a : ℚ) = (b : ℚ) * c ^ 2 := by
  obtain ⟨b, c, hb, _, hq⟩ := Rat.exists_squarefree_int_mul_sq (Int.cast_ne_zero.mpr ha.ne')
  have hbc : 0 < (b : ℚ) * c ^ 2 := hq ▸ (by exact_mod_cast ha)
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hbc
  have hbpos : 0 < b := by
    have : (0 : ℚ) < b := pos_of_mul_pos_left hbc (sq_nonneg c)
    exact_mod_cast this
  exact ⟨b, c, hbpos, hb, hq⟩

private lemma prime_dvd_squarefree_part_iff {p : ℕ} (hp : p.Prime) {a b : ℤ} {c : ℚ}
    (ha : a ≠ 0) (hb : Squarefree b) (hq : (a : ℚ) = (b : ℚ) * c ^ 2) :
    ((p : ℤ) ∣ b) ↔ Odd (padicValInt p a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : b ≠ 0 := hb.ne_zero
  have hc0 : c ≠ 0 := fun h0 ↦ ha (Int.cast_eq_zero.mp (by rw [hq, h0]; ring))
  have hval : padicValRat p (a : ℚ) = padicValRat p (b : ℚ) + 2 * padicValRat p c := by
    rw [hq, padicValRat.mul (Int.cast_ne_zero.mpr hb0) (pow_ne_zero 2 hc0),
      sq, padicValRat.mul hc0 hc0]
    ring
  rw [padicValRat.of_int, padicValRat.of_int] at hval
  by_cases hd : (p : ℤ) ∣ b
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hd⟩
    obtain ⟨k, rfl⟩ := hd
    have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hb0
    have hk : ¬ (p : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
      (Nat.prime_iff_prime_int.mp hp).not_isUnit (hb p ⟨m, by rw [hm]; ring⟩)
    rw [padicValInt.mul (Nat.cast_ne_zero.mpr hp.ne_zero) hk0,
      padicValInt.self hp.one_lt, padicValInt.eq_zero_of_not_dvd hk] at hval
    push_cast at hval
    exact ⟨(padicValRat p c).toNat, by omega⟩
  · refine ⟨fun h ↦ absurd h hd, fun hodd ↦ False.elim ?_⟩
    rw [padicValInt.eq_zero_of_not_dvd hd] at hval
    push_cast at hval
    obtain ⟨m, hm⟩ := hodd
    omega

/-- Every element of `ker(normM)` on `heronianCurve n` whose pair has matching signs (`b₁ * b₂ > 0`)
admits a **unique** normalized squarefree representative modulo `heronianTorsionSubgroup n hn`. -/
theorem existsUnique_normalizedPair_coset {n : ℕ} (hn : n ≠ 0)
    (hq_odd : Odd n → ∃ q : ℕ, q.Prime ∧ n ^ 2 + 1 = 2 * q)
    (hq_even : Even n → ∃ q : ℕ, q.Prime ∧ n ^ 2 + 1 = q)
    {b₁₀ b₂₀ : ℤ} (hb₁₀ : b₁₀ ≠ 0) (hb₂₀ : b₂₀ ≠ 0) (hsign : 0 < b₁₀ * b₂₀) :
    ∃! p : ℤ × ℤ, IsNormalizedPair n p.1 p.2 ∧
      ∃ (hb₁ : (p.1 : ℚ) ≠ 0) (hb₂ : (p.2 : ℚ) ≠ 0),
        heronianPair n hn hb₁ hb₂ *
          heronianPair n hn (Int.cast_ne_zero.mpr hb₁₀) (Int.cast_ne_zero.mpr hb₂₀) ∈
          heronianTorsionSubgroup n hn := by
  have hassoc (x y z : (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M) :
      (x * y) * (x * z) = y * z := by
    rw [mul_comm x y, mul_assoc y x, ← mul_assoc x x, Affine.M.mul_self, one_mul]
  have hpos_pair : ∃ (a₁ a₂ : ℤ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂),
      heronianPair n hn (Int.cast_ne_zero.mpr ha₁.ne') (Int.cast_ne_zero.mpr ha₂.ne') *
        heronianPair n hn (Int.cast_ne_zero.mpr hb₁₀) (Int.cast_ne_zero.mpr hb₂₀) ∈
        heronianTorsionSubgroup n hn := by
    rcases lt_or_gt_of_ne hb₁₀ with h1n | h1p
    · have h2n : b₂₀ < 0 := by nlinarith
      refine ⟨-b₁₀, -b₂₀, neg_pos.mpr h1n, neg_pos.mpr h2n, ?_⟩
      rw [heronianPair_mul, mem_heronianTorsionSubgroup_iff]
      right; left; rw [heronianPair_eq_iff]
      exact ⟨⟨b₁₀, by push_cast; ring⟩, ⟨b₂₀, by push_cast; ring⟩⟩
    · have h2p : 0 < b₂₀ := pos_of_mul_pos_right hsign h1p.le
      refine ⟨b₁₀, b₂₀, h1p, h2p, ?_⟩
      rw [heronianPair_mul, mem_heronianTorsionSubgroup_iff]
      left; rw [heronianPair_eq_one_iff]
      exact ⟨⟨b₁₀, by ring⟩, ⟨b₂₀, by ring⟩⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_mem⟩ := hpos_pair
  obtain ⟨c₁, u₁, hc₁, hsf₁, hq₁⟩ := squarefree_part_pos_of_pos ha₁
  obtain ⟨c₂, u₂, hc₂, hsf₂, hq₂⟩ := squarefree_part_pos_of_pos ha₂
  have hc_eq : heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne') (Int.cast_ne_zero.mpr hc₂.ne') =
      heronianPair n hn (Int.cast_ne_zero.mpr ha₁.ne') (Int.cast_ne_zero.mpr ha₂.ne') := by
    rw [heronianPair_eq_iff]
    exact ⟨⟨c₁ * u₁, by rw [hq₁]; ring⟩, ⟨c₂ * u₂, by rw [hq₂]; ring⟩⟩
  have hex : ∃ p : ℤ × ℤ, IsNormalizedPair n p.1 p.2 ∧
      ∃ (hb₁ : (p.1 : ℚ) ≠ 0) (hb₂ : (p.2 : ℚ) ≠ 0),
        heronianPair n hn hb₁ hb₂ *
          heronianPair n hn (Int.cast_ne_zero.mpr hb₁₀) (Int.cast_ne_zero.mpr hb₂₀) ∈
          heronianTorsionSubgroup n hn := by
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨q, hq_prime, hq_eq⟩ := hq_even heven
      have : Fact q.Prime := ⟨hq_prime⟩
      by_cases hdq : (q : ℤ) ∣ c₂
      · obtain ⟨d₂, v₂, hd₂, hsf_d₂, hqd₂⟩ :=
          squarefree_part_pos_of_pos (mul_pos (Int.natCast_pos.mpr hq_prime.pos) hc₂)
        have hndq : ¬ (q : ℤ) ∣ d₂ := by
          rw [prime_dvd_squarefree_part_iff hq_prime
            (mul_pos (Int.natCast_pos.mpr hq_prime.pos) hc₂).ne' hsf_d₂ hqd₂,
            Nat.not_odd_iff_even]
          rw [padicValInt.mul (Nat.cast_ne_zero.mpr hq_prime.ne_zero) hc₂.ne',
            padicValInt.self hq_prime.one_lt]
          obtain ⟨k, rfl⟩ := hdq
          have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hc₂
          have hnk : ¬ (q : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
            (Nat.prime_iff_prime_int.mp hq_prime).not_isUnit (hsf₂ q ⟨m, by rw [hm]; ring⟩)
          rw [padicValInt.mul (Nat.cast_ne_zero.mpr hq_prime.ne_zero) hk0,
            padicValInt.self hq_prime.one_lt, padicValInt.eq_zero_of_not_dvd hnk]
          exact ⟨1, rfl⟩
        refine ⟨(c₁, d₂), ⟨hc₁, hd₂, hsf₁, hsf_d₂,
            fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr heven),
            fun _ q' hq' hq'eq ↦ ?_⟩,
          Int.cast_ne_zero.mpr hc₁.ne', Int.cast_ne_zero.mpr hd₂.ne', ?_⟩
        · have : q' = q := by omega
          exact this ▸ hndq
        · have hstep : heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
              (Int.cast_ne_zero.mpr hd₂.ne') *
              heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne') (Int.cast_ne_zero.mpr hc₂.ne') =
              heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0)
                (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0) := by
            rw [heronianPair_mul, heronianPair_eq_iff]
            refine ⟨⟨c₁, by ring⟩, ⟨d₂ * v₂, ?_⟩⟩
            have hqcast : ((n : ℚ) ^ 2 + 1) = (q : ℚ) := by exact_mod_cast hq_eq
            rw [hqcast]; push_cast at hqd₂
            calc ((d₂ : ℚ) * (c₂ : ℚ)) * (q : ℚ) = (d₂ : ℚ) * ((q : ℚ) * (c₂ : ℚ)) := by ring
              _ = (d₂ : ℚ) * ((d₂ : ℚ) * v₂ ^ 2) := by rw [hqd₂]
              _ = (d₂ * v₂) * (d₂ * v₂) := by ring
          have hmem_step : heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
              (Int.cast_ne_zero.mpr hd₂.ne') *
              heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne') (Int.cast_ne_zero.mpr hc₂.ne') ∈
              heronianTorsionSubgroup n hn := by
            rw [hstep, mem_heronianTorsionSubgroup_iff]; exact Or.inr (Or.inr (Or.inl rfl))
          have hprod := Subgroup.mul_mem _ hmem_step ha_mem
          rw [mul_comm (heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
            (Int.cast_ne_zero.mpr hd₂.ne')), ← hc_eq, hassoc] at hprod
          exact hprod
      · refine ⟨(c₁, c₂), ⟨hc₁, hc₂, hsf₁, hsf₂,
            fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr heven),
            fun _ q' hq' hq'eq ↦ ?_⟩,
          Int.cast_ne_zero.mpr hc₁.ne', Int.cast_ne_zero.mpr hc₂.ne', ?_⟩
        · have : q' = q := by omega
          exact this ▸ hdq
        · simpa [hc_eq] using ha_mem
    · by_cases hd2 : (2 : ℤ) ∣ c₂
      · obtain ⟨q, hq_prime, hq_eq⟩ := hq_odd hodd
        have hnd2q : ¬ (2 : ℤ) ∣ (q : ℤ) := by
          obtain ⟨m, rfl⟩ := hodd
          have hq_val : q = 2 * m ^ 2 + 2 * m + 1 := by
            have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
            omega
          omega
        obtain ⟨d₂, v₂, hd₂, hsf_d₂, hqd₂⟩ :=
          squarefree_part_pos_of_pos
            (mul_pos (mul_pos (by norm_num : (0 : ℤ) < 2) (Int.natCast_pos.mpr hq_prime.pos)) hc₂)
        have hnd2 : ¬ (2 : ℤ) ∣ d₂ := by
          change ¬ ((2 : ℕ) : ℤ) ∣ d₂
          rw [prime_dvd_squarefree_part_iff Nat.prime_two
            (mul_pos (mul_pos (by norm_num : (0 : ℤ) < 2)
              (Int.natCast_pos.mpr hq_prime.pos)) hc₂).ne' hsf_d₂ hqd₂,
            Nat.not_odd_iff_even]
          have h2v : padicValInt 2 2 = 1 := padicValInt.self (p := 2) (by norm_num)
          have hqne0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          rw [padicValInt.mul (mul_ne_zero (by norm_num) hqne0) hc₂.ne',
            padicValInt.mul (by norm_num) hqne0,
            h2v, padicValInt.eq_zero_of_not_dvd hnd2q]
          obtain ⟨k, rfl⟩ := hd2
          have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hc₂
          have hnk : ¬ (2 : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
            (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit (hsf₂ 2 ⟨m, by rw [hm]; ring⟩)
          rw [padicValInt.mul (by norm_num) hk0, h2v,
            padicValInt.eq_zero_of_not_dvd hnk]
          exact ⟨1, rfl⟩
        refine ⟨(c₁, d₂), ⟨hc₁, hd₂, hsf₁, hsf_d₂, fun _ ↦ hnd2,
          fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd)⟩,
          Int.cast_ne_zero.mpr hc₁.ne', Int.cast_ne_zero.mpr hd₂.ne', ?_⟩
        have hstep : heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
            (Int.cast_ne_zero.mpr hd₂.ne') *
            heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne') (Int.cast_ne_zero.mpr hc₂.ne') =
            heronianPair n hn (one_ne_zero : (1 : ℚ) ≠ 0)
              (by positivity : (n : ℚ) ^ 2 + 1 ≠ 0) := by
          rw [heronianPair_mul, heronianPair_eq_iff]
          refine ⟨⟨c₁, by ring⟩, ⟨d₂ * v₂, ?_⟩⟩
          have hqcast : ((n : ℚ) ^ 2 + 1) = 2 * (q : ℚ) := by exact_mod_cast hq_eq
          rw [hqcast]; push_cast at hqd₂
          calc ((d₂ : ℚ) * (c₂ : ℚ)) * (2 * (q : ℚ)) =
                (d₂ : ℚ) * (2 * (q : ℚ) * (c₂ : ℚ)) := by ring
            _ = (d₂ : ℚ) * ((d₂ : ℚ) * v₂ ^ 2) := by rw [hqd₂]
            _ = (d₂ * v₂) * (d₂ * v₂) := by ring
        have hmem_step : heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
            (Int.cast_ne_zero.mpr hd₂.ne') *
            heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne') (Int.cast_ne_zero.mpr hc₂.ne') ∈
            heronianTorsionSubgroup n hn := by
          rw [hstep, mem_heronianTorsionSubgroup_iff]; exact Or.inr (Or.inr (Or.inl rfl))
        have hprod := Subgroup.mul_mem _ hmem_step ha_mem
        rw [mul_comm (heronianPair n hn (Int.cast_ne_zero.mpr hc₁.ne')
          (Int.cast_ne_zero.mpr hd₂.ne')), ← hc_eq, hassoc] at hprod
        exact hprod
      · refine ⟨(c₁, c₂), ⟨hc₁, hc₂, hsf₁, hsf₂, fun _ ↦ hd2,
          fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd)⟩,
          Int.cast_ne_zero.mpr hc₁.ne', Int.cast_ne_zero.mpr hc₂.ne', ?_⟩
        simpa [hc_eq] using ha_mem
  obtain ⟨⟨p₁, p₂⟩, hp_norm, hp₁0, hp₂0, hp_mem⟩ := hex
  refine ⟨(p₁, p₂), ⟨hp_norm, hp₁0, hp₂0, hp_mem⟩, ?_⟩
  rintro ⟨r₁, r₂⟩ ⟨hr_norm, hr₁0, hr₂0, hr_mem⟩
  have hprod_mem : heronianPair n hn hr₁0 hr₂0 * heronianPair n hn hp₁0 hp₂0 ∈
      heronianTorsionSubgroup n hn := by
    have h1 : (heronianPair n hn
          (Int.cast_ne_zero.mpr hb₁₀) (Int.cast_ne_zero.mpr hb₂₀) *
          heronianPair n hn hr₁0 hr₂0) *
        (heronianPair n hn
          (Int.cast_ne_zero.mpr hb₁₀) (Int.cast_ne_zero.mpr hb₂₀) *
          heronianPair n hn hp₁0 hp₂0) ∈
        heronianTorsionSubgroup n hn := by
      rw [mul_comm (heronianPair n hn (Int.cast_ne_zero.mpr hb₁₀) _),
        mul_comm (heronianPair n hn (Int.cast_ne_zero.mpr hb₁₀) _)]
      exact Subgroup.mul_mem _ hr_mem hp_mem
    rwa [hassoc] at h1
  rw [heronianPair_mul, mem_heronianTorsionSubgroup_iff] at hprod_mem
  have hsq_eq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hsfa : Squarefree a) (hsfb : Squarefree b)
      (hsq : IsSquare ((a : ℚ) * (b : ℚ))) : a = b := by
    obtain ⟨m, hm⟩ := (Rat.isSquare_intCast_iff).mp
      (by exact_mod_cast hsq : IsSquare ((a * b : ℤ) : ℚ))
    have ha_nat : Squarefree a.natAbs := Int.squarefree_natAbs.mpr hsfa
    have hb_nat : Squarefree b.natAbs := Int.squarefree_natAbs.mpr hsfb
    have hmul_nat : a.natAbs * b.natAbs = m.natAbs ^ 2 := by
      zify [abs_of_pos ha, abs_of_pos hb]; rw [sq_abs]; linear_combination hm
    have hdvd_nat : ∀ x y k : ℕ, Squarefree x → x * y = k ^ 2 → x ∣ y := by
      intro x
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        intro y k hx hxy
        rcases eq_or_ne x 1 with rfl | hx1
        · exact one_dvd y
        · have hx0 : x ≠ 0 := hx.ne_zero
          let p := x.minFac
          have hp : p.Prime := Nat.minFac_prime hx1
          have hpx : p ∣ x := Nat.minFac_dvd x
          obtain ⟨x', hx_eq⟩ := hpx
          have hpk : p ∣ k := hp.dvd_of_dvd_pow (by rw [← hxy, hx_eq]; exact ⟨x' * y, by ring⟩)
          obtain ⟨k', rfl⟩ := hpk
          have hxy' : x' * y = p * k' ^ 2 := by
            have hmul : p * (x' * y) = p * (p * k' ^ 2) := by
              calc p * (x' * y) = (p * x') * y := by ring
                _ = x * y := by rw [← hx_eq]
                _ = (p * k') ^ 2 := hxy
                _ = p * (p * k' ^ 2) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
          have hpy : p ∣ y := by
            rcases hp.dvd_mul.mp (⟨k' ^ 2, hxy'⟩ : p ∣ x' * y) with hpx' | hpy
            · obtain ⟨v, rfl⟩ := hpx'
              exact False.elim (hp.not_isUnit (hx p ⟨v, by rw [hx_eq]; ring⟩))
            · exact hpy
          obtain ⟨y', rfl⟩ := hpy
          have hx'y' : x' * y' = k' ^ 2 := by
            have hmul : p * (x' * y') = p * k' ^ 2 := by
              calc p * (x' * y') = x' * (p * y') := by ring
                _ = p * k' ^ 2 := hxy'
            exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
          have hx'sf : Squarefree x' := fun d hd ↦ hx d (hx_eq ▸ dvd_mul_of_dvd_right hd p)
          have hx'lt : x' < x := by
            have hx'0 : x' ≠ 0 := fun h0 ↦ hx0 (by rw [hx_eq, h0, mul_zero])
            rw [hx_eq]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hx'0) hp.one_lt
          rw [hx_eq]
          exact mul_dvd_mul_left p (ih x' hx'lt y' k' hx'sf hx'y')
    have heq_nat : a.natAbs = b.natAbs :=
      Nat.dvd_antisymm (hdvd_nat a.natAbs b.natAbs m.natAbs ha_nat hmul_nat)
        (hdvd_nat b.natAbs a.natAbs m.natAbs hb_nat (mul_comm a.natAbs b.natAbs ▸ hmul_nat))
    omega
  obtain ⟨hr₁pos, hr₂pos, hrsf₁, hrsf₂, hr_odd, hr_even⟩ := hr_norm
  obtain ⟨hp₁pos, hp₂pos, hpsf₁, hpsf₂, hp_odd, hp_even⟩ := hp_norm
  simp only at hr₁pos hr₂pos hrsf₁ hrsf₂ hr_odd hr_even hp₁pos hp₂pos hpsf₁ hpsf₂ hp_odd hp_even
  rcases hprod_mem with h | h | h | h
  · rw [heronianPair_eq_one_iff] at h
    exact Prod.ext (hsq_eq hr₁pos hp₁pos hrsf₁ hpsf₁ h.1) (hsq_eq hr₂pos hp₂pos hrsf₂ hpsf₂ h.2)
  · rw [heronianPair_eq_iff] at h
    simp only at h
    exfalso
    obtain ⟨u, hu⟩ := h.1
    have : (0 : ℚ) < (r₁ : ℚ) * (p₁ : ℚ) := by positivity
    have : 0 ≤ u * u := mul_self_nonneg u
    linarith
  · rw [heronianPair_eq_iff] at h
    simp only at h
    exfalso
    obtain ⟨u, hu⟩ := h.2
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨q, hq_prime, hq_eq⟩ := hq_even heven
      have hqcast : ((n : ℚ) ^ 2 + 1) = (q : ℚ) := by exact_mod_cast hq_eq
      rw [hqcast] at hu
      obtain ⟨m, hm⟩ := (Rat.isSquare_intCast_iff).mp
        (⟨u, by push_cast; exact hu⟩ : IsSquare ((r₂ * p₂ * q : ℤ) : ℚ))
      have hqdvd : (q : ℤ) ∣ m ^ 2 := ⟨r₂ * p₂, by linarith⟩
      have hqm : (q : ℤ) ∣ m := (Nat.prime_iff_prime_int.mp hq_prime).dvd_of_dvd_pow hqdvd
      obtain ⟨k, rfl⟩ := hqm
      have hq2 : (q : ℤ) ∣ r₂ * p₂ := ⟨k ^ 2, by nlinarith [hq_prime.pos]⟩
      rcases (Nat.prime_iff_prime_int.mp hq_prime).dvd_or_dvd hq2 with hq_r | hq_p
      · exact hr_even heven q hq_prime hq_eq hq_r
      · exact hp_even heven q hq_prime hq_eq hq_p
    · obtain ⟨q, hq_prime, hq_eq⟩ := hq_odd hodd
      have hqcast : ((n : ℚ) ^ 2 + 1) = 2 * (q : ℚ) := by exact_mod_cast hq_eq
      rw [hqcast] at hu
      obtain ⟨m, hm⟩ := (Rat.isSquare_intCast_iff).mp
        (⟨u, by push_cast; exact hu⟩ : IsSquare ((r₂ * p₂ * (2 * q) : ℤ) : ℚ))
      have h2dvd : (2 : ℤ) ∣ m ^ 2 := ⟨r₂ * p₂ * q, by linarith⟩
      have h2m : (2 : ℤ) ∣ m := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2dvd
      obtain ⟨k, rfl⟩ := h2m
      have h2rp : (2 : ℤ) ∣ r₂ * p₂ * q := ⟨k ^ 2, by linarith⟩
      have hnd2q : ¬ (2 : ℤ) ∣ (q : ℤ) := by
        obtain ⟨m, rfl⟩ := hodd
        have hq_val : q = 2 * m ^ 2 + 2 * m + 1 := by
          have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
          omega
        omega
      have h2rp' : (2 : ℤ) ∣ r₂ * p₂ :=
        ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2rp).resolve_right hnd2q
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2rp' with h2r | h2p
      · exact hr_odd hodd h2r
      · exact hp_odd hodd h2p
  · rw [heronianPair_eq_iff] at h
    simp only at h
    exfalso
    obtain ⟨u, hu⟩ := h.1
    have : (0 : ℚ) < (r₁ : ℚ) * (p₁ : ℚ) := by positivity
    have : 0 ≤ u * u := mul_self_nonneg u
    linarith

/-! ### Joint valuation dichotomy for $l$-adic homogeneous space solutions -/

private lemma padic_norm_eq_one_or_inv_of_squarefree {l : ℕ} [hp : Fact l.Prime]
    {b : ℤ} (hsf : Squarefree b) :
    ‖(b : ℚ_[l])‖ = 1 ∨ ‖(b : ℚ_[l])‖ = (l : ℝ)⁻¹ := by
  by_cases hd : (l : ℤ) ∣ b
  · right
    obtain ⟨k, rfl⟩ := hd
    have hk : ¬ (l : ℤ) ∣ k := fun ⟨m, hm⟩ ↦
      (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hsf l ⟨m, by rw [hm]; ring⟩)
    have hk1 : ‖(k : ℚ_[l])‖ = 1 :=
      (PadicInt.norm_def (z := (k : ℤ_[l]))).symm.trans
        (PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hk))
    push_cast; rw [norm_mul, Padic.norm_p, hk1, mul_one]
  · left
    exact (PadicInt.norm_def (z := (b : ℤ_[l]))).symm.trans
      (PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hd))

/-- Whenever `z₁ ≠ 0` and `z₁.valuation < 0` for a solution `(z₁, z₂, z₃)` in `ℚ_[l]` of the
Heronian homogeneous space equations with squarefree `b₁, b₂`, we have `z₂ ≠ 0` and
`z₂.valuation = z₁.valuation`. -/
theorem homogSol_padic_val_z₁_eq_z₂ {l n : ℕ} [hp : Fact l.Prime] {b₁ b₂ : ℤ}
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂) {z₁ z₂ z₃ : ℚ_[l]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) b₁ b₂ z₁ z₂ z₃)
    (hz₁0 : z₁ ≠ 0) (hz₁neg : z₁.valuation < 0) :
    z₂ ≠ 0 ∧ z₂.valuation = z₁.valuation := by
  have h1 : (b₁ : ℚ_[l]) * z₁ ^ 2 - (b₂ : ℚ_[l]) * z₂ ^ 2 = 1 := by
    simpa using ((splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol).1
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.out.one_lt
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hzpow_sq (m : ℤ) : ((l : ℝ) ^ m) ^ 2 = (l : ℝ) ^ (m * 2) := by
    rw [← zpow_natCast ((l : ℝ) ^ m) 2, ← zpow_mul]; norm_cast
  have hgt1 : 1 < ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ := by
    rw [norm_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₁0, hzpow_sq]
    rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₁ with h | h
    · rw [h, one_mul, ← zpow_zero (l : ℝ)]
      exact (zpow_right_strictMono₀ hl1) (by omega)
    · rw [h, ← zpow_neg_one, ← zpow_add₀ hl0, ← zpow_zero (l : ℝ)]
      exact (zpow_right_strictMono₀ hl1) (by omega)
  have hz₂0 : z₂ ≠ 0 := by
    intro h0; rw [h0] at h1; norm_num at h1
    have : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ = 1 := by rw [h1, norm_one]
    linarith
  refine ⟨hz₂0, ?_⟩
  have heq_norm : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ = ‖(b₂ : ℚ_[l]) * z₂ ^ 2‖ := by
    have hdiff : ‖(b₁ : ℚ_[l]) * z₁ ^ 2 + -((b₂ : ℚ_[l]) * z₂ ^ 2)‖ = 1 := by
      rw [← sub_eq_add_neg, h1, norm_one]
    by_contra hne
    have hne' : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ≠ ‖-((b₂ : ℚ_[l]) * z₂ ^ 2)‖ := by rwa [norm_neg]
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne'
    rw [hdiff] at hmax
    have hle : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ≤ 1 :=
      (le_max_left ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ‖-((b₂ : ℚ_[l]) * z₂ ^ 2)‖).trans_eq hmax.symm
    linarith
  rw [norm_mul, norm_pow, norm_mul, norm_pow,
    Padic.norm_eq_zpow_neg_valuation hz₁0, Padic.norm_eq_zpow_neg_valuation hz₂0,
    hzpow_sq, hzpow_sq] at heq_norm
  rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₁ with h₁ | h₁ <;>
    rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₂ with h₂ | h₂
  · rw [h₁, h₂, one_mul, one_mul] at heq_norm
    have := (zpow_right_strictMono₀ hl1).injective heq_norm; omega
  · rw [h₁, h₂, one_mul, ← zpow_neg_one, ← zpow_add₀ hl0] at heq_norm
    have := (zpow_right_strictMono₀ hl1).injective heq_norm; omega
  · rw [h₁, h₂, one_mul, ← zpow_neg_one, ← zpow_add₀ hl0] at heq_norm
    have := (zpow_right_strictMono₀ hl1).injective heq_norm; omega
  · rw [h₁, h₂, ← zpow_neg_one, ← zpow_add₀ hl0, ← zpow_add₀ hl0] at heq_norm
    have := (zpow_right_strictMono₀ hl1).injective heq_norm; omega

/-- Joint $l$-adic valuation dichotomy for any solution `(z₁, z₂, z₃)` in `ℚ_[l]` (`l` prime) to
the Heronian homogeneous space equations `b₁ * z₁^2 - b₂ * z₂^2 = 1` and
`b₁ * z₁^2 - b₁ * b₂ * z₃^2 = -n^2` with `b₁, b₂` squarefree integers: either all three
coordinates have nonnegative $l$-adic valuation, or all three are nonzero with the same negative
valuation `-k` (`0 < k`). -/
theorem homogSol_padic_val_cases (l n : ℕ) [hp : Fact l.Prime] {b₁ b₂ : ℤ}
    (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂) {z₁ z₂ z₃ : ℚ_[l]}
    (hsol : SplitCubicHomogSol (0 : ℚ_[l]) 1 (-(n : ℚ_[l]) ^ 2) b₁ b₂ z₁ z₂ z₃) :
    (0 ≤ z₁.valuation ∧ 0 ≤ z₂.valuation ∧ 0 ≤ z₃.valuation) ∨
    (∃ k : ℕ, 0 < k ∧ z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₃ ≠ 0 ∧
      z₁.valuation = -(k : ℤ) ∧ z₂.valuation = -(k : ℤ) ∧ z₃.valuation = -(k : ℤ)) := by
  obtain ⟨h1, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
  simp only [sub_zero] at h1 h2
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.out.one_lt
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hzpow_sq (m : ℤ) : ((l : ℝ) ^ m) ^ 2 = (l : ℝ) ^ (m * 2) := by
    rw [← zpow_natCast ((l : ℝ) ^ m) 2, ← zpow_mul]; norm_cast
  have hn_le1 : ‖(n : ℚ_[l]) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    have h1n : ‖(n : ℚ_[l])‖ ≤ 1 :=
      (PadicInt.norm_def (z := (n : ℤ_[l]))).symm.trans_le (PadicInt.norm_le_one _)
    nlinarith [norm_nonneg (n : ℚ_[l])]
  by_cases hneg : z₁ ≠ 0 ∧ z₁.valuation < 0
  · obtain ⟨hz₁0, hz₁neg⟩ := hneg
    obtain ⟨hz₂0, hz₂val⟩ := homogSol_padic_val_z₁_eq_z₂ hb₁ hb₂ hsol hz₁0 hz₁neg
    have hgt1 : 1 < ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ := by
      rw [norm_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₁0, hzpow_sq]
      rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₁ with h | h
      · rw [h, one_mul, ← zpow_zero (l : ℝ)]
        exact (zpow_right_strictMono₀ hl1) (by omega)
      · rw [h, ← zpow_neg_one, ← zpow_add₀ hl0, ← zpow_zero (l : ℝ)]
        exact (zpow_right_strictMono₀ hl1) (by omega)
    have h3_eq : (b₁ : ℚ_[l]) * (b₂ : ℚ_[l]) * z₃ ^ 2 =
        (b₁ : ℚ_[l]) * z₁ ^ 2 + (n : ℚ_[l]) ^ 2 := by
      linear_combination -h2
    have h3_norm : ‖(b₁ : ℚ_[l]) * (b₂ : ℚ_[l]) * z₃ ^ 2‖ = ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ := by
      rw [h3_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith),
        max_eq_left (by linarith)]
    have hz₃0 : z₃ ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        norm_zero] at h3_norm
      linarith
    have hb₁_pos : 0 < ‖(b₁ : ℚ_[l])‖ := by
      rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₁ with h | h <;>
        rw [h] <;> positivity
    have h23_norm : ‖(b₂ : ℚ_[l]) * z₃ ^ 2‖ = ‖z₁ ^ 2‖ := by
      apply mul_left_cancel₀ hb₁_pos.ne'
      rw [← norm_mul, ← norm_mul, ← mul_assoc, h3_norm]
    rw [norm_mul, norm_pow, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₃0,
      Padic.norm_eq_zpow_neg_valuation hz₁0, hzpow_sq, hzpow_sq] at h23_norm
    have hz₃val : z₃.valuation = z₁.valuation := by
      rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₂ with h | h
      · rw [h, one_mul] at h23_norm
        have := (zpow_right_strictMono₀ hl1).injective h23_norm; omega
      · rw [h, ← zpow_neg_one, ← zpow_add₀ hl0] at h23_norm
        have := (zpow_right_strictMono₀ hl1).injective h23_norm; omega
    exact Or.inr ⟨(-z₁.valuation).toNat, by omega, hz₁0, hz₂0, hz₃0,
      by omega, by omega, by omega⟩
  · left
    have hz₁_val : 0 ≤ z₁.valuation := by
      rcases eq_or_ne z₁ 0 with rfl | hz₁0
      · simp
      · push Not at hneg; exact hneg hz₁0
    have hz₁_le1 : ‖z₁‖ ≤ 1 := by
      rcases eq_or_ne z₁ 0 with rfl | hz₁0
      · simp
      · rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (l : ℝ),
          (zpow_right_strictMono₀ hl1).le_iff_le]
        omega
    have hnot_both : ¬ (‖(b₁ : ℚ_[l])‖ = (l : ℝ)⁻¹ ∧ ‖(b₂ : ℚ_[l])‖ = (l : ℝ)⁻¹) := by
      rintro ⟨hb₁_inv, hb₂_inv⟩
      have hb₁z₁ : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ≤ (l : ℝ)⁻¹ := by
        rw [norm_mul, norm_pow, hb₁_inv]
        calc (l : ℝ)⁻¹ * ‖z₁‖ ^ 2 ≤ (l : ℝ)⁻¹ * 1 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₁_le1 2)
                (by positivity)
          _ = (l : ℝ)⁻¹ := by ring
      have hb₂z₂ : ‖(b₂ : ℚ_[l]) * z₂ ^ 2‖ = 1 := by
        have heq : (b₂ : ℚ_[l]) * z₂ ^ 2 = (b₁ : ℚ_[l]) * z₁ ^ 2 + -1 := by
          linear_combination -h1
        have hne : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ≠ ‖(-1 : ℚ_[l])‖ := by
          rw [norm_neg, norm_one]; linarith [inv_lt_one_of_one_lt₀ hl1]
        have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
        rw [← heq] at hmax
        rw [hmax, norm_neg, norm_one, max_eq_right (hb₁z₁.trans (inv_lt_one_of_one_lt₀ hl1).le)]
      rcases eq_or_ne z₂ 0 with rfl | hz₂0
      · simp at hb₂z₂
      · rw [norm_mul, norm_pow, hb₂_inv, Padic.norm_eq_zpow_neg_valuation hz₂0, hzpow_sq,
          ← zpow_neg_one, ← zpow_add₀ hl0, ← zpow_zero (l : ℝ)] at hb₂z₂
        have := (zpow_right_strictMono₀ hl1).injective hb₂z₂
        omega
    have hval_nonneg {c : ℚ_[l]} (hc : ‖c‖ = 1 ∨ ‖c‖ = (l : ℝ)⁻¹) {z : ℚ_[l]}
        (hle : ‖c * z ^ 2‖ ≤ 1) : 0 ≤ z.valuation := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · rw [norm_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hz0, hzpow_sq] at hle
        rcases hc with h1c | hinvc
        · rw [h1c, one_mul, ← zpow_zero (l : ℝ), (zpow_right_strictMono₀ hl1).le_iff_le] at hle
          omega
        · rw [hinvc, ← zpow_neg_one, ← zpow_add₀ hl0, ← zpow_zero (l : ℝ),
            (zpow_right_strictMono₀ hl1).le_iff_le] at hle
          omega
    have hb₁_le1 : ‖(b₁ : ℚ_[l])‖ ≤ 1 :=
      (PadicInt.norm_def (z := (b₁ : ℤ_[l]))).symm.trans_le (PadicInt.norm_le_one _)
    have hb₁z₁_le1 : ‖(b₁ : ℚ_[l]) * z₁ ^ 2‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      calc ‖(b₁ : ℚ_[l])‖ * ‖z₁‖ ^ 2 ≤ 1 * 1 ^ 2 :=
            mul_le_mul hb₁_le1 (pow_le_pow_left₀ (norm_nonneg _) hz₁_le1 2)
              (by positivity) (by norm_num)
        _ = 1 := by ring
    have hb₂z₂_le1 : ‖(b₂ : ℚ_[l]) * z₂ ^ 2‖ ≤ 1 := by
      have heq : (b₂ : ℚ_[l]) * z₂ ^ 2 = (b₁ : ℚ_[l]) * z₁ ^ 2 + -1 := by linear_combination -h1
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb₁z₁_le1 (by norm_num))
    have hb₁b₂z₃_le1 : ‖((b₁ : ℚ_[l]) * (b₂ : ℚ_[l])) * z₃ ^ 2‖ ≤ 1 := by
      have heq : ((b₁ : ℚ_[l]) * (b₂ : ℚ_[l])) * z₃ ^ 2 =
          (b₁ : ℚ_[l]) * z₁ ^ 2 + (n : ℚ_[l]) ^ 2 := by
        linear_combination -h2
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb₁z₁_le1 hn_le1)
    have hprod_norm : ‖(b₁ : ℚ_[l]) * (b₂ : ℚ_[l])‖ = 1 ∨
        ‖(b₁ : ℚ_[l]) * (b₂ : ℚ_[l])‖ = (l : ℝ)⁻¹ := by
      rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₁ with h₁ | h₁ <;>
        rcases padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₂ with h₂ | h₂
      · left; rw [norm_mul, h₁, h₂, mul_one]
      · right; rw [norm_mul, h₁, h₂, one_mul]
      · right; rw [norm_mul, h₁, h₂, mul_one]
      · exact False.elim (hnot_both ⟨h₁, h₂⟩)
    exact ⟨hz₁_val,
      hval_nonneg (padic_norm_eq_one_or_inv_of_squarefree (l := l) hb₂) hb₂z₂_le1,
      hval_nonneg hprod_norm hb₁b₂z₃_le1⟩

end Papers.arxiv_2301_08099
