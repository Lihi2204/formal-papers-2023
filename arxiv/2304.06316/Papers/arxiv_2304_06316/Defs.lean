module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generating Functions and Arithmetic Sums for the $k$-Crank of $k$-Colored Partitions

This module defines the canonical combinatorial, algebraic, and arithmetic objects underlying the
$k$-crank of $k$-colored partitions (`main.tex`,
`arXiv:2304.06316v1`) under standard Lean axioms:

1. **$k$-Colored Partition Counts and Combinatorial $k$-Crank**:
   - `Papers.«arxiv-2304.06316».coloredPartitionCount`: number $p_k(n)$ of $k$-colored partitions
     of $n$, defined as the cardinality of `Combinatorics.ColoredPartition (fun _ ↦ k) n`.
   - `Papers.«arxiv-2304.06316».kCrank`: combinatorial $k$-crank
     $\ell(\lambda^{(1)}) - \ell(\lambda^{(2)}) \in \mathbb{Z}$ of a $k$-colored partition
     ($k \ge 2$).

2. **Formal and Analytic $k$-Crank Generating Series (`\eqref{eq-ck}`, `\eqref{C-k-4v}`)**:
   - `Papers.«arxiv-2304.06316».kCrankFormalSeries`, `Papers.«arxiv-2304.06316».kCrankCount`,
     `Papers.«arxiv-2304.06316».kCrankModCount`: formal Laurent-power-series generating function in
     $(\mathbb{Z}[T; T^{-1}])\llbracket X \rrbracket$, integer coefficients $M_k(m, n) \in
     \mathbb{Z}$, and residue-class counts $M_k(a, c; n) = \sum_{m \equiv a \pmod c} M_k(m, n)$.
   - `Papers.«arxiv-2304.06316».kCrankGenSeries`, `Papers.«arxiv-2304.06316».kCrankAuxSeries`,
     `Papers.«arxiv-2304.06316».kCrankRootCoeff`: analytic generating series $C_k(x; q)$ built on
     `TauCeti.qPochhammerInf`, auxiliary Appell--Lerch series $C_k(a, b, c; e^{2\pi i \tau})$,
     root-of-unity Fourier coefficients $A_k(r; n)$, and cube-root evaluation
     $C_3(\omega; q) = (q^3; q^3)_\infty^{-1}$.

3. **Modular, Kloosterman, and Circle-Method Parameters**:
   - `Papers.«arxiv-2304.06316».modNegInv`, `Papers.«arxiv-2304.06316».reducedP1`,
     `Papers.«arxiv-2304.06316».reducedC1`, `Papers.«arxiv-2304.06316».paramL`,
     `Papers.«arxiv-2304.06316».coprimeResidues`, `Papers.«arxiv-2304.06316».dedekindOmega`,
     `Papers.«arxiv-2304.06316».sumB`, `Papers.«arxiv-2304.06316».sumD`,
     `Papers.«arxiv-2304.06316».sumA`, `Papers.«arxiv-2304.06316».deltaPlus`,
     `Papers.«arxiv-2304.06316».deltaMinus`, `Papers.«arxiv-2304.06316».mPlus`,
     `Papers.«arxiv-2304.06316».mMinus`, `Papers.«arxiv-2304.06316».deltaZero`,
     `Papers.«arxiv-2304.06316».muThree`, `Papers.«arxiv-2304.06316».thresholdMc`,
     `Papers.«arxiv-2304.06316».fareyLeftDenom`, `Papers.«arxiv-2304.06316».fareyRightDenom`.

## Main declarations

- `Papers.«arxiv-2304.06316».coloredPartitionCount`, `Papers.«arxiv-2304.06316».kCrank`
- `Papers.«arxiv-2304.06316».kCrankGenSeries`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_three_cubeRoot`,
  `Papers.«arxiv-2304.06316».kCrankAuxSeries`
- `Papers.«arxiv-2304.06316».pentagonalSeriesUnit`,
  `Papers.«arxiv-2304.06316».partLengthGenSeries`,
  `Papers.«arxiv-2304.06316».kCrankFormalSeries`, `Papers.«arxiv-2304.06316».kCrankCount`,
  `Papers.«arxiv-2304.06316».kCrankModCount`, `Papers.«arxiv-2304.06316».kCrankRootCoeff`
- `Papers.«arxiv-2304.06316».modNegInv`, `Papers.«arxiv-2304.06316».reducedP1`,
  `Papers.«arxiv-2304.06316».reducedC1`, `Papers.«arxiv-2304.06316».paramL`,
  `Papers.«arxiv-2304.06316».coprimeResidues`, `Papers.«arxiv-2304.06316».dedekindOmega`,
  `Papers.«arxiv-2304.06316».sumB`, `Papers.«arxiv-2304.06316».sumD`,
  `Papers.«arxiv-2304.06316».sumA`, `Papers.«arxiv-2304.06316».deltaPlus`,
  `Papers.«arxiv-2304.06316».deltaMinus`, `Papers.«arxiv-2304.06316».mPlus`,
  `Papers.«arxiv-2304.06316».mMinus`, `Papers.«arxiv-2304.06316».cast_mPlus_eq`,
  `Papers.«arxiv-2304.06316».cast_mMinus_eq`, `Papers.«arxiv-2304.06316».deltaZero`,
  `Papers.«arxiv-2304.06316».muThree`, `Papers.«arxiv-2304.06316».thresholdMc`,
  `Papers.«arxiv-2304.06316».fareyLeftDenom`, `Papers.«arxiv-2304.06316».fareyRightDenom`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\label{eq-ck}`: `Papers.«arxiv-2304.06316».kCrankGenSeries`,
    `Papers.«arxiv-2304.06316».kCrankFormalSeries`, `Papers.«arxiv-2304.06316».kCrankCount`.
  - `\label{delta+}`, `\label{delta-}`: `Papers.«arxiv-2304.06316».deltaPlus`,
    `Papers.«arxiv-2304.06316».deltaMinus`, `Papers.«arxiv-2304.06316».mPlus`,
    `Papers.«arxiv-2304.06316».mMinus`, `Papers.«arxiv-2304.06316».cast_mPlus_eq`,
    `Papers.«arxiv-2304.06316».cast_mMinus_eq`.
  - `\label{C-k-4v}`: `Papers.«arxiv-2304.06316».kCrankAuxSeries`.

-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators LaurentPolynomial PowerSeries PowerSeries.WithPiTopology Real Topology

/-! ### 1. $k$-Colored Partition Counts and Combinatorial $k$-Crank -/

/-- Number $p_k(n)$ of $k$-colored partitions of $n$, defined as the cardinality of the canonical
combinatorial carrier `Combinatorics.ColoredPartition (fun _ ↦ k) n`. -/
noncomputable def coloredPartitionCount (k n : ℕ) : ℕ :=
  Fintype.card (ColoredPartition (fun _ ↦ k) n)

/-- Definitional unfolding of `coloredPartitionCount`. -/
theorem coloredPartitionCount_def (k n : ℕ) :
    coloredPartitionCount k n = Fintype.card (ColoredPartition (fun _ ↦ k) n) := by rfl

/-- Bridge identifying `coloredPartitionCount k n` with `weightedPartitionCount (fun _ ↦ k) n`. -/
theorem coloredPartitionCount_eq_weightedPartitionCount (k n : ℕ) :
    coloredPartitionCount k n = weightedPartitionCount (fun _ ↦ k) n := by
  rw [coloredPartitionCount_def, card_coloredPartition]

@[simp]
theorem coloredPartitionCount_zero_right (k : ℕ) : coloredPartitionCount k 0 = 1 := by
  rw [coloredPartitionCount_eq_weightedPartitionCount, weightedPartitionCount_zero]

@[simp]
theorem coloredPartitionCount_zero_left (n : ℕ) :
    coloredPartitionCount 0 n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, coloredPartitionCount_def, Fintype.card_eq_zero_iff]
    refine ⟨fun Λ ↦ ?_⟩
    rcases Multiset.empty_or_exists_mem Λ.parts with hemp | ⟨p, hp⟩
    · have hsum := Λ.parts_sum
      rw [hemp] at hsum
      exact hn hsum.symm
    · exact Nat.not_lt_zero _ (Λ.parts_color hp)

/-- For $k = 1$, `coloredPartitionCount 1 n` equals the ordinary partition count `p(n)`. -/
theorem coloredPartitionCount_one_left (n : ℕ) :
    coloredPartitionCount 1 n = Fintype.card n.Partition := by
  rw [coloredPartitionCount_def]
  exact Fintype.card_congr (coloredPartitionConstOneEquiv n)

/-- Combinatorial $k$-crank $\ell(\lambda^{(1)}) - \ell(\lambda^{(2)}) \in \mathbb{Z}$ of a
$k$-colored partition $\Lambda$, equal to the number of parts of color $0$ minus the number of
parts of color $1$. -/
def kCrank {k n : ℕ} (Λ : ColoredPartition (fun _ ↦ k) n) : ℤ :=
  ((Λ.parts.filter fun p ↦ p.2 = 0).card : ℤ) - ((Λ.parts.filter fun p ↦ p.2 = 1).card : ℤ)

/-- Definitional unfolding of `kCrank`. -/
theorem kCrank_def {k n : ℕ} (Λ : ColoredPartition (fun _ ↦ k) n) :
    kCrank Λ =
      ((Λ.parts.filter fun p ↦ p.2 = 0).card : ℤ) -
        ((Λ.parts.filter fun p ↦ p.2 = 1).card : ℤ) := by rfl

@[simp]
theorem kCrank_empty (k : ℕ) : kCrank (ColoredPartition.empty (fun _ ↦ k)) = 0 := by
  simp [kCrank_def]

/-- The absolute value of the combinatorial $k$-crank of a $k$-colored partition of $n$ is at most
$n$. -/
theorem natAbs_kCrank_le {k n : ℕ} (Λ : ColoredPartition (fun _ ↦ k) n) :
    (kCrank Λ).natAbs ≤ n := by
  have hcard : Λ.parts.card ≤ n := by
    have h1 : Λ.parts.card = (Λ.parts.map fun _ ↦ (1 : ℕ)).sum := by simp
    have h2 : (Λ.parts.map fun _ ↦ (1 : ℕ)).sum ≤ (Λ.parts.map Prod.fst).sum :=
      Multiset.sum_map_le_sum_map _ _ fun _ hp ↦ Λ.parts_pos hp
    have hsum := Λ.parts_sum
    omega
  have hc0 : (Λ.parts.filter fun p ↦ p.2 = 0).card ≤ Λ.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hc1 : (Λ.parts.filter fun p ↦ p.2 = 1).card ≤ Λ.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  rw [kCrank_def]
  omega

/-! ### 2. Formal and Analytic $k$-Crank Generating Series -/

/-- Analytic $k$-crank generating function
$C_k(x; q) := \frac{(q; q)_\infty^{2 - k}}{(x q; q)_\infty (x^{-1} q; q)_\infty}$, built on
`TauCeti.qPochhammerInf`. -/
noncomputable def kCrankGenSeries (k : ℕ) (x q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf q q) ^ (2 - (k : ℤ)) /
    (TauCeti.qPochhammerInf (x * q) q * TauCeti.qPochhammerInf (x⁻¹ * q) q)

/-- Definitional unfolding of `kCrankGenSeries`. -/
theorem kCrankGenSeries_def (k : ℕ) (x q : ℂ) :
    kCrankGenSeries k x q =
      (TauCeti.qPochhammerInf q q) ^ (2 - (k : ℤ)) /
        (TauCeti.qPochhammerInf (x * q) q * TauCeti.qPochhammerInf (x⁻¹ * q) q) := by rfl

/-- Bridge expressing `kCrankGenSeries k x q` via `TauCeti.qTheta q x` when $x \ne 1$ and
$\|q\| < 1$. -/
theorem kCrankGenSeries_eq_div_qTheta (k : ℕ) {x q : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 1) :
    kCrankGenSeries k x q =
      (1 - x) * (TauCeti.qPochhammerInf q q) ^ (2 - (k : ℤ)) / TauCeti.qTheta q x := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [kCrankGenSeries_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq x,
    TauCeti.qPochhammerInf_eq_mul_shift hq x, mul_comm q x⁻¹]
  field_simp [hx1]

private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1))
      (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun n ↦ by ring)

/-- Exact evaluation $C_3(\omega; q) = (q^3; q^3)_\infty^{-1}$ at a primitive cube root of unity
$\omega$ ($\omega^2 + \omega + 1 = 0$) for $\|q\| < 1$. -/
theorem kCrankGenSeries_three_cubeRoot {ω q : ℂ} (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    kCrankGenSeries 3 ω q = (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))⁻¹ := by
  have hω1 : ω ≠ 1 := by rintro rfl; norm_num at hω
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  have hq3 : ‖q ^ 3‖ < 1 := by
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by decide : 3 ≠ 0)
  have hq0 : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq30 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  have hident := TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hq hω
  rw [← qPochhammerInf_self_eq_tprod hq, ← qPochhammerInf_self_eq_tprod hq3] at hident
  rw [kCrankGenSeries_eq_div_qTheta 3 hq hω1, show (2 - ((3 : ℕ) : ℤ)) = -1 by norm_num,
    zpow_neg_one]
  have htheta0 : TauCeti.qTheta q ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hident
    exact mul_ne_zero h1ω hq30 hident.symm
  rw [div_eq_iff htheta0]
  calc (1 - ω) * (TauCeti.qPochhammerInf q q)⁻¹
      = (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))⁻¹ *
          ((1 - ω) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) *
          (TauCeti.qPochhammerInf q q)⁻¹ := by field_simp [hq30]
    _ = (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))⁻¹ *
          (TauCeti.qTheta q ω * TauCeti.qPochhammerInf q q) *
          (TauCeti.qPochhammerInf q q)⁻¹ := by rw [hident]
    _ = (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3))⁻¹ * TauCeti.qTheta q ω := by field_simp [hq0]

/-- Auxiliary four-argument Appell--Lerch series
$C_k(a, b, c; e^{2\pi i \tau}) := \frac{i}{2 (q; q)_\infty^k} \sum_{m \in \mathbb{Z}}
\frac{(-1)^m e^{-\pi i a / c} e^{2\pi i (m(m+1)/2 + b/(2c)) \tau}}{1 - e^{-2\pi i a / c}
e^{2\pi i (m + b/c) \tau}}$ parametrized holomorphically by $\tau \in \mathbb{C}$ with
$q = e^{2\pi i \tau}$. -/
noncomputable def kCrankAuxSeries (k : ℕ) (a b c : ℝ) (τ : ℂ) : ℂ :=
  let q := Complex.exp (2 * Real.pi * Complex.I * τ)
  (Complex.I / (2 * TauCeti.qPochhammerInf q q ^ k)) *
    ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-Real.pi * Complex.I * (a : ℂ) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℂ) * ((m : ℂ) + 1)) / 2 + (b : ℂ) / (2 * (c : ℂ))) * τ) /
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + (b : ℂ) / (c : ℂ)) * τ))

/-- Definitional unfolding of `kCrankAuxSeries`. -/
theorem kCrankAuxSeries_def (k : ℕ) (a b c : ℝ) (τ : ℂ) :
    kCrankAuxSeries k a b c τ =
      (Complex.I / (2 * TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ k)) *
        ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-Real.pi * Complex.I * (a : ℂ) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((m : ℂ) * ((m : ℂ) + 1)) / 2 + (b : ℂ) / (2 * (c : ℂ))) * τ) /
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + (b : ℂ) / (c : ℂ)) * τ)) := by rfl

section FormalKCrank

/-- Unit $(1 - X)(1 - X^2)\cdots \in (\mathbb{Z}\llbracket X \rrbracket)^\times$ given by
`PowerSeries.pentagonalSeries ℤ` with explicit inverse `Nat.Partition.partitionSeries ℤ`. -/
noncomputable def pentagonalSeriesUnit : (PowerSeries ℤ)ˣ where
  val := PowerSeries.pentagonalSeries ℤ
  inv := Nat.Partition.partitionSeries ℤ
  val_inv := Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ
  inv_val := Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ

/-- Underlying formal power series of `pentagonalSeriesUnit`. -/
@[simp]
theorem val_pentagonalSeriesUnit :
    (pentagonalSeriesUnit : PowerSeries ℤ) = PowerSeries.pentagonalSeries ℤ := by rfl

/-- Underlying formal power series of `pentagonalSeriesUnit⁻¹`. -/
@[simp]
theorem val_inv_pentagonalSeriesUnit :
    ((pentagonalSeriesUnit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      Nat.Partition.partitionSeries ℤ := by rfl

/-- Formal generating series of part-counted partitions
$\sum_{n \ge 0} (\sum_{p \vdash n} w^{\ell(p)}) X^n$ over any commutative ring $R$. -/
noncomputable def partLengthGenSeries {R : Type*} [CommRing R] (w : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, w ^ p.parts.card

/-- Coefficient formula for `partLengthGenSeries`. -/
@[simp]
theorem coeff_partLengthGenSeries {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    (partLengthGenSeries w).coeff n = ∑ p : n.Partition, w ^ p.parts.card :=
  PowerSeries.coeff_mk _ _

/-- Formal two-variable generating series
$(X; X)_\infty^{2 - k} (T X; X)_\infty^{-1} (T^{-1} X; X)_\infty^{-1} \in
(\mathbb{Z}[T; T^{-1}])\llbracket X \rrbracket$ defining $M_k(m, n)$. -/
noncomputable def kCrankFormalSeries (k : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
      ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
    partLengthGenSeries (LaurentPolynomial.T 1) *
    partLengthGenSeries (LaurentPolynomial.T (-1))

/-- Definitional unfolding of `kCrankFormalSeries`. -/
theorem kCrankFormalSeries_def (k : ℕ) :
    kCrankFormalSeries k =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
          ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        partLengthGenSeries (LaurentPolynomial.T 1) *
        partLengthGenSeries (LaurentPolynomial.T (-1)) := by rfl

/-- Constant-term evaluation `(kCrankFormalSeries k).coeff 0 = 1`. -/
theorem kCrankFormalSeries_zero_coeff (k : ℕ) :
    (kCrankFormalSeries k).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, kCrankFormalSeries_def, map_mul, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]
  have hc0 :
      ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ).constantCoeff =
        1 := by
    let φ : (PowerSeries ℤ) →* ℤ := (PowerSeries.constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom
    have hp0 : (PowerSeries.pentagonalSeries ℤ).constantCoeff = 1 := by
      simpa using
        congrArg PowerSeries.constantCoeff (Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
    have hu0 : (Units.map φ pentagonalSeriesUnit : ℤˣ) = 1 := by
      ext; exact hp0
    have hz := congrArg (fun u : ℤˣ ↦ (u : ℤ))
      (map_zpow (Units.map φ) pentagonalSeriesUnit (2 - (k : ℤ))).symm
    rw [hu0, one_zpow] at hz
    exact hz.symm
  have hg0 (s : ℤ) :
      (partLengthGenSeries (LaurentPolynomial.T s : LaurentPolynomial ℤ)).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partLengthGenSeries, Fintype.sum_unique]
    have hcard : (default : (0 : ℕ).Partition).parts.card = 0 := by
      rw [Subsingleton.elim (default : (0 : ℕ).Partition) (Nat.Partition.indiscrete 0)]
      simp
    rw [hcard, pow_zero]
  rw [hc0, hg0, hg0, map_one, mul_one, mul_one]

/-- Integer $k$-crank coefficient $M_k(m, n) \in \mathbb{Z}$, defined as the coefficient of
$T^m X^n$ in `kCrankFormalSeries k`. -/
noncomputable def kCrankCount (k : ℕ) (m : ℤ) (n : ℕ) : ℤ :=
  ((kCrankFormalSeries k).coeff n).coeff m

/-- Definitional unfolding of `kCrankCount`. -/
theorem kCrankCount_def (k : ℕ) (m : ℤ) (n : ℕ) :
    kCrankCount k m n = ((kCrankFormalSeries k).coeff n).coeff m := by rfl

@[simp]
theorem kCrankCount_zero_right (k : ℕ) (m : ℤ) :
    kCrankCount k m 0 = if m = 0 then 1 else 0 := by
  rw [kCrankCount_def, kCrankFormalSeries_zero_coeff, ← LaurentPolynomial.T_zero,
    LaurentPolynomial.T_apply]
  by_cases hm : m = 0 <;> simp [hm, Ne.symm]

/-- Residue-class $k$-crank count $M_k(a, c; n) := \sum_{m \equiv a \pmod c} M_k(m, n) \in
\mathbb{Z}$, summed over the finite support $[-n, n]$ of `kCrankCount k · n`. -/
noncomputable def kCrankModCount (k : ℕ) (a : ℤ) (c : ℕ) (n : ℕ) : ℤ :=
  ∑ m ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun m ↦ m ≡ a [ZMOD (c : ℤ)]),
    kCrankCount k m n

/-- Definitional unfolding of `kCrankModCount`. -/
theorem kCrankModCount_def (k : ℕ) (a : ℤ) (c : ℕ) (n : ℕ) :
    kCrankModCount k a c n =
      ∑ m ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun m ↦ m ≡ a [ZMOD (c : ℤ)]),
        kCrankCount k m n := by rfl

/-- Periodicity $M_k(a', c; n) = M_k(a, c; n)$ whenever $a' \equiv a \pmod c$. -/
theorem kCrankModCount_congr (k : ℕ) {a₁ a₂ : ℤ} {c : ℕ} (h : a₁ ≡ a₂ [ZMOD (c : ℤ)]) (n : ℕ) :
    kCrankModCount k a₁ c n = kCrankModCount k a₂ c n := by
  rw [kCrankModCount_def, kCrankModCount_def]
  refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun hm ↦ hm.trans h, fun hm ↦ hm.trans h.symm⟩

/-- Fourier coefficient $A_k(r; n) := \sum_{m = -n}^n M_k(m, n) e^{2\pi i r m} \in \mathbb{C}$ of
$C_k(e^{2\pi i r}; q)$. -/
noncomputable def kCrankRootCoeff (k : ℕ) (r : ℝ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    (kCrankCount k m n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ))

/-- Definitional unfolding of `kCrankRootCoeff`. -/
theorem kCrankRootCoeff_def (k : ℕ) (r : ℝ) (n : ℕ) :
    kCrankRootCoeff k r n =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (kCrankCount k m n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ)) := by rfl

@[simp]
theorem kCrankRootCoeff_zero_right (k : ℕ) (r : ℝ) :
    kCrankRootCoeff k r 0 = 1 := by
  simp [kCrankRootCoeff_def]

/-- Periodicity $A_k(r + z; n) = A_k(r; n)$ for $z \in \mathbb{Z}$. -/
theorem kCrankRootCoeff_add_intCast (k : ℕ) (r : ℝ) (z : ℤ) (n : ℕ) :
    kCrankRootCoeff k (r + (z : ℝ)) n = kCrankRootCoeff k r n := by
  rw [kCrankRootCoeff_def, kCrankRootCoeff_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (((r + (z : ℝ) : ℝ) : ℂ)) * (m : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) +
          ((z * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end FormalKCrank

/-! ### 3. Modular, Kloosterman, and Circle-Method Parameters -/

/-- Canonical representative $h' \in \mathbb{Z}$ satisfying $h h' \equiv -1 \pmod p$ when $p$ is
odd and $h h' \equiv -1 \pmod{2p}$ when $p$ is even (`0 ≤ h' < p` or `0 ≤ h' < 2p`). -/
def modNegInv (h : ℤ) (p : ℕ) : ℤ :=
  let M : ℤ := if Even p then 2 * (p : ℤ) else (p : ℤ)
  (-Int.gcdA h M) % M

/-- Definitional unfolding of `modNegInv`. -/
theorem modNegInv_def (h : ℤ) (p : ℕ) :
    modNegInv h p =
      (let M : ℤ := if Even p then 2 * (p : ℤ) else (p : ℤ); (-Int.gcdA h M) % M) := by rfl

@[simp]
theorem modNegInv_one_right (h : ℤ) : modNegInv h 1 = 0 := by
  simp [modNegInv_def]

/-- Congruence $h \cdot \mathrm{modNegInv}(h, p) \equiv -1 \pmod p$ for $\gcd(h, p) = 1$. -/
theorem mul_modNegInv_modEq_neg_one {h : ℤ} {p : ℕ} (hcop : Int.gcd h p = 1) :
    h * modNegInv h p ≡ -1 [ZMOD (p : ℤ)] := by
  rw [modNegInv_def]
  dsimp only
  split_ifs with heven
  · have hcop2 : Int.gcd h (2 * (p : ℤ)) = 1 := by
      have hp2 : 2 ∣ p := even_iff_two_dvd.mp heven
      have hcop_nat : Nat.Coprime h.natAbs p := hcop
      rw [Int.gcd, show (2 * (p : ℤ)).natAbs = 2 * p by omega]
      exact (hcop_nat.coprime_dvd_right hp2).mul_right hcop_nat
    have hbez := Int.gcd_eq_gcd_ab h (2 * (p : ℤ))
    rw [hcop2, Nat.cast_one] at hbez
    have hmod2 : h * ((-Int.gcdA h (2 * (p : ℤ))) % (2 * (p : ℤ))) ≡ -1 [ZMOD (2 * (p : ℤ))] := by
      refine (Int.ModEq.mul_left h (Int.mod_modEq _ _)).trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-Int.gcdB h (2 * (p : ℤ)), by linarith⟩
    exact hmod2.of_dvd (dvd_mul_left (p : ℤ) 2)
  · have hbez := Int.gcd_eq_gcd_ab h (p : ℤ)
    rw [hcop, Nat.cast_one] at hbez
    refine (Int.ModEq.mul_left h (Int.mod_modEq _ _)).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-Int.gcdB h (p : ℤ), by linarith⟩

/-- Even-modulus congruence $h \cdot \mathrm{modNegInv}(h, p) \equiv -1 \pmod{2p}$ when $p$ is even
and $\gcd(h, p) = 1$. -/
theorem mul_modNegInv_modEq_two_mul {h : ℤ} {p : ℕ} (heven : Even p) (hcop : Int.gcd h p = 1) :
    h * modNegInv h p ≡ -1 [ZMOD (2 * (p : ℤ))] := by
  rw [modNegInv_def]
  simp only [heven, ↓reduceIte]
  have hcop2 : Int.gcd h (2 * (p : ℤ)) = 1 := by
    have hp2 : 2 ∣ p := even_iff_two_dvd.mp heven
    have hcop_nat : Nat.Coprime h.natAbs p := hcop
    rw [Int.gcd, show (2 * (p : ℤ)).natAbs = 2 * p by omega]
    exact (hcop_nat.coprime_dvd_right hp2).mul_right hcop_nat
  have hbez := Int.gcd_eq_gcd_ab h (2 * (p : ℤ))
  rw [hcop2, Nat.cast_one] at hbez
  refine (Int.ModEq.mul_left h (Int.mod_modEq _ _)).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-Int.gcdB h (2 * (p : ℤ)), by linarith⟩

/-- Reduced numerator $p_1 := p / \gcd(p, c)$. -/
def reducedP1 (p c : ℕ) : ℕ := p / Nat.gcd p c

/-- Reduced denominator $c_1 := c / \gcd(p, c)$. -/
def reducedC1 (p c : ℕ) : ℕ := c / Nat.gcd p c

/-- Definitional unfolding of `reducedP1`. -/
theorem reducedP1_def (p c : ℕ) : reducedP1 p c = p / Nat.gcd p c := by rfl

/-- Definitional unfolding of `reducedC1`. -/
theorem reducedC1_def (p c : ℕ) : reducedC1 p c = c / Nat.gcd p c := by rfl

/-- Residue parameter $l := (a p_1) \bmod c_1 \in \{0, \dots, c_1 - 1\}$. -/
def paramL (a : ℤ) (p c : ℕ) : ℤ :=
  (a * (reducedP1 p c : ℤ)) % (reducedC1 p c : ℤ)

/-- Definitional unfolding of `paramL`. -/
theorem paramL_def (a : ℤ) (p c : ℕ) :
    paramL a p c = (a * (reducedP1 p c : ℤ)) % (reducedC1 p c : ℤ) := by rfl

/-- When $c > 0$, $c \nmid p$, and $\gcd(a, c) = 1$, the parameter $l = \mathrm{paramL}(a, p, c)$
satisfies $0 < l < c_1$. -/
theorem paramL_pos_and_lt {a : ℤ} {p c : ℕ} (hc : 0 < c) (hndvd : ¬ c ∣ p)
    (hcop : Int.gcd a c = 1) :
    0 < paramL a p c ∧ paramL a p c < (reducedC1 p c : ℤ) := by
  have hg_pos : 0 < Nat.gcd p c := Nat.gcd_pos_of_pos_right p hc
  have hc1_gt1 : 1 < reducedC1 p c := by
    rw [reducedC1_def]
    set g : ℕ := Nat.gcd p c
    have hle : g ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)
    have hne : g ≠ c := fun heq ↦ hndvd (heq ▸ Nat.gcd_dvd_left p c)
    have hdvd : g ∣ c := Nat.gcd_dvd_right p c
    rcases hdvd with ⟨k, hk⟩
    have hlt : g < g * k := hk ▸ lt_of_le_of_ne hle hne
    rw [hk, Nat.mul_div_right _ hg_pos]
    nlinarith
  have hc1Z : (1 : ℤ) < (reducedC1 p c : ℤ) := mod_cast hc1_gt1
  rw [paramL_def]
  refine ⟨?_, Int.emod_lt_of_pos _ (by omega)⟩
  have hnn := Int.emod_nonneg (a * (reducedP1 p c : ℤ)) (by omega : (reducedC1 p c : ℤ) ≠ 0)
  suffices hne0 : (a * (reducedP1 p c : ℤ)) % (reducedC1 p c : ℤ) ≠ 0 by omega
  intro hz
  have hdvd : (reducedC1 p c : ℤ) ∣ a * (reducedP1 p c : ℤ) := Int.dvd_of_emod_eq_zero hz
  have hdvd_nat : reducedC1 p c ∣ a.natAbs * reducedP1 p c := by
    have h1 := Int.ofNat_dvd_left.mp hdvd
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hcop1 : Nat.Coprime (reducedP1 p c) (reducedC1 p c) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_a : Nat.Coprime a.natAbs (reducedC1 p c) :=
    Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p c)) hcop
  have hcop_prod : Nat.Coprime (a.natAbs * reducedP1 p c) (reducedC1 p c) :=
    hcop_a.mul_left hcop1
  have hdvd1 : reducedC1 p c ∣ 1 := by
    rw [← hcop_prod]
    exact Nat.dvd_gcd hdvd_nat dvd_rfl
  have hle1 : reducedC1 p c ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
  omega

/-- Primitive residue classes $\{0 \le h < p \mid \gcd(h, p) = 1\}$ modulo $p$. -/
def coprimeResidues (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun h ↦ Nat.Coprime h p

/-- Definitional unfolding of `coprimeResidues`. -/
theorem coprimeResidues_def (p : ℕ) :
    coprimeResidues p = (Finset.range p).filter fun h ↦ Nat.Coprime h p := by rfl

@[simp]
theorem coprimeResidues_one : coprimeResidues 1 = {0} := by
  decide

/-- Dedekind root of unity $\omega_{h, p} := \exp(\pi i s(h, p)) \in \mathbb{C}$, built on
`GaussSum.dedekindSum`. -/
noncomputable def dedekindOmega (h : ℤ) (p : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (GaussSum.dedekindSum h p : ℂ))

/-- Definitional unfolding of `dedekindOmega`. -/
theorem dedekindOmega_def (h : ℤ) (p : ℕ) :
    dedekindOmega h p = Complex.exp (Real.pi * Complex.I * (GaussSum.dedekindSum h p : ℂ)) := by rfl

/-- Sawtooth-sum representation
$\omega_{h, p} = \exp(\pi i \sum_{\mu=0}^{p-1} \widetilde{B}_1(\mu/p)\,\widetilde{B}_1(h\mu/p))$
matching the paper's defining formula for $\omega_{h, p}$. -/
theorem dedekindOmega_eq_exp_sum_periodicBernoulli (h : ℤ) (p : ℕ) :
    dedekindOmega h p =
      Complex.exp (Real.pi * Complex.I *
        ∑ μ ∈ Finset.range p,
          (Real.periodicBernoulli 1 ((μ : ℝ) / (p : ℝ)) : ℂ) *
            (Real.periodicBernoulli 1 ((h : ℝ) * (μ : ℝ) / (p : ℝ)) : ℂ)) := by
  have hr (x : ℚ) : (Rat.periodicBernoulli 1 x : ℂ) =
      (Real.periodicBernoulli 1 (x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, Real.periodicBernoulli_ratCast]
  rw [dedekindOmega_def, GaussSum.dedekindSum_def, Int.natAbs_natCast, Rat.cast_sum]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Rat.cast_mul, hr, hr]
  push_cast
  rfl

@[simp]
theorem norm_dedekindOmega (h : ℤ) (p : ℕ) : ‖dedekindOmega h p‖ = 1 := by
  rw [dedekindOmega_def]
  have hre : (Real.pi * Complex.I * (GaussSum.dedekindSum h p : ℂ)).re = 0 := by
    rw [show (GaussSum.dedekindSum h p : ℂ) = ((GaussSum.dedekindSum h p : ℝ) : ℂ) by norm_cast]
    simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_zero]

@[simp]
theorem dedekindOmega_one_right (h : ℤ) : dedekindOmega h 1 = 1 := by
  simp [dedekindOmega_def]

/-- Kloosterman-type sum $B_{a, c, p, k}(n, m)$ for $c \mid p$. -/
noncomputable def sumB (a : ℤ) (c p k : ℕ) (n m : ℤ) : ℂ :=
  (-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    ∑ h ∈ coprimeResidues p,
      let h' := modNegInv h p
      (dedekindOmega h p ^ k / (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (h' : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (h' : ℂ)))

/-- Definitional unfolding of `sumB`. -/
theorem sumB_def (a : ℤ) (c p k : ℕ) (n m : ℤ) :
    sumB a c p k n m =
      (-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ h ∈ coprimeResidues p,
          (dedekindOmega h p ^ k /
              (Real.sin (Real.pi * (a : ℝ) * (modNegInv h p : ℝ) / (c : ℝ)) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
              (modNegInv h p : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv h p : ℂ))) := by rfl

/-- Kloosterman-type sum $D_{a, c, p, k}(n, m)$ for $c \nmid p$. -/
noncomputable def sumD (a : ℤ) (c p k : ℕ) (n m : ℤ) : ℂ :=
  (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c) *
    ∑ h ∈ coprimeResidues p,
      let h' := modNegInv h p
      dedekindOmega h p ^ k *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (h' : ℂ)))

/-- Definitional unfolding of `sumD`. -/
theorem sumD_def (a : ℤ) (c p k : ℕ) (n m : ℤ) :
    sumD a c p k n m =
      (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c) *
        ∑ h ∈ coprimeResidues p,
          dedekindOmega h p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv h p : ℂ))) := by rfl

/-- Rademacher Kloosterman sum $A_{p, k}(n, m) := \sum_{0 \le h < p,\, (h, p) = 1}
\exp(\pi i k s(h, p) + \frac{2\pi i}{p}(m H - n h))$ for $p_k(n)$. -/
noncomputable def sumA (p k : ℕ) (n m : ℤ) : ℂ :=
  ∑ h ∈ coprimeResidues p,
    let H := (Nat.modInvNat h p : ℤ)
    Complex.exp (Real.pi * Complex.I * (k : ℂ) * (GaussSum.dedekindSum h p : ℂ) +
      2 * Real.pi * Complex.I / (p : ℂ) * ((m : ℂ) * (H : ℂ) - (n : ℂ) * (h : ℂ)))

/-- Definitional unfolding of `sumA`. -/
theorem sumA_def (p k : ℕ) (n m : ℤ) :
    sumA p k n m =
      ∑ h ∈ coprimeResidues p,
        Complex.exp (Real.pi * Complex.I * (k : ℂ) * (GaussSum.dedekindSum h p : ℂ) +
          2 * Real.pi * Complex.I / (p : ℂ) *
            ((m : ℂ) * (Nat.modInvNat h p : ℂ) - (n : ℂ) * (h : ℂ))) := by rfl

@[simp]
theorem sumA_one_left (k : ℕ) (n m : ℤ) : sumA 1 k n m = 1 := by
  simp [sumA_def]

/-- Positive-branch exponent parameter
$\delta_{a, c, p, r, k}^+ := \frac{l^2}{2 c_1^2} + \frac{k}{24} -
(r + \frac{1}{2})\frac{l}{c_1}$. -/
noncomputable def deltaPlus (a : ℤ) (c p r k : ℕ) : ℝ :=
  let l : ℝ := (paramL a p c : ℝ)
  let c₁ : ℝ := (reducedC1 p c : ℝ)
  l ^ 2 / (2 * c₁ ^ 2) + (k : ℝ) / 24 - ((r : ℝ) + 1 / 2) * (l / c₁)

/-- Definitional unfolding of `deltaPlus`. -/
theorem deltaPlus_def (a : ℤ) (c p r k : ℕ) :
    deltaPlus a c p r k =
      (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 -
        ((r : ℝ) + 1 / 2) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by rfl

/-- Negative-branch exponent parameter
$\delta_{a, c, p, r, k}^- := \frac{l^2}{2 c_1^2} + \frac{k}{24} - 1 - r(1 - \frac{l}{c_1}) +
\frac{l}{2 c_1}$. -/
noncomputable def deltaMinus (a : ℤ) (c p r k : ℕ) : ℝ :=
  let l : ℝ := (paramL a p c : ℝ)
  let c₁ : ℝ := (reducedC1 p c : ℝ)
  l ^ 2 / (2 * c₁ ^ 2) + (k : ℝ) / 24 - 1 - (r : ℝ) * (1 - l / c₁) + l / (2 * c₁)

/-- Definitional unfolding of `deltaMinus`. -/
theorem deltaMinus_def (a : ℤ) (c p r k : ℕ) :
    deltaMinus a c p r k =
      (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - 1 -
        (r : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) +
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ)) := by rfl

/-- Exact integer frequency parameter $m_{a, c, p, r}^+ \in \mathbb{Z}$, defined via
$B := -(a p_1 / c_1) = (l - a p_1) / c_1 \in \mathbb{Z}$ as $B(1 - B)/2 + r B$. -/
def mPlus (a : ℤ) (c p r : ℕ) : ℤ :=
  let B : ℤ := -((a * (reducedP1 p c : ℤ)) / (reducedC1 p c : ℤ))
  (B * (1 - B)) / 2 + (r : ℤ) * B

/-- Definitional unfolding of `mPlus`. -/
theorem mPlus_def (a : ℤ) (c p r : ℕ) :
    mPlus a c p r =
      (let B : ℤ := -((a * (reducedP1 p c : ℤ)) / (reducedC1 p c : ℤ))
       (B * (1 - B)) / 2 + (r : ℤ) * B) := by rfl

/-- Exact integer frequency parameter $m_{a, c, p, r}^- \in \mathbb{Z}$, defined via
$B := -(a p_1 / c_1) = (l - a p_1) / c_1 \in \mathbb{Z}$ as $1 + r(1 - B) - B(B + 1)/2$. -/
def mMinus (a : ℤ) (c p r : ℕ) : ℤ :=
  let B : ℤ := -((a * (reducedP1 p c : ℤ)) / (reducedC1 p c : ℤ))
  1 + (r : ℤ) * (1 - B) - (B * (B + 1)) / 2

/-- Definitional unfolding of `mMinus`. -/
theorem mMinus_def (a : ℤ) (c p r : ℕ) :
    mMinus a c p r =
      (let B : ℤ := -((a * (reducedP1 p c : ℤ)) / (reducedC1 p c : ℤ))
       1 + (r : ℤ) * (1 - B) - (B * (B + 1)) / 2) := by rfl

private lemma two_dvd_mul_one_sub (B : ℤ) : (2 : ℤ) ∣ B * (1 - B) := by
  rcases Int.even_or_odd B with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (1 - (k + k)), by ring⟩
  · exact ⟨(2 * k + 1) * (-k), by ring⟩

private lemma two_dvd_mul_add_one (B : ℤ) : (2 : ℤ) ∣ B * (B + 1) := by
  rcases Int.even_or_odd B with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Real-cast identity showing `(mPlus a c p r : ℝ)` equals the 7-term rational expression in the
source paper when $c > 0$. -/
theorem cast_mPlus_eq (a : ℤ) {c : ℕ} (hc : 0 < c) (p r : ℕ) :
    (mPlus a c p r : ℝ) =
      -(a : ℝ) ^ 2 * (reducedP1 p c : ℝ) * (p : ℝ) / (2 * (c : ℝ) * (reducedC1 p c : ℝ)) +
        (paramL a p c : ℝ) * (a : ℝ) * (p : ℝ) / ((c : ℝ) * (reducedC1 p c : ℝ)) -
        (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
        (r : ℝ) * (paramL a p c : ℝ) / (reducedC1 p c : ℝ) -
        (p : ℝ) * (r : ℝ) * (a : ℝ) / (c : ℝ) +
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ)) -
        (a : ℝ) * (p : ℝ) / (2 * (c : ℝ)) := by
  set g : ℕ := Nat.gcd p c
  set p₁N : ℕ := reducedP1 p c
  set c₁N : ℕ := reducedC1 p c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hc
  have hc1_pos : 0 < c₁N :=
    Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)) hg_pos
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hc1R : (c₁N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_pos.ne'
  have hratio : (p : ℝ) * (c₁N : ℝ) = (c : ℝ) * (p₁N : ℝ) := by
    have h1 : p = p₁N * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left p c)).symm
    have h2 : c = c₁N * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right p c)).symm
    have hnat : p * c₁N = c * p₁N := by rw [h1, h2]; ring
    exact_mod_cast hnat
  let B : ℤ := -((a * (p₁N : ℤ)) / (c₁N : ℤ))
  have hB_eq : B * (c₁N : ℤ) = (paramL a p c : ℤ) - a * (p₁N : ℤ) := by
    dsimp [B, p₁N, c₁N]
    rw [paramL_def]
    have hdiv := Int.emod_add_mul_ediv (a * (reducedP1 p c : ℤ)) (reducedC1 p c : ℤ)
    linarith
  have hBR : (B : ℝ) = ((paramL a p c : ℝ) - (a : ℝ) * (p₁N : ℝ)) / (c₁N : ℝ) := by
    rw [eq_div_iff hc1R]
    exact_mod_cast hB_eq
  obtain ⟨q, hq⟩ := two_dvd_mul_one_sub B
  have hmZ : mPlus a c p r = q + (r : ℤ) * B := by
    rw [mPlus_def]; dsimp only
    change (B * (1 - B)) / 2 + (r : ℤ) * B = q + (r : ℤ) * B
    rw [hq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hqR : (q : ℝ) = (B : ℝ) * (1 - (B : ℝ)) / 2 := by
    have : 2 * (q : ℝ) = (B : ℝ) * (1 - (B : ℝ)) := by exact_mod_cast hq.symm
    linarith
  have hp_eq : (p : ℝ) = (c : ℝ) * (p₁N : ℝ) / (c₁N : ℝ) := (eq_div_iff hc1R).mpr hratio
  rw [hmZ]
  push_cast
  rw [hqR, hBR, hp_eq]
  field_simp [hcR, hc1R]
  ring

/-- Real-cast identity showing `(mMinus a c p r : ℝ)` equals the 9-term rational expression in the
source paper when $c > 0$. -/
theorem cast_mMinus_eq (a : ℤ) {c : ℕ} (hc : 0 < c) (p r : ℕ) :
    (mMinus a c p r : ℝ) =
      -(a : ℝ) ^ 2 * (reducedP1 p c : ℝ) * (p : ℝ) / (2 * (c : ℝ) * (reducedC1 p c : ℝ)) +
        (paramL a p c : ℝ) * (a : ℝ) * (p : ℝ) / ((c : ℝ) * (reducedC1 p c : ℝ)) -
        (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
        (r : ℝ) - (r : ℝ) * (paramL a p c : ℝ) / (reducedC1 p c : ℝ) +
        (p : ℝ) * (r : ℝ) * (a : ℝ) / (c : ℝ) + 1 -
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ)) +
        (a : ℝ) * (p : ℝ) / (2 * (c : ℝ)) := by
  set g : ℕ := Nat.gcd p c
  set p₁N : ℕ := reducedP1 p c
  set c₁N : ℕ := reducedC1 p c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hc
  have hc1_pos : 0 < c₁N :=
    Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)) hg_pos
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hc1R : (c₁N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_pos.ne'
  have hratio : (p : ℝ) * (c₁N : ℝ) = (c : ℝ) * (p₁N : ℝ) := by
    have h1 : p = p₁N * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left p c)).symm
    have h2 : c = c₁N * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right p c)).symm
    have hnat : p * c₁N = c * p₁N := by rw [h1, h2]; ring
    exact_mod_cast hnat
  let B : ℤ := -((a * (p₁N : ℤ)) / (c₁N : ℤ))
  have hB_eq : B * (c₁N : ℤ) = (paramL a p c : ℤ) - a * (p₁N : ℤ) := by
    dsimp [B, p₁N, c₁N]
    rw [paramL_def]
    have hdiv := Int.emod_add_mul_ediv (a * (reducedP1 p c : ℤ)) (reducedC1 p c : ℤ)
    linarith
  have hBR : (B : ℝ) = ((paramL a p c : ℝ) - (a : ℝ) * (p₁N : ℝ)) / (c₁N : ℝ) := by
    rw [eq_div_iff hc1R]
    exact_mod_cast hB_eq
  obtain ⟨q, hq⟩ := two_dvd_mul_add_one B
  have hmZ : mMinus a c p r = 1 + (r : ℤ) * (1 - B) - q := by
    rw [mMinus_def]; dsimp only
    change 1 + (r : ℤ) * (1 - B) - (B * (B + 1)) / 2 = 1 + (r : ℤ) * (1 - B) - q
    rw [hq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hqR : (q : ℝ) = (B : ℝ) * ((B : ℝ) + 1) / 2 := by
    have : 2 * (q : ℝ) = (B : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast hq.symm
    linarith
  have hp_eq : (p : ℝ) = (c : ℝ) * (p₁N : ℝ) / (c₁N : ℝ) := (eq_div_iff hc1R).mpr hratio
  rw [hmZ]
  push_cast
  rw [hqR, hBR, hp_eq]
  field_simp [hcR, hc1R]
  ring

/-- Maximum positive-branch exponent $\delta_0(c, k) := \frac{1}{2 c^2} - \frac{1}{2 c} +
\frac{k}{24}$. -/
noncomputable def deltaZero (c k : ℕ) : ℝ :=
  1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def (c k : ℕ) :
    deltaZero c k = 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + (k : ℝ) / 24 := by rfl

/-- Scaling parameter $\mu(n) := \pi \sqrt{2n - 1/4}$ for $3$-colored partitions ($k = 3$). -/
noncomputable def muThree (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 * (n : ℝ) - 1 / 4)

/-- Definitional unfolding of `muThree`. -/
theorem muThree_def (n : ℕ) :
    muThree n = Real.pi * Real.sqrt (2 * (n : ℝ) - 1 / 4) := by rfl

/-- Explicit log-subadditivity threshold
$M_c := \frac{2^3 \cdot 3^{12} \cdot (4.0102 \times 10^6 c^{5/2} + 1824.9112 c)^4}
{(\pi - 2\pi \sqrt{1/c^2 - 1/c + 1/4})^{12}} + 1$ for $M_3(a, c; n)$. -/
noncomputable def thresholdMc (c : ℕ) : ℝ :=
  (2 ^ 3 * 3 ^ 12 * (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4) /
    (Real.pi - 2 * Real.pi * Real.sqrt (1 / (c : ℝ) ^ 2 - 1 / (c : ℝ) + 1 / 4)) ^ 12 + 1

/-- Definitional unfolding of `thresholdMc`. -/
theorem thresholdMc_def (c : ℕ) :
    thresholdMc c =
      (2 ^ 3 * 3 ^ 12 * (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4) /
        (Real.pi - 2 * Real.pi * Real.sqrt (1 / (c : ℝ) ^ 2 - 1 / (c : ℝ) + 1 / 4)) ^ 12 + 1 := by
  rfl

/-- Left Farey-neighbor denominator $\widetilde{p}_1 \in (N - p, N]$ satisfying
$\widetilde{p}_1 \equiv -h' \pmod p$ for $1 \le p \le N$ and $\gcd(h, p) = 1$. -/
def fareyLeftDenom (h : ℤ) (p N : ℕ) : ℕ :=
  N - (((N : ℤ) + modNegInv h p) % (p : ℤ)).toNat

/-- Right Farey-neighbor denominator $\widetilde{p}_2 \in (N - p, N]$ satisfying
$\widetilde{p}_2 \equiv h' \pmod p$ for $1 \le p \le N$ and $\gcd(h, p) = 1$. -/
def fareyRightDenom (h : ℤ) (p N : ℕ) : ℕ :=
  N - (((N : ℤ) - modNegInv h p) % (p : ℤ)).toNat

/-- Definitional unfolding of `fareyLeftDenom`. -/
theorem fareyLeftDenom_def (h : ℤ) (p N : ℕ) :
    fareyLeftDenom h p N = N - (((N : ℤ) + modNegInv h p) % (p : ℤ)).toNat := by rfl

/-- Definitional unfolding of `fareyRightDenom`. -/
theorem fareyRightDenom_def (h : ℤ) (p N : ℕ) :
    fareyRightDenom h p N = N - (((N : ℤ) - modNegInv h p) % (p : ℤ)).toNat := by rfl

end Papers.arxiv_2304_06316
