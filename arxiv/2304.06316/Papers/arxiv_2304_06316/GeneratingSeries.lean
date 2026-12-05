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

public import Papers.arxiv_2304_06316.Defs

/-!
# Combinatorial and Formal-Series Theory of the $k$-Crank Generating Series

This module establishes the combinatorial, formal-Laurent-series, symmetry, and residue-class
identities for $M_k(m, n)$, $M_k(a, c; n)$, and $A_k(r; n)$
(`main.tex`, `arXiv:2304.06316v1`) under standard Lean axioms:

1. **Support, Symmetry, and Laurent Evaluation**:
   - Finite support `Papers.«arxiv-2304.06316».kCrankCount_eq_zero_of_lt_natAbs`, evenness
     `Papers.«arxiv-2304.06316».kCrankCount_neg`, Laurent-polynomial unit evaluation
     `Papers.«arxiv-2304.06316».evalLaurent`, and total sum
     `Papers.«arxiv-2304.06316».sum_Icc_kCrankCount`.
2. **Combinatorial Bridge (`\eqref{eq-ck}`), Nonnegativity, and Bounds**:
   - Combinatorial $k$-crank filter interpretation
     `Papers.«arxiv-2304.06316».kCrankCount_eq_card_filter_kCrank` ($k \ge 2$), residue-class
     nonnegativity and total sum `Papers.«arxiv-2304.06316».sum_range_kCrankModCount`, reality
     `Papers.«arxiv-2304.06316».im_kCrankRootCoeff`, unconditional absolute bounds
     `Papers.«arxiv-2304.06316».sum_Icc_abs_kCrankCount_le` and
     `Papers.«arxiv-2304.06316».norm_kCrankRootCoeff_le` for all $k \ge 0$, and the $k = 1$
     negativity witness `Papers.«arxiv-2304.06316».kCrankCount_one_zero_one`.

## Main declarations

- `Papers.«arxiv-2304.06316».kCrankCount_eq_zero_of_lt_natAbs`
- `Papers.«arxiv-2304.06316».kCrankCount_neg`
- `Papers.«arxiv-2304.06316».evalLaurent`
- `Papers.«arxiv-2304.06316».sum_Icc_kCrankCount`
- `Papers.«arxiv-2304.06316».kCrankCount_eq_card_filter_kCrank`
- `Papers.«arxiv-2304.06316».kCrankCount_nonneg`,
  `Papers.«arxiv-2304.06316».kCrankModCount_nonneg`
- `Papers.«arxiv-2304.06316».kCrankModCount_neg`,
  `Papers.«arxiv-2304.06316».sum_range_kCrankModCount`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_zero_left_angle`,
  `Papers.«arxiv-2304.06316».kCrankRootCoeff_neg`,
  `Papers.«arxiv-2304.06316».im_kCrankRootCoeff`
- `Papers.«arxiv-2304.06316».norm_kCrankModCount_sum_le`,
  `Papers.«arxiv-2304.06316».sum_Icc_abs_kCrankCount_le`
- `Papers.«arxiv-2304.06316».norm_kCrankRootCoeff_le_of_two_le`,
  `Papers.«arxiv-2304.06316».norm_kCrankRootCoeff_le`
- `Papers.«arxiv-2304.06316».kCrankCount_one_zero_one`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\label{eq-ck}`: `Papers.«arxiv-2304.06316».kCrankCount_eq_card_filter_kCrank`,
    `Papers.«arxiv-2304.06316».sum_Icc_kCrankCount`.
  - `\label{C-k-2}` (`L561–565`): `Papers.«arxiv-2304.06316».sum_range_kCrankModCount`,
    `Papers.«arxiv-2304.06316».norm_kCrankModCount_sum_le`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for downstream theorem errata, and
`Papers.«arxiv-2304.06316».kCrankCount_one_zero_one` showing $M_1(0, 1) = -1 < 0$ at $k = 1$).
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators LaurentPolynomial PowerSeries PowerSeries.WithPiTopology Real Topology

/-! ### 1. Support, Symmetry, Total Sum, and Combinatorial Bridge -/

private lemma coloredPartition_ext {α : ℕ → ℕ} {n : ℕ} {A B : ColoredPartition α n}
    (h : A.parts = B.parts) : A = B := by
  cases A; cases B; simpa using h

/-- Every partition of $n$ has at most $n$ parts. -/
theorem card_parts_le_of_partition {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have h1 : p.parts.card = (p.parts.map fun _ ↦ (1 : ℕ)).sum := by simp
  have h2 : (p.parts.map fun _ ↦ (1 : ℕ)).sum ≤ (p.parts.map id).sum :=
    Multiset.sum_map_le_sum_map _ _ fun m hm ↦ p.parts_pos hm
  rw [Multiset.map_id, p.parts_sum] at h2
  omega

private lemma sum_laurent_coeff {ι : Type*} (S : Finset ι) (F : ι → LaurentPolynomial ℤ)
    (m : ℤ) : (∑ x ∈ S, F x).coeff m = ∑ x ∈ S, (F x).coeff m := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons x S _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact Finsupp.add_apply (F x).coeff _ m

private lemma coeff_laurent_mul_eq_zero {f g : LaurentPolynomial ℤ} {a b : ℕ}
    (hf : ∀ m : ℤ, a < m.natAbs → f.coeff m = 0)
    (hg : ∀ m : ℤ, b < m.natAbs → g.coeff m = 0)
    {m : ℤ} (hm : a + b < m.natAbs) : (f * g).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
  dsimp only
  split_ifs with hsum
  · by_cases h1 : a < m₁.natAbs
    · simp [hf m₁ h1]
    · have htri := Int.natAbs_add_le m₁ m₂
      rw [hsum] at htri
      simp [hg m₂ (by omega)]
  · rfl

private lemma coeff_partLengthGenSeries_T_eq_zero {s : ℤ} (hs : s.natAbs ≤ 1) {n : ℕ} {m : ℤ}
    (hm : n < m.natAbs) :
    ((partLengthGenSeries (LaurentPolynomial.T s : LaurentPolynomial ℤ)).coeff n).coeff m = 0 := by
  rw [coeff_partLengthGenSeries, sum_laurent_coeff]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_apply]
  have hcard : p.parts.card ≤ n := card_parts_le_of_partition p
  have hne : (p.parts.card : ℤ) * s ≠ m := fun heq ↦ by
    have habs : ((p.parts.card : ℤ) * s).natAbs = m.natAbs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hle : p.parts.card * s.natAbs ≤ n * 1 := Nat.mul_le_mul hcard hs
    omega
  simp [hne]

private lemma coeff_powerSeries_mul_laurent_eq_zero {F G : PowerSeries (LaurentPolynomial ℤ)}
    (hF : ∀ n : ℕ, ∀ m : ℤ, n < m.natAbs → (F.coeff n).coeff m = 0)
    (hG : ∀ n : ℕ, ∀ m : ℤ, n < m.natAbs → (G.coeff n).coeff m = 0)
    (n : ℕ) {m : ℤ} (hm : n < m.natAbs) : ((F * G).coeff n).coeff m = 0 := by
  rw [PowerSeries.coeff_mul, sum_laurent_coeff]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  exact coeff_laurent_mul_eq_zero (hF ij.1) (hG ij.2) ((Finset.mem_antidiagonal.mp hij) ▸ hm)

/-- Support bound: $M_k(m, n) = 0$ whenever $|m| > n$. -/
theorem kCrankCount_eq_zero_of_lt_natAbs {k : ℕ} {m : ℤ} {n : ℕ} (hm : n < m.natAbs) :
    kCrankCount k m n = 0 := by
  rw [kCrankCount_def, kCrankFormalSeries_def]
  refine coeff_powerSeries_mul_laurent_eq_zero
    (coeff_powerSeries_mul_laurent_eq_zero (fun _ d hd ↦ ?_)
      (fun _ _ hd ↦ coeff_partLengthGenSeries_T_eq_zero (by decide) hd))
    (fun _ _ hd ↦ coeff_partLengthGenSeries_T_eq_zero (by decide) hd) n hm
  rw [PowerSeries.coeff_map, LaurentPolynomial.C_apply]
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  simp [hd0]

/-- Functoriality of `partLengthGenSeries` under ring homomorphisms. -/
theorem map_partLengthGenSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : R) : PowerSeries.map φ (partLengthGenSeries w) = partLengthGenSeries (φ w) := by
  ext n; simp [coeff_partLengthGenSeries]

private noncomputable def invertRingHom : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.invert.toRingEquiv.toRingHom

@[simp]
private lemma invertRingHom_apply (f : LaurentPolynomial ℤ) :
    invertRingHom f = LaurentPolynomial.invert f := rfl

/-- Evenness symmetry $M_k(-m, n) = M_k(m, n)$ for all $k, n \in \mathbb{N}$ and $m \in
\mathbb{Z}$. -/
theorem kCrankCount_neg (k : ℕ) (m : ℤ) (n : ℕ) :
    kCrankCount k (-m) n = kCrankCount k m n := by
  have hinv : PowerSeries.map invertRingHom (kCrankFormalSeries k) = kCrankFormalSeries k := by
    rw [kCrankFormalSeries_def, map_mul, map_mul, map_partLengthGenSeries, map_partLengthGenSeries]
    have hC :
        PowerSeries.map invertRingHom
          (PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
            ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
          PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
            ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
      ext i; simp
    rw [hC, invertRingHom_apply, invertRingHom_apply, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_T, neg_neg]
    ring
  have hcoeff := congrArg (fun F : PowerSeries (LaurentPolynomial ℤ) ↦ (F.coeff n).coeff m) hinv
  rw [PowerSeries.coeff_map, invertRingHom_apply, LaurentPolynomial.invert_apply] at hcoeff
  simpa [kCrankCount_def] using hcoeff

private def zpowUnitHom {R : Type*} [CommRing R] (u : Rˣ) : Multiplicative ℤ →* R where
  toFun m := ((u ^ m.toAdd : Rˣ) : R)
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, zpow_add]

/-- Ring homomorphism evaluating a Laurent polynomial $f \in \mathbb{Z}[T; T^{-1}]$ at a unit
$u \in R^\times$. -/
noncomputable def evalLaurent {R : Type*} [CommRing R] (u : Rˣ) :
    LaurentPolynomial ℤ →+* R :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R) (zpowUnitHom u) fun _ _ ↦ mul_comm _ _

/-- Evaluation of a constant Laurent polynomial `C a` under `evalLaurent`. -/
theorem evalLaurent_C {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    evalLaurent u (LaurentPolynomial.C a) = (a : R) := by
  change AddMonoidAlgebra.liftNC (Int.castRingHom R : ℤ →+ R) (zpowUnitHom u)
    (AddMonoidAlgebra.single (0 : ℤ) a) = (a : R)
  rw [AddMonoidAlgebra.liftNC_single]; simp [zpowUnitHom]

/-- Evaluation of a monomial `T m` under `evalLaurent`. -/
@[simp]
theorem evalLaurent_T {R : Type*} [CommRing R] (u : Rˣ) (m : ℤ) :
    evalLaurent u (LaurentPolynomial.T m) = ((u ^ m : Rˣ) : R) := by
  change AddMonoidAlgebra.liftNC (Int.castRingHom R : ℤ →+ R) (zpowUnitHom u)
    (AddMonoidAlgebra.single m (1 : ℤ)) = ((u ^ m : Rˣ) : R)
  rw [AddMonoidAlgebra.liftNC_single]; simp [zpowUnitHom]

/-- Expansion of `evalLaurent u f` over $[-n, n]$ when `f` is supported on $[-n, n]$. -/
theorem evalLaurent_eq_sum_Icc {R : Type*} [CommRing R] (u : Rˣ)
    {f : LaurentPolynomial ℤ} {n : ℕ} (hf : ∀ m : ℤ, n < m.natAbs → f.coeff m = 0) :
    evalLaurent u f =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (f.coeff m : R) * ((u ^ m : Rˣ) : R) := by
  change f.coeff.sum (fun m a ↦ (a : R) * ((u ^ m : Rˣ) : R)) = _
  refine Finsupp.sum_of_support_subset f.coeff (fun m hm ↦ ?_) _ (fun _ _ ↦ by simp)
  rw [Finsupp.mem_support_iff] at hm
  have hle : m.natAbs ≤ n := by by_contra hlt; exact hm (hf m (Nat.lt_of_not_le hlt))
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The $k$-th power of the formal partition series equals the $k$-colored
`weightedPartitionSeries`. -/
theorem partitionSeries_pow_eq_weightedPartitionSeries (R : Type*) [CommRing R] (k : ℕ) :
    Nat.Partition.partitionSeries R ^ k = PowerSeries.weightedPartitionSeries R (fun _ ↦ k) := by
  induction k with
  | zero =>
    ext n
    rw [pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_weightedPartitionSeries,
      weightedPartitionCount_zero_fun]
    split_ifs <;> simp
  | succ k ih =>
    have hadd : (fun _ : ℕ ↦ k + 1) = fun m ↦ (fun _ ↦ k) m + (fun _ ↦ 1) m := rfl
    rw [pow_succ, ih, hadd, PowerSeries.weightedPartitionSeries_add,
      PowerSeries.weightedPartitionSeries_const_one]

private lemma partLengthGenSeries_one (R : Type*) [CommRing R] :
    partLengthGenSeries (1 : R) = Nat.Partition.partitionSeries R := by
  ext n; simp [coeff_partLengthGenSeries]

/-- Total-sum identity $\sum_{m = -n}^n M_k(m, n) = p_k(n)$ for all $k, n \in \mathbb{N}$. -/
theorem sum_Icc_kCrankCount (k n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), kCrankCount k m n = (coloredPartitionCount k n : ℤ) := by
  have heval :
      PowerSeries.map (evalLaurent (1 : ℤˣ)) (kCrankFormalSeries k) =
        PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k) := by
    rw [kCrankFormalSeries_def, map_mul, map_mul, map_partLengthGenSeries,
      map_partLengthGenSeries, evalLaurent_T, evalLaurent_T]
    simp only [one_zpow, Units.val_one, partLengthGenSeries_one]
    have hC :
        PowerSeries.map (evalLaurent (1 : ℤˣ))
          (PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
            ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
          ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
      ext i; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, evalLaurent_C, Int.cast_id]
    rw [hC, ← partitionSeries_pow_eq_weightedPartitionSeries ℤ k,
      ← val_inv_pentagonalSeriesUnit, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
    congr 1
    calc pentagonalSeriesUnit ^ (2 - (k : ℤ)) * pentagonalSeriesUnit⁻¹ * pentagonalSeriesUnit⁻¹
        = pentagonalSeriesUnit ^ (2 - (k : ℤ) + (-1) + (-1)) := by
            rw [← zpow_neg_one, ← zpow_add, ← zpow_add]
      _ = pentagonalSeriesUnit ^ (-(k : ℤ)) := by congr 1; omega
      _ = (pentagonalSeriesUnit⁻¹) ^ k := by rw [zpow_neg, ← inv_zpow, zpow_natCast]
  have hcoeff := congrArg (PowerSeries.coeff n) heval
  rw [PowerSeries.coeff_map, evalLaurent_eq_sum_Icc (1 : ℤˣ) (fun m hm ↦ by
      simpa [kCrankCount_def] using kCrankCount_eq_zero_of_lt_natAbs (k := k) hm),
    PowerSeries.coeff_weightedPartitionSeries,
    ← coloredPartitionCount_eq_weightedPartitionCount] at hcoeff
  simpa [kCrankCount_def] using hcoeff

private lemma coeff_C_mul_T {a s m : ℤ} :
    (LaurentPolynomial.C a * LaurentPolynomial.T s).coeff m = if s = m then a else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) a * AddMonoidAlgebra.single s (1 : ℤ)).coeff m = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  exact Finsupp.single_apply

/-- Combinatorial interpretation (`\eqref{eq-ck}`): for $k \ge 2$, $M_k(m, n)$ equals the number of
$k$-colored partitions of $n$ with combinatorial $k$-crank equal to $m$. -/
theorem kCrankCount_eq_card_filter_kCrank {k : ℕ} (hk : 2 ≤ k) (m : ℤ) (n : ℕ) :
    kCrankCount k m n =
      (((Finset.univ : Finset (ColoredPartition (fun _ ↦ k) n)).filter
        (fun Λ ↦ kCrank Λ = m)).card : ℤ) := by
  have hk_zpow :
      ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k - 2) := by
    have heq : 2 - (k : ℤ) = -(((k - 2 : ℕ) : ℤ)) := by omega
    rw [heq, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val,
      val_inv_pentagonalSeriesUnit, partitionSeries_pow_eq_weightedPartitionSeries]
  rw [kCrankCount_def, kCrankFormalSeries_def, hk_zpow, PowerSeries.coeff_mul, sum_laurent_coeff]
  have hterm :
      ∀ uv ∈ Finset.antidiagonal n,
        (((PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
              (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k - 2)) *
            partLengthGenSeries (LaurentPolynomial.T 1)).coeff uv.1) *
          (partLengthGenSeries (LaurentPolynomial.T (-1))).coeff uv.2).coeff m =
          ∑ qr ∈ Finset.antidiagonal uv.1,
            ∑ p₀ : qr.2.Partition, ∑ p₁ : uv.2.Partition,
              if (p₀.parts.card : ℤ) - (p₁.parts.card : ℤ) = m then
                (Fintype.card (ColoredPartition (fun _ ↦ k - 2) qr.1) : ℤ)
              else 0 := by
    intro uv _
    rw [PowerSeries.coeff_mul, coeff_partLengthGenSeries, Finset.sum_mul, sum_laurent_coeff]
    refine Finset.sum_congr rfl fun qr _ ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_weightedPartitionSeries,
      ← card_coloredPartition (fun _ ↦ k - 2) qr.1, coeff_partLengthGenSeries,
      Finset.mul_sum, sum_laurent_coeff]
    have hinner :
        ∀ p₁ : uv.2.Partition,
          ((LaurentPolynomial.C (Fintype.card (ColoredPartition (fun _ ↦ k - 2) qr.1) : ℤ) *
              ∑ p₀ : qr.2.Partition, (LaurentPolynomial.T 1) ^ p₀.parts.card) *
            (LaurentPolynomial.T (-1)) ^ p₁.parts.card).coeff m =
          ∑ p₀ : qr.2.Partition,
            if (p₀.parts.card : ℤ) - (p₁.parts.card : ℤ) = m then
              (Fintype.card (ColoredPartition (fun _ ↦ k - 2) qr.1) : ℤ)
            else 0 := by
      intro p₁
      rw [Finset.mul_sum, Finset.sum_mul, sum_laurent_coeff]
      refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
      rw [mul_assoc, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
        coeff_C_mul_T]
      have hexp : (p₀.parts.card : ℤ) * 1 + (p₁.parts.card : ℤ) * (-1) =
          (p₀.parts.card : ℤ) - (p₁.parts.card : ℤ) := by ring
      rw [hexp]
    rw [Finset.sum_congr rfl fun p₁ _ ↦ hinner p₁, Finset.sum_comm]
  rw [Finset.sum_congr rfl hterm]
  let T := Σ (uv : {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}),
    Σ (qr : {y : ℕ × ℕ // y ∈ Finset.antidiagonal uv.1.1}),
      ColoredPartition (fun _ ↦ k - 2) qr.1.1 × qr.1.2.Partition × uv.1.2.Partition
  have hsum_card :
      (∑ uv ∈ Finset.antidiagonal n,
        ∑ qr ∈ Finset.antidiagonal uv.1,
          ∑ p₀ : qr.2.Partition, ∑ p₁ : uv.2.Partition,
            if (p₀.parts.card : ℤ) - (p₁.parts.card : ℤ) = m then
              (Fintype.card (ColoredPartition (fun _ ↦ k - 2) qr.1) : ℤ)
            else 0) =
        (((Finset.univ : Finset T).filter
          (fun t ↦ (t.2.2.2.1.parts.card : ℤ) - (t.2.2.2.2.parts.card : ℤ) = m)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma, Finset.univ_eq_attach]
    dsimp only
    rw [Finset.sum_attach (Finset.antidiagonal n) (fun uv ↦
      ∑ y : Σ qr : {y : ℕ × ℕ // y ∈ Finset.antidiagonal uv.1},
          ColoredPartition (fun _ ↦ k - 2) qr.1.1 × qr.1.2.Partition × uv.2.Partition,
        ((if (y.2.2.1.parts.card : ℤ) - (y.2.2.2.parts.card : ℤ) = m then 1 else 0 : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.univ_eq_attach]
    dsimp only
    rw [Finset.sum_attach (Finset.antidiagonal uv.1) (fun qr ↦
      ∑ z : ColoredPartition (fun _ ↦ k - 2) qr.1 × qr.2.Partition × uv.2.Partition,
        ((if (z.2.1.parts.card : ℤ) - (z.2.2.parts.card : ℤ) = m then 1 else 0 : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun qr _ ↦ ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, Finset.sum_const, Finset.card_univ,
      Int.nsmul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hsum_card]
  congr 1
  let toCP : T → ColoredPartition (fun _ ↦ k) n := fun ⟨⟨uv, huv⟩, ⟨qr, hqr⟩, Λ', p₀, p₁⟩ ↦
    { parts := Λ'.parts.map (fun p ↦ (p.1, p.2 + 2)) +
        p₀.parts.map (·, 0) + p₁.parts.map (·, 1)
      parts_pos := by
        intro p hp
        simp only [Multiset.mem_add, Multiset.mem_map] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · dsimp only; exact Λ'.parts_pos hq
        · dsimp only; exact p₀.parts_pos hq
        · dsimp only; exact p₁.parts_pos hq
      parts_color := by
        intro p hp
        simp only [Multiset.mem_add, Multiset.mem_map] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
        · dsimp only; have hc := Λ'.parts_color hq; omega
        · dsimp only; omega
        · dsimp only; omega
      parts_sum := by
        have huv' : uv.1 + uv.2 = n := Finset.mem_antidiagonal.mp huv
        have hqr' : qr.1 + qr.2 = uv.1 := Finset.mem_antidiagonal.mp hqr
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
          Multiset.map_id']
        have h0 : p₀.parts.sum = qr.2 := p₀.parts_sum
        have h1 : p₁.parts.sum = uv.2 := p₁.parts_sum
        have h2 : (Multiset.map (fun x ↦ x.1) Λ'.parts).sum = qr.1 := Λ'.parts_sum
        omega }
  have hfilter0 : ∀ t : T, ((toCP t).parts.filter fun p ↦ p.2 = 0) =
      t.2.2.2.1.parts.map (·, 0) := by
    rintro ⟨⟨uv, huv⟩, ⟨qr, hqr⟩, Λ', p₀, p₁⟩
    simp only [toCP, Multiset.filter_add]
    have hA : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 0)
        (Λ'.parts.map fun p ↦ (p.1, p.2 + 2)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; simp
    have hB : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 0) (p₀.parts.map (·, 0)) =
        p₀.parts.map (·, 0) :=
      Multiset.filter_eq_self.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; rfl
    have hC : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 0) (p₁.parts.map (·, 1)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; simp
    rw [hA, hB, hC, zero_add, add_zero]
  have hfilter1 : ∀ t : T, ((toCP t).parts.filter fun p ↦ p.2 = 1) =
      t.2.2.2.2.parts.map (·, 1) := by
    rintro ⟨⟨uv, huv⟩, ⟨qr, hqr⟩, Λ', p₀, p₁⟩
    simp only [toCP, Multiset.filter_add]
    have hA : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 1)
        (Λ'.parts.map fun p ↦ (p.1, p.2 + 2)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; simp
    have hB : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 1) (p₀.parts.map (·, 0)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; simp
    have hC : Multiset.filter (fun p : ℕ × ℕ ↦ p.2 = 1) (p₁.parts.map (·, 1)) =
        p₁.parts.map (·, 1) :=
      Multiset.filter_eq_self.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; rfl
    rw [hA, hB, hC, zero_add, zero_add]
  have hfilter2 : ∀ t : T, ((toCP t).parts.filter fun p ↦ 2 ≤ p.2) =
      t.2.2.1.parts.map (fun p ↦ (p.1, p.2 + 2)) := by
    rintro ⟨⟨uv, huv⟩, ⟨qr, hqr⟩, Λ', p₀, p₁⟩
    simp only [toCP, Multiset.filter_add]
    have hA : Multiset.filter (fun p : ℕ × ℕ ↦ 2 ≤ p.2)
        (Λ'.parts.map fun p ↦ (p.1, p.2 + 2)) =
        Λ'.parts.map fun p ↦ (p.1, p.2 + 2) :=
      Multiset.filter_eq_self.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; omega
    have hB : Multiset.filter (fun p : ℕ × ℕ ↦ 2 ≤ p.2) (p₀.parts.map (·, 0)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; omega
    have hC : Multiset.filter (fun p : ℕ × ℕ ↦ 2 ≤ p.2) (p₁.parts.map (·, 1)) = 0 :=
      Multiset.filter_eq_nil.mpr fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨q, _, rfl⟩; omega
    rw [hA, hB, hC, add_zero, add_zero]
  have hkCrank : ∀ t : T,
      kCrank (toCP t) = (t.2.2.2.1.parts.card : ℤ) - (t.2.2.2.2.parts.card : ℤ) := fun t ↦ by
    rw [kCrank_def, hfilter0, hfilter1, Multiset.card_map, Multiset.card_map]
  refine Finset.card_bij (fun t _ ↦ toCP t)
    (fun t ht ↦ by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (hkCrank t).trans ht.2⟩)
    (fun t₁ _ t₂ _ heq ↦ ?_)
    (fun Λ hΛ ↦ ?_)
  · rcases t₁ with ⟨⟨uv₁, huv₁⟩, ⟨qr₁, hqr₁⟩, Λ₁, p₀₁, p₁₁⟩
    rcases t₂ with ⟨⟨uv₂, huv₂⟩, ⟨qr₂, hqr₂⟩, Λ₂, p₀₂, p₁₂⟩
    have hp0 : p₀₁.parts = p₀₂.parts := by
      have h := congrArg (fun M : Multiset (ℕ × ℕ) ↦ (M.filter (·.2 = 0)).map Prod.fst)
        (congrArg ColoredPartition.parts heq)
      simpa [hfilter0, Multiset.map_map, Function.comp_def] using h
    have hp1 : p₁₁.parts = p₁₂.parts := by
      have h := congrArg (fun M : Multiset (ℕ × ℕ) ↦ (M.filter (·.2 = 1)).map Prod.fst)
        (congrArg ColoredPartition.parts heq)
      simpa [hfilter1, Multiset.map_map, Function.comp_def] using h
    have hL : Λ₁.parts = Λ₂.parts := by
      have h := congrArg
        (fun M : Multiset (ℕ × ℕ) ↦ (M.filter (2 ≤ ·.2)).map (fun p ↦ (p.1, p.2 - 2)))
        (congrArg ColoredPartition.parts heq)
      simpa [hfilter2, Multiset.map_map, Function.comp_def] using h
    have hn1 : uv₁.2 = uv₂.2 := by rw [← p₁₁.parts_sum, ← p₁₂.parts_sum, hp1]
    have hqr2 : qr₁.2 = qr₂.2 := by rw [← p₀₁.parts_sum, ← p₀₂.parts_sum, hp0]
    have hqr1 : qr₁.1 = qr₂.1 := by rw [← Λ₁.parts_sum, ← Λ₂.parts_sum, hL]
    have huv1 : uv₁.1 = uv₂.1 := by
      dsimp only at hqr₁ hqr₂
      have h1 := Finset.mem_antidiagonal.mp hqr₁
      have h2 := Finset.mem_antidiagonal.mp hqr₂
      omega
    have huv_eq : uv₁ = uv₂ := Prod.ext huv1 hn1
    subst huv_eq
    have hqr_eq : qr₁ = qr₂ := Prod.ext hqr1 hqr2
    subst hqr_eq
    have hLeq : Λ₁ = Λ₂ := coloredPartition_ext hL
    have hp0eq : p₀₁ = p₀₂ := Nat.Partition.ext hp0
    have hp1eq : p₁₁ = p₁₂ := Nat.Partition.ext hp1
    subst hLeq; subst hp0eq; subst hp1eq
    rfl
  · rw [Finset.mem_filter] at hΛ
    let M0 : Multiset (ℕ × ℕ) := Λ.parts.filter (fun p ↦ p.2 = 0)
    let M1 : Multiset (ℕ × ℕ) := Λ.parts.filter (fun p ↦ p.2 = 1)
    let M2 : Multiset (ℕ × ℕ) := Λ.parts.filter (fun p ↦ 2 ≤ p.2)
    have hpart : Λ.parts = M2 + M0 + M1 := by
      ext ⟨a, c⟩
      simp only [M0, M1, M2, Multiset.count_add, Multiset.count_filter]
      rcases c with _ | _ | c <;> simp
    let n₀ := (M0.map Prod.fst).sum
    let n₁ := (M1.map Prod.fst).sum
    let n₂ := (M2.map Prod.fst).sum
    have hsum_all : (n₂ + n₀) + n₁ = n := by
      have hs := Λ.parts_sum
      rw [hpart, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add] at hs
      exact hs
    let p₀ : n₀.Partition :=
      { parts := M0.map Prod.fst
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact Λ.parts_pos (Multiset.mem_of_mem_filter hq)
        parts_sum := rfl }
    let p₁ : n₁.Partition :=
      { parts := M1.map Prod.fst
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact Λ.parts_pos (Multiset.mem_of_mem_filter hq)
        parts_sum := rfl }
    let Λ' : ColoredPartition (fun _ ↦ k - 2) n₂ :=
      { parts := M2.map (fun p ↦ (p.1, p.2 - 2))
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
          dsimp only
          exact Λ.parts_pos (Multiset.mem_of_mem_filter hq)
        parts_color := fun {x} hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
          dsimp only
          obtain ⟨hq_mem, hq_ge⟩ := Multiset.mem_filter.mp hq
          have hq_lt := Λ.parts_color hq_mem
          omega
        parts_sum := by simp [M2, n₂, Multiset.map_map] }
    let t : T := ⟨⟨(n₂ + n₀, n₁), Finset.mem_antidiagonal.mpr hsum_all⟩,
      ⟨(n₂, n₀), Finset.mem_antidiagonal.mpr rfl⟩, Λ', p₀, p₁⟩
    have hto : toCP t = Λ := by
      refine coloredPartition_ext ?_
      dsimp only [toCP, t, Λ', p₀, p₁]
      have hM2 : Multiset.map (fun p : ℕ × ℕ ↦ (p.1, p.2 + 2))
          (Multiset.map (fun p : ℕ × ℕ ↦ (p.1, p.2 - 2)) M2) = M2 := by
        rw [Multiset.map_map]
        calc Multiset.map ((fun p : ℕ × ℕ ↦ (p.1, p.2 + 2)) ∘ fun p ↦ (p.1, p.2 - 2)) M2
            = Multiset.map (fun x ↦ x) M2 := Multiset.map_congr rfl fun q hq ↦ by
                have hge : 2 ≤ q.2 := (Multiset.mem_filter.mp hq).2
                rw [Function.comp_apply]; exact Prod.ext rfl (by omega)
          _ = M2 := Multiset.map_id' M2
      have hM0 : Multiset.map (fun x : ℕ ↦ (x, 0)) (Multiset.map Prod.fst M0) = M0 := by
        rw [Multiset.map_map]
        calc Multiset.map ((fun x : ℕ ↦ (x, 0)) ∘ Prod.fst) M0
            = Multiset.map (fun x ↦ x) M0 := Multiset.map_congr rfl fun q hq ↦ by
                have heq0 : q.2 = 0 := (Multiset.mem_filter.mp hq).2
                rw [Function.comp_apply]; exact Prod.ext rfl (by omega)
          _ = M0 := Multiset.map_id' M0
      have hM1 : Multiset.map (fun x : ℕ ↦ (x, 1)) (Multiset.map Prod.fst M1) = M1 := by
        rw [Multiset.map_map]
        calc Multiset.map ((fun x : ℕ ↦ (x, 1)) ∘ Prod.fst) M1
            = Multiset.map (fun x ↦ x) M1 := Multiset.map_congr rfl fun q hq ↦ by
                have heq1 : q.2 = 1 := (Multiset.mem_filter.mp hq).2
                rw [Function.comp_apply]; exact Prod.ext rfl (by omega)
          _ = M1 := Multiset.map_id' M1
      rw [hM2, hM0, hM1, ← hpart]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hto⟩
    rw [← hkCrank t, hto, hΛ.2]

/-- Nonnegativity $0 \le M_k(m, n)$ for $k \ge 2$. -/
theorem kCrankCount_nonneg {k : ℕ} (hk : 2 ≤ k) (m : ℤ) (n : ℕ) :
    0 ≤ kCrankCount k m n := by
  rw [kCrankCount_eq_card_filter_kCrank hk]
  positivity

/-- Nonnegativity $0 \le M_k(a, c; n)$ for $k \ge 2$. -/
theorem kCrankModCount_nonneg {k : ℕ} (hk : 2 ≤ k) (a : ℤ) (c n : ℕ) :
    0 ≤ kCrankModCount k a c n := by
  rw [kCrankModCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ kCrankCount_nonneg hk _ _

/-- Evenness symmetry $M_k(-a, c; n) = M_k(a, c; n)$ of residue-class $k$-crank counts. -/
theorem kCrankModCount_neg (k : ℕ) (a : ℤ) (c n : ℕ) :
    kCrankModCount k (-a) c n = kCrankModCount k a c n := by
  rw [kCrankModCount_def, kCrankModCount_def]
  refine Finset.sum_bij (fun m _ ↦ -m)
    (fun m hm ↦ ?_)
    (fun m₁ _ m₂ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ ⟨-m, ?_, neg_neg m⟩)
    (fun m _ ↦ (kCrankCount_neg k m n).symm)
  · rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨by omega, by omega⟩, by simpa using hm.2.neg⟩
  · rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨by omega, by omega⟩, hm.2.neg⟩

/-- Total residue-class sum $\sum_{a = 0}^{c - 1} M_k(a, c; n) = p_k(n)$ for $c > 0$. -/
theorem sum_range_kCrankModCount (k : ℕ) {c : ℕ} (hc : 0 < c) (n : ℕ) :
    ∑ a ∈ Finset.range c, kCrankModCount k (a : ℤ) c n = (coloredPartitionCount k n : ℤ) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := mod_cast hc
  rw [← sum_Icc_kCrankCount k n]
  have hpart := (Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) (t := Finset.range c)
    (g := fun m : ℤ ↦ (m % (c : ℤ)).toNat)
    (fun m _ ↦ Finset.mem_range.mpr (by
      have hnn := Int.emod_nonneg m hcZ.ne'
      have hlt := Int.emod_lt_of_pos m hcZ
      omega))
    (fun m ↦ kCrankCount k m n)).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [kCrankModCount_def]
  refine Finset.sum_congr (Finset.filter_congr fun m _ ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_range] at ha
  have hnn := Int.emod_nonneg m hcZ.ne'
  have hlt := Int.emod_lt_of_pos m hcZ
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have haZ : (a : ℤ) < (c : ℤ) := mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt ha0 haZ]
  constructor <;> (intro _; omega)

/-- Evaluation $A_k(0; n) = p_k(n)$ at $r = 0$. -/
theorem kCrankRootCoeff_zero_left_angle (k n : ℕ) :
    kCrankRootCoeff k 0 n = (coloredPartitionCount k n : ℂ) := by
  rw [kCrankRootCoeff_def]
  simp [← Int.cast_sum, sum_Icc_kCrankCount]

/-- Evenness symmetry $A_k(-r; n) = A_k(r; n)$. -/
theorem kCrankRootCoeff_neg (k : ℕ) (r : ℝ) (n : ℕ) :
    kCrankRootCoeff k (-r) n = kCrankRootCoeff k r n := by
  rw [kCrankRootCoeff_def, kCrankRootCoeff_def]
  refine Finset.sum_bij (fun m _ ↦ -m)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩)
    (fun m₁ _ m₂ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩, neg_neg m⟩)
    (fun m _ ↦ ?_)
  rw [← kCrankCount_neg k m n]
  congr 2; push_cast; ring

/-- Every root-of-unity Fourier coefficient $A_k(r; n)$ is real (`im = 0`). -/
theorem im_kCrankRootCoeff (k : ℕ) (r : ℝ) (n : ℕ) :
    (kCrankRootCoeff k r n).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  calc (starRingEnd ℂ) (kCrankRootCoeff k r n)
      = kCrankRootCoeff k (-r) n := by
          rw [kCrankRootCoeff_def, kCrankRootCoeff_def, map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_mul, map_intCast, ← Complex.exp_conj]
          congr 2
          simp [Complex.conj_I, map_ofNat]
    _ = kCrankRootCoeff k r n := kCrankRootCoeff_neg k r n

/-- Absolute residue-class sum identity $\sum_{a = 0}^{c - 1} |M_k(a, c; r)| = p_k(r)$ for
$k \ge 2$ and $c > 0$. -/
theorem norm_kCrankModCount_sum_le {k : ℕ} (hk : 2 ≤ k) {c : ℕ} (hc : 0 < c) (r : ℕ) :
    ∑ a ∈ Finset.range c, |kCrankModCount k (a : ℤ) c r| = (coloredPartitionCount k r : ℤ) := by
  rw [← sum_range_kCrankModCount k hc r]
  exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (kCrankModCount_nonneg hk (a : ℤ) c r)

/-- Every coefficient of Euler's pentagonal series has absolute value at most $p(j)$. -/
theorem abs_coeff_pentagonalSeries_le (j : ℕ) :
    |(PowerSeries.pentagonalSeries ℤ).coeff j| ≤ (coloredPartitionCount 1 j : ℤ) := by
  have hp1 : (1 : ℤ) ≤ (coloredPartitionCount 1 j : ℤ) := by
    rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact_mod_cast weightedPartitionCount_pos (α := fun _ ↦ 1) le_rfl j
  by_cases hj : j ∈ Set.range pentagonal
  · rcases hj with ⟨d, rfl⟩
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
    have h1 : |(Int.negOnePow d : ℤ)| = 1 := by simp [Int.abs_negOnePow]
    linarith
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hj, abs_zero]
    positivity

private lemma abs_coeff_pentagonalSeries_sq_le (i : ℕ) :
    |((PowerSeries.pentagonalSeries ℤ ^ 2 : PowerSeries ℤ).coeff i)| ≤
      (coloredPartitionCount 2 i : ℤ) := by
  have h2 : (coloredPartitionCount 2 i : ℤ) =
      ∑ ab ∈ Finset.antidiagonal i,
        (coloredPartitionCount 1 ab.1 : ℤ) * (coloredPartitionCount 1 ab.2 : ℤ) := by
    simp only [coloredPartitionCount_eq_weightedPartitionCount]
    exact_mod_cast weightedPartitionCount_add (fun _ ↦ 1) (fun _ ↦ 1) i
  rw [sq, PowerSeries.coeff_mul, h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_coeff_pentagonalSeries_le ab.1) (abs_coeff_pentagonalSeries_le ab.2)
    (abs_nonneg _) (by positivity)

private lemma coeff_C_mul_laurent (a : ℤ) (g : LaurentPolynomial ℤ) (m : ℤ) :
    (LaurentPolynomial.C a * g).coeff m = a * g.coeff m := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add]
    change ((LaurentPolynomial.C a * p).coeff + (LaurentPolynomial.C a * q).coeff) m =
      a * (p.coeff + q.coeff) m
    rw [Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T b s =>
    rw [← mul_assoc, ← map_mul, coeff_C_mul_T, coeff_C_mul_T]
    split_ifs <;> ring

/-- Unconditional absolute-sum bound $\sum_{m = -n}^n |M_k(m, n)| \le p_{k + 4}(n)$ valid for all
$k, n \in \mathbb{N}$ (including $k = 0, 1$). -/
theorem sum_Icc_abs_kCrankCount_le (k n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |kCrankCount k m n| ≤
      (coloredPartitionCount (k + 4) n : ℤ) := by
  have hrel : kCrankFormalSeries k =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (PowerSeries.pentagonalSeries ℤ ^ 2) * kCrankFormalSeries (k + 2) := by
    rw [kCrankFormalSeries_def, kCrankFormalSeries_def, ← mul_assoc, ← mul_assoc]
    congr 2
    rw [← map_mul, ← val_pentagonalSeriesUnit, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_add]
    congr 1; omega
  have hadd : (coloredPartitionCount (k + 4) n : ℤ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (coloredPartitionCount 2 ij.1 : ℤ) * (coloredPartitionCount (k + 2) ij.2 : ℤ) := by
    simp only [coloredPartitionCount_eq_weightedPartitionCount]
    have h1 := weightedPartitionCount_add (fun _ ↦ 2) (fun _ ↦ k + 2) n
    have h2 : (fun _ : ℕ ↦ 2 + (k + 2)) = (fun _ : ℕ ↦ k + 4) := by funext _; omega
    rw [h2] at h1
    exact_mod_cast h1
  have hpoint : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      |kCrankCount k m n| ≤
        ∑ ij ∈ Finset.antidiagonal n,
          (coloredPartitionCount 2 ij.1 : ℤ) * kCrankCount (k + 2) m ij.2 := by
    intro m _
    rw [kCrankCount_def, hrel, PowerSeries.coeff_mul, sum_laurent_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
    rw [PowerSeries.coeff_map, coeff_C_mul_laurent, abs_mul, ← kCrankCount_def,
      abs_of_nonneg (kCrankCount_nonneg (by omega : 2 ≤ k + 2) m ij.2)]
    exact mul_le_mul_of_nonneg_right (abs_coeff_pentagonalSeries_sq_le ij.1)
      (kCrankCount_nonneg (by omega : 2 ≤ k + 2) m ij.2)
  calc ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |kCrankCount k m n|
      ≤ ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ ij ∈ Finset.antidiagonal n,
            (coloredPartitionCount 2 ij.1 : ℤ) * kCrankCount (k + 2) m ij.2 :=
        Finset.sum_le_sum hpoint
    _ = ∑ ij ∈ Finset.antidiagonal n,
          (coloredPartitionCount 2 ij.1 : ℤ) *
            ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), kCrankCount (k + 2) m ij.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ij _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ ij ∈ Finset.antidiagonal n,
          (coloredPartitionCount 2 ij.1 : ℤ) *
            ∑ m ∈ Finset.Icc (-(ij.2 : ℤ)) (ij.2 : ℤ), kCrankCount (k + 2) m ij.2 := by
        refine Finset.sum_congr rfl fun ij hij ↦ congrArg _ ?_
        have hle_n : ij.2 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
        refine (Finset.sum_subset (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩) fun m _ hmnot ↦ ?_).symm
        rw [Finset.mem_Icc] at hmnot
        exact kCrankCount_eq_zero_of_lt_natAbs (by omega)
    _ = (coloredPartitionCount (k + 4) n : ℤ) := by
        rw [hadd]
        exact Finset.sum_congr rfl fun ij _ ↦ by rw [sum_Icc_kCrankCount]

/-- Norm bound $\|A_k(r; n)\| \le p_k(n)$ for $k \ge 2$. -/
theorem norm_kCrankRootCoeff_le_of_two_le {k : ℕ} (hk : 2 ≤ k) (r : ℝ) (n : ℕ) :
    ‖kCrankRootCoeff k r n‖ ≤ (coloredPartitionCount k n : ℝ) := by
  rw [kCrankRootCoeff_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖(kCrankCount k m n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ))‖ =
      (kCrankCount k m n : ℝ) := by
    intro m _
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) =
          (((2 * Real.pi * r * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast kCrankCount_nonneg hk m n)]
  rw [Finset.sum_congr rfl hterm]
  exact_mod_cast (sum_Icc_kCrankCount k n).le

/-- Unconditional norm bound $\|A_k(r; n)\| \le p_{k + 4}(n)$ for all $k, n \in \mathbb{N}$. -/
theorem norm_kCrankRootCoeff_le (k : ℕ) (r : ℝ) (n : ℕ) :
    ‖kCrankRootCoeff k r n‖ ≤ (coloredPartitionCount (k + 4) n : ℝ) := by
  rw [kCrankRootCoeff_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖(kCrankCount k m n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ))‖ =
      ((|kCrankCount k m n| : ℤ) : ℝ) := by
    intro m _
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) =
          (((2 * Real.pi * r * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_intCast,
      Int.cast_abs]
  rw [Finset.sum_congr rfl hterm]
  exact_mod_cast sum_Icc_abs_kCrankCount_le k n

/-- Sharpness witness at $k = 1, n = 1$: $M_1(0, 1) = -1 < 0$ (Dyson's crank at $n = 1$), showing
that $k \ge 2$ is sharp in `kCrankCount_nonneg`. -/
theorem kCrankCount_one_zero_one : kCrankCount 1 0 1 = -1 := by
  have hsum := sum_Icc_kCrankCount 1 1
  have h1 : coloredPartitionCount 1 1 = 1 := by
    rw [coloredPartitionCount_eq_weightedPartitionCount, weightedPartitionCount_one]
  have hp0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff
      (Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
    rw [map_mul, Nat.Partition.constantCoeff_partitionSeries, mul_one, map_one] at h
    rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hcard0 : (default : (0 : ℕ).Partition).parts.card = 0 := by
    rw [Subsingleton.elim (default : (0 : ℕ).Partition) (Nat.Partition.indiscrete 0)]; simp
  have hcard1 : (default : (1 : ℕ).Partition).parts.card = 1 := by
    rw [Subsingleton.elim (default : (1 : ℕ).Partition) (Nat.Partition.indiscrete 1)]; simp
  have hpos1 : kCrankCount 1 1 1 = 1 := by
    rw [kCrankCount_def, kCrankFormalSeries_def, show (2 - ((1 : ℕ) : ℤ)) = 1 by norm_num,
      zpow_one, val_pentagonalSeriesUnit, PowerSeries.coeff_mul, sum_laurent_coeff]
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
    have h00 : ((PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (PowerSeries.pentagonalSeries ℤ) * partLengthGenSeries (LaurentPolynomial.T 1)).coeff 0) =
        1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply (partLengthGenSeries _),
        coeff_partLengthGenSeries, hp0, map_one, one_mul, Fintype.sum_unique, hcard0, pow_zero]
    have h01 : ((partLengthGenSeries
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)).coeff 1).coeff 1 = 0 := by
      rw [coeff_partLengthGenSeries, Fintype.sum_unique, hcard1, pow_one,
        LaurentPolynomial.T_apply]
      decide
    have h10 : ((partLengthGenSeries
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)).coeff 0) = 1 := by
      rw [coeff_partLengthGenSeries, Fintype.sum_unique, hcard0, pow_zero]
    rw [h00, one_mul, h01, zero_add, h10, mul_one, PowerSeries.coeff_mul, sum_laurent_coeff,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
    have hc1 : (PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (PowerSeries.pentagonalSeries ℤ)).coeff 1 *
        (partLengthGenSeries (LaurentPolynomial.T 1)).coeff 0 =
        LaurentPolynomial.C ((PowerSeries.pentagonalSeries ℤ).coeff 1) := by
      rw [PowerSeries.coeff_map, coeff_partLengthGenSeries, Fintype.sum_unique, hcard0, pow_zero,
        mul_one]
    rw [PowerSeries.coeff_map, hp0, LaurentPolynomial.C.map_one, one_mul, hc1,
      LaurentPolynomial.C_apply, ite_eq_right (by decide : ¬ (1 : ℤ) = 0), add_zero,
      coeff_partLengthGenSeries, Fintype.sum_unique, hcard1, pow_one, LaurentPolynomial.T_apply]
    decide
  have hneg1 : kCrankCount 1 (-1) 1 = 1 := by rw [kCrankCount_neg, hpos1]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [hIcc, h1] at hsum
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at hsum
  omega

end Papers.arxiv_2304_06316
