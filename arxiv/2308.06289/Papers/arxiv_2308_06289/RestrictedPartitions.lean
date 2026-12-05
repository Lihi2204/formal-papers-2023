module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qi-Yang Zheng, "Fibonacci-like property of partition function", arXiv:2308.06289 (2023-08-10),
https://arxiv.org/abs/2308.06289. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2308_06289/README.md. -/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Restricted Partition Generating Series and Triple-Product Preliminaries

Foundational lemmas for the paper *"Fibonacci-like property of partition function"* by Qi-Yang
Zheng (`arXiv:2308.06289`):

1. **Elementary Fibonacci-like partition inequality (`Nat.Partition.card_partition_le_add`)**:
   $p(n) \le p(n - 1) + p(n - 2)$ for all $n \ge 2$ via a direct combinatorial injection.
2. **Restricted partition generating series (`Nat.Partition.restrictedSeries`)**:
   ordinary generating series
   $\sum_{n=0}^{\infty} p(n \mid \mathrm{parts}\ \mathrm{satisfy}\ P) X^n$
   and its infinite-product factorization against Euler's pentagonal series when $P$ excludes three
   distinct residue classes $0, a, b \pmod M$ ($0 < a < b < M$).
3. **Triple-product specialization (`PowerSeries.tsum_negOnePow_mul_X_pow_sub_eq_tprod`,
   `QSeries.tsum_negOnePow_mul_pow_sub_eq_tprod`)**:
   both the formal power series identity in $R[\![X]\!]$ and the analytic identity on
   $\lVert q \rVert < 1$ over any complete normed field $\mathbb{k}$ for
   $\sum_{n=-\infty}^{\infty} (-1)^n q^{(2k+1)n(n+1)/2 - i n}
   = \prod_{n=0}^{\infty} (1 - q^{(2k+1)(n+1)})(1 - q^{(2k+1)n + i})(1 - q^{(2k+1)(n+1) - i})$.

## Main declarations

* `Nat.Partition.card_partition_le_add`
* `Nat.Partition.restrictedSeries`, `Nat.Partition.hasProd_restrictedSeries`,
  `Nat.Partition.restrictedSeries_eq_tprod`, `Nat.Partition.restrictedSeries_mul_tprod_eq_one`,
  `Nat.Partition.pentagonalSeries_mul_restrictedSeries_eq_tprod`,
  `Nat.Partition.partitionSeries_mul_tprod_eq_restrictedSeries`
* `PowerSeries.nonneg_jacobi_mod_sub_exp`, `PowerSeries.hasSum_negOnePow_mul_X_pow_sub`,
  `PowerSeries.hasProd_jacobi_mod_sub`, `PowerSeries.tsum_negOnePow_mul_X_pow_sub_eq_tprod`
* `QSeries.summable_negOnePow_mul_pow_sub`, `QSeries.hasSum_negOnePow_mul_pow_sub`,
  `QSeries.multipliable_jacobi_mod_sub`, `QSeries.hasProd_jacobi_mod_sub`,
  `QSeries.tsum_negOnePow_mul_pow_sub_eq_tprod`, `QSeries.tsum_negOnePow_mul_zpow_sub_eq_tprod`

## Source correspondence

* Introduction inequality (`main.tex`, Section 1): `Nat.Partition.card_partition_le_add`.
* Section 2 unnumbered lemma (`main.tex`, Section 2, cf. Andrews 1998, Corollary 2.9):
  `PowerSeries.tsum_negOnePow_mul_X_pow_sub_eq_tprod` (formal),
  `QSeries.tsum_negOnePow_mul_pow_sub_eq_tprod` and `QSeries.tsum_negOnePow_mul_zpow_sub_eq_tprod`
  (analytic on $\lVert q \rVert < 1$).
* Generating-series factorization for excluded residue classes (Section 2, final step):
  `Nat.Partition.pentagonalSeries_mul_restrictedSeries_eq_tprod` and
  `Nat.Partition.partitionSeries_mul_tprod_eq_restrictedSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06289

namespace Partition

open Nat.Partition

/-! ### Elementary Partition Inequality -/

private noncomputable def maxPartOfNoOne {n : ℕ} (hn : 2 ≤ n) (p : n.Partition) : ℕ :=
  let hne : p.parts.toFinset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hp0 : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
      Finset.notMem_empty x (h ▸ Multiset.mem_toFinset.mpr hx)
    have hsum := p.parts_sum
    rw [hp0, Multiset.sum_zero] at hsum
    omega
  p.parts.toFinset.max' hne

private lemma maxPartOfNoOne_mem {n : ℕ} (hn : 2 ≤ n) (p : n.Partition) :
    maxPartOfNoOne hn p ∈ p.parts := by
  dsimp [maxPartOfNoOne]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

private lemma two_le_maxPartOfNoOne {n : ℕ} (hn : 2 ≤ n) {p : n.Partition}
    (hp : 1 ∉ p.parts) : 2 ≤ maxPartOfNoOne hn p := by
  have hmem := maxPartOfNoOne_mem hn p
  have hpos := p.parts_pos hmem
  have hne : maxPartOfNoOne hn p ≠ 1 := fun h ↦ hp (h ▸ hmem)
  omega

private noncomputable def mapNoOneToSubTwo {n : ℕ} (hn : 2 ≤ n)
    (x : {p : n.Partition // 1 ∉ p.parts}) : (n - 2).Partition where
  parts := x.1.parts.erase (maxPartOfNoOne hn x.1) +
    Multiset.replicate (maxPartOfNoOne hn x.1 - 2) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact x.1.parts_pos (Multiset.erase_subset _ _ hi)
    · rw [(Multiset.mem_replicate.mp hi).2]
      exact Nat.one_pos
  parts_sum := by
    have hmem := maxPartOfNoOne_mem hn x.1
    have hM2 := two_le_maxPartOfNoOne hn x.2
    have hMn : maxPartOfNoOne hn x.1 ≤ n := le_of_mem_parts hmem
    have hsum_add : maxPartOfNoOne hn x.1 + (x.1.parts.erase (maxPartOfNoOne hn x.1)).sum = n := by
      simpa [x.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private lemma mapNoOneToSubTwo_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (mapNoOneToSubTwo hn) := by
  intro x y hxy
  have hparts := congrArg Nat.Partition.parts hxy
  have hcount1 := congrArg (Multiset.count 1) hparts
  have hx1 : 1 ∉ x.1.parts.erase (maxPartOfNoOne hn x.1) :=
    fun h ↦ x.2 (Multiset.erase_subset _ _ h)
  have hy1 : 1 ∉ y.1.parts.erase (maxPartOfNoOne hn y.1) :=
    fun h ↦ y.2 (Multiset.erase_subset _ _ h)
  simp only [mapNoOneToSubTwo, Multiset.count_add, Multiset.count_eq_zero_of_notMem hx1,
    Multiset.count_eq_zero_of_notMem hy1, zero_add, Multiset.count_replicate, ↓reduceIte] at hcount1
  have hMx := two_le_maxPartOfNoOne hn x.2
  have hMy := two_le_maxPartOfNoOne hn y.2
  have hMeq : maxPartOfNoOne hn x.1 = maxPartOfNoOne hn y.1 := by omega
  dsimp only [mapNoOneToSubTwo] at hparts
  rw [hMeq] at hparts
  have herase := add_right_cancel hparts
  ext1
  exact Nat.Partition.ext (by
    rw [← Multiset.cons_erase (maxPartOfNoOne_mem hn x.1),
      ← Multiset.cons_erase (maxPartOfNoOne_mem hn y.1), hMeq, herase])

/-- Elementary partition inequality $p(n) \le p(n - 1) + p(n - 2)$ for $n \ge 2$. -/
theorem card_partition_le_add (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card n.Partition ≤ Fintype.card (n - 1).Partition + Fintype.card (n - 2).Partition := by
  classical
  have hcard_split :
      (Finset.univ.filter fun p : n.Partition ↦ 1 ∈ p.parts).card +
        (Finset.univ.filter fun p : n.Partition ↦ 1 ∉ p.parts).card =
        (Finset.univ : Finset n.Partition).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun p : n.Partition ↦ 1 ∈ p.parts)
  have hsplit : Fintype.card n.Partition =
      Fintype.card {p : n.Partition // 1 ∈ p.parts} +
      Fintype.card {p : n.Partition // 1 ∉ p.parts} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ, ← hcard_split]
  have h1 : Fintype.card {p : n.Partition // 1 ∈ p.parts} = Fintype.card (n - 1).Partition :=
    Fintype.card_congr (partitionWithPartEquiv (by decide : 1 ≤ 1) (by omega : 1 ≤ n))
  have h2 : Fintype.card {p : n.Partition // 1 ∉ p.parts} ≤ Fintype.card (n - 2).Partition :=
    Fintype.card_le_of_injective (mapNoOneToSubTwo hn) (mapNoOneToSubTwo_injective hn)
  omega

/-! ### Restricted Partition Generating Series -/

section RestrictedSeries

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-- Ordinary generating series
$\sum_{n=0}^{\infty} p(n \mid \mathrm{parts}\ \mathrm{satisfy}\ P) X^n \in R[\![X]\!]$. -/
noncomputable def restrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop) [DecidablePred P] :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(restricted n P) : R)

lemma restrictedSeries_def (R : Type*) [Semiring R] (P : ℕ → Prop) [DecidablePred P] :
    restrictedSeries R P = PowerSeries.mk fun n ↦ (#(restricted n P) : R) :=
  rfl

@[simp, grind =]
lemma coeff_restrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (restrictedSeries R P).coeff n = (#(restricted n P) : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma constantCoeff_restrictedSeries (R : Type*) [Semiring R] (P : ℕ → Prop) [DecidablePred P] :
    (restrictedSeries R P).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_restrictedSeries]
  have h0 : restricted 0 P = {default} := by
    ext p
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim p default
    · rintro rfl; simp
  rw [h0, Finset.card_singleton, Nat.cast_one]

@[simp]
lemma map_restrictedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (P : ℕ → Prop) [DecidablePred P] :
    PowerSeries.map f (restrictedSeries R P) = restrictedSeries S P := by
  ext n
  simp

/-- Infinite product representation of `Nat.Partition.restrictedSeries` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_restrictedSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun i : ℕ ↦ if P (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (restrictedSeries R P) := by
  simpa only [restrictedSeries_def] using hasProd_powerSeriesMk_card_restricted R P

/-- Equality form of the Euler infinite product for `Nat.Partition.restrictedSeries`. -/
theorem restrictedSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] (P : ℕ → Prop) [DecidablePred P] :
    restrictedSeries R P =
      ∏' i : ℕ, if P (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 :=
  (hasProd_restrictedSeries R P).tprod_eq.symm

private lemma hasProd_ite_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    (Q : ℕ → Prop) [DecidablePred Q] :
    HasProd (fun i : ℕ ↦ if Q (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.range d, if Q (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun d i hi ↦ ?_
  have hle : d + 1 ≤ i + 1 := Nat.succ_le_succ (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  by_cases hq : Q (i + 1)
  · simp only [hq, ↓reduceIte, sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
  · simp [hq]

private lemma restrictedSeries_mul_mk_eq_one (R : Type*) [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] :
    restrictedSeries R P *
        (PowerSeries.mk fun d ↦ PowerSeries.coeff d
          (∏ i ∈ Finset.range d, if P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)) =
      1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_restrictedSeries R P).mul (hasProd_ite_one_sub_X_pow R P)
  have hterm :
      (fun i : ℕ ↦
        (if P (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
          (if P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)) =
      fun _ ↦ (1 : R⟦X⟧) := by
    ext1 i
    by_cases hp : P (i + 1)
    · simp only [hp, ↓reduceIte]
      simp_rw [pow_mul]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · simp [hp]
  rw [hterm] at hmul
  exact hmul.unique hasProd_one

/-- Multiplicative cancellation between `restrictedSeries R P` and the retained-part Euler factors
over any Hausdorff commutative ring `R`. -/
theorem restrictedSeries_mul_tprod_eq_one (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (P : ℕ → Prop) [DecidablePred P] :
    restrictedSeries R P *
        (∏' i : ℕ, if P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1) =
      1 := by
  rw [(hasProd_ite_one_sub_X_pow R P).tprod_eq]
  exact restrictedSeries_mul_mk_eq_one R P

private lemma dvd_ite_one_sub_X_pow {R : Type*} [CommRing R]
    (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (if Q (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1) - 1 :=
  fun d ↦ ⟨d, fun i hi ↦ by
    by_cases hq : Q (i + 1)
    · simp only [hq, ↓reduceIte, sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
    · simp [hq]⟩

private lemma dvd_one_sub_X_pow_linear {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M) (c : ℕ)
    (hc : 0 < c) :
    ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (M * n + c)) - 1 :=
  fun d ↦ ⟨d + 1, fun n hn ↦ by
    have hle : d + 1 ≤ M * n + c := by
      have : n ≤ M * n := Nat.le_mul_of_pos_left n hM
      omega
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)⟩

private lemma pred_mod_three_iff_mem {M a b : ℕ} (ha0 : 0 < a) (hab : a < b) (hbM : b < M)
    {P : ℕ → Prop} (hP : ∀ k : ℕ, P k ↔ ¬ k ≡ 0 [MOD M] ∧ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M])
    (r : ℕ) (hr : r < M) (n : ℕ) :
    ¬ P (M * n + r + 1) ↔ r = a - 1 ∨ r = b - 1 ∨ r = M - 1 := by
  rw [hP]
  simp only [Nat.ModEq, not_and, not_not]
  have hmod : (M * n + r + 1) % M = (r + 1) % M := by
    rw [add_assoc, Nat.mul_add_mod]
  have ha_mod : a % M = a := Nat.mod_eq_of_lt (hab.trans hbM)
  have hb_mod : b % M = b := Nat.mod_eq_of_lt hbM
  have h0_mod : 0 % M = 0 := Nat.zero_mod M
  rw [hmod, ha_mod, hb_mod, h0_mod]
  rcases Nat.lt_trichotomy (r + 1) M with hlt | heq | hgt
  · rw [Nat.mod_eq_of_lt hlt]
    constructor
    · intro h
      by_cases h1 : r + 1 = 0
      · omega
      · by_cases h2 : r + 1 = a
        · left; omega
        · right; left; have := h h1 h2; omega
    · rintro (rfl | rfl | rfl)
      · intro _ h; exact absurd (by omega : a - 1 + 1 = a) h
      · intro _ _; omega
      · omega
  · rw [heq, Nat.mod_self]
    constructor
    · intro _; right; right; omega
    · intro _ h1 _; exact absurd rfl h1
  · omega

/-- Factorization of `PowerSeries.pentagonalSeries R * restrictedSeries R P` when `P` excludes
three distinct residue classes `0, a, b` modulo `M` (`0 < a < b < M`). -/
theorem pentagonalSeries_mul_restrictedSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {M a b : ℕ} (ha0 : 0 < a) (hab : a < b) (hbM : b < M)
    {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ k : ℕ, P k ↔ ¬ k ≡ 0 [MOD M] ∧ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M]) :
    pentagonalSeries R * restrictedSeries R P =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) *
        (1 - X ^ (M * n + b)) := by
  have hM0 : M ≠ 0 := by omega
  have hMpos : 0 < M := by omega
  let g : ℕ → R⟦X⟧ := fun i ↦ if ¬ P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1
  let h : ℕ → R⟦X⟧ := fun i ↦ if P (i + 1) then (1 - (X : R⟦X⟧) ^ (i + 1)) else 1
  have hgh : (∏' i : ℕ, g i) * (∏' i : ℕ, h i) = pentagonalSeries R := by
    rw [tprod_mul_tprod (dvd_ite_one_sub_X_pow (fun k ↦ ¬ P k)) (dvd_ite_one_sub_X_pow P),
      ← WithPiTopology.tprod_one_sub_X_pow R]
    refine tprod_congr fun i ↦ ?_
    by_cases hp : P (i + 1) <;> simp [hp]
  have hleft : pentagonalSeries R * restrictedSeries R P = ∏' i : ℕ, g i := by
    rw [← hgh, mul_assoc, mul_comm (∏' i : ℕ, h i) (restrictedSeries R P),
      restrictedSeries_mul_tprod_eq_one R P, mul_one]
  rw [hleft, tprod_eq_prod_range_tprod_mul_add hM0 (dvd_ite_one_sub_X_pow (fun k ↦ ¬ P k))]
  have ha_mem : a - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hb_mem : b - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hM_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hab_ne : b - 1 ≠ a - 1 := by omega
  have haM_ne : M - 1 ≠ a - 1 := by omega
  have hbM_ne : M - 1 ≠ b - 1 := by omega
  have hb_mem' : b - 1 ∈ (Finset.range M).erase (a - 1) :=
    Finset.mem_erase.mpr ⟨hab_ne, hb_mem⟩
  have hM_mem'' : M - 1 ∈ ((Finset.range M).erase (a - 1)).erase (b - 1) :=
    Finset.mem_erase.mpr ⟨hbM_ne, Finset.mem_erase.mpr ⟨haM_ne, hM_mem⟩⟩
  rw [← Finset.mul_prod_erase (Finset.range M) _ ha_mem,
    ← Finset.mul_prod_erase ((Finset.range M).erase (a - 1)) _ hb_mem',
    ← Finset.mul_prod_erase (((Finset.range M).erase (a - 1)).erase (b - 1)) _ hM_mem'']
  have hrest :
      (∏ r ∈ (((Finset.range M).erase (a - 1)).erase (b - 1)).erase (M - 1),
        ∏' n : ℕ, g (M * n + r)) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hr
    rcases hr with ⟨hrM, rba, rha, hrlt⟩
    have h1 : ∀ n : ℕ, g (M * n + r) = 1 := fun n ↦ by
      have hnot : ¬ ¬ P (M * n + r + 1) := by
        rw [pred_mod_three_iff_mem ha0 hab hbM hP r hrlt n]
        tauto
      simp [g, hnot]
    simp [h1]
  rw [hrest, mul_one]
  have hfa : (∏' n : ℕ, g (M * n + (a - 1))) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + a)) := by
    refine tprod_congr fun n ↦ ?_
    have hmem : ¬ P (M * n + (a - 1) + 1) :=
      (pred_mod_three_iff_mem ha0 hab hbM hP (a - 1) (by omega) n).mpr (Or.inl rfl)
    have hidx : M * n + (a - 1) + 1 = M * n + a := by omega
    rw [hidx] at hmem
    dsimp only [g]
    rw [hidx, ite_eq_left hmem]
  have hfb : (∏' n : ℕ, g (M * n + (b - 1))) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + b)) := by
    refine tprod_congr fun n ↦ ?_
    have hmem : ¬ P (M * n + (b - 1) + 1) :=
      (pred_mod_three_iff_mem ha0 hab hbM hP (b - 1) (by omega) n).mpr (Or.inr (Or.inl rfl))
    have hidx : M * n + (b - 1) + 1 = M * n + b := by omega
    rw [hidx] at hmem
    dsimp only [g]
    rw [hidx, ite_eq_left hmem]
  have hfM : (∏' n : ℕ, g (M * n + (M - 1))) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * (n + 1))) := by
    refine tprod_congr fun n ↦ ?_
    have hmem : ¬ P (M * n + (M - 1) + 1) :=
      (pred_mod_three_iff_mem ha0 hab hbM hP (M - 1) (by omega) n).mpr (Or.inr (Or.inr rfl))
    have hidx : M * n + (M - 1) + 1 = M * (n + 1) := by rw [mul_add, mul_one]; omega
    rw [hidx] at hmem
    dsimp only [g]
    rw [hidx, ite_eq_left hmem]
  rw [hfa, hfb, hfM]
  have hdM := dvd_one_sub_X_pow_linear (R := R) hMpos M hMpos
  have hda := dvd_one_sub_X_pow_linear (R := R) hMpos a ha0
  have hdb := dvd_one_sub_X_pow_linear (R := R) hMpos b (ha0.trans hab)
  have hdM' : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (M * (n + 1))) - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hdM d
    exact ⟨B, fun n hn ↦ by simpa [mul_add, mul_one] using hB n hn⟩
  have hMa : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣
        (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - (X : R⟦X⟧) ^ (M * n + a)) - 1 := fun d ↦ by
    obtain ⟨B1, hB1⟩ := hdM' d
    obtain ⟨B2, hB2⟩ := hda d
    refine ⟨max B1 B2, fun n hn ↦ ?_⟩
    rw [show (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) - 1 =
      ((1 - X ^ (M * (n + 1))) - 1) * (1 - X ^ (M * n + a)) + ((1 - X ^ (M * n + a)) - 1) by
      ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB1 n (le_of_max_le_left hn)) _)
      (hB2 n (le_of_max_le_right hn))
  rw [show (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + a))) *
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + b))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * (n + 1))))) =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + a)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * n + b))) by ring,
    tprod_mul_tprod hdM' hda, tprod_mul_tprod hMa hdb]

/-- Generating-series representation of `restrictedSeries R P` via `partitionSeries R` when `P`
excludes three distinct residue classes `0, a, b` modulo `M` (`0 < a < b < M`). -/
theorem partitionSeries_mul_tprod_eq_restrictedSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {M a b : ℕ} (ha0 : 0 < a) (hab : a < b) (hbM : b < M)
    {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ k : ℕ, P k ↔ ¬ k ≡ 0 [MOD M] ∧ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M]) :
    partitionSeries R *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) *
          (1 - X ^ (M * n + b))) =
      restrictedSeries R P := by
  rw [← pentagonalSeries_mul_restrictedSeries_eq_tprod R ha0 hab hbM hP, ← mul_assoc,
    partitionSeries_mul_pentagonalSeries R, one_mul]

end RestrictedSeries
end Partition

namespace FormalSeries

open PowerSeries
open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Formal Triple-Product Specialization (Section 2 Lemma) -/

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

/-- For `0 ≤ i ≤ 2 * k + 1` and every `n : ℤ`, the exponent `(2 * k + 1) * n * (n + 1) / 2 - i * n`
is nonnegative. -/
lemma nonneg_jacobi_mod_sub_exp {k i : ℕ} (hi : i ≤ 2 * k + 1) (n : ℤ) :
    (0 : ℤ) ≤ (2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ r =>
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
      have hdiv : ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) = 2 * (t : ℤ) := by
        exact_mod_cast ht
      have hmul : 2 * (r + 1) ≤ (r + 1) * (r + 1 + 1) := by nlinarith
      have hge : (r + 1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast (by omega : r + 1 ≤ t)
      have hiZ : (i : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hi
      have heq : (2 * k + 1 : ℤ) * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) / 2 =
          (2 * k + 1 : ℤ) * (t : ℤ) := by
        rw [mul_assoc, hdiv, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [Int.ofNat_eq_natCast, heq]
      push_cast
      have h1 : (i : ℤ) * ((r : ℤ) + 1) ≤ (2 * k + 1 : ℤ) * ((r : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right hiZ (by positivity)
      have h2 : (2 * k + 1 : ℤ) * ((r : ℤ) + 1) ≤ (2 * k + 1 : ℤ) * (t : ℤ) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
  | negSucc r =>
    rw [Int.negSucc_eq]
    have hnn : (0 : ℤ) ≤ (2 * k + 1 : ℤ) * (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) := by
      have : (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) = (r + 1 : ℤ) * (r : ℤ) := by ring
      rw [mul_assoc, this]
      positivity
    have hd : (0 : ℤ) ≤ (2 * k + 1 : ℤ) * (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) / 2 :=
      Int.ediv_nonneg hnn (by norm_num)
    have hsub : (0 : ℤ) ≤ -((i : ℤ) * -(r + 1 : ℤ)) := by
      rw [mul_neg, neg_neg]
      positivity
    linarith

private lemma jacobi_mod_sub_exp_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) (n : ℤ) :
    ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat =
      match -n with
      | Int.ofNat m => i * (m * (m + 1) / 2) + (2 * k + 1 - i) * (m * (m - 1) / 2)
      | Int.negSucc m => i * (m * (m + 1) / 2) + (2 * k + 1 - i) * ((m + 1) * (m + 2) / 2) := by
  have hnn := nonneg_jacobi_mod_sub_exp hi n
  refine Int.ofNat.inj ?_
  rw [Int.ofNat_eq_natCast, Int.natCast_toNat_eq_self.mpr hnn, Int.ofNat_eq_natCast]
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ r =>
      have hneg : -(Int.ofNat (r + 1)) = Int.negSucc r := rfl
      rw [hneg]
      dsimp only
      obtain ⟨t1, ht1⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
      obtain ⟨t2, ht2⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
      have hdiv1 : r * (r + 1) / 2 = t1 := by omega
      have hdiv2 : (r + 1) * (r + 2) / 2 = t2 := by
        rw [show r + 2 = r + 1 + 1 by rfl, ht2]
        omega
      have hdiv2Z : ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) = 2 * (t2 : ℤ) := by
        exact_mod_cast ht2
      rw [Int.ofNat_eq_natCast, mul_assoc (2 * (k : ℤ) + 1), hdiv2Z,
        mul_left_comm (2 * (k : ℤ) + 1) 2, Int.mul_ediv_cancel_left _ (by norm_num),
        hdiv1, hdiv2]
      have hki : ((2 * k + 1 - i : ℕ) : ℤ) = 2 * k + 1 - i := by omega
      have ht12 : t2 = t1 + (r + 1) := Nat.eq_of_mul_eq_mul_left two_pos (by
        rw [Nat.mul_add, ← ht1, ← ht2]; ring)
      have ht12Z : (t2 : ℤ) = (t1 : ℤ) + ((r : ℤ) + 1) := by exact_mod_cast ht12
      have hidiff : (i : ℤ) * (t2 : ℤ) - (i : ℤ) * (t1 : ℤ) = (i : ℤ) * ((r : ℤ) + 1) := by
        rw [ht12Z]; ring
      push_cast
      rw [hki]
      linarith
  | negSucc r =>
    have hneg : -(Int.negSucc r) = Int.ofNat (r + 1) := rfl
    rw [hneg]
    dsimp only
    obtain ⟨t1, ht1⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self r)
    obtain ⟨t2, ht2⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
    have hdiv1 : (r + 1) * (r + 1 - 1) / 2 = t1 := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]; omega
    have hdiv2 : (r + 1) * (r + 1 + 1) / 2 = t2 := by omega
    have hdiv1Z : (Int.negSucc r) * (Int.negSucc r + 1) = 2 * (t1 : ℤ) := by
      rw [Int.negSucc_eq]
      have h1 : (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) = (r : ℤ) * (r + 1) := by ring
      rw [h1]
      exact_mod_cast ht1
    rw [mul_assoc (2 * (k : ℤ) + 1), hdiv1Z, mul_left_comm (2 * (k : ℤ) + 1) 2,
      Int.mul_ediv_cancel_left _ (by norm_num), hdiv1, hdiv2]
    have hki : ((2 * k + 1 - i : ℕ) : ℤ) = 2 * k + 1 - i := by omega
    have ht12 : t2 = t1 + (r + 1) := Nat.eq_of_mul_eq_mul_left two_pos (by
      rw [Nat.mul_add, ← ht1, ← ht2]; ring)
    have ht12Z : (t2 : ℤ) = (t1 : ℤ) + ((r : ℤ) + 1) := by exact_mod_cast ht12
    have hidiff : (i : ℤ) * (t2 : ℤ) - (i : ℤ) * (t1 : ℤ) = (i : ℤ) * ((r : ℤ) + 1) := by
      rw [ht12Z]; ring
    rw [Int.negSucc_eq]
    push_cast
    rw [hki]
    linarith

private lemma jacobiTerm_neg_X_pow_eq {R : Type*} [CommRing R] {k i : ℕ} (hi : i ≤ 2 * k + 1)
    (n : ℤ) :
    jacobiTerm (-(X : R⟦X⟧) ^ i) (-(X : R⟦X⟧) ^ (2 * k + 1 - i)) (-n) =
      (Int.negOnePow n : R⟦X⟧) *
        (X : R⟦X⟧) ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat) := by
  have hexp := jacobi_mod_sub_exp_eq hi n
  have hparity : ∀ m : ℕ, (-1 : R⟦X⟧) ^ (m * (m + 1) / 2 + m * (m - 1) / 2) = (-1 : R⟦X⟧) ^ m := by
    intro m
    have hsum : m * (m + 1) / 2 + m * (m - 1) / 2 = m * m := by
      cases m with
      | zero => rfl
      | succ r =>
        have h1 := two_mul_tri_nat r
        have h2 := two_mul_tri_nat (r + 1)
        rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r]
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        rw [Nat.mul_add, h1, h2]
        ring
    rw [hsum]
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · rw [(show Even ((2 * t) * (2 * t)) from ⟨2 * t * t, by ring⟩).neg_one_pow,
        (show Even (2 * t) from ⟨t, by ring⟩).neg_one_pow]
    · rw [(show Odd ((2 * t + 1) * (2 * t + 1)) from ⟨2 * t * t + 2 * t, by ring⟩).neg_one_pow,
        (show Odd (2 * t + 1) from ⟨t, by ring⟩).neg_one_pow]
  cases hn : -n with
  | ofNat m =>
    have hn_cast : -n = (m : ℤ) := by rw [hn, Int.ofNat_eq_natCast]
    have hn' : n = -(m : ℤ) := by omega
    rw [hexp, hn]; dsimp only
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast, hn',
      neg_pow ((X : R⟦X⟧) ^ i), neg_pow ((X : R⟦X⟧) ^ (2 * k + 1 - i)),
      ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add, hparity m,
      Int.negOnePow_neg, Int.coe_negOnePow, Int.natAbs_natCast]
  | negSucc m =>
    have hn_cast : -n = Int.negSucc m := hn
    have hn' : n = ((m + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq] at hn_cast
      omega
    rw [hexp, hn]; dsimp only
    rw [jacobiTerm_negSucc, hn',
      neg_pow ((X : R⟦X⟧) ^ i), neg_pow ((X : R⟦X⟧) ^ (2 * k + 1 - i)),
      ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add,
      show m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 =
        (m + 1) * (m + 1 + 1) / 2 + (m + 1) * (m + 1 - 1) / 2 by
        rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, add_comm],
      hparity (m + 1), Int.coe_negOnePow, Int.natAbs_natCast]

/-- Series convergence for the Section 2 lemma in `R⟦X⟧`. -/
theorem hasSum_negOnePow_mul_X_pow_sub (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k i : ℕ} (hi0 : 0 < i) (hi : i < 2 * k + 1) :
    HasSum
      (fun n : ℤ ↦
        (Int.negOnePow n : R⟦X⟧) *
          (X : R⟦X⟧) ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat))
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i))) := by
  have ha : constantCoeff (-(X : R⟦X⟧) ^ i) = 0 := by
    rw [map_neg, map_pow, constantCoeff_X, zero_pow hi0.ne', neg_zero]
  have hb : constantCoeff (-(X : R⟦X⟧) ^ (2 * k + 1 - i)) = 0 := by
    rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hjtp := jacobi_triple_product ha hb
  have hab : (-(X : R⟦X⟧) ^ i) * (-(X : R⟦X⟧) ^ (2 * k + 1 - i)) = (X : R⟦X⟧) ^ (2 * k + 1) := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_of_le hi.le]
  rw [hab] at hjtp
  have h1 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) - 1 := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))⟩
  have h2 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * n + i)) - 1 := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))⟩
  have h3 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1) - i)) - 1 := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      rw [sub_sub_cancel_left]
      have hmul : d + 1 ≤ (2 * k + 1) * n := by nlinarith
      have hle : d + 1 ≤ (2 * k + 1) * (n + 1) - i := by
        rw [mul_add, mul_one]
        omega
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)⟩
  have h12 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (X : R⟦X⟧) ^ (d + 1) ∣
        (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) *
          (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * n + i)) - 1 := fun d ↦ by
    obtain ⟨B1, hB1⟩ := h1 d
    obtain ⟨B2, hB2⟩ := h2 d
    refine ⟨max B1 B2, fun n hn ↦ ?_⟩
    rw [show (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) - 1 =
      ((1 - X ^ ((2 * k + 1) * (n + 1))) - 1) * (1 - X ^ ((2 * k + 1) * n + i)) +
      ((1 - X ^ ((2 * k + 1) * n + i)) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB1 n (le_of_max_le_left hn)) _)
      (hB2 n (le_of_max_le_right hn))
  have hprod_eq :
      (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ (2 * k + 1)) ^ (n + 1))) *
          (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ i) * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n)) *
          (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ (2 * k + 1 - i)) * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n)) =
        ∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
            (1 - X ^ ((2 * k + 1) * (n + 1) - i)) := by
    have p0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ (2 * k + 1)) ^ (n + 1))) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) :=
      tprod_congr fun n ↦ by rw [← pow_mul]
    have p1 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ i) * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n)) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * n + i)) :=
      tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm i, ← sub_eq_add_neg]
    have p2 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ (2 * k + 1 - i)) * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n)) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1) - i)) :=
      tprod_congr fun n ↦ by
        rw [← pow_mul, neg_mul, ← pow_add, ← sub_eq_add_neg,
          show 2 * k + 1 - i + (2 * k + 1) * n = (2 * k + 1) * (n + 1) - i by
            rw [mul_add, mul_one]; omega]
    rw [p0, p1, p2, tprod_mul_tprod h1 h2, tprod_mul_tprod h12 h3]
  have hs := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_jacobiTerm ha hb)
  rw [← (hasSum_jacobiTerm ha hb).tsum_eq, ← hjtp, hprod_eq] at hs
  exact hs.congr_fun fun n ↦ (jacobiTerm_neg_X_pow_eq (R := R) hi.le n).symm

/-- Product convergence for the Section 2 lemma in `R⟦X⟧`. -/
theorem hasProd_jacobi_mod_sub (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k i : ℕ} (hi0 : 0 < i) (hi : i < 2 * k + 1) :
    HasProd
      (fun n : ℕ ↦
        (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i)))
      (∑' n : ℤ,
        (Int.negOnePow n : R⟦X⟧) *
          (X : R⟦X⟧) ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) := by
  have h := (hasSum_negOnePow_mul_X_pow_sub R hi0 hi).tsum_eq
  rw [h]
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := R) (fun d ↦ Finset.range (d + 1))
    (g := fun n : ℕ ↦
      (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
        (1 - X ^ ((2 * k + 1) * (n + 1) - i)))
    fun d n hn ↦ by
      have hle : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      have hd1 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1)) :=
        pow_dvd_pow _ (by nlinarith)
      have hd2 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ ((2 * k + 1) * n + i) :=
        pow_dvd_pow _ (by nlinarith)
      have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1) - i) :=
        pow_dvd_pow _ (by
          have : d + 1 ≤ (2 * k + 1) * n := by nlinarith
          rw [mul_add, mul_one]; omega)
      rw [show (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i)) - 1 =
        -(X ^ ((2 * k + 1) * (n + 1)) * ((1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i)))) -
          X ^ ((2 * k + 1) * n + i) * (1 - X ^ ((2 * k + 1) * (n + 1) - i)) -
          X ^ ((2 * k + 1) * (n + 1) - i) by ring]
      exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hd1 _))
        (dvd_mul_of_dvd_left hd2 _)) hd3
  have htprod :
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i))) =
      mk fun d ↦ coeff d
        (∏ n ∈ Finset.range (d + 1),
          (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
            (1 - X ^ ((2 * k + 1) * (n + 1) - i))) :=
    hprod.tprod_eq
  rw [htprod]
  exact hprod

/-- **Section 2 lemma (formal power series form)**: over any Hausdorff commutative ring `R`, for
`0 < i < 2 * k + 1`,
$\sum_{n = -\infty}^{\infty} (-1)^n X^{(2k + 1) n (n + 1) / 2 - i n}
= \prod_{n = 0}^{\infty} (1 - X^{(2k + 1)(n + 1)}) (1 - X^{(2k + 1)n + i})
  (1 - X^{(2k + 1)(n + 1) - i})$. -/
theorem tsum_negOnePow_mul_X_pow_sub_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k i : ℕ} (hi0 : 0 < i) (hi : i < 2 * k + 1) :
    (∑' n : ℤ,
        (Int.negOnePow n : R⟦X⟧) *
          (X : R⟦X⟧) ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) =
      ∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ ((2 * k + 1) * (n + 1))) * (1 - X ^ ((2 * k + 1) * n + i)) *
          (1 - X ^ ((2 * k + 1) * (n + 1) - i)) :=
  (hasSum_negOnePow_mul_X_pow_sub R hi0 hi).tsum_eq

end FormalSeries

namespace QSeries

/-! ### Analytic Triple-Product Specialization on `‖q‖ < 1` (Section 2 Lemma) -/

section AnalyticSection2Lemma

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos' {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma pos_jacobi_mod_sub_exp {k i : ℕ} (hi0 : 0 < i) (hi : i < 2 * k + 1)
    {n : ℤ} (hn : n ≠ 0) :
    (0 : ℤ) < (2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n := by
  cases n with
  | ofNat m =>
    rcases m with _ | r
    · exact absurd rfl hn
    · obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1))
      have hdiv : ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) = 2 * (t : ℤ) := by
        exact_mod_cast ht
      have hmul : 2 * (r + 1) ≤ (r + 1) * (r + 1 + 1) := by nlinarith
      have hge : (r + 1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast (by omega : r + 1 ≤ t)
      have hiZ : (i : ℤ) < 2 * k + 1 := by exact_mod_cast hi
      have heq : (2 * k + 1 : ℤ) * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) / 2 =
          (2 * k + 1 : ℤ) * (t : ℤ) := by
        rw [mul_assoc, hdiv, mul_left_comm, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [Int.ofNat_eq_natCast, heq]
      push_cast
      have h1 : (i : ℤ) * ((r : ℤ) + 1) < (2 * k + 1 : ℤ) * ((r : ℤ) + 1) :=
        mul_lt_mul_of_pos_right hiZ (by positivity)
      have h2 : (2 * k + 1 : ℤ) * ((r : ℤ) + 1) ≤ (2 * k + 1 : ℤ) * (t : ℤ) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
  | negSucc r =>
    rw [Int.negSucc_eq]
    have hnn : (0 : ℤ) ≤ (2 * k + 1 : ℤ) * (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) / 2 := by
      refine Int.ediv_nonneg ?_ (by norm_num)
      have : (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) + 1) = (r : ℤ) * (r + 1) := by ring
      rw [mul_assoc, this]
      positivity
    have hipos : (0 : ℤ) < -((i : ℤ) * -(r + 1 : ℤ)) := by
      rw [mul_neg, neg_neg]
      have : (0 : ℤ) < i := by exact_mod_cast hi0
      positivity
    linarith

omit [CompleteSpace 𝕜] in
private lemma zpow_exp_jacobi_mod_sub {q : 𝕜} (hq0 : q ≠ 0) (k : ℕ) (i n : ℤ) :
    (-1 : 𝕜) ^ (-n) * (q ^ (2 * k + 1)) ^ ((-n) * (-n - 1) / 2) * (q ^ i) ^ (-n) =
      (-1 : 𝕜) ^ n * q ^ ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n) := by
  have h1 : (-1 : 𝕜) ^ (-n) = (-1 : 𝕜) ^ n := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hexp_tri : (-n) * (-n - 1) / 2 = n * (n + 1) / 2 := by
    congr 1; ring
  have hdvd : (2 : ℤ) ∣ n * (n + 1) := even_iff_two_dvd.mp (Int.even_mul_succ_self n)
  have hmul_div : ((2 * k + 1 : ℤ) * (n * (n + 1) / 2)) =
      (2 * k + 1 : ℤ) * n * (n + 1) / 2 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Int.mul_ediv_cancel_left _ (by norm_num), mul_assoc, ht,
      mul_left_comm (2 * (k : ℤ) + 1) 2 t, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [h1, hexp_tri, ← zpow_natCast q (2 * k + 1), ← zpow_mul, ← zpow_mul,
    mul_assoc ((-1 : 𝕜) ^ n), ← zpow_add₀ hq0]
  push_cast
  rw [hmul_div, mul_neg, ← sub_eq_add_neg]

private lemma multipliable_one_sub_pow_add_const (m c : ℕ) (hm : 0 < m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (m * n + c) := by
  have hQ : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos' hq hm
  refine multipliable_one_sub_of_summable ?_
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_right (‖q‖ ^ c)).congr fun n ↦ ?_
  rw [norm_pow, norm_pow, pow_add, pow_mul]

/-- **Section 2 lemma (analytic `tsum = tprod` form, arbitrary integer `i`, `q ≠ 0`)**:
for `k : ℕ`, `i : ℤ`, `q ≠ 0`, and `‖q‖ < 1` in a complete normed field `𝕜`,
$\sum_{n = -\infty}^{\infty} (-1)^n q^{(2k+1)n(n+1)/2 - i n}
= \prod_{n = 0}^{\infty} (1 - q^{(2k+1)(n+1)})(1 - q^{(2k+1)n + i})(1 - q^{(2k+1)(n+1) - i})$. -/
theorem tsum_negOnePow_mul_zpow_sub_eq_tprod (k : ℕ) (i : ℤ) {q : 𝕜} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n)) =
      ∏' n : ℕ,
        (1 - q ^ ((2 * k + 1 : ℤ) * (n + 1))) *
        (1 - q ^ ((2 * k + 1 : ℤ) * n + i)) *
        (1 - q ^ ((2 * k + 1 : ℤ) * (n + 1) - i)) := by
  have hQ : ‖q ^ (2 * k + 1)‖ < 1 := norm_pow_lt_one_of_pos' hq (by omega)
  have hz : q ^ i ≠ 0 := zpow_ne_zero i hq0
  have hjtp := QCalculus.tsum_jacobi_triple_product hQ hz
  rw [← (Equiv.neg ℤ).tsum_eq] at hjtp
  simp only [Equiv.neg_apply] at hjtp
  have hL : (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n)) =
      ∑' n : ℤ, (-1 : 𝕜) ^ (-n) * (q ^ (2 * k + 1)) ^ ((-n) * (-n - 1) / 2) * (q ^ i) ^ (-n) :=
    tsum_congr fun n ↦ (zpow_exp_jacobi_mod_sub hq0 k i n).symm
  rw [hL, hjtp, _root_.QSeries.qPochhammerInf_eq_tprod _ hQ,
    _root_.QSeries.qPochhammerInf_eq_tprod _ hQ, _root_.QSeries.qPochhammerInf_eq_tprod _ hQ]
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * k + 1) * (q ^ (2 * k + 1)) ^ n :=
    multipliable_one_sub_of_summable <| by
      refine ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left
        ‖q ^ (2 * k + 1)‖).congr fun n ↦ by simp only [norm_mul, norm_pow]
  have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ i * (q ^ (2 * k + 1)) ^ n :=
    multipliable_one_sub_of_summable <| by
      refine ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left ‖q ^ i‖).congr fun n ↦ by
        simp only [norm_mul, norm_pow]
  have hm3 : Multipliable fun n : ℕ ↦ 1 - (q ^ (2 * k + 1) / q ^ i) * (q ^ (2 * k + 1)) ^ n :=
    multipliable_one_sub_of_summable <| by
      refine ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left
        ‖q ^ (2 * k + 1) / q ^ i‖).congr fun n ↦ by simp only [norm_mul, norm_pow]
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  refine tprod_congr fun n ↦ ?_
  have e1 : q ^ (2 * k + 1) * (q ^ (2 * k + 1)) ^ n = q ^ ((2 * k + 1 : ℤ) * (n + 1)) := by
    rw [← pow_succ', ← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  have e2 : q ^ i * (q ^ (2 * k + 1)) ^ n = q ^ ((2 * k + 1 : ℤ) * n + i) := by
    rw [← zpow_natCast (q ^ (2 * k + 1)) n, ← zpow_natCast q (2 * k + 1), ← zpow_mul,
      ← zpow_add₀ hq0]
    push_cast
    congr 1; ring
  have e3 : q ^ (2 * k + 1) / q ^ i * (q ^ (2 * k + 1)) ^ n =
      q ^ ((2 * k + 1 : ℤ) * (n + 1) - i) := by
    rw [← zpow_natCast (q ^ (2 * k + 1)) n, ← zpow_natCast q (2 * k + 1), ← zpow_sub₀ hq0,
      ← zpow_mul, ← zpow_add₀ hq0]
    push_cast
    congr 1; ring
  rw [e1, e2, e3]

/-- Summability of the bilateral series in the Section 2 lemma for `0 < i < 2 * k + 1` and
`‖q‖ < 1`. -/
theorem summable_negOnePow_mul_pow_sub (k i : ℕ) (hi0 : 0 < i) (hi : i < 2 * k + 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦
      (-1 : 𝕜) ^ n * q ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine (hasSum_ite_eq (0 : ℤ) (1 : 𝕜)).summable.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hpos : 0 < ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat := by
        have hz := pos_jacobi_mod_sub_exp hi0 hi hn
        omega
      rw [zero_pow hpos.ne', mul_zero]
  · have hQ : ‖q ^ (2 * k + 1)‖ < 1 := norm_pow_lt_one_of_pos' hq (by omega)
    have hz : q ^ (i : ℤ) ≠ 0 := zpow_ne_zero i hq0
    have hs := ((Equiv.neg ℤ).summable_iff.mpr
      (QCalculus.summable_norm_jacobi_triple_product hQ hz).of_norm)
    refine hs.congr fun n ↦ ?_
    change (-1 : 𝕜) ^ (-n) * (q ^ (2 * k + 1)) ^ ((-n) * (-n - 1) / 2) * (q ^ (i : ℤ)) ^ (-n) = _
    rw [zpow_exp_jacobi_mod_sub hq0 k i n,
      ← zpow_natCast q ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat,
      Int.natCast_toNat_eq_self.mpr (FormalSeries.nonneg_jacobi_mod_sub_exp hi.le n)]

/-- Multipliability of the infinite product in the Section 2 lemma for `i ≤ 2 * k + 1` and
`‖q‖ < 1`. -/
theorem multipliable_jacobi_mod_sub (k i : ℕ) (hi : i ≤ 2 * k + 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦
      (1 - q ^ ((2 * k + 1) * (n + 1))) * (1 - q ^ ((2 * k + 1) * n + i)) *
        (1 - q ^ ((2 * k + 1) * (n + 1) - i)) := by
  have m1 : Multipliable fun n : ℕ ↦ 1 - q ^ ((2 * k + 1) * (n + 1)) :=
    (multipliable_one_sub_pow_add_const (2 * k + 1) (2 * k + 1) (by omega) hq).congr fun n ↦ by
      rw [mul_add, mul_one]
  have m2 := multipliable_one_sub_pow_add_const (2 * k + 1) i (by omega) hq
  have m3 : Multipliable fun n : ℕ ↦ 1 - q ^ ((2 * k + 1) * (n + 1) - i) :=
    (multipliable_one_sub_pow_add_const (2 * k + 1) (2 * k + 1 - i) (by omega) hq).congr
      fun n ↦ by
        rw [show (2 * k + 1) * n + (2 * k + 1 - i) = (2 * k + 1) * (n + 1) - i by
          rw [mul_add, mul_one]; omega]
  exact (m1.mul m2).mul m3

/-- **Section 2 lemma (analytic `tsum = tprod` form)**: for `0 < i < 2 * k + 1` and `‖q‖ < 1` in
any complete normed field `𝕜`,
$\sum_{n = -\infty}^{\infty} (-1)^n q^{(2k + 1) n (n + 1) / 2 - i n}
= \prod_{n = 0}^{\infty} (1 - q^{(2k + 1)(n + 1)}) (1 - q^{(2k + 1)n + i})
  (1 - q^{(2k + 1)(n + 1) - i})$. -/
theorem tsum_negOnePow_mul_pow_sub_eq_tprod (k i : ℕ) (hi0 : 0 < i) (hi : i < 2 * k + 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) =
      ∏' n : ℕ,
        (1 - q ^ ((2 * k + 1) * (n + 1))) * (1 - q ^ ((2 * k + 1) * n + i)) *
          (1 - q ^ ((2 * k + 1) * (n + 1) - i)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hL : (∑' n : ℤ,
        (-1 : 𝕜) ^ n * (0 : 𝕜) ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn
        have hpos : 0 < ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat := by
          have hz := pos_jacobi_mod_sub_exp hi0 hi hn
          omega
        rw [zero_pow hpos.ne', mul_zero]
    have hR : (∏' n : ℕ,
        (1 - (0 : 𝕜) ^ ((2 * k + 1) * (n + 1))) * (1 - (0 : 𝕜) ^ ((2 * k + 1) * n + i)) *
          (1 - (0 : 𝕜) ^ ((2 * k + 1) * (n + 1) - i))) = 1 := by
      have hf : (fun n : ℕ ↦
          (1 - (0 : 𝕜) ^ ((2 * k + 1) * (n + 1))) * (1 - (0 : 𝕜) ^ ((2 * k + 1) * n + i)) *
            (1 - (0 : 𝕜) ^ ((2 * k + 1) * (n + 1) - i))) = fun _ ↦ (1 : 𝕜) := by
        ext1 n
        have e1 : (2 * k + 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        have e2 : (2 * k + 1) * n + i ≠ 0 := by omega
        have e3 : (2 * k + 1) * (n + 1) - i ≠ 0 := by
          have hk : 1 ≤ 2 * k + 1 := by omega
          have h1 : 2 * k + 1 ≤ (2 * k + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        simp [zero_pow e1, zero_pow e2, zero_pow e3]
      rw [hf, tprod_one]
    rw [hL, hR]
  · have h := tsum_negOnePow_mul_zpow_sub_eq_tprod k (i : ℤ) hq0 hq
    have hL :
        (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) =
          ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ ((2 * k + 1 : ℤ) * n * (n + 1) / 2 - (i : ℤ) * n) := by
      refine tsum_congr fun n ↦ ?_
      rw [← zpow_natCast q _,
        Int.natCast_toNat_eq_self.mpr (FormalSeries.nonneg_jacobi_mod_sub_exp hi.le n)]
    have hR :
        (∏' n : ℕ,
          (1 - q ^ ((2 * k + 1) * (n + 1))) * (1 - q ^ ((2 * k + 1) * n + i)) *
            (1 - q ^ ((2 * k + 1) * (n + 1) - i))) =
          ∏' n : ℕ,
            (1 - q ^ ((2 * k + 1 : ℤ) * (n + 1))) *
            (1 - q ^ ((2 * k + 1 : ℤ) * n + (i : ℤ))) *
            (1 - q ^ ((2 * k + 1 : ℤ) * (n + 1) - (i : ℤ))) := by
      refine tprod_congr fun n ↦ ?_
      have hle : i ≤ (2 * k + 1) * (n + 1) := by
        have h1 : 2 * k + 1 ≤ (2 * k + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have e1 : q ^ ((2 * k + 1) * (n + 1)) = q ^ ((2 * k + 1 : ℤ) * (n + 1)) := by
        rw [← zpow_natCast]; push_cast; rfl
      have e2 : q ^ ((2 * k + 1) * n + i) = q ^ ((2 * k + 1 : ℤ) * n + (i : ℤ)) := by
        rw [← zpow_natCast]; push_cast; rfl
      have e3 : q ^ ((2 * k + 1) * (n + 1) - i) = q ^ ((2 * k + 1 : ℤ) * (n + 1) - (i : ℤ)) := by
        rw [← zpow_natCast, Nat.cast_sub hle]; push_cast; rfl
      rw [e1, e2, e3]
    rw [hL, hR, h]

/-- **Section 2 lemma (analytic `HasSum` form)** for `0 < i < 2 * k + 1` and `‖q‖ < 1`. -/
theorem hasSum_negOnePow_mul_pow_sub (k i : ℕ) (hi0 : 0 < i) (hi : i < 2 * k + 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat))
      (∏' n : ℕ,
        (1 - q ^ ((2 * k + 1) * (n + 1))) * (1 - q ^ ((2 * k + 1) * n + i)) *
          (1 - q ^ ((2 * k + 1) * (n + 1) - i))) := by
  rw [← tsum_negOnePow_mul_pow_sub_eq_tprod k i hi0 hi hq]
  exact (summable_negOnePow_mul_pow_sub k i hi0 hi hq).hasSum

/-- **Section 2 lemma (analytic `HasProd` form)** for `0 < i < 2 * k + 1` and `‖q‖ < 1`. -/
theorem hasProd_jacobi_mod_sub (k i : ℕ) (hi0 : 0 < i) (hi : i < 2 * k + 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd
      (fun n : ℕ ↦
        (1 - q ^ ((2 * k + 1) * (n + 1))) * (1 - q ^ ((2 * k + 1) * n + i)) *
          (1 - q ^ ((2 * k + 1) * (n + 1) - i)))
      (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (((2 * k + 1 : ℤ) * n * (n + 1) / 2 - i * n).toNat)) := by
  rw [tsum_negOnePow_mul_pow_sub_eq_tprod k i hi0 hi hq]
  exact (multipliable_jacobi_mod_sub k i hi.le hq).hasProd

end AnalyticSection2Lemma

end QSeries

end Papers.arxiv_2308_06289
