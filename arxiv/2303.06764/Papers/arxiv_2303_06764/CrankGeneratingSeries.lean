module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.Defs
public import Papers.arxiv_2303_06764.QBinomialSeries
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Andrews–Garvan Bivariate Crank Generating Series and Sign-Symmetry

Formalization under standard Lean axioms of the bivariate generating series of the Andrews–Garvan
crank and Berkovich–Garvan / Andrews–Garvan crank sign-symmetry.

## Main declarations

- **Crank generating function**: `crankSeries`, `coeff_crankSeries`,
  `constantCoeff_crankSeries`, and `crankSeries_eq`.
- **Crank sign-symmetry**: `posCrankCount_eq_negCrankCount_of_ne_one`, `posCrankCount_one`,
  `negCrankCount_one`, and `nonnegCrankCount_add_posCrankCount_add_ite`.

## Source correspondence

Supports the crank symmetry used in Section 2 of
`main.tex` (`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

None in this module (note the `n = 1` offset `posCrankCount 1 = 0 ≠ 1 = negCrankCount 1`
is built explicitly into `posCrankCount_eq_negCrankCount_of_ne_one` and
`nonnegCrankCount_add_posCrankCount_add_ite`).
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2303_06764

/-- Discrete topology on `LaurentPolynomial ℚ` for formal power series products and sums. -/
scoped instance instTopologicalSpaceLaurentPolynomialRat :
    TopologicalSpace (LaurentPolynomial ℚ) := ⊥

/-- Discrete topology witness on `LaurentPolynomial ℚ`. -/
scoped instance instDiscreteTopologyLaurentPolynomialRat :
    DiscreteTopology (LaurentPolynomial ℚ) := ⟨rfl⟩

/-! ### Crank Generating Series -/

/-- Generating series
$\sum_{n = 0}^{\infty} \left(\sum_{\lambda \vdash n} T^{cr(\lambda)}\right) X^n$
of the Andrews–Garvan crank in $\mathbb{Q}[T; T^{-1}]\llbracket X \rrbracket$. -/
noncomputable def crankSeries : (LaurentPolynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : n.Partition, LaurentPolynomial.T (andrewsGarvanCrank p)

theorem crankSeries_def :
    crankSeries =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, LaurentPolynomial.T (andrewsGarvanCrank p) :=
  rfl

@[simp, grind =]
theorem coeff_crankSeries (n : ℕ) :
    PowerSeries.coeff n crankSeries =
      ∑ p : n.Partition, LaurentPolynomial.T (andrewsGarvanCrank p) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_crankSeries : PowerSeries.constantCoeff crankSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_crankSeries]
  simp

private lemma invOfUnit_eq_of_mul_eq_one {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hcc : PowerSeries.constantCoeff f = 1) (hmul : g * f = 1) :
    g = PowerSeries.invOfUnit f 1 := by
  have hu : IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]
    exact isUnit_one
  refine hu.mul_right_cancel ?_
  rw [hmul, PowerSeries.invOfUnit_mul f 1 hcc]

private lemma hasProd_invOfUnit_one_sub_C_mul_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (w : ℕ → R) :
    HasProd (fun i : ℕ ↦ PowerSeries.invOfUnit (1 - PowerSeries.C (w (i + 1)) *
        (PowerSeries.X : R⟦X⟧) ^ (i + 1)) 1)
      (Nat.Partition.genFun fun a c ↦ w a ^ c) := by
  refine (Nat.Partition.hasProd_genFun fun a c ↦ w a ^ c).congr_fun fun i ↦ ?_
  set u : R⟦X⟧ := PowerSeries.C (w (i + 1)) * (PowerSeries.X : R⟦X⟧) ^ (i + 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hsum : (1 : R⟦X⟧) + ∑' j : ℕ, (w (i + 1) ^ (j + 1)) •
      (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)) = ∑' j : ℕ, u ^ j := by
    have hterm : ∀ j : ℕ, (w (i + 1) ^ (j + 1)) •
        (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)) = u ^ (j + 1) := fun j ↦ by
      rw [PowerSeries.smul_eq_C_mul, pow_mul, map_pow, mul_pow]
    simp_rw [hterm]
    rw [(PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hu0).tsum_eq_zero_add,
      pow_zero]
  rw [hsum]
  have hcc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (w (i + 1)) * (PowerSeries.X : R⟦X⟧) ^ (i + 1)) = 1 := by simp
  exact (invOfUnit_eq_of_mul_eq_one hcc
    (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hu0)).symm

private lemma tprod_one_sub_mul_X_pow_split {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a : R⟦X⟧) (m : ℕ) :
    (∏' n : ℕ, (1 - a * (PowerSeries.X : R⟦X⟧) ^ n)) =
      (∏ i ∈ Finset.range m, (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) *
        ∏' n : ℕ, (1 - (a * PowerSeries.X ^ m) * (PowerSeries.X : R⟦X⟧) ^ n) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    calc (∏' n : ℕ, (1 - a * (PowerSeries.X : R⟦X⟧) ^ n))
        = (1 - a) * ∏' n : ℕ, (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n) :=
            tprod_one_sub_mul_X_pow a
      _ = (1 - a) * ((∏ i ∈ Finset.range m,
              (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ i)) *
            ∏' n : ℕ, (1 - (a * PowerSeries.X * PowerSeries.X ^ m) *
              (PowerSeries.X : R⟦X⟧) ^ n)) := by
            rw [ih (a * PowerSeries.X)]
      _ = ((1 - a) * ∏ i ∈ Finset.range m,
              (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ i)) *
            ∏' n : ℕ, (1 - (a * PowerSeries.X ^ (m + 1)) * (PowerSeries.X : R⟦X⟧) ^ n) := by
            rw [← mul_assoc]
            congr 2
            refine funext fun n ↦ ?_
            rw [mul_assoc a PowerSeries.X, ← pow_succ']
      _ = (∏ i ∈ Finset.range (m + 1), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) *
            ∏' n : ℕ, (1 - (a * PowerSeries.X ^ (m + 1)) * (PowerSeries.X : R⟦X⟧) ^ n) := by
            congr 1
            rw [Finset.prod_range_succ' (fun i ↦ 1 - a * (PowerSeries.X : R⟦X⟧) ^ i) m,
              pow_zero, mul_one, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [pow_succ', mul_assoc]

private lemma constantCoeff_tprod_one_sub_C_mul_X_succ {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (a : R) :
    PowerSeries.constantCoeff
        (∏' k : ℕ, (1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) ^ (k + 1))) = 1 := by
  have h := PowerSeries.constantCoeff_tprod_one_sub_mul_pow
    (PowerSeries.C a * (PowerSeries.X : R⟦X⟧)) PowerSeries.constantCoeff_X
  have hfn : (fun k : ℕ ↦ 1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) *
      (PowerSeries.X : R⟦X⟧) ^ k) =
      fun k : ℕ ↦ 1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) ^ (k + 1) :=
    funext fun k ↦ by rw [mul_assoc, ← pow_succ']
  rw [hfn] at h
  simpa using h

private noncomputable def crankPieceSeries (m : ℕ) : (LaurentPolynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.parts.count 1 = m),
      LaurentPolynomial.T (andrewsGarvanCrank p)

private lemma count_one_le_sum {n : ℕ} (p : n.Partition) : p.parts.count 1 ≤ n := by
  have hle : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
  have hcard : p.parts.card ≤ p.parts.sum := by
    have hns : p.parts.card • 1 ≤ p.parts.sum :=
      Multiset.card_nsmul_le_sum fun a ha ↦ p.parts_pos ha
    simpa only [smul_eq_mul, mul_one] using hns
  have hsum := p.parts_sum
  omega

private lemma hasSum_crankPieceSeries : HasSum crankPieceSeries crankSeries := by
  refine hasSum_of_X_pow_dvd_sum_sub (· + 1) ?_ ?_
  · intro d m hm
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [crankPieceSeries, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hle := count_one_le_sum p
    omega
  · intro d
    simp only [map_sum, crankPieceSeries, PowerSeries.coeff_mk, coeff_crankSeries]
    exact Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset d.Partition))
      (t := Finset.range (d + 1))
      (g := fun p : d.Partition ↦ p.parts.count 1)
      (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (count_one_le_sum p)))
      (fun p ↦ (LaurentPolynomial.T (andrewsGarvanCrank p) : LaurentPolynomial ℚ))

private lemma invOfUnit_tprod_one_sub_T_one_eq_genFun :
    PowerSeries.invOfUnit
      (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1 =
    Nat.Partition.genFun fun _ c ↦ (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ c := by
  have hp1 : HasProd (fun i : ℕ ↦
      1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1))
      (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) := by
    have h := PowerSeries.hasProd_one_sub_mul_pow
      (PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧))
      PowerSeries.constantCoeff_X
    have hfun : (fun n : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n) =
        fun i : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1) := by
      ext i
      rw [mul_assoc, ← pow_succ']
    rw [hfun] at h
    exact h.multipliable.hasProd
  have hp2 := hasProd_invOfUnit_one_sub_C_mul_X_pow
    (fun _ : ℕ ↦ (LaurentPolynomial.T 1 : LaurentPolynomial ℚ))
  have hmul := hp2.mul hp1
  have hone : (fun i : ℕ ↦
      PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1 *
      (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1))) =
      fun _ ↦ (1 : (LaurentPolynomial ℚ)⟦X⟧) := by
    refine funext fun i ↦ ?_
    exact PowerSeries.invOfUnit_mul
      (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1 (by simp)
  rw [hone] at hmul
  have hcc : PowerSeries.constantCoeff
      (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) = 1 :=
    constantCoeff_tprod_one_sub_C_mul_X_succ (LaurentPolynomial.T 1)
  exact (invOfUnit_eq_of_mul_eq_one hcc (hmul.unique hasProd_one)).symm

private lemma coeff_invOfUnit_tprod_T_one (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit
      (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (k + 1))) 1) =
    ∑ p : n.Partition, LaurentPolynomial.T (p.largestPart : ℤ) := by
  rw [invOfUnit_tprod_one_sub_T_one_eq_genFun, Nat.Partition.coeff_genFun]
  have hprod : ∀ p : n.Partition,
      p.parts.toFinsupp.prod (fun _ c ↦ (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ c) =
        LaurentPolynomial.T (p.parts.card : ℤ) := by
    intro p
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ x ∈ p.parts.toFinsupp.support, p.parts.toFinsupp x) = p.parts.card := by
      simp [Multiset.toFinsupp_support]
    rw [hsum, LaurentPolynomial.T_pow, mul_one]
  simp_rw [hprod]
  let conjEquiv : n.Partition ≃ n.Partition :=
    ⟨Nat.Partition.conjugate, Nat.Partition.conjugate,
      Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate⟩
  refine Fintype.sum_equiv conjEquiv _ _ fun p ↦ ?_
  simp [conjEquiv]

private lemma crankPieceSeries_zero :
    crankPieceSeries 0 + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X =
      (1 - PowerSeries.X) * PowerSeries.invOfUnit
        (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1 := by
  set F := PowerSeries.invOfUnit
    (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1
  have hF : ∀ m : ℕ, PowerSeries.coeff m F =
      ∑ p : m.Partition, LaurentPolynomial.T (p.largestPart : ℤ) :=
    coeff_invOfUnit_tprod_T_one
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, crankPieceSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · have h0 : PowerSeries.coeff 0
        (PowerSeries.C (LaurentPolynomial.T 1 - 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) = 0 := by simp
    have h0F : PowerSeries.coeff 0 ((1 - PowerSeries.X) * F) = PowerSeries.coeff 0 F := by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
    rw [h0, add_zero, h0F, hF 0]
    simp
  · have hX : PowerSeries.coeff 1
        (PowerSeries.C (LaurentPolynomial.T 1 - 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) =
        LaurentPolynomial.T 1 - 1 := by simp
    have h1F : PowerSeries.coeff 1 ((1 - PowerSeries.X) * F) =
        PowerSeries.coeff 1 F - PowerSeries.coeff 0 F := by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul 0 F]
    have hfilter : Finset.univ.filter (fun p : (1 : ℕ).Partition ↦ p.parts.count 1 = 0) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [Subsingleton.elim p (Nat.Partition.indiscrete 1),
        Nat.Partition.indiscrete_parts one_ne_zero]
      simp
    rw [hfilter, Finset.sum_empty, zero_add, hX, h1F, hF 1, hF 0,
      Fintype.sum_unique, Fintype.sum_unique,
      Subsingleton.elim (default : (1 : ℕ).Partition) (Nat.Partition.indiscrete 1),
      Nat.Partition.largestPart_indiscrete]
    simp
  · have hX : PowerSeries.coeff (k + 2)
        (PowerSeries.C (LaurentPolynomial.T 1 - 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X (k + 2), ite_eq_right (by omega), mul_zero]
    have hkF : PowerSeries.coeff (k + 2) ((1 - PowerSeries.X) * F) =
        PowerSeries.coeff (k + 2) F - PowerSeries.coeff (k + 1) F := by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul (k + 1) F]
    rw [hX, add_zero, hkF, hF (k + 2), hF (k + 1)]
    have hsplit : (∑ p : (k + 2).Partition,
          (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ)) =
        (∑ p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ p.parts.count 1 = 0),
          (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ)) +
        (∑ p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ 1 ≤ p.parts.count 1),
          (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ)) := by
      have hnot : Finset.univ.filter (fun p : (k + 2).Partition ↦ ¬ p.parts.count 1 = 0) =
          Finset.univ.filter (fun p : (k + 2).Partition ↦ 1 ≤ p.parts.count 1) :=
        Finset.filter_congr fun _ _ ↦ Nat.pos_iff_ne_zero.symm
      rw [← hnot]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : (k + 2).Partition ↦ p.parts.count 1 = 0)
        (fun p ↦ (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ))).symm
    have h0 : (∑ p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ p.parts.count 1 = 0),
          (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ)) =
        ∑ p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ p.parts.count 1 = 0),
          LaurentPolynomial.T (andrewsGarvanCrank p) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [andrewsGarvanCrank_def, ite_eq_left (Finset.mem_filter.mp hp).2]
    have h1 : (∑ p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ 1 ≤ p.parts.count 1),
          (LaurentPolynomial.T (p.largestPart : ℤ) : LaurentPolynomial ℚ)) =
        ∑ q : (k + 1).Partition, LaurentPolynomial.T (q.largestPart : ℤ) := by
      let e₀ : {p : (k + 2).Partition // 1 ≤ p.parts.count 1} ≃ (k + 2 - 1 * 1).Partition :=
        Nat.Partition.partitionWithCountGeEquiv Nat.one_pos (by omega)
      have hk_eq : k + 2 - 1 * 1 = k + 1 := by omega
      let e : {p : (k + 2).Partition // 1 ≤ p.parts.count 1} ≃ (k + 1).Partition :=
        e₀.trans (Equiv.cast (congrArg Nat.Partition hk_eq))
      refine Finset.sum_bij
        (fun p (hp : p ∈ Finset.univ.filter (fun p : (k + 2).Partition ↦ 1 ≤ p.parts.count 1)) ↦
          e ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ congrArg Subtype.val (e.injective h))
        (fun q _ ↦ by
          obtain ⟨⟨p, hp⟩, rfl⟩ := e.surjective q
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
        fun p hp ↦ ?_
      set q : (k + 1).Partition := e ⟨p, (Finset.mem_filter.mp hp).2⟩
      have hq_pos : 0 < q.largestPart := q.largestPart_pos (Nat.succ_pos k)
      have hq_mem : q.largestPart ∈ q.parts := q.largestPart_mem_parts (Nat.succ_pos k)
      have hx_parts : p.parts = q.parts + {1} := by
        have hsub : Multiset.replicate 1 1 ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
        have hq_parts : q.parts = p.parts - Multiset.replicate 1 1 := by
          have he0 : (e₀ ⟨p, (Finset.mem_filter.mp hp).2⟩).parts =
              p.parts - Multiset.replicate 1 1 :=
            Nat.Partition.partitionWithCountGeEquiv_apply_parts Nat.one_pos _ _
          have hcast : q.parts = (e₀ ⟨p, (Finset.mem_filter.mp hp).2⟩).parts := rfl
          exact hcast.trans he0
        rw [hq_parts]
        exact (Multiset.sub_add_cancel hsub).symm
      have hlargest : p.largestPart = q.largestPart := by
        rw [Nat.Partition.largestPart_eq_iff hq_pos]
        refine ⟨hx_parts ▸ Multiset.mem_add.mpr (Or.inl hq_mem), fun a ha ↦ ?_⟩
        rw [hx_parts, Multiset.mem_add, Multiset.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact q.le_largestPart_of_mem ha
        · exact hq_pos
      rw [hlargest]
    rw [hsplit, h0, h1]
    ring

private lemma invOfUnit_qPochhammer_succ_eq {R : Type*} [CommRing R] (k : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧)) *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k + 1)) 1 =
      PowerSeries.invOfUnit (∏ i ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 2))) 1 := by
  set Q : R⟦X⟧ := ∏ i ∈ Finset.range k, (1 - PowerSeries.X ^ (i + 2))
  have hQcc : PowerSeries.constantCoeff Q = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have hP : QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k + 1) =
      (1 - PowerSeries.X) * Q := by
    rw [QAnalogue.qPochhammer_self_eq_prod_range, Finset.prod_range_succ', pow_one, mul_comm]
  refine invOfUnit_eq_of_mul_eq_one hQcc ?_
  calc (1 - PowerSeries.X) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k + 1)) 1 * Q
      = PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k + 1)) 1 *
          ((1 - PowerSeries.X) * Q) := by ring
    _ = 1 := by
        rw [← hP, PowerSeries.invOfUnit_mul _ 1 (cc_qPochhammer_self (k + 1))]

private lemma coeff_genFun_ite (P : ℕ → Prop) [DecidablePred P]
    (r : LaurentPolynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (Nat.Partition.genFun fun a c ↦ (if P a then r else 0) ^ c) =
      ∑ p ∈ Nat.Partition.restricted n P, r ^ p.parts.card := by
  rw [Nat.Partition.coeff_genFun]
  dsimp only [Nat.Partition.restricted]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ∀ a ∈ p.parts, P a
  · rw [ite_eq_left hp, Finsupp.prod]
    have h1 : ∀ a ∈ p.parts.toFinsupp.support,
        (if P a then r else 0) ^ p.parts.toFinsupp a = r ^ p.parts.toFinsupp a := fun a ha ↦ by
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at ha
      rw [ite_eq_left (hp a ha)]
    rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ x ∈ p.parts.toFinsupp.support, p.parts.toFinsupp x) = p.parts.card := by
      simp [Multiset.toFinsupp_support]
    rw [hsum]
  · rw [ite_eq_right hp]
    push Not at hp
    obtain ⟨a, ha_mem, ha_not⟩ := hp
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero (by simpa [Multiset.toFinsupp_support] using ha_mem) ?_
    rw [ite_eq_right ha_not, zero_pow (by
      rw [Multiset.toFinsupp_apply]
      exact (Multiset.count_pos.mpr ha_mem).ne')]

private lemma crankPieceSeries_succ (k : ℕ) :
    crankPieceSeries (k + 1) =
      (1 - PowerSeries.X) *
        PowerSeries.invOfUnit
          (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1 *
        (QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
            PowerSeries.X (k + 1) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k + 1)) 1 *
          (PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) ^ (k + 1)) := by
  set m := k + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos k
  set P_all : (LaurentPolynomial ℚ)⟦X⟧ := ∏' n : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))
  set P_tail : (LaurentPolynomial ℚ)⟦X⟧ := ∏' n : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + n + 1))
  set Q_mid : (LaurentPolynomial ℚ)⟦X⟧ :=
    ∏ i ∈ Finset.range k, (1 - (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 2))
  have hP_split : P_all =
      QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
        PowerSeries.X m * P_tail := by
    have hs := tprod_one_sub_mul_X_pow_split
      (PowerSeries.C (LaurentPolynomial.T 1) * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) m
    have h0 : (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) = P_all := by
      congr 1
      ext n
      rw [mul_assoc, ← pow_succ']
    have h1 : (∏ i ∈ Finset.range m, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ i)) =
        QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
          PowerSeries.X m := rfl
    have h2 : (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ m *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) = P_tail := by
      congr 1
      refine funext fun n ↦ ?_
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_succ']
    rw [h0, h1, h2] at hs
    exact hs
  have hP_tail_cc : PowerSeries.constantCoeff P_tail = 1 := by
    have h := PowerSeries.constantCoeff_tprod_one_sub_mul_pow
      (PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + 1))
      PowerSeries.constantCoeff_X
    have hfun : (fun n : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + 1) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n) =
        fun n : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + n + 1) := by
      ext n
      rw [mul_assoc, ← pow_add, show m + 1 + n = m + n + 1 by omega]
    rw [hfun] at h
    simpa [P_tail] using h
  have hP_all_cc : PowerSeries.constantCoeff P_all = 1 := by
    rw [hP_split, map_mul, hP_tail_cc, mul_one, QAnalogue.qPochhammer_def, map_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have hinv_tail : PowerSeries.invOfUnit P_all 1 *
      QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
        PowerSeries.X m = PowerSeries.invOfUnit P_tail 1 := by
    refine invOfUnit_eq_of_mul_eq_one hP_tail_cc ?_
    calc PowerSeries.invOfUnit P_all 1 *
          QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
            PowerSeries.X m * P_tail
        = PowerSeries.invOfUnit P_all 1 *
            (QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
              PowerSeries.X m * P_tail) := by ring
      _ = 1 := by rw [← hP_split, PowerSeries.invOfUnit_mul _ 1 hP_all_cc]
  let w2 : ℕ → LaurentPolynomial ℚ := fun a ↦ if 2 ≤ a ∧ a ≤ m then 1 else 0
  let w3 : ℕ → LaurentPolynomial ℚ := fun a ↦ if m < a then LaurentPolynomial.T 1 else 0
  have hG2 : PowerSeries.invOfUnit Q_mid 1 = Nat.Partition.genFun fun a c ↦ w2 a ^ c := by
    have hp := hasProd_invOfUnit_one_sub_C_mul_X_pow w2
    have h0 : ∀ i ∉ Finset.Ico 1 m,
        PowerSeries.invOfUnit (1 - PowerSeries.C (w2 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1 = 1 := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      have hw : w2 (i + 1) = 0 := ite_eq_right (by omega)
      rw [hw, map_zero, zero_mul, sub_zero]
      exact (invOfUnit_eq_of_mul_eq_one PowerSeries.constantCoeff_one
        (one_mul (1 : (LaurentPolynomial ℚ)⟦X⟧))).symm
    have hfin : HasProd
        (fun i : ℕ ↦ PowerSeries.invOfUnit (1 - PowerSeries.C (w2 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1)
        (∏ i ∈ Finset.Ico 1 m, PowerSeries.invOfUnit (1 - PowerSeries.C (w2 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1) :=
      hasProd_prod_of_ne_finset_one h0
    have hQcc : PowerSeries.constantCoeff Q_mid = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    have hprod_eq : (∏ i ∈ Finset.Ico 1 m, PowerSeries.invOfUnit
        (1 - PowerSeries.C (w2 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1) =
        PowerSeries.invOfUnit Q_mid 1 := by
      refine invOfUnit_eq_of_mul_eq_one hQcc ?_
      have hQ_ico : Q_mid = ∏ i ∈ Finset.Ico 1 m,
          (1 - PowerSeries.C (w2 (i + 1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) := by
        dsimp [Q_mid]
        refine Finset.prod_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
            by rw [Finset.mem_Ico] at hj; omega⟩)
          (fun i hi ↦ by
            rw [Finset.mem_range] at hi
            have hw : w2 (i + 1 + 1) = 1 := ite_eq_left (by omega)
            rw [hw, map_one, one_mul])
      rw [hQ_ico, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ PowerSeries.invOfUnit_mul _ 1 (by simp)
    exact ((hp.unique hfin).trans hprod_eq).symm
  have hG3 : PowerSeries.invOfUnit P_tail 1 = Nat.Partition.genFun fun a c ↦ w3 a ^ c := by
    have hp := hasProd_invOfUnit_one_sub_C_mul_X_pow w3
    have hp1 : HasProd (fun i : ℕ ↦
        1 - PowerSeries.C (w3 (i + 1)) * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1))
        P_tail := by
      have h := PowerSeries.hasProd_one_sub_mul_pow
        (PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + 1))
        PowerSeries.constantCoeff_X
      have hfun : (fun n : ℕ ↦ 1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + 1) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n) =
          fun n : ℕ ↦ 1 - PowerSeries.C (w3 (m + n + 1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + n + 1) := funext fun n ↦ by
        have hw : w3 (m + n + 1) = LaurentPolynomial.T 1 := ite_eq_left (by omega)
        rw [hw, mul_assoc, ← pow_add, show m + 1 + n = m + n + 1 by omega]
      rw [hfun] at h
      have hp_shift : HasProd (fun n : ℕ ↦
          1 - PowerSeries.C (w3 (m + n + 1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + n + 1)) P_tail := by
        have hP : (∏' n : ℕ, (1 - PowerSeries.C (w3 (m + n + 1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (m + n + 1))) = P_tail :=
          congrArg tprod (funext fun n ↦ by
            have hw : w3 (m + n + 1) = LaurentPolynomial.T 1 := ite_eq_left (by omega)
            rw [hw])
        rw [← hP]
        exact h.multipliable.hasProd
      refine ((add_right_injective m).hasProd_iff fun i hi ↦ ?_).mp ?_
      · have hnot : ¬ m ≤ i := fun hle ↦ hi ⟨i - m, by dsimp; omega⟩
        have hw : w3 (i + 1) = 0 := ite_eq_right (by omega)
        rw [hw, map_zero, zero_mul, sub_zero]
      · convert hp_shift using 1
        refine funext fun n ↦ ?_
        simp only [Function.comp_apply]
    have hmul := hp.mul hp1
    have hone : (fun i : ℕ ↦
        PowerSeries.invOfUnit (1 - PowerSeries.C (w3 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1 *
        (1 - PowerSeries.C (w3 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1))) =
        fun _ ↦ (1 : (LaurentPolynomial ℚ)⟦X⟧) := funext fun i ↦
      PowerSeries.invOfUnit_mul
        (1 - PowerSeries.C (w3 (i + 1)) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (i + 1)) 1 (by simp)
    rw [hone] at hmul
    exact (invOfUnit_eq_of_mul_eq_one hP_tail_cc (hmul.unique hasProd_one)).symm
  have hrhs_eq : (1 - PowerSeries.X) * PowerSeries.invOfUnit P_all 1 *
      (QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
          PowerSeries.X m *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 *
        (PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) ^ m) =
      PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m *
        ((Nat.Partition.genFun fun a c ↦ w2 a ^ c) *
         (Nat.Partition.genFun fun a c ↦ w3 a ^ c)) := by
    have hpow : (PowerSeries.C (LaurentPolynomial.T (-1)) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) ^ m =
        PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m := by
      rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one]
    rw [← hG2, ← hG3, hpow]
    calc (1 - PowerSeries.X) * PowerSeries.invOfUnit P_all 1 *
          (QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
              PowerSeries.X m *
            PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 *
            (PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m))
        = (PowerSeries.invOfUnit P_all 1 *
            QAnalogue.qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X)
              PowerSeries.X m) *
          ((1 - PowerSeries.X) *
            PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1) *
          (PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m) := by ring
      _ = PowerSeries.invOfUnit P_tail 1 * PowerSeries.invOfUnit Q_mid 1 *
            (PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m) := by
          rw [hinv_tail, invOfUnit_qPochhammer_succ_eq k]
      _ = PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m *
            (PowerSeries.invOfUnit Q_mid 1 * PowerSeries.invOfUnit P_tail 1) := by ring
  rw [hrhs_eq]
  have hcoeff_G2 : ∀ n₁ : ℕ,
      PowerSeries.coeff n₁ (Nat.Partition.genFun fun a c ↦ w2 a ^ c) =
        ∑ _p ∈ Nat.Partition.restricted n₁ (fun a ↦ 2 ≤ a ∧ a ≤ m), (1 : LaurentPolynomial ℚ) :=
    fun n₁ ↦ by
      have h := coeff_genFun_ite (fun a ↦ 2 ≤ a ∧ a ≤ m) 1 n₁
      simp only [one_pow] at h
      exact h
  have hcoeff_G3 : ∀ n₂ : ℕ,
      PowerSeries.coeff n₂ (Nat.Partition.genFun fun a c ↦ w3 a ^ c) =
        ∑ p ∈ Nat.Partition.restricted n₂ (fun a ↦ m < a),
          (LaurentPolynomial.T 1) ^ p.parts.card :=
    fun n₂ ↦ coeff_genFun_ite (fun a ↦ m < a) (LaurentPolynomial.T 1) n₂
  refine PowerSeries.ext fun n ↦ ?_
  rw [crankPieceSeries, PowerSeries.coeff_mk]
  by_cases hmn : m ≤ n
  · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rw [ite_eq_left hmn, PowerSeries.coeff_mul]
    simp_rw [hcoeff_G2, hcoeff_G3, Finset.sum_mul, one_mul, Finset.mul_sum]
    let S_dom : Finset (Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition) :=
      (Finset.antidiagonal (n - m)).sigma fun ab ↦
        Nat.Partition.restricted ab.1 (fun a ↦ 2 ≤ a ∧ a ≤ m) ×ˢ
          Nat.Partition.restricted ab.2 (fun a ↦ m < a)
    simp_rw [← Finset.sum_product']
    have hdom : (∑ s ∈ S_dom,
        (LaurentPolynomial.T (-(m : ℤ)) *
          (LaurentPolynomial.T 1) ^ s.2.2.parts.card : LaurentPolynomial ℚ)) =
        ∑ x ∈ Finset.antidiagonal (n - m),
          ∑ y ∈ Nat.Partition.restricted x.1 (fun a ↦ 2 ≤ a ∧ a ≤ m) ×ˢ
            Nat.Partition.restricted x.2 (fun a ↦ m < a),
            (LaurentPolynomial.T (-(m : ℤ)) *
              (LaurentPolynomial.T 1) ^ y.2.parts.card : LaurentPolynomial ℚ) :=
      (Finset.sum_sigma' (Finset.antidiagonal (n - m))
        (fun ab ↦ Nat.Partition.restricted ab.1 (fun a ↦ 2 ≤ a ∧ a ≤ m) ×ˢ
          Nat.Partition.restricted ab.2 (fun a ↦ m < a))
        (fun _ y ↦ (LaurentPolynomial.T (-(m : ℤ)) *
          (LaurentPolynomial.T 1) ^ y.2.parts.card : LaurentPolynomial ℚ))).symm
    rw [← hdom]
    let toPart : (s : Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition) →
        s ∈ S_dom → n.Partition := fun s hs ↦
      Nat.Partition.ofSums n (Multiset.replicate m 1 + s.2.1.parts + s.2.2.parts) (by
        simp only [S_dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        have hsum := hs.1
        rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          s.2.1.parts_sum, s.2.2.parts_sum]
        omega)
    let fromPart : n.Partition → Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition := fun p ↦
      ⟨((p.parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ m)).sum, (p.parts.filter (fun a ↦ m < a)).sum),
        ({ parts := p.parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ m)
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl },
         { parts := p.parts.filter (fun a ↦ m < a)
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl })⟩
    have htoPart_parts : ∀ s (hs : s ∈ S_dom), (toPart s hs).parts =
        Multiset.replicate m 1 + s.2.1.parts + s.2.2.parts := by
      intro s hs
      dsimp only [toPart]
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      rcases Multiset.mem_add.mp hx with hx12 | hx3
      · rcases Multiset.mem_add.mp hx12 with hx1 | hx2
        · rw [(Multiset.mem_replicate.mp hx1).2]
          exact one_ne_zero
        · exact (s.2.1.parts_pos hx2).ne'
      · exact (s.2.2.parts_pos hx3).ne'
    have hdecomp : ∀ p : n.Partition, p.parts.count 1 = m → p.parts =
        Multiset.replicate m 1 + p.parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ m) +
          p.parts.filter (fun a ↦ m < a) := by
      intro p hp1
      ext x
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_filter, Multiset.count_filter]
      by_cases hx0 : x = 0
      · subst hx0
        have hxnot : 0 ∉ p.parts := fun h0 ↦ Nat.lt_irrefl 0 (p.parts_pos h0)
        rw [Multiset.count_eq_zero.mpr hxnot]
        simp
      · by_cases hx1 : x = 1
        · subst hx1
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), hp1,
            add_zero, add_zero]
        · by_cases hxm : x ≤ m
          · have h2x : 2 ≤ x := by omega
            rw [ite_eq_right (Ne.symm hx1), ite_eq_left ⟨h2x, hxm⟩, ite_eq_right (by omega),
              zero_add, add_zero]
          · rw [ite_eq_right (Ne.symm hx1), ite_eq_right (by omega), ite_eq_left (by omega),
              zero_add, zero_add]
    have hfrom_mem : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦ p.parts.count 1 = m),
        fromPart p ∈ S_dom := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hsum_eq : (p.parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ m)).sum +
          (p.parts.filter (fun a ↦ m < a)).sum = n - m := by
        have hs := congrArg Multiset.sum (hdecomp p hp.2)
        rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
          smul_eq_mul, mul_one] at hs
        omega
      simp only [S_dom, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, fromPart]
      exact ⟨hsum_eq, fun a ha ↦ (Multiset.mem_filter.mp ha).2,
        fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
    refine Finset.sum_bij (fun p _ ↦ fromPart p) hfrom_mem ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      have hc := congrArg (fun s : Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition ↦
        Multiset.replicate m 1 + s.2.1.parts + s.2.2.parts) h
      dsimp only [fromPart] at hc
      rw [← hdecomp p₁ hp₁.2, ← hdecomp p₂ hp₂.2] at hc
      exact Nat.Partition.ext hc
    · intro s hs
      have hto_mem : toPart s hs ∈
          Finset.univ.filter (fun p : n.Partition ↦ p.parts.count 1 = m) := by
        have hs' := hs
        simp only [S_dom, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
        rcases hs' with ⟨_, hs1, hs2⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [htoPart_parts s hs, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
          ite_eq_left rfl]
        have h1 : s.2.1.parts.count 1 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
          have := hs1 1 h; omega
        have h2 : s.2.2.parts.count 1 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
          have := hs2 1 h; omega
        omega
      refine ⟨toPart s hs, hto_mem, ?_⟩
      have hs' := hs
      simp only [S_dom, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
      rcases s with ⟨⟨a, b⟩, p₁, p₂⟩
      rcases hs' with ⟨hsum, hs1, hs2⟩
      dsimp at hsum hs1 hs2
      set P := toPart ⟨(a, b), p₁, p₂⟩ hs
      have hf1 : P.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ m) = p₁.parts := by
        rw [htoPart_parts ⟨(a, b), p₁, p₂⟩ hs]
        dsimp only
        ext x
        rw [Multiset.count_filter, Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate]
        by_cases hx : 2 ≤ x ∧ x ≤ m
        · rw [ite_eq_left hx, ite_eq_right (by omega)]
          have hx2 : p₂.parts.count x = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
            have := hs2 x h; omega
          omega
        · rw [ite_eq_right hx]
          exact (Multiset.count_eq_zero.mpr fun h ↦ hx (hs1 x h)).symm
      have hf2 : P.parts.filter (fun x ↦ m < x) = p₂.parts := by
        rw [htoPart_parts ⟨(a, b), p₁, p₂⟩ hs]
        dsimp only
        ext x
        rw [Multiset.count_filter, Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate]
        by_cases hx : m < x
        · rw [ite_eq_left hx, ite_eq_right (by omega)]
          have hx1 : p₁.parts.count x = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
            have := hs1 x h; omega
          omega
        · rw [ite_eq_right hx]
          exact (Multiset.count_eq_zero.mpr fun h ↦ hx (hs2 x h)).symm
      have ha : (P.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ m)).sum = a := by
        rw [hf1, p₁.parts_sum]
      have hb : (P.parts.filter (fun x ↦ m < x)).sum = b := by
        rw [hf2, p₂.parts_sum]
      have hhelper : ∀ (a' b' : ℕ) (q₁ : a'.Partition) (q₂ : b'.Partition)
          (_ : a' = a) (_ : b' = b),
          q₁.parts = p₁.parts → q₂.parts = p₂.parts →
          (⟨(a', b'), (q₁, q₂)⟩ : Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition) =
            ⟨(a, b), (p₁, p₂)⟩ := by
        intro a' b' q₁ q₂ ha' hb' hq1 hq2
        subst ha'; subst hb'
        exact congrArg (Sigma.mk (a', b'))
          (Prod.ext (Nat.Partition.ext hq1) (Nat.Partition.ext hq2))
      exact hhelper _ _ _ _ ha hb hf1 hf2
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hcr : andrewsGarvanCrank p =
          ((p.parts.filter (fun a ↦ m < a)).card : ℤ) - (m : ℤ) := by
        rw [andrewsGarvanCrank_def, ite_eq_right (by omega), crankGtOneCount_def, hp.2]
      rw [hcr, show ((p.parts.filter (fun a ↦ m < a)).card : ℤ) - (m : ℤ) =
          -(m : ℤ) + ((p.parts.filter (fun a ↦ m < a)).card : ℤ) by ring,
        LaurentPolynomial.T_add, LaurentPolynomial.T_pow, mul_one]
  · have hrhs0 : PowerSeries.coeff n
        (PowerSeries.C (LaurentPolynomial.T (-(m : ℤ))) * PowerSeries.X ^ m *
          ((Nat.Partition.genFun fun a c ↦ w2 a ^ c) *
           (Nat.Partition.genFun fun a c ↦ w3 a ^ c))) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right hmn,
        mul_zero]
    rw [hrhs0]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hle := count_one_le_sum p
    omega

private lemma X_pow_dvd_crankPieceSeries (d m : ℕ) (hm : d + 1 ≤ m) :
    (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (d + 1) ∣ crankPieceSeries m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [crankPieceSeries, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hle := count_one_le_sum p
  omega

/-- **Andrews–Garvan bivariate crank generating function** in `ℚ[T; T⁻¹]⟦X⟧`:
$\sum_{n=0}^\infty \left(\sum_{\lambda \vdash n} T^{cr(\lambda)}\right) X^n + (T - 1) X =
\frac{(X; X)_\infty}{(T X; X)_\infty (T^{-1} X; X)_\infty}$. -/
theorem crankSeries_eq :
    crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X =
      (∏' n : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) *
        PowerSeries.invOfUnit
          (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1 *
        PowerSeries.invOfUnit
          (∏' n : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))) 1 := by
  set P_pos : (LaurentPolynomial ℚ)⟦X⟧ := ∏' n : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))
  set P_neg : (LaurentPolynomial ℚ)⟦X⟧ := ∏' n : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))
  set E : (LaurentPolynomial ℚ)⟦X⟧ :=
    ∏' n : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (n + 1))
  set c₀ : (LaurentPolynomial ℚ)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X
  set b₀ : (LaurentPolynomial ℚ)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X
  have hcrank : crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X =
      (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 * qBinomSeries c₀ b₀ := by
    have hb0 : PowerSeries.constantCoeff b₀ = 0 := by simp [b₀]
    have hXb0 : (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ∣ b₀ :=
      PowerSeries.X_dvd_iff.mpr hb0
    have hs_qbin := hasSum_qBinomTerm c₀ hb0
    refine eq_of_forall_X_pow_dvd_sub fun d ↦ ?_
    have hd1 : (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (d + 1) ∣
        (∑ m ∈ Finset.range (d + 1), crankPieceSeries m) - crankSeries :=
      X_pow_dvd_sum_sub_of_hasSum hasSum_crankPieceSeries (X_pow_dvd_crankPieceSeries d)
    have hd2 : (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (d + 1) ∣
        (∑ m ∈ Finset.range (d + 1), qBinomTerm c₀ b₀ m) - qBinomSeries c₀ b₀ :=
      X_pow_dvd_sum_sub_of_hasSum hs_qbin fun m hm ↦
        dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X hm).trans (pow_dvd_pow_of_dvd hXb0 m)) _
    have hfin_eq : (∑ m ∈ Finset.range (d + 1), crankPieceSeries m) +
        PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X =
        (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
          ∑ m ∈ Finset.range (d + 1), qBinomTerm c₀ b₀ m := by
      rw [Finset.sum_range_succ' crankPieceSeries d,
        Finset.sum_range_succ' (qBinomTerm c₀ b₀) d]
      have hA0 : qBinomTerm c₀ b₀ 0 = 1 := by
        rw [qBinomTerm_def, pow_zero, QAnalogue.qPochhammer_zero, invOfUnit_qPochhammer_self_zero,
          mul_one, mul_one]
      have hsum_succ : (∑ k ∈ Finset.range d, crankPieceSeries (k + 1)) =
          (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
            ∑ k ∈ Finset.range d, qBinomTerm c₀ b₀ (k + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ crankPieceSeries_succ k
      calc (∑ k ∈ Finset.range d, crankPieceSeries (k + 1)) + crankPieceSeries 0 +
            PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X
          = (∑ k ∈ Finset.range d, crankPieceSeries (k + 1)) +
              (crankPieceSeries 0 + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X) := by
              ring
        _ = (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
              (∑ k ∈ Finset.range d, qBinomTerm c₀ b₀ (k + 1) + qBinomTerm c₀ b₀ 0) := by
              rw [crankPieceSeries_zero, hA0, hsum_succ]
              ring
    have hsub : (crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X) -
        (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 * qBinomSeries c₀ b₀ =
        (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
          ((∑ m ∈ Finset.range (d + 1), qBinomTerm c₀ b₀ m) - qBinomSeries c₀ b₀) -
        ((∑ m ∈ Finset.range (d + 1), crankPieceSeries m) - crankSeries) := by
      calc (crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X) -
            (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 * qBinomSeries c₀ b₀
          = ((∑ m ∈ Finset.range (d + 1), crankPieceSeries m) +
              PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X) -
              (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 * qBinomSeries c₀ b₀ -
              ((∑ m ∈ Finset.range (d + 1), crankPieceSeries m) - crankSeries) := by ring
        _ = (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
              ((∑ m ∈ Finset.range (d + 1), qBinomTerm c₀ b₀ m) - qBinomSeries c₀ b₀) -
              ((∑ m ∈ Finset.range (d + 1), crankPieceSeries m) - crankSeries) := by
              rw [hfin_eq]
              ring
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_right hd2 _) hd1
  rw [hcrank, qBinomSeries_eq_qPochRatio c₀ (by simp [b₀]), qPochRatio_def]
  have hcb : c₀ * b₀ = (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ 2 := by
    dsimp [c₀, b₀]
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one, one_mul, sq]
  have hnum : (1 - PowerSeries.X) *
      (∏' n : ℕ, (1 - c₀ * b₀ * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) = E := by
    have hs := (tprod_one_sub_mul_X_pow (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)).symm
    have hL : (1 - PowerSeries.X) *
        (∏' n : ℕ, (1 - (PowerSeries.X * PowerSeries.X) *
          (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) =
        (1 - PowerSeries.X) *
          (∏' n : ℕ, (1 - c₀ * b₀ * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) := by
      rw [hcb, sq]
    have hR : (∏' n : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) *
        (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) = E := by
      congr 1
      refine funext fun n ↦ ?_
      rw [← pow_succ']
    rw [hL, hR] at hs
    exact hs
  have hden : (∏' n : ℕ, (1 - b₀ * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) = P_neg := by
    congr 1
    refine funext fun n ↦ ?_
    dsimp [b₀]
    rw [mul_assoc, ← pow_succ']
  rw [hden]
  calc (1 - PowerSeries.X) * PowerSeries.invOfUnit P_pos 1 *
          ((∏' n : ℕ, (1 - c₀ * b₀ * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n)) *
            PowerSeries.invOfUnit P_neg 1)
      = ((1 - PowerSeries.X) *
          (∏' n : ℕ, (1 - c₀ * b₀ * (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ n))) *
          PowerSeries.invOfUnit P_pos 1 * PowerSeries.invOfUnit P_neg 1 := by ring
    _ = E * PowerSeries.invOfUnit P_pos 1 * PowerSeries.invOfUnit P_neg 1 := by rw [hnum]

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : R⟦X⟧} (hcc : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
  have hcc' : PowerSeries.constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hcc, map_one]
  refine invOfUnit_eq_of_mul_eq_one hcc' ?_
  rw [← map_mul, PowerSeries.invOfUnit_mul f 1 hcc, map_one]

private lemma map_tprod_one_sub_C_mul_X_succ {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [T2Space R] [T2Space S]
    (φ : R →+* S) (a : R) :
    PowerSeries.map φ (∏' n : ℕ, (1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - PowerSeries.C (φ a) * (PowerSeries.X : S⟦X⟧) ^ (n + 1)) := by
  have h1 := (PowerSeries.hasProd_one_sub_mul_pow
    (PowerSeries.C a * (PowerSeries.X : R⟦X⟧)) PowerSeries.constantCoeff_X).tprod_eq
  have h2 := (PowerSeries.hasProd_one_sub_mul_pow
    (PowerSeries.C (φ a) * (PowerSeries.X : S⟦X⟧)) PowerSeries.constantCoeff_X).tprod_eq
  have hfn1 : (fun n : ℕ ↦ 1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) *
      (PowerSeries.X : R⟦X⟧) ^ n) =
      fun n : ℕ ↦ 1 - PowerSeries.C a * (PowerSeries.X : R⟦X⟧) ^ (n + 1) :=
    funext fun n ↦ by rw [mul_assoc, ← pow_succ']
  have hfn2 : (fun n : ℕ ↦ 1 - PowerSeries.C (φ a) * (PowerSeries.X : S⟦X⟧) *
      (PowerSeries.X : S⟦X⟧) ^ n) =
      fun n : ℕ ↦ 1 - PowerSeries.C (φ a) * (PowerSeries.X : S⟦X⟧) ^ (n + 1) :=
    funext fun n ↦ by rw [mul_assoc, ← pow_succ']
  rw [hfn1] at h1
  rw [hfn2] at h2
  rw [h1, h2]
  refine PowerSeries.ext fun d ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← PowerSeries.coeff_map φ d, map_prod (PowerSeries.map φ)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [PowerSeries.map_X]

private lemma abs_andrewsGarvanCrank_le {n : ℕ} (p : n.Partition) :
    -(n : ℤ) ≤ andrewsGarvanCrank p ∧ andrewsGarvanCrank p ≤ n := by
  have hcard : p.parts.card ≤ n := by
    have hns : p.parts.card • 1 ≤ p.parts.sum :=
      Multiset.card_nsmul_le_sum fun a ha ↦ p.parts_pos ha
    have hsum := p.parts_sum
    simp only [smul_eq_mul, mul_one] at hns
    omega
  by_cases hc : p.parts.count 1 = 0
  · rw [andrewsGarvanCrank_def, ite_eq_left hc]
    have hle := p.largestPart_le
    omega
  · rw [andrewsGarvanCrank_def, ite_eq_right hc, crankGtOneCount_def]
    have h1 : (p.parts.filter (fun a ↦ p.parts.count 1 < a)).card ≤ p.parts.card :=
      Multiset.card_le_card (p.parts.filter_le _)
    have h2 : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
    omega

/-- **Berkovich–Garvan / Andrews–Garvan crank sign-symmetry** for `n ≠ 1`:
the number of partitions of `n` with positive crank equals the number with negative crank. -/
theorem posCrankCount_eq_negCrankCount_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    posCrankCount n = negCrankCount n := by
  let φ : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ := LaurentPolynomial.invert.toRingHom
  set P_pos : (LaurentPolynomial ℚ)⟦X⟧ := ∏' k : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (k + 1))
  set P_neg : (LaurentPolynomial ℚ)⟦X⟧ := ∏' k : ℕ,
    (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
      (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (k + 1))
  set E : (LaurentPolynomial ℚ)⟦X⟧ :=
    ∏' k : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧) ^ (k + 1))
  have hcc_pos : PowerSeries.constantCoeff P_pos = 1 :=
    constantCoeff_tprod_one_sub_C_mul_X_succ (LaurentPolynomial.T 1)
  have hcc_neg : PowerSeries.constantCoeff P_neg = 1 :=
    constantCoeff_tprod_one_sub_C_mul_X_succ (LaurentPolynomial.T (-1))
  have hmap_pos : PowerSeries.map φ P_pos = P_neg := by
    simpa [P_pos, P_neg, φ] using map_tprod_one_sub_C_mul_X_succ φ (LaurentPolynomial.T 1)
  have hmap_neg : PowerSeries.map φ P_neg = P_pos := by
    simpa [P_pos, P_neg, φ] using map_tprod_one_sub_C_mul_X_succ φ (LaurentPolynomial.T (-1))
  have hmap_E : PowerSeries.map φ E = E := by
    have h := map_tprod_one_sub_C_mul_X_succ φ (1 : LaurentPolynomial ℚ)
    simpa [E, φ] using h
  have hmap_eq : PowerSeries.map φ crankSeries +
      PowerSeries.C (LaurentPolynomial.T (-1) - 1) * PowerSeries.X =
      crankSeries + PowerSeries.C (LaurentPolynomial.T 1 - 1) * PowerSeries.X := by
    have h1 := congrArg (PowerSeries.map φ) crankSeries_eq
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_sub, map_one,
      show φ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1) from LaurentPolynomial.invert_T 1,
      map_mul, map_mul, hmap_E, map_invOfUnit_one φ hcc_pos, map_invOfUnit_one φ hcc_neg,
      hmap_pos, hmap_neg] at h1
    rw [h1, crankSeries_eq, mul_assoc E, mul_comm (PowerSeries.invOfUnit P_neg 1), ← mul_assoc E]
  have hcoeff_inv : LaurentPolynomial.invert (PowerSeries.coeff n crankSeries) =
      PowerSeries.coeff n crankSeries := by
    have h2 := congrArg (PowerSeries.coeff n) hmap_eq
    rw [map_add, map_add, PowerSeries.coeff_map] at h2
    rcases n with _ | _ | k
    · simp
    · exact absurd rfl hn
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X (k + 2),
        ite_eq_right (by omega), mul_zero, mul_zero, add_zero, add_zero] at h2
      exact h2
  have hfib : ∀ z : ℤ,
      #{p : n.Partition | andrewsGarvanCrank p = z} =
        #{p : n.Partition | andrewsGarvanCrank p = -z} := fun z ↦ by
    have hcoeff_z : ∀ w : ℤ, (PowerSeries.coeff n crankSeries).coeff w =
        ((#{p : n.Partition | andrewsGarvanCrank p = w} : ℕ) : ℚ) := fun w ↦ by
      rw [coeff_crankSeries, Finset.card_filter, Nat.cast_sum]
      let evalW : LaurentPolynomial ℚ →+ ℚ :=
        { toFun := fun f ↦ f.coeff w
          map_zero' := rfl
          map_add' := fun f g ↦ by simp }
      have hmap : (∑ p : n.Partition,
          (LaurentPolynomial.T (andrewsGarvanCrank p) : LaurentPolynomial ℚ)).coeff w =
          ∑ p : n.Partition,
            (LaurentPolynomial.T (andrewsGarvanCrank p) : LaurentPolynomial ℚ).coeff w :=
        map_sum evalW
          (fun p : n.Partition ↦ (LaurentPolynomial.T (andrewsGarvanCrank p) : LaurentPolynomial ℚ))
          Finset.univ
      rw [hmap]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [LaurentPolynomial.T_apply]
      split_ifs <;> simp
    exact Nat.cast_injective (by
      rw [← hcoeff_z z, ← hcoeff_z (-z), ← LaurentPolynomial.invert_apply, hcoeff_inv])
  have hpos_sum : posCrankCount n =
      ∑ k ∈ Finset.Icc 1 n, #{p : n.Partition | andrewsGarvanCrank p = (k : ℤ)} := by
    rw [posCrankCount_def, Finset.card_eq_sum_card_fiberwise
      (f := fun p : n.Partition ↦ (andrewsGarvanCrank p).toNat)
      (t := Finset.Icc 1 n) fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hp ⊢
        have hle := (abs_andrewsGarvanCrank_le p).2; omega]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := Finset.mem_Icc.mp hk; omega
  have hneg_sum : negCrankCount n =
      ∑ k ∈ Finset.Icc 1 n, #{p : n.Partition | andrewsGarvanCrank p = -(k : ℤ)} := by
    rw [negCrankCount_def, Finset.card_eq_sum_card_fiberwise
      (f := fun p : n.Partition ↦ (-andrewsGarvanCrank p).toNat)
      (t := Finset.Icc 1 n) fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hp ⊢
        have hle := (abs_andrewsGarvanCrank_le p).1; omega]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := Finset.mem_Icc.mp hk; omega
  rw [hpos_sum, hneg_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hfib (k : ℤ)

private lemma andrewsGarvanCrank_indiscrete_one :
    andrewsGarvanCrank (Nat.Partition.indiscrete 1) = -1 := by
  have h1 : (Nat.Partition.indiscrete 1).parts.count 1 = 1 := by
    rw [Nat.Partition.indiscrete_parts one_ne_zero]
    simp
  rw [andrewsGarvanCrank_def, ite_eq_right (by omega), crankGtOneCount_def,
    Nat.Partition.indiscrete_parts one_ne_zero]
  simp

/-- At $n = 1$, $D(1) = 0$ since the unique partition `(1)` has crank `-1`. -/
@[simp]
theorem posCrankCount_one : posCrankCount 1 = 0 := by
  rw [posCrankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  rw [Subsingleton.elim p (Nat.Partition.indiscrete 1), andrewsGarvanCrank_indiscrete_one]
  omega

/-- At $n = 1$, there is `1` partition with negative crank (namely `(1)`, with crank `-1`). -/
@[simp]
theorem negCrankCount_one : negCrankCount 1 = 1 := by
  rw [negCrankCount_def, Finset.filter_true_of_mem, Finset.card_univ]
  · exact Fintype.card_unique
  · intro p _
    rw [Subsingleton.elim p (Nat.Partition.indiscrete 1), andrewsGarvanCrank_indiscrete_one]
    omega

/-- Complete crank sign decomposition $C(n) + D(n) + \mathbf{1}_{n = 1} = p(n)$ for all
$n \in \mathbb{N}$. -/
theorem nonnegCrankCount_add_posCrankCount_add_ite (n : ℕ) :
    (nonnegCrankCount n : ℤ) + (posCrankCount n : ℤ) + (if n = 1 then (1 : ℤ) else 0) =
      (Fintype.card n.Partition : ℤ) := by
  have h := nonnegCrankCount_add_negCrankCount n
  rcases eq_or_ne n 1 with rfl | hn
  · rw [posCrankCount_one, negCrankCount_one] at *
    omega
  · rw [posCrankCount_eq_negCrankCount_of_ne_one hn, ite_eq_right hn]
    omega

end Papers.arxiv_2303_06764
