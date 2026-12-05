module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11500.MasterContinuedFractions

import Mathlib.Data.Nat.ModEq

/-!
# Continued Fractions for Permutations at `λ = -1` (Section 4 of `arXiv:2306.11500`)

This module formalizes all propositions and lemmas of Section 4 of Deb and Sokal
(`arXiv:2306.11500`):

1. **Master J-fraction for permutations at `λ = -1`** (`permMasterJFraction_neg_one`).
2. **`p, q` J-fraction for permutations at `λ = -1`** (`permPQPoly`, `permPQJFraction_neg_one`).
3. **Simple J-fraction for permutations at `λ = -1`** (`permSimplePoly`,
   `permSimpleJFraction_neg_one`).
4. **Cycle-alternating permutations at `λ = -1`**:
   - Master S-fraction (`cycleAltMasterPoly`, `cycleAltMasterSFraction_neg_one`).
   - Unconditional proof of Lemma 4.2 of Deb–Sokal (`permHeight_modEq_of_isCycleAlt`,
     `cycleAlt_ucross_add_unest_modEq`, `cycleAlt_lcross_add_lnest_modEq`).
   - `p, q` S-fraction (`cycleAltPQPoly`, `cycleAltPQSFraction_neg_one`).
   - Simple S-fraction (`cycleAltSimplePoly`, `cycleAltSimpleSFraction_neg_one`).
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open PaperLib
open Combinatorics
open Equiv
open Equiv.Perm
open scoped PowerSeries

/-! ### Helper identities for product factorizations -/

section Helpers

private lemma prod_mul_three_split {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f g h : ι → A) :
    (∏ i ∈ s, f i * g i * h i) = (∏ i ∈ s, f i) * (∏ i ∈ s, g i) * (∏ i ∈ s, h i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

private lemma prod_ite_zero_filter_card {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f : ι → ℕ) (x u : A) :
    (∏ i ∈ s, if f i = 0 then x else u) =
      x ^ (s.filter fun i ↦ f i = 0).card * u ^ (s.filter fun i ↦ f i ≠ 0).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

private lemma prod_neg_mul_pow {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f : ι → ℕ) (g : ι → A) :
    (∏ i ∈ s, -((-1 : A) ^ f i * g i)) =
      (-1 : A) ^ s.card * (-1 : A) ^ (∑ i ∈ s, f i) * ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, Finset.sum_cons, ih]
    rw [pow_succ', pow_add]
    ring

private lemma prod_neg_eq {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (g : ι → A) :
    (∏ i ∈ s, -g i) = (-1 : A) ^ s.card * ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ', ih]
    ring

end Helpers

/-! ### Section 4.1: Master J-fraction for permutations at `λ = -1` -/

section MasterJFractionNegOne

/-- **Proposition `prop.permutations.Jtype.final1.lambda=-1` (Section 4.1)**:
ordinary generating series for `permMasterPoly a b c d e (-1)` as a formal J-fraction in
`A⟦X⟧`. -/
theorem permMasterJFraction_neg_one {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) :
    PowerSeries.mk (fun n ↦ permMasterPoly a b c d e (-1) n) =
      PowerSeries.jFraction
        (fun n ↦ (∑ ℓ ∈ Finset.range n, (-1 : A) ^ ℓ * c ℓ (n - 1 - ℓ)) +
          (∑ ℓ ∈ Finset.range n, (-1 : A) ^ ℓ * d ℓ (n - 1 - ℓ)) - e n)
        (fun k ↦ -((∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * a ℓ (k - ℓ)) *
          (∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * b ℓ (k - ℓ)))) := by
  let a' : ℕ → ℕ → A := fun ℓ ℓ' ↦ -((-1 : A) ^ ℓ * a ℓ ℓ')
  let b' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * b ℓ ℓ'
  let c' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * c ℓ ℓ'
  let d' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * d ℓ ℓ'
  let e' : ℕ → A := fun ℓ ↦ -e ℓ
  have hpoly : ∀ n : ℕ, permMasterPoly a b c d e (-1) n = permMasterPoly a' b' c' d' e' 1 n := by
    intro n
    rw [permMasterPoly_def, permMasterPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, one_mul, a', b', c', d', e']
    rw [prod_neg_mul_pow, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, prod_neg_eq]
    rw [← ucrosscvalCount_def, ← lcrosscpeakCount_def, ← lcrosscdfallCount_def,
      ← ucrosscdriseCount_def, ← cycleValleyCount_def, ← fixedPointCount_def,
      neg_one_pow_totalCycleCount_split σ]
    have huc : ucrosscvalCount σ + ucrosscdriseCount σ = σ.upperCrossings :=
      ucrosscvalCount_add_ucrosscdriseCount σ
    have hlc : lcrosscpeakCount σ + lcrosscdfallCount σ = σ.lowerCrossings :=
      lcrosscpeakCount_add_lcrosscdfallCount σ
    rw [← huc, ← hlc, pow_add, pow_add]
    ring
  have hseries :
      PowerSeries.mk (fun n ↦ permMasterPoly a b c d e (-1) n) =
        PowerSeries.mk (fun n ↦ permMasterPoly a' b' c' d' e' 1 n) := by
    ext n
    simp [hpoly n]
  rw [hseries, permMasterJFraction_one a' b' c' d' e']
  refine congrArg₂ PowerSeries.jFraction ?_ ?_
  · ext n
    simp [c', d', e', sub_eq_add_neg]
  · ext k
    simp [a', b', Finset.sum_neg_distrib]

end MasterJFractionNegOne

/-! ### Section 4.2: `(p, q)` J-fraction for permutations at `λ = -1` -/

section PQJFraction

/-- Polynomial `P_n(x₁, x₂, y₁, y₂, u₁, u₂, v₁, v₂, w, p₊₁, p₊₂, p₋₁, p₋₂, q₊₁, q₊₂, q₋₁, q₋₂,`
`s, λ)` enumerating `Perm (Fin n)` by the 10-way record-and-cycle classification, refined crossings
and nestings, fixed-point pseudo-nestings, and total cycle count. -/
def permPQPoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A)
    (pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam : A) (n : ℕ) : A :=
  ∑ σ : Perm (Fin n),
    x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
      y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
      u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
      v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
      (∏ i ∈ σ.fixedPointFinset, w (σ.pseudoNestingsAt i)) *
      pp1 ^ ucrosscvalCount σ * pp2 ^ ucrosscdriseCount σ *
      pm1 ^ lcrosscpeakCount σ * pm2 ^ lcrosscdfallCount σ *
      qp1 ^ unestcvalCount σ * qp2 ^ unestcdriseCount σ *
      qm1 ^ lnestcpeakCount σ * qm2 ^ lnestcdfallCount σ *
      s ^ σ.pseudoNestings * lam ^ σ.totalCycleCount

theorem permPQPoly_def {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A)
    (pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam : A) (n : ℕ) :
    permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam n =
      ∑ σ : Perm (Fin n),
        x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
          y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
          u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
          v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
          (∏ i ∈ σ.fixedPointFinset, w (σ.pseudoNestingsAt i)) *
          pp1 ^ ucrosscvalCount σ * pp2 ^ ucrosscdriseCount σ *
          pm1 ^ lcrosscpeakCount σ * pm2 ^ lcrosscdfallCount σ *
          qp1 ^ unestcvalCount σ * qp2 ^ unestcdriseCount σ *
          qm1 ^ lnestcpeakCount σ * qm2 ^ lnestcdfallCount σ *
          s ^ σ.pseudoNestings * lam ^ σ.totalCycleCount := rfl

@[simp] theorem permPQPoly_zero {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A)
    (pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam : A) :
    permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam 0 = 1 := by
  have hemp : ∀ t : Finset (Fin 0), t = ∅ := fun t ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  rw [permPQPoly_def, Fintype.sum_eq_single (1 : Perm (Fin 0))
    (fun σ h ↦ False.elim (h (Subsingleton.elim σ 1)))]
  simp [eareccpeakCount_def, eareccdfallCount_def, ereccvalCount_def, ereccdriseCount_def,
    nrcpeakCount_def, nrcdfallCount_def, nrcvalCount_def, nrcdriseCount_def,
    ucrosscvalCount_def, ucrosscdriseCount_def, lcrosscpeakCount_def, lcrosscdfallCount_def,
    unestcvalCount_def, unestcdriseCount_def, lnestcpeakCount_def, lnestcdfallCount_def,
    totalCycleCount_one, hemp]

theorem permPQPoly_eq_master {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A)
    (pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam : A) (n : ℕ) :
    permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s lam n =
      permMasterPoly
        (fun ℓ ℓ' ↦ pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then y₁ else v₁))
        (fun ℓ ℓ' ↦ pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then x₁ else u₁))
        (fun ℓ ℓ' ↦ pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then x₂ else u₂))
        (fun ℓ ℓ' ↦ pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then y₂ else v₂))
        (fun ℓ ↦ s ^ ℓ * w ℓ) lam n := by
  rw [permPQPoly_def, permMasterPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcval :
      (∏ i ∈ σ.cycleValleySet,
          pp1 ^ σ.upperCrossingsAt i * qp1 ^ σ.upperNestingsAt i *
            (if σ.upperNestingsAt i = 0 then y₁ else v₁)) =
        pp1 ^ ucrosscvalCount σ * qp1 ^ unestcvalCount σ *
          y₁ ^ ereccvalCount σ * v₁ ^ nrcvalCount σ := by
    rw [prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      prod_ite_zero_filter_card, ← ucrosscvalCount_def, ← unestcvalCount_def,
      ereccvalCount_def, nrcvalCount_def]
    have h1 : σ.cycleValleySet.filter (fun i ↦ σ.upperNestingsAt i = 0) = ereccvalSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_ereccvalSet_iff,
        isCycleValleyAt_iff]
    have h2 : σ.cycleValleySet.filter (fun i ↦ σ.upperNestingsAt i ≠ 0) = nrcvalSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_nrcvalSet_iff,
        isCycleValleyAt_iff]
    rw [h1, h2]
    ring
  have hcpeak :
      (∏ i ∈ σ.cyclePeakSet,
          pm1 ^ σ.lowerCrossingsAt i * qm1 ^ σ.lowerNestingsAt i *
            (if σ.lowerNestingsAt i = 0 then x₁ else u₁)) =
        pm1 ^ lcrosscpeakCount σ * qm1 ^ lnestcpeakCount σ *
          x₁ ^ eareccpeakCount σ * u₁ ^ nrcpeakCount σ := by
    rw [prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      prod_ite_zero_filter_card, ← lcrosscpeakCount_def, ← lnestcpeakCount_def,
      eareccpeakCount_def, nrcpeakCount_def]
    have h1 : σ.cyclePeakSet.filter (fun i ↦ σ.lowerNestingsAt i = 0) = eareccpeakSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_eareccpeakSet_iff,
        isCyclePeakAt_iff]
    have h2 : σ.cyclePeakSet.filter (fun i ↦ σ.lowerNestingsAt i ≠ 0) = nrcpeakSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_nrcpeakSet_iff,
        isCyclePeakAt_iff]
    rw [h1, h2]
    ring
  have hcdfall :
      (∏ i ∈ σ.cycleDoubleFallSet,
          pm2 ^ σ.lowerCrossingsAt i * qm2 ^ σ.lowerNestingsAt i *
            (if σ.lowerNestingsAt i = 0 then x₂ else u₂)) =
        pm2 ^ lcrosscdfallCount σ * qm2 ^ lnestcdfallCount σ *
          x₂ ^ eareccdfallCount σ * u₂ ^ nrcdfallCount σ := by
    rw [prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      prod_ite_zero_filter_card, ← lcrosscdfallCount_def, ← lnestcdfallCount_def,
      eareccdfallCount_def, nrcdfallCount_def]
    have h1 : σ.cycleDoubleFallSet.filter (fun i ↦ σ.lowerNestingsAt i = 0) =
        eareccdfallSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleDoubleFallSet_iff, mem_eareccdfallSet_iff,
        isCycleDoubleFallAt_iff]
    have h2 : σ.cycleDoubleFallSet.filter (fun i ↦ σ.lowerNestingsAt i ≠ 0) =
        nrcdfallSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleDoubleFallSet_iff, mem_nrcdfallSet_iff,
        isCycleDoubleFallAt_iff]
    rw [h1, h2]
    ring
  have hcdrise :
      (∏ i ∈ σ.cycleDoubleRiseSet,
          pp2 ^ σ.upperCrossingsAt i * qp2 ^ σ.upperNestingsAt i *
            (if σ.upperNestingsAt i = 0 then y₂ else v₂)) =
        pp2 ^ ucrosscdriseCount σ * qp2 ^ unestcdriseCount σ *
          y₂ ^ ereccdriseCount σ * v₂ ^ nrcdriseCount σ := by
    rw [prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      prod_ite_zero_filter_card, ← ucrosscdriseCount_def, ← unestcdriseCount_def,
      ereccdriseCount_def, nrcdriseCount_def]
    have h1 : σ.cycleDoubleRiseSet.filter (fun i ↦ σ.upperNestingsAt i = 0) =
        ereccdriseSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleDoubleRiseSet_iff, mem_ereccdriseSet_iff,
        isCycleDoubleRiseAt_iff]
    have h2 : σ.cycleDoubleRiseSet.filter (fun i ↦ σ.upperNestingsAt i ≠ 0) =
        nrcdriseSet σ := by
      ext i
      simp only [Finset.mem_filter, mem_cycleDoubleRiseSet_iff, mem_nrcdriseSet_iff,
        isCycleDoubleRiseAt_iff]
    rw [h1, h2]
    ring
  have hfix :
      (∏ i ∈ σ.fixedPointFinset, s ^ σ.pseudoNestingsAt i * w (σ.pseudoNestingsAt i)) =
        s ^ σ.pseudoNestings * ∏ i ∈ σ.fixedPointFinset, w (σ.pseudoNestingsAt i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pseudoNestings_def]
  rw [hcval, hcpeak, hcdfall, hcdrise, hfix]
  ring

/-- **Proposition `prop.permutations.Jtype.pq.lambda=-1` (Section 4.2)**:
`(p, q)` J-fraction for permutations at `λ = -1`. -/
theorem permPQJFraction_neg_one {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A)
    (pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s : A) :
    PowerSeries.mk
        (fun n ↦ permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s (-1) n) =
      PowerSeries.jFraction
        (fun n ↦ match n with
          | 0 => -w 0
          | n' + 1 =>
            ((-pm2) ^ n' * x₂ + qm2 * pqInt (-pm2) qm2 n' * u₂) +
              ((-pp2) ^ n' * y₂ + qp2 * pqInt (-pp2) qp2 n' * v₂) - s ^ (n' + 1) * w (n' + 1))
        (fun k ↦
          -(((-pm1) ^ k * x₁ + qm1 * pqInt (-pm1) qm1 k * u₁) *
            ((-pp1) ^ k * y₁ + qp1 * pqInt (-pp1) qp1 k * v₁))) := by
  have hspec :
      PowerSeries.mk
          (fun n ↦ permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w
            pp1 pp2 pm1 pm2 qp1 qp2 qm1 qm2 s (-1) n) =
        PowerSeries.mk
          (fun n ↦ permMasterPoly
            (fun ℓ ℓ' ↦ pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then y₁ else v₁))
            (fun ℓ ℓ' ↦ pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then x₁ else u₁))
            (fun ℓ ℓ' ↦ pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then x₂ else u₂))
            (fun ℓ ℓ' ↦ pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then y₂ else v₂))
            (fun ℓ ↦ s ^ ℓ * w ℓ) (-1) n) := by
    ext n
    simp [permPQPoly_eq_master]
  rw [hspec, permMasterJFraction_neg_one]
  refine congrArg₂ PowerSeries.jFraction ?_ ?_
  · ext n
    cases n with
    | zero => simp
    | succ n' =>
      dsimp only
      simp only [Nat.add_sub_cancel]
      rw [sum_range_succ_alt_pq pm2 qm2 x₂ u₂ n', sum_range_succ_alt_pq pp2 qp2 y₂ v₂ n']
  · ext k
    rw [sum_range_succ_alt_pq pp1 qp1 y₁ v₁ k, sum_range_succ_alt_pq pm1 qm1 x₁ u₁ k]
    ring

end PQJFraction

/-! ### Section 4.3: Simple J-fraction for permutations at `λ = -1` -/

section SimpleJFraction

/-- Polynomial `P_n(x₁, x₂, y₁, y₂, u₁, u₂, v₁, v₂, w, λ)` without crossing and nesting
statistics. -/
def permSimplePoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A) (lam : A) (n : ℕ) : A :=
  ∑ σ : Perm (Fin n),
    x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
      y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
      u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
      v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
      (∏ i ∈ σ.fixedPointFinset, w (σ.pseudoNestingsAt i)) *
      lam ^ σ.totalCycleCount

theorem permSimplePoly_def {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A) (lam : A) (n : ℕ) :
    permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w lam n =
      ∑ σ : Perm (Fin n),
        x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
          y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
          u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
          v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
          (∏ i ∈ σ.fixedPointFinset, w (σ.pseudoNestingsAt i)) *
          lam ^ σ.totalCycleCount := rfl

@[simp] theorem permSimplePoly_zero {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A) (lam : A) :
    permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w lam 0 = 1 := by
  have h : permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w lam 0 =
      permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w 1 1 1 1 1 1 1 1 1 lam 0 := by
    simp [permSimplePoly_def, permPQPoly_def]
  rw [h, permPQPoly_zero]

theorem permSimplePoly_eq_permPQPoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A) (lam : A) (n : ℕ) :
    permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w lam n =
      permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w 1 1 1 1 1 1 1 1 1 lam n := by
  simp [permSimplePoly_def, permPQPoly_def]

/-- **Proposition `prop.permutations.Jtype.lambda=-1` (Section 4.3)**:
simple J-fraction for permutations at `λ = -1`. -/
theorem permSimpleJFraction_neg_one {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : A) (w : ℕ → A) :
    PowerSeries.mk (fun n ↦ permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w (-1) n) =
      PowerSeries.jFraction
        (fun n ↦ match n with
          | 0 => -w 0
          | n' + 1 =>
            if Even (n' + 1) then -x₂ + u₂ - y₂ + v₂ - w (n' + 1) else x₂ + y₂ - w (n' + 1))
        (fun k ↦ if Even (k + 1) then -((x₁ - u₁) * (y₁ - v₁)) else -(x₁ * y₁)) := by
  have hspec :
      PowerSeries.mk (fun n ↦ permSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w (-1) n) =
        PowerSeries.mk
          (fun n ↦ permPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ w 1 1 1 1 1 1 1 1 1 (-1) n) := by
    ext n
    simp [permSimplePoly_eq_permPQPoly]
  rw [hspec, permPQJFraction_neg_one]
  refine congrArg₂ PowerSeries.jFraction ?_ ?_
  · ext n
    cases n with
    | zero => rfl
    | succ n' =>
      dsimp only
      rw [pqInt_neg_one_one]
      by_cases h : Even n'
      · have ho : ¬ Even (n' + 1) := Nat.not_even_iff_odd.mpr h.add_one
        simp [h, ho, h.neg_one_pow]
      · have he : Even (n' + 1) := (Nat.not_even_iff_odd.mp h).add_one
        have ho : Odd n' := Nat.not_even_iff_odd.mp h
        simp [h, he, ho.neg_one_pow]
        ring
  · ext k
    rw [pqInt_neg_one_one]
    by_cases h : Even k
    · have ho : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr h.add_one
      simp [h, ho, h.neg_one_pow]
    · have he : Even (k + 1) := (Nat.not_even_iff_odd.mp h).add_one
      have ho : Odd k := Nat.not_even_iff_odd.mp h
      simp [h, he, ho.neg_one_pow]
      ring

end SimpleJFraction

/-! ### Section 4.4: Cycle-alternating permutations at `λ = -1` -/

section CycleAltSFraction

attribute [local instance] instDecidablePredIsCycleAlt

/-- Master polynomial `P_m(a, b, λ)` restricted to cycle-alternating permutations on `Fin m`
(`c = d = e = 0` specialization of `permMasterPoly`). -/
def cycleAltMasterPoly {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) (lam : A) (m : ℕ) : A :=
  ∑ σ ∈ (Finset.univ : Finset (Perm (Fin m))).filter IsCycleAlt,
    lam ^ σ.totalCycleCount *
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i))

theorem cycleAltMasterPoly_def {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) (lam : A) (m : ℕ) :
    cycleAltMasterPoly a b lam m =
      ∑ σ ∈ (Finset.univ : Finset (Perm (Fin m))).filter IsCycleAlt,
        lam ^ σ.totalCycleCount *
          (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
          (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) := rfl

@[simp] theorem cycleAltMasterPoly_zero {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) (lam : A) :
    cycleAltMasterPoly a b lam 0 = 1 := by
  have hemp : ∀ t : Finset (Fin 0), t = ∅ := fun t ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  have h1 : IsCycleAlt (1 : Perm (Fin 0)) := by
    rw [isCycleAlt_def]
    exact ⟨hemp _, hemp _, hemp _⟩
  have hfilt : (Finset.univ : Finset (Perm (Fin 0))).filter IsCycleAlt = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim σ 1, fun h ↦ h ▸ h1⟩
  rw [cycleAltMasterPoly_def, hfilt, Finset.sum_singleton]
  simp [totalCycleCount_one, hemp]

theorem cycleAltMasterPoly_eq_permMasterPoly {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) (lam : A) (m : ℕ) :
    cycleAltMasterPoly a b lam m = permMasterPoly a b 0 0 0 lam m := by
  rw [cycleAltMasterPoly_def, permMasterPoly_def]
  simp only [Pi.zero_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Perm (Fin m))) IsCycleAlt]
  have hca :
      (∑ σ ∈ (Finset.univ : Finset (Perm (Fin m))).filter IsCycleAlt,
          lam ^ σ.totalCycleCount *
            (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
            (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
            (∏ _ ∈ σ.cycleDoubleFallSet, (0 : A)) *
            (∏ _ ∈ σ.cycleDoubleRiseSet, (0 : A)) *
            (∏ _ ∈ σ.fixedPointFinset, (0 : A))) =
        cycleAltMasterPoly a b lam m := by
    rw [cycleAltMasterPoly_def]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hca' := (Finset.mem_filter.mp hσ).2
    rw [isCycleAlt_def] at hca'
    rcases hca' with ⟨hr, hf, hfix⟩
    simp [hr, hf, hfix]
  have hnon :
      (∑ σ ∈ (Finset.univ : Finset (Perm (Fin m))).filter (fun σ : Perm (Fin m) ↦ ¬ IsCycleAlt σ),
          lam ^ σ.totalCycleCount *
            (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
            (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
            (∏ _ ∈ σ.cycleDoubleFallSet, (0 : A)) *
            (∏ _ ∈ σ.cycleDoubleRiseSet, (0 : A)) *
            (∏ _ ∈ σ.fixedPointFinset, (0 : A))) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hn := (Finset.mem_filter.mp hσ).2
    rw [isCycleAlt_def] at hn
    by_cases hf : σ.cycleDoubleFallSet = ∅
    · by_cases hr : σ.cycleDoubleRiseSet = ∅
      · have hfix : σ.fixedPointFinset ≠ ∅ := fun h0 ↦ hn ⟨hr, hf, h0⟩
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hfix
        rw [Finset.prod_eq_zero hi rfl, mul_zero]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hr
        rw [Finset.prod_eq_zero hi rfl]
        ring
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hf
      rw [Finset.prod_eq_zero hi rfl]
      ring
  rw [hca, hnon, add_zero]
  rfl

theorem cycleAltMasterPoly_odd {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) (lam : A) (n : ℕ) :
    cycleAltMasterPoly a b lam (2 * n + 1) = 0 := by
  rw [cycleAltMasterPoly_def]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  exfalso
  have hca := (Finset.mem_filter.mp hσ).2
  rw [isCycleAlt_def] at hca
  have hsum := σ.cycleClassification_card_sum
  have hpv := σ.cyclePeakCount_eq_cycleValleyCount
  rw [cycleDoubleRiseCount_def, hca.1, Finset.card_empty,
    cycleDoubleFallCount_def, hca.2.1, Finset.card_empty,
    fixedPointCount_def, hca.2.2, Finset.card_empty] at hsum
  omega

/-- **Proposition `prop.cyclealt.Stype.final1.lambda=-1` (Section 4.4)**:
master S-fraction for cycle-alternating permutations at `λ = -1`. -/
theorem cycleAltMasterSFraction_neg_one {A : Type*} [CommRing A]
    (a b : ℕ → ℕ → A) :
    PowerSeries.mk (fun n ↦ cycleAltMasterPoly a b (-1) (2 * n)) =
      PowerSeries.sFraction
        (fun k ↦ -((∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * a ℓ (k - ℓ)) *
          (∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * b ℓ (k - ℓ)))) := by
  let β : ℕ → A := fun k ↦
    -((∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * a ℓ (k - ℓ)) *
      (∑ ℓ ∈ Finset.range (k + 1), (-1 : A) ^ ℓ * b ℓ (k - ℓ)))
  have hj :
      PowerSeries.mk (fun m ↦ permMasterPoly a b 0 0 0 (-1) m) =
        PowerSeries.jFraction (0 : ℕ → A) β := by
    rw [permMasterJFraction_neg_one]
    refine congrArg₂ PowerSeries.jFraction ?_ rfl
    ext n
    simp
  ext n
  rw [PowerSeries.coeff_mk, cycleAltMasterPoly_eq_permMasterPoly,
    ← PowerSeries.coeff_mk (2 * n) (fun m ↦ permMasterPoly a b 0 0 0 (-1) m),
    hj, PowerSeries.coeff_jFraction_zero_even]

/-- Unconditional height-parity invariant for cycle-alternating permutations: every cut height
`permHeight σ m` satisfies `permHeight σ m ≡ m [MOD 2]`. -/
theorem permHeight_modEq_of_isCycleAlt {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsCycleAlt σ) :
    ∀ {m : ℕ}, m ≤ 2 * n → permHeight σ m ≡ m [MOD 2] := by
  have hpv := (isCycleAlt_iff_peak_or_valley σ).mp hσ
  intro m hm
  induction m with
  | zero => rw [permHeight_zero]
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    let i : Fin (2 * n) := ⟨m, hm⟩
    have hstep := permHeight_succ_eq σ i
    change permHeight σ (m + 1) = _ at hstep
    rw [Nat.ModEq] at hprev ⊢
    rcases hpv i with hp | hv
    · have hnv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hp.2 h.2
      have hpos : 0 < permHeight σ i := (lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hp).1
      simp only [hnv, hp, ↓reduceIte] at hstep
      change permHeight σ (m + 1) = permHeight σ m - 1 at hstep
      change 0 < permHeight σ m at hpos
      omega
    · simp only [hv, ↓reduceIte] at hstep
      change permHeight σ (m + 1) = permHeight σ m + 1 at hstep
      omega

/-- **Deb–Sokal Lemma 4.2, cycle-valley part**:
for any cycle-alternating permutation `σ` on `Fin (2 * n)` and any cycle valley `i`,
`ucross(i, σ) + unest(i, σ) ≡ (i : ℕ) [MOD 2]` (`i_1based - 1` mod 2). -/
theorem cycleAlt_ucross_add_unest_modEq {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsCycleAlt σ)
    {i : Fin (2 * n)} (hi : σ.IsCycleValleyAt i) :
    σ.upperCrossingsAt i + σ.upperNestingsAt i ≡ (i : ℕ) [MOD 2] := by
  rw [upperCrossingsAt_add_upperNestingsAt_of_cval hi]
  exact permHeight_modEq_of_isCycleAlt hσ i.isLt.le

/-- **Deb–Sokal Lemma 4.2, cycle-peak part**:
for any cycle-alternating permutation `σ` on `Fin (2 * n)` and any cycle peak `i`,
`lcross(i, σ) + lnest(i, σ) ≡ (i : ℕ) + 1 [MOD 2]` (`i_1based` mod 2). -/
theorem cycleAlt_lcross_add_lnest_modEq {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsCycleAlt σ)
    {i : Fin (2 * n)} (hi : σ.IsCyclePeakAt i) :
    σ.lowerCrossingsAt i + σ.lowerNestingsAt i ≡ (i : ℕ) + 1 [MOD 2] := by
  have hsum := lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hi
  have hht := permHeight_modEq_of_isCycleAlt hσ i.isLt.le
  rw [Nat.ModEq] at hht ⊢
  omega

/-- Combined form of **Deb–Sokal Lemma 4.2** for cycle-alternating
permutations on `Fin (2 * n)`. -/
theorem cycleAlt_cross_add_nest_modEq {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsCycleAlt σ)
    (i : Fin (2 * n)) :
    (σ.IsCycleValleyAt i → σ.upperCrossingsAt i + σ.upperNestingsAt i ≡ (i : ℕ) [MOD 2]) ∧
      (σ.IsCyclePeakAt i → σ.lowerCrossingsAt i + σ.lowerNestingsAt i ≡ (i : ℕ) + 1 [MOD 2]) :=
  ⟨fun hv ↦ cycleAlt_ucross_add_unest_modEq hσ hv,
    fun hp ↦ cycleAlt_lcross_add_lnest_modEq hσ hp⟩

/-- Parity-refined `(p, q)` polynomial `Q_n` enumerating cycle-alternating permutations on
`Fin (2 * n)`. Note that `even`/`odd` denote
1-based parity on `[2n]`, corresponding to `Odd (i : ℕ)` / `Even (i : ℕ)` on `Fin (2 * n)`. -/
def cycleAltPQPoly {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam : A) (n : ℕ) : A :=
  ∑ σ ∈ cycleAltFinset n,
    xe ^ eareccpeakevenCount σ * ye ^ ereccvalevenCount σ *
      ue ^ nrcpeakevenCount σ * ve ^ nrcvalevenCount σ *
      xo ^ eareccpeakoddCount σ * yo ^ ereccvaloddCount σ *
      uo ^ nrcpeakoddCount σ * vo ^ nrcvaloddCount σ *
      pm1 ^ lcrosscpeakevenCount σ * pm2 ^ lcrosscpeakoddCount σ *
      pp1 ^ ucrosscvaloddCount σ * pp2 ^ ucrosscvalevenCount σ *
      qm1 ^ lnestcpeakevenCount σ * qm2 ^ lnestcpeakoddCount σ *
      qp1 ^ unestcvaloddCount σ * qp2 ^ unestcvalevenCount σ *
      lam ^ σ.totalCycleCount

theorem cycleAltPQPoly_def {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam : A) (n : ℕ) :
    cycleAltPQPoly xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam n =
      ∑ σ ∈ cycleAltFinset n,
        xe ^ eareccpeakevenCount σ * ye ^ ereccvalevenCount σ *
          ue ^ nrcpeakevenCount σ * ve ^ nrcvalevenCount σ *
          xo ^ eareccpeakoddCount σ * yo ^ ereccvaloddCount σ *
          uo ^ nrcpeakoddCount σ * vo ^ nrcvaloddCount σ *
          pm1 ^ lcrosscpeakevenCount σ * pm2 ^ lcrosscpeakoddCount σ *
          pp1 ^ ucrosscvaloddCount σ * pp2 ^ ucrosscvalevenCount σ *
          qm1 ^ lnestcpeakevenCount σ * qm2 ^ lnestcpeakoddCount σ *
          qp1 ^ unestcvaloddCount σ * qp2 ^ unestcvalevenCount σ *
          lam ^ σ.totalCycleCount := rfl

@[simp] theorem cycleAltPQPoly_zero {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam : A) :
    cycleAltPQPoly xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam 0 = 1 := by
  have hemp : ∀ t : Finset (Fin 0), t = ∅ := fun t ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  have h1 : IsCycleAlt (1 : Perm (Fin (2 * 0))) := by
    rw [isCycleAlt_def]
    exact ⟨hemp _, hemp _, hemp _⟩
  have hfilt : cycleAltFinset 0 = {1} := by
    ext σ
    simp only [mem_cycleAltFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext i; exact absurd i.isLt (by omega), fun h ↦ h ▸ h1⟩
  rw [cycleAltPQPoly_def, hfilt, Finset.sum_singleton]
  simp [eareccpeakevenCount_def, ereccvalevenCount_def, nrcpeakevenCount_def, nrcvalevenCount_def,
    eareccpeakoddCount_def, ereccvaloddCount_def, nrcpeakoddCount_def, nrcvaloddCount_def,
    lcrosscpeakevenCount_def, lcrosscpeakoddCount_def, ucrosscvaloddCount_def,
    ucrosscvalevenCount_def, lnestcpeakevenCount_def, lnestcpeakoddCount_def,
    unestcvaloddCount_def, unestcvalevenCount_def, totalCycleCount_one, hemp]

private lemma filter_even_add_odd_sum {n : ℕ} {A : Type*} [CommRing A]
    (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → ℕ) (wEven wOdd : A) :
    (∏ i ∈ s, if Even (i : ℕ) then wEven ^ f i else wOdd ^ f i) =
      wEven ^ (∑ i ∈ s.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ)), f i) *
        wOdd ^ (∑ i ∈ s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)), f i) := by
  have hf : s.filter (fun i : Fin (2 * n) ↦ ¬ Even (i : ℕ)) =
      s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ)) := by
    ext i
    simp [Finset.mem_filter, Nat.not_even_iff_odd]
  rw [Finset.prod_ite, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hf]

private lemma filter_even_add_odd_ite {n : ℕ} {A : Type*} [CommRing A]
    (s : Finset (Fin (2 * n))) (g : Fin (2 * n) → ℕ)
    (evenZ evenNZ oddZ oddNZ : A) :
    (∏ i ∈ s,
        if Even (i : ℕ) then (if g i = 0 then evenZ else evenNZ)
        else (if g i = 0 then oddZ else oddNZ)) =
      evenZ ^ (s.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ g i = 0)).card *
        evenNZ ^ (s.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ g i ≠ 0)).card *
        oddZ ^ (s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ g i = 0)).card *
        oddNZ ^ (s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ g i ≠ 0)).card := by
  rw [Finset.prod_ite, prod_ite_zero_filter_card, prod_ite_zero_filter_card]
  have hf1 :
      ((s.filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).filter fun i : Fin (2 * n) ↦ g i = 0) =
        s.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ g i = 0) := by
    ext i; simp [Finset.mem_filter, and_assoc]
  have hf2 :
      ((s.filter fun i : Fin (2 * n) ↦ Even (i : ℕ)).filter fun i : Fin (2 * n) ↦ g i ≠ 0) =
        s.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ g i ≠ 0) := by
    ext i; simp [Finset.mem_filter, and_assoc]
  have hf3 :
      ((s.filter fun i : Fin (2 * n) ↦ ¬ Even (i : ℕ)).filter fun i : Fin (2 * n) ↦ g i = 0) =
        s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ g i = 0) := by
    ext i; simp [Finset.mem_filter, Nat.not_even_iff_odd, and_assoc]
  have hf4 :
      ((s.filter fun i : Fin (2 * n) ↦ ¬ Even (i : ℕ)).filter fun i : Fin (2 * n) ↦ g i ≠ 0) =
        s.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ g i ≠ 0) := by
    ext i; simp [Finset.mem_filter, Nat.not_even_iff_odd, and_assoc]
  rw [hf1, hf2, hf3, hf4]
  ring

theorem cycleAltPQPoly_eq_cycleAltMasterPoly {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam : A) (n : ℕ) :
    cycleAltPQPoly xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 lam n =
      cycleAltMasterPoly
        (fun ℓ ℓ' ↦ if Even (ℓ + ℓ') then
            pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then yo else vo)
          else
            pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then ye else ve))
        (fun ℓ ℓ' ↦ if Even (ℓ + ℓ') then
            pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then xe else ue)
          else
            pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then xo else uo))
        lam (2 * n) := by
  let a : ℕ → ℕ → A := fun ℓ ℓ' ↦
    if Even (ℓ + ℓ') then pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then yo else vo)
    else pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then ye else ve)
  let b : ℕ → ℕ → A := fun ℓ ℓ' ↦
    if Even (ℓ + ℓ') then pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then xe else ue)
    else pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then xo else uo)
  have hfilt :
      cycleAltFinset n = (Finset.univ : Finset (Perm (Fin (2 * n)))).filter IsCycleAlt := by
    ext σ
    simp [mem_cycleAltFinset_iff]
  rw [cycleAltPQPoly_def, cycleAltMasterPoly_def, ← hfilt]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hca : IsCycleAlt σ := (mem_cycleAltFinset_iff σ).mp hσ
  have hcval_eq :
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) =
        ∏ i ∈ σ.cycleValleySet,
          if Even (i : ℕ) then
            pp1 ^ σ.upperCrossingsAt i * qp1 ^ σ.upperNestingsAt i *
              (if σ.upperNestingsAt i = 0 then yo else vo)
          else
            pp2 ^ σ.upperCrossingsAt i * qp2 ^ σ.upperNestingsAt i *
              (if σ.upperNestingsAt i = 0 then ye else ve) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hv : σ.IsCycleValleyAt i := (mem_cycleValleySet_iff σ i).mp hi
    have hmod := cycleAlt_ucross_add_unest_modEq hca hv
    have hev : Even (σ.upperCrossingsAt i + σ.upperNestingsAt i) ↔ Even (i : ℕ) := by
      rw [Nat.ModEq] at hmod
      rw [Nat.even_iff, Nat.even_iff, hmod]
    simp only [a, hev]
  have hcpeak_eq :
      (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) =
        ∏ i ∈ σ.cyclePeakSet,
          if Even (i : ℕ) then
            pm2 ^ σ.lowerCrossingsAt i * qm2 ^ σ.lowerNestingsAt i *
              (if σ.lowerNestingsAt i = 0 then xo else uo)
          else
            pm1 ^ σ.lowerCrossingsAt i * qm1 ^ σ.lowerNestingsAt i *
              (if σ.lowerNestingsAt i = 0 then xe else ue) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hp : σ.IsCyclePeakAt i := (mem_cyclePeakSet_iff σ i).mp hi
    have hmod := cycleAlt_lcross_add_lnest_modEq hca hp
    have hev : Even (σ.lowerCrossingsAt i + σ.lowerNestingsAt i) ↔ Odd (i : ℕ) := by
      rw [Nat.ModEq] at hmod
      rw [Nat.even_iff, hmod, Nat.odd_iff]
      omega
    by_cases hi_ev : Even (i : ℕ)
    · have hno : ¬ Even (σ.lowerCrossingsAt i + σ.lowerNestingsAt i) :=
        fun h ↦ (Nat.not_odd_iff_even.mpr hi_ev) (hev.mp h)
      simp only [b, hi_ev, hno, ↓reduceIte]
    · have hye : Even (σ.lowerCrossingsAt i + σ.lowerNestingsAt i) :=
        hev.mpr (Nat.not_even_iff_odd.mp hi_ev)
      simp only [b, hi_ev, hye, ↓reduceIte]
  rw [hcval_eq, hcpeak_eq]
  have hcval_split :
      (∏ i ∈ σ.cycleValleySet,
          if Even (i : ℕ) then
            pp1 ^ σ.upperCrossingsAt i * qp1 ^ σ.upperNestingsAt i *
              (if σ.upperNestingsAt i = 0 then yo else vo)
          else
            pp2 ^ σ.upperCrossingsAt i * qp2 ^ σ.upperNestingsAt i *
              (if σ.upperNestingsAt i = 0 then ye else ve)) =
        pp1 ^ ucrosscvaloddCount σ * pp2 ^ ucrosscvalevenCount σ *
          qp1 ^ unestcvaloddCount σ * qp2 ^ unestcvalevenCount σ *
          yo ^ ereccvaloddCount σ * vo ^ nrcvaloddCount σ *
          ye ^ ereccvalevenCount σ * ve ^ nrcvalevenCount σ := by
    have hsep1 :
        (∏ i ∈ σ.cycleValleySet,
            if Even (i : ℕ) then
              pp1 ^ σ.upperCrossingsAt i * qp1 ^ σ.upperNestingsAt i *
                (if σ.upperNestingsAt i = 0 then yo else vo)
            else
              pp2 ^ σ.upperCrossingsAt i * qp2 ^ σ.upperNestingsAt i *
                (if σ.upperNestingsAt i = 0 then ye else ve)) =
          (∏ i ∈ σ.cycleValleySet,
              if Even (i : ℕ) then pp1 ^ σ.upperCrossingsAt i else pp2 ^ σ.upperCrossingsAt i) *
            (∏ i ∈ σ.cycleValleySet,
              if Even (i : ℕ) then qp1 ^ σ.upperNestingsAt i else qp2 ^ σ.upperNestingsAt i) *
            (∏ i ∈ σ.cycleValleySet,
              if Even (i : ℕ) then (if σ.upperNestingsAt i = 0 then yo else vo)
              else (if σ.upperNestingsAt i = 0 then ye else ve)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsep1, filter_even_add_odd_sum, filter_even_add_odd_sum, filter_even_add_odd_ite,
      ← ucrosscvaloddCount_def, ← ucrosscvalevenCount_def,
      ← unestcvaloddCount_def, ← unestcvalevenCount_def,
      ereccvaloddCount_def, nrcvaloddCount_def, ereccvalevenCount_def, nrcvalevenCount_def]
    have hs1 :
        (σ.cycleValleySet.filter fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ σ.upperNestingsAt i = 0) =
          (ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_ereccvalSet_iff,
        isCycleValleyAt_iff]
      tauto
    have hs2 :
        (σ.cycleValleySet.filter fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ σ.upperNestingsAt i ≠ 0) =
          (nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_nrcvalSet_iff,
        isCycleValleyAt_iff]
      tauto
    have hs3 :
        (σ.cycleValleySet.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ σ.upperNestingsAt i = 0) =
          (ereccvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_ereccvalSet_iff,
        isCycleValleyAt_iff]
      tauto
    have hs4 :
        (σ.cycleValleySet.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ σ.upperNestingsAt i ≠ 0) =
          (nrcvalSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cycleValleySet_iff, mem_nrcvalSet_iff,
        isCycleValleyAt_iff]
      tauto
    rw [hs1, hs2, hs3, hs4]
    ring
  have hcpeak_split :
      (∏ i ∈ σ.cyclePeakSet,
          if Even (i : ℕ) then
            pm2 ^ σ.lowerCrossingsAt i * qm2 ^ σ.lowerNestingsAt i *
              (if σ.lowerNestingsAt i = 0 then xo else uo)
          else
            pm1 ^ σ.lowerCrossingsAt i * qm1 ^ σ.lowerNestingsAt i *
              (if σ.lowerNestingsAt i = 0 then xe else ue)) =
        pm2 ^ lcrosscpeakoddCount σ * pm1 ^ lcrosscpeakevenCount σ *
          qm2 ^ lnestcpeakoddCount σ * qm1 ^ lnestcpeakevenCount σ *
          xo ^ eareccpeakoddCount σ * uo ^ nrcpeakoddCount σ *
          xe ^ eareccpeakevenCount σ * ue ^ nrcpeakevenCount σ := by
    have hsep1 :
        (∏ i ∈ σ.cyclePeakSet,
            if Even (i : ℕ) then
              pm2 ^ σ.lowerCrossingsAt i * qm2 ^ σ.lowerNestingsAt i *
                (if σ.lowerNestingsAt i = 0 then xo else uo)
            else
              pm1 ^ σ.lowerCrossingsAt i * qm1 ^ σ.lowerNestingsAt i *
                (if σ.lowerNestingsAt i = 0 then xe else ue)) =
          (∏ i ∈ σ.cyclePeakSet,
              if Even (i : ℕ) then pm2 ^ σ.lowerCrossingsAt i else pm1 ^ σ.lowerCrossingsAt i) *
            (∏ i ∈ σ.cyclePeakSet,
              if Even (i : ℕ) then qm2 ^ σ.lowerNestingsAt i else qm1 ^ σ.lowerNestingsAt i) *
            (∏ i ∈ σ.cyclePeakSet,
              if Even (i : ℕ) then (if σ.lowerNestingsAt i = 0 then xo else uo)
              else (if σ.lowerNestingsAt i = 0 then xe else ue)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsep1, filter_even_add_odd_sum, filter_even_add_odd_sum, filter_even_add_odd_ite,
      ← lcrosscpeakoddCount_def, ← lcrosscpeakevenCount_def,
      ← lnestcpeakoddCount_def, ← lnestcpeakevenCount_def,
      eareccpeakoddCount_def, nrcpeakoddCount_def, eareccpeakevenCount_def, nrcpeakevenCount_def]
    have hs1 :
        (σ.cyclePeakSet.filter fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ σ.lowerNestingsAt i = 0) =
          (eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_eareccpeakSet_iff,
        isCyclePeakAt_iff]
      tauto
    have hs2 :
        (σ.cyclePeakSet.filter fun i : Fin (2 * n) ↦ Even (i : ℕ) ∧ σ.lowerNestingsAt i ≠ 0) =
          (nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_nrcpeakSet_iff,
        isCyclePeakAt_iff]
      tauto
    have hs3 :
        (σ.cyclePeakSet.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ σ.lowerNestingsAt i = 0) =
          (eareccpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_eareccpeakSet_iff,
        isCyclePeakAt_iff]
      tauto
    have hs4 :
        (σ.cyclePeakSet.filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) ∧ σ.lowerNestingsAt i ≠ 0) =
          (nrcpeakSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_cyclePeakSet_iff, mem_nrcpeakSet_iff,
        isCyclePeakAt_iff]
      tauto
    rw [hs1, hs2, hs3, hs4]
    ring
  rw [hcval_split, hcpeak_split]
  ring

/-- **Proposition `prop.cyclealt.Stype.final1.lambda=-1.pq` (Section 4.4)**:
`(p, q)` S-fraction for cycle-alternating permutations at `λ = -1`. -/
theorem cycleAltPQSFraction_neg_one {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 : A) :
    PowerSeries.mk
        (fun n ↦ cycleAltPQPoly xe ye ue ve xo yo uo vo pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 (-1) n) =
      PowerSeries.sFraction
        (fun m ↦
          if Even m then
            -((pm1 ^ m * xe + qm1 * pqInt (-pm1) qm1 m * ue) *
              (pp1 ^ m * yo + qp1 * pqInt (-pp1) qp1 m * vo))
          else
            -(((-(pm2 ^ m) * xo + qm2 * pqInt (-pm2) qm2 m * uo) *
              (-(pp2 ^ m) * ye + qp2 * pqInt (-pp2) qp2 m * ve)))) := by
  let a : ℕ → ℕ → A := fun ℓ ℓ' ↦
    if Even (ℓ + ℓ') then pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then yo else vo)
    else pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then ye else ve)
  let b : ℕ → ℕ → A := fun ℓ ℓ' ↦
    if Even (ℓ + ℓ') then pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then xe else ue)
    else pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then xo else uo)
  have hspec :
      PowerSeries.mk
          (fun n ↦ cycleAltPQPoly xe ye ue ve xo yo uo vo
            pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 (-1) n) =
        PowerSeries.mk (fun n ↦ cycleAltMasterPoly a b (-1) (2 * n)) := by
    ext n
    simp_rw [cycleAltPQPoly_eq_cycleAltMasterPoly]
    rfl
  rw [hspec, cycleAltMasterSFraction_neg_one a b]
  refine congrArg PowerSeries.sFraction ?_
  ext m
  by_cases hm : Even m
  · have hsum_a :
        (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * a ℓ (m - ℓ)) =
          pp1 ^ m * yo + qp1 * pqInt (-pp1) qp1 m * vo := by
      have hcongr :
          (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * a ℓ (m - ℓ)) =
            ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : A) ^ ℓ * (pp1 ^ ℓ * qp1 ^ (m - ℓ) * (if m - ℓ = 0 then yo else vo)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hle : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hadd : ℓ + (m - ℓ) = m := Nat.add_sub_cancel' hle
        simp only [a, hadd, hm, ↓reduceIte]
      rw [hcongr, sum_range_succ_alt_pq, neg_pow, hm.neg_one_pow, one_mul]
    have hsum_b :
        (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * b ℓ (m - ℓ)) =
          pm1 ^ m * xe + qm1 * pqInt (-pm1) qm1 m * ue := by
      have hcongr :
          (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * b ℓ (m - ℓ)) =
            ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : A) ^ ℓ * (pm1 ^ ℓ * qm1 ^ (m - ℓ) * (if m - ℓ = 0 then xe else ue)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hle : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hadd : ℓ + (m - ℓ) = m := Nat.add_sub_cancel' hle
        simp only [b, hadd, hm, ↓reduceIte]
      rw [hcongr, sum_range_succ_alt_pq, neg_pow, hm.neg_one_pow, one_mul]
    simp only [hm, ↓reduceIte, hsum_a, hsum_b]
    ring
  · have hod : Odd m := Nat.not_even_iff_odd.mp hm
    have hsum_a :
        (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * a ℓ (m - ℓ)) =
          -(pp2 ^ m) * ye + qp2 * pqInt (-pp2) qp2 m * ve := by
      have hcongr :
          (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * a ℓ (m - ℓ)) =
            ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : A) ^ ℓ * (pp2 ^ ℓ * qp2 ^ (m - ℓ) * (if m - ℓ = 0 then ye else ve)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hle : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hadd : ℓ + (m - ℓ) = m := Nat.add_sub_cancel' hle
        simp only [a, hadd, hm, ↓reduceIte]
      rw [hcongr, sum_range_succ_alt_pq, neg_pow, hod.neg_one_pow]
      ring
    have hsum_b :
        (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * b ℓ (m - ℓ)) =
          -(pm2 ^ m) * xo + qm2 * pqInt (-pm2) qm2 m * uo := by
      have hcongr :
          (∑ ℓ ∈ Finset.range (m + 1), (-1 : A) ^ ℓ * b ℓ (m - ℓ)) =
            ∑ ℓ ∈ Finset.range (m + 1),
              (-1 : A) ^ ℓ * (pm2 ^ ℓ * qm2 ^ (m - ℓ) * (if m - ℓ = 0 then xo else uo)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hle : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hadd : ℓ + (m - ℓ) = m := Nat.add_sub_cancel' hle
        simp only [b, hadd, hm, ↓reduceIte]
      rw [hcongr, sum_range_succ_alt_pq, neg_pow, hod.neg_one_pow]
      ring
    simp only [hm, ↓reduceIte, hsum_a, hsum_b]
    ring

/-- Simple parity-refined polynomial `Q_n(x_e, y_e, u_e, v_e, x_o, y_o, u_o, v_o, λ)`
enumerating cycle-alternating permutations on `Fin (2 * n)` without crossing/nesting weights. -/
def cycleAltSimplePoly {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo lam : A) (n : ℕ) : A :=
  ∑ σ ∈ cycleAltFinset n,
    xe ^ eareccpeakevenCount σ * ye ^ ereccvalevenCount σ *
      ue ^ nrcpeakevenCount σ * ve ^ nrcvalevenCount σ *
      xo ^ eareccpeakoddCount σ * yo ^ ereccvaloddCount σ *
      uo ^ nrcpeakoddCount σ * vo ^ nrcvaloddCount σ *
      lam ^ σ.totalCycleCount

theorem cycleAltSimplePoly_def {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo lam : A) (n : ℕ) :
    cycleAltSimplePoly xe ye ue ve xo yo uo vo lam n =
      ∑ σ ∈ cycleAltFinset n,
        xe ^ eareccpeakevenCount σ * ye ^ ereccvalevenCount σ *
          ue ^ nrcpeakevenCount σ * ve ^ nrcvalevenCount σ *
          xo ^ eareccpeakoddCount σ * yo ^ ereccvaloddCount σ *
          uo ^ nrcpeakoddCount σ * vo ^ nrcvaloddCount σ *
          lam ^ σ.totalCycleCount := rfl

@[simp] theorem cycleAltSimplePoly_zero {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo lam : A) :
    cycleAltSimplePoly xe ye ue ve xo yo uo vo lam 0 = 1 := by
  have h : cycleAltSimplePoly xe ye ue ve xo yo uo vo lam 0 =
      cycleAltPQPoly xe ye ue ve xo yo uo vo 1 1 1 1 1 1 1 1 lam 0 := by
    simp [cycleAltSimplePoly_def, cycleAltPQPoly_def]
  rw [h, cycleAltPQPoly_zero]

theorem cycleAltSimplePoly_eq_cycleAltPQPoly {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo lam : A) (n : ℕ) :
    cycleAltSimplePoly xe ye ue ve xo yo uo vo lam n =
      cycleAltPQPoly xe ye ue ve xo yo uo vo 1 1 1 1 1 1 1 1 lam n := by
  simp [cycleAltSimplePoly_def, cycleAltPQPoly_def]

/-- **Proposition `prop.cyclealt.Stype.lambda=-1` (Section 4.4)**:
simple S-fraction for cycle-alternating permutations at `λ = -1`. -/
theorem cycleAltSimpleSFraction_neg_one {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo : A) :
    PowerSeries.mk (fun n ↦ cycleAltSimplePoly xe ye ue ve xo yo uo vo (-1) n) =
      PowerSeries.sFraction
        (fun m ↦ if Even m then -(xe * yo) else -((xo - uo) * (ye - ve))) := by
  have hspec :
      PowerSeries.mk (fun n ↦ cycleAltSimplePoly xe ye ue ve xo yo uo vo (-1) n) =
        PowerSeries.mk
          (fun n ↦ cycleAltPQPoly xe ye ue ve xo yo uo vo 1 1 1 1 1 1 1 1 (-1) n) := by
    ext n
    simp [cycleAltSimplePoly_eq_cycleAltPQPoly]
  rw [hspec, cycleAltPQSFraction_neg_one]
  refine congrArg PowerSeries.sFraction ?_
  ext m
  rw [pqInt_neg_one_one]
  by_cases hm : Even m
  · simp [hm]
  · simp [hm]
    ring

end CycleAltSFraction

section PermNonVacuity

/-- Degree-1 evaluation of `cycleAltSimplePoly` at `λ = -1`:
`Q_1(x_e, y_e, u_e, v_e, x_o, y_o, u_o, v_o, -1) = -(x_e * y_o)`. -/
theorem cycleAltSimplePoly_one {A : Type*} [CommRing A]
    (xe ye ue ve xo yo uo vo : A) :
    cycleAltSimplePoly xe ye ue ve xo yo uo vo (-1) 1 = -(xe * yo) := by
  let α : ℕ → A := fun m ↦ if Even m then -(xe * yo) else -((xo - uo) * (ye - ve))
  let F : A⟦X⟧ := PowerSeries.mk (fun n ↦ cycleAltSimplePoly xe ye ue ve xo yo uo vo (-1) n)
  let g : A⟦X⟧ := PowerSeries.sFraction (fun k ↦ α (k + 1))
  have hs := PowerSeries.sFraction_mul_one_sub α
  have hα0 : α 0 = -(xe * yo) := by simp [α]
  have hshift := congrArg
    (fun p : A⟦X⟧ ↦ p * (1 - PowerSeries.C (α 0) * PowerSeries.X * g))
    (cycleAltSimpleSFraction_neg_one xe ye ue ve xo yo uo vo)
  change F * (1 - PowerSeries.C (α 0) * PowerSeries.X * g) =
      PowerSeries.sFraction α * (1 - PowerSeries.C (α 0) * PowerSeries.X * g) at hshift
  rw [hs] at hshift
  have hrec : F = 1 + PowerSeries.C (-(xe * yo)) * PowerSeries.X * (g * F) := by
    rw [hα0] at hshift
    linear_combination hshift
  have h0 : PowerSeries.coeff 0 F = 1 := by simp [F, cycleAltSimplePoly_zero]
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_sFraction]
  have h1 := congrArg (PowerSeries.coeff 1) hrec
  rw [map_add, PowerSeries.coeff_one, mul_assoc (PowerSeries.C _),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul] at h1
  have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  simp only [Nat.one_ne_zero, ↓reduceIte, zero_add, hanti0, Finset.sum_singleton] at h1
  simpa [F, h0, hg0] using h1

/-- Concrete non-vacuity witness on `Fin 2` and `Fin 4`: `cycleAltFinset 1` has cardinality `1`
(`(0 1)`), `cycleAltFinset 2` is nonempty (`(0 1)(2 3)`), and `cycleAltSimplePoly` matches
`-(xe * yo)` at `n = 1`. -/
theorem cycleAltSimpleSFraction_nonvacuity_witness :
    (cycleAltFinset 1).card = 1 ∧
      (cycleAltFinset 2).Nonempty ∧
      cycleAltSimplePoly (2 : ℤ) 3 5 7 11 13 17 19 (-1) 1 = -26 := by
  have hcard1 : (cycleAltFinset 1).card = 1 := by
    have hfilt : cycleAltFinset 1 = {Equiv.swap (0 : Fin 2) 1} := by
      ext σ
      simp only [mem_cycleAltFinset_iff, isCycleAlt_iff_peak_or_valley, Finset.mem_singleton]
      constructor
      · intro h
        have h0 := h 0
        rcases h0 with hp | hv
        · exact absurd hp.2 (Fin.zero_le _).not_gt
        · have hfin : ∀ x : Fin (2 * 1), x = 0 ∨ x = 1 := fun ⟨k, hk⟩ ↦ by
            rcases k with _ | k
            · exact Or.inl rfl
            · have : k = 0 := by omega
              subst this; exact Or.inr rfl
          have h01 : σ 0 = 1 := (hfin (σ 0)).resolve_left fun h00 ↦
            absurd hv.2 (by rw [h00]; exact lt_irrefl _)
          have h10 : σ 1 = 0 := (hfin (σ 1)).resolve_right fun h11 ↦
            absurd (σ.injective (h11.trans h01.symm)) (by decide)
          ext i
          fin_cases i <;> simp [h01, h10]
      · rintro rfl i
        fin_cases i
        · right; exact ⟨by decide, by decide⟩
        · left; exact ⟨by decide, by decide⟩
    rw [hfilt, Finset.card_singleton]
  have hne2 : (cycleAltFinset 2).Nonempty := by
    refine ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, (mem_cycleAltFinset_iff _).mpr ?_⟩
    rw [isCycleAlt_iff_peak_or_valley]
    intro i
    fin_cases i
    · right; exact ⟨by decide, by decide⟩
    · left; exact ⟨by decide, by decide⟩
    · right; exact ⟨by decide, by decide⟩
    · left; exact ⟨by decide, by decide⟩
  have hc1 : cycleAltSimplePoly (2 : ℤ) 3 5 7 11 13 17 19 (-1) 1 = -26 := by
    rw [cycleAltSimplePoly_one]
    norm_num
  exact ⟨hcard1, hne2, hc1⟩

end PermNonVacuity

end Papers.arxiv_2306_11500
