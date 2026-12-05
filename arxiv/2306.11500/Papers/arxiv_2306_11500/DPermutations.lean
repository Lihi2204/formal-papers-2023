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

/-!
# Continued Fractions for D-Permutations at `λ = -1` (Section 5 of `arXiv:2306.11500`)

This module formalizes all propositions and corollaries of Section 5 of Deb and Sokal
(`arXiv:2306.11500`), together with concrete non-vacuity checks:

1. **Master T-fraction for D-permutations at `λ = -1`** (`dpermMasterTFraction_neg_one`).
2. **`p, q` T-fraction for D-permutations at `λ = -1`** (`dpermPQPoly`,
   `dpermPQTFraction_neg_one`).
3. **Simple T-fraction for D-permutations at `λ = -1`** (`dpermSimplePoly`,
   `dpermSimpleTFraction_neg_one`).
4. **Conjectured `(x, y)` J-fraction for D-permutations at `λ = -1`** (`dpermRecPoly`,
   `dpermRecJFraction_neg_one`).
5. **Non-vacuity witnesses**: symbolic verification at `n = 0, 1` and concrete integer evaluation at
   `n = 2` on `dpermFinset`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open PaperLib
open Combinatorics
open Equiv
open Equiv.Perm
open scoped PowerSeries

/-! ### Helper identities for D-permutation product factorizations -/

section Helpers

private lemma dperm_prod_mul_three_split {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f g h : ι → A) :
    (∏ i ∈ s, f i * g i * h i) = (∏ i ∈ s, f i) * (∏ i ∈ s, g i) * (∏ i ∈ s, h i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

private lemma dperm_prod_ite_zero_filter_card {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f : ι → ℕ) (x u : A) :
    (∏ i ∈ s, if f i = 0 then x else u) =
      x ^ (s.filter fun i ↦ f i = 0).card * u ^ (s.filter fun i ↦ f i ≠ 0).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

private lemma dperm_prod_neg_mul_pow {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (f : ι → ℕ) (g : ι → A) :
    (∏ i ∈ s, -((-1 : A) ^ f i * g i)) =
      (-1 : A) ^ s.card * (-1 : A) ^ (∑ i ∈ s, f i) * ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, Finset.sum_cons, ih]
    rw [pow_succ', pow_add]
    ring

private lemma dperm_prod_neg_eq {ι : Type*} {A : Type*} [CommRing A]
    (s : Finset ι) (g : ι → A) :
    (∏ i ∈ s, -g i) = (-1 : A) ^ s.card * ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ', ih]
    ring

private lemma evenfixSet_card_add_oddfixSet_card {n : ℕ} (σ : Perm (Fin (2 * n))) :
    (evenfixSet σ).card + (oddfixSet σ).card = σ.fixedPointCount := by
  rw [evenfixSet_def, oddfixSet_def, fixedPointCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (Nat.even_or_odd i).elim (fun he ↦ Or.inr ⟨h, he⟩) (fun ho ↦ Or.inl ⟨h, ho⟩)⟩
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact (Nat.not_even_iff_odd.mpr h1.2) h2.2

end Helpers

/-! ### Section 5.1: Master T-fraction for D-permutations at `λ = -1` -/

section MasterTFractionNegOne

/-- **Proposition `thm.Tfrac.first.master` (Section 5.1)**:
ordinary generating series for `dpermMasterPoly a b c d e f (-1)` as a formal T-fraction in
`A⟦X⟧`. -/
theorem dpermMasterTFraction_neg_one {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) :
    PowerSeries.mk (fun n ↦ dpermMasterPoly a b c d e f (-1) n) =
      PowerSeries.tFraction
        (fun m ↦
          if Even m then
            -((∑ ℓ ∈ Finset.range (m / 2 + 1), (-1 : A) ^ ℓ * a ℓ (m / 2 - ℓ)) *
              (∑ ℓ ∈ Finset.range (m / 2 + 1), (-1 : A) ^ ℓ * b ℓ (m / 2 - ℓ)))
          else
            (-e (m / 2 + 1) +
                ∑ ℓ ∈ Finset.range (m / 2 + 1), (-1 : A) ^ ℓ * c ℓ (m / 2 - ℓ)) *
              (-f (m / 2 + 1) +
                ∑ ℓ ∈ Finset.range (m / 2 + 1), (-1 : A) ^ ℓ * d ℓ (m / 2 - ℓ)))
        (fun k ↦ if k = 0 then e 0 * f 0 else 0) := by
  let a' : ℕ → ℕ → A := fun ℓ ℓ' ↦ -((-1 : A) ^ ℓ * a ℓ ℓ')
  let b' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * b ℓ ℓ'
  let c' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * c ℓ ℓ'
  let d' : ℕ → ℕ → A := fun ℓ ℓ' ↦ (-1 : A) ^ ℓ * d ℓ ℓ'
  let e' : ℕ → A := fun ℓ ↦ -e ℓ
  let f' : ℕ → A := fun ℓ ↦ -f ℓ
  have hpoly : ∀ n : ℕ,
      dpermMasterPoly a b c d e f (-1) n = dpermMasterPoly a' b' c' d' e' f' 1 n := by
    intro n
    rw [dpermMasterPoly_def, dpermMasterPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, one_mul, a', b', c', d', e', f']
    rw [dperm_prod_neg_mul_pow, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, dperm_prod_neg_eq, dperm_prod_neg_eq,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rw [← ucrosscvalCount_def, ← lcrosscpeakCount_def, ← lcrosscdfallCount_def,
      ← ucrosscdriseCount_def, ← cycleValleyCount_def,
      neg_one_pow_totalCycleCount_split σ]
    have huc : ucrosscvalCount σ + ucrosscdriseCount σ = σ.upperCrossings :=
      ucrosscvalCount_add_ucrosscdriseCount σ
    have hlc : lcrosscpeakCount σ + lcrosscdfallCount σ = σ.lowerCrossings :=
      lcrosscpeakCount_add_lcrosscdfallCount σ
    have hfix : (evenfixSet σ).card + (oddfixSet σ).card = σ.fixedPointCount :=
      evenfixSet_card_add_oddfixSet_card σ
    rw [← huc, ← hlc, ← hfix, pow_add, pow_add, pow_add]
    ring
  have hseries :
      PowerSeries.mk (fun n ↦ dpermMasterPoly a b c d e f (-1) n) =
        PowerSeries.mk (fun n ↦ dpermMasterPoly a' b' c' d' e' f' 1 n) := by
    ext n
    simp [hpoly n]
  rw [hseries, dpermMasterTFraction_one a' b' c' d' e' f']
  refine congrArg₂ PowerSeries.tFraction ?_ ?_
  · ext m
    rw [dpermMasterTAlpha_def]
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, a', b', Finset.sum_neg_distrib]
      ring
    · simp only [hm, ↓reduceIte, c', d', e', f']
  · ext k
    split_ifs <;> simp [e', f']

end MasterTFractionNegOne

/-! ### Section 5.2: `(p, q)` T-fraction for D-permutations at `λ = -1` -/

section PQTFraction

/-- Polynomial `P_n(..., λ)` enumerating `dpermFinset n` by the parity-refined 12-way
record-and-cycle classification, refined crossings and nestings, parity-refined fixed-point
pseudo-nestings, and total cycle count. -/
def dpermPQPoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A)
    (pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam : A) (n : ℕ) : A :=
  ∑ σ ∈ dpermFinset n,
    x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
      y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
      u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
      v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
      we ^ evennrfixCount σ * wo ^ oddnrfixCount σ *
      ze ^ evenrarCount σ * zo ^ oddrarCount σ *
      pm1 ^ lcrosscpeakCount σ * pm2 ^ lcrosscdfallCount σ *
      pp1 ^ ucrosscvalCount σ * pp2 ^ ucrosscdriseCount σ *
      qm1 ^ lnestcpeakCount σ * qm2 ^ lnestcdfallCount σ *
      qp1 ^ unestcvalCount σ * qp2 ^ unestcdriseCount σ *
      se ^ epsnestCount σ * so ^ opsnestCount σ *
      lam ^ σ.totalCycleCount

theorem dpermPQPoly_def {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A)
    (pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam : A) (n : ℕ) :
    dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
        pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam n =
      ∑ σ ∈ dpermFinset n,
        x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
          y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
          u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
          v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
          we ^ evennrfixCount σ * wo ^ oddnrfixCount σ *
          ze ^ evenrarCount σ * zo ^ oddrarCount σ *
          pm1 ^ lcrosscpeakCount σ * pm2 ^ lcrosscdfallCount σ *
          pp1 ^ ucrosscvalCount σ * pp2 ^ ucrosscdriseCount σ *
          qm1 ^ lnestcpeakCount σ * qm2 ^ lnestcdfallCount σ *
          qp1 ^ unestcvalCount σ * qp2 ^ unestcdriseCount σ *
          se ^ epsnestCount σ * so ^ opsnestCount σ *
          lam ^ σ.totalCycleCount := rfl

@[simp] theorem dpermPQPoly_zero {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A)
    (pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam : A) :
    dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
      pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam 0 = 1 := by
  have hd : dpermFinset 0 = {1} := by
    ext σ
    simp only [mem_dpermFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext i; exact absurd i.isLt (by omega),
      fun h ↦ by subst h; intro i; exact absurd i.isLt (by omega)⟩
  have hemp : ∀ t : Finset (Fin 0), t = ∅ := fun t ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  rw [dpermPQPoly_def, hd, Finset.sum_singleton]
  simp [eareccpeakCount_def, eareccdfallCount_def, ereccvalCount_def, ereccdriseCount_def,
    nrcpeakCount_def, nrcdfallCount_def, nrcvalCount_def, nrcdriseCount_def,
    evennrfixCount_def, oddnrfixCount_def, evenrarCount_def, oddrarCount_def,
    lcrosscpeakCount_def, lcrosscdfallCount_def, ucrosscvalCount_def, ucrosscdriseCount_def,
    lnestcpeakCount_def, lnestcdfallCount_def, unestcvalCount_def, unestcdriseCount_def,
    epsnestCount_def, opsnestCount_def, totalCycleCount_one, hemp]

theorem dpermPQPoly_eq_master {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A)
    (pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam : A) (n : ℕ) :
    dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
        pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so lam n =
      dpermMasterPoly
        (fun ℓ ℓ' ↦ pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then y₁ else v₁))
        (fun ℓ ℓ' ↦ pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then x₁ else u₁))
        (fun ℓ ℓ' ↦ pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then x₂ else u₂))
        (fun ℓ ℓ' ↦ pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then y₂ else v₂))
        (fun k ↦ if k = 0 then ze else se ^ k * we)
        (fun k ↦ if k = 0 then zo else so ^ k * wo) lam n := by
  rw [dpermPQPoly_def, dpermMasterPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcval :
      (∏ i ∈ σ.cycleValleySet,
          pp1 ^ σ.upperCrossingsAt i * qp1 ^ σ.upperNestingsAt i *
            (if σ.upperNestingsAt i = 0 then y₁ else v₁)) =
        pp1 ^ ucrosscvalCount σ * qp1 ^ unestcvalCount σ *
          y₁ ^ ereccvalCount σ * v₁ ^ nrcvalCount σ := by
    rw [dperm_prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← ucrosscvalCount_def, ← unestcvalCount_def,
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
    rw [dperm_prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← lcrosscpeakCount_def, ← lnestcpeakCount_def,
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
    rw [dperm_prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← lcrosscdfallCount_def, ← lnestcdfallCount_def,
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
    rw [dperm_prod_mul_three_split, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← ucrosscdriseCount_def, ← unestcdriseCount_def,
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
  have hefix :
      (∏ i ∈ evenfixSet σ,
          if σ.pseudoNestingsAt i = 0 then ze else se ^ σ.pseudoNestingsAt i * we) =
        ze ^ evenrarCount σ * we ^ evennrfixCount σ * se ^ epsnestCount σ := by
    have hcongr :
        (∏ i ∈ evenfixSet σ,
            if σ.pseudoNestingsAt i = 0 then ze else se ^ σ.pseudoNestingsAt i * we) =
          ∏ i ∈ evenfixSet σ,
            se ^ σ.pseudoNestingsAt i * (if σ.pseudoNestingsAt i = 0 then ze else we) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with h0
      · simp [h0]
      · rfl
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← epsnestCount_def, evenrarCount_def, evennrfixCount_def]
    have h1 : (evenfixSet σ).filter (fun i ↦ σ.pseudoNestingsAt i = 0) =
        (rarSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_evenfixSet_iff, mem_rarSet_iff]
      tauto
    have h2 : (evenfixSet σ).filter (fun i ↦ σ.pseudoNestingsAt i ≠ 0) =
        (nrfixSet σ).filter fun i : Fin (2 * n) ↦ Odd (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_evenfixSet_iff, mem_nrfixSet_iff]
      tauto
    rw [h1, h2]
    ring
  have hofix :
      (∏ i ∈ oddfixSet σ,
          if σ.pseudoNestingsAt i = 0 then zo else so ^ σ.pseudoNestingsAt i * wo) =
        zo ^ oddrarCount σ * wo ^ oddnrfixCount σ * so ^ opsnestCount σ := by
    have hcongr :
        (∏ i ∈ oddfixSet σ,
            if σ.pseudoNestingsAt i = 0 then zo else so ^ σ.pseudoNestingsAt i * wo) =
          ∏ i ∈ oddfixSet σ,
            so ^ σ.pseudoNestingsAt i * (if σ.pseudoNestingsAt i = 0 then zo else wo) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with h0
      · simp [h0]
      · rfl
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      dperm_prod_ite_zero_filter_card, ← opsnestCount_def, oddrarCount_def, oddnrfixCount_def]
    have h1 : (oddfixSet σ).filter (fun i ↦ σ.pseudoNestingsAt i = 0) =
        (rarSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_oddfixSet_iff, mem_rarSet_iff]
      tauto
    have h2 : (oddfixSet σ).filter (fun i ↦ σ.pseudoNestingsAt i ≠ 0) =
        (nrfixSet σ).filter fun i : Fin (2 * n) ↦ Even (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, mem_oddfixSet_iff, mem_nrfixSet_iff]
      tauto
    rw [h1, h2]
    ring
  rw [hcval, hcpeak, hcdfall, hcdrise, hefix, hofix]
  ring

/-- **Proposition `thm.Tfrac.first.pq.Dperm` (Section 5.2)**:
`(p, q)` T-fraction for D-permutations at `λ = -1`. -/
theorem dpermPQTFraction_neg_one {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A)
    (pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so : A) :
    PowerSeries.mk
        (fun n ↦ dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
          pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so (-1) n) =
      PowerSeries.tFraction
        (fun m ↦
          let k := m / 2
          if Even m then
            -(((-pm1) ^ k * x₁ + qm1 * pqInt (-pm1) qm1 k * u₁) *
              ((-pp1) ^ k * y₁ + qp1 * pqInt (-pp1) qp1 k * v₁))
          else
            ((-pm2) ^ k * x₂ + qm2 * pqInt (-pm2) qm2 k * u₂ - se ^ (k + 1) * we) *
              ((-pp2) ^ k * y₂ + qp2 * pqInt (-pp2) qp2 k * v₂ - so ^ (k + 1) * wo))
        (fun k ↦ if k = 0 then ze * zo else 0) := by
  have hspec :
      PowerSeries.mk
          (fun n ↦ dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
            pm1 pm2 pp1 pp2 qm1 qm2 qp1 qp2 se so (-1) n) =
        PowerSeries.mk
          (fun n ↦ dpermMasterPoly
            (fun ℓ ℓ' ↦ pp1 ^ ℓ * qp1 ^ ℓ' * (if ℓ' = 0 then y₁ else v₁))
            (fun ℓ ℓ' ↦ pm1 ^ ℓ * qm1 ^ ℓ' * (if ℓ' = 0 then x₁ else u₁))
            (fun ℓ ℓ' ↦ pm2 ^ ℓ * qm2 ^ ℓ' * (if ℓ' = 0 then x₂ else u₂))
            (fun ℓ ℓ' ↦ pp2 ^ ℓ * qp2 ^ ℓ' * (if ℓ' = 0 then y₂ else v₂))
            (fun k ↦ if k = 0 then ze else se ^ k * we)
            (fun k ↦ if k = 0 then zo else so ^ k * wo) (-1) n) := by
    ext n
    simp [dpermPQPoly_eq_master]
  rw [hspec, dpermMasterTFraction_neg_one]
  refine congrArg₂ PowerSeries.tFraction ?_ ?_
  · ext m
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte]
      rw [sum_range_succ_alt_pq pp1 qp1 y₁ v₁ (m / 2),
        sum_range_succ_alt_pq pm1 qm1 x₁ u₁ (m / 2)]
      ring
    · simp only [hm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [sum_range_succ_alt_pq pm2 qm2 x₂ u₂ (m / 2),
        sum_range_succ_alt_pq pp2 qp2 y₂ v₂ (m / 2)]
      ring
  · ext k
    by_cases hk : k = 0 <;> simp [hk]

end PQTFraction

/-! ### Section 5.3: Simple T-fraction and conjectured `(x, y)` J-fraction for D-permutations -/

section SimpleTFractionAndCorollary

/-- Simple polynomial `P_n(x₁, x₂, y₁, y₂, u₁, u₂, v₁, v₂, w_e, w_o, z_e, z_o, λ)` enumerating
D-permutations `dpermFinset n` without crossing/nesting or pseudo-nesting weights. -/
def dpermSimplePoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam : A) (n : ℕ) : A :=
  ∑ σ ∈ dpermFinset n,
    x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
      y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
      u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
      v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
      we ^ evennrfixCount σ * wo ^ oddnrfixCount σ *
      ze ^ evenrarCount σ * zo ^ oddrarCount σ *
      lam ^ σ.totalCycleCount

theorem dpermSimplePoly_def {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam : A) (n : ℕ) :
    dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam n =
      ∑ σ ∈ dpermFinset n,
        x₁ ^ eareccpeakCount σ * x₂ ^ eareccdfallCount σ *
          y₁ ^ ereccvalCount σ * y₂ ^ ereccdriseCount σ *
          u₁ ^ nrcpeakCount σ * u₂ ^ nrcdfallCount σ *
          v₁ ^ nrcvalCount σ * v₂ ^ nrcdriseCount σ *
          we ^ evennrfixCount σ * wo ^ oddnrfixCount σ *
          ze ^ evenrarCount σ * zo ^ oddrarCount σ *
          lam ^ σ.totalCycleCount := rfl

@[simp] theorem dpermSimplePoly_zero {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam : A) :
    dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam 0 = 1 := by
  have h : dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam 0 =
      dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo 1 1 1 1 1 1 1 1 1 1 lam 0 := by
    simp [dpermSimplePoly_def, dpermPQPoly_def]
  rw [h, dpermPQPoly_zero]

theorem dpermSimplePoly_eq_dpermPQPoly {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam : A) (n : ℕ) :
    dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo lam n =
      dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo 1 1 1 1 1 1 1 1 1 1 lam n := by
  simp [dpermSimplePoly_def, dpermPQPoly_def]

/-- **Proposition `thm.Tfrac.first.Dperm` (Section 5.3)**:
simple T-fraction for D-permutations at `λ = -1`. -/
theorem dpermSimpleTFraction_neg_one {A : Type*} [CommRing A]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo : A) :
    PowerSeries.mk
        (fun n ↦ dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo (-1) n) =
      PowerSeries.tFraction
        (fun m ↦
          let k := m / 2
          if Even m then
            if Even (k + 1) then -((x₁ - u₁) * (y₁ - v₁)) else -(x₁ * y₁)
          else
            if Even (k + 1) then (x₂ - u₂ + we) * (y₂ - v₂ + wo) else (x₂ - we) * (y₂ - wo))
        (fun k ↦ if k = 0 then ze * zo else 0) := by
  have hspec :
      PowerSeries.mk
          (fun n ↦ dpermSimplePoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo (-1) n) =
        PowerSeries.mk
          (fun n ↦ dpermPQPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ we wo ze zo
            1 1 1 1 1 1 1 1 1 1 (-1) n) := by
    ext n
    simp [dpermSimplePoly_eq_dpermPQPoly]
  rw [hspec, dpermPQTFraction_neg_one]
  refine congrArg₂ PowerSeries.tFraction ?_ rfl
  ext m
  dsimp only
  rw [pqInt_neg_one_one]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]
    by_cases hk : Even (m / 2)
    · have hk1 : ¬ Even (m / 2 + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp [hk, hk1, hk.neg_one_pow]
    · have hk1 : Even (m / 2 + 1) := (Nat.not_even_iff_odd.mp hk).add_one
      have hko : Odd (m / 2) := Nat.not_even_iff_odd.mp hk
      simp [hk, hk1, hko.neg_one_pow]
      ring
  · simp only [hm, ↓reduceIte]
    by_cases hk : Even (m / 2)
    · have hk1 : ¬ Even (m / 2 + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp [hk, hk1, hk.neg_one_pow]
    · have hk1 : Even (m / 2 + 1) := (Nat.not_even_iff_odd.mp hk).add_one
      have hko : Odd (m / 2) := Nat.not_even_iff_odd.mp hk
      simp [hk, hk1, hko.neg_one_pow]
      ring

/-- Polynomial `P_n(x, y, λ) = ∑_{σ ∈ 𝔇_{2n}} x^{arec(σ)} y^{erec(σ)} λ^{cyc(σ)}`. -/
def dpermRecPoly {A : Type*} [CommRing A] (x y lam : A) (n : ℕ) : A :=
  ∑ σ ∈ dpermFinset n,
    x ^ σ.rightToLeftMinima.card * y ^ σ.exclusiveRecords.card * lam ^ σ.totalCycleCount

theorem dpermRecPoly_def {A : Type*} [CommRing A] (x y lam : A) (n : ℕ) :
    dpermRecPoly x y lam n =
      ∑ σ ∈ dpermFinset n,
        x ^ σ.rightToLeftMinima.card * y ^ σ.exclusiveRecords.card * lam ^ σ.totalCycleCount :=
  rfl

@[simp] theorem dpermRecPoly_zero {A : Type*} [CommRing A] (x y lam : A) :
    dpermRecPoly x y lam 0 = 1 := by
  have hd : dpermFinset 0 = {1} := by
    ext σ
    simp only [mem_dpermFinset_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext i; exact absurd i.isLt (by omega),
      fun h ↦ by subst h; intro i; exact absurd i.isLt (by omega)⟩
  have hemp : ∀ t : Finset (Fin 0), t = ∅ := fun t ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  rw [dpermRecPoly_def, hd, Finset.sum_singleton]
  simp [totalCycleCount_one, hemp]

theorem dpermRecPoly_eq_dpermSimplePoly {A : Type*} [CommRing A] (x y lam : A) (n : ℕ) :
    dpermRecPoly x y lam n = dpermSimplePoly x x y y 1 1 1 1 1 1 x x lam n := by
  rw [dpermRecPoly_def, dpermSimplePoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [erecCount_eq_ereccval_add_ereccdrise σ, arecCount_eq_earec_add_rar σ,
    ← evenrarCount_add_oddrarCount σ]
  simp only [one_pow, mul_one]
  rw [pow_add, pow_add, pow_add, pow_add]
  ring

/-- **Corollary `cor.Dperm` (Section 5.3)**:
J-fraction for `P_n(x, y, -1)` proved via even contraction of `dpermSimpleTFraction_neg_one`. -/
theorem dpermRecJFraction_neg_one {A : Type*} [CommRing A] (x y : A) :
    PowerSeries.mk (fun n ↦ dpermRecPoly x y (-1) n) =
      PowerSeries.jFraction
        (fun n ↦ if n = 0 then x * (x - y) else 0)
        (fun _ ↦ -(x * y * (x - 1) * (y - 1))) := by
  have hspec :
      PowerSeries.mk (fun n ↦ dpermRecPoly x y (-1) n) =
        PowerSeries.mk (fun n ↦ dpermSimplePoly x x y y 1 1 1 1 1 1 x x (-1) n) := by
    ext n
    simp [dpermRecPoly_eq_dpermSimplePoly]
  let α : ℕ → A := fun m ↦
    let k := m / 2
    if Even m then
      if Even (k + 1) then -((x - 1) * (y - 1)) else -(x * y)
    else
      if Even (k + 1) then (x - 1 + 1) * (y - 1 + 1) else (x - 1) * (y - 1)
  let δ : ℕ → A := fun k ↦ if k = 0 then x * x else 0
  have hodd : ∀ k, δ (2 * k + 1) = 0 := fun k ↦ by
    simp [δ]
  rw [hspec, dpermSimpleTFraction_neg_one]
  change PowerSeries.tFraction α δ = _
  rw [PowerSeries.tFraction_eq_jFraction_of_odd_zero hodd]
  refine congrArg₂ PowerSeries.jFraction ?_ ?_
  · ext k
    cases k with
    | zero =>
      have he0 : Even 0 := ⟨0, rfl⟩
      have ho1 : ¬ Even 1 := by decide
      simp only [α, δ, Nat.zero_div, Nat.zero_add, he0, ho1, ↓reduceIte]
      ring
    | succ k' =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have h2k2 : ¬ Even (2 * k' + 1) := by simp
      have hdiv1 : (2 * k' + 1) / 2 = k' := by omega
      have h2k2' : Even (2 * k' + 2) := ⟨k' + 1, by omega⟩
      have hdiv2 : (2 * k' + 2) / 2 = k' + 1 := by omega
      have hδ2 : δ (2 * (k' + 1)) = 0 := by simp [δ]
      simp only [hδ2, zero_add]
      by_cases hk : Even k'
      · have hk1 : ¬ Even (k' + 1) := Nat.not_even_iff_odd.mpr hk.add_one
        have hk2 : Even (k' + 1 + 1) := (Nat.not_even_iff_odd.mp hk1).add_one
        simp only [α, h2k2, hdiv1, hk1, h2k2', hdiv2, hk2, ↓reduceIte]
        ring
      · have hk1 : Even (k' + 1) := (Nat.not_even_iff_odd.mp hk).add_one
        have hk2 : ¬ Even (k' + 1 + 1) := Nat.not_even_iff_odd.mpr hk1.add_one
        simp only [α, h2k2, hdiv1, hk1, h2k2', hdiv2, hk2, ↓reduceIte]
        ring
  · ext k
    have hev : Even (2 * k) := ⟨k, by ring⟩
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hod : ¬ Even (2 * k + 1) := by simp
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    by_cases hk : Even (k + 1)
    · simp only [α, hev, hdiv1, hk, hod, hdiv2, ↓reduceIte]
      ring
    · simp only [α, hev, hdiv1, hk, hod, hdiv2, ↓reduceIte]
      ring

end SimpleTFractionAndCorollary

/-! ### Non-vacuity and concrete coefficient witnesses -/

section NonVacuityWitnesses

/-- Degree-1 specialization of `dpermRecPoly x y (-1)`: `P_1(x, y, -1) = x * (x - y)` over any
commutative ring `A`. -/
theorem dpermRecPoly_one {A : Type*} [CommRing A] (x y : A) :
    dpermRecPoly x y (-1) 1 = x * (x - y) := by
  let F : A⟦X⟧ := PowerSeries.mk (fun n ↦ dpermRecPoly x y (-1) n)
  let g : A⟦X⟧ :=
    PowerSeries.jFraction (fun _ ↦ (0 : A)) (fun _ ↦ -(x * y * (x - 1) * (y - 1)))
  have hshift := congrArg
    (fun p : A⟦X⟧ ↦ p * (1 - PowerSeries.C (x * (x - y)) * PowerSeries.X -
      PowerSeries.C (-(x * y * (x - 1) * (y - 1))) * PowerSeries.X ^ 2 * g))
    (dpermRecJFraction_neg_one x y)
  have hj := PowerSeries.jFraction_mul_one_sub
    (fun n : ℕ ↦ if n = 0 then x * (x - y) else 0)
    (fun _ : ℕ ↦ -(x * y * (x - 1) * (y - 1)))
  have htail_g :
      (fun k ↦ (if k + 1 = 0 then x * (x - y) else (0 : A))) = (fun _ ↦ (0 : A)) :=
    funext fun k ↦ by simp
  simp only [↓reduceIte, htail_g] at hj
  change PowerSeries.jFraction (fun n ↦ if n = 0 then x * (x - y) else 0)
      (fun _ ↦ -(x * y * (x - 1) * (y - 1))) *
    (1 - PowerSeries.C (x * (x - y)) * PowerSeries.X -
      PowerSeries.C (-(x * y * (x - 1) * (y - 1))) * PowerSeries.X ^ 2 * g) = 1 at hj
  rw [hj] at hshift
  have hrec :
      F = 1 + PowerSeries.C (x * (x - y)) * PowerSeries.X * F +
        PowerSeries.C (-(x * y * (x - 1) * (y - 1))) * PowerSeries.X ^ 2 * (g * F) := by
    change F * _ = 1 at hshift
    linear_combination hshift
  have h0 : PowerSeries.coeff 0 F = 1 := by
    simp [F, dpermRecPoly_zero]
  have h1 := congrArg (PowerSeries.coeff 1) hrec
  rw [map_add, map_add, PowerSeries.coeff_one, mul_assoc (PowerSeries.C (x * (x - y))),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, mul_assoc (PowerSeries.C _),
    PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow'] at h1
  simpa [F, h0] using h1

/-- Non-vacuity witness on `Fin 2` and `Fin 4`: `dpermFinset 1` has `2` elements,
`dpermFinset 2` is nonempty, and at `(x, y) = (2, 3)` `dpermRecPoly` gives `1`, `-2`, `-8` for
`n = 0, 1, 2`. -/
theorem dpermRecJFraction_nonvacuity_witness :
    (dpermFinset 1).card = 2 ∧
      (dpermFinset 2).Nonempty ∧
      dpermRecPoly (2 : ℤ) 3 (-1) 0 = 1 ∧
      dpermRecPoly (2 : ℤ) 3 (-1) 1 = -2 ∧
      dpermRecPoly (2 : ℤ) 3 (-1) 2 = -8 := by
  have hcard1 : (dpermFinset 1).card = 2 := by
    have hall : dpermFinset 1 = Finset.univ := by
      ext σ
      simp only [mem_dpermFinset_iff, Finset.mem_univ, iff_true]
      intro i
      fin_cases i
      · exact ⟨fun _ ↦ Fin.zero_le _,
          fun ho ↦ absurd (by decide : Even 0) (Nat.not_even_iff_odd.mpr ho)⟩
      · exact ⟨fun he ↦ absurd he (by decide), fun _ ↦ Fin.le_last _⟩
    rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have hne2 : (dpermFinset 2).Nonempty :=
    ⟨1, (mem_dpermFinset_iff 1).mpr fun i ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
  have hc0 : dpermRecPoly (2 : ℤ) 3 (-1) 0 = 1 := dpermRecPoly_zero 2 3 (-1)
  have hc1 : dpermRecPoly (2 : ℤ) 3 (-1) 1 = -2 := by
    rw [dpermRecPoly_one]
    norm_num
  have hc2 : dpermRecPoly (2 : ℤ) 3 (-1) 2 = -8 := by
    let β : ℤ := -((2 : ℤ) * 3 * (2 - 1) * (3 - 1))
    let g : ℤ⟦X⟧ := PowerSeries.jFraction (fun _ ↦ (0 : ℤ)) (fun _ ↦ β)
    let F : ℤ⟦X⟧ := PowerSeries.mk (fun n ↦ dpermRecPoly (2 : ℤ) 3 (-1) n)
    have hg0 : PowerSeries.coeff 0 g = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_jFraction]
    have hshift := congrArg
      (fun p : ℤ⟦X⟧ ↦ p * (1 - PowerSeries.C ((2 : ℤ) * (2 - 3)) * PowerSeries.X -
        PowerSeries.C β * PowerSeries.X ^ 2 * g))
      (dpermRecJFraction_neg_one (2 : ℤ) 3)
    have hj := PowerSeries.jFraction_mul_one_sub
      (fun n : ℕ ↦ if n = 0 then (2 : ℤ) * (2 - 3) else 0)
      (fun _ : ℕ ↦ β)
    have htail_g :
        (fun k ↦ (if k + 1 = 0 then (2 : ℤ) * (2 - 3) else (0 : ℤ))) = (fun _ ↦ (0 : ℤ)) :=
      funext fun k ↦ by simp
    simp only [↓reduceIte, htail_g] at hj
    change PowerSeries.jFraction (fun n ↦ if n = 0 then (2 : ℤ) * (2 - 3) else 0) (fun _ ↦ β) *
      (1 - PowerSeries.C ((2 : ℤ) * (2 - 3)) * PowerSeries.X -
        PowerSeries.C β * PowerSeries.X ^ 2 * g) = 1 at hj
    rw [hj] at hshift
    have hrec :
        F = 1 + PowerSeries.C ((2 : ℤ) * (2 - 3)) * PowerSeries.X * F +
          PowerSeries.C β * PowerSeries.X ^ 2 * (g * F) := by
      change F * _ = 1 at hshift
      linear_combination hshift
    have h0 : PowerSeries.coeff 0 F = 1 := by simp [F, hc0]
    have h1 : PowerSeries.coeff 1 F = -2 := by simp [F, hc1]
    have h2 := congrArg (PowerSeries.coeff 2) hrec
    rw [map_add, map_add, PowerSeries.coeff_one, mul_assoc (PowerSeries.C _),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, mul_assoc (PowerSeries.C _),
      PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow'] at h2
    have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    simp only [Nat.reduceEqDiff, ↓reduceIte, le_refl, Nat.sub_self, PowerSeries.coeff_mul,
      hanti0, Finset.sum_singleton] at h2
    simpa [F, β, h0, h1, hg0] using h2
  exact ⟨hcard1, hne2, hc0, hc1, hc2⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_11500
