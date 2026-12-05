module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Mayer, Michael J. Moorman, Gabriel
   B. Quijano, Matthew C. Williams, "Counting Rotational Sets for Laminations of the Unit Disk
   from First Principles", arXiv:2309.11660, https://arxiv.org/abs/2309.11660v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2309_11660.PreimagePlacement

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Data.Nat.Choose.Sum

/-!
# Rotational Sets Containing a Given Orbit and Maximal Count (`arXiv:2309.11660`)

Formalizes the algorithmic identification of all rotational sets containing a prescribed rotational
periodic orbit `O` and the exact closed-form count of maximal rotational sets containing `O` from
Mayer–Moorman–Quijano–Williams, *Counting Rotational Sets for Laminations of the Unit Disk from
First Principles* (`arXiv:2309.11660`).

## Main declarations

- `exists_eq_rotationalOrbitSlice_of_subset`, `eq_period_and_mod_of_isRotationalOrbit_subset`,
  `isRotationalSet_of_isRotationalOrbit_subset`: any rotational set containing a rotational orbit
  `O` shares its reduced rotation number `p / q`, realizes `O` as a unique orbit slice, and has
  `1 ≤ k ≤ d - 1` orbits.
- `containingRotationalSetsAt`, `containingRotationalSets`, `orbitPlacements`,
  `orbitPlacementsEquiv`: complete finite and placement-level algorithmic enumeration of all
  rotational sets containing `O`.
- `IsMaximalRotationalSetContaining`, `exists_rotationalSet_ssupset_of_lt`,
  `isMaximalRotationalSetContaining_iff_mem_rotationalSets`: every rotational set with
  `k < d - 1` orbits strictly extends to `k + 1` orbits, so maximal rotational sets containing `O`
  are precisely those with `k = d - 1` orbits (`maximalRotationalSetsContaining`).
- `orbitDigit`, `orbitAdjDigit`, `orbitDigitGap`, `orbitWrappedWeight`,
  `card_maximalRotationalSetsContaining_eq_multinomial`,
  `card_maximalRotationalSetsContaining_eq_factorial_div`: closed-form multinomial and factorial
  formulas for `(maximalRotationalSetsContaining d p q O).card` in terms of `d`, `p / q`, and the
  base-`d` digits of `O` under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v1`):
  - Section 3.2 (Theorem 25, *Identifying Maximal Rotational Sets that contain a given orbit*):
    `containingRotationalSets`, `mem_containingRotationalSets_iff`, `orbitPlacements`,
    `orbitPlacementsEquiv`, `IsMaximalRotationalSetContaining`,
    `isMaximalRotationalSetContaining_iff_mem_rotationalSets`, `maximalRotationalSetsContaining`,
    `card_maximalRotationalSetsContaining_eq_multinomial`,
    `card_maximalRotationalSetsContaining_eq_factorial_div`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Function Set

section OrbitSliceCompatibility

/-- Distinct orbit-slice indices below `k` yield distinct orbit slices in any rotational set. -/
theorem eq_of_rotationalOrbitSlice_eq {d p q k m₁ m₂ : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hm₂ : m₂ < k)
    (heq : rotationalOrbitSlice P q k m₁ = rotationalOrbitSlice P q k m₂) : m₁ = m₂ := by
  by_contra hne
  have hdisj := pairwiseDisjoint_rotationalOrbitSlice P q k trivial trivial hne
  dsimp only [Function.onFun] at hdisj
  rw [heq, disjoint_self, Finset.bot_eq_empty, ← Finset.card_eq_zero,
    card_rotationalOrbitSlice hm₂ hP.card_eq] at hdisj
  exact hP.period_pos.ne' hdisj

/-- Every orbit slice `rotationalOrbitSlice P q k m` is a subset of `P`. -/
theorem rotationalOrbitSlice_subset (P : Finset UnitAddCircle) (q k m : ℕ) :
    rotationalOrbitSlice P q k m ⊆ P := fun x hx ↦ by
  obtain ⟨j, _, _, rfl⟩ := (mem_rotationalOrbitSlice_iff P q k m x).mp hx
  exact spatialPoint_mem P j

/-- Spatial ordering of `rotationalOrbitSlice P q k m` picks out indices `i * k + m` of `P`. -/
theorem spatialPoint_rotationalOrbitSlice {P : Finset UnitAddCircle} {q k m : ℕ}
    (hm : m < k) (hcard : P.card = q * k)
    (i : Fin (rotationalOrbitSlice P q k m).card) :
    spatialPoint (rotationalOrbitSlice P q k m) i =
      spatialPoint P ⟨i.1 * k + m, by
        have hi : i.1 < q := lt_of_lt_of_eq i.isLt (card_rotationalOrbitSlice hm hcard)
        rw [hcard]; nlinarith⟩ := by
  have hcard_O := card_rotationalOrbitSlice hm hcard
  let O := rotationalOrbitSlice P q k m
  let f : Fin O.card → UnitAddCircle := fun a ↦
    spatialPoint P ⟨a.1 * k + m, by
      have ha : a.1 < q := lt_of_lt_of_eq a.isLt hcard_O; rw [hcard]; nlinarith⟩
  have hf_mono : StrictMono (fun a ↦ UnitAddCircle.coord (f a)) := fun a b hab ↦ by
    dsimp only [f]; rw [coord_spatialPoint_lt_iff, Fin.lt_def]
    nlinarith [show a.1 < b.1 from hab]
  have hf_range : Set.range f = (O : Set UnitAddCircle) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, O, mem_rotationalOrbitSlice_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨j, hj_lt, hj_mod, hj_eq⟩ ↦ ?_⟩
    · have ha_q : a.1 < q := lt_of_lt_of_eq a.isLt hcard_O
      exact ⟨⟨a.1 * k + m, by rw [hcard]; nlinarith⟩, by nlinarith,
        by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm], ha⟩
    · refine ⟨⟨j.1 / k, hcard_O.symm ▸ Nat.div_lt_of_lt_mul (mul_comm q k ▸ hj_lt)⟩, ?_⟩
      rw [← hj_eq]; exact congrArg (spatialPoint P) (Fin.ext (by
        dsimp only [f]; rw [← hj_mod, mul_comm (j.1 / k) k, Nat.div_add_mod]))
  exact (congrFun (eq_spatialPoint_of_strictMono_range hf_mono hf_range) i).symm

/-- If a rotational orbit `O` is contained in a rotational set `P`, then `O` equals one of the `k`
orbit slices of `P`. -/
theorem exists_eq_rotationalOrbitSlice_of_subset {d p q p' q' k : ℕ}
    {O P : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O)
    (hP : IsRotationalSet d p' q' k P) (hsub : O ⊆ P) :
    ∃ m < k, O = rotationalOrbitSlice P q' k m := by
  obtain ⟨_, _, _, hper, _, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  obtain ⟨x, hxO⟩ := hper.nonempty
  have hxP : x ∈ (Finset.range k).biUnion (rotationalOrbitSlice P q' k) := by
    rw [biUnion_rotationalOrbitSlice hP.card_eq]; exact hsub hxO
  obtain ⟨m, hm_mem, hxm⟩ := Finset.mem_biUnion.mp hxP
  have hm : m < k := Finset.mem_range.mp hm_mem
  obtain ⟨_, _, _, hper_m, _, _⟩ :=
    (isRotationalOrbit_iff d p' q' _).mp (isRotationalOrbit_rotationalOrbitSlice hP hm)
  exact ⟨m, hm, Finset.coe_inj.mp ((((isPeriodicOrbit_iff (circleMulMap d) O).mp hper).2 x
    hxO).trans (((isPeriodicOrbit_iff (circleMulMap d) _).mp hper_m).2 x hxm).symm)⟩

/-- Any rotational set `P` containing a rotational orbit `O` of rotation number `p / q` has period
`q' = q`, numerator `p' % q = p % q`, and `1 ≤ k ≤ d - 1` orbits. -/
theorem eq_period_and_mod_of_isRotationalOrbit_subset {d p q p' q' k : ℕ}
    {O P : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O)
    (hP : IsRotationalSet d p' q' k P) (hsub : O ⊆ P) :
    q' = q ∧ p' % q = p % q ∧ 1 ≤ k ∧ k ≤ d - 1 := by
  obtain ⟨m, hm, hOm⟩ := exists_eq_rotationalOrbitSlice_of_subset hO hP hsub
  obtain ⟨_, hq, _, _, hcardO, hshiftO⟩ := (isRotationalOrbit_iff d p q O).mp hO
  have hqq : q' = q := by rw [← card_rotationalOrbitSlice hm hP.card_eq, ← hOm, hcardO]
  subst q'
  obtain ⟨_, _, _, _, _, hshiftO'⟩ :=
    (isRotationalOrbit_iff d p' q O).mp (hOm ▸ isRotationalOrbit_rotationalOrbitSlice hP hm)
  have h0_pos : 0 < O.card := hcardO ▸ hq
  have hval := congrArg Fin.val ((spatialPoint_eq_iff O _ _).mp
    ((hshiftO' ⟨0, h0_pos⟩).symm.trans (hshiftO ⟨0, h0_pos⟩)))
  simp only [Nat.zero_add, hcardO] at hval
  exact ⟨rfl, hval, hP.orbits_pos, hP.orbits_le_pred_degree⟩

/-- Any rotational set `P` containing a rotational orbit `O` of rotation number `p / q` is itself
a rotational set for `(d, p, q, k)`. -/
theorem isRotationalSet_of_isRotationalOrbit_subset {d p q p' q' k : ℕ}
    {O P : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O)
    (hP : IsRotationalSet d p' q' k P) (hsub : O ⊆ P) :
    IsRotationalSet d p q k P := by
  obtain ⟨hq', hmod, _, _⟩ := eq_period_and_mod_of_isRotationalOrbit_subset hO hP hsub
  subst q'; exact isRotationalSet_mod_iff.mp (hmod ▸ isRotationalSet_mod_iff.mpr hP)

end OrbitSliceCompatibility

section AlgorithmicEnumeration

private lemma spatialPoint_congr {A B : Finset UnitAddCircle} (h : A = B) (i : ℕ)
    (hiA : i < A.card) (hiB : i < B.card) :
    spatialPoint A ⟨i, hiA⟩ = spatialPoint B ⟨i, hiB⟩ := by subst h; rfl

private lemma sum_ite_count_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (M : Multiset α) (P : α → Prop) [DecidablePred P] :
    (∑ g : α, if P g then Multiset.count g M else 0) = (M.filter P).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hstep : ∀ g : α, (if P g then Multiset.count g (a ::ₘ t) else 0) =
        (if g = a then if P a then 1 else 0 else 0) +
          if P g then Multiset.count g t else 0 := fun g ↦ by
      rw [Multiset.count_cons]
      by_cases hga : g = a <;> [ (subst hga; split_ifs <;> omega); simp [hga] ]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ih, Multiset.filter_cons]
    split_ifs <;> simp [Nat.add_comm]

/-- `cumDigit` counts elements of `s` in gaps `≤ j.1`, plus `1` when `principalGapIndex ≤ j.1`. -/
theorem cumDigit_eq_card_filter (p q k : ℕ) {n : ℕ} (s : Sym (Fin (q * k + 1)) n)
    (j : Fin (q * k)) :
    cumDigit p q k s j =
      ((s : Multiset (Fin (q * k + 1))).filter (fun g ↦ g.1 ≤ j.1)).card +
        if principalGapIndex p q k ≤ j.1 then 1 else 0 := by
  rw [cumDigit_def]
  have hsplit : ∀ g : Fin (q * k + 1),
      (if g.1 ≤ j.1 then gapMultiplicity p q k s g else 0) =
        (if g.1 ≤ j.1 then Multiset.count g (s : Multiset (Fin (q * k + 1))) else 0) +
          if g.1 = principalGapIndex p q k then (if g.1 ≤ j.1 then 1 else 0) else 0 :=
    fun g ↦ by rw [gapMultiplicity_def]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [sum_ite_count_eq_card_filter]; congr 1
  let g₀ : Fin (q * k + 1) := ⟨principalGapIndex p q k, by
    rw [principalGapIndex_def]; have := Nat.mul_le_mul_right k (Nat.sub_le q (p % q)); omega⟩
  rw [Finset.sum_eq_single g₀]
  · simp [g₀]
  · intro g _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq) hne
  · intro hnot; exact (hnot (Finset.mem_univ g₀)).elim

/-- Cumulative preimage digits of `rotationalSetToPlacement` recover the spatial base-`d` digits of
`P ∈ rotationalSets d p q k`. -/
theorem cumDigit_rotationalSetToPlacement_eq {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : P ∈ rotationalSets d p q k) (j : Fin (q * k)) :
    cumDigit p q k (rotationalSetToPlacement d p q k P) j =
      baseDigit d (spatialPoint P
        ⟨j.1, lt_of_lt_of_eq j.isLt ((mem_rotationalSets_iff d p q k P).mp hP).card_eq.symm⟩) := by
  have hP' := (mem_rotationalSets_iff d p q k P).mp hP
  have hs := rotationalSetToPlacement_mem_validPlacements hP
  have heq := placementToRotationalSet_rotationalSetToPlacement hP
  have hQ_card := congrArg Finset.card heq
  rw [← spatialPoint_congr heq j.1 (hQ_card.symm ▸ lt_of_lt_of_eq j.isLt hP'.card_eq.symm)
      (lt_of_lt_of_eq j.isLt hP'.card_eq.symm),
    spatialPoint_placementToRotationalSet hP'.one_lt_degree hP'.period_pos hP'.orbits_pos
      hP'.coprime hs,
    baseDigit_placementPoint hP'.one_lt_degree hP'.period_pos hP'.orbits_pos hP'.coprime]

/-- Base-`d` digit of the `i`-th spatially ordered point of `O` (`0` for `O.card ≤ i`). -/
noncomputable def orbitDigit (d : ℕ) (O : Finset UnitAddCircle) (i : ℕ) : ℕ :=
  if h : i < O.card then baseDigit d (spatialPoint O ⟨i, h⟩) else 0

/-- Definitional unfolding of `orbitDigit`. -/
lemma orbitDigit_def (d : ℕ) (O : Finset UnitAddCircle) (i : ℕ) :
    orbitDigit d O i = if h : i < O.card then baseDigit d (spatialPoint O ⟨i, h⟩) else 0 := by rfl

/-- `orbitDigit` within `i < O.card`. -/
@[simp, grind =] lemma orbitDigit_of_lt (d : ℕ) (O : Finset UnitAddCircle) {i : ℕ}
    (hi : i < O.card) : orbitDigit d O i = baseDigit d (spatialPoint O ⟨i, hi⟩) := by
  simp [orbitDigit_def, hi]

/-- `orbitDigit` outside `i < O.card`. -/
@[simp, grind =] lemma orbitDigit_of_ge (d : ℕ) (O : Finset UnitAddCircle) {i : ℕ}
    (hi : O.card ≤ i) : orbitDigit d O i = 0 := by simp [orbitDigit_def, not_lt.mpr hi]

/-- Finite collection of `k`-orbit rotational sets for `(d, p, q)` containing `O`. -/
noncomputable def containingRotationalSetsAt (d p q k : ℕ) (O : Finset UnitAddCircle) :
    Finset (Finset UnitAddCircle) :=
  @Finset.filter _ (fun P ↦ O ⊆ P) (Classical.decPred _) (rotationalSets d p q k)

/-- Definitional unfolding of `containingRotationalSetsAt`. -/
lemma containingRotationalSetsAt_def (d p q k : ℕ) (O : Finset UnitAddCircle) :
    containingRotationalSetsAt d p q k O =
      @Finset.filter _ (fun P ↦ O ⊆ P) (Classical.decPred _) (rotationalSets d p q k) := by rfl

/-- Membership characterization for `containingRotationalSetsAt`. -/
@[simp, grind =] theorem mem_containingRotationalSetsAt_iff (d p q k : ℕ)
    (O P : Finset UnitAddCircle) :
    P ∈ containingRotationalSetsAt d p q k O ↔ P ∈ rotationalSets d p q k ∧ O ⊆ P := by
  rw [containingRotationalSetsAt_def]
  exact @Finset.mem_filter _ (fun Q ↦ O ⊆ Q) (Classical.decPred _) (rotationalSets d p q k) P

/-- Finite collection of all rotational sets of degree `d` and rotation number `p / q` containing
`O`, across all valid orbit counts `1 ≤ k ≤ d - 1`. -/
noncomputable def containingRotationalSets (d p q : ℕ) (O : Finset UnitAddCircle) :
    Finset (Finset UnitAddCircle) :=
  @Finset.biUnion _ _ (Classical.decEq _) (Finset.Icc 1 (d - 1))
    fun k ↦ containingRotationalSetsAt d p q k O

/-- Definitional unfolding of `containingRotationalSets`. -/
lemma containingRotationalSets_def (d p q : ℕ) (O : Finset UnitAddCircle) :
    containingRotationalSets d p q O =
      @Finset.biUnion _ _ (Classical.decEq _) (Finset.Icc 1 (d - 1))
        fun k ↦ containingRotationalSetsAt d p q k O := by rfl

/-- Completeness of `containingRotationalSets`: for a rotational orbit `O` of rotation number
`p / q`, `containingRotationalSets d p q O` exhausts every rotational set of degree `d` (of any
rotation number and any orbit count) that contains `O`. -/
theorem mem_containingRotationalSets_iff {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (P : Finset UnitAddCircle) :
    P ∈ containingRotationalSets d p q O ↔
      ∃ p' q' k, IsRotationalSet d p' q' k P ∧ O ⊆ P := by
  classical
  rw [containingRotationalSets_def]
  convert Finset.mem_biUnion.trans ?_ using 2
  exact ⟨fun ⟨k, _, hP⟩ ↦ ⟨p, q, k, (mem_rotationalSets_iff d p q k P).mp
      ((mem_containingRotationalSetsAt_iff d p q k O P).mp hP).1,
      ((mem_containingRotationalSetsAt_iff d p q k O P).mp hP).2⟩,
    fun ⟨_, _, k, hP, hsub⟩ ↦
      let ⟨_, _, hk1, hkd⟩ := eq_period_and_mod_of_isRotationalOrbit_subset hO hP hsub
      ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkd⟩, (mem_containingRotationalSetsAt_iff d p q k O P).mpr
        ⟨(mem_rotationalSets_iff d p q k P).mpr
          (isRotationalSet_of_isRotationalOrbit_subset hO hP hsub), hsub⟩⟩⟩

/-- Cardinality of `containingRotationalSets` decomposes across orbit counts `1 ≤ k ≤ d - 1`. -/
theorem card_containingRotationalSets (d p q : ℕ) (O : Finset UnitAddCircle) :
    (containingRotationalSets d p q O).card =
      ∑ k ∈ Finset.Icc 1 (d - 1), (containingRotationalSetsAt d p q k O).card := by
  classical
  rw [containingRotationalSets_def]
  convert Finset.card_biUnion (s := Finset.Icc 1 (d - 1))
    (t := fun k ↦ containingRotationalSetsAt d p q k O) (fun k₁ _ k₂ _ hne ↦ ?_)
  refine Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ hne ?_
  have h₁ := (mem_rotationalSets_iff d p q k₁ P).mp
    ((mem_containingRotationalSetsAt_iff d p q k₁ O P).mp hP₁).1
  have h₂ := (mem_rotationalSets_iff d p q k₂ P).mp
    ((mem_containingRotationalSetsAt_iff d p q k₂ O P).mp hP₂).1
  exact Nat.mul_left_cancel h₁.period_pos (h₁.card_eq.symm.trans h₂.card_eq)

/-- Algorithmic preimage-placement enumeration of rotational sets with `k` orbits containing `O`:
pairs `(m, s)` of a slice index `m : Fin k` and a valid placement `s ∈ validPlacements d q k` whose
cumulative digits along slice `m` match `orbitDigit d O`. -/
noncomputable def orbitPlacements (d p q k : ℕ) (O : Finset UnitAddCircle) :
    Finset (Fin k × Sym (Fin (q * k + 1)) (d - 2)) :=
  Finset.univ.filter fun ms ↦
    ms.2 ∈ validPlacements d q k ∧
      ∀ i : Fin q,
        cumDigit p q k ms.2 ⟨i.1 * k + ms.1.1, by nlinarith [i.isLt, ms.1.isLt]⟩ =
          orbitDigit d O i.1

/-- Definitional unfolding of `orbitPlacements`. -/
lemma orbitPlacements_def (d p q k : ℕ) (O : Finset UnitAddCircle) :
    orbitPlacements d p q k O =
      Finset.univ.filter fun ms ↦
        ms.2 ∈ validPlacements d q k ∧
          ∀ i : Fin q,
            cumDigit p q k ms.2 ⟨i.1 * k + ms.1.1, by nlinarith [i.isLt, ms.1.isLt]⟩ =
              orbitDigit d O i.1 := by rfl

/-- Membership characterization for `orbitPlacements`. -/
@[simp, grind =] theorem mem_orbitPlacements_iff {d p q k : ℕ} {O : Finset UnitAddCircle}
    (ms : Fin k × Sym (Fin (q * k + 1)) (d - 2)) :
    ms ∈ orbitPlacements d p q k O ↔
      ms.2 ∈ validPlacements d q k ∧
        ∀ i : Fin q,
          cumDigit p q k ms.2 ⟨i.1 * k + ms.1.1, by nlinarith [i.isLt, ms.1.isLt]⟩ =
            orbitDigit d O i.1 := by simp [orbitPlacements_def]

private lemma rotationalOrbitSlice_placementToRotationalSet_eq {d p q k : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O)
    {ms : Fin k × Sym (Fin (q * k + 1)) (d - 2)} (hms : ms ∈ orbitPlacements d p q k O) :
    rotationalOrbitSlice (placementToRotationalSet d p q k ms.2) q k ms.1.1 = O := by
  obtain ⟨hs, hdig⟩ := (mem_orbitPlacements_iff ms).mp hms
  obtain ⟨hd, hq, hcop, _, hcardO, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  have hk : 0 < k := Fin.pos ms.1
  have hP := (mem_rotationalSets_iff d p q k _).mp
    (placementToRotationalSet_mem_rotationalSets hd hq hk hcop hs)
  refine eq_of_isRotationalOrbit_of_baseDigit_eq
    (isRotationalOrbit_rotationalOrbitSlice hP ms.1.isLt) hO fun i ↦ ?_
  have hc := card_rotationalOrbitSlice ms.1.isLt hP.card_eq
  rw [spatialPoint_rotationalOrbitSlice ms.1.isLt hP.card_eq ⟨i.1, hc.symm ▸ i.isLt⟩,
    spatialPoint_placementToRotationalSet hd hq hk hcop hs,
    baseDigit_placementPoint hd hq hk hcop, ← orbitDigit_of_lt d O (by omega)]
  exact hdig i

/-- A `k`-orbit rotational set `P` contains `O` if and only if `P` is reconstructed from some
`(m, s) ∈ orbitPlacements d p q k O`. -/
theorem mem_containingRotationalSetsAt_iff_orbitPlacements {d p q k : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O) (P : Finset UnitAddCircle) :
    P ∈ containingRotationalSetsAt d p q k O ↔
      ∃ ms ∈ orbitPlacements d p q k O, placementToRotationalSet d p q k ms.2 = P := by
  obtain ⟨hd, hq, hcop, _, hcardO, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  rw [mem_containingRotationalSetsAt_iff]
  constructor
  · rintro ⟨hP_mem, hsub⟩
    have hP := (mem_rotationalSets_iff d p q k P).mp hP_mem
    obtain ⟨m, hm, hOm⟩ := exists_eq_rotationalOrbitSlice_of_subset hO hP hsub
    refine ⟨(⟨m, hm⟩, rotationalSetToPlacement d p q k P), (mem_orbitPlacements_iff _).mpr
      ⟨rotationalSetToPlacement_mem_validPlacements hP_mem, fun i ↦ ?_⟩,
      placementToRotationalSet_rotationalSetToPlacement hP_mem⟩
    have hiO : i.1 < O.card := hcardO ▸ i.isLt
    have hc := card_rotationalOrbitSlice hm hP.card_eq
    rw [cumDigit_rotationalSetToPlacement_eq hP_mem, orbitDigit_of_lt d O hiO,
      ← spatialPoint_congr hOm.symm i.1 (hc.symm ▸ i.isLt) hiO,
      spatialPoint_rotationalOrbitSlice hm hP.card_eq ⟨i.1, hc.symm ▸ i.isLt⟩]
  · rintro ⟨ms, hms, rfl⟩
    obtain ⟨hs, _⟩ := (mem_orbitPlacements_iff ms).mp hms
    refine ⟨placementToRotationalSet_mem_rotationalSets hd hq (Fin.pos ms.1) hcop hs, ?_⟩
    rw [← rotationalOrbitSlice_placementToRotationalSet_eq hO hms]
    exact rotationalOrbitSlice_subset _ q k ms.1.1

/-- Explicit bijection between `orbitPlacements d p q k O` and
`containingRotationalSetsAt d p q k O`. -/
noncomputable def orbitPlacementsEquiv {d p q k : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    orbitPlacements d p q k O ≃ containingRotationalSetsAt d p q k O :=
  Equiv.ofBijective
    (fun ms ↦ ⟨placementToRotationalSet d p q k ms.1.2,
      (mem_containingRotationalSetsAt_iff_orbitPlacements hO _).mpr ⟨ms.1, ms.2, rfl⟩⟩)
    ⟨fun ms₁ ms₂ heq ↦ by
      have hP_eq : placementToRotationalSet d p q k ms₁.1.2 =
          placementToRotationalSet d p q k ms₂.1.2 := congrArg Subtype.val heq
      obtain ⟨hd, hq, hcop, _, _, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
      have hk : 0 < k := Fin.pos ms₁.1.1
      have hs₁ := ((mem_orbitPlacements_iff ms₁.1).mp ms₁.2).1
      have hs₂ := ((mem_orbitPlacements_iff ms₂.1).mp ms₂.2).1
      have hs_eq : ms₁.1.2 = ms₂.1.2 := by
        rw [← rotationalSetToPlacement_placementToRotationalSet hd hq hk hcop hs₁,
          ← rotationalSetToPlacement_placementToRotationalSet hd hq hk hcop hs₂, hP_eq]
      have hP₁ := (mem_rotationalSets_iff d p q k _).mp
        (placementToRotationalSet_mem_rotationalSets hd hq hk hcop hs₁)
      have ho₁ := rotationalOrbitSlice_placementToRotationalSet_eq hO ms₁.2
      have ho₂ := rotationalOrbitSlice_placementToRotationalSet_eq hO ms₂.2
      rw [← hP_eq] at ho₂
      exact Subtype.ext (Prod.ext
        (Fin.ext (eq_of_rotationalOrbitSlice_eq hP₁ ms₂.1.1.isLt (ho₁.trans ho₂.symm))) hs_eq),
    fun ⟨P, hP⟩ ↦ by
      obtain ⟨ms, hms, heq⟩ := (mem_containingRotationalSetsAt_iff_orbitPlacements hO P).mp hP
      exact ⟨⟨ms, hms⟩, Subtype.ext heq⟩⟩

/-- Cardinality of `k`-orbit rotational sets containing `O` equals
`(orbitPlacements d p q k O).card`. -/
theorem card_containingRotationalSetsAt_eq_card_orbitPlacements {d p q k : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O) :
    (containingRotationalSetsAt d p q k O).card = (orbitPlacements d p q k O).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (orbitPlacementsEquiv hO)).symm

end AlgorithmicEnumeration

section MaximalCharacterization

/-- A rotational set `P` of degree `d` is maximal among rotational sets containing `O` if `P` is a
rotational set containing `O` and no strictly larger rotational set of degree `d` contains `P`. -/
def IsMaximalRotationalSetContaining (d : ℕ) (O P : Finset UnitAddCircle) : Prop :=
  (∃ p' q' k, IsRotationalSet d p' q' k P) ∧ O ⊆ P ∧
    ∀ P', (∃ p' q' k', IsRotationalSet d p' q' k' P') → O ⊆ P' → P ⊆ P' → P' = P

/-- Definitional unfolding of `IsMaximalRotationalSetContaining`. -/
lemma isMaximalRotationalSetContaining_def (d : ℕ) (O P : Finset UnitAddCircle) :
    IsMaximalRotationalSetContaining d O P =
      ((∃ p' q' k, IsRotationalSet d p' q' k P) ∧ O ⊆ P ∧
        ∀ P', (∃ p' q' k', IsRotationalSet d p' q' k' P') → O ⊆ P' → P ⊆ P' → P' = P) := by rfl

/-- Characterization of `IsMaximalRotationalSetContaining`. -/
@[simp, grind =] lemma isMaximalRotationalSetContaining_iff (d : ℕ) (O P : Finset UnitAddCircle) :
    IsMaximalRotationalSetContaining d O P ↔
      (∃ p' q' k, IsRotationalSet d p' q' k P) ∧ O ⊆ P ∧
        ∀ P', (∃ p' q' k', IsRotationalSet d p' q' k' P') → O ⊆ P' → P ⊆ P' → P' = P := by rfl

private def slotShift (rStar m : ℕ) : ℕ := if m < rStar then m else m + 1

private def PreservesSlotOrder (q k rStar : ℕ) (g : Fin (q * k + 1))
    (g' : Fin (q * (k + 1) + 1)) : Prop :=
  ∀ (i : Fin q) (m : Fin k), g'.1 ≤ i.1 * (k + 1) + slotShift rStar m.1 ↔ g.1 ≤ i.1 * k + m.1

private lemma mul_le_mul_add_iff {c i N u : ℕ} (hu : u < N) : c * N ≤ i * N + u ↔ c ≤ i := by
  refine ⟨fun hle ↦ ?_, fun hci ↦ le_trans (Nat.mul_le_mul_right N hci) (Nat.le_add_right _ u)⟩
  by_contra hnot
  have hmul := Nat.mul_le_mul_right N (show i + 1 ≤ c by omega)
  rw [Nat.add_mul, one_mul] at hmul; omega

private lemma mul_add_le_mul_add_iff {c i N r u : ℕ} (hr : r < N) (hu : u < N) :
    c * N + r ≤ i * N + u ↔ c < i ∨ (c = i ∧ r ≤ u) := by
  constructor
  · intro hle
    rcases lt_trichotomy c i with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · have hmul := Nat.mul_le_mul_right N (show i + 1 ≤ c by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega
  · rintro (hlt | ⟨rfl, hru⟩)
    · have hmul := Nat.mul_le_mul_right N (show c + 1 ≤ i by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega
    · omega

private def embedGapDefault (q k rStar : ℕ) (hk : 0 < k) (g : Fin (q * k + 1)) :
    Fin (q * (k + 1) + 1) :=
  if hg : g.1 < q * k then
    ⟨(g.1 / k) * (k + 1) + (if g.1 % k ≤ rStar then g.1 % k else g.1 % k + 1), by
      have hc : g.1 / k < q := Nat.div_lt_of_lt_mul (mul_comm q k ▸ hg)
      have hr : g.1 % k < k := Nat.mod_lt g.1 hk
      split_ifs <;> nlinarith⟩
  else ⟨q * (k + 1), Nat.lt_succ_self _⟩

private lemma embedGapDefault_val_of_lt {q k rStar : ℕ} (hk : 0 < k) {g : Fin (q * k + 1)}
    (hg : g.1 < q * k) : (embedGapDefault q k rStar hk g).1 =
      (g.1 / k) * (k + 1) + if g.1 % k ≤ rStar then g.1 % k else g.1 % k + 1 := by
  simp [embedGapDefault, hg]

private lemma embedGapDefault_val_of_not_lt {q k rStar : ℕ} (hk : 0 < k) {g : Fin (q * k + 1)}
    (hg : ¬ g.1 < q * k) : (embedGapDefault q k rStar hk g).1 = q * (k + 1) := by
  simp [embedGapDefault, hg]

private lemma preservesSlotOrder_embedGapDefault {q k rStar : ℕ} (hk : 0 < k)
    (g : Fin (q * k + 1)) : PreservesSlotOrder q k rStar g (embedGapDefault q k rStar hk g) := by
  intro i m
  have hm_shift : slotShift rStar m.1 < k + 1 := by
    dsimp only [slotShift]; have := m.isLt; split_ifs <;> omega
  by_cases hg : g.1 < q * k
  · rw [embedGapDefault_val_of_lt hk hg]
    have hr : g.1 % k < k := Nat.mod_lt g.1 hk
    have hr' : (if g.1 % k ≤ rStar then g.1 % k else g.1 % k + 1) < k + 1 := by split_ifs <;> omega
    have hd : (g.1 / k) * k + g.1 % k = g.1 := by rw [mul_comm, Nat.div_add_mod]
    rw [show (g.1 ≤ i.1 * k + m.1) ↔ ((g.1 / k) * k + g.1 % k ≤ i.1 * k + m.1) by rw [hd],
      mul_add_le_mul_add_iff hr' hm_shift, mul_add_le_mul_add_iff hr m.isLt]
    have hrem : ((if g.1 % k ≤ rStar then g.1 % k else g.1 % k + 1) ≤ slotShift rStar m.1) ↔
        g.1 % k ≤ m.1 := by dsimp only [slotShift]; have := m.isLt; split_ifs <;> omega
    rw [hrem]
  · rw [embedGapDefault_val_of_not_lt hk hg]
    have hg_eq : g.1 = q * k := by have := g.isLt; omega
    exact iff_of_false (by nlinarith [i.isLt]) (by rw [hg_eq]; nlinarith [i.isLt, m.isLt])

private lemma card_filter_cons {α : Type*} (P : α → Prop) [DecidablePred P] (a : α)
    (m : Multiset α) : ((a ::ₘ m).filter P).card = (if P a then 1 else 0) + (m.filter P).card := by
  rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P <;> [simp [hp, h.mp hp]; simp [hp, mt h.mpr hp]]

private lemma exists_ssupset_of_preservesSlotOrder {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (rStar : ℕ)
    {gStar : Fin (q * k + 1)} {t : Multiset (Fin (q * k + 1))}
    (hdecomp : (rotationalSetToPlacement d p q k P : Multiset (Fin (q * k + 1))) = gStar ::ₘ t)
    {gStar' : Fin (q * (k + 1) + 1)} (hpres : PreservesSlotOrder q k rStar gStar gStar')
    (hres : ∀ r : Fin (k + 1), r.1 ≠ 0 →
      ∃ g' ∈ gStar' ::ₘ t.map (embedGapDefault q k rStar hP.orbits_pos),
        g'.1 % (k + 1) = r.1) : ∃ P' ∈ rotationalSets d p q (k + 1), P ⊂ P' := by
  have hd := hP.one_lt_degree; have hq := hP.period_pos
  have hk := hP.orbits_pos; have hcop := hP.coprime
  have hP_mem : P ∈ rotationalSets d p q k := (mem_rotationalSets_iff d p q k P).mpr hP
  let M' : Multiset (Fin (q * (k + 1) + 1)) := gStar' ::ₘ t.map (embedGapDefault q k rStar hk)
  have hM'_card : M'.card = d - 2 := by
    dsimp only [M']; rw [Multiset.card_cons, Multiset.card_map]
    have hsc := Sym.card_coe (s := rotationalSetToPlacement d p q k P)
    rw [hdecomp, Multiset.card_cons] at hsc; exact hsc
  let s' : Sym (Fin (q * (k + 1) + 1)) (d - 2) := ⟨M', hM'_card⟩
  have hs' : s' ∈ validPlacements d q (k + 1) := (mem_validPlacements_iff s').mpr hres
  let P' := placementToRotationalSet d p q (k + 1) s'
  have hP'_mem := placementToRotationalSet_mem_rotationalSets hd hq (Nat.succ_pos k) hcop hs'
  have hP' := (mem_rotationalSets_iff d p q (k + 1) P').mp hP'_mem
  have hmap_filt : ∀ (u : Multiset (Fin (q * k + 1))) (i : Fin q) (m : Fin k),
      ((u.map (embedGapDefault q k rStar hk)).filter
        (fun g' ↦ g'.1 ≤ i.1 * (k + 1) + slotShift rStar m.1)).card =
      (u.filter (fun g ↦ g.1 ≤ i.1 * k + m.1)).card := fun u i m ↦ by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, card_filter_cons, card_filter_cons, ih,
        ite_one_zero_congr (preservesSlotOrder_embedGapDefault hk a i m)]
  have hsub : P ⊆ P' := by
    rw [← biUnion_rotationalOrbitSlice hP.card_eq]
    refine Finset.biUnion_subset.mpr fun m hm_mem ↦ ?_
    have hm : m < k := Finset.mem_range.mp hm_mem
    let m' := slotShift rStar m
    have hm' : m' < k + 1 := by dsimp only [m', slotShift]; split_ifs <;> omega
    have hslice_eq : rotationalOrbitSlice P q k m = rotationalOrbitSlice P' q (k + 1) m' := by
      refine eq_of_isRotationalOrbit_of_baseDigit_eq
        (isRotationalOrbit_rotationalOrbitSlice hP hm)
        (isRotationalOrbit_rotationalOrbitSlice hP' hm') fun i ↦ ?_
      have hc₁ := card_rotationalOrbitSlice hm hP.card_eq
      have hc₂ := card_rotationalOrbitSlice hm' hP'.card_eq
      rw [spatialPoint_rotationalOrbitSlice hm hP.card_eq ⟨i.1, hc₁.symm ▸ i.isLt⟩,
        spatialPoint_rotationalOrbitSlice hm' hP'.card_eq ⟨i.1, hc₂.symm ▸ i.isLt⟩,
        ← cumDigit_rotationalSetToPlacement_eq hP_mem ⟨i.1 * k + m, by nlinarith [i.isLt]⟩,
        spatialPoint_placementToRotationalSet hd hq (Nat.succ_pos k) hcop hs',
        baseDigit_placementPoint hd hq (Nat.succ_pos k) hcop,
        cumDigit_eq_card_filter, cumDigit_eq_card_filter]
      have hcard_eq : ((s' : Multiset (Fin (q * (k + 1) + 1))).filter
            (fun g' ↦ g'.1 ≤ i.1 * (k + 1) + m')).card =
          ((rotationalSetToPlacement d p q k P : Multiset (Fin (q * k + 1))).filter
            (fun g ↦ g.1 ≤ i.1 * k + m)).card := by
        change (M'.filter _).card = _; rw [hdecomp]; dsimp only [M', m']
        rw [card_filter_cons, card_filter_cons, hmap_filt t i ⟨m, hm⟩,
          ite_one_zero_congr (hpres i ⟨m, hm⟩)]
      have hprin_eq : (principalGapIndex p q k ≤ i.1 * k + m) ↔
          (principalGapIndex p q (k + 1) ≤ i.1 * (k + 1) + m') := by
        rw [principalGapIndex_def, principalGapIndex_def, mul_le_mul_add_iff hm,
          mul_le_mul_add_iff hm']
      rw [hcard_eq, ite_one_zero_congr hprin_eq]
    rw [hslice_eq]; exact rotationalOrbitSlice_subset P' q (k + 1) m'
  refine ⟨P', hP'_mem, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩⟩
  have hcards := congrArg Finset.card heq
  rw [hP.card_eq, hP'.card_eq] at hcards; nlinarith

/-- Every rotational set `P` with `k < d - 1` orbits strictly extends to a rotational set
`P' ∈ rotationalSets d p q (k + 1)` with `P ⊂ P'`. -/
theorem exists_rotationalSet_ssupset_of_lt {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hk_lt : k < d - 1) :
    ∃ P' ∈ rotationalSets d p q (k + 1), P ⊂ P' := by
  have hq := hP.period_pos; have hk := hP.orbits_pos
  have hP_mem : P ∈ rotationalSets d p q k := (mem_rotationalSets_iff d p q k P).mpr hP
  let s := rotationalSetToPlacement d p q k P
  let sM : Multiset (Fin (q * k + 1)) := (s : Multiset (Fin (q * k + 1)))
  have hs := rotationalSetToPlacement_mem_validPlacements hP_mem
  have lift_res : ∀ (rStar : ℕ) {gStar : Fin (q * k + 1)} {t : Multiset (Fin (q * k + 1))},
      sM = gStar ::ₘ t → ∀ (r₀ : Fin k), r₀.1 ≠ 0 → gStar.1 % k ≠ r₀.1 →
      ∀ {u : Fin (k + 1)}, (if r₀.1 ≤ rStar then r₀.1 else r₀.1 + 1) = u.1 →
      ∃ g ∈ t, (embedGapDefault q k rStar hk g).1 % (k + 1) = u.1 :=
    fun rStar {gStar t} hdecomp r₀ hr₀ hne {u} hu_eq ↦ by
      obtain ⟨g, hgs, hgr⟩ := (mem_validPlacements_iff s).mp hs r₀ hr₀
      have hgs' : g ∈ sM := hgs; rw [hdecomp, Multiset.mem_cons] at hgs'
      rcases hgs' with rfl | hgt
      · exact absurd hgr hne
      · have hg_lt : g.1 < q * k := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ g.isLt) with heq | hlt
          · rw [heq, Nat.mul_mod_left] at hgr; exact absurd hgr.symm hr₀
          · exact hlt
        refine ⟨g, hgt, ?_⟩
        rw [embedGapDefault_val_of_lt hk hg_lt, hgr, hu_eq, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt u.isLt]
  by_cases hcase1 : ∃ g ∈ sM, g.1 < q * k ∧ g.1 % k = 0
  · obtain ⟨g₀, hg₀_mem, hg₀_lt, hg₀_mod⟩ := hcase1
    obtain ⟨t, hdecomp⟩ := Multiset.exists_cons_of_mem hg₀_mem
    have hc₀ : g₀.1 / k < q := Nat.div_lt_of_lt_mul (mul_comm q k ▸ hg₀_lt)
    let g₀' : Fin (q * (k + 1) + 1) := ⟨(g₀.1 / k) * (k + 1) + 1, by nlinarith⟩
    have hpres : PreservesSlotOrder q k 0 g₀ g₀' := fun i m ↦ by
      have hd : (g₀.1 / k) * k + 0 = g₀.1 := by
        have := Nat.div_add_mod g₀.1 k; rw [hg₀_mod, add_zero, mul_comm] at this; omega
      change (g₀.1 / k) * (k + 1) + 1 ≤ i.1 * (k + 1) + (m.1 + 1) ↔ g₀.1 ≤ i.1 * k + m.1
      rw [show (g₀.1 ≤ i.1 * k + m.1) ↔ ((g₀.1 / k) * k + 0 ≤ i.1 * k + m.1) by rw [hd],
        mul_add_le_mul_add_iff (Nat.succ_lt_succ hk) (Nat.succ_lt_succ m.isLt),
        mul_add_le_mul_add_iff hk m.isLt]; simp
    refine exists_ssupset_of_preservesSlotOrder hP 0 hdecomp hpres fun u hu ↦ ?_
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hu)) with hu1 | hu_gt
    · exact ⟨g₀', Multiset.mem_cons_self _ _, by
        dsimp only [g₀']
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.succ_lt_succ hk), ← hu1]⟩
    · obtain ⟨g, hgt, hmod⟩ := lift_res 0 hdecomp ⟨u.1 - 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega) (u := u) (by dsimp only; rw [ite_eq_right_iff.mpr (by omega)]; omega)
      exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hgt), hmod⟩
  · let g_last : Fin (q * k + 1) := ⟨q * k, Nat.lt_succ_self _⟩
    by_cases hcase2 : g_last ∈ sM
    · obtain ⟨t, hdecomp⟩ := Multiset.exists_cons_of_mem hcase2
      let g_last' : Fin (q * (k + 1) + 1) := ⟨(q - 1) * (k + 1) + k, by
        have := Nat.sub_add_cancel hq; nlinarith⟩
      have hpres : PreservesSlotOrder q k k g_last g_last' := fun i m ↦ by
        rw [show slotShift k m.1 = m.1 from ite_eq_left_iff.mpr fun h ↦ absurd m.isLt h]
        have h1 : ¬ (g_last'.1 ≤ i.1 * (k + 1) + m.1) := by
          dsimp only [g_last']
          have hmul := Nat.mul_le_mul_right (k + 1) (show i.1 ≤ q - 1 by have := i.isLt; omega)
          have := m.isLt; omega
        exact iff_of_false h1 (by dsimp only [g_last]; nlinarith [i.isLt, m.isLt])
      refine exists_ssupset_of_preservesSlotOrder hP k hdecomp hpres fun u hu ↦ ?_
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ u.isLt) with huk | hu_lt
      · exact ⟨g_last', Multiset.mem_cons_self _ _, by
          dsimp only [g_last']
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self k), huk]⟩
      · obtain ⟨g, hgt, hmod⟩ := lift_res k hdecomp ⟨u.1, hu_lt⟩ hu
          (by dsimp only [g_last]; rw [Nat.mul_mod_left]; exact hu.symm)
          (u := u) (by dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hu_lt.le h)
        exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hgt), hmod⟩
    · have hall_intra : ∀ g ∈ sM, g.1 < q * k ∧ g.1 % k ≠ 0 := fun g hg ↦ by
        push Not at hcase1
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ g.isLt) with heq | hlt
        · exact absurd ((Fin.ext heq : g = g_last) ▸ hg) hcase2
        · exact ⟨hlt, hcase1 g hg hlt⟩
      let remM : Multiset ℕ := sM.map (fun g ↦ g.1 % k)
      have hrem_sub : remM.toFinset ⊆ Finset.Ico 1 k := fun r hr ↦ by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hr)
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (hall_intra g hg).2, Nat.mod_lt g.1 hk⟩
      have hsum_rem : ∑ r ∈ Finset.Ico 1 k, Multiset.count r remM = d - 2 := by
        calc ∑ r ∈ Finset.Ico 1 k, Multiset.count r remM
            = ∑ r ∈ remM.toFinset, Multiset.count r remM :=
              (Finset.sum_subset hrem_sub fun r _ hr ↦
                Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hr)).symm
          _ = remM.card := Multiset.toFinset_sum_count_eq remM
          _ = d - 2 := by rw [Multiset.card_map]; exact Sym.card_coe
      have hlt_sum : ∑ _r ∈ Finset.Ico 1 k, 1 < ∑ r ∈ Finset.Ico 1 k, Multiset.count r remM := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico, hsum_rem]; omega
      obtain ⟨rStar, hrStar_mem, hrStar_cnt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
      have hrStar_ico := Finset.mem_Ico.mp hrStar_mem
      obtain ⟨g₂, hg₂_mem, hg₂_mod⟩ :=
        Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.zero_lt_of_lt hrStar_cnt))
      obtain ⟨t, hdecomp⟩ := Multiset.exists_cons_of_mem hg₂_mem
      have hcnt_t : 0 < Multiset.count rStar (t.map (fun g ↦ g.1 % k)) := by
        dsimp only [remM] at hrStar_cnt
        rw [hdecomp, Multiset.map_cons, hg₂_mod, Multiset.count_cons_self] at hrStar_cnt; omega
      obtain ⟨g₁, hg₁_t, hg₁_mod⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hcnt_t)
      have hc₂ : g₂.1 / k < q := Nat.div_lt_of_lt_mul (mul_comm q k ▸ (hall_intra g₂ hg₂_mem).1)
      let g₂' : Fin (q * (k + 1) + 1) := ⟨(g₂.1 / k) * (k + 1) + (rStar + 1), by
        have := hrStar_ico.2; nlinarith⟩
      have hpres : PreservesSlotOrder q k rStar g₂ g₂' := fun i m ↦ by
        have hm_shift : slotShift rStar m.1 < k + 1 := by
          dsimp only [slotShift]; have := m.isLt; split_ifs <;> omega
        have hd : (g₂.1 / k) * k + rStar = g₂.1 := by rw [← hg₂_mod, mul_comm, Nat.div_add_mod]
        change (g₂.1 / k) * (k + 1) + (rStar + 1) ≤ i.1 * (k + 1) + slotShift rStar m.1 ↔
          g₂.1 ≤ i.1 * k + m.1
        rw [show (g₂.1 ≤ i.1 * k + m.1) ↔ ((g₂.1 / k) * k + rStar ≤ i.1 * k + m.1) by rw [hd],
          mul_add_le_mul_add_iff (Nat.succ_lt_succ hrStar_ico.2) hm_shift,
          mul_add_le_mul_add_iff hrStar_ico.2 m.isLt]
        have hrem : (rStar + 1 ≤ slotShift rStar m.1) ↔ rStar ≤ m.1 := by
          dsimp only [slotShift]; have := m.isLt; split_ifs <;> omega
        rw [hrem]
      refine exists_ssupset_of_preservesSlotOrder hP rStar hdecomp hpres fun u hu ↦ ?_
      rcases lt_trichotomy u.1 (rStar + 1) with hu_le | hu_eq | hu_gt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu_le) with hur | hu_lt_r
        · have hg₁_lt := (hall_intra g₁ (hdecomp ▸ Multiset.mem_cons_of_mem hg₁_t)).1
          refine ⟨embedGapDefault q k rStar hk g₁,
            Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hg₁_t), ?_⟩
          rw [embedGapDefault_val_of_lt hk hg₁_lt, hg₁_mod,
            ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
            Nat.mul_add_mod_self_right, ← hur, Nat.mod_eq_of_lt u.isLt]
        · obtain ⟨g, hgt, hmod⟩ := lift_res rStar hdecomp ⟨u.1, lt_trans hu_lt_r hrStar_ico.2⟩ hu
            (by dsimp only; omega)
            (u := u) (by dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hu_lt_r.le h)
          exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hgt), hmod⟩
      · exact ⟨g₂', Multiset.mem_cons_self _ _, by
          dsimp only [g₂']; rw [Nat.mul_add_mod_self_right, ← hu_eq, Nat.mod_eq_of_lt u.isLt]⟩
      · obtain ⟨g, hgt, hmod⟩ := lift_res rStar hdecomp ⟨u.1 - 1, by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega)
          (u := u) (by dsimp only; rw [ite_eq_right_iff.mpr (by omega)]; omega)
        exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hgt), hmod⟩

/-- For any rotational orbit `O` of degree `d` and rotation number `p / q`, `P` is a maximal
rotational set containing `O` if and only if `P ∈ rotationalSets d p q (d - 1)` and `O ⊆ P`. -/
theorem isMaximalRotationalSetContaining_iff_mem_rotationalSets {d p q : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O) (P : Finset UnitAddCircle) :
    IsMaximalRotationalSetContaining d O P ↔
      P ∈ rotationalSets d p q (d - 1) ∧ O ⊆ P := by
  rw [isMaximalRotationalSetContaining_iff, mem_rotationalSets_iff]
  constructor
  · rintro ⟨⟨p', q', k, hP⟩, hsub, hmax⟩
    obtain ⟨_, _, _, hkd⟩ := eq_period_and_mod_of_isRotationalOrbit_subset hO hP hsub
    have hP_pq := isRotationalSet_of_isRotationalOrbit_subset hO hP hsub
    rcases lt_or_eq_of_le hkd with hk_lt | rfl
    · obtain ⟨P', hP'_mem, hssub⟩ := exists_rotationalSet_ssupset_of_lt hP_pq hk_lt
      have hP' := (mem_rotationalSets_iff d p q (k + 1) P').mp hP'_mem
      exact absurd (hmax P' ⟨p, q, k + 1, hP'⟩ (hsub.trans hssub.subset) hssub.subset).symm
        hssub.ne
    · exact ⟨hP_pq, hsub⟩
  · rintro ⟨hP, hsub⟩
    refine ⟨⟨p, q, d - 1, hP⟩, hsub, fun P' ⟨p', q', k', hP'⟩ hOP' hPP' ↦ ?_⟩
    obtain ⟨hq', _, _, hk'⟩ := eq_period_and_mod_of_isRotationalOrbit_subset hO hP' hOP'
    subst q'
    exact (Finset.eq_of_subset_of_card_le hPP'
      (by rw [hP'.card_eq, hP.card_eq]; exact Nat.mul_le_mul_left q hk')).symm

/-- Finite collection of all maximal rotational sets of degree `d` and rotation number `p / q`
containing `O`. -/
noncomputable def maximalRotationalSetsContaining (d p q : ℕ)
    (O : Finset UnitAddCircle) : Finset (Finset UnitAddCircle) :=
  containingRotationalSetsAt d p q (d - 1) O

/-- Definitional unfolding of `maximalRotationalSetsContaining`. -/
lemma maximalRotationalSetsContaining_def (d p q : ℕ) (O : Finset UnitAddCircle) :
    maximalRotationalSetsContaining d p q O = containingRotationalSetsAt d p q (d - 1) O := by rfl

/-- Membership in `maximalRotationalSetsContaining` in terms of `rotationalSets d p q (d - 1)`. -/
@[simp, grind =] lemma mem_maximalRotationalSetsContaining_iff (d p q : ℕ)
    (O P : Finset UnitAddCircle) :
    P ∈ maximalRotationalSetsContaining d p q O ↔ P ∈ rotationalSets d p q (d - 1) ∧ O ⊆ P := by
  simp [maximalRotationalSetsContaining_def]

/-- For a rotational orbit `O` of rotation number `p / q`, `maximalRotationalSetsContaining`
coincides with `IsMaximalRotationalSetContaining d O`. -/
theorem mem_maximalRotationalSetsContaining_iff_isMaximal {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (P : Finset UnitAddCircle) :
    P ∈ maximalRotationalSetsContaining d p q O ↔ IsMaximalRotationalSetContaining d O P := by
  rw [mem_maximalRotationalSetsContaining_iff,
    isMaximalRotationalSetContaining_iff_mem_rotationalSets hO]

end MaximalCharacterization

section ClosedFormMaximalCount

private lemma card_filter_mono {α : Type*} (M : Multiset α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x → Q x) :
    (M.filter P).card ≤ (M.filter Q).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [card_filter_cons, card_filter_cons]
    by_cases hpa : P a
    · have hqa : Q a := hPQ a hpa; simp only [hpa, hqa, ↓reduceIte]; omega
    · simp only [hpa, ↓reduceIte, zero_add]; split_ifs <;> omega

/-- Principal-preimage-adjusted base-`d` digit of `O` at spatial index `i`: subtracts `1` once
`q - p % q ≤ i`. -/
noncomputable def orbitAdjDigit (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) : ℕ :=
  orbitDigit d O i - if q - p % q ≤ i then 1 else 0

/-- Definitional unfolding of `orbitAdjDigit`. -/
lemma orbitAdjDigit_def (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) :
    orbitAdjDigit d p q O i = orbitDigit d O i - if q - p % q ≤ i then 1 else 0 := by rfl

private lemma orbitAdjDigit_eq_card_filter {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) {i : ℕ} (hi : i < q) :
    orbitAdjDigit d p q O i =
      ((rotationalSetToPlacement d p q 1 O : Multiset (Fin (q * 1 + 1))).filter
        (fun g ↦ g.1 ≤ i)).card ∧
    orbitDigit d O i = orbitAdjDigit d p q O i + if q - p % q ≤ i then 1 else 0 := by
  have hO_mem : O ∈ rotationalSets d p q 1 := (mem_rotationalSets_one_iff d p q O).mpr hO
  obtain ⟨_, _, _, _, hcardO, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  have hcum := cumDigit_rotationalSetToPlacement_eq hO_mem ⟨i, by omega⟩
  rw [cumDigit_eq_card_filter, principalGapIndex_def] at hcum
  have hprin : ((q - p % q) * 1 ≤ i) ↔ (q - p % q ≤ i) := by rw [mul_one]
  dsimp only at hcum; rw [ite_one_zero_congr hprin] at hcum
  rw [orbitAdjDigit_def, orbitDigit_of_lt d O (hcardO ▸ hi), ← hcum]
  exact ⟨Nat.add_sub_cancel _ _, (Nat.sub_add_cancel (Nat.le_add_left _ _)).symm⟩

/-- Recovery of `orbitDigit` from `orbitAdjDigit` for `i < q` on a rotational orbit `O`. -/
theorem orbitDigit_eq_orbitAdjDigit_add {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) {i : ℕ} (hi : i < q) :
    orbitDigit d O i = orbitAdjDigit d p q O i + if q - p % q ≤ i then 1 else 0 :=
  (orbitAdjDigit_eq_card_filter hO hi).2

/-- Monotonicity of `orbitAdjDigit` on `0, ..., q - 1` for any rotational orbit `O`. -/
theorem orbitAdjDigit_mono {d p q : ℕ} {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O)
    {i j : ℕ} (hij : i ≤ j) (hj : j < q) : orbitAdjDigit d p q O i ≤ orbitAdjDigit d p q O j := by
  rw [(orbitAdjDigit_eq_card_filter hO (lt_of_le_of_lt hij hj)).1,
    (orbitAdjDigit_eq_card_filter hO hj).1]
  exact card_filter_mono _ fun g hg ↦ le_trans hg hij

/-- Upper bound `orbitAdjDigit d p q O i ≤ d - 2` for `i < q` on any rotational orbit `O`. -/
theorem orbitAdjDigit_le_sub_two {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) {i : ℕ} (hi : i < q) : orbitAdjDigit d p q O i ≤ d - 2 := by
  rw [(orbitAdjDigit_eq_card_filter hO hi).1]
  exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) Sym.card_coe.le

/-- Non-negative digit increments `Δ_0, Δ_1, ..., Δ_q` of `orbitAdjDigit` across `0, ..., q`. -/
noncomputable def orbitDigitGap (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) : ℕ :=
  if i < q then if i = 0 then orbitAdjDigit d p q O 0
    else orbitAdjDigit d p q O i - orbitAdjDigit d p q O (i - 1)
  else if i = q then if q = 0 then d - 2 else d - 2 - orbitAdjDigit d p q O (q - 1) else 0

/-- Definitional unfolding of `orbitDigitGap`. -/
lemma orbitDigitGap_def (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) :
    orbitDigitGap d p q O i =
      if i < q then if i = 0 then orbitAdjDigit d p q O 0
        else orbitAdjDigit d p q O i - orbitAdjDigit d p q O (i - 1)
      else if i = q then if q = 0 then d - 2 else d - 2 - orbitAdjDigit d p q O (q - 1)
      else 0 := by rfl

/-- Initial digit increment `orbitDigitGap d p q O 0` when `0 < q`. -/
theorem orbitDigitGap_zero {d p q : ℕ} (hq : 0 < q) (O : Finset UnitAddCircle) :
    orbitDigitGap d p q O 0 = orbitAdjDigit d p q O 0 := by simp [orbitDigitGap_def, hq]

/-- Interior digit increment `orbitDigitGap d p q O i` for `0 < i < q`. -/
theorem orbitDigitGap_of_pos_of_lt {d p q : ℕ} (O : Finset UnitAddCircle) {i : ℕ}
    (hi0 : 0 < i) (hiq : i < q) :
    orbitDigitGap d p q O i = orbitAdjDigit d p q O i - orbitAdjDigit d p q O (i - 1) := by
  simp [orbitDigitGap_def, hiq, hi0.ne']

/-- Terminal digit increment `orbitDigitGap d p q O q` when `0 < q`. -/
theorem orbitDigitGap_period {d p q : ℕ} (hq : 0 < q) (O : Finset UnitAddCircle) :
    orbitDigitGap d p q O q = d - 2 - orbitAdjDigit d p q O (q - 1) := by
  simp [orbitDigitGap_def, hq.ne']

/-- Partial sums of `orbitDigitGap` recover `orbitAdjDigit` for `i < q`. -/
theorem sum_orbitDigitGap_range_succ_of_lt {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) {i : ℕ} (hi : i < q) :
    ∑ j ∈ Finset.range (i + 1), orbitDigitGap d p q O j = orbitAdjDigit d p q O i := by
  induction i with
  | zero => simp [orbitDigitGap_zero hi]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hi),
      orbitDigitGap_of_pos_of_lt O (Nat.succ_pos i) hi]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    exact Nat.add_sub_of_le (orbitAdjDigit_mono hO (Nat.le_succ i) hi)

/-- Digit increments `orbitDigitGap d p q O 0, ..., orbitDigitGap d p q O q` sum to `d - 2`. -/
theorem sum_orbitDigitGap_range_succ {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    ∑ j ∈ Finset.range (q + 1), orbitDigitGap d p q O j = d - 2 := by
  have hq : 0 < q := ((isRotationalOrbit_iff d p q O).mp hO).2.1
  rcases q with _ | q'; · omega
  rw [Finset.sum_range_succ, sum_orbitDigitGap_range_succ_of_lt hO (Nat.lt_succ_self q'),
    orbitDigitGap_period (Nat.succ_pos q')]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact Nat.add_sub_of_le (orbitAdjDigit_le_sub_two hO (Nat.lt_succ_self q'))

/-- Wrapped multinomial weight sequence `w(0) = Δ_0 + Δ_q + 1` and `w(i) = Δ_i` for `1 ≤ i < q`. -/
noncomputable def orbitWrappedWeight (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) : ℕ :=
  if i = 0 then orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1
  else if i < q then orbitDigitGap d p q O i else 0

/-- Definitional unfolding of `orbitWrappedWeight`. -/
lemma orbitWrappedWeight_def (d p q : ℕ) (O : Finset UnitAddCircle) (i : ℕ) :
    orbitWrappedWeight d p q O i =
      if i = 0 then orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1
      else if i < q then orbitDigitGap d p q O i else 0 := by rfl

/-- Wrapped weight at `0`. -/
@[simp, grind =] lemma orbitWrappedWeight_zero (d p q : ℕ) (O : Finset UnitAddCircle) :
    orbitWrappedWeight d p q O 0 = orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1 := by
  simp [orbitWrappedWeight_def]

/-- Wrapped weight at `0 < i < q`. -/
theorem orbitWrappedWeight_of_pos_of_lt (d p q : ℕ) (O : Finset UnitAddCircle) {i : ℕ}
    (hi0 : 0 < i) (hiq : i < q) : orbitWrappedWeight d p q O i = orbitDigitGap d p q O i := by
  simp [orbitWrappedWeight_def, hi0.ne', hiq]

/-- The wrapped weights `orbitWrappedWeight d p q O` over `Finset.range q` sum to `d - 1`. -/
theorem sum_orbitWrappedWeight_range {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    ∑ i ∈ Finset.range q, orbitWrappedWeight d p q O i = d - 1 := by
  obtain ⟨_, hq, _, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange_succ : Finset.range (q + 1) = insert q (insert 0 (Finset.Ico 1 q)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hq_not : q ∉ insert 0 (Finset.Ico 1 q) := by simp [hq.ne']
  have hsum_gap := sum_orbitDigitGap_range_succ hO
  rw [hrange_succ, Finset.sum_insert hq_not, Finset.sum_insert h0_not] at hsum_gap
  have hcongr : ∑ i ∈ Finset.Ico 1 q, orbitWrappedWeight d p q O i =
      ∑ i ∈ Finset.Ico 1 q, orbitDigitGap d p q O i :=
    Finset.sum_congr rfl fun i hi ↦
      orbitWrappedWeight_of_pos_of_lt d p q O (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  rw [hrange, Finset.sum_insert h0_not, orbitWrappedWeight_zero, hcongr]; omega

private def maxGapOf (d q : ℕ) (r : Fin (d - 2)) (c : Fin q) : Fin (q * (d - 1) + 1) :=
  ⟨c.1 * (d - 1) + (r.1 + 1), by
    have hr1 : r.1 + 1 < d - 1 := by have := r.isLt; omega
    have hmul := Nat.mul_le_mul_right (d - 1) (show c.1 + 1 ≤ q by have := c.isLt; omega)
    rw [Nat.add_mul, one_mul] at hmul; omega⟩

private def tupleToMaxPlacement (d q : ℕ) (v : Fin (d - 2) → Fin q) :
    Sym (Fin (q * (d - 1) + 1)) (d - 2) :=
  ⟨Finset.univ.val.map (fun r : Fin (d - 2) ↦ maxGapOf d q r (v r)), by simp⟩

private lemma tupleToMaxPlacement_coe (d q : ℕ) (v : Fin (d - 2) → Fin q) :
    (tupleToMaxPlacement d q v : Multiset (Fin (q * (d - 1) + 1))) =
      Finset.univ.val.map (fun r : Fin (d - 2) ↦ maxGapOf d q r (v r)) := rfl

private lemma tupleToMaxPlacement_mem_validPlacements (d q : ℕ) (v : Fin (d - 2) → Fin q) :
    tupleToMaxPlacement d q v ∈ validPlacements d q (d - 1) := by
  rw [mem_validPlacements_iff]; intro r hr
  let r₀ : Fin (d - 2) := ⟨r.1 - 1, by have := r.isLt; omega⟩
  refine ⟨maxGapOf d q r₀ (v r₀), ?_, by dsimp only [maxGapOf, r₀]; rw [Nat.mul_add_mod_self_right,
    show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.isLt]⟩
  change maxGapOf d q r₀ (v r₀) ∈ (tupleToMaxPlacement d q v : Multiset _)
  rw [tupleToMaxPlacement_coe]
  exact Multiset.mem_map.mpr ⟨r₀, Finset.mem_def.mp (Finset.mem_univ r₀), rfl⟩

private lemma tupleToMaxPlacement_bijective {d q : ℕ} (hd : 1 < d) :
    Function.Bijective (fun v : Fin (d - 2) → Fin q ↦
      (⟨tupleToMaxPlacement d q v, tupleToMaxPlacement_mem_validPlacements d q v⟩ :
        validPlacements d q (d - 1))) :=
  ⟨fun v₁ v₂ heq ↦ funext fun r ↦ by
    have hval : (tupleToMaxPlacement d q v₁ : Multiset (Fin (q * (d - 1) + 1))) =
        (tupleToMaxPlacement d q v₂ : Multiset (Fin (q * (d - 1) + 1))) :=
      congrArg (fun x : Sym (Fin (q * (d - 1) + 1)) (d - 2) ↦
        (x : Multiset (Fin (q * (d - 1) + 1)))) (congrArg Subtype.val heq)
    have hmem : maxGapOf d q r (v₁ r) ∈
        Finset.univ.val.map (fun a : Fin (d - 2) ↦ maxGapOf d q a (v₂ a)) := by
      rw [← tupleToMaxPlacement_coe, ← hval, tupleToMaxPlacement_coe]
      exact Multiset.mem_map.mpr ⟨r, Finset.mem_def.mp (Finset.mem_univ r), rfl⟩
    obtain ⟨r₂, _, hr₂⟩ := Multiset.mem_map.mp hmem
    have hv := congrArg Fin.val hr₂; dsimp only [maxGapOf] at hv
    have hmod := congrArg (· % (d - 1)) hv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hrr : r = r₂ := Fin.ext (by omega); subst hrr
    exact Fin.ext (Nat.mul_right_cancel (by omega)
      (show (v₁ r).1 * (d - 1) = (v₂ r).1 * (d - 1) by omega)),
  fun ⟨s, hs⟩ ↦ by
    have hex : ∀ r : Fin (d - 2),
        ∃ g ∈ (s : Multiset (Fin (q * (d - 1) + 1))), g.1 % (d - 1) = r.1 + 1 := fun r ↦
      (mem_validPlacements_iff s).mp hs ⟨r.1 + 1, by omega⟩ (by dsimp only; omega)
    choose g hg_mem hg_mod using hex
    have hg_inj : Function.Injective g := fun r₁ r₂ hgr ↦ by
      have hm := hg_mod r₁; rw [hgr, hg_mod r₂] at hm; exact Fin.ext (by omega)
    have hg_lt : ∀ r : Fin (d - 2), (g r).1 < q * (d - 1) := fun r ↦ by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (g r).isLt) with heq | hlt
      · have hm := hg_mod r; rw [heq, Nat.mul_mod_left] at hm; omega
      · exact hlt
    let v : Fin (d - 2) → Fin q := fun r ↦
      ⟨(g r).1 / (d - 1), Nat.div_lt_of_lt_mul (mul_comm q (d - 1) ▸ hg_lt r)⟩
    have hgv : ∀ r : Fin (d - 2), maxGapOf d q r (v r) = g r := fun r ↦ Fin.ext (by
      dsimp only [maxGapOf, v]
      rw [← hg_mod r, mul_comm ((g r).1 / (d - 1)) (d - 1), Nat.div_add_mod])
    refine ⟨v, Subtype.ext (Sym.ext_iff.mpr ?_)⟩
    rw [tupleToMaxPlacement_coe]; simp_rw [hgv]
    have hnodup : (Finset.univ.val.map g).Nodup := Finset.univ.nodup.map hg_inj
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun x ↦ ?_)
      (by rw [Sym.card_coe, Multiset.card_map, Finset.card_val, Finset.card_fin])
    rcases Nat.eq_zero_or_pos (Multiset.count x (Finset.univ.val.map fun r ↦ g r)) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      exact le_trans (Multiset.nodup_iff_count_le_one.mp hnodup _)
        (Multiset.count_pos.mpr (hg_mem r))⟩

private noncomputable def validStepTuples (d p q : ℕ) (O : Finset UnitAddCircle) :
    Finset (Fin (d - 1) × (Fin (d - 2) → Fin (q + 2))) :=
  Finset.univ.filter fun mu ↦
    (∀ r : Fin (d - 2), r.1 < mu.1.1 → (mu.2 r).1 < q) ∧
      (∀ r : Fin (d - 2), mu.1.1 ≤ r.1 → 1 ≤ (mu.2 r).1 ∧ (mu.2 r).1 ≤ q) ∧
      ∀ j ≤ q, (Finset.univ.filter (fun r : Fin (d - 2) ↦ (mu.2 r).1 = j)).card =
        orbitDigitGap d p q O j

private lemma filter_le_iff_fiber_card_eq {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (u : Fin (d - 2) → Fin (q + 2))
    (hub : ∀ r : Fin (d - 2), (u r).1 ≤ q) :
    (∀ i : Fin q,
      (Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 ≤ i.1)).card =
        orbitAdjDigit d p q O i.1) ↔
      ∀ j ≤ q, (Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 = j)).card =
        orbitDigitGap d p q O j := by
  have hq : 0 < q := ((isRotationalOrbit_iff d p q O).mp hO).2.1
  let c : ℕ → ℕ := fun j ↦ (Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 = j)).card
  have hsum_le : ∀ n ≤ q,
      (Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 ≤ n)).card =
        ∑ j ∈ Finset.range (n + 1), c j := fun n _ ↦ by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 ≤ n))
      (t := Finset.range (n + 1)) (f := fun r : Fin (d - 2) ↦ (u r).1)
      (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2))]
    refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card (Finset.ext fun r ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hjn, heq⟩⟩
  have htot : ∑ j ∈ Finset.range (q + 1), c j = d - 2 := by
    rw [← hsum_le q le_rfl, show Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 ≤ q) =
      Finset.univ from Finset.ext fun r ↦ by simp [hub r], Finset.card_fin]
  refine ⟨fun hcum j hj_le ↦ ?_, fun hfib i ↦ ?_⟩
  · change c j = orbitDigitGap d p q O j
    rcases eq_or_lt_of_le hj_le with hj_eq | hj_lt
    · subst j; rw [orbitDigitGap_period hq]
      have h1 := hcum ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩; dsimp only at h1
      rw [hsum_le (q - 1) (Nat.sub_le q 1), Nat.sub_add_cancel hq] at h1
      rw [Finset.sum_range_succ, h1] at htot; omega
    · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · rw [orbitDigitGap_zero hq]
        have h0 := hcum ⟨0, hq⟩; dsimp only at h0
        rw [hsum_le 0 (Nat.zero_le q), Finset.sum_range_one] at h0; exact h0
      · rw [orbitDigitGap_of_pos_of_lt O hj_pos hj_lt]
        have h1 := hcum ⟨j, hj_lt⟩; have h2 := hcum ⟨j - 1, by omega⟩; dsimp only at h1 h2
        rw [hsum_le j hj_lt.le, Finset.sum_range_succ] at h1
        rw [hsum_le (j - 1) (by omega), show j - 1 + 1 = j by omega] at h2; omega
  · rw [hsum_le i.1 i.isLt.le, ← sum_orbitDigitGap_range_succ_of_lt hO i.isLt]
    exact Finset.sum_congr rfl fun j hj ↦
      hfib j (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) i.isLt.le)

private def stepCoord (q m : ℕ) (v : Fin q) (r : ℕ) : Fin (q + 2) :=
  if r < m then ⟨v.1, by have := v.isLt; omega⟩ else ⟨v.1 + 1, by have := v.isLt; omega⟩

private noncomputable def orbitPlacementsEquivStepTuples {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    orbitPlacements d p q (d - 1) O ≃ validStepTuples d p q O := by
  obtain ⟨hd, hq, _, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  let e_pl := Equiv.ofBijective _ (tupleToMaxPlacement_bijective (q := q) hd)
  let toStep : Fin (d - 1) × (Fin (d - 2) → Fin q) →
      Fin (d - 1) × (Fin (d - 2) → Fin (q + 2)) :=
    fun mv ↦ (mv.1, fun r ↦ stepCoord q mv.1.1 (mv.2 r) r.1)
  have hcum_eq : ∀ (m : Fin (d - 1)) (v : Fin (d - 2) → Fin q) (i : Fin q),
      cumDigit p q (d - 1) (tupleToMaxPlacement d q v)
        ⟨i.1 * (d - 1) + m.1, by nlinarith [i.isLt, m.isLt]⟩ =
        (Finset.univ.filter (fun r : Fin (d - 2) ↦ (stepCoord q m.1 (v r) r.1).1 ≤ i.1)).card +
          if q - p % q ≤ i.1 then 1 else 0 := fun m v i ↦ by
    rw [cumDigit_eq_card_filter, principalGapIndex_def]; dsimp only
    rw [ite_one_zero_congr (mul_le_mul_add_iff m.isLt)]; congr 1
    rw [tupleToMaxPlacement_coe, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun r : Fin (d - 2) ↦
      (maxGapOf d q r (v r)).1 ≤ i.1 * (d - 1) + m.1)).card = _
    refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [maxGapOf, stepCoord]
    rw [mul_add_le_mul_add_iff (by omega) m.isLt]
    by_cases hrm : r.1 < m.1 <;> simp [hrm]; omega
  let fwd : orbitPlacements d p q (d - 1) O → validStepTuples d p q O := fun ms ↦
    let v := e_pl.symm ⟨ms.1.2, ((mem_orbitPlacements_iff ms.1).mp ms.2).1⟩
    ⟨toStep (ms.1.1, v), by
      have hv_eq : tupleToMaxPlacement d q v = ms.1.2 :=
        congrArg (fun x ↦ x.1) (e_pl.apply_symm_apply _)
      have hdig := ((mem_orbitPlacements_iff ms.1).mp ms.2).2
      have hub : ∀ r : Fin (d - 2), (stepCoord q ms.1.1.1 (v r) r.1).1 ≤ q := fun r ↦ by
        dsimp only [stepCoord]; have := (v r).isLt; split_ifs <;> dsimp only <;> omega
      simp only [validStepTuples, Finset.mem_filter, Finset.mem_univ, true_and, toStep]
      refine ⟨fun r hr ↦ by simp [stepCoord, hr, (v r).isLt], fun r hr ↦ ?_,
        (filter_le_iff_fiber_card_eq hO _ hub).mp fun i ↦ ?_⟩
      · have hlt := (v r).isLt; simp only [stepCoord, not_lt.mpr hr, ↓reduceIte]; omega
      · have hi := hdig i
        rw [← hv_eq, hcum_eq, orbitDigit_eq_orbitAdjDigit_add hO i.isLt] at hi; omega⟩
  refine Equiv.ofBijective fwd
    ⟨fun ms₁ ms₂ heq ↦ by
      have hval : (fwd ms₁).1 = (fwd ms₂).1 := congrArg Subtype.val heq
      have hm_eq : ms₁.1.1 = ms₂.1.1 :=
        congrArg (fun x : Fin (d - 1) × (Fin (d - 2) → Fin (q + 2)) ↦ x.1) hval
      let v₁ := e_pl.symm ⟨ms₁.1.2, ((mem_orbitPlacements_iff ms₁.1).mp ms₁.2).1⟩
      let v₂ := e_pl.symm ⟨ms₂.1.2, ((mem_orbitPlacements_iff ms₂.1).mp ms₂.2).1⟩
      have hv_eq : v₁ = v₂ := funext fun r ↦ Fin.ext (by
        have hrv : (stepCoord q ms₁.1.1.1 (v₁ r) r.1).1 = (stepCoord q ms₂.1.1.1 (v₂ r) r.1).1 :=
          congrArg Fin.val (congrFun
            (congrArg (fun x : Fin (d - 1) × (Fin (d - 2) → Fin (q + 2)) ↦ x.2) hval) r)
        dsimp only [stepCoord] at hrv; rw [congrArg Fin.val hm_eq] at hrv
        by_cases hrm : r.1 < ms₂.1.1.1 <;> simp [hrm] at hrv <;> omega)
      exact Subtype.ext (Prod.ext hm_eq (congrArg Subtype.val (e_pl.symm.injective hv_eq))),
    fun ⟨⟨m, u⟩, hmu⟩ ↦ by
      simp only [validStepTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
      obtain ⟨hu_lo, hu_hi, hu_fib⟩ := hmu
      have hub : ∀ r : Fin (d - 2), (u r).1 ≤ q := fun r ↦
        if hr : r.1 < m.1 then (hu_lo r hr).le else (hu_hi r (not_lt.mp hr)).2
      let v : Fin (d - 2) → Fin q := fun r ↦
        if hr : r.1 < m.1 then ⟨(u r).1, hu_lo r hr⟩
        else ⟨(u r).1 - 1, by have := hu_hi r (not_lt.mp hr); omega⟩
      have hto : (fun r : Fin (d - 2) ↦ stepCoord q m.1 (v r) r.1) = u :=
        funext fun r ↦ Fin.ext (by
          dsimp only [stepCoord, v]
          by_cases hr : r.1 < m.1 <;> [simp [hr];
            (have := (hu_hi r (not_lt.mp hr)).1; simp [hr]; omega)])
      let s := tupleToMaxPlacement d q v
      have hs_mem := tupleToMaxPlacement_mem_validPlacements d q v
      have hms_mem : (m, s) ∈ orbitPlacements d p q (d - 1) O := by
        rw [mem_orbitPlacements_iff]
        refine ⟨hs_mem, fun i ↦ ?_⟩
        dsimp only; rw [hcum_eq, orbitDigit_eq_orbitAdjDigit_add hO i.isLt]
        have hfilt : (Finset.univ.filter (fun r : Fin (d - 2) ↦
            (stepCoord q m.1 (v r) r.1).1 ≤ i.1)) =
            Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 ≤ i.1) :=
          Finset.ext fun r ↦ by simp [congrFun hto r]
        rw [hfilt, (filter_le_iff_fiber_card_eq hO u hub).mpr hu_fib i]
      refine ⟨⟨(m, s), hms_mem⟩, Subtype.ext ?_⟩
      have hev : e_pl.symm ⟨s, hs_mem⟩ = v := e_pl.symm_apply_apply v
      change toStep (m, e_pl.symm ⟨s, hs_mem⟩) = (m, u)
      rw [hev]; exact Prod.ext rfl hto⟩

private def boundedFuncs (n q : ℕ) (U : Finset (Fin n)) (t : Finset ℕ) (w : ℕ → ℕ) :
    Finset (Fin n → Fin (q + 2)) :=
  Finset.univ.filter fun f ↦
    (∀ x ∉ U, (f x).1 = q + 1) ∧ (∀ x ∈ U, (f x).1 ∈ t) ∧
      ∀ c ∈ t, (U.filter (fun x ↦ (f x).1 = c)).card = w c

private lemma card_boundedFuncs {n q : ℕ} (U : Finset (Fin n)) (t : Finset ℕ) (w : ℕ → ℕ)
    (ht : ∀ c ∈ t, c ≤ q) (hsum : ∑ c ∈ t, w c = U.card) :
    (boundedFuncs n q U t w).card = Nat.multinomial t w := by
  induction t using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    have hU : U = ∅ := Finset.card_eq_zero.mp hsum.symm; subst hU
    have heq : boundedFuncs n q ∅ ∅ w = {(fun _ ↦ ⟨q + 1, Nat.lt_succ_self _⟩)} := by
      ext f; simp only [boundedFuncs, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
        not_false_eq_true, forall_true_left, IsEmpty.forall_iff, implies_true, and_self,
        and_true, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun x ↦ Fin.ext (h x), fun h x ↦ congrArg Fin.val (congrFun h x)⟩
    rw [heq, Finset.card_singleton, Nat.multinomial_empty]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have haq : a ≤ q := ht a (Finset.mem_insert_self a t)
    have htt : ∀ c ∈ t, c ≤ q := fun c hc ↦ ht c (Finset.mem_insert_of_mem hc)
    let snt : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self _⟩
    let aFin : Fin (q + 2) := ⟨a, by omega⟩
    let S := (U.powersetCard (w a)).sigma fun A ↦ boundedFuncs n q (U \ A) t w
    let build : (Σ _ : Finset (Fin n), (Fin n → Fin (q + 2))) → (Fin n → Fin (q + 2)) :=
      fun p x ↦ if x ∈ p.1 then aFin else p.2 x
    have hkey : ∀ p ∈ S,
        U.filter (fun x ↦ (build p x).1 = a) = p.1 ∧
        (fun x ↦ if (build p x).1 = a then snt else build p x) = p.2 ∧
        build p ∈ boundedFuncs n q U (insert a t) w := fun p hp ↦ by
      obtain ⟨hA, hg⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hAU, hA_card⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hg_out, hg_in, hg_card⟩ := (Finset.mem_filter.mp hg).2
      have hg_ne_a : ∀ x, (p.2 x).1 ≠ a := fun x ↦
        if hx : x ∈ U \ p.1 then fun h ↦ ha (h ▸ hg_in x hx) else by rw [hg_out x hx]; omega
      have hb_a : ∀ x, (build p x).1 = a ↔ x ∈ p.1 := fun x ↦ by
        dsimp only [build]; by_cases hx : x ∈ p.1 <;> simp [hx, aFin, hg_ne_a x]
      have hfilt : U.filter (fun x ↦ (build p x).1 = a) = p.1 := Finset.ext fun x ↦ by
        simp only [Finset.mem_filter, hb_a x]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAU hx, hx⟩⟩
      refine ⟨hfilt, funext fun x ↦ Fin.ext ?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x hxU ↦ ?_, fun x hxU ↦ ?_, fun c hc ↦ ?_⟩⟩
      · by_cases hx : x ∈ p.1
        · simp only [(hb_a x).mpr hx, ↓reduceIte, snt]
          exact (hg_out x fun h ↦ (Finset.mem_sdiff.mp h).2 hx).symm
        · simp only [mt (hb_a x).mp hx, ↓reduceIte]; dsimp only [build]; simp [hx]
      · have hxA : x ∉ p.1 := fun h ↦ hxU (hAU h)
        dsimp only [build]; simp only [hxA, ↓reduceIte]
        exact hg_out x fun h ↦ hxU (Finset.mem_sdiff.mp h).1
      · dsimp only [build]; by_cases hx : x ∈ p.1
        · simp [hx, aFin]
        · simp only [hx, ↓reduceIte]
          exact Finset.mem_insert_of_mem (hg_in x (Finset.mem_sdiff.mpr ⟨hxU, hx⟩))
      · rcases Finset.mem_insert.mp hc with hca | hct
        · subst hca; rw [hfilt, hA_card]
        · have hca : c ≠ a := fun h ↦ ha (h ▸ hct)
          rw [← hg_card c hct]; refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_sdiff]; dsimp only [build]
          by_cases hx : x ∈ p.1 <;> simp [hx, aFin, hca.symm]
    have hbij : (boundedFuncs n q U (insert a t) w).card = S.card := by
      symm
      refine Finset.card_bij (fun p _ ↦ build p) (fun p hp ↦ (hkey p hp).2.2)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun f hf ↦ ?_)
      · have hA_eq : p₁.1 = p₂.1 := by rw [← (hkey p₁ hp₁).1, ← (hkey p₂ hp₂).1, heq]
        have hg_eq : p₁.2 = p₂.2 := by rw [← (hkey p₁ hp₁).2.1, ← (hkey p₂ hp₂).2.1, heq]
        rcases p₁ with ⟨A₁, g₁⟩; rcases p₂ with ⟨A₂, g₂⟩
        dsimp only at hA_eq hg_eq; subst hA_eq; subst hg_eq; rfl
      · obtain ⟨hf_out, hf_in, hf_card⟩ := (Finset.mem_filter.mp hf).2
        let A := U.filter (fun x ↦ (f x).1 = a)
        let g : Fin n → Fin (q + 2) := fun x ↦ if (f x).1 = a then snt else f x
        have hA_mem : A ∈ U.powersetCard (w a) :=
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
            hf_card a (Finset.mem_insert_self a t)⟩
        have hg_mem : g ∈ boundedFuncs n q (U \ A) t w := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_, fun x hx ↦ ?_,
            fun c hct ↦ ?_⟩
          · dsimp only [g]; by_cases hfa : (f x).1 = a
            · simp [hfa, snt]
            · simp only [hfa, ↓reduceIte]; exact hf_out x fun hxU ↦ hx (Finset.mem_sdiff.mpr
                ⟨hxU, fun h ↦ hfa (Finset.mem_filter.mp h).2⟩)
          · obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
            have hfa : (f x).1 ≠ a := fun h ↦ hxA (Finset.mem_filter.mpr ⟨hxU, h⟩)
            dsimp only [g]; simp only [hfa, ↓reduceIte]
            exact (Finset.mem_insert.mp (hf_in x hxU)).resolve_left hfa
          · have hca : c ≠ a := fun h ↦ ha (h ▸ hct)
            rw [← hf_card c (Finset.mem_insert_of_mem hct)]
            refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_sdiff, A, g]
            refine ⟨fun ⟨⟨hxU, hxA⟩, hgx⟩ ↦ ?_, fun ⟨hxU, hfc⟩ ↦ ?_⟩
            · have hfa : (f x).1 ≠ a := fun h ↦ hxA ⟨hxU, h⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfa] at hgx; exact ⟨hxU, hgx⟩
            · have hfa : (f x).1 ≠ a := hfc ▸ hca
              refine ⟨⟨hxU, fun ⟨_, h⟩ ↦ hfa h⟩, ?_⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfa]; exact hfc
        refine ⟨⟨A, g⟩, Finset.mem_sigma.mpr ⟨hA_mem, hg_mem⟩, funext fun x ↦ Fin.ext ?_⟩
        dsimp only [build, A, g]
        by_cases hfa : (f x).1 = a
        · have hxU : x ∈ U := by by_contra hxU; have := hf_out x hxU; omega
          have hxA : x ∈ U.filter (fun y ↦ (f y).1 = a) := Finset.mem_filter.mpr ⟨hxU, hfa⟩
          simp only [hxA, ↓reduceIte, aFin, hfa]
        · have hxA : x ∉ U.filter (fun y ↦ (f y).1 = a) := fun h ↦ hfa (Finset.mem_filter.mp h).2
          simp only [hxA, hfa, ↓reduceIte]
    have hconst : ∀ A ∈ U.powersetCard (w a),
        (boundedFuncs n q (U \ A) t w).card = Nat.multinomial t w := fun A hA ↦ by
      obtain ⟨hAU, hA_card⟩ := Finset.mem_powersetCard.mp hA
      exact ih (U \ A) htt (by rw [Finset.card_sdiff_of_subset hAU, hA_card]; omega)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, ← hsum, Nat.multinomial_insert ha w]

private lemma sum_fin_eq_sum_range (f : ℕ → ℕ) :
    ∀ N : ℕ, (∑ m : Fin N, f m.1) = ∑ m ∈ Finset.range N, f m
  | 0 => by simp
  | N + 1 => by
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, sum_fin_eq_sum_range f N]

private lemma card_validStepTuples {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    (validStepTuples d p q O).card =
      Nat.multinomial (Finset.range q) (orbitWrappedWeight d p q O) := by
  obtain ⟨hd, hq, _, _⟩ := (isRotationalOrbit_iff d p q O).mp hO
  have hsum_Δ := sum_orbitDigitGap_range_succ hO
  have hrange_succ : Finset.range (q + 1) = insert q (insert 0 (Finset.Ico 1 q)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hq_not : q ∉ insert 0 (Finset.Ico 1 q) := by simp [hq.ne']
  rw [hrange_succ, Finset.sum_insert hq_not, Finset.sum_insert h0_not] at hsum_Δ
  have hsum_mid : ∑ c ∈ Finset.Ico 1 q, orbitDigitGap d p q O c =
      d - 2 - orbitDigitGap d p q O 0 - orbitDigitGap d p q O q := by omega
  have ht_le : ∀ c ∈ Finset.Ico 1 q, c ≤ q := fun c hc ↦ (Finset.mem_Ico.mp hc).2.le
  let tuplesAt : Fin (d - 1) → Finset (Fin (d - 2) → Fin (q + 2)) := fun m ↦
    Finset.univ.filter fun u ↦ (m, u) ∈ validStepTuples d p q O
  have hpart : (validStepTuples d p q O).card = ∑ m : Fin (d - 1), (tuplesAt m).card := by
    rw [Finset.card_bij (s := validStepTuples d p q O)
      (t := (Finset.univ : Finset (Fin (d - 1))).sigma tuplesAt) (fun mu _ ↦ ⟨mu.1, mu.2⟩)
      (fun mu hmu ↦ Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu⟩⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.ext_iff.mp heq).2))
      (fun ⟨m, u⟩ hmu ↦ ⟨(m, u), (Finset.mem_filter.mp (Finset.mem_sigma.mp hmu).2).2, rfl⟩),
      Finset.card_sigma]
  have hcard_m : ∀ m : Fin (d - 1),
      (tuplesAt m).card =
        (m.1.choose (orbitDigitGap d p q O 0) *
          (d - 2 - m.1).choose (orbitDigitGap d p q O q)) *
        Nat.multinomial (Finset.Ico 1 q) (orbitDigitGap d p q O) := fun m ↦ by
    let L : Finset (Fin (d - 2)) := Finset.univ.filter (fun r ↦ r.1 < m.1)
    let R : Finset (Fin (d - 2)) := Finset.univ.filter (fun r ↦ m.1 ≤ r.1)
    have hLR : Disjoint L R := Finset.disjoint_left.mpr fun r hL hR ↦ by
      have h1 := (Finset.mem_filter.mp hL).2; have h2 := (Finset.mem_filter.mp hR).2; omega
    have hL_card : L.card = m.1 := by
      have hm_le : m.1 ≤ d - 2 := by have := m.isLt; omega
      have heq : L = (Finset.range m.1).attach.image
          (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm_le⟩) := by
        ext r; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hr ↦ ⟨r.1, hr, Fin.ext rfl⟩, fun ⟨x, hx, hxr⟩ ↦ hxr ▸ hx⟩
      rw [heq, Finset.card_image_of_injective _
        (fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
    have hR_card : R.card = d - 2 - m.1 := by
      have hunion : L ∪ R = Finset.univ := Finset.ext fun r ↦ by
        simp only [Finset.mem_union, L, R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge r.1 m.1
      have hc := Finset.card_union_of_disjoint hLR
      rw [hunion, Finset.card_fin, hL_card] at hc; omega
    let snt : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self _⟩
    let zF : Fin (q + 2) := ⟨0, by omega⟩
    let qF : Fin (q + 2) := ⟨q, by omega⟩
    let Δ := orbitDigitGap d p q O
    let Pairs := L.powersetCard (Δ 0) ×ˢ R.powersetCard (Δ q)
    let Dom := Pairs.sigma fun p ↦
      boundedFuncs (d - 2) q ((Finset.univ \ p.1) \ p.2) (Finset.Ico 1 q) Δ
    let build : (Σ _ : Finset (Fin (d - 2)) × Finset (Fin (d - 2)),
        (Fin (d - 2) → Fin (q + 2))) → (Fin (d - 2) → Fin (q + 2)) :=
      fun z r ↦ if r ∈ z.1.1 then zF else if r ∈ z.1.2 then qF else z.2 r
    have hkey : ∀ z ∈ Dom,
        Finset.univ.filter (fun r ↦ (build z r).1 = 0) = z.1.1 ∧
        Finset.univ.filter (fun r ↦ (build z r).1 = q) = z.1.2 ∧
        (fun r ↦ if (build z r).1 = 0 ∨ (build z r).1 = q then snt else build z r) = z.2 ∧
        build z ∈ tuplesAt m := fun z hz ↦ by
      obtain ⟨hp, hg⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hA₀, hAq⟩ := Finset.mem_product.mp hp
      obtain ⟨hA₀L, hA₀_card⟩ := Finset.mem_powersetCard.mp hA₀
      obtain ⟨hAqR, hAq_card⟩ := Finset.mem_powersetCard.mp hAq
      have hdisj : Disjoint z.1.1 z.1.2 := hLR.mono hA₀L hAqR
      obtain ⟨hg_out, hg_in, hg_card⟩ := (Finset.mem_filter.mp hg).2
      have hg_ico : ∀ r, r ∉ z.1.1 → r ∉ z.1.2 → 1 ≤ (z.2 r).1 ∧ (z.2 r).1 < q :=
        fun r hr₀ hrq ↦ Finset.mem_Ico.mp (hg_in r (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr₀⟩, hrq⟩))
      have hb0 : ∀ r, (build z r).1 = 0 ↔ r ∈ z.1.1 := fun r ↦ by
        dsimp only [build]; by_cases hr₀ : r ∈ z.1.1; · simp [hr₀, zF]
        by_cases hrq : r ∈ z.1.2; · simp [hr₀, hrq, qF, hq.ne']
        simp only [hr₀, hrq, ↓reduceIte, iff_false]; have := (hg_ico r hr₀ hrq).1; omega
      have hbq : ∀ r, (build z r).1 = q ↔ r ∈ z.1.2 := fun r ↦ by
        dsimp only [build]; by_cases hr₀ : r ∈ z.1.1
        · simp [hr₀, zF, Finset.disjoint_left.mp hdisj hr₀, hq.ne]
        by_cases hrq : r ∈ z.1.2; · simp [hr₀, hrq, qF]
        simp only [hr₀, hrq, ↓reduceIte, iff_false]; exact (hg_ico r hr₀ hrq).2.ne
      have hf0 : Finset.univ.filter (fun r ↦ (build z r).1 = 0) = z.1.1 :=
        Finset.ext fun r ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0 r]
      have hfq : Finset.univ.filter (fun r ↦ (build z r).1 = q) = z.1.2 :=
        Finset.ext fun r ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbq r]
      refine ⟨hf0, hfq, funext fun r ↦ Fin.ext ?_, ?_⟩
      · by_cases hr : r ∈ z.1.1 ∨ r ∈ z.1.2
        · have hor : (build z r).1 = 0 ∨ (build z r).1 = q := hr.imp (hb0 r).mpr (hbq r).mpr
          have hnot : r ∉ (Finset.univ \ z.1.1) \ z.1.2 := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
          simp only [hor, ↓reduceIte, snt, hg_out r hnot]
        · push Not at hr
          have hnor : ¬ ((build z r).1 = 0 ∨ (build z r).1 = q) := by rw [hb0 r, hbq r]; tauto
          simp only [hnor, ↓reduceIte]; dsimp only [build]; simp [hr.1, hr.2]
      · simp only [tuplesAt, validStepTuples, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun j hj ↦ ?_⟩
        · have hrq : r ∉ z.1.2 := fun h ↦ by have := (Finset.mem_filter.mp (hAqR h)).2; omega
          dsimp only [build]; by_cases hr₀ : r ∈ z.1.1
          · simp [hr₀, zF, hq]
          · simp only [hr₀, hrq, ↓reduceIte]; exact (hg_ico r hr₀ hrq).2
        · have hr₀ : r ∉ z.1.1 := fun h ↦ by have := (Finset.mem_filter.mp (hA₀L h)).2; omega
          dsimp only [build]; by_cases hrq : r ∈ z.1.2
          · simp only [hr₀, hrq, ↓reduceIte, qF]; exact ⟨hq, le_rfl⟩
          · have hm := hg_ico r hr₀ hrq; simp only [hr₀, hrq, ↓reduceIte]; exact ⟨hm.1, hm.2.le⟩
        · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
          · rw [hf0, hA₀_card]
          · rcases eq_or_lt_of_le hj with hj_eq | hj_lt
            · subst j; rw [hfq, hAq_card]
            · dsimp only [Δ] at hg_card
              rw [← hg_card j (Finset.mem_Ico.mpr ⟨hj_pos, hj_lt⟩)]
              refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              dsimp only [build]; by_cases hr₀ : r ∈ z.1.1
              · simp [hr₀, zF, hj_pos.ne]
              · by_cases hrq : r ∈ z.1.2 <;> [simp [hr₀, hrq, qF, hj_lt.ne']; simp [hr₀, hrq]]
    have hbij : (tuplesAt m).card = Dom.card := by
      symm
      refine Finset.card_bij (fun z _ ↦ build z) (fun z hz ↦ (hkey z hz).2.2.2)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun u hu ↦ ?_)
      · obtain ⟨hf0₁, hfq₁, hr₁, _⟩ := hkey z₁ hz₁
        obtain ⟨hf0₂, hfq₂, hr₂, _⟩ := hkey z₂ hz₂
        have hA₀_eq : z₁.1.1 = z₂.1.1 := by rw [← hf0₁, ← hf0₂, heq]
        have hAq_eq : z₁.1.2 = z₂.1.2 := by rw [← hfq₁, ← hfq₂, heq]
        have hg_eq : z₁.2 = z₂.2 := by rw [← hr₁, ← hr₂, heq]
        rcases z₁ with ⟨⟨A₀₁, Aq₁⟩, g₁⟩; rcases z₂ with ⟨⟨A₀₂, Aq₂⟩, g₂⟩
        dsimp only at hA₀_eq hAq_eq hg_eq; subst hA₀_eq; subst hAq_eq; subst hg_eq; rfl
      · simp only [tuplesAt, validStepTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨hu_lo, hu_hi, hu_fib⟩ := hu
        let A₀ := Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 = 0)
        let Aq := Finset.univ.filter (fun r : Fin (d - 2) ↦ (u r).1 = q)
        let g : Fin (d - 2) → Fin (q + 2) :=
          fun r ↦ if (u r).1 = 0 ∨ (u r).1 = q then snt else u r
        have hA₀_mem : A₀ ∈ L.powersetCard (Δ 0) :=
          Finset.mem_powersetCard.mpr ⟨fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
            by_contra hnot; have := (hu_hi r (not_lt.mp hnot)).1
            rw [(Finset.mem_filter.mp hr).2] at this; omega⟩, hu_fib 0 (Nat.zero_le q)⟩
        have hAq_mem : Aq ∈ R.powersetCard (Δ q) :=
          Finset.mem_powersetCard.mpr ⟨fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
            by_contra hnot; have := hu_lo r (not_le.mp hnot)
            rw [(Finset.mem_filter.mp hr).2] at this; omega⟩, hu_fib q le_rfl⟩
        have hg_mem : g ∈ boundedFuncs (d - 2) q ((Finset.univ \ A₀) \ Aq) (Finset.Ico 1 q) Δ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_, fun r hr ↦ ?_,
            fun c hc ↦ ?_⟩
          · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, A₀, Aq, Finset.mem_filter] at hr
            have hor : (u r).1 = 0 ∨ (u r).1 = q := by tauto
            dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hor h]
          · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, A₀, Aq, Finset.mem_filter] at hr
            have hnor : ¬ ((u r).1 = 0 ∨ (u r).1 = q) := by tauto
            have hle_q : (u r).1 ≤ q :=
              if hrm : r.1 < m.1 then (hu_lo r hrm).le else (hu_hi r (not_lt.mp hrm)).2
            dsimp only [g]; simp only [hnor, ↓reduceIte, Finset.mem_Ico]; omega
          · have hc_ico := Finset.mem_Ico.mp hc
            dsimp only [Δ]; rw [← hu_fib c hc_ico.2.le]
            refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, A₀, Aq, g]
            refine ⟨fun ⟨⟨hr0, hrq⟩, hgr⟩ ↦ ?_, fun hrc ↦ ?_⟩
            · rw [ite_eq_right_iff.mpr (by tauto)] at hgr; exact hgr
            · refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [ite_eq_right_iff.mpr (by omega)]; exact hrc
        refine ⟨⟨(A₀, Aq), g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hA₀_mem, hAq_mem⟩,
          hg_mem⟩, funext fun r ↦ Fin.ext ?_⟩
        dsimp only [build, g]
        by_cases hr0 : (u r).1 = 0
        · have hrA₀ : r ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
          simp only [hrA₀, ↓reduceIte, zF, hr0]
        · have hrA₀ : r ∉ A₀ := fun h ↦ hr0 (Finset.mem_filter.mp h).2
          by_cases hrq : (u r).1 = q
          · have hrAq : r ∈ Aq := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq⟩
            simp only [hrA₀, hrAq, ↓reduceIte, qF, hrq]
          · have hrAq : r ∉ Aq := fun h ↦ hrq (Finset.mem_filter.mp h).2
            have hnor : ¬ ((u r).1 = 0 ∨ (u r).1 = q) := not_or.mpr ⟨hr0, hrq⟩
            simp only [hrA₀, hrAq, hnor, ↓reduceIte]
    have hconst : ∀ p ∈ Pairs,
        (boundedFuncs (d - 2) q ((Finset.univ \ p.1) \ p.2) (Finset.Ico 1 q) Δ).card =
          Nat.multinomial (Finset.Ico 1 q) Δ := fun p hp ↦ by
      obtain ⟨hA₀, hAq⟩ := Finset.mem_product.mp hp
      obtain ⟨hA₀L, hA₀_card⟩ := Finset.mem_powersetCard.mp hA₀
      obtain ⟨hAqR, hAq_card⟩ := Finset.mem_powersetCard.mp hAq
      have hsub : p.2 ⊆ Finset.univ \ p.1 := fun r hr ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ r, Finset.disjoint_right.mp (hLR.mono hA₀L hAqR) hr⟩
      have hU_card : (((Finset.univ : Finset (Fin (d - 2))) \ p.1) \ p.2).card =
          d - 2 - Δ 0 - Δ q := by
        rw [Finset.card_sdiff_of_subset hsub,
          Finset.card_sdiff_of_subset (Finset.subset_univ p.1),
          Finset.card_fin, hA₀_card, hAq_card]
      exact card_boundedFuncs _ _ _ ht_le (hsum_mid.trans hU_card.symm)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hL_card, hR_card]
  rw [hpart, Finset.sum_congr rfl fun m _ ↦ hcard_m m, ← Finset.sum_mul]
  let a := orbitDigitGap d p q O 0
  let b := orbitDigitGap d p q O q
  have hab_le : a + b ≤ d - 2 := by dsimp only [a, b]; omega
  let n := d - 2 - a - b
  have hsum_choose : (∑ m : Fin (d - 1), m.1.choose a * (d - 2 - m.1).choose b) =
      (d - 1).choose (a + b + 1) := by
    rw [sum_fin_eq_sum_range (fun m ↦ m.choose a * (d - 2 - m).choose b) (d - 1)]
    have hanti := Nat.sum_antidiagonal_choose_add_mul_choose_add a b n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hanti
    have hshift : (∑ k ∈ Finset.range (n + 1), (a + k).choose a * (b + (n - k)).choose b) =
        ∑ m ∈ Finset.range (d - 1), m.choose a * (d - 2 - m).choose b := by
      have himg : (Finset.range (n + 1)).image (fun k ↦ a + k) = Finset.Ico a (a + n + 1) := by
        ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
        exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨m - a, by omega⟩⟩
      have hsub : Finset.Ico a (a + n + 1) ⊆ Finset.range (d - 1) := fun m hm ↦
        Finset.mem_range.mpr (by have hm' := Finset.mem_Ico.mp hm; dsimp only [n] at hm'; omega)
      calc ∑ k ∈ Finset.range (n + 1), (a + k).choose a * (b + (n - k)).choose b
          = ∑ k ∈ Finset.range (n + 1), (a + k).choose a * (d - 2 - (a + k)).choose b :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk' := Finset.mem_range.mp hk
              rw [show d - 2 - (a + k) = b + (n - k) by dsimp only [n]; omega]
        _ = ∑ m ∈ Finset.Ico a (a + n + 1), m.choose a * (d - 2 - m).choose b := by
            rw [← himg, Finset.sum_image (fun x _ y _ hxy ↦ Nat.add_left_cancel hxy)]
        _ = ∑ m ∈ Finset.range (d - 1), m.choose a * (d - 2 - m).choose b := by
            refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
            rw [Finset.mem_Ico] at hnot
            rcases lt_or_ge m a with hlt | hge
            · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
            · have hgt : d - 2 - m < b := by
                have hm_r := Finset.mem_range.mp hm; dsimp only [n] at hnot; omega
              rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    rw [← hshift, hanti, show a + b + 1 + n = d - 1 by dsimp only [n]; omega]
  rw [hsum_choose]
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum_w := sum_orbitWrappedWeight_range hO
  rw [hrange, Finset.sum_insert h0_not] at hsum_w
  rw [hrange, Nat.multinomial_insert h0_not, hsum_w, orbitWrappedWeight_zero]
  congr 1; symm
  exact Nat.multinomial_congr fun i hi ↦
    orbitWrappedWeight_of_pos_of_lt d p q O (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2

/-- Closed-form multinomial formula for the number of maximal rotational sets containing a
rotational orbit `O` of degree `d` and rotation number `p / q`. -/
theorem card_maximalRotationalSetsContaining_eq_multinomial {d p q : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O) :
    (maximalRotationalSetsContaining d p q O).card =
      Nat.multinomial (Finset.range q) (orbitWrappedWeight d p q O) := by
  rw [maximalRotationalSetsContaining_def,
    card_containingRotationalSetsAt_eq_card_orbitPlacements hO, ← card_validStepTuples hO]
  simpa only [Fintype.card_coe] using Fintype.card_congr (orbitPlacementsEquivStepTuples hO)

/-- Explicit factorial closed-form formula for the number of maximal rotational sets containing a
rotational orbit `O` in terms of `d`, `p / q`, and the digit increments `orbitDigitGap`. -/
theorem card_maximalRotationalSetsContaining_eq_factorial_div {d p q : ℕ}
    {O : Finset UnitAddCircle} (hO : IsRotationalOrbit d p q O) :
    (maximalRotationalSetsContaining d p q O).card =
      (d - 1).factorial /
        ((orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1).factorial *
          ∏ i ∈ Finset.Ico 1 q, (orbitDigitGap d p q O i).factorial) := by
  have hq : 0 < q := ((isRotationalOrbit_iff d p q O).mp hO).2.1
  rw [card_maximalRotationalSetsContaining_eq_multinomial hO]
  have hspec := Nat.multinomial_spec (Finset.range q) (orbitWrappedWeight d p q O)
  rw [sum_orbitWrappedWeight_range hO] at hspec
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hprod : (∏ i ∈ Finset.range q, (orbitWrappedWeight d p q O i).factorial) =
      (orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1).factorial *
        ∏ i ∈ Finset.Ico 1 q, (orbitDigitGap d p q O i).factorial := by
    rw [hrange, Finset.prod_insert h0_not, orbitWrappedWeight_zero]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦ congrArg Nat.factorial
      (orbitWrappedWeight_of_pos_of_lt d p q O (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
  rw [hprod] at hspec
  have hpos : 0 < (orbitDigitGap d p q O 0 + orbitDigitGap d p q O q + 1).factorial *
      ∏ i ∈ Finset.Ico 1 q, (orbitDigitGap d p q O i).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  rw [← hspec, Nat.mul_div_right _ hpos]

end ClosedFormMaximalCount

end Papers.arxiv_2309_11660
