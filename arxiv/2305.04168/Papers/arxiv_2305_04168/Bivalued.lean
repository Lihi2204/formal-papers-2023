module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, Ryoga Mahara, Souta
   Sakamoto, "EFX Allocations for Indivisible Chores: Matching-Based Approach",
   arXiv:2305.04168, https://arxiv.org/abs/2305.04168. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Papers.arxiv_2305_04168.Basic
public import Papers.arxiv_2305_04168.IdenticalOrdering
public import Papers.arxiv_2305_04168.RoundRobin
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Computability.Circuit.BipartiteMatching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# EFX Allocations for 3 Agents with Personalized Bi-valued Costs (`arXiv:2305.04168`, Section 5)

This module formalizes Section 5 of Kobayashi, Mahara, and Sakamoto,
*EFX Allocations for Indivisible Chores: Matching-Based Approach* (`arXiv:2305.04168`):
personalized bi-valued cost functions, scaling normalization to `{\varepsilon_i, 1}`, the 4-way
chore classification, recursive Algorithm 3, and Theorem 5.1
(`\label{thm:bivalued}` / Result 1.3 `\label{res:3}`).

## Main definitions

* `Papers.arxiv_2305_04168.IsPersonalizedBivalued`, `IsNormalizedBivalued`:
  personalized bi-valued and normalized `{\varepsilon_i, 1}` cost profiles.
* `Papers.arxiv_2305_04168.normalizeBivalued`:
  computable per-agent scaling reduction to `IsNormalizedBivalued`.
* `Papers.arxiv_2305_04168.IsConsistentlyLarge`, `IsConsistentlySmall`,
  `IsLargeOnlyFor`, `IsSmallOnlyFor`: the four chore categories for `n = 3`.
* `Papers.arxiv_2305_04168.alg3`, `alg3Timed`:
  computable Algorithm 3 and its `TimeM ℕ`-instrumented version.

## Main results

* `Papers.arxiv_2305_04168.chore_four_cases`: every chore belongs to one of the four types.
* `Papers.arxiv_2305_04168.alg3_isComplete_and_isChoreEFX`,
  `exists_isChoreEFX_of_personalizedBivalued`, `alg3Timed_spec`:
  Theorem 5.1 and Result 1.3.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Circuits.BipartiteMatching
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Personalized bi-valued instances and normalization -/

section BivaluedDefs

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A cost profile `W` is *personalized bi-valued* if for every agent
`i`, there exist `a_i, b_i ≥ 0` with `a_i ≠ b_i` such that `c_i(e) ∈ {a_i, b_i}` for all `e`. -/
@[expose] def IsPersonalizedBivalued (W : AdditiveValuation n m R) : Prop :=
  ∀ i : Fin n, ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ a ≠ b ∧
    ∀ e : Fin m, W.weight i e = a ∨ W.weight i e = b

/-- Normalized bi-valued profile: for each agent `i`, `0 ≤ ε i < 1` and every chore has cost
`ε i` or `1`. -/
@[expose] def IsNormalizedBivalued (W : AdditiveValuation n m R) (ε : Fin n → R) : Prop :=
  (∀ i : Fin n, 0 ≤ ε i ∧ ε i < 1) ∧
    ∀ (i : Fin n) (e : Fin m), W.weight i e = ε i ∨ W.weight i e = 1

/-- Scale factor `L_i > 0` extracted computably for agent `i`: the maximum item cost if positive,
otherwise `1`. -/
def bivaluedScale (W : AdditiveValuation n m R) (i : Fin n) : R :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    let maxV := ((Finset.univ : Finset (Fin m)).image (W.weight i)).max' (h.image _)
    if 0 < maxV then maxV else 1
  else
    1

/-- Normalized small value `ε_i ∈ [0, 1)` extracted computably for agent `i`. -/
def bivaluedEps (W : AdditiveValuation n m R) (i : Fin n) : R :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    let maxV := ((Finset.univ : Finset (Fin m)).image (W.weight i)).max' (h.image _)
    let minV := ((Finset.univ : Finset (Fin m)).image (W.weight i)).min' (h.image _)
    if 0 < maxV then
      if minV < maxV then minV / maxV else 0
    else
      0
  else
    0

theorem bivaluedScale_pos (W : AdditiveValuation n m R) (i : Fin n) :
    0 < bivaluedScale W i := by
  unfold bivaluedScale
  by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
  · rw [dite_eq_left h]
    dsimp only
    split_ifs with hpos
    · exact hpos
    · exact zero_lt_one
  · rw [dite_eq_right h]
    exact zero_lt_one

/-- Computable per-agent rescaling of `W` by `bivaluedScale W i`. -/
def normalizeBivalued (W : AdditiveValuation n m R) : AdditiveValuation n m R where
  weight i e := W.weight i e / bivaluedScale W i
  weight_nonneg i e := div_nonneg (W.weight_nonneg i e) (bivaluedScale_pos W i).le

theorem normalizeBivalued_weight (W : AdditiveValuation n m R) (i : Fin n) (e : Fin m) :
    (normalizeBivalued W).weight i e = W.weight i e / bivaluedScale W i := by
  rfl

omit [IsStrictOrderedRing R] in
/-- If `M > 0` is attained as the maximum chore cost for agent `i`, then
`bivaluedScale W i = M`. -/
theorem bivaluedScale_eq_of_isMax (W : AdditiveValuation n m R) (i : Fin n) {M : R}
    (hM_pos : 0 < M) (hM_ge : ∀ e : Fin m, W.weight i e ≤ M)
    (hM_hit : ∃ e : Fin m, W.weight i e = M) :
    bivaluedScale W i = M := by
  obtain ⟨e₀, he₀⟩ := hM_hit
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  have hmax : ((Finset.univ : Finset (Fin m)).image (W.weight i)).max' (hne.image _) = M := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
      exact hM_ge e
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, he₀⟩)
  unfold bivaluedScale
  rw [dite_eq_left hne]
  dsimp only
  rw [hmax, ite_eq_left hM_pos]

omit [IsStrictOrderedRing R] in
/-- If `a < b` with `0 < b` are attained as the minimum and maximum chore costs for agent `i`,
then `bivaluedEps W i = a / b`. -/
theorem bivaluedEps_eq_div (W : AdditiveValuation n m R) (i : Fin n) {a b : R}
    (hab : a < b) (hb_pos : 0 < b)
    (hlo : ∀ e : Fin m, a ≤ W.weight i e) (hhi : ∀ e : Fin m, W.weight i e ≤ b)
    (ha_hit : ∃ e : Fin m, W.weight i e = a) (hb_hit : ∃ e : Fin m, W.weight i e = b) :
    bivaluedEps W i = a / b := by
  obtain ⟨ea, hea⟩ := ha_hit
  obtain ⟨eb, heb⟩ := hb_hit
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨ea, Finset.mem_univ ea⟩
  have hmax : ((Finset.univ : Finset (Fin m)).image (W.weight i)).max' (hne.image _) = b := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
      exact hhi e
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨eb, Finset.mem_univ eb, heb⟩)
  have hmin : ((Finset.univ : Finset (Fin m)).image (W.weight i)).min' (hne.image _) = a := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨ea, Finset.mem_univ ea, hea⟩)
    · refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
      exact hlo e
  unfold bivaluedEps
  rw [dite_eq_left hne]
  dsimp only
  rw [hmax, hmin, ite_eq_left hb_pos, ite_eq_left hab]

theorem normalizeBivalued_bundleVal (W : AdditiveValuation n m R) (i : Fin n)
    (S : Finset (Fin m)) :
    (normalizeBivalued W).bundleVal i S = W.bundleVal i S / bivaluedScale W i := by
  simp only [AdditiveValuation.bundleVal, normalizeBivalued, Finset.sum_div]

/-- Rescaling each agent's cost function by a positive constant preserves chore EFX. -/
theorem isChoreEFX_normalizeBivalued_iff (W : AdditiveValuation n m R)
    (A : BundleAllocation n m) :
    IsChoreEFX (normalizeBivalued W).toMonotoneValuation A ↔
      IsChoreEFX W.toMonotoneValuation A := by
  constructor <;> intro h i j e he
  · have h' := h i j e he
    simp only [AdditiveValuation.toMonotoneValuation_val, normalizeBivalued_bundleVal] at h'
    exact (div_le_div_iff_of_pos_right (bivaluedScale_pos W i)).mp h'
  · simp only [AdditiveValuation.toMonotoneValuation_val, normalizeBivalued_bundleVal]
    exact (div_le_div_iff_of_pos_right (bivaluedScale_pos W i)).mpr (h i j e he)

/-- Any personalized bi-valued cost profile normalizes via `normalizeBivalued` to a normalized
`{ε_i, 1}` bi-valued cost profile. -/
theorem isNormalizedBivalued_normalizeBivalued {W : AdditiveValuation n m R}
    (hbv : IsPersonalizedBivalued W) :
    IsNormalizedBivalued (normalizeBivalued W) (bivaluedEps W) := by
  constructor
  · intro i
    unfold bivaluedEps
    by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
    · rw [dite_eq_left h]
      dsimp only
      split_ifs with hpos hlt
      · refine ⟨div_nonneg ?_ hpos.le, (div_lt_one hpos).mpr hlt⟩
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp
          (((Finset.univ : Finset (Fin m)).image (W.weight i)).min'_mem (h.image _))
        exact he ▸ W.weight_nonneg i e
      · exact ⟨le_rfl, zero_lt_one⟩
      · exact ⟨le_rfl, zero_lt_one⟩
    · rw [dite_eq_right h]
      exact ⟨le_rfl, zero_lt_one⟩
  · intro i e
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨e, Finset.mem_univ e⟩
    set img := (Finset.univ : Finset (Fin m)).image (W.weight i)
    set maxV := img.max' (hne.image _)
    set minV := img.min' (hne.image _)
    have he_mem : W.weight i e ∈ img := Finset.mem_image_of_mem _ (Finset.mem_univ e)
    have hmin_le : minV ≤ W.weight i e := Finset.min'_le img _ he_mem
    have hle_max : W.weight i e ≤ maxV := Finset.le_max' img _ he_mem
    obtain ⟨a, b, ha0, hb0, hab, hvals⟩ := hbv i
    have hmin_mem : minV ∈ img := Finset.min'_mem img (hne.image _)
    have hmax_mem : maxV ∈ img := Finset.max'_mem img (hne.image _)
    obtain ⟨e_min, _, he_min⟩ := Finset.mem_image.mp hmin_mem
    obtain ⟨e_max, _, he_max⟩ := Finset.mem_image.mp hmax_mem
    have hwe_min_or_max : W.weight i e = minV ∨ W.weight i e = maxV := by
      rcases hvals e with h1 | h1 <;> rcases hvals e_min with h2 | h2 <;>
        rcases hvals e_max with h3 | h3
      · exact Or.inl (h1.trans (h2.symm.trans he_min))
      · exact Or.inl (h1.trans (h2.symm.trans he_min))
      · exact Or.inr (h1.trans (h3.symm.trans he_max))
      · have hle1 : b ≤ a := by rw [← h2, he_min]; exact hmin_le.trans (h1.le)
        have hle2 : a ≤ b := by rw [← h3, he_max]; exact (h1.symm.le).trans hle_max
        exact absurd (le_antisymm hle2 hle1) hab
      · have hle1 : a ≤ b := by rw [← h2, he_min]; exact hmin_le.trans (h1.le)
        have hle2 : b ≤ a := by rw [← h3, he_max]; exact (h1.symm.le).trans hle_max
        exact absurd (le_antisymm hle1 hle2) hab
      · exact Or.inr (h1.trans (h3.symm.trans he_max))
      · exact Or.inl (h1.trans (h2.symm.trans he_min))
      · exact Or.inl (h1.trans (h2.symm.trans he_min))
    have hscale : bivaluedScale W i = if 0 < maxV then maxV else 1 := by
      simp only [bivaluedScale, dite_eq_left hne, img, maxV]
    have heps : bivaluedEps W i =
        if 0 < maxV then (if minV < maxV then minV / maxV else 0) else 0 := by
      simp only [bivaluedEps, dite_eq_left hne, img, maxV, minV]
    simp only [normalizeBivalued, hscale, heps]
    by_cases hpos : 0 < maxV
    · simp only [ite_eq_left hpos]
      by_cases hlt : minV < maxV
      · simp only [ite_eq_left hlt]
        rcases hwe_min_or_max with heq | heq
        · exact Or.inl (by rw [heq])
        · exact Or.inr (by rw [heq, div_self (ne_of_gt hpos)])
      · simp only [ite_eq_right hlt]
        have hmin_eq_max : minV = maxV := le_antisymm (hmin_le.trans hle_max) (not_lt.mp hlt)
        have heq : W.weight i e = maxV := le_antisymm hle_max (hmin_eq_max ▸ hmin_le)
        exact Or.inr (by rw [heq, div_self (ne_of_gt hpos)])
    · simp only [ite_eq_right hpos, div_one]
      have h0 : W.weight i e = 0 :=
        le_antisymm (hle_max.trans (not_lt.mp hpos)) (W.weight_nonneg i e)
      exact Or.inl h0

end BivaluedDefs

/-! ### Four chore categories for `n = 3` -/

section FourChoreTypes

variable {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [One R]

/-- Chore `e` is *consistently large* if `c_i(e) = 1` for all `i ∈ Fin 3`. -/
@[expose] def IsConsistentlyLarge (W : AdditiveValuation 3 m R) (e : Fin m) : Prop :=
  ∀ i : Fin 3, W.weight i e = 1

/-- Chore `e` is *consistently small* if `c_i(e) = ε_i` for all `i ∈ Fin 3`. -/
@[expose] def IsConsistentlySmall (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (e : Fin m) : Prop :=
  ∀ i : Fin 3, W.weight i e = ε i

/-- Chore `e` is *large only for agent `i`* if `c_i(e) = 1` and `c_j(e) = ε_j` for all `j ≠ i`. -/
@[expose] def IsLargeOnlyFor (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (i : Fin 3) (e : Fin m) : Prop :=
  W.weight i e = 1 ∧ ∀ j : Fin 3, j ≠ i → W.weight j e = ε j

/-- Chore `e` is *small only for agent `i`* if `c_i(e) = ε_i` and `c_j(e) = 1` for all `j ≠ i`. -/
@[expose] def IsSmallOnlyFor (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (i : Fin 3) (e : Fin m) : Prop :=
  W.weight i e = ε i ∧ ∀ j : Fin 3, j ≠ i → W.weight j e = 1

end FourChoreTypes

/-- Every chore in a normalized 3-agent bi-valued instance falls into one of the four types:
consistently large, consistently small, large only for one agent, or small only for one agent. -/
theorem chore_four_cases {m : ℕ} {R : Type*} [Field R] [LinearOrder R]
    {W : AdditiveValuation 3 m R} {ε : Fin 3 → R} (hnorm : IsNormalizedBivalued W ε) (e : Fin m) :
    IsConsistentlyLarge W e ∨
      IsConsistentlySmall W ε e ∨
      (∃ i : Fin 3, IsLargeOnlyFor W ε i e) ∨
      (∃ i : Fin 3, IsSmallOnlyFor W ε i e) := by
  rcases hnorm.2 0 e with h0 | h0 <;> rcases hnorm.2 1 e with h1 | h1 <;>
    rcases hnorm.2 2 e with h2 | h2
  · right; left; intro i; fin_cases i <;> assumption
  · right; right; left; refine ⟨2, h2, fun j hj => ?_⟩
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd rfl hj
  · right; right; left; refine ⟨1, h1, fun j hj => ?_⟩
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
  · right; right; right; refine ⟨0, h0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  · right; right; left; refine ⟨0, h0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  · right; right; right; refine ⟨1, h1, fun j hj => ?_⟩
    fin_cases j
    · exact h0
    · exact absurd rfl hj
    · exact h2
  · right; right; right; refine ⟨2, h2, fun j hj => ?_⟩
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd rfl hj
  · left; intro i; fin_cases i <;> assumption

/-- Decidability of `IsConsistentlySmall` over linearly ordered additive monoids. -/
private local instance instDecidableIsConsistentlySmall {m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R]
    (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (e : Fin m) :
    Decidable (IsConsistentlySmall W ε e) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, W.weight i e = ε i))

/-- Decidability of `IsLargeOnlyFor` over linearly ordered additive monoids with `1`. -/
private local instance instDecidableIsLargeOnlyFor {m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [One R]
    (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (i : Fin 3) (e : Fin m) :
    Decidable (IsLargeOnlyFor W ε i e) :=
  inferInstanceAs (Decidable (W.weight i e = 1 ∧ ∀ j : Fin 3, j ≠ i → W.weight j e = ε j))

/-- Decidability of `IsSmallOnlyFor` over linearly ordered additive monoids with `1`. -/
private local instance instDecidableIsSmallOnlyFor {m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [One R]
    (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (i : Fin 3) (e : Fin m) :
    Decidable (IsSmallOnlyFor W ε i e) :=
  inferInstanceAs (Decidable (W.weight i e = ε i ∧ ∀ j : Fin 3, j ≠ i → W.weight j e = 1))

/-! ### Helper lemmas for Algorithm 3 -/

section Alg3Helpers

variable {m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Computable permutation of `Fin 3` mapping `0 ↦ a`, `1 ↦ b`, and `2` to the remaining element
when `a ≠ b`. -/
private def permOfTwoFin3 (a b : Fin 3) (hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  let c : Fin 3 :=
    if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
  have hca : c ≠ a := by fin_cases a <;> fin_cases b <;> simp_all [c]
  have hcb : c ≠ b := by fin_cases a <;> fin_cases b <;> simp_all [c]
  let f : Fin 3 → Fin 3 := fun
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  let g : Fin 3 → Fin 3 := fun x =>
    if x = a then 0 else if x = b then 1 else 2
  { toFun := f
    invFun := g
    left_inv := fun x => by
      fin_cases x <;> simp [f, g, hab.symm, hca, hcb]
    right_inv := fun x => by
      fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [f, g, c] }

private theorem permOfTwoFin3_zero (a b : Fin 3) (hab : a ≠ b) :
    permOfTwoFin3 a b hab 0 = a := by rfl

private theorem permOfTwoFin3_one (a b : Fin 3) (hab : a ≠ b) :
    permOfTwoFin3 a b hab 1 = b := by rfl

/-- Computable allocation of a chore set `S` of cardinality at most `3` giving at most one chore
to each of the 3 agents (Line 3 of Algorithm 3). -/
private def allocAtMostThree (S : Finset (Fin m)) (hS : S.card ≤ 3) :
    { A : BundleAllocation 3 m // A.allocatedGoods = S ∧ ∀ i : Fin 3, (A.bundle i).card ≤ 1 } := by
  let L := (List.finRange m).filter (fun e => decide (e ∈ S))
  have hnodup : L.Nodup := (List.nodup_finRange m).filter _
  have hmem : ∀ e : Fin m, e ∈ L ↔ e ∈ S := fun e => by simp [L]
  have hlen : L.length = S.card := by
    have hto : L.toFinset = S := by ext e; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnodup, hto]
  refine ⟨{ bundle := fun i => if h : i.val < L.length then {L[i.val]} else ∅
            pairwiseDisjoint := fun i j hij => by
              dsimp only
              split_ifs with hi hj
              · refine Finset.disjoint_singleton.mpr fun hEq => hij ?_
                exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
              · exact Finset.disjoint_empty_right _
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_left _ }, ?_, ?_⟩
  · ext e
    simp only [BundleAllocation.mem_allocatedGoods]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt
      · rw [Finset.mem_singleton.mp hi]
        exact (hmem _).mp (List.getElem_mem hlt)
      · exact absurd hi (Finset.notMem_empty _)
    · intro he
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hmem e).mpr he)
      refine ⟨⟨idx, by omega⟩, ?_⟩
      rw [dite_eq_left hidx]
      exact Finset.mem_singleton_self _
  · intro i
    dsimp only
    split_ifs <;> simp

omit [IsStrictOrderedRing R] in
/-- In a normalized bi-valued instance, every chore has cost at least `ε i` and at most `1` for
agent `i`. -/
private theorem weight_bounds_of_normalized {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    (hnorm : IsNormalizedBivalued W ε) (i : Fin 3) (e : Fin m) :
    ε i ≤ W.weight i e ∧ W.weight i e ≤ 1 := by
  rcases hnorm.2 i e with h | h
  · exact ⟨h.ge, h ▸ (hnorm.1 i).2.le⟩
  · exact ⟨h ▸ (hnorm.1 i).2.le, h.le⟩

/-- Removing any chore from `insert e T` when `c_i(e) = ε_i` yields cost at most `c_i(T)`. -/
private theorem bundleVal_insert_sdiff_le_of_eps {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    (hnorm : IsNormalizedBivalued W ε) {i : Fin 3} {e : Fin m} (he_eps : W.weight i e = ε i)
    {T : Finset (Fin m)} (he_not : e ∉ T) {f : Fin m} (hf : f ∈ insert e T) :
    W.bundleVal i (insert e T \ {f}) ≤ W.bundleVal i T := by
  rcases Finset.mem_insert.mp hf with rfl | hfT
  · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert he_not]
  · have hwf : W.weight i e ≤ W.weight i f := he_eps ▸ (weight_bounds_of_normalized hnorm i f).1
    have h1 := W.bundleVal_sdiff_singleton_add (i := i) hf
    have h2 := W.bundleVal_insert (i := i) he_not
    have hle : W.bundleVal i (insert e T \ {f}) + W.weight i f ≤
        W.bundleVal i T + W.weight i f := by
      rw [h1, h2]
      exact add_le_add le_rfl hwf
    exact le_of_add_le_add_right hle

omit [IsStrictOrderedRing R] in
/-- If every chore in `T` has cost `1` for agent `i`, then `c_i(T) = (T.card : R)`. -/
private theorem bundleVal_eq_card_of_all_one {W : AdditiveValuation 3 m R} {i : Fin 3}
    {T : Finset (Fin m)} (h1 : ∀ e ∈ T, W.weight i e = 1) :
    W.bundleVal i T = (T.card : R) := by
  simp only [AdditiveValuation.bundleVal, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- Decidable check for Case 1 of Algorithm 3: `e` is consistently small or large only for one
agent. -/
private def isCase1Chore (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (e : Fin m) : Bool :=
  decide (IsConsistentlySmall W ε e ∨ ∃ i : Fin 3, IsLargeOnlyFor W ε i e)

omit [IsStrictOrderedRing R] in
private theorem isCase1Chore_eq_true_iff (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (e : Fin m) :
    isCase1Chore W ε e = true ↔
      IsConsistentlySmall W ε e ∨ ∃ i : Fin 3, IsLargeOnlyFor W ε i e := by
  simp only [isCase1Chore, decide_eq_true_eq]

/-- Decidable check for Case 3 of Algorithm 3: `e` is small only for some agent. -/
private def isSmallOnlyChore (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (e : Fin m) : Bool :=
  decide (∃ i : Fin 3, IsSmallOnlyFor W ε i e)

omit [IsStrictOrderedRing R] in
private theorem isSmallOnlyChore_eq_true_iff (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (e : Fin m) :
    isSmallOnlyChore W ε e = true ↔ ∃ i : Fin 3, IsSmallOnlyFor W ε i e := by
  simp only [isSmallOnlyChore, decide_eq_true_eq]

/-- Computable extraction of an agent `i` for whom `e` is small-only (when one exists). -/
private def smallOnlyAgent (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (e : Fin m) : Fin 3 :=
  let ag := Finset.univ.filter fun i : Fin 3 => decide (IsSmallOnlyFor W ε i e)
  if h : ag.Nonempty then ag.min' h else 0

omit [IsStrictOrderedRing R] in
private theorem smallOnlyAgent_spec {W : AdditiveValuation 3 m R} {ε : Fin 3 → R} {e : Fin m}
    (hex : ∃ i : Fin 3, IsSmallOnlyFor W ε i e) :
    IsSmallOnlyFor W ε (smallOnlyAgent W ε e) e := by
  let ag := Finset.univ.filter fun i : Fin 3 => decide (IsSmallOnlyFor W ε i e)
  have hne : ag.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, decide_eq_true hi⟩⟩
  have hmem : smallOnlyAgent W ε e ∈ ag := by
    change (if h : ag.Nonempty then ag.min' h else 0) ∈ ag
    rw [dite_eq_left hne]
    exact Finset.min'_mem ag hne
  exact of_decide_eq_true (Finset.mem_filter.mp hmem).2

/-- Computable extraction of an agent `b ≠ a` for whom `e'` is small-only (when one exists). -/
private def smallOnlyAgentNe (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (a : Fin 3) (e' : Fin m) : Fin 3 :=
  let ag := Finset.univ.filter fun b : Fin 3 => decide (b ≠ a ∧ IsSmallOnlyFor W ε b e')
  if h : ag.Nonempty then ag.min' h else a

omit [IsStrictOrderedRing R] in
private theorem smallOnlyAgentNe_spec {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    {a : Fin 3} {e' : Fin m} (hex : ∃ b : Fin 3, b ≠ a ∧ IsSmallOnlyFor W ε b e') :
    smallOnlyAgentNe W ε a e' ≠ a ∧ IsSmallOnlyFor W ε (smallOnlyAgentNe W ε a e') e' := by
  let ag := Finset.univ.filter fun b : Fin 3 => decide (b ≠ a ∧ IsSmallOnlyFor W ε b e')
  have hne : ag.Nonempty := by
    obtain ⟨b, hb⟩ := hex
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, decide_eq_true hb⟩⟩
  have hmem : smallOnlyAgentNe W ε a e' ∈ ag := by
    change (if h : ag.Nonempty then ag.min' h else a) ∈ ag
    rw [dite_eq_left hne]
    exact Finset.min'_mem ag hne
  exact of_decide_eq_true (Finset.mem_filter.mp hmem).2

end Alg3Helpers

/-! ### Algorithm 3 and Theorem 5.1 -/

section Algorithm3

variable {m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Recursive body of Algorithm 3 on a chore subset `S ⊆ Fin m`, returning an
allocation of `S` packaged with its allocated-chore invariant `A.allocatedGoods = S`. -/
def alg3Aux (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (S : Finset (Fin m)) :
    { A : BundleAllocation 3 m // A.allocatedGoods = S } :=
  if hcard : S.card ≤ 3 then
    let res := allocAtMostThree S hcard
    ⟨res.1, res.2.1⟩
  else
    let c1 := S.filter fun e => isCase1Chore W ε e = true
    if hc1 : c1.Nonempty then
      -- Case 1: consistently small or large only for one agent
      let e := c1.min' hc1
      have heS : e ∈ S := (Finset.mem_filter.mp (Finset.min'_mem c1 hc1)).1
      have hlt : (S.erase e).card < S.card := Finset.card_erase_lt_of_mem heS
      let recRes := alg3Aux W ε (S.erase e)
      have hnot : e ∉ recRes.1.allocatedGoods := by
        rw [recRes.2]
        exact Finset.notMem_erase e S
      let uStar := alg2InsertSlot W.toMonotoneValuation (by omega) recRes.1 e hnot
      let A' := recRes.1.giveGood uStar e hnot
      ⟨efxFromMatching W.toMonotoneValuation A', by
        rw [efxFromMatching_allocatedGoods, BundleAllocation.allocatedGoods_giveGood,
          recRes.2, Finset.insert_erase heS]⟩
    else
      let c3 := S.filter fun e => isSmallOnlyChore W ε e = true
      if hc3 : c3.Nonempty then
        -- Case 3: small chore `e` only for agent `a`
        let e := c3.min' hc3
        have heS : e ∈ S := (Finset.mem_filter.mp (Finset.min'_mem c3 hc3)).1
        let a := smallOnlyAgent W ε e
        let c3b := (S.erase e).filter fun e' =>
          decide (∃ b : Fin 3, b ≠ a ∧ IsSmallOnlyFor W ε b e') = true
        if hc3b : c3b.Nonempty then
          -- Case 3-2: another small chore `e'` only for agent `b ≠ a`
          let e' := c3b.min' hc3b
          have he'Se : e' ∈ S.erase e := (Finset.mem_filter.mp (Finset.min'_mem c3b hc3b)).1
          have he'S : e' ∈ S := Finset.mem_of_mem_erase he'Se
          have he'ne : e' ≠ e := (Finset.mem_erase.mp he'Se).1
          let b := smallOnlyAgentNe W ε a e'
          let S' := (S.erase e).erase e'
          let σ : Equiv.Perm (Fin 3) :=
            if hba : a ≠ b then orderForLastRounds S'.card (permOfTwoFin3 a b hba)
            else Equiv.refl (Fin 3)
          let A0 := roundRobinChores W (by omega) σ S'
          have hnot_e : e ∉ A0.allocatedGoods := by
            rw [roundRobinChores_allocatedGoods]
            intro hmem
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 rfl
          let A1 := A0.giveGood a e hnot_e
          have hnot_e' : e' ∉ A1.allocatedGoods := by
            rw [BundleAllocation.allocatedGoods_giveGood, roundRobinChores_allocatedGoods,
              Finset.mem_insert]
            push Not
            exact ⟨he'ne, Finset.notMem_erase e' _⟩
          ⟨A1.giveGood b e' hnot_e', by
            rw [BundleAllocation.allocatedGoods_giveGood, BundleAllocation.allocatedGoods_giveGood,
              roundRobinChores_allocatedGoods, Finset.insert_comm,
              Finset.insert_erase he'Se, Finset.insert_erase heS]⟩
        else
          -- Case 3-1: no small chore only for the other two agents in `S \ {e}`
          let S' := S.erase e
          let σ := orderForLastRounds S'.card (Equiv.swap 0 a)
          let A0 := roundRobinChores W (by omega) σ S'
          have hnot_e : e ∉ A0.allocatedGoods := by
            rw [roundRobinChores_allocatedGoods]
            exact Finset.notMem_erase e S
          ⟨A0.giveGood a e hnot_e, by
            rw [BundleAllocation.allocatedGoods_giveGood, roundRobinChores_allocatedGoods,
              Finset.insert_erase heS]⟩
      else
        -- Case 2: all chores in `S` are consistently large
        ⟨roundRobinChores W (by omega) (Equiv.refl (Fin 3)) S,
          roundRobinChores_allocatedGoods W (by omega) _ S⟩
termination_by S.card

/-- Correctness of Case 3-2 of Algorithm 3 (`\label{alg:03}`, Table 3): given `e ∈ S` small only
for `a` and `e' ∈ S \ {e}` small only for `b ≠ a` with `|S| ≥ 4`, running Round-Robin on
`S \ {e, e'}` with `r_a < r_b < r_c` and adding `e` to `a` and `e'` to `b` yields an EFX
allocation. -/
private theorem alg3_case3_2_isChoreEFX {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    (hnorm : IsNormalizedBivalued W ε) {S : Finset (Fin m)} (hcard : ¬ S.card ≤ 3)
    {e e' : Fin m} (heS : e ∈ S) (he'Se : e' ∈ S.erase e)
    {a b : Fin 3} (hab : a ≠ b) (ha_spec : IsSmallOnlyFor W ε a e)
    (hb_spec : IsSmallOnlyFor W ε b e')
    {σ : Equiv.Perm (Fin 3)}
    (hσ : σ = orderForLastRounds ((S.erase e).erase e').card (permOfTwoFin3 a b hab))
    (hnot_e : e ∉ (roundRobinChores W (by omega) σ ((S.erase e).erase e')).allocatedGoods)
    (hnot_e' : e' ∉ ((roundRobinChores W (by omega) σ ((S.erase e).erase e')).giveGood
      a e hnot_e).allocatedGoods) :
    IsChoreEFX W.toMonotoneValuation
      (((roundRobinChores W (by omega) σ ((S.erase e).erase e')).giveGood
        a e hnot_e).giveGood b e' hnot_e') := by
  subst hσ
  let S' := (S.erase e).erase e'
  have hS'_card : 2 ≤ S'.card := by
    rw [Finset.card_erase_of_mem he'Se, Finset.card_erase_of_mem heS]
    omega
  let π := permOfTwoFin3 a b hab
  have hπ0 : π 0 = a := permOfTwoFin3_zero a b hab
  have hπ1 : π 1 = b := permOfTwoFin3_one a b hab
  let c := π 2
  have hca : c ≠ a := hπ0 ▸ π.injective.ne (by decide)
  have hcb : c ≠ b := hπ1 ▸ π.injective.ne (by decide)
  let σ := orderForLastRounds S'.card π
  obtain ⟨hr_ab, hr_bc⟩ := orderForLastRounds_spec hS'_card π
  rw [hπ0, hπ1] at hr_ab
  rw [hπ1] at hr_bc
  have hr_ac : lastRound 3 σ S'.card a < lastRound 3 σ S'.card c := lt_trans hr_ab hr_bc
  let A0 := roundRobinChores W (by omega) σ S'
  have he_not_A0a : e ∉ A0.bundle a := fun hm =>
    hnot_e (BundleAllocation.mem_allocatedGoods.mpr ⟨a, hm⟩)
  have he'_not_A0b : e' ∉ A0.bundle b := fun hm =>
    hnot_e' (BundleAllocation.mem_allocatedGoods.mpr
      ⟨b, by rw [BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hab.symm]; exact hm⟩)
  let AStar := (A0.giveGood a e hnot_e).giveGood b e' hnot_e'
  have hAStar_a : AStar.bundle a = insert e (A0.bundle a) := by
    dsimp only [AStar]
    rw [BundleAllocation.giveGood_bundle_of_ne _ e' hnot_e' hab,
      BundleAllocation.giveGood_bundle_self]
  have hAStar_b : AStar.bundle b = insert e' (A0.bundle b) := by
    dsimp only [AStar]
    rw [BundleAllocation.giveGood_bundle_self,
      BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hab.symm]
  have hAStar_c : AStar.bundle c = A0.bundle c := by
    dsimp only [AStar]
    rw [BundleAllocation.giveGood_bundle_of_ne _ e' hnot_e' hcb,
      BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hca]
  have h_all3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x => by
    have hx : π (π.symm x) = x := Equiv.apply_symm_apply π x
    match h : π.symm x with
    | ⟨0, _⟩ => exact Or.inl (by rw [← hx, h]; exact hπ0)
    | ⟨1, _⟩ => exact Or.inr (Or.inl (by rw [← hx, h]; exact hπ1))
    | ⟨2, _⟩ => exact Or.inr (Or.inr (by rw [← hx, h]; rfl))
  have h_ef1_ab := lemma_ef1 W (by omega) σ S' hab hr_ab
  have h_ef1_ac := lemma_ef1 W (by omega) σ S' hca.symm hr_ac
  have h_ef1_bc := lemma_ef1 W (by omega) σ S' hcb.symm hr_bc
  intro i j f hf
  simp only [AdditiveValuation.toMonotoneValuation_val]
  change W.bundleVal i (AStar.bundle i \ {f}) ≤ W.bundleVal i (AStar.bundle j)
  rcases h_all3 i with hi | hi | hi
  · rw [hi, hAStar_a] at hf ⊢
    have hrem := bundleVal_insert_sdiff_le_of_eps hnorm ha_spec.1 he_not_A0a hf
    rcases h_all3 j with hj | hj | hj
    · rw [hj, hAStar_a]
      exact hrem.trans (W.toMonotoneValuation.mono a (Finset.subset_insert _ _))
    · rw [hj, hAStar_b]
      exact hrem.trans
        (h_ef1_ab.1.trans (W.toMonotoneValuation.mono a (Finset.subset_insert _ _)))
    · rw [hj, hAStar_c]
      exact hrem.trans h_ef1_ac.1
  · rw [hi, hAStar_b] at hf ⊢
    have hrem := bundleVal_insert_sdiff_le_of_eps hnorm hb_spec.1 he'_not_A0b hf
    rcases h_all3 j with hj | hj | hj
    · rw [hj, hAStar_a, W.bundleVal_insert he_not_A0a]
      obtain ⟨g, hg, hgle⟩ := h_ef1_ab.2
      have hwg : W.weight b g ≤ W.weight b e :=
        (weight_bounds_of_normalized hnorm b g).2.trans (ha_spec.2 b hab.symm).ge
      calc W.bundleVal b (insert e' (A0.bundle b) \ {f})
          ≤ W.bundleVal b (A0.bundle b) := hrem
        _ = W.bundleVal b (A0.bundle b \ {g}) + W.weight b g :=
            (W.bundleVal_sdiff_singleton_add hg).symm
        _ ≤ W.bundleVal b (A0.bundle a) + W.weight b e := add_le_add hgle hwg
    · rw [hj, hAStar_b]
      exact hrem.trans (W.toMonotoneValuation.mono b (Finset.subset_insert _ _))
    · rw [hj, hAStar_c]
      exact hrem.trans h_ef1_bc.1
  · rw [hi, hAStar_c] at hf ⊢
    have hrem : W.bundleVal c (A0.bundle c \ {f}) ≤ W.bundleVal c (A0.bundle c) :=
      W.toMonotoneValuation.mono c Finset.sdiff_subset
    rcases h_all3 j with hj | hj | hj
    · rw [hj, hAStar_a, W.bundleVal_insert he_not_A0a]
      obtain ⟨g, hg, hgle⟩ := h_ef1_ac.2
      have hwg : W.weight c g ≤ W.weight c e :=
        (weight_bounds_of_normalized hnorm c g).2.trans (ha_spec.2 c hca).ge
      calc W.bundleVal c (A0.bundle c \ {f})
          ≤ W.bundleVal c (A0.bundle c) := hrem
        _ = W.bundleVal c (A0.bundle c \ {g}) + W.weight c g :=
            (W.bundleVal_sdiff_singleton_add hg).symm
        _ ≤ W.bundleVal c (A0.bundle a) + W.weight c e := add_le_add hgle hwg
    · rw [hj, hAStar_b, W.bundleVal_insert he'_not_A0b]
      obtain ⟨g, hg, hgle⟩ := h_ef1_bc.2
      have hwg : W.weight c g ≤ W.weight c e' :=
        (weight_bounds_of_normalized hnorm c g).2.trans (hb_spec.2 c hcb).ge
      calc W.bundleVal c (A0.bundle c \ {f})
          ≤ W.bundleVal c (A0.bundle c) := hrem
        _ = W.bundleVal c (A0.bundle c \ {g}) + W.weight c g :=
            (W.bundleVal_sdiff_singleton_add hg).symm
        _ ≤ W.bundleVal c (A0.bundle b) + W.weight c e' := add_le_add hgle hwg
    · rw [hj, hAStar_c]
      exact hrem

/-- Correctness of Case 3-1 of Algorithm 3 (`\label{alg:03}`, Table 2): given `e ∈ S` small only
for `a`, `|S| ≥ 4`, and every chore in `S` having cost `1` for both agents `j ≠ a`, running
Round-Robin on `S \ {e}` with `r_a < min(r_b, r_c)` and adding `e` to `a` yields an EFX
allocation. -/
private theorem alg3_case3_1_isChoreEFX {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    (hnorm : IsNormalizedBivalued W ε) {S : Finset (Fin m)} (hcard : ¬ S.card ≤ 3)
    {e : Fin m} (heS : e ∈ S) {a : Fin 3} (ha_spec : IsSmallOnlyFor W ε a e)
    (hother_one : ∀ j : Fin 3, j ≠ a → ∀ x ∈ S, W.weight j x = 1)
    (hnot_e : e ∉ (roundRobinChores W (by omega)
      (orderForLastRounds (S.erase e).card (Equiv.swap 0 a)) (S.erase e)).allocatedGoods) :
    IsChoreEFX W.toMonotoneValuation
      ((roundRobinChores W (by omega)
        (orderForLastRounds (S.erase e).card (Equiv.swap 0 a))
        (S.erase e)).giveGood a e hnot_e) := by
  let S' := S.erase e
  have hS'_card : 2 ≤ S'.card := by
    rw [Finset.card_erase_of_mem heS]
    omega
  let π := Equiv.swap (0 : Fin 3) a
  have hπ0 : π 0 = a := Equiv.swap_apply_left 0 a
  let σ := orderForLastRounds S'.card π
  obtain ⟨hr01, hr12⟩ := orderForLastRounds_spec hS'_card π
  have hr_a : ∀ j : Fin 3, j ≠ a → lastRound 3 σ S'.card a < lastRound 3 σ S'.card j := by
    intro j hja
    have hj : π (π.symm j) = j := Equiv.apply_symm_apply π j
    match h : π.symm j with
    | ⟨0, _⟩ => exact absurd (by rw [← hj, h]; exact hπ0) hja
    | ⟨1, _⟩ => rw [← hj, h, ← hπ0]; exact hr01
    | ⟨2, _⟩ => rw [← hj, h, ← hπ0]; exact lt_trans hr01 hr12
  let A0 := roundRobinChores W (by omega) σ S'
  have he_not_A0a : e ∉ A0.bundle a := fun hm =>
    hnot_e (BundleAllocation.mem_allocatedGoods.mpr ⟨a, hm⟩)
  have hA0_sub : ∀ u : Fin 3, A0.bundle u ⊆ S := fun u x hx =>
    Finset.mem_of_mem_erase <|
      roundRobinChores_allocatedGoods W (by omega) σ S' ▸
        BundleAllocation.mem_allocatedGoods.mpr ⟨u, hx⟩
  intro i j f hf
  simp only [AdditiveValuation.toMonotoneValuation_val]
  by_cases hia : i = a
  · rw [hia, BundleAllocation.giveGood_bundle_self] at hf ⊢
    have hrem := bundleVal_insert_sdiff_le_of_eps hnorm ha_spec.1 he_not_A0a hf
    by_cases hja : j = a
    · rw [hja, BundleAllocation.giveGood_bundle_self]
      exact hrem.trans (W.toMonotoneValuation.mono a (Finset.subset_insert _ _))
    · rw [BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hja]
      exact hrem.trans (lemma_ef1 W (by omega) σ S' (Ne.symm hja) (hr_a j hja)).1
  · rw [BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hia] at hf ⊢
    have hsub_sdiff : A0.bundle i \ {f} ⊆ S := Finset.sdiff_subset.trans (hA0_sub i)
    have hcost_lhs : W.bundleVal i (A0.bundle i \ {f}) = (((A0.bundle i).card - 1 : ℕ) : R) := by
      rw [bundleVal_eq_card_of_all_one (fun x hx => hother_one i hia x (hsub_sdiff hx)),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hf), Finset.card_singleton]
    by_cases hja : j = a
    · rw [hja, BundleAllocation.giveGood_bundle_self]
      have hsub_ins : insert e (A0.bundle a) ⊆ S := Finset.insert_subset_iff.mpr ⟨heS, hA0_sub a⟩
      have hcost_rhs : W.bundleVal i (insert e (A0.bundle a)) =
          (((A0.bundle a).card + 1 : ℕ) : R) := by
        rw [bundleVal_eq_card_of_all_one (fun x hx => hother_one i hia x (hsub_ins hx)),
          Finset.card_insert_of_notMem he_not_A0a]
      rw [hcost_lhs, hcost_rhs]
      have hbal : (A0.bundle i).card ≤ (A0.bundle a).card + 1 :=
        roundRobinChores_card_le_add_one W (by omega) σ S' i a
      exact_mod_cast (by omega : (A0.bundle i).card - 1 ≤ (A0.bundle a).card + 1)
    · rw [BundleAllocation.giveGood_bundle_of_ne A0 e hnot_e hja]
      have hcost_rhs : W.bundleVal i (A0.bundle j) = ((A0.bundle j).card : R) :=
        bundleVal_eq_card_of_all_one (fun x hx => hother_one i hia x (hA0_sub j hx))
      rw [hcost_lhs, hcost_rhs]
      have hbal : (A0.bundle i).card ≤ (A0.bundle j).card + 1 :=
        roundRobinChores_card_le_add_one W (by omega) σ S' i j
      exact_mod_cast (by omega : (A0.bundle i).card - 1 ≤ (A0.bundle j).card)

/-- Inductive correctness of `alg3Aux`: for every normalized bi-valued 3-agent profile `(W, ε)`
and every subset `S ⊆ Fin m`, `(alg3Aux W ε S).1` is an EFX allocation of `S`. -/
theorem alg3Aux_isChoreEFX {W : AdditiveValuation 3 m R} {ε : Fin 3 → R}
    (hnorm : IsNormalizedBivalued W ε) (S : Finset (Fin m)) :
    IsChoreEFX W.toMonotoneValuation (alg3Aux W ε S).1 := by
  induction hn_card : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [alg3Aux]
    by_cases hcard : S.card ≤ 3
    · -- Base case: `|S| ≤ 3`
      rw [dite_eq_left hcard]
      exact isChoreEFX_of_card_le_one W.toMonotoneValuation (allocAtMostThree S hcard).2.2
    · rw [dite_eq_right hcard]
      dsimp only
      set c1 := S.filter fun e => isCase1Chore W ε e = true
      by_cases hc1 : c1.Nonempty
      · -- Case 1: chore `e ∈ S` is consistently small or large only for one agent
        rw [dite_eq_left hc1]
        dsimp only
        let e := c1.min' hc1
        have he_filt := Finset.mem_filter.mp (Finset.min'_mem c1 hc1)
        have heS : e ∈ S := he_filt.1
        have he_type : IsConsistentlySmall W ε e ∨ ∃ i : Fin 3, IsLargeOnlyFor W ε i e :=
          (isCase1Chore_eq_true_iff W ε e).mp he_filt.2
        have hlt : (S.erase e).card < k := hn_card ▸ Finset.card_erase_lt_of_mem heS
        have hEFX_rec : IsChoreEFX W.toMonotoneValuation (alg3Aux W ε (S.erase e)).1 :=
          ih (S.erase e).card hlt (S.erase e) rfl
        have hpm_rec : HasPerfectMatching (efxGraph W.toMonotoneValuation
            (alg3Aux W ε (S.erase e)).1) :=
          hasPerfectMatching_of_isChoreEFX W.toMonotoneValuation hEFX_rec
        have hnot : e ∉ (alg3Aux W ε (S.erase e)).1.allocatedGoods := by
          rw [(alg3Aux W ε (S.erase e)).2]
          exact Finset.notMem_erase e S
        have hex_slot : ∃ u : Fin 3,
            HasPerfectMatching (efxGraph W.toMonotoneValuation
              ((alg3Aux W ε (S.erase e)).1.giveGood u e hnot)) := by
          rcases he_type with hsmall | ⟨i₀, hlarge⟩
          · obtain ⟨X, hX_edge, i, hmin_edge⟩ :=
              exists_perfectMatching_with_efxMinEdge W.toMonotoneValuation (by omega) hpm_rec
            have hmin_chore : ∀ e' ∈ (alg3Aux W ε (S.erase e)).1.allocatedGoods,
                W.weight i e ≤ W.weight i e' := fun e' _ =>
              hsmall i ▸ (weight_bounds_of_normalized hnorm i e').1
            exact ⟨X i, X, fun j => (efxGraph_eq_true_iff _ _ j _).mpr
              (perfectMatching_giveGood_of_efxMinEdge W hX_edge hmin_edge hnot hmin_chore j)⟩
          · have hmin_chore : ∀ j : Fin 3, j ≠ i₀ →
                ∀ e' ∈ (alg3Aux W ε (S.erase e)).1.allocatedGoods, W.weight j e ≤ W.weight j e' :=
              fun j hj e' _ => hlarge.2 j hj ▸ (weight_bounds_of_normalized hnorm j e').1
            exact lemma_add W i₀ hpm_rec hnot hmin_chore
        exact isChoreEFX_efxFromMatching W.toMonotoneValuation
          (alg2InsertSlot_spec W.toMonotoneValuation (by omega) hnot hex_slot)
      · rw [dite_eq_right hc1]
        set c3 := S.filter fun e => isSmallOnlyChore W ε e = true
        by_cases hc3 : c3.Nonempty
        · rw [dite_eq_left hc3]
          let e := c3.min' hc3
          have he_filt := Finset.mem_filter.mp (Finset.min'_mem c3 hc3)
          have heS : e ∈ S := he_filt.1
          have he_small : ∃ i : Fin 3, IsSmallOnlyFor W ε i e :=
            (isSmallOnlyChore_eq_true_iff W ε e).mp he_filt.2
          let a := smallOnlyAgent W ε e
          have ha_spec : IsSmallOnlyFor W ε a e := smallOnlyAgent_spec he_small
          let c3b := (S.erase e).filter fun e' =>
            decide (∃ b : Fin 3, b ≠ a ∧ IsSmallOnlyFor W ε b e') = true
          by_cases hc3b : c3b.Nonempty
          · -- Case 3-2
            rw [dite_eq_left hc3b]
            let e' := c3b.min' hc3b
            have he'_filt := Finset.mem_filter.mp (Finset.min'_mem c3b hc3b)
            have he'Se : e' ∈ S.erase e := he'_filt.1
            have he'_small : ∃ b : Fin 3, b ≠ a ∧ IsSmallOnlyFor W ε b e' :=
              of_decide_eq_true he'_filt.2
            let b := smallOnlyAgentNe W ε a e'
            have hb_spec : b ≠ a ∧ IsSmallOnlyFor W ε b e' := smallOnlyAgentNe_spec he'_small
            have hab : a ≠ b := hb_spec.1.symm
            have hσ_eq : (if hba : a ≠ b then
                orderForLastRounds ((S.erase e).erase e').card (permOfTwoFin3 a b hba)
                else Equiv.refl (Fin 3)) =
                orderForLastRounds ((S.erase e).erase e').card (permOfTwoFin3 a b hab) :=
              dite_eq_left hab
            dsimp only
            exact alg3_case3_2_isChoreEFX hnorm hcard heS he'Se hab ha_spec hb_spec.2 hσ_eq _ _
          · -- Case 3-1
            rw [dite_eq_right hc3b]
            have hother_one : ∀ j : Fin 3, j ≠ a → ∀ x ∈ S, W.weight j x = 1 := by
              intro j hja x hxS
              by_cases hxe : x = e
              · exact hxe ▸ ha_spec.2 j hja
              · have hxSe : x ∈ S.erase e := Finset.mem_erase.mpr ⟨hxe, hxS⟩
                have hnot_c1 :
                    ¬ (IsConsistentlySmall W ε x ∨ ∃ i : Fin 3, IsLargeOnlyFor W ε i x) := by
                  intro h
                  apply hc1
                  exact ⟨x, Finset.mem_filter.mpr ⟨hxS, (isCase1Chore_eq_true_iff W ε x).mpr h⟩⟩
                rcases chore_four_cases hnorm x with hlarge | hsmall | hlo | ⟨i, his⟩
                · exact hlarge j
                · exact (hnot_c1 (Or.inl hsmall)).elim
                · exact (hnot_c1 (Or.inr hlo)).elim
                · have hia : i = a := by
                    by_contra hne
                    apply hc3b
                    exact ⟨x, Finset.mem_filter.mpr ⟨hxSe, decide_eq_true ⟨i, hne, his⟩⟩⟩
                  exact his.2 j (hia ▸ hja)
            exact alg3_case3_1_isChoreEFX hnorm hcard heS ha_spec hother_one
              (by rw [roundRobinChores_allocatedGoods]; exact Finset.notMem_erase e S)
        · -- Case 2: all chores in `S` are consistently large
          rw [dite_eq_right hc3]
          have hall_one : ∀ x ∈ S, ∀ i : Fin 3, W.weight i x = 1 := by
            intro x hxS i
            have hnot_c1 :
                ¬ (IsConsistentlySmall W ε x ∨ ∃ j : Fin 3, IsLargeOnlyFor W ε j x) := by
              intro h
              apply hc1
              exact ⟨x, Finset.mem_filter.mpr ⟨hxS, (isCase1Chore_eq_true_iff W ε x).mpr h⟩⟩
            have hnot_c3 : ¬ (∃ j : Fin 3, IsSmallOnlyFor W ε j x) := by
              intro h
              apply hc3
              exact ⟨x, Finset.mem_filter.mpr ⟨hxS, (isSmallOnlyChore_eq_true_iff W ε x).mpr h⟩⟩
            rcases chore_four_cases hnorm x with hlarge | hsmall | hlo | hso
            · exact hlarge i
            · exact (hnot_c1 (Or.inl hsmall)).elim
            · exact (hnot_c1 (Or.inr hlo)).elim
            · exact (hnot_c3 hso).elim
          let A0 := roundRobinChores W (by omega) (Equiv.refl (Fin 3)) S
          have hA0_sub : ∀ u : Fin 3, A0.bundle u ⊆ S := fun u x hx =>
            roundRobinChores_allocatedGoods W (by omega) (Equiv.refl (Fin 3)) S ▸
              BundleAllocation.mem_allocatedGoods.mpr ⟨u, hx⟩
          intro i j f hf
          simp only [AdditiveValuation.toMonotoneValuation_val]
          have hcost_lhs :
              W.bundleVal i (A0.bundle i \ {f}) = (((A0.bundle i).card - 1 : ℕ) : R) := by
            rw [bundleVal_eq_card_of_all_one
              (fun x hx => hall_one x (Finset.sdiff_subset.trans (hA0_sub i) hx) i),
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hf),
              Finset.card_singleton]
          have hcost_rhs : W.bundleVal i (A0.bundle j) = ((A0.bundle j).card : R) :=
            bundleVal_eq_card_of_all_one (fun x hx => hall_one x (hA0_sub j hx) i)
          rw [hcost_lhs, hcost_rhs]
          have hbal : (A0.bundle i).card ≤ (A0.bundle j).card + 1 :=
            roundRobinChores_card_le_add_one W (by omega) (Equiv.refl (Fin 3)) S i j
          exact_mod_cast (by omega : (A0.bundle i).card - 1 ≤ (A0.bundle j).card)

/-- **Algorithm 3**: computes a complete EFX allocation for `n = 3` agents with
personalized bi-valued additive cost functions by normalizing via `normalizeBivalued` and running
`alg3Aux` on `Finset.univ`. -/
def alg3 (W : AdditiveValuation 3 m R) : BundleAllocation 3 m :=
  (alg3Aux (normalizeBivalued W) (bivaluedEps W) Finset.univ).1

/-- **Theorem 5.1 (algorithm correctness)**: for any 3-agent personalized
bi-valued cost profile `W`, `alg3 W` returns a complete EFX allocation. -/
theorem alg3_isComplete_and_isChoreEFX {W : AdditiveValuation 3 m R}
    (hbv : IsPersonalizedBivalued W) :
    (alg3 W).IsComplete ∧ IsChoreEFX W.toMonotoneValuation (alg3 W) := by
  have hnorm := isNormalizedBivalued_normalizeBivalued hbv
  refine ⟨?_, ?_⟩
  · rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ, alg3]
    exact (alg3Aux (normalizeBivalued W) (bivaluedEps W) Finset.univ).2
  · exact (isChoreEFX_normalizeBivalued_iff W (alg3 W)).mp (alg3Aux_isChoreEFX hnorm Finset.univ)

/-- **Theorem 5.1 / Result 1.3 (existence)**:
there exists a complete EFX allocation of chores whenever `n = 3` and each agent has a
personalized bi-valued additive cost function. -/
theorem exists_isChoreEFX_of_personalizedBivalued {W : AdditiveValuation 3 m R}
    (hbv : IsPersonalizedBivalued W) :
    ∃ A : BundleAllocation 3 m, A.IsComplete ∧ IsChoreEFX W.toMonotoneValuation A :=
  ⟨alg3 W, alg3_isComplete_and_isChoreEFX hbv⟩

/-! ### Polynomial-time complexity of Algorithm 3 -/

/-- Constant upper bound on `matchingWork` for `3 × 3` EFX-graphs. -/
@[expose] def matchBound3 : ℕ :=
  ((2 + 2 * 3) ^ 2 * (3 + 1) + 1) * (2 + 2 * 3) ^ 2 + 3 * 3

/-- Timed recursive work of `alg3Aux` in `TimeM ℕ`, charging each scan, `3 × 3` matching test,
`efxFromMatchingTimed`, and `roundRobinChoresTimed` call. -/
private def alg3AuxWork (W : AdditiveValuation 3 m R) (ε : Fin 3 → R) (S : Finset (Fin m)) : ℕ :=
  if _hcard : S.card ≤ 3 then
    S.card + 3
  else
    let c1 := S.filter fun e => isCase1Chore W ε e = true
    if hc1 : c1.Nonempty then
      let e := c1.min' hc1
      have heS : e ∈ S := (Finset.mem_filter.mp (Finset.min'_mem c1 hc1)).1
      have _hlt : (S.erase e).card < S.card := Finset.card_erase_lt_of_mem heS
      let recRes := alg3Aux W ε (S.erase e)
      have hnot : e ∉ recRes.1.allocatedGoods := by
        rw [recRes.2]
        exact Finset.notMem_erase e S
      let testWork := ∑ u : Fin 3,
        (9 * (m + 3) + matchingWork (efxGraph W.toMonotoneValuation (recRes.1.giveGood u e hnot)))
      let uStar := alg2InsertSlot W.toMonotoneValuation (by omega) recRes.1 e hnot
      let finalWork :=
        (efxFromMatchingTimed W.toMonotoneValuation (recRes.1.giveGood uStar e hnot)).time
      S.card + alg3AuxWork W ε (S.erase e) + testWork + finalWork
    else
      let c3 := S.filter fun e => isSmallOnlyChore W ε e = true
      if hc3 : c3.Nonempty then
        let e := c3.min' hc3
        let a := smallOnlyAgent W ε e
        let c3b := (S.erase e).filter fun e' =>
          decide (∃ b : Fin 3, b ≠ a ∧ IsSmallOnlyFor W ε b e') = true
        if _hc3b : c3b.Nonempty then
          2 * S.card + S.card * (S.card + 1) + 2
        else
          2 * S.card + S.card * (S.card + 1) + 1
      else
        2 * S.card + S.card * (S.card + 1)
termination_by S.card

private theorem alg3AuxWork_le (W : AdditiveValuation 3 m R) (ε : Fin 3 → R)
    (S : Finset (Fin m)) :
    alg3AuxWork W ε S ≤
      S.card * (m + 4 * (9 * (m + 3) + matchBound3) + 3) + (2 * m + m * (m + 1) + 5) := by
  induction hn_card : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have hS_le : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    have hmul : S.card * (S.card + 1) ≤ m * (m + 1) :=
      Nat.mul_le_mul hS_le (Nat.add_le_add_right hS_le 1)
    rw [alg3AuxWork]
    by_cases hcard : S.card ≤ 3
    · rw [dite_eq_left hcard]
      omega
    · rw [dite_eq_right hcard]
      dsimp only
      set c1 := S.filter fun e => isCase1Chore W ε e = true
      by_cases hc1 : c1.Nonempty
      · rw [dite_eq_left hc1]
        set e := c1.min' hc1
        have heS : e ∈ S := (Finset.mem_filter.mp (Finset.min'_mem c1 hc1)).1
        have hcard_erase : (S.erase e).card + 1 = S.card := by
          rw [Finset.card_erase_of_mem heS]
          have := Finset.card_pos.mpr ⟨e, heS⟩
          omega
        have hrec := ih (S.erase e).card (by omega) (S.erase e) rfl
        set recRes := alg3Aux W ε (S.erase e)
        have hnot : e ∉ recRes.1.allocatedGoods := by
          rw [recRes.2]
          exact Finset.notMem_erase e S
        have htest :
            (∑ u : Fin 3,
              (9 * (m + 3) + matchingWork (efxGraph W.toMonotoneValuation
                (recRes.1.giveGood u e hnot)))) ≤
              3 * (9 * (m + 3) + matchBound3) := by
          calc _ ≤ ∑ _u : Fin 3, (9 * (m + 3) + matchBound3) :=
                Finset.sum_le_sum fun u _ => Nat.add_le_add_left (matchingWork_le _) _
            _ = 3 * (9 * (m + 3) + matchBound3) := by simp
        set uStar := alg2InsertSlot W.toMonotoneValuation (by omega) recRes.1 e hnot
        have hfinal :
            (efxFromMatchingTimed W.toMonotoneValuation (recRes.1.giveGood uStar e hnot)).time ≤
              9 * (m + 3) + matchBound3 + 3 :=
          efxFromMatchingTimed_time_le W.toMonotoneValuation (recRes.1.giveGood uStar e hnot)
        have hmul_step :
            (S.erase e).card * (m + 4 * (9 * (m + 3) + matchBound3) + 3) +
                (m + 4 * (9 * (m + 3) + matchBound3) + 3) =
              S.card * (m + 4 * (9 * (m + 3) + matchBound3) + 3) := by
          rw [← Nat.add_one_mul, hcard_erase]
        change S.card + alg3AuxWork W ε (S.erase e) +
            (∑ u : Fin 3,
              (9 * (m + 3) + matchingWork (efxGraph W.toMonotoneValuation
                (recRes.1.giveGood u e hnot)))) +
            (efxFromMatchingTimed W.toMonotoneValuation (recRes.1.giveGood uStar e hnot)).time ≤
          k * (m + 4 * (9 * (m + 3) + matchBound3) + 3) + (2 * m + m * (m + 1) + 5)
        rw [← hn_card]
        omega
      · rw [dite_eq_right hc1]
        set c3 := S.filter fun e => isSmallOnlyChore W ε e = true
        by_cases hc3 : c3.Nonempty
        · rw [dite_eq_left hc3]
          split_ifs <;> omega
        · rw [dite_eq_right hc3]
          omega

/-- Timed version of Algorithm 3 in `TimeM ℕ`:
charges `3 * (2 * m + 1)` for per-agent normalization plus `alg3AuxWork` for the recursive
execution. -/
def alg3Timed (W : AdditiveValuation 3 m R) : TimeM ℕ (BundleAllocation 3 m) :=
  ⟨alg3 W, 3 * (2 * m + 1) + alg3AuxWork (normalizeBivalued W) (bivaluedEps W) Finset.univ⟩

/-- **Theorem 5.1 (algorithmic + polynomial time)**:
`alg3Timed W` computes a complete EFX allocation for any 3-agent personalized bi-valued instance
in `O(m²)` time in the arithmetic/comparison model backed by `bipartiteMatching`. -/
theorem alg3Timed_spec {W : AdditiveValuation 3 m R} (hbv : IsPersonalizedBivalued W) :
    let res := alg3Timed W
    res.ret.IsComplete ∧
      IsChoreEFX W.toMonotoneValuation res.ret ∧
      res.time ≤
        3 * (2 * m + 1) +
          (m * (m + 4 * (9 * (m + 3) + matchBound3) + 3) + (2 * m + m * (m + 1) + 5)) := by
  have hcorr := alg3_isComplete_and_isChoreEFX hbv
  refine ⟨hcorr.1, hcorr.2, ?_⟩
  dsimp only [alg3Timed]
  have hwork := alg3AuxWork_le (normalizeBivalued W) (bivaluedEps W) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hwork
  omega

end Algorithm3

end Papers.arxiv_2305_04168
