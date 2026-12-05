module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushagra Chatterjee, Biswadeep Sen, Yuhao
   Wang, "Online fair division with arbitrary entitlements", arXiv:2304.08864,
   https://arxiv.org/abs/2304.08864. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08864.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ex-Ante Envy-Freeness of Balanced LIKE with `0/1` Utilities

Proves that the equal-entitlement Balanced LIKE mechanism is ex-ante envy-free for every
number of agents `n`, every number of items `m`, and every `0/1` additive valuation profile
(`main.tex:484-486`, Theorem 6, originally from Aleksandrov et al., IJCAI 2015).

The proof decomposes the round-`k` distribution over bundle-count vectors into a nonnegative
combination of three elementary atoms for any fixed pair of distinct agents `(i, j)`:
1. Point masses `δ_c` with `c j ≤ c i` (carrying potential cost `c i - c j`);
2. Symmetric `(i, j)`-swapped pairs `(δ_c + δ_{swap c}) / 2` with `c i = c j + 1` (cost `0`);
3. Point masses `δ_c` with `c i < c j` (cost `0`).

Each round preserves this cone while ensuring the expected net advantage `E[u_i(A_i) - u_i(A_j)]`
stays at least the total potential cost (which is nonnegative).

## Main results

* `Papers.arxiv_2304_08864.balancedLike_isExAnteEnvyFree` (Theorem 6, ex-ante part,
  `main.tex:484-486`): Balanced LIKE is ex-ante envy-free for all `n, m` and `0/1` utilities.
* `Papers.arxiv_2304_08864.weightedBalancedLike_isExAnteWeightedEnvyFree_of_equal`: Weighted
  Balanced LIKE is ex-ante weighted envy-free whenever all entitlements are equal.
-/

public section

namespace Papers.arxiv_2304_08864

open Cslib.GameTheory.FairDivision.Indivisible
open scoped BigOperators

section ConeProof

variable {n : ℕ}

/-- Increment coordinate `l` of a count vector `c` by `1`. -/
private def incC (c : Fin n → ℕ) (l : Fin n) : Fin n → ℕ :=
  fun a ↦ c a + if l = a then 1 else 0

private theorem incC_self (c : Fin n → ℕ) (l : Fin n) : incC c l l = c l + 1 := by
  simp [incC]

private theorem incC_ne (c : Fin n → ℕ) {l a : Fin n} (h : l ≠ a) : incC c l a = c a := by
  simp [incC, h]

/-- Swap coordinates `i` and `j` of a count vector `c`. -/
private def swapC (i j : Fin n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun a ↦ c (Equiv.swap i j a)

private theorem swapC_left (i j : Fin n) (c : Fin n → ℕ) : swapC i j c i = c j := by
  simp [swapC]

private theorem swapC_right (i j : Fin n) (c : Fin n → ℕ) : swapC i j c j = c i := by
  simp [swapC]

private theorem swapC_other {i j r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) (c : Fin n → ℕ) :
    swapC i j c r = c r := by
  simp [swapC, Equiv.swap_apply_of_ne_of_ne hri hrj]

private theorem swapC_incC (i j : Fin n) (c : Fin n → ℕ) (l : Fin n) :
    swapC i j (incC c l) = incC (swapC i j c) (Equiv.swap i j l) := by
  funext a
  simp only [swapC, incC]
  congr 1
  by_cases h : l = Equiv.swap i j a
  · subst h
    simp
  · have h' : Equiv.swap i j l ≠ a := fun heq ↦ h (by rw [← heq, Equiv.swap_apply_self])
    simp [h, h']

private theorem incC_eq_swapC_incC_of_eq {i j : Fin n} (c : Fin n → ℕ) (hc : c i = c j) :
    incC c j = swapC i j (incC c i) := by
  funext a
  by_cases hai : a = i
  · subst hai
    simp only [swapC, incC, Equiv.swap_apply_left, hc]
    by_cases h : j = a <;> simp [h, eq_comm]
  · by_cases haj : a = j
    · subst haj
      simp [swapC, incC, hc]
    · simp [swapC, incC, Equiv.swap_apply_of_ne_of_ne hai haj, Ne.symm hai, Ne.symm haj]

/-- Minimum-count bidders in `B` under equal entitlements. -/
private noncomputable def eqMinBidders (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    Finset (Fin n) :=
  minLoadBidders (Entitlements.equal n) c B hB

private theorem mem_eqMinBidders_iff (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty)
    (l : Fin n) :
    l ∈ eqMinBidders c B hB ↔ l ∈ B ∧ ∀ r ∈ B, c l ≤ c r := by
  rw [eqMinBidders, mem_minLoadBidders_iff]
  simp only [Entitlements.equal_weight, div_one, Nat.cast_le]

private theorem eqMinBidders_nonempty (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    (eqMinBidders c B hB).Nonempty :=
  minLoadBidders_nonempty _ _ _ _

private theorem eqMinBidders_subset (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    eqMinBidders c B hB ⊆ B :=
  minLoadBidders_subset _ _ _ _

private theorem eqMinBidders_card_pos (c : Fin n → ℕ) (B : Finset (Fin n)) (hB : B.Nonempty) :
    0 < ((eqMinBidders c B hB).card : ℝ) :=
  Nat.cast_pos.2 (Finset.card_pos.2 (eqMinBidders_nonempty c B hB))

/-- One-step expectation operator for equal-entitlement Balanced LIKE on test functions
`f : (Fin n → ℕ) → ℝ`. -/
private noncomputable def stepExpect (c : Fin n → ℕ) (B : Finset (Fin n))
    (f : (Fin n → ℕ) → ℝ) : ℝ :=
  ∑ o : Option (Fin n),
    (weightedBalancedLikeStepPMF (Entitlements.equal n) c B o).toReal *
      f (fun a ↦ c a + if o = some a then 1 else 0)

private theorem stepExpect_empty (c : Fin n → ℕ) (f : (Fin n → ℕ) → ℝ) :
    stepExpect c ∅ f = f c := by
  rw [stepExpect, Fintype.sum_option, weightedBalancedLikeStepPMF_empty]
  simp

private theorem stepExpect_nonempty (c : Fin n → ℕ) {B : Finset (Fin n)} (hB : B.Nonempty)
    (f : (Fin n → ℕ) → ℝ) :
    stepExpect c B f =
      ∑ l ∈ eqMinBidders c B hB, ((eqMinBidders c B hB).card : ℝ)⁻¹ * f (incC c l) := by
  rw [stepExpect, Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none _ _ hB]
  simp only [ENNReal.toReal_zero, zero_mul, zero_add]
  have hterm : ∀ l : Fin n,
      (weightedBalancedLikeStepPMF (Entitlements.equal n) c B (some l)).toReal *
        f (fun a ↦ c a + if some l = some a then 1 else 0) =
      if l ∈ eqMinBidders c B hB then
        ((eqMinBidders c B hB).card : ℝ)⁻¹ * f (incC c l)
      else 0 := by
    intro l
    rw [weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ hB l]
    simp only [Option.some.injEq]
    change (if l ∈ eqMinBidders c B hB then ((eqMinBidders c B hB).card : ℝ)⁻¹ else 0) *
      f (incC c l) = _
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Expected single-round net utility change `P(i wins | c) - P(j wins | c)` (if `i ∈ B`, else `0`).
-/
private noncomputable def stepDelta (i j : Fin n) (B : Finset (Fin n)) (c : Fin n → ℕ) : ℝ :=
  if i ∈ B then
    (weightedBalancedLikeStepPMF (Entitlements.equal n) c B (some i)).toReal -
      (weightedBalancedLikeStepPMF (Entitlements.equal n) c B (some j)).toReal
  else 0

private theorem stepDelta_of_not_mem {i j : Fin n} {B : Finset (Fin n)} (hi : i ∉ B)
    (c : Fin n → ℕ) :
    stepDelta i j B c = 0 := by
  simp [stepDelta, hi]

private theorem stepDelta_of_mem {i j : Fin n} {B : Finset (Fin n)} (hi : i ∈ B)
    (c : Fin n → ℕ) :
    stepDelta i j B c =
      (if i ∈ eqMinBidders c B ⟨i, hi⟩ then ((eqMinBidders c B ⟨i, hi⟩).card : ℝ)⁻¹ else 0) -
      (if j ∈ eqMinBidders c B ⟨i, hi⟩ then ((eqMinBidders c B ⟨i, hi⟩).card : ℝ)⁻¹ else 0) := by
  rw [stepDelta, ite_eq_left hi,
    weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ ⟨i, hi⟩ i,
    weightedBalancedLikeStepPMF_apply_some_toReal _ _ _ ⟨i, hi⟩ j]
  rfl

/-- Elementary cone atoms for a fixed pair of agents `(i, j)`. -/
private inductive Atom (i j : Fin n) where
  | ge (c : Fin n → ℕ) (h : c j ≤ c i)
  | pair (c : Fin n → ℕ) (h : c i = c j + 1)
  | lt (c : Fin n → ℕ) (h : c i < c j)

private noncomputable def atomExpect {i j : Fin n} : Atom i j → ((Fin n → ℕ) → ℝ) → ℝ
  | .ge c _, f => f c
  | .pair c _, f => (1 / 2 : ℝ) * f c + (1 / 2 : ℝ) * f (swapC i j c)
  | .lt c _, f => f c

private def atomCost {i j : Fin n} : Atom i j → ℝ
  | .ge c _ => ((c i - c j : ℕ) : ℝ)
  | .pair _ _ => 0
  | .lt _ _ => 0

private theorem atomCost_nonneg {i j : Fin n} (a : Atom i j) : 0 ≤ atomCost a := by
  cases a <;> simp [atomCost]

private noncomputable def atomDelta {i j : Fin n} (B : Finset (Fin n)) : Atom i j → ℝ
  | .ge c _ => stepDelta i j B c
  | .pair c _ => (1 / 2 : ℝ) * stepDelta i j B c + (1 / 2 : ℝ) * stepDelta i j B (swapC i j c)
  | .lt c _ => stepDelta i j B c

private noncomputable def listExpect {i j : Fin n} (L : List (ℝ × Atom i j))
    (f : (Fin n → ℕ) → ℝ) : ℝ :=
  (L.map fun p ↦ p.1 * atomExpect p.2 f).sum

private def listCost {i j : Fin n} (L : List (ℝ × Atom i j)) : ℝ :=
  (L.map fun p ↦ p.1 * atomCost p.2).sum

private noncomputable def listDelta {i j : Fin n} (B : Finset (Fin n))
    (L : List (ℝ × Atom i j)) : ℝ :=
  (L.map fun p ↦ p.1 * atomDelta B p.2).sum

private def listNonneg {i j : Fin n} (L : List (ℝ × Atom i j)) : Prop :=
  ∀ p ∈ L, 0 ≤ p.1

private theorem listCost_nonneg {i j : Fin n} {L : List (ℝ × Atom i j)} (hL : listNonneg L) :
    0 ≤ listCost L := by
  induction L with
  | nil => simp [listCost]
  | cons hd tl ih =>
    simp only [listCost, List.map_cons, List.sum_cons]
    have hhd : 0 ≤ hd.1 := hL hd (by simp)
    have htl : listNonneg tl := fun p hp ↦ hL p (by simp [hp])
    exact add_nonneg (mul_nonneg hhd (atomCost_nonneg hd.2)) (ih htl)

private theorem listExpect_append {i j : Fin n} (L₁ L₂ : List (ℝ × Atom i j))
    (f : (Fin n → ℕ) → ℝ) :
    listExpect (L₁ ++ L₂) f = listExpect L₁ f + listExpect L₂ f := by
  simp [listExpect]

private theorem listCost_append {i j : Fin n} (L₁ L₂ : List (ℝ × Atom i j)) :
    listCost (L₁ ++ L₂) = listCost L₁ + listCost L₂ := by
  simp [listCost]

private theorem listExpect_finset {α : Type*} {i j : Fin n} (s : Finset α)
    (g : α → ℝ × Atom i j) (f : (Fin n → ℕ) → ℝ) :
    listExpect (s.toList.map g) f = ∑ x ∈ s, (g x).1 * atomExpect (g x).2 f := by
  rw [listExpect, List.map_map]
  change ((s.toList : Multiset α).map fun x ↦ (g x).1 * atomExpect (g x).2 f).sum = _
  rw [Finset.coe_toList]
  rfl

private theorem listCost_finset {α : Type*} {i j : Fin n} (s : Finset α)
    (g : α → ℝ × Atom i j) :
    listCost (s.toList.map g) = ∑ x ∈ s, (g x).1 * atomCost (g x).2 := by
  rw [listCost, List.map_map]
  change ((s.toList : Multiset α).map fun x ↦ (g x).1 * atomCost (g x).2).sum = _
  rw [Finset.coe_toList]
  rfl

/-- Symmetry of `eqMinBidders` when `B` is invariant under `Equiv.swap i j`. -/
private theorem mem_eqMinBidders_swapC_iff {i j : Fin n} {B : Finset (Fin n)} (hB : B.Nonempty)
    (hinv : ∀ r : Fin n, Equiv.swap i j r ∈ B ↔ r ∈ B) (c : Fin n → ℕ) (l : Fin n) :
    l ∈ eqMinBidders (swapC i j c) B hB ↔ Equiv.swap i j l ∈ eqMinBidders c B hB := by
  rw [mem_eqMinBidders_iff, mem_eqMinBidders_iff, hinv l]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h r hr
    have h' := h (Equiv.swap i j r) ((hinv r).2 hr)
    simpa [swapC] using h'
  · intro h r hr
    exact h (Equiv.swap i j r) ((hinv r).2 hr)

private theorem card_eqMinBidders_swapC {i j : Fin n} {B : Finset (Fin n)} (hB : B.Nonempty)
    (hinv : ∀ r : Fin n, Equiv.swap i j r ∈ B ↔ r ∈ B) (c : Fin n → ℕ) :
    (eqMinBidders (swapC i j c) B hB).card = (eqMinBidders c B hB).card := by
  refine Finset.card_bij (fun l _ ↦ Equiv.swap i j l)
    (fun l hl ↦ (mem_eqMinBidders_swapC_iff hB hinv c l).1 hl)
    (fun l₁ _ l₂ _ h ↦ (Equiv.swap i j).injective h)
    (fun l hl ↦ ⟨Equiv.swap i j l,
      (mem_eqMinBidders_swapC_iff hB hinv c (Equiv.swap i j l)).2 (by simpa using hl),
      by simp⟩)

/-- Helper: given `B` with `x ∈ B` and `y ∉ B`, compare `eqMinBidders` on `c` vs `swapC i j c`
where `c x = a + 1` and `c y = a` (or vice versa). -/
private theorem sum_inv_card_eq_one {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ∑ _x ∈ s, (s.card : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs))]

/-- Result bundle for a single-atom cone transition, proving nonnegativity, exact distribution
pushforward, and the potential-cost inequality simultaneously. -/
private structure AtomStep {i j : Fin n} (B : Finset (Fin n)) (a : Atom i j) where
  out : List (ℝ × Atom i j)
  nonneg : listNonneg out
  expect_eq : ∀ f : (Fin n → ℕ) → ℝ, listExpect out f = atomExpect a (fun c ↦ stepExpect c B f)
  cost_le : listCost out - atomCost a ≤ atomDelta B a

/-- Case 1: `B = ∅` (identity transition for every atom). -/
private noncomputable def stepAtomEmpty {i j : Fin n} (a : Atom i j) :
    AtomStep (∅ : Finset (Fin n)) a where
  out := [(1, a)]
  nonneg := by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; norm_num
  expect_eq := fun f ↦ by
    cases a <;> simp [listExpect, atomExpect, stepExpect_empty]
  cost_le := by
    cases a <;> simp [listCost, atomDelta, stepDelta]

/-- Case 2: `Atom.ge c hji` (`c j ≤ c i`) with `hB : B.Nonempty`. -/
private noncomputable def stepAtomGe {i j : Fin n} (hij : i ≠ j) {B : Finset (Fin n)}
    (hB : B.Nonempty) (c : Fin n → ℕ) (hji : c j ≤ c i) :
    AtomStep B (Atom.ge c hji) := by
  let M := eqMinBidders c B hB
  let p : ℝ := (M.card : ℝ)⁻¹
  have hp : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
  have hMne : M.Nonempty := eqMinBidders_nonempty c B hB
  have hMpos : 0 < (M.card : ℝ) := eqMinBidders_card_pos c B hB
  by_cases hgt : c j < c i
  · -- Strict inequality `c j < c i`: every successor `incC c l` still has `c' j ≤ c' i`
    have hsucc_ge : ∀ l ∈ M, incC c l j ≤ incC c l i := fun l _ ↦ by
      by_cases hli : l = i
      · subst hli; rw [incC_self, incC_ne _ hij]; omega
      · by_cases hlj : l = j
        · subst hlj; rw [incC_self, incC_ne _ hij.symm]; omega
        · rw [incC_ne _ hli, incC_ne _ hlj]; omega
    let out : List (ℝ × Atom i j) :=
      M.attach.toList.map fun x ↦ (p, Atom.ge (incC c x.1) (hsucc_ge x.1 x.2))
    refine ⟨out, ?_, ?_, ?_⟩
    · intro q hq
      simp only [out, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩
      exact hp
    · intro f
      simp only [out, listExpect_finset, atomExpect, stepExpect_nonempty c hB]
      exact Finset.sum_attach (s := M) (fun l ↦ p * f (incC c l))
    · simp only [out, listCost_finset, atomCost, atomDelta]
      rw [Finset.sum_attach (s := M) (f := fun l ↦ p * ((incC c l i - incC c l j : ℕ) : ℝ))]
      have hcost_base : ((c i - c j : ℕ) : ℝ) = ∑ _l ∈ M, p * ((c i - c j : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, sum_inv_card_eq_one M hMne, one_mul]
      rw [hcost_base, ← Finset.sum_sub_distrib]
      have hterm : ∀ l ∈ M,
          p * ((incC c l i - incC c l j : ℕ) : ℝ) - p * ((c i - c j : ℕ) : ℝ) =
            if l = i then p else if l = j then -p else 0 := by
        intro l _
        by_cases hli : l = i
        · rw [hli, incC_self, incC_ne _ hij, ite_eq_left rfl]
          have hsub : c i + 1 - c j = (c i - c j) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
          ring
        · by_cases hlj : l = j
          · rw [hlj, incC_self, incC_ne _ hij.symm, ite_eq_right hij.symm, ite_eq_left rfl]
            have hsub : (c i - (c j + 1) : ℕ) + 1 = c i - c j := by omega
            have hcast : ((c i - (c j + 1) : ℕ) : ℝ) + 1 = ((c i - c j : ℕ) : ℝ) := by
              exact_mod_cast hsub
            rw [← hcast]
            ring
          · rw [incC_ne _ hli, incC_ne _ hlj, ite_eq_right hli, ite_eq_right hlj]
            ring
      rw [Finset.sum_congr rfl hterm]
      have hsum_ij : (∑ l ∈ M, if l = i then p else if l = j then -p else 0) =
          (if i ∈ M then p else 0) - (if j ∈ M then p else 0) := by
        have hsplit : ∀ l ∈ M,
            (if l = i then p else if l = j then -p else 0) =
              (if l = i then p else 0) - (if l = j then p else 0) := by
          intro l _
          by_cases hli : l = i
          · rw [hli]; simp [hij]
          · by_cases hlj : l = j
            · rw [hlj]; simp [hij.symm]
            · simp [hli, hlj]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        simp [Finset.sum_ite_eq']
      rw [hsum_ij]
      by_cases hi : i ∈ B
      · rw [stepDelta_of_mem hi]
      · rw [stepDelta_of_not_mem hi]
        have hiM : i ∉ M := fun h ↦ hi (eqMinBidders_subset c B hB h)
        rw [ite_eq_right hiM]
        split_ifs <;> linarith
  · -- Equality `c i = c j`
    have heq : c i = c j := le_antisymm (not_lt.1 hgt) hji
    by_cases hijM : i ∈ M ∧ j ∈ M
    · -- Both `i, j ∈ M`: pair `incC c i` and `incC c j = swapC i j (incC c i)` as a `pair` atom!
      let M' := (M.erase i).erase j
      have hsucc_eq : ∀ l ∈ M', incC c l j ≤ incC c l i := fun l hl ↦ by
        have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
        have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        rw [incC_ne _ hli, incC_ne _ hlj, heq]
      have hpair_cond : incC c i i = incC c i j + 1 := by
        rw [incC_self, incC_ne _ hij, heq]
      let out : List (ℝ × Atom i j) :=
        (2 * p, Atom.pair (incC c i) hpair_cond) ::
          M'.attach.toList.map fun x ↦ (p, Atom.ge (incC c x.1) (hsucc_eq x.1 x.2))
      refine ⟨out, ?_, ?_, ?_⟩
      · intro q hq
        simp only [out, List.mem_cons, List.mem_map] at hq
        rcases hq with rfl | ⟨_, _, rfl⟩
        · linarith
        · exact hp
      · intro f
        simp only [out, listExpect, List.map_cons, List.sum_cons, atomExpect]
        change 2 * p * ((1 / 2 : ℝ) * f (incC c i) + (1 / 2 : ℝ) * f (swapC i j (incC c i))) +
          listExpect (M'.attach.toList.map fun x ↦
            (p, Atom.ge (incC c x.1) (hsucc_eq x.1 x.2))) f = _
        rw [listExpect_finset]
        simp only [atomExpect]
        rw [Finset.sum_attach (s := M') (f := fun l ↦ p * f (incC c l)),
          ← incC_eq_swapC_incC_of_eq c heq, stepExpect_nonempty c hB]
        have hj_in : j ∈ M.erase i := Finset.mem_erase.2 ⟨hij.symm, hijM.2⟩
        rw [← Finset.add_sum_erase M (fun l ↦ p * f (incC c l)) hijM.1,
          ← Finset.add_sum_erase (M.erase i) (fun l ↦ p * f (incC c l)) hj_in]
        ring
      · simp only [out, listCost, List.map_cons, List.sum_cons, atomCost, mul_zero, zero_add]
        change listCost (M'.attach.toList.map fun x ↦
            (p, Atom.ge (incC c x.1) (hsucc_eq x.1 x.2))) - ((c i - c j : ℕ) : ℝ) ≤
          stepDelta i j B c
        rw [listCost_finset]
        simp only [atomCost]
        rw [Finset.sum_attach (s := M') (f := fun l ↦ p * ((incC c l i - incC c l j : ℕ) : ℝ))]
        have hzero : ∀ l ∈ M', p * ((incC c l i - incC c l j : ℕ) : ℝ) = 0 := fun l hl ↦ by
          have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
          have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
          rw [incC_ne _ hli, incC_ne _ hlj, heq, Nat.sub_self, Nat.cast_zero, mul_zero]
        rw [Finset.sum_eq_zero hzero, heq, Nat.sub_self, Nat.cast_zero, sub_self]
        have hiB : i ∈ B := eqMinBidders_subset c B hB hijM.1
        rw [stepDelta_of_mem hiB, ite_eq_left hijM.1, ite_eq_left hijM.2, sub_self]
    · -- Not both `i, j ∈ M`: every `l ∈ M` either gives `ge` (`l ≠ j`) or `lt` (`l = j`)
      let toAtom : ∀ (l : Fin n), l ∈ M → Atom i j := fun l _ ↦
        if hlj : l = j then
          Atom.lt (incC c l) (by rw [hlj, incC_self, incC_ne _ hij.symm, heq]; omega)
        else
          Atom.ge (incC c l) (by
            by_cases hli : l = i
            · rw [hli, incC_self, incC_ne _ hij, heq]; omega
            · rw [incC_ne _ hli, incC_ne _ hlj, heq])
      let out : List (ℝ × Atom i j) := M.attach.toList.map fun x ↦ (p, toAtom x.1 x.2)
      refine ⟨out, ?_, ?_, ?_⟩
      · intro q hq
        simp only [out, List.mem_map] at hq
        rcases hq with ⟨_, _, rfl⟩
        exact hp
      · intro f
        simp only [out, listExpect_finset]
        rw [atomExpect, stepExpect_nonempty c hB]
        have hcongr : ∀ x ∈ M.attach, p * atomExpect (toAtom x.1 x.2) f = p * f (incC c x.1) := by
          intro ⟨l, hl⟩ _
          by_cases hlj : l = j <;> simp [toAtom, hlj, atomExpect]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_attach (s := M) (f := fun l ↦ p * f (incC c l))]
      · simp only [out, listCost_finset]
        rw [atomCost, heq, Nat.sub_self, Nat.cast_zero, sub_zero]
        have hcost_eq : (∑ x ∈ M.attach, p * atomCost (toAtom x.1 x.2)) =
            if i ∈ M then p else 0 := by
          have hterm : ∀ x ∈ M.attach,
              p * atomCost (toAtom x.1 x.2) = if x.1 = i then p else 0 := by
            intro ⟨l, hl⟩ _
            by_cases hlj : l = j
            · simp [toAtom, hlj, atomCost, hij.symm]
            · by_cases hli : l = i
              · simp only [toAtom, hli, hij, ↓reduceDIte, atomCost, ↓reduceIte]
                rw [incC_self, incC_ne _ hij, heq]
                simp
              · simp only [toAtom, dite_eq_right hlj, atomCost, ite_eq_right hli]
                rw [incC_ne _ hli, incC_ne _ hlj, heq, Nat.sub_self, Nat.cast_zero, mul_zero]
          rw [Finset.sum_congr rfl hterm,
            Finset.sum_attach (s := M) (f := fun l ↦ if l = i then p else 0)]
          simp [Finset.sum_ite_eq']
        rw [hcost_eq]
        by_cases hiM : i ∈ M
        · have hjM : j ∉ M := fun hj ↦ hijM ⟨hiM, hj⟩
          have hiB : i ∈ B := eqMinBidders_subset c B hB hiM
          rw [ite_eq_left hiM, atomDelta, stepDelta_of_mem hiB, ite_eq_left hiM, ite_eq_right hjM,
            sub_zero]
        · rw [ite_eq_right hiM]
          by_cases hiB : i ∈ B
          · have hjM : j ∉ M := by
              intro hj
              apply hiM
              rw [mem_eqMinBidders_iff] at hj ⊢
              exact ⟨hiB, fun r hr ↦ by rw [heq]; exact hj.2 r hr⟩
            rw [atomDelta, stepDelta_of_mem hiB, ite_eq_right hiM, ite_eq_right hjM, sub_self]
          · rw [atomDelta, stepDelta_of_not_mem hiB]

/-- Case 3: `Atom.lt c hlt` (`c i < c j`) with `hB : B.Nonempty`. -/
private noncomputable def stepAtomLt {i j : Fin n} (hij : i ≠ j) {B : Finset (Fin n)}
    (hB : B.Nonempty) (c : Fin n → ℕ) (hlt : c i < c j) :
    AtomStep B (Atom.lt c hlt) := by
  let M := eqMinBidders c B hB
  let p : ℝ := (M.card : ℝ)⁻¹
  have hp : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
  have hsucc : ∀ l ∈ M, incC c l i ≤ incC c l j := fun l _ ↦ by
    by_cases hli : l = i
    · rw [hli, incC_self, incC_ne _ hij]; omega
    · by_cases hlj : l = j
      · rw [hlj, incC_self, incC_ne _ hij.symm]; omega
      · rw [incC_ne _ hli, incC_ne _ hlj]; omega
  let toAtom : ∀ (l : Fin n), l ∈ M → Atom i j := fun l hl ↦
    if hlt' : incC c l i < incC c l j then
      Atom.lt (incC c l) hlt'
    else
      Atom.ge (incC c l) (le_of_not_gt hlt')
  let out : List (ℝ × Atom i j) := M.attach.toList.map fun x ↦ (p, toAtom x.1 x.2)
  refine ⟨out, ?_, ?_, ?_⟩
  · intro q hq
    simp only [out, List.mem_map] at hq
    rcases hq with ⟨_, _, rfl⟩
    exact hp
  · intro f
    simp only [out, listExpect_finset]
    rw [atomExpect, stepExpect_nonempty c hB]
    have hcongr : ∀ x ∈ M.attach, p * atomExpect (toAtom x.1 x.2) f = p * f (incC c x.1) := by
      intro ⟨l, hl⟩ _
      by_cases hlt' : incC c l i < incC c l j <;> simp [toAtom, hlt', atomExpect]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_attach (s := M) (f := fun l ↦ p * f (incC c l))]
  · simp only [out, listCost_finset]
    rw [atomCost, sub_zero]
    have hzero : ∀ x ∈ M.attach, p * atomCost (toAtom x.1 x.2) = 0 := by
      intro ⟨l, hl⟩ _
      by_cases hlt' : incC c l i < incC c l j
      · simp [toAtom, hlt', atomCost]
      · have heq' : incC c l i = incC c l j := le_antisymm (hsucc l hl) (not_lt.1 hlt')
        simp [toAtom, atomCost, heq']
    rw [Finset.sum_eq_zero hzero]
    by_cases hiB : i ∈ B
    · have hjM : j ∉ M := by
        intro hj
        have hle := (mem_eqMinBidders_iff c B hB j).1 hj |>.2 i hiB
        omega
      rw [atomDelta, stepDelta_of_mem hiB, ite_eq_right hjM, sub_zero]
      split_ifs
      · exact hp
      · exact le_rfl
    · rw [atomDelta, stepDelta_of_not_mem hiB]

/-- Case 4: `Atom.pair c hpair` (`c i = c j + 1`) with `hB : B.Nonempty`. -/
private noncomputable def stepAtomPair {i j : Fin n} (hij : i ≠ j) {B : Finset (Fin n)}
    (hB : B.Nonempty) (c : Fin n → ℕ) (hpair : c i = c j + 1) :
    AtomStep B (Atom.pair c hpair) := by
  let cs := swapC i j c
  have hcs_i : cs i = c j := swapC_left i j c
  have hcs_j : cs j = c j + 1 := (swapC_right i j c).trans hpair
  have hcs_other : ∀ {r : Fin n}, r ≠ i → r ≠ j → cs r = c r :=
    fun hri hrj ↦ swapC_other hri hrj c
  by_cases hsym : (i ∈ B ↔ j ∈ B)
  · -- Subcases 4a & 4b: either both `i, j ∈ B` or neither `i, j ∈ B` (`B` is swap-invariant!)
    have hinv : ∀ r : Fin n, Equiv.swap i j r ∈ B ↔ r ∈ B := fun r ↦ by
      by_cases hri : r = i
      · rw [hri]; simp [hsym]
      · by_cases hrj : r = j
        · rw [hrj]; simp [hsym]
        · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
    let M := eqMinBidders c B hB
    let p : ℝ := (M.card : ℝ)⁻¹
    have hp : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
    have hcard_swap : (eqMinBidders cs B hB).card = M.card := card_eqMinBidders_swapC hB hinv c
    have hiM : i ∉ M := by
      intro hi
      have hiB : i ∈ B := eqMinBidders_subset c B hB hi
      have hjB : j ∈ B := hsym.1 hiB
      have hle := (mem_eqMinBidders_iff c B hB i).1 hi |>.2 j hjB
      omega
    -- Map each `l ∈ M` (paired with `swap l ∈ eqMinBidders cs B hB`):
    -- if `l = j`: `incC c j` and `incC cs i` are BOTH `(c j + 1, c j + 1)` -> `Atom.ge` (cost 0)!
    -- if `l ≠ j` (and `l ≠ i`): `incC c l` and `incC cs l = swapC (incC c l)` -> `Atom.pair`!
    let toAtom : ∀ (l : Fin n), l ∈ M → Atom i j := fun l hl ↦
      if hlj : l = j then
        Atom.ge (incC c j) (by rw [incC_self, incC_ne _ hij.symm, hpair])
      else
        have hli : l ≠ i := fun h ↦ hiM (h ▸ hl)
        Atom.pair (incC c l) (by rw [incC_ne _ hli, incC_ne _ hlj, hpair])
    let out : List (ℝ × Atom i j) := M.attach.toList.map fun x ↦ (p, toAtom x.1 x.2)
    refine ⟨out, ?_, ?_, ?_⟩
    · intro q hq
      simp only [out, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩
      exact hp
    · intro f
      simp only [out, listExpect_finset]
      change (∑ x ∈ M.attach, p * atomExpect (toAtom x.1 x.2) f) =
        (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
      rw [stepExpect_nonempty c hB, stepExpect_nonempty cs hB, hcard_swap]
      have hswap_sum : ∑ l ∈ eqMinBidders cs B hB, p * f (incC cs l) =
          ∑ l ∈ M, p * f (incC cs (Equiv.swap i j l)) := by
        refine Finset.sum_bij (fun l _ ↦ Equiv.swap i j l)
          (fun l hl ↦ (mem_eqMinBidders_swapC_iff hB hinv c l).1 hl)
          (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
          (fun l hl ↦ ⟨Equiv.swap i j l,
            (mem_eqMinBidders_swapC_iff hB hinv c (Equiv.swap i j l)).2 (by simpa using hl),
            by simp⟩)
          (fun l _ ↦ by simp)
      change _ = (1 / 2 : ℝ) * (∑ l ∈ M, p * f (incC c l)) +
        (1 / 2 : ℝ) * (∑ l ∈ eqMinBidders cs B hB, p * f (incC cs l))
      rw [hswap_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_attach (s := M) (f := fun l ↦
        (1 / 2 : ℝ) * (p * f (incC c l)) + (1 / 2 : ℝ) * (p * f (incC cs (Equiv.swap i j l))))]
      refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ ↦ ?_
      by_cases hlj : l = j
      · simp only [toAtom, hlj, ↓reduceDIte, atomExpect, Equiv.swap_apply_right]
        have hsame : incC cs i = incC c j := by
          funext a
          by_cases hai : a = i
          · rw [hai]; simp [cs, swapC, incC, hpair, hij.symm]
          · by_cases haj : a = j
            · rw [haj]; simp [cs, swapC, incC, hpair, hij]
            · simp [cs, swapC, incC, Equiv.swap_apply_of_ne_of_ne hai haj,
                Ne.symm hai, Ne.symm haj]
        rw [hsame]
        ring
      · have hli : l ≠ i := fun h ↦ hiM (h ▸ hl)
        simp only [toAtom, dite_eq_right hlj, atomExpect]
        rw [swapC_incC, Equiv.swap_apply_of_ne_of_ne hli hlj]
        ring
    · simp only [out, listCost_finset]
      rw [atomCost, sub_zero]
      have hzero : ∀ x ∈ M.attach, p * atomCost (toAtom x.1 x.2) = 0 := by
        intro ⟨l, hl⟩ _
        by_cases hlj : l = j
        · simp only [toAtom, dite_eq_left hlj, atomCost]
          rw [incC_self, incC_ne _ hij.symm, hpair, Nat.sub_self, Nat.cast_zero, mul_zero]
        · simp [toAtom, dite_eq_right hlj, atomCost]
      rw [Finset.sum_eq_zero hzero]
      change 0 ≤ (1 / 2 : ℝ) * stepDelta i j B c + (1 / 2 : ℝ) * stepDelta i j B cs
      by_cases hiB : i ∈ B
      · rw [stepDelta_of_mem hiB c, stepDelta_of_mem hiB cs]
        have hiM' : i ∉ eqMinBidders c B ⟨i, hiB⟩ := hiM
        have hjMs : j ∉ eqMinBidders cs B ⟨i, hiB⟩ := by
          rw [mem_eqMinBidders_swapC_iff hB hinv c j, Equiv.swap_apply_right]
          exact hiM
        have hiMs_iff : i ∈ eqMinBidders cs B ⟨i, hiB⟩ ↔ j ∈ eqMinBidders c B ⟨i, hiB⟩ := by
          rw [mem_eqMinBidders_swapC_iff hB hinv c i, Equiv.swap_apply_left]
        rw [ite_eq_right hiM', ite_eq_right hjMs, hcard_swap]
        by_cases hjM : j ∈ eqMinBidders c B ⟨i, hiB⟩
        · rw [ite_eq_left hjM, ite_eq_left (hiMs_iff.2 hjM)]
          change 0 ≤ (1 / 2 : ℝ) * (0 - p) + (1 / 2 : ℝ) * (p - 0)
          linarith
        · rw [ite_eq_right hjM, ite_eq_right (mt hiMs_iff.1 hjM)]
          ring_nf
          exact le_rfl
      · rw [stepDelta_of_not_mem hiB c, stepDelta_of_not_mem hiB cs]
        norm_num
  · -- Asymmetric cases: either `(i ∈ B, j ∉ B)` or `(i ∉ B, j ∈ B)`
    by_cases hiB : i ∈ B
    · -- Subcase 4c: `i ∈ B` and `j ∉ B`
      have hjB : j ∉ B := fun hj ↦ hsym ⟨fun _ ↦ hj, fun _ ↦ hiB⟩
      let M_c := eqMinBidders c B hB
      let M_s := eqMinBidders cs B hB
      let B' := B.erase i
      have hB'_eq : ∀ r ∈ B', r ≠ i ∧ r ≠ j := fun r hr ↦
        ⟨(Finset.mem_erase.1 hr).1, fun h ↦ hjB (h ▸ (Finset.mem_erase.1 hr).2)⟩
      by_cases hiMs : i ∈ M_s
      · -- `i ∈ M_s` (so `m_other ≥ c j`, i.e., `m_other = c j` or `m_other > c j`)
        by_cases hM_s_sing : M_s = {i}
        · -- `m_other > c j` (or `B = {i}`): in `cs`, `i` wins w.p. 1 -> `(c j + 1, c j + 1)`!
          -- In `c`, every `l ∈ M_c` gives `c' i ≥ c j + 1 > c j = c' j` -> `Atom.ge`!
          have hsucc_c : ∀ l ∈ M_c, incC c l j ≤ incC c l i := fun l hl ↦ by
            have hlj : l ≠ j := fun h ↦ hjB (h ▸ eqMinBidders_subset c B hB hl)
            by_cases hli : l = i
            · rw [hli, incC_self, incC_ne _ hij, hpair]; omega
            · rw [incC_ne _ hli, incC_ne _ hlj, hpair]; omega
          let p_c : ℝ := (M_c.card : ℝ)⁻¹
          have hp_c : 0 ≤ p_c := inv_nonneg.2 (Nat.cast_nonneg _)
          have hcsi_ge : incC cs i j ≤ incC cs i i := by
            rw [incC_self, incC_ne _ hij, hcs_i, hcs_j]
          let out : List (ℝ × Atom i j) :=
            (1 / 2, Atom.ge (incC cs i) hcsi_ge) ::
              M_c.attach.toList.map fun x ↦
                ((1 / 2) * p_c, Atom.ge (incC c x.1) (hsucc_c x.1 x.2))
          refine ⟨out, ?_, ?_, ?_⟩
          · intro q hq
            simp only [out, List.mem_cons, List.mem_map] at hq
            rcases hq with rfl | ⟨_, _, rfl⟩
            · norm_num
            · positivity
          · intro f
            simp only [out, listExpect, List.map_cons, List.sum_cons, atomExpect]
            change (1 / 2 : ℝ) * f (incC cs i) +
              listExpect (M_c.attach.toList.map fun x ↦
                ((1 / 2) * p_c, Atom.ge (incC c x.1) (hsucc_c x.1 x.2))) f =
              (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
            rw [listExpect_finset]
            simp only [atomExpect]
            rw [Finset.sum_attach (s := M_c) (f := fun l ↦ (1 / 2 : ℝ) * p_c * f (incC c l)),
              stepExpect_nonempty c hB, stepExpect_nonempty cs hB]
            change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, p_c * f (incC c l)) +
              (1 / 2 : ℝ) * (∑ l ∈ M_s, (M_s.card : ℝ)⁻¹ * f (incC cs l))
            rw [hM_s_sing]
            simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
              Finset.mul_sum]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          · simp only [out, listCost, List.map_cons, List.sum_cons, atomCost, sub_zero]
            have hcs_cost : ((incC cs i i - incC cs i j : ℕ) : ℝ) = 0 := by
              rw [incC_self, incC_ne _ hij, hcs_i, hcs_j, Nat.sub_self, Nat.cast_zero]
            rw [hcs_cost, mul_zero, zero_add]
            change listCost (M_c.attach.toList.map fun x ↦
                ((1 / 2) * p_c, Atom.ge (incC c x.1) (hsucc_c x.1 x.2))) ≤
              (1 / 2 : ℝ) * stepDelta i j B c + (1 / 2 : ℝ) * stepDelta i j B cs
            rw [listCost_finset]
            simp only [atomCost]
            rw [Finset.sum_attach (s := M_c)
                (f := fun l ↦ (1 / 2 : ℝ) * p_c * ((incC c l i - incC c l j : ℕ) : ℝ))]
            have hterm : ∀ l ∈ M_c,
                (1 / 2 : ℝ) * p_c * ((incC c l i - incC c l j : ℕ) : ℝ) =
                  (1 / 2 : ℝ) * p_c + if l = i then (1 / 2 : ℝ) * p_c else 0 := by
              intro l hl
              have hlj : l ≠ j := fun h ↦ hjB (h ▸ eqMinBidders_subset c B hB hl)
              by_cases hli : l = i
              · rw [hli, incC_self, incC_ne _ hij, hpair, ite_eq_left rfl]
                have h2 : c j + 1 + 1 - c j = 2 := by omega
                rw [h2]
                norm_num; ring
              · rw [incC_ne _ hli, incC_ne _ hlj, hpair, ite_eq_right hli]
                have h1 : c j + 1 - c j = 1 := by omega
                rw [h1]
                norm_num
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              sum_inv_card_eq_one M_c (eqMinBidders_nonempty c B hB), mul_one]
            have hsum_i : (∑ l ∈ M_c, if l = i then (1 / 2 : ℝ) * p_c else 0) =
                if i ∈ M_c then (1 / 2 : ℝ) * p_c else 0 := by
              simp [Finset.sum_ite_eq']
            rw [hsum_i, stepDelta_of_mem hiB c, stepDelta_of_mem hiB cs]
            have hjMc : j ∉ eqMinBidders c B ⟨i, hiB⟩ :=
              fun h ↦ hjB (eqMinBidders_subset c B ⟨i, hiB⟩ h)
            have hjMs : j ∉ eqMinBidders cs B ⟨i, hiB⟩ :=
              fun h ↦ hjB (eqMinBidders_subset cs B ⟨i, hiB⟩ h)
            have hiMs' : i ∈ eqMinBidders cs B ⟨i, hiB⟩ := hiMs
            have hcard_s : (eqMinBidders cs B ⟨i, hiB⟩).card = 1 := by
              change M_s.card = 1; rw [hM_s_sing]; simp
            rw [ite_eq_right hjMc, ite_eq_right hjMs, ite_eq_left hiMs', hcard_s,
              sub_zero, sub_zero]
            change (1 / 2 : ℝ) + (if i ∈ M_c then (1 / 2 : ℝ) * p_c else 0) ≤
              (1 / 2 : ℝ) * (if i ∈ M_c then p_c else 0) + (1 / 2 : ℝ) * ((1 : ℕ) : ℝ)⁻¹
            split_ifs <;> linarith
        · -- `i ∈ M_s` and `M_s ≠ {i}`: so `m_other = c j`, `M_c = M_s \ {i}` (size `s ≥ 1`)!
          have hMc_eq : M_c = M_s.erase i := by
            have hother_exists : ∃ r ∈ M_s, r ≠ i := by
              by_contra hnone
              push Not at hnone
              apply hM_s_sing
              ext x
              simp only [Finset.mem_singleton]
              exact ⟨fun hx ↦ hnone x hx, fun hx ↦ hx ▸ hiMs⟩
            obtain ⟨r₀, hr₀, hr₀i⟩ := hother_exists
            have hr₀B : r₀ ∈ B := eqMinBidders_subset cs B hB hr₀
            have hr₀j : r₀ ≠ j := fun h ↦ hjB (h ▸ hr₀B)
            have hcr₀ : c r₀ = c j := by
              have h1 := (mem_eqMinBidders_iff cs B hB r₀).1 hr₀ |>.2 i hiB
              have h2 := (mem_eqMinBidders_iff cs B hB i).1 hiMs |>.2 r₀ hr₀B
              rw [hcs_other hr₀i hr₀j, hcs_i] at h1 h2
              omega
            ext l
            rw [Finset.mem_erase, mem_eqMinBidders_iff, mem_eqMinBidders_iff]
            constructor
            · rintro ⟨hlB, hle⟩
              have hlj : l ≠ j := fun h ↦ hjB (h ▸ hlB)
              have hli : l ≠ i := by
                intro h
                have := hle r₀ hr₀B
                rw [h] at this
                omega
              refine ⟨hli, hlB, fun r hrB ↦ ?_⟩
              by_cases hri : r = i
              · rw [hri, hcs_other hli hlj, hcs_i, ← hcr₀]
                exact hle r₀ hr₀B
              · have hrj : r ≠ j := fun h ↦ hjB (h ▸ hrB)
                rw [hcs_other hli hlj, hcs_other hri hrj]
                exact hle r hrB
            · rintro ⟨hli, hlB, hle⟩
              have hlj : l ≠ j := fun h ↦ hjB (h ▸ hlB)
              refine ⟨hlB, fun r hrB ↦ ?_⟩
              by_cases hri : r = i
              · rw [hri]
                have h1 := hle i hiB
                rw [hcs_other hli hlj, hcs_i] at h1
                omega
              · have hrj : r ≠ j := fun h ↦ hjB (h ▸ hrB)
                have h1 := hle r hrB
                rwa [hcs_other hli hlj, hcs_other hri hrj] at h1
          have hcard_rel : M_s.card = M_c.card + 1 := by
            rw [hMc_eq, Finset.card_erase_of_mem hiMs]
            have hpos : 1 ≤ M_s.card := Finset.card_pos.2 ⟨i, hiMs⟩
            omega
          let s : ℝ := M_c.card
          have hs_pos : 0 < s := eqMinBidders_card_pos c B hB
          have hs1_pos : 0 < s + 1 := by linarith
          have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹ := by
            have hinv : (s + 1)⁻¹ ≤ s⁻¹ := (inv_le_inv₀ hs1_pos hs_pos).2 (by linarith)
            linarith
          have hcsi_ge : incC cs i j ≤ incC cs i i := by
            rw [incC_self, incC_ne _ hij, hcs_i, hcs_j]
          have hMc_ne : ∀ r ∈ M_c, r ≠ i ∧ r ≠ j := fun r hr ↦ by
            have hrB := eqMinBidders_subset c B hB hr
            have hri : r ≠ i := by rw [hMc_eq] at hr; exact (Finset.mem_erase.1 hr).1
            exact ⟨hri, fun h ↦ hjB (h ▸ hrB)⟩
          have hpair_r : ∀ r ∈ M_c, incC c r i = incC c r j + 1 := fun r hr ↦ by
            obtain ⟨hri, hrj⟩ := hMc_ne r hr
            rw [incC_ne _ hri, incC_ne _ hrj, hpair]
          have hge_r : ∀ r ∈ M_c, incC c r j ≤ incC c r i := fun r hr ↦ by
            have := hpair_r r hr; omega
          let out : List (ℝ × Atom i j) :=
            (1 / 2 * (s + 1)⁻¹, Atom.ge (incC cs i) hcsi_ge) ::
              ((M_c.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
               (M_c.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.ge (incC c x.1) (hge_r x.1 x.2))))
          refine ⟨out, ?_, ?_, ?_⟩
          · intro q hq
            simp only [out, List.mem_cons, List.mem_append, List.mem_map] at hq
            rcases hq with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · positivity
            · positivity
            · exact hdiff_nn
          · intro f
            simp only [out, listExpect, List.map_cons, List.sum_cons, atomExpect]
            change (1 / 2 : ℝ) * (s + 1)⁻¹ * f (incC cs i) +
              listExpect ((M_c.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
                (M_c.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.ge (incC c x.1) (hge_r x.1 x.2)))) f =
              (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
            rw [listExpect_append, listExpect_finset, listExpect_finset]
            simp only [atomExpect]
            rw [stepExpect_nonempty c hB, stepExpect_nonempty cs hB,
              ← Finset.add_sum_erase M_s (fun l ↦ (M_s.card : ℝ)⁻¹ * f (incC cs l)) hiMs]
            have hMs_card : (M_s.card : ℝ) = s + 1 := by
              change (M_s.card : ℝ) = (M_c.card : ℝ) + 1; exact_mod_cast hcard_rel
            rw [hMs_card, ← hMc_eq]
            change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, s⁻¹ * f (incC c l)) +
              (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC cs i) + ∑ l ∈ M_c, (s + 1)⁻¹ * f (incC cs l))
            have hswap_r : ∀ r ∈ M_c, swapC i j (incC c r) = incC cs r := fun r hr ↦ by
              obtain ⟨hri, hrj⟩ := hMc_ne r hr
              rw [swapC_incC, Equiv.swap_apply_of_ne_of_ne hri hrj]
            rw [← Finset.sum_add_distrib]
            have hlhs : (∑ x ∈ M_c.attach,
                ((s + 1)⁻¹ * ((1 / 2 : ℝ) * f (incC c x.1) +
                    (1 / 2 : ℝ) * f (swapC i j (incC c x.1))) +
                  ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) * f (incC c x.1))) =
                ∑ l ∈ M_c,
                  ((1 / 2 : ℝ) * (s⁻¹ * f (incC c l)) +
                    (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC cs l))) := by
              have hcongr : ∀ x ∈ M_c.attach,
                  (s + 1)⁻¹ * ((1 / 2 : ℝ) * f (incC c x.1) +
                      (1 / 2 : ℝ) * f (swapC i j (incC c x.1))) +
                    ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) * f (incC c x.1) =
                  (1 / 2 : ℝ) * (s⁻¹ * f (incC c x.1)) +
                    (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC cs x.1)) := by
                intro ⟨r, hr⟩ _
                rw [hswap_r r hr]
                ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_attach (s := M_c)
                (f := fun l ↦ (1 / 2 : ℝ) * (s⁻¹ * f (incC c l)) +
                  (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC cs l)))]
            rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum (a := (1 / 2 : ℝ)),
              ← Finset.mul_sum (a := (1 / 2 : ℝ))]
            ring
          · simp only [out, listCost, List.map_cons, List.sum_cons, atomCost, sub_zero]
            have hcs_cost : ((incC cs i i - incC cs i j : ℕ) : ℝ) = 0 := by
              rw [incC_self, incC_ne _ hij, hcs_i, hcs_j, Nat.sub_self, Nat.cast_zero]
            rw [hcs_cost, mul_zero, zero_add]
            change listCost ((M_c.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
                (M_c.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.ge (incC c x.1) (hge_r x.1 x.2)))) ≤
              (1 / 2 : ℝ) * stepDelta i j B c + (1 / 2 : ℝ) * stepDelta i j B cs
            rw [listCost_append, listCost_finset, listCost_finset]
            simp only [atomCost, mul_zero, Finset.sum_const_zero, zero_add]
            have hterm : ∀ x ∈ M_c.attach,
                ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) *
                  ((incC c x.1 i - incC c x.1 j : ℕ) : ℝ) =
                (1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹ := by
              intro ⟨r, hr⟩ _
              have hp1 := hpair_r r hr
              have h1 : incC c r i - incC c r j = 1 := by omega
              rw [h1, Nat.cast_one, mul_one]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            have hsum_val : s * ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) =
                (1 / 2 : ℝ) * (s + 1)⁻¹ := by
              field_simp [ne_of_gt hs_pos, ne_of_gt hs1_pos]
              ring
            change s * ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) ≤ _
            rw [hsum_val, stepDelta_of_mem hiB c, stepDelta_of_mem hiB cs]
            have hiMc : i ∉ eqMinBidders c B ⟨i, hiB⟩ := by
              change i ∉ M_c; rw [hMc_eq]; simp
            have hjMc : j ∉ eqMinBidders c B ⟨i, hiB⟩ :=
              fun h ↦ hjB (eqMinBidders_subset c B ⟨i, hiB⟩ h)
            have hjMs : j ∉ eqMinBidders cs B ⟨i, hiB⟩ :=
              fun h ↦ hjB (eqMinBidders_subset cs B ⟨i, hiB⟩ h)
            have hiMs' : i ∈ eqMinBidders cs B ⟨i, hiB⟩ := hiMs
            have hMs_card : ((eqMinBidders cs B ⟨i, hiB⟩).card : ℝ) = s + 1 := by
              change (M_s.card : ℝ) = (M_c.card : ℝ) + 1; exact_mod_cast hcard_rel
            rw [ite_eq_right hiMc, ite_eq_right hjMc, ite_eq_left hiMs', ite_eq_right hjMs,
              hMs_card]
            linarith
      · -- `i ∉ M_s` (so `m_other < c j`, and `M_c = M_s` avoiding `{i, j}`)
        have hMeq : M_c = M_s := by
          obtain ⟨r₀, hr₀⟩ := eqMinBidders_nonempty cs B hB
          have hr₀B := eqMinBidders_subset cs B hB hr₀
          have hr₀i : r₀ ≠ i := fun h ↦ hiMs (h ▸ hr₀)
          have hr₀j : r₀ ≠ j := fun h ↦ hjB (h ▸ hr₀B)
          have hcr₀ : c r₀ < c j := by
            by_contra hge
            push Not at hge
            apply hiMs
            rw [mem_eqMinBidders_iff]
            refine ⟨hiB, fun r hrB ↦ ?_⟩
            have h1 := (mem_eqMinBidders_iff cs B hB r₀).1 hr₀ |>.2 r hrB
            rw [hcs_other hr₀i hr₀j] at h1
            rw [hcs_i]
            exact le_trans hge h1
          ext l
          rw [mem_eqMinBidders_iff, mem_eqMinBidders_iff]
          constructor
          · rintro ⟨hlB, hle⟩
            have hlj : l ≠ j := fun h ↦ hjB (h ▸ hlB)
            have hli : l ≠ i := fun h ↦ by
              have := hle r₀ hr₀B; rw [h] at this; omega
            refine ⟨hlB, fun r hrB ↦ ?_⟩
            rw [hcs_other hli hlj]
            by_cases hri : r = i
            · rw [hri, hcs_i]; have := hle r₀ hr₀B; omega
            · have hrj : r ≠ j := fun h ↦ hjB (h ▸ hrB)
              rw [hcs_other hri hrj]; exact hle r hrB
          · rintro ⟨hlB, hle⟩
            have hlj : l ≠ j := fun h ↦ hjB (h ▸ hlB)
            have hli : l ≠ i := fun h ↦ hiMs (h ▸ (mem_eqMinBidders_iff cs B hB l).2 ⟨hlB, hle⟩)
            refine ⟨hlB, fun r hrB ↦ ?_⟩
            by_cases hri : r = i
            · rw [hri]
              have := hle r₀ hr₀B
              rw [hcs_other hli hlj, hcs_other hr₀i hr₀j] at this
              omega
            · have hrj : r ≠ j := fun h ↦ hjB (h ▸ hrB)
              have := hle r hrB
              rwa [hcs_other hli hlj, hcs_other hri hrj] at this
        let p : ℝ := (M_c.card : ℝ)⁻¹
        have hp : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
        have hMc_ne : ∀ r ∈ M_c, r ≠ i ∧ r ≠ j := fun r hr ↦ by
          have hrB := eqMinBidders_subset c B hB hr
          have hri : r ≠ i := fun h ↦ hiMs (h ▸ (hMeq ▸ hr))
          exact ⟨hri, fun h ↦ hjB (h ▸ hrB)⟩
        have hpair_r : ∀ r ∈ M_c, incC c r i = incC c r j + 1 := fun r hr ↦ by
          obtain ⟨hri, hrj⟩ := hMc_ne r hr
          rw [incC_ne _ hri, incC_ne _ hrj, hpair]
        let out : List (ℝ × Atom i j) :=
          M_c.attach.toList.map fun x ↦ (p, Atom.pair (incC c x.1) (hpair_r x.1 x.2))
        refine ⟨out, ?_, ?_, ?_⟩
        · intro q hq
          simp only [out, List.mem_map] at hq
          rcases hq with ⟨_, _, rfl⟩
          exact hp
        · intro f
          simp only [out, listExpect_finset, atomExpect]
          change _ = (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
          rw [stepExpect_nonempty c hB, stepExpect_nonempty cs hB]
          change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC c l)) +
            (1 / 2 : ℝ) * (∑ l ∈ M_s, (M_s.card : ℝ)⁻¹ * f (incC cs l))
          rw [← hMeq]
          change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC c l)) +
            (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC cs l))
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_attach (s := M_c)
              (f := fun r ↦ (1 / 2 : ℝ) * (p * f (incC c r)) + (1 / 2 : ℝ) * (p * f (incC cs r)))]
          refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
          obtain ⟨hri, hrj⟩ := hMc_ne r hr
          rw [swapC_incC, Equiv.swap_apply_of_ne_of_ne hri hrj]
          ring
        · simp only [out, listCost_finset, atomCost, mul_zero, Finset.sum_const_zero, sub_zero]
          change 0 ≤ (1 / 2 : ℝ) * stepDelta i j B c + (1 / 2 : ℝ) * stepDelta i j B cs
          rw [stepDelta_of_mem hiB c, stepDelta_of_mem hiB cs]
          have hiMc : i ∉ eqMinBidders c B ⟨i, hiB⟩ := fun h ↦ hiMs (hMeq ▸ h)
          have hjMc : j ∉ eqMinBidders c B ⟨i, hiB⟩ :=
            fun h ↦ hjB (eqMinBidders_subset c B ⟨i, hiB⟩ h)
          have hjMs : j ∉ eqMinBidders cs B ⟨i, hiB⟩ :=
            fun h ↦ hjB (eqMinBidders_subset cs B ⟨i, hiB⟩ h)
          have hiMs' : i ∉ eqMinBidders cs B ⟨i, hiB⟩ := hiMs
          rw [ite_eq_right hiMc, ite_eq_right hjMc, ite_eq_right hiMs', ite_eq_right hjMs]
          norm_num
    · -- Subcase 4d: `i ∉ B` and `j ∈ B` (so `atomDelta = 0`, all outputs have cost `0`!)
      have hjB : j ∈ B := by
        by_contra hj
        exact hsym ⟨fun h ↦ absurd h hiB, fun h ↦ absurd h hj⟩
      let M_c := eqMinBidders c B hB
      let M_s := eqMinBidders cs B hB
      by_cases hjMc : j ∈ M_c
      · by_cases hMc_sing : M_c = {j}
        · -- `m_other > c j`: in `c`, `j` wins w.p. 1 -> `(c j + 1, c j + 1)` (Type I, cost 0);
          -- in `cs`, every `l ∈ M_s` gives `c' i = c j < c' j` (Type III, cost 0)!
          have hcj_ge : incC c j j ≤ incC c j i := by
            rw [incC_self, incC_ne _ hij.symm, hpair]
          have hsucc_s : ∀ l ∈ M_s, incC cs l i < incC cs l j := fun l hl ↦ by
            have hli : l ≠ i := fun h ↦ hiB (h ▸ eqMinBidders_subset cs B hB hl)
            by_cases hlj : l = j
            · subst hlj; rw [incC_self, incC_ne _ hij.symm, hcs_i, hcs_j]; omega
            · rw [incC_ne _ hli, incC_ne _ hlj, hcs_i, hcs_j]; omega
          let p_s : ℝ := (M_s.card : ℝ)⁻¹
          have hp_s : 0 ≤ p_s := inv_nonneg.2 (Nat.cast_nonneg _)
          let out : List (ℝ × Atom i j) :=
            (1 / 2, Atom.ge (incC c j) hcj_ge) ::
              M_s.attach.toList.map fun x ↦
                ((1 / 2) * p_s, Atom.lt (incC cs x.1) (hsucc_s x.1 x.2))
          refine ⟨out, ?_, ?_, ?_⟩
          · intro q hq
            simp only [out, List.mem_cons, List.mem_map] at hq
            rcases hq with rfl | ⟨_, _, rfl⟩
            · norm_num
            · positivity
          · intro f
            simp only [out, listExpect, List.map_cons, List.sum_cons, atomExpect]
            change (1 / 2 : ℝ) * f (incC c j) +
              listExpect (M_s.attach.toList.map fun x ↦
                ((1 / 2) * p_s, Atom.lt (incC cs x.1) (hsucc_s x.1 x.2))) f =
              (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
            rw [listExpect_finset]
            simp only [atomExpect]
            rw [Finset.sum_attach (s := M_s) (f := fun l ↦ (1 / 2 : ℝ) * p_s * f (incC cs l)),
              stepExpect_nonempty c hB, stepExpect_nonempty cs hB]
            change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, (M_c.card : ℝ)⁻¹ * f (incC c l)) +
              (1 / 2 : ℝ) * (∑ l ∈ M_s, p_s * f (incC cs l))
            rw [hMc_sing]
            simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          · simp only [out, listCost, List.map_cons, List.sum_cons, atomCost, sub_zero]
            have hcj_cost : ((incC c j i - incC c j j : ℕ) : ℝ) = 0 := by
              rw [incC_self, incC_ne _ hij.symm, hpair, Nat.sub_self, Nat.cast_zero]
            rw [hcj_cost, mul_zero, zero_add]
            change listCost (M_s.attach.toList.map fun x ↦
                ((1 / 2) * p_s, Atom.lt (incC cs x.1) (hsucc_s x.1 x.2))) ≤
              atomDelta B (Atom.pair c hpair)
            rw [listCost_finset]
            simp [atomCost, atomDelta, stepDelta_of_not_mem hiB]
        · -- `j ∈ M_c` and `M_c ≠ {j}`: so `m_other = c j`, `M_s = M_c \ {j}` (size `s ≥ 1`)!
          have hMs_eq : M_s = M_c.erase j := by
            have hother_exists : ∃ r ∈ M_c, r ≠ j := by
              by_contra hnone
              push Not at hnone
              apply hMc_sing
              ext x
              simp only [Finset.mem_singleton]
              exact ⟨fun hx ↦ hnone x hx, fun hx ↦ hx ▸ hjMc⟩
            obtain ⟨r₀, hr₀, hr₀j⟩ := hother_exists
            have hr₀B : r₀ ∈ B := eqMinBidders_subset c B hB hr₀
            have hr₀i : r₀ ≠ i := fun h ↦ hiB (h ▸ hr₀B)
            have hcr₀ : c r₀ = c j := by
              have h1 := (mem_eqMinBidders_iff c B hB r₀).1 hr₀ |>.2 j hjB
              have h2 := (mem_eqMinBidders_iff c B hB j).1 hjMc |>.2 r₀ hr₀B
              omega
            ext l
            rw [Finset.mem_erase, mem_eqMinBidders_iff, mem_eqMinBidders_iff]
            constructor
            · rintro ⟨hlB, hle⟩
              have hli : l ≠ i := fun h ↦ hiB (h ▸ hlB)
              have hlj : l ≠ j := by
                intro h
                have := hle r₀ hr₀B
                rw [h, hcs_other hr₀i hr₀j, hcs_j] at this
                omega
              refine ⟨hlj, hlB, fun r hrB ↦ ?_⟩
              by_cases hrj : r = j
              · rw [hrj]
                have h1 := hle r₀ hr₀B
                rw [hcs_other hli hlj, hcs_other hr₀i hr₀j, hcr₀] at h1
                exact h1
              · have hri : r ≠ i := fun h ↦ hiB (h ▸ hrB)
                have h1 := hle r hrB
                rwa [hcs_other hli hlj, hcs_other hri hrj] at h1
            · rintro ⟨hlj, hlB, hle⟩
              have hli : l ≠ i := fun h ↦ hiB (h ▸ hlB)
              refine ⟨hlB, fun r hrB ↦ ?_⟩
              rw [hcs_other hli hlj]
              by_cases hrj : r = j
              · rw [hrj, hcs_j]
                have h1 := hle j hjB
                omega
              · have hri : r ≠ i := fun h ↦ hiB (h ▸ hrB)
                rw [hcs_other hri hrj]
                exact hle r hrB
          have hcard_rel : M_c.card = M_s.card + 1 := by
            rw [hMs_eq, Finset.card_erase_of_mem hjMc]
            have hpos : 1 ≤ M_c.card := Finset.card_pos.2 ⟨j, hjMc⟩
            omega
          let s : ℝ := M_s.card
          have hs_pos : 0 < s := eqMinBidders_card_pos cs B hB
          have hs1_pos : 0 < s + 1 := by linarith
          have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹ := by
            have hinv : (s + 1)⁻¹ ≤ s⁻¹ := (inv_le_inv₀ hs1_pos hs_pos).2 (by linarith)
            linarith
          have hcj_ge : incC c j j ≤ incC c j i := by
            rw [incC_self, incC_ne _ hij.symm, hpair]
          have hMs_ne : ∀ r ∈ M_s, r ≠ i ∧ r ≠ j := fun r hr ↦ by
            have hrB := eqMinBidders_subset cs B hB hr
            have hrj : r ≠ j := by rw [hMs_eq] at hr; exact (Finset.mem_erase.1 hr).1
            exact ⟨fun h ↦ hiB (h ▸ hrB), hrj⟩
          have hpair_r : ∀ r ∈ M_s, incC c r i = incC c r j + 1 := fun r hr ↦ by
            obtain ⟨hri, hrj⟩ := hMs_ne r hr
            rw [incC_ne _ hri, incC_ne _ hrj, hpair]
          have hlt_r : ∀ r ∈ M_s, incC cs r i < incC cs r j := fun r hr ↦ by
            obtain ⟨hri, hrj⟩ := hMs_ne r hr
            rw [incC_ne _ hri, incC_ne _ hrj, hcs_i, hcs_j]; omega
          let out : List (ℝ × Atom i j) :=
            (1 / 2 * (s + 1)⁻¹, Atom.ge (incC c j) hcj_ge) ::
              ((M_s.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
               (M_s.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.lt (incC cs x.1) (hlt_r x.1 x.2))))
          refine ⟨out, ?_, ?_, ?_⟩
          · intro q hq
            simp only [out, List.mem_cons, List.mem_append, List.mem_map] at hq
            rcases hq with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · positivity
            · positivity
            · exact hdiff_nn
          · intro f
            simp only [out, listExpect, List.map_cons, List.sum_cons, atomExpect]
            change (1 / 2 : ℝ) * (s + 1)⁻¹ * f (incC c j) +
              listExpect ((M_s.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
                (M_s.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.lt (incC cs x.1) (hlt_r x.1 x.2)))) f =
              (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
            rw [listExpect_append, listExpect_finset, listExpect_finset]
            simp only [atomExpect]
            rw [stepExpect_nonempty c hB, stepExpect_nonempty cs hB,
              ← Finset.add_sum_erase M_c (fun l ↦ (M_c.card : ℝ)⁻¹ * f (incC c l)) hjMc]
            have hMc_card : (M_c.card : ℝ) = s + 1 := by
              change (M_c.card : ℝ) = (M_s.card : ℝ) + 1; exact_mod_cast hcard_rel
            rw [hMc_card, ← hMs_eq]
            change _ = (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC c j) +
                ∑ l ∈ M_s, (s + 1)⁻¹ * f (incC c l)) +
              (1 / 2 : ℝ) * (∑ l ∈ M_s, s⁻¹ * f (incC cs l))
            have hswap_r : ∀ r ∈ M_s, swapC i j (incC c r) = incC cs r := fun r hr ↦ by
              obtain ⟨hri, hrj⟩ := hMs_ne r hr
              rw [swapC_incC, Equiv.swap_apply_of_ne_of_ne hri hrj]
            rw [← Finset.sum_add_distrib]
            have hlhs : (∑ x ∈ M_s.attach,
                ((s + 1)⁻¹ * ((1 / 2 : ℝ) * f (incC c x.1) +
                    (1 / 2 : ℝ) * f (swapC i j (incC c x.1))) +
                  ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) * f (incC cs x.1))) =
                ∑ l ∈ M_s,
                  ((1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC c l)) +
                    (1 / 2 : ℝ) * (s⁻¹ * f (incC cs l))) := by
              have hcongr : ∀ x ∈ M_s.attach,
                  (s + 1)⁻¹ * ((1 / 2 : ℝ) * f (incC c x.1) +
                      (1 / 2 : ℝ) * f (swapC i j (incC c x.1))) +
                    ((1 / 2 : ℝ) * s⁻¹ - (1 / 2 : ℝ) * (s + 1)⁻¹) * f (incC cs x.1) =
                  (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC c x.1)) +
                    (1 / 2 : ℝ) * (s⁻¹ * f (incC cs x.1)) := by
                intro ⟨r, hr⟩ _
                rw [hswap_r r hr]
                ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_attach (s := M_s)
                (f := fun l ↦ (1 / 2 : ℝ) * ((s + 1)⁻¹ * f (incC c l)) +
                  (1 / 2 : ℝ) * (s⁻¹ * f (incC cs l)))]
            rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum (a := (1 / 2 : ℝ)),
              ← Finset.mul_sum (a := (1 / 2 : ℝ))]
            ring
          · simp only [out, listCost, List.map_cons, List.sum_cons, atomCost, sub_zero]
            have hcj_cost : ((incC c j i - incC c j j : ℕ) : ℝ) = 0 := by
              rw [incC_self, incC_ne _ hij.symm, hpair, Nat.sub_self, Nat.cast_zero]
            rw [hcj_cost, mul_zero, zero_add]
            change listCost ((M_s.attach.toList.map fun x ↦
                  ((s + 1)⁻¹, Atom.pair (incC c x.1) (hpair_r x.1 x.2))) ++
                (M_s.attach.toList.map fun x ↦
                  ((1 / 2) * s⁻¹ - (1 / 2) * (s + 1)⁻¹, Atom.lt (incC cs x.1) (hlt_r x.1 x.2)))) ≤
              atomDelta B (Atom.pair c hpair)
            rw [listCost_append, listCost_finset, listCost_finset]
            simp [atomCost, atomDelta, stepDelta_of_not_mem hiB]
      · -- `j ∉ M_c` (so `m_other < c j`, and `M_s = M_c` avoiding `{i, j}`)
        have hMeq : M_s = M_c := by
          obtain ⟨r₀, hr₀⟩ := eqMinBidders_nonempty c B hB
          have hr₀B := eqMinBidders_subset c B hB hr₀
          have hr₀i : r₀ ≠ i := fun h ↦ hiB (h ▸ hr₀B)
          have hr₀j : r₀ ≠ j := fun h ↦ hjMc (h ▸ hr₀)
          have hcr₀ : c r₀ < c j := by
            by_contra hge
            push Not at hge
            apply hjMc
            rw [mem_eqMinBidders_iff]
            refine ⟨hjB, fun r hrB ↦
              le_trans hge ((mem_eqMinBidders_iff c B hB r₀).1 hr₀ |>.2 r hrB)⟩
          ext l
          rw [mem_eqMinBidders_iff, mem_eqMinBidders_iff]
          constructor
          · rintro ⟨hlB, hle⟩
            have hli : l ≠ i := fun h ↦ hiB (h ▸ hlB)
            have hlj : l ≠ j := fun h ↦ by
              have := hle r₀ hr₀B; rw [h, hcs_j, hcs_other hr₀i hr₀j] at this; omega
            refine ⟨hlB, fun r hrB ↦ ?_⟩
            by_cases hrj : r = j
            · rw [hrj]
              have := hle r₀ hr₀B
              rw [hcs_other hli hlj, hcs_other hr₀i hr₀j] at this
              omega
            · have hri : r ≠ i := fun h ↦ hiB (h ▸ hrB)
              have := hle r hrB
              rwa [hcs_other hli hlj, hcs_other hri hrj] at this
          · rintro ⟨hlB, hle⟩
            have hli : l ≠ i := fun h ↦ hiB (h ▸ hlB)
            have hlj : l ≠ j := fun h ↦ hjMc (h ▸ (mem_eqMinBidders_iff c B hB l).2 ⟨hlB, hle⟩)
            refine ⟨hlB, fun r hrB ↦ ?_⟩
            rw [hcs_other hli hlj]
            by_cases hrj : r = j
            · rw [hrj, hcs_j]; have := hle r₀ hr₀B; omega
            · have hri : r ≠ i := fun h ↦ hiB (h ▸ hrB)
              rw [hcs_other hri hrj]; exact hle r hrB
        let p : ℝ := (M_c.card : ℝ)⁻¹
        have hp : 0 ≤ p := inv_nonneg.2 (Nat.cast_nonneg _)
        have hMc_ne : ∀ r ∈ M_c, r ≠ i ∧ r ≠ j := fun r hr ↦ by
          have hrB := eqMinBidders_subset c B hB hr
          exact ⟨fun h ↦ hiB (h ▸ hrB), fun h ↦ hjMc (h ▸ hr)⟩
        have hpair_r : ∀ r ∈ M_c, incC c r i = incC c r j + 1 := fun r hr ↦ by
          obtain ⟨hri, hrj⟩ := hMc_ne r hr
          rw [incC_ne _ hri, incC_ne _ hrj, hpair]
        let out : List (ℝ × Atom i j) :=
          M_c.attach.toList.map fun x ↦ (p, Atom.pair (incC c x.1) (hpair_r x.1 x.2))
        refine ⟨out, ?_, ?_, ?_⟩
        · intro q hq
          simp only [out, List.mem_map] at hq
          rcases hq with ⟨_, _, rfl⟩
          exact hp
        · intro f
          simp only [out, listExpect_finset, atomExpect]
          change _ = (1 / 2 : ℝ) * stepExpect c B f + (1 / 2 : ℝ) * stepExpect cs B f
          rw [stepExpect_nonempty c hB, stepExpect_nonempty cs hB]
          change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC c l)) +
            (1 / 2 : ℝ) * (∑ l ∈ M_s, (M_s.card : ℝ)⁻¹ * f (incC cs l))
          rw [hMeq]
          change _ = (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC c l)) +
            (1 / 2 : ℝ) * (∑ l ∈ M_c, p * f (incC cs l))
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_attach (s := M_c)
              (f := fun r ↦ (1 / 2 : ℝ) * (p * f (incC c r)) + (1 / 2 : ℝ) * (p * f (incC cs r)))]
          refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
          obtain ⟨hri, hrj⟩ := hMc_ne r hr
          rw [swapC_incC, Equiv.swap_apply_of_ne_of_ne hri hrj]
          ring
        · simp only [out, listCost_finset, atomCost, mul_zero, Finset.sum_const_zero, sub_zero,
            atomDelta, stepDelta_of_not_mem hiB]
          norm_num

/-- Unified single-atom transition for every atom and every bidder set `B`. -/
private noncomputable def stepAtom {i j : Fin n} (hij : i ≠ j) (B : Finset (Fin n))
    (a : Atom i j) : AtomStep B a :=
  if hB : B.Nonempty then
    match a with
    | .ge c hji => stepAtomGe hij hB c hji
    | .lt c hlt => stepAtomLt hij hB c hlt
    | .pair c hpair => stepAtomPair hij hB c hpair
  else
    by
      have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.1 hB
      subst hBe
      exact stepAtomEmpty a

/-- Lift single-atom transitions linearly to a weighted list of atoms. -/
private noncomputable def stepList {i j : Fin n} (hij : i ≠ j) (B : Finset (Fin n))
    (L : List (ℝ × Atom i j)) : List (ℝ × Atom i j) :=
  L.flatMap fun p ↦ (stepAtom hij B p.2).out.map fun q ↦ (p.1 * q.1, q.2)

private theorem stepList_nonneg {i j : Fin n} (hij : i ≠ j) (B : Finset (Fin n))
    {L : List (ℝ × Atom i j)} (hL : listNonneg L) :
    listNonneg (stepList hij B L) := by
  intro q hq
  simp only [stepList, List.mem_flatMap, List.mem_map] at hq
  rcases hq with ⟨p, hp, r, hr, rfl⟩
  exact mul_nonneg (hL p hp) ((stepAtom hij B p.2).nonneg r hr)

private theorem listExpect_scale {i j : Fin n} (c : ℝ) (L : List (ℝ × Atom i j))
    (f : (Fin n → ℕ) → ℝ) :
    listExpect (L.map fun q ↦ (c * q.1, q.2)) f = c * listExpect L f := by
  induction L with
  | nil => simp [listExpect]
  | cons hd tl ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem listCost_scale {i j : Fin n} (c : ℝ) (L : List (ℝ × Atom i j)) :
    listCost (L.map fun q ↦ (c * q.1, q.2)) = c * listCost L := by
  induction L with
  | nil => simp [listCost]
  | cons hd tl ih =>
    simp only [listCost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem stepList_expect {i j : Fin n} (hij : i ≠ j) (B : Finset (Fin n))
    (L : List (ℝ × Atom i j)) (f : (Fin n → ℕ) → ℝ) :
    listExpect (stepList hij B L) f = listExpect L (fun c ↦ stepExpect c B f) := by
  induction L with
  | nil => simp [stepList, listExpect]
  | cons hd tl ih =>
    rw [stepList, List.flatMap_cons, listExpect_append, listExpect_scale,
      (stepAtom hij B hd.2).expect_eq]
    change hd.1 * atomExpect hd.2 (fun c ↦ stepExpect c B f) + listExpect (stepList hij B tl) f =
      hd.1 * atomExpect hd.2 (fun c ↦ stepExpect c B f) + listExpect tl (fun c ↦ stepExpect c B f)
    rw [ih]

private theorem stepList_cost_le {i j : Fin n} (hij : i ≠ j) (B : Finset (Fin n))
    {L : List (ℝ × Atom i j)} (hL : listNonneg L) :
    listCost (stepList hij B L) - listCost L ≤ listDelta B L := by
  induction L with
  | nil => simp [stepList, listCost, listDelta]
  | cons hd tl ih =>
    have hhd : 0 ≤ hd.1 := hL hd (by simp)
    have htl : listNonneg tl := fun p hp ↦ hL p (by simp [hp])
    have hih := ih htl
    rw [stepList, List.flatMap_cons, listCost_append, listCost_scale]
    change hd.1 * listCost (stepAtom hij B hd.2).out + listCost (stepList hij B tl) -
      (hd.1 * atomCost hd.2 + listCost tl) ≤ hd.1 * atomDelta B hd.2 + listDelta B tl
    have hstep : hd.1 * (listCost (stepAtom hij B hd.2).out - atomCost hd.2) ≤
        hd.1 * atomDelta B hd.2 :=
      mul_le_mul_of_nonneg_left (stepAtom hij B hd.2).cost_le hhd
    linarith

/-- Forward inductive cone invariant: for every `m` and `0/1` valuation `W`, there exists a
nonnegative atom list `L` representing the distribution of bundle counts after `m` rounds whose
potential cost is at most `E[u_i(A_i)] - E[u_i(A_j)]`. -/
private theorem balancedLike_cone_invariant {i j : Fin n} (hij : i ≠ j) :
    ∀ {m : ℕ} (W : AdditiveValuation n m ℝ) (_ : IsZeroOneValuation W),
      ∃ L : List (ℝ × Atom i j),
        listNonneg L ∧
        (∀ f : (Fin n → ℕ) → ℝ,
          ∑ tr : Trace n m,
            (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W) tr).toReal *
              f (prefixCounts tr) = listExpect L f) ∧
        listCost L ≤
          expectedUtility (balancedLikePMF (sincereBids W)) W i i -
            expectedUtility (balancedLikePMF (sincereBids W)) W i j
  | 0, W, _ => by
    refine ⟨[(1, Atom.ge (fun _ ↦ 0) le_rfl)], ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; norm_num
    · intro f
      rw [Finset.sum_eq_single Fin.elim0]
      · have hzero : prefixCounts (Fin.elim0 : Trace n 0) = fun _ ↦ 0 := by
          funext a; exact prefixCounts_zero _ a
        simp [weightedBalancedLikeTracePMF_zero, listExpect, atomExpect, hzero]
      · intro tr _ hne; exact absurd (Subsingleton.elim tr Fin.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [listCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, atomCost,
        Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, balancedLikePMF_eq,
        weightedBalancedLikePMF_eq_map, expectedUtility_eq_sum_itemWinProb,
        Finset.univ_eq_empty, Finset.sum_empty, sub_self, le_rfl]
  | m + 1, W, h01 => by
    let W_prev : AdditiveValuation n m ℝ :=
      ⟨fun a r ↦ W.weight a r.castSucc, fun a r ↦ W.weight_nonneg a r.castSucc⟩
    have h01_prev : IsZeroOneValuation W_prev :=
      (isZeroOneValuation_iff W_prev).2 fun a r ↦ (isZeroOneValuation_iff W).1 h01 a r.castSucc
    have hsinc_prev : sincereBids W_prev = fun a r ↦ sincereBids W a r.castSucc := by
      funext a r
      apply Bool.eq_iff_iff.2
      rw [sincereBids_eq_true_iff, sincereBids_eq_true_iff]
    obtain ⟨L, hL_nn, hL_exp, hL_cost⟩ := balancedLike_cone_invariant hij W_prev h01_prev
    let B := bidders (sincereBids W) (Fin.last m)
    refine ⟨stepList hij B L, stepList_nonneg hij B hL_nn, ?_, ?_⟩
    · intro f
      rw [stepList_expect, ← hL_exp]
      let e : Trace n (m + 1) ≃ Trace n m × Option (Fin n) :=
        { toFun := fun tr ↦ (Fin.init tr, tr (Fin.last m))
          invFun := fun p ↦ (Fin.snoc p.1 p.2 : Trace n (m + 1))
          left_inv := fun tr ↦ Fin.snoc_init_self tr
          right_inv := fun p ↦ Prod.ext (by funext r; simp [Fin.init, Fin.snoc_castSucc])
            (by simp [Fin.snoc_last]) }
      rw [Fintype.sum_equiv e _
        (fun p ↦ (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W)
            (Fin.snoc p.1 p.2 : Trace n (m + 1))).toReal *
          f (prefixCounts (Fin.snoc p.1 p.2 : Trace n (m + 1))))
        (fun tr ↦ by simp [e, Fin.snoc_init_self]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun hist _ ↦ ?_
      rw [stepExpect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [weightedBalancedLikeTracePMF_succ_apply_toReal]
      have hinit : Fin.init (Fin.snoc hist o : Trace n (m + 1)) = hist := by
        funext r; simp [Fin.init, Fin.snoc_castSucc]
      have hlast : (Fin.snoc hist o : Trace n (m + 1)) (Fin.last m) = o := Fin.snoc_last _ _
      have hcnt : prefixCounts (Fin.snoc hist o : Trace n (m + 1)) =
          fun a ↦ prefixCounts hist a + if o = some a then 1 else 0 := by
        funext a; exact prefixCounts_snoc hist o a
      rw [hinit, hlast, hcnt, ← hsinc_prev]
      ring
    · -- Advantage gain at round `Fin.last m` equals `listDelta B L`
      have hgain :
          (expectedUtility (balancedLikePMF (sincereBids W)) W i i -
            expectedUtility (balancedLikePMF (sincereBids W)) W i j) -
          (expectedUtility (balancedLikePMF (sincereBids W_prev)) W_prev i i -
            expectedUtility (balancedLikePMF (sincereBids W_prev)) W_prev i j) =
          listDelta B L := by
        simp only [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map,
          expectedUtility_eq_sum_itemWinProb]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hprev_eq : ∀ target : Fin n,
            ∑ r : Fin m,
              itemWinProb (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W))
                r.castSucc target * W.weight i r.castSucc =
            ∑ r : Fin m,
              itemWinProb (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W_prev))
                r target * W_prev.weight i r := fun target ↦ by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [itemWinProb_weightedBalancedLikeTracePMF_castSucc, ← hsinc_prev]
        rw [hprev_eq i, hprev_eq j]
        have hlast_diff :
            itemWinProb (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W))
              (Fin.last m) i * W.weight i (Fin.last m) -
            itemWinProb (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W))
              (Fin.last m) j * W.weight i (Fin.last m) = listDelta B L := by
          have hstep_eq : ∀ target : Fin n,
              itemWinProb (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W))
                (Fin.last m) target =
              ∑ hist : Trace n m,
                (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W_prev)
                  hist).toReal *
                (weightedBalancedLikeStepPMF (Entitlements.equal n) (prefixCounts hist) B
                  (some target)).toReal := fun target ↦ by
            rw [itemWinProb_eq_sum]
            let e : Trace n (m + 1) ≃ Trace n m × Option (Fin n) :=
              { toFun := fun tr ↦ (Fin.init tr, tr (Fin.last m))
                invFun := fun p ↦ (Fin.snoc p.1 p.2 : Trace n (m + 1))
                left_inv := fun tr ↦ Fin.snoc_init_self tr
                right_inv := fun p ↦ Prod.ext (by funext r; simp [Fin.init, Fin.snoc_castSucc])
                  (by simp [Fin.snoc_last]) }
            rw [Fintype.sum_equiv e _
              (fun p ↦ if p.2 = some target then
                (weightedBalancedLikeTracePMF (Entitlements.equal n) (sincereBids W)
                  (Fin.snoc p.1 p.2 : Trace n (m + 1))).toReal else 0)
              (fun tr ↦ by simp [e, Fin.snoc_init_self]), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun hist _ ↦ ?_
            rw [Finset.sum_eq_single (some target)]
            · rw [ite_eq_left rfl, weightedBalancedLikeTracePMF_succ_apply_toReal]
              have hinit : Fin.init (Fin.snoc hist (some target) : Trace n (m + 1)) = hist := by
                funext r; simp [Fin.init, Fin.snoc_castSucc]
              have hlast : (Fin.snoc hist (some target) : Trace n (m + 1)) (Fin.last m) =
                  some target := Fin.snoc_last _ _
              rw [hinit, hlast, ← hsinc_prev]
            · intro o _ ho; rw [ite_eq_right ho]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hstep_eq i, hstep_eq j, ← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
          have hdelta_expect : listDelta B L = listExpect L (stepDelta i j B) := by
            clear hL_exp hL_cost hL_nn
            induction L with
            | nil => simp [listDelta, listExpect]
            | cons hd tl ih =>
              change hd.1 * atomDelta B hd.2 + listDelta B tl =
                hd.1 * atomExpect hd.2 (stepDelta i j B) + listExpect tl (stepDelta i j B)
              rw [ih]
              cases hd.2 <;> simp [atomDelta, atomExpect]
          rw [hdelta_expect, ← hL_exp]
          refine Finset.sum_congr rfl fun hist _ ↦ ?_
          by_cases hiB : i ∈ B
          · have hw1 : W.weight i (Fin.last m) = 1 :=
              h01.eq_one_of_pos ((mem_bidders_sincereBids W (Fin.last m) i).1 hiB)
            rw [hw1, mul_one, stepDelta, ite_eq_left hiB]
            ring
          · have hw0 : W.weight i (Fin.last m) = 0 :=
              IsZeroOneValuation.eq_zero_of_not_pos
                (mt (mem_bidders_sincereBids W (Fin.last m) i).2 hiB)
            rw [hw0, mul_zero, stepDelta_of_not_mem hiB, mul_zero]
        linarith
      have hstep := stepList_cost_le hij B hL_nn
      linarith

end ConeProof

/-- **Theorem 6 (ex-ante part)** (`main.tex:484-486`): The equal-entitlement Balanced LIKE
mechanism is ex-ante envy-free for every number of agents `n`, every number of items `m`, and
every `0/1` additive valuation profile. -/
theorem balancedLike_isExAnteEnvyFree {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (h01 : IsZeroOneValuation W) :
    IsExAnteEnvyFree (balancedLikePMF (sincereBids W)) W := by
  rw [isExAnteEnvyFree_iff]
  intro i j
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · obtain ⟨L, hL_nn, _, hL_cost⟩ := balancedLike_cone_invariant hij W h01
    have h0 : 0 ≤ listCost L := listCost_nonneg hL_nn
    linarith

/-- Corollary: Weighted Balanced LIKE is ex-ante weighted envy-free whenever all agents have equal
entitlements (`IsEqualEntitlements w`) and `0/1` utilities. -/
theorem weightedBalancedLike_isExAnteWeightedEnvyFree_of_equal {n m : ℕ}
    {w : Entitlements n} (heq : IsEqualEntitlements w)
    (W : AdditiveValuation n m ℝ) (h01 : IsZeroOneValuation W) :
    IsExAnteWeightedEnvyFree w (weightedBalancedLikePMF w (sincereBids W)) W := by
  rw [isExAnteWeightedEnvyFree_iff]
  intro i j
  rw [weightedBalancedLikePMF_of_equal heq, (isEqualEntitlements_iff w).1 heq j i]
  exact div_le_div_of_nonneg_right
    ((isExAnteEnvyFree_iff _ _).1 (balancedLike_isExAnteEnvyFree W h01) i j) (w.weight_nonneg i)

end Papers.arxiv_2304_08864
