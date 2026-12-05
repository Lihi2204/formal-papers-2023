module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Papers.arxiv_2303_04113.CycleDecomposition
public import Papers.arxiv_2303_04113.ElemSymmInterval

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card

/-!
# Cycle-Ordered Weighted Permutations and Hypersimplex Ehrhart Coefficients

This module formalizes cycle-ordered weighted permutations
(`Combinatorics.CycleOrderedWeightedPerm`) from Section 2 of Daniel McGinnis,
*Ehrhart positivity for a certain class of panhandle matroids* (`arXiv:2303.04113`), the
lexicographic bijection counting descent-weighted pairs (`k^m`), fixed-permutation and
shifted-weight enumerations, the signed subset-cycle cancellation engine, and Theorem 2.2
interpreting the coefficients of $(n - 1)! \mathrm{ehr}(\Delta_{k, n}, t)$.

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.CycleOrderedWeightedPerm`,
  `Papers.arxiv_2303_04113.Combinatorics.cowpOfTypeFinset`,
  `Papers.arxiv_2303_04113.Combinatorics.CycleOrderedWeightedPerm.IsOfType`,
  `Papers.arxiv_2303_04113.Combinatorics.CycleOrderedWeightedPerm.IsCompatible`:
  cycle-ordered weighted permutations `(σ, p, w)`, type `(n, m, k)`, and compatibility.
- `Papers.arxiv_2303_04113.Combinatorics.lastZeroWeightedPairs`,
  `Papers.arxiv_2303_04113.Combinatorics.card_lastZeroWeightedPairs`,
  `Papers.arxiv_2303_04113.Combinatorics.card_filter_cowp_perm_eq_and_le_weight`,
  `Papers.arxiv_2303_04113.Combinatorics.card_cowp_of_perm_eq`,
  `Papers.arxiv_2303_04113.Combinatorics.card_cowpOfTypeFinset`:
  descent-weighted pair bijection (`k^m`), shifted-weight enumeration, and
  `k^m * n.stirlingFirst (m + 1)`.
- `Papers.arxiv_2303_04113.Combinatorics.card_filter_cowp_cycles_subset_and_le_weight`,
  `Papers.arxiv_2303_04113.Combinatorics.signed_elemSymmInterval_eq_sum_cowp_subset`,
  `Papers.arxiv_2303_04113.Combinatorics.card_compatible_cowp_eq_hypersimplex_coeff`:
  signed subset-cycle engine and combinatorial formula for the Ehrhart coefficients of
  hypersimplices.

## Source correspondence

In `main.tex` (`\label{Hypersimplex}`, lines 188–252):

- `\label{def:main}` (lines 188–212): `Combinatorics.CycleOrderedWeightedPerm`,
  `Combinatorics.CycleOrderedWeightedPerm.orderedCycle`,
  `Combinatorics.CycleOrderedWeightedPerm.totalWeight`,
  `Combinatorics.CycleOrderedWeightedPerm.descentCount`,
  `Combinatorics.CycleOrderedWeightedPerm.IsOfType`,
  `Combinatorics.cowpOfTypeFinset`,
  `Combinatorics.CycleOrderedWeightedPerm.IsCompatible`.
- `\label{thm:CombInt}` (lines 214–252): `Combinatorics.card_cowp_of_perm_eq`,
  `Combinatorics.card_cowpOfTypeFinset`,
  `Combinatorics.card_filter_cowp_perm_eq_and_le_weight`,
  `Combinatorics.signed_elemSymmInterval_eq_sum_cowp_subset`,
  `Combinatorics.card_compatible_cowp_eq_hypersimplex_coeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open scoped Finset Polynomial

namespace Combinatorics

/-- A cycle-ordered, weighted permutation `(σ, p, w)` of `Fin n`:
- `perm`: a permutation `σ` of `Fin n`,
- `orderPerm`: a permutation `p` of `Fin #(permCycles perm)` satisfying `p(last) = 0` whenever
  `0 < #(permCycles perm)` (corresponding to $p(m) = 1$ in `1`-indexed `[m]`),
- `weight`: a nonnegative integer weight function on cycles, canonically zero outside
  `permCycles perm`. -/
@[ext]
structure CycleOrderedWeightedPerm (n : ℕ) where
  /-- Underlying permutation `σ` of `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- Permutation `p` ordering the cycles of `perm` according to their minimum elements. -/
  orderPerm : Equiv.Perm (Fin #(permCycles perm))
  /-- Normalization condition placing the cycle containing `0` (`1` in `[n]`) last in the
  ordering. -/
  last_eq_zero : ∀ h : 0 < #(permCycles perm),
    orderPerm ⟨#(permCycles perm) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩
  /-- Weight assigned to each cycle (zero outside `permCycles perm`). -/
  weight : Finset (Fin n) → ℕ
  /-- Canonical support condition ensuring `weight` vanishes outside `permCycles perm`. -/
  weight_eq_zero_of_notMem : ∀ c ∉ permCycles perm, weight c = 0

namespace CycleOrderedWeightedPerm

/-- Computable `DecidableEq` instance on `CycleOrderedWeightedPerm n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (CycleOrderedWeightedPerm n) := fun x y ↦
  if hp : x.perm = y.perm then
    if ho : ∀ j : Fin #(permCycles x.perm),
        (x.orderPerm j : ℕ) = (y.orderPerm (finCongr (by rw [hp]) j) : ℕ) then
      if hw : ∀ c ∈ permCycles x.perm, x.weight c = y.weight c then
        isTrue <| by
          cases x with
          | mk perm₁ orderPerm₁ last₁ weight₁ hnot₁ =>
            cases y with
            | mk perm₂ orderPerm₂ last₂ weight₂ hnot₂ =>
              dsimp only at hp ho hw; subst hp
              have ho' : orderPerm₁ = orderPerm₂ := Equiv.ext fun j ↦ Fin.ext (ho j)
              subst ho'; congr; funext c
              by_cases hc : c ∈ permCycles perm₁
              · exact hw c hc
              · rw [hnot₁ c hc, hnot₂ c hc]
      else isFalse fun h ↦ hw fun c _ ↦ by rw [h]
    else isFalse fun h ↦ ho <| by subst h; intro j; rfl
  else isFalse fun h ↦ hp (congr_arg perm h)

/-- The `j`-th cycle of `x : CycleOrderedWeightedPerm n` in the ordering determined by
`x.orderPerm`. -/
def orderedCycle {n : ℕ} (x : CycleOrderedWeightedPerm n) (j : Fin #(permCycles x.perm)) :
    Finset (Fin n) :=
  permSortedCycle x.perm (x.orderPerm j)

/-- Unfolded definition of `CycleOrderedWeightedPerm.orderedCycle`. -/
theorem orderedCycle_def {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) :
    x.orderedCycle j = permSortedCycle x.perm (x.orderPerm j) := rfl

/-- The `j`-th ordered cycle belongs to `permCycles x.perm`. -/
theorem orderedCycle_mem_permCycles {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) : x.orderedCycle j ∈ permCycles x.perm :=
  permSortedCycle_mem_permCycles x.perm _

/-- `x.orderedCycle` is injective. -/
theorem orderedCycle_injective {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    Function.Injective x.orderedCycle :=
  (permSortedCycle_injective x.perm).comp x.orderPerm.injective

/-- Computable bijection `Fin #(permCycles x.perm) ≃ permCycles x.perm` enumerating cycles in
their `x.orderPerm` order. -/
def orderedCycleEquiv {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    Fin #(permCycles x.perm) ≃ permCycles x.perm :=
  x.orderPerm.trans (permSortedCycleEquiv x.perm)

@[simp]
theorem orderedCycleEquiv_apply_coe {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) :
    (x.orderedCycleEquiv j : Finset (Fin n)) = x.orderedCycle j := rfl

/-- Summing a function over `permCycles x.perm` agrees with summing along `x.orderedCycle`. -/
theorem sum_orderedCycle {n : ℕ} {M : Type*} [AddCommMonoid M] (x : CycleOrderedWeightedPerm n)
    (f : Finset (Fin n) → M) :
    ∑ j : Fin #(permCycles x.perm), f (x.orderedCycle j) = ∑ c ∈ permCycles x.perm, f c := by
  rw [← Finset.sum_coe_sort (permCycles x.perm), ← x.orderedCycleEquiv.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ (x.orderedCycleEquiv_apply_coe j).symm ▸ rfl

/-- Minimum element of the `j`-th ordered cycle `x.orderedCycle j`. -/
def orderedCycleMin {n : ℕ} (x : CycleOrderedWeightedPerm n) (j : Fin #(permCycles x.perm)) :
    Fin n :=
  permCycleMinOrderEmb x.perm (x.orderPerm j)

/-- Unfolded definition of `CycleOrderedWeightedPerm.orderedCycleMin`. -/
theorem orderedCycleMin_def {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) :
    x.orderedCycleMin j = permCycleMinOrderEmb x.perm (x.orderPerm j) := rfl

@[simp]
theorem min'_orderedCycle {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) :
    (x.orderedCycle j).min' (nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles j)) =
      x.orderedCycleMin j :=
  min'_permSortedCycle x.perm (x.orderPerm j)

/-- A position `j` is a descent of `x.orderPerm` iff the minimum element of the `(j + 1)`-th
ordered cycle is strictly smaller than that of the `j`-th ordered cycle. -/
theorem isDescentAt_orderPerm_iff {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (j : Fin #(permCycles x.perm)) :
    x.orderPerm.IsDescentAt j ↔
      ∃ h : (j : ℕ) + 1 < #(permCycles x.perm),
        x.orderedCycleMin ⟨(j : ℕ) + 1, h⟩ < x.orderedCycleMin j := by
  rw [Equiv.Perm.isDescentAt_iff]
  exact exists_congr fun _ ↦ ((permCycleMinOrderEmb x.perm).lt_iff_lt).symm

/-- For `0 < n`, the last cycle in `x.orderedCycle` is the cycle containing `0 : Fin n`. -/
theorem orderedCycle_last_eq_permCycleOfElem_zero {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (hn : 0 < n) (h : 0 < #(permCycles x.perm)) :
    x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt h Nat.one_pos⟩ =
      permCycleOfElem x.perm ⟨0, hn⟩ := by
  rw [orderedCycle_def, x.last_eq_zero h, permSortedCycle_zero_eq_permCycleOfElem_zero x.perm hn h]

/-- Total weight $w(\sigma) = \sum_{\mathfrak{c} \in C(\sigma)} w(\mathfrak{c})$ of a
cycle-ordered weighted permutation. -/
def totalWeight {n : ℕ} (x : CycleOrderedWeightedPerm n) : ℕ :=
  ∑ c ∈ permCycles x.perm, x.weight c

/-- Unfolded definition of `CycleOrderedWeightedPerm.totalWeight`. -/
theorem totalWeight_def {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    x.totalWeight = ∑ c ∈ permCycles x.perm, x.weight c := rfl

/-- Descent count $\mathrm{des}(p)$ of the cycle-ordering permutation `x.orderPerm`. -/
def descentCount {n : ℕ} (x : CycleOrderedWeightedPerm n) : ℕ :=
  x.orderPerm.descentCount

/-- Unfolded definition of `CycleOrderedWeightedPerm.descentCount`. -/
theorem descentCount_def {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    x.descentCount = x.orderPerm.descentCount := rfl

/-- A cycle-ordered weighted permutation `x` of `Fin n` is of type `(n, m, k)` if `x.perm` has `m`
cycles and `x.totalWeight + x.descentCount = k`. -/
def IsOfType {n : ℕ} (x : CycleOrderedWeightedPerm n) (m k : ℕ) : Prop :=
  #(permCycles x.perm) = m ∧ x.totalWeight + x.descentCount = k

/-- Unfolded definition of `CycleOrderedWeightedPerm.IsOfType`. -/
theorem isOfType_def {n : ℕ} (x : CycleOrderedWeightedPerm n) (m k : ℕ) :
    x.IsOfType m k = (#(permCycles x.perm) = m ∧ x.totalWeight + x.descentCount = k) := rfl

@[simp, grind =]
theorem isOfType_iff {n : ℕ} (x : CycleOrderedWeightedPerm n) (m k : ℕ) :
    x.IsOfType m k ↔ #(permCycles x.perm) = m ∧ x.totalWeight + x.descentCount = k := Iff.rfl

/-- Decidability of `CycleOrderedWeightedPerm.IsOfType`. -/
instance instDecidableIsOfType {n : ℕ} (x : CycleOrderedWeightedPerm n) (m k : ℕ) :
    Decidable (x.IsOfType m k) :=
  inferInstanceAs (Decidable (#(permCycles x.perm) = m ∧ x.totalWeight + x.descentCount = k))

/-- Compatibility of `x : CycleOrderedWeightedPerm n` with a positive-integer weight tuple
`c : Fin n → ℕ`: every cycle `C ∈ permCycles x.perm` satisfies `x.weight C < ∑ i ∈ C, c i`. -/
def IsCompatible {n : ℕ} (c : Fin n → ℕ) (x : CycleOrderedWeightedPerm n) : Prop :=
  ∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i

/-- Unfolded definition of `CycleOrderedWeightedPerm.IsCompatible`. -/
theorem isCompatible_def {n : ℕ} (c : Fin n → ℕ) (x : CycleOrderedWeightedPerm n) :
    x.IsCompatible c = (∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i) := rfl

@[simp, grind =]
theorem isCompatible_iff {n : ℕ} {c : Fin n → ℕ} {x : CycleOrderedWeightedPerm n} :
    x.IsCompatible c ↔ ∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i := Iff.rfl

/-- Decidability of `CycleOrderedWeightedPerm.IsCompatible`. -/
instance instDecidablePredIsCompatible {n : ℕ} (c : Fin n → ℕ) :
    DecidablePred (IsCompatible c) :=
  fun x ↦ inferInstanceAs (Decidable (∀ C ∈ permCycles x.perm, x.weight C < ∑ i ∈ C, c i))

/-- `(1, …, 1)`-compatibility requires `x.weight C < #C` on every cycle `C ∈ permCycles x.perm`. -/
theorem isCompatible_ones_iff {n : ℕ} {x : CycleOrderedWeightedPerm n} :
    x.IsCompatible (fun _ ↦ 1) ↔ ∀ C ∈ permCycles x.perm, x.weight C < #C := by
  simp [isCompatible_iff]

end CycleOrderedWeightedPerm

/-- Finset of all cycle-ordered weighted permutations of `Fin n` of type `(n, m, k)`. -/
def cowpOfTypeFinset (n m k : ℕ) : Finset (CycleOrderedWeightedPerm n) :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #(permCycles σ) = m).biUnion fun σ ↦
    (Finset.univ :
      Finset (Equiv.Perm (Fin #(permCycles σ)) × (permCycles σ → Fin (k + 1)))).biUnion fun pw ↦
      let w : Finset (Fin n) → ℕ :=
        fun c ↦ if hc : c ∈ permCycles σ then (pw.2 ⟨c, hc⟩ : ℕ) else 0
      if hcond :
          (∀ h : 0 < #(permCycles σ),
            pw.1 ⟨#(permCycles σ) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩) ∧
          (∑ c ∈ permCycles σ, w c) + pw.1.descentCount = k then
        {⟨σ, pw.1, hcond.1, w, fun _ hc ↦ dite_eq_right hc⟩}
      else ∅

/-- Unfolded definition of `Combinatorics.cowpOfTypeFinset`. -/
theorem cowpOfTypeFinset_def (n m k : ℕ) :
    cowpOfTypeFinset n m k =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #(permCycles σ) = m).biUnion fun σ ↦
        (Finset.univ :
          Finset (Equiv.Perm (Fin #(permCycles σ)) × (permCycles σ → Fin (k + 1)))).biUnion
          fun pw ↦
            let w : Finset (Fin n) → ℕ :=
              fun c ↦ if hc : c ∈ permCycles σ then (pw.2 ⟨c, hc⟩ : ℕ) else 0
            if hcond :
                (∀ h : 0 < #(permCycles σ),
                  pw.1 ⟨#(permCycles σ) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩) ∧
                (∑ c ∈ permCycles σ, w c) + pw.1.descentCount = k then
              {⟨σ, pw.1, hcond.1, w, fun _ hc ↦ dite_eq_right hc⟩}
            else ∅ := rfl

@[simp, grind =]
theorem mem_cowpOfTypeFinset_iff {n m k : ℕ} {x : CycleOrderedWeightedPerm n} :
    x ∈ cowpOfTypeFinset n m k ↔ x.IsOfType m k := by
  rw [cowpOfTypeFinset_def, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, hx⟩
    obtain ⟨pw, -, hx⟩ := Finset.mem_biUnion.mp hx
    dsimp only at hx; split_ifs at hx with hcond
    · rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨(Finset.mem_filter.mp hσ).2, hcond.2⟩
    · exact absurd hx (Finset.notMem_empty _)
  · rintro ⟨hm, hk⟩
    refine ⟨x.perm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, Finset.mem_biUnion.mpr ?_⟩
    have hlt : ∀ c : permCycles x.perm, x.weight c.1 < k + 1 := fun c ↦ by
      have hle : x.weight c.1 ≤ ∑ d ∈ permCycles x.perm, x.weight d :=
        Finset.single_le_sum (f := x.weight) (fun _ _ ↦ Nat.zero_le _) c.2
      rw [← CycleOrderedWeightedPerm.totalWeight_def] at hle; omega
    let w₀ : permCycles x.perm → Fin (k + 1) := fun c ↦ ⟨x.weight c.1, hlt c⟩
    have hw_eq : (fun c ↦ if hc : c ∈ permCycles x.perm then (w₀ ⟨c, hc⟩ : ℕ) else 0) =
        x.weight := by
      funext c; by_cases hc : c ∈ permCycles x.perm <;>
        simp [w₀, hc, x.weight_eq_zero_of_notMem c]
    refine ⟨(x.orderPerm, w₀), Finset.mem_univ _, ?_⟩
    dsimp only
    have hcond :
        (∀ h : 0 < #(permCycles x.perm),
          x.orderPerm ⟨#(permCycles x.perm) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩) ∧
        (∑ c ∈ permCycles x.perm,
          (if hc : c ∈ permCycles x.perm then (w₀ ⟨c, hc⟩ : ℕ) else 0)) +
          x.orderPerm.descentCount = k := by rw [hw_eq]; exact ⟨x.last_eq_zero, hk⟩
    rw [dite_eq_left hcond, Finset.mem_singleton]
    ext1 <;> [rfl; rfl; exact hw_eq.symm]

/-- Finset of descent-weighted pairs `(p, w)` where `p : Equiv.Perm (Fin (m + 1))` satisfies
`p (Fin.last m) = 0` and `p.descentCount + ∑ j, w j = k`. -/
def lastZeroWeightedPairs (m k : ℕ) :
    Finset (Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → ℕ)) :=
  (Finset.univ :
    Finset (Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → Fin (k + 1)))).biUnion fun pw ↦
    if pw.1 (Fin.last m) = 0 ∧ pw.1.descentCount + ∑ j : Fin (m + 1), (pw.2 j : ℕ) = k then
      {(pw.1, fun j ↦ (pw.2 j : ℕ))}
    else ∅

/-- Unfolded definition of `Combinatorics.lastZeroWeightedPairs`. -/
theorem lastZeroWeightedPairs_def (m k : ℕ) :
    lastZeroWeightedPairs m k =
      (Finset.univ :
        Finset (Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → Fin (k + 1)))).biUnion fun pw ↦
        if pw.1 (Fin.last m) = 0 ∧
            pw.1.descentCount + ∑ j : Fin (m + 1), (pw.2 j : ℕ) = k then
          {(pw.1, fun j ↦ (pw.2 j : ℕ))}
        else ∅ := rfl

@[simp, grind =]
theorem mem_lastZeroWeightedPairs_iff {m k : ℕ}
    {pw : Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → ℕ)} :
    pw ∈ lastZeroWeightedPairs m k ↔
      pw.1 (Fin.last m) = 0 ∧ pw.1.descentCount + ∑ j : Fin (m + 1), pw.2 j = k := by
  rw [lastZeroWeightedPairs_def, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨qv, -, hmem⟩
    split_ifs at hmem with hcond
    · rcases Finset.mem_singleton.mp hmem with rfl; exact hcond
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨hlast, hsum⟩
    have hlt : ∀ j : Fin (m + 1), pw.2 j < k + 1 := fun j ↦ by
      have hle : pw.2 j ≤ ∑ i : Fin (m + 1), pw.2 i :=
        Finset.single_le_sum (f := pw.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact ⟨(pw.1, fun j ↦ ⟨pw.2 j, hlt j⟩), Finset.mem_univ _,
      by rw [ite_eq_left ⟨hlast, hsum⟩, Finset.mem_singleton]⟩

private def stepCumul {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) : ℕ :=
  (#{u : Fin m | u.val < j.val ∧ p u.succ < p u.castSucc}) +
    ∑ v : Fin (m + 1) with v.val ≤ j.val, w v

private lemma stepCumul_zero {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ) :
    stepCumul p w 0 = w 0 := by
  have h1 : Finset.univ.filter (fun u : Fin m ↦ u.val < 0 ∧ p u.succ < p u.castSucc) = ∅ := by
    ext u; simp
  have h2 : Finset.univ.filter (fun v : Fin (m + 1) ↦ v.val ≤ 0) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    omega
  rw [stepCumul, Fin.val_zero, h1, h2, Finset.card_empty, zero_add, Finset.sum_singleton]

private lemma stepCumul_succ {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ)
    (u : Fin m) :
    stepCumul p w u.succ =
      stepCumul p w u.castSucc + w u.succ + (if p u.succ < p u.castSucc then 1 else 0) := by
  rw [stepCumul, stepCumul, Fin.val_succ, Fin.val_castSucc]
  have hsum_v : Finset.univ.filter (fun v : Fin (m + 1) ↦ v.val ≤ u.val + 1) =
      insert u.succ (Finset.univ.filter fun v : Fin (m + 1) ↦ v.val ≤ u.val) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ]; omega
  rw [hsum_v, Finset.sum_insert (by simp)]
  by_cases hdes : p u.succ < p u.castSucc
  · have hfilt : Finset.univ.filter
        (fun a : Fin m ↦ a.val < u.val + 1 ∧ p a.succ < p a.castSucc) =
        insert u (Finset.univ.filter fun a : Fin m ↦ a.val < u.val ∧ p a.succ < p a.castSucc) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun ⟨hlt, hp⟩ ↦ (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).elim
          (fun e ↦ Or.inl (Fin.ext e)) (fun l ↦ Or.inr ⟨l, hp⟩),
        fun h ↦ h.elim (fun e ↦ by subst e; exact ⟨Nat.lt_succ_self _, hdes⟩)
          fun ⟨l, hp⟩ ↦ ⟨Nat.lt_succ_of_lt l, hp⟩⟩
    rw [ite_eq_left hdes, hfilt, Finset.card_insert_of_notMem (by simp)]; omega
  · have hfilt : Finset.univ.filter
        (fun a : Fin m ↦ a.val < u.val + 1 ∧ p a.succ < p a.castSucc) =
        Finset.univ.filter (fun a : Fin m ↦ a.val < u.val ∧ p a.succ < p a.castSucc) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨l, hp⟩ ↦ ⟨Nat.lt_succ_of_lt l, hp⟩⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | l
      · exact absurd ((Fin.ext heq : a = u) ▸ hp) hdes
      · exact l
    rw [ite_eq_right hdes, hfilt]; omega

private lemma stepCumul_last {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ) :
    stepCumul p w (Fin.last m) = p.descentCount + ∑ v : Fin (m + 1), w v := by
  rw [stepCumul, Fin.val_last, Equiv.Perm.descentCount_succ_eq_card_filter]
  congr 1
  · congr 1; ext u; simp
  · refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ ?_
    exact absurd (Nat.lt_succ_iff.mp v.isLt) (by simpa using hnot)

private lemma stepCumul_mono {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ) :
    Monotone (stepCumul p w) :=
  Fin.monotone_iff_le_succ.mpr fun u ↦ by rw [stepCumul_succ]; omega

private lemma stepCumul_stable {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → ℕ)
    {i j : Fin (m + 1)} (hij : i ≤ j) (hF : stepCumul p w i = stepCumul p w j) :
    p i ≤ p j := by
  have hgo : ∀ d (a b : Fin (m + 1)), (a : ℕ) + d = (b : ℕ) →
      stepCumul p w a = stepCumul p w b → p a ≤ p b := fun d ↦ by
    induction d with
    | zero => intro a b hab _; rw [show a = b from Fin.ext (by omega)]
    | succ d ih =>
      intro a b hab hFab
      let u : Fin m := ⟨a.val, by omega⟩
      have hu_cast : u.castSucc = a := Fin.ext rfl
      have h1 := stepCumul_mono p w (Fin.castSucc_le_succ u)
      have h2 := stepCumul_mono p w (Fin.le_def.mpr (by simp [u]; omega) : u.succ ≤ b)
      have hFeq2 : stepCumul p w u.succ = stepCumul p w b := by rw [hu_cast] at h1; omega
      have hsu := stepCumul_succ p w u
      have hnot_des : ¬ p u.succ < p u.castSucc := fun hdes ↦ by
        rw [ite_eq_left hdes] at hsu; rw [hu_cast] at h1 hsu; omega
      exact (hu_cast ▸ not_lt.mp hnot_des).trans (ih u.succ b (by simp [u]; omega) hFeq2)
  exact hgo ((j : ℕ) - (i : ℕ)) i j (Nat.add_sub_of_le (Fin.le_def.mp hij)) hF

/-- For all `m, k : ℕ`, the number of pairs `(p, w)` with `p : Equiv.Perm (Fin (m + 1))`,
`p (Fin.last m) = 0`, and `p.descentCount + ∑ j, w j = k` equals `k ^ m`. -/
theorem card_lastZeroWeightedPairs (m k : ℕ) : #(lastZeroWeightedPairs m k) = k ^ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have huniq : lastZeroWeightedPairs 0 k = {(1, fun _ ↦ k)} := by
      ext pw; rw [mem_lastZeroWeightedPairs_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      have hp : pw.1 = 1 := Equiv.ext fun j ↦ by rw [Fin.eq_zero (pw.1 j), Fin.eq_zero j]; rfl
      rw [hp, Equiv.Perm.descentCount_one, zero_add, Fin.sum_univ_one] at hsum
      exact Prod.ext hp (funext fun j ↦ by rw [Fin.eq_zero j]; exact hsum)
    rw [huniq, Finset.card_singleton, pow_zero]
  · rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hemp : lastZeroWeightedPairs (d + 1) 0 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun pw hpw ↦ by
          obtain ⟨hlast, hsum⟩ := mem_lastZeroWeightedPairs_iff.mp hpw
          let u₀ : Fin (d + 1) := Fin.last d
          have hlt : pw.1 u₀.succ < pw.1 u₀.castSucc := by
            have hs : u₀.succ = Fin.last (d + 1) := Fin.succ_last d
            rw [hs, hlast]
            have hne : pw.1 u₀.castSucc ≠ 0 := by
              rw [← hlast, ← hs]; exact pw.1.injective.ne u₀.castSucc_lt_succ.ne
            exact Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
          have hpos : 0 < pw.1.descentCount := by
            rw [Equiv.Perm.descentCount_def]
            exact Finset.card_pos.mpr ⟨u₀.castSucc,
              (Equiv.Perm.castSucc_mem_descentSet_iff pw.1 u₀).mpr hlt⟩
          omega
      rw [hemp, Finset.card_empty, zero_pow hm0]
    · rw [← show #(Finset.univ : Finset (Fin m → Fin k)) = k ^ m by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]
      symm
      let mkF : (Fin m → Fin k) → (Fin (m + 1) → ℕ) := fun g ↦ Fin.cases k (fun a ↦ (g a : ℕ))
      let mkW : (Fin (m + 1) → ℕ) → Equiv.Perm (Fin (m + 1)) → (Fin (m + 1) → ℕ) :=
        fun f p ↦ Fin.cases (f (p 0)) fun u ↦
          f (p u.succ) - f (p u.castSucc) - (if p u.succ < p u.castSucc then 1 else 0)
      let mkPair : (Fin m → Fin k) → Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → ℕ) :=
        fun g ↦ (Tuple.sort (mkF g), mkW (mkF g) (Tuple.sort (mkF g)))
      have hmk_step : ∀ (g : Fin m → Fin k) (j : Fin (m + 1)),
          stepCumul (mkPair g).1 (mkPair g).2 j = mkF g ((mkPair g).1 j) := by
        intro g j
        obtain ⟨hmono, hstab⟩ := Tuple.eq_sort_iff.mp (rfl : (mkPair g).1 = Tuple.sort (mkF g))
        refine Fin.induction (by rw [stepCumul_zero]; rfl) (fun u ih ↦ ?_) j
        rw [stepCumul_succ, ih]
        change mkF g ((mkPair g).1 u.castSucc) +
            (mkF g ((mkPair g).1 u.succ) - mkF g ((mkPair g).1 u.castSucc) -
              (if (mkPair g).1 u.succ < (mkPair g).1 u.castSucc then 1 else 0)) +
            (if (mkPair g).1 u.succ < (mkPair g).1 u.castSucc then 1 else 0) =
          mkF g ((mkPair g).1 u.succ)
        have hle : mkF g ((mkPair g).1 u.castSucc) ≤ mkF g ((mkPair g).1 u.succ) :=
          hmono (Fin.castSucc_le_succ u)
        split_ifs with hdes
        · have hne : mkF g ((mkPair g).1 u.castSucc) ≠ mkF g ((mkPair g).1 u.succ) := fun heq ↦
            not_lt_of_ge (hstab (Fin.castSucc_le_succ u) heq) hdes
          omega
        · omega
      refine Finset.card_bij (fun g _ ↦ mkPair g) ?_ ?_ ?_
      · intro g _
        rw [mem_lastZeroWeightedPairs_iff]
        have hmono : Monotone (mkF g ∘ (mkPair g).1) := Tuple.monotone_sort (mkF g)
        have hlast : (mkPair g).1 (Fin.last m) = 0 := by
          have hk_le : k ≤ mkF g ((mkPair g).1 (Fin.last m)) := by
            have h0 : mkF g ((mkPair g).1 ((mkPair g).1.symm 0)) = k := by simp [mkF]
            exact h0 ▸ hmono (Fin.le_last _)
          rcases Fin.eq_zero_or_eq_succ ((mkPair g).1 (Fin.last m)) with h0 | ⟨a, ha⟩
          · exact h0
          · exfalso; rw [ha] at hk_le; exact not_lt_of_ge hk_le (g a).isLt
        have htot := hmk_step g (Fin.last m)
        rw [stepCumul_last, hlast] at htot
        exact ⟨hlast, htot⟩
      · intro g₁ _ g₂ _ heq
        funext a; apply Fin.ext
        have h1 := hmk_step g₁ ((mkPair g₁).1.symm a.succ)
        have h2 := hmk_step g₂ ((mkPair g₂).1.symm a.succ)
        simp only [Equiv.apply_symm_apply] at h1 h2
        change mkF g₁ a.succ = mkF g₂ a.succ
        rw [← h1, ← h2, heq]
      · intro pw hpw
        obtain ⟨hlast, hsum⟩ := mem_lastZeroWeightedPairs_iff.mp hpw
        rcases pw with ⟨p, w⟩; dsimp only at hlast hsum
        let f : Fin (m + 1) → ℕ := stepCumul p w ∘ p.symm
        have hfp : f ∘ p = stepCumul p w := by funext j; simp [f]
        have hp_sort : p = Tuple.sort f := Tuple.eq_sort_iff.mpr
          ⟨hfp.symm ▸ stepCumul_mono p w,
           fun _ _ hij hfij ↦ stepCumul_stable p w hij (by simpa [f] using hfij)⟩
        have hf0 : f 0 = k := by
          rw [show f 0 = stepCumul p w (p.symm 0) from rfl, p.symm_apply_eq.mpr hlast.symm,
            stepCumul_last, hsum]
        have hfa_lt : ∀ a : Fin m, f a.succ < k := fun a ↦ by
          have hle := stepCumul_mono p w (Fin.le_last (p.symm a.succ))
          rw [stepCumul_last, hsum] at hle
          refine lt_of_le_of_ne hle fun heq ↦ (Fin.succ_pos a).not_ge ?_
          have hp_le := stepCumul_stable p w (Fin.le_last (p.symm a.succ))
            (by rw [stepCumul_last, hsum]; exact heq)
          simp [hlast] at hp_le
        let g : Fin m → Fin k := fun a ↦ ⟨f a.succ, hfa_lt a⟩
        have hmkF : mkF g = f := funext (Fin.cases hf0.symm fun _ ↦ rfl)
        have hp_eq : (mkPair g).1 = p := by change Tuple.sort (mkF g) = p; rw [hmkF, hp_sort]
        refine ⟨g, Finset.mem_univ g, Prod.ext hp_eq (funext <| Fin.cases ?_ fun u ↦ ?_)⟩
        · change mkF g ((mkPair g).1 0) = w 0
          rw [hmkF, hp_eq]; simpa [f] using stepCumul_zero p w
        · change mkF g ((mkPair g).1 u.succ) - mkF g ((mkPair g).1 u.castSucc) -
              (if (mkPair g).1 u.succ < (mkPair g).1 u.castSucc then 1 else 0) = w u.succ
          rw [hmkF, hp_eq]
          have hsu : f (p u.succ) =
              f (p u.castSucc) + w u.succ + (if p u.succ < p u.castSucc then 1 else 0) := by
            simpa [f] using stepCumul_succ p w u
          omega

private lemma descentCount_finCongr {a b : ℕ} (h : a = b) (p : Equiv.Perm (Fin a)) :
    ((finCongr h).permCongr p).descentCount = p.descentCount := by subst h; rfl

/-- Shifted-weight enumeration for a fixed permutation `σ` with `#(permCycles σ) = m + 1`: for any
cycle lower bound `b : Finset (Fin n) → ℕ` with `∑ c ∈ permCycles σ, b c ≤ k`, the number of
`x ∈ cowpOfTypeFinset n (m + 1) k` with `x.perm = σ` and `∀ c ∈ permCycles σ, b c ≤ x.weight c`
equals `(k - ∑ c ∈ permCycles σ, b c) ^ m`. -/
theorem card_filter_cowp_perm_eq_and_le_weight {n m k : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : #(permCycles σ) = m + 1) (b : Finset (Fin n) → ℕ) (hb : ∑ c ∈ permCycles σ, b c ≤ k) :
    #{x ∈ cowpOfTypeFinset n (m + 1) k |
        x.perm = σ ∧ ∀ c ∈ permCycles σ, b c ≤ x.weight c} =
      (k - ∑ c ∈ permCycles σ, b c) ^ m := by
  set v : ℕ := ∑ c ∈ permCycles σ, b c
  rw [← card_lastZeroWeightedPairs m (k - v)]
  let eFin : Fin #(permCycles σ) ≃ Fin (m + 1) := finCongr hσ
  let eCyc : Fin (m + 1) ≃ permCycles σ := eFin.symm.trans (permSortedCycleEquiv σ)
  have hv_cyc : ∑ j : Fin (m + 1), b (eCyc j).1 = v := by
    rw [show v = ∑ c ∈ permCycles σ, b c from rfl, ← Finset.sum_coe_sort (permCycles σ),
      ← eCyc.sum_comp]
  refine Finset.card_bij
    (fun x hx ↦
      ((finCongr ((Finset.mem_filter.mp hx).2.1 ▸ hσ)).permCongr x.orderPerm,
       fun i ↦ x.weight (eCyc i).1 - b (eCyc i).1)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx_mem, rfl, hle⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hx_sum⟩ := mem_cowpOfTypeFinset_iff.mp hx_mem
    rw [mem_lastZeroWeightedPairs_iff]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < #(permCycles x.perm) := by rw [hσ]; omega
      have hlast := x.last_eq_zero hpos
      have harg : (finCongr hσ).symm (Fin.last m) =
          ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
        Fin.ext (by simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]; omega)
      rw [Equiv.permCongr_apply, harg, hlast]; rfl
    · dsimp only; rw [descentCount_finCongr]
      have hsum_sub : ∑ j : Fin (m + 1), (x.weight (eCyc j).1 - b (eCyc j).1) + v =
          x.totalWeight := by
        rw [← hv_cyc, ← Finset.sum_add_distrib, CycleOrderedWeightedPerm.totalWeight_def,
          ← Finset.sum_coe_sort (permCycles x.perm), ← eCyc.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hle _ (eCyc j).2)
      rw [CycleOrderedWeightedPerm.descentCount_def] at hx_sum; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, hperm₁, hle₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hperm₂, hle₂⟩ := Finset.mem_filter.mp hx₂
    cases x₁ with
    | mk perm₁ op₁ l₁ w₁ hn₁ =>
      cases x₂ with
      | mk perm₂ op₂ l₂ w₂ hn₂ =>
        dsimp only at hperm₁ hperm₂ hle₁ hle₂ heq
        subst perm₁ perm₂
        have hop : op₁ = op₂ := (Equiv.permCongr (finCongr hσ)).injective (Prod.mk.inj heq).1
        have hw : w₁ = w₂ := funext fun c ↦ by
          by_cases hc : c ∈ permCycles σ
          · have hsub := congr_fun (Prod.mk.inj heq).2 (eCyc.symm ⟨c, hc⟩)
            simp only [Equiv.apply_symm_apply] at hsub
            have h1 := hle₁ c hc; have h2 := hle₂ c hc; omega
          · rw [hn₁ c hc, hn₂ c hc]
        subst hop hw; rfl
  · intro pw hpw
    obtain ⟨hlast, hsum⟩ := mem_lastZeroWeightedPairs_iff.mp hpw
    let p : Equiv.Perm (Fin #(permCycles σ)) := eFin.symm.permCongr pw.1
    have hp_last : ∀ h : 0 < #(permCycles σ),
        p ⟨#(permCycles σ) - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩ := fun h ↦ by
      have harg : eFin ⟨#(permCycles σ) - 1, Nat.sub_lt h Nat.one_pos⟩ = Fin.last m :=
        Fin.ext (by simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_last]; omega)
      change eFin.symm (pw.1 (eFin ⟨#(permCycles σ) - 1, Nat.sub_lt h Nat.one_pos⟩)) = ⟨0, h⟩
      rw [harg, hlast]; rfl
    let w : Finset (Fin n) → ℕ :=
      fun c ↦ if hc : c ∈ permCycles σ then pw.2 (eCyc.symm ⟨c, hc⟩) + b c else 0
    let x : CycleOrderedWeightedPerm n := ⟨σ, p, hp_last, w, fun _ hc ↦ dite_eq_right hc⟩
    have hsum_w : x.totalWeight = (∑ j : Fin (m + 1), pw.2 j) + v := by
      rw [CycleOrderedWeightedPerm.totalWeight_def, ← Finset.sum_coe_sort (permCycles σ)]
      calc ∑ c : permCycles σ, w c.1
          = ∑ c : permCycles σ, (pw.2 (eCyc.symm c) + b c.1) :=
            Finset.sum_congr rfl fun ⟨c, hc⟩ _ ↦ dite_eq_left hc
        _ = ∑ j : Fin (m + 1), (pw.2 j + b (eCyc j).1) := by rw [← eCyc.sum_comp]; simp
        _ = (∑ j : Fin (m + 1), pw.2 j) + v := by rw [Finset.sum_add_distrib, hv_cyc]
    have hx_des : x.descentCount = pw.1.descentCount := by
      change ((finCongr hσ.symm).permCongr pw.1).descentCount = pw.1.descentCount
      exact descentCount_finCongr hσ.symm pw.1
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_cowpOfTypeFinset_iff.mpr ⟨hσ, by omega⟩, rfl, ?_⟩, ?_⟩
    · intro c hc; change b c ≤ w c; simp only [w, dite_eq_left hc]; omega
    · refine Prod.ext ?_ (funext fun i ↦ ?_)
      · change eFin.permCongr (eFin.symm.permCongr pw.1) = pw.1
        ext j; simp [Equiv.permCongr_apply]
      · change w (eCyc i).1 - b (eCyc i).1 = pw.2 i
        simp only [w, dite_eq_left (eCyc i).2, Subtype.coe_eta, eCyc.symm_apply_apply,
          Nat.add_sub_cancel]

/-- For any fixed permutation `σ : Equiv.Perm (Fin n)` with `#(permCycles σ) = m + 1` and any
`k : ℕ`, there are `k ^ m` cycle-ordered weighted permutations of type `(n, m + 1, k)` with
underlying permutation `σ`. -/
theorem card_cowp_of_perm_eq {n m k : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : #(permCycles σ) = m + 1) :
    #{x ∈ cowpOfTypeFinset n (m + 1) k | x.perm = σ} = k ^ m := by
  simpa using card_filter_cowp_perm_eq_and_le_weight σ hσ (fun _ ↦ 0) (by simp)

/-- Total cardinality of `cowpOfTypeFinset n (m + 1) k`: there are
$k^m \genfrac{[}{]}{0pt}{}{n}{m + 1}$ cycle-ordered weighted permutations of type
`(n, m + 1, k)`. -/
theorem card_cowpOfTypeFinset (n m k : ℕ) :
    #(cowpOfTypeFinset n (m + 1) k) = k ^ m * n.stirlingFirst (m + 1) := by
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ #(permCycles σ) = m + 1
  have hmaps : ∀ x ∈ cowpOfTypeFinset n (m + 1) k, x.perm ∈ S := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_cowpOfTypeFinset_iff.mp hx).1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl (fun σ hσ ↦ card_cowp_of_perm_eq σ (Finset.mem_filter.mp hσ).2),
    Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hS : S = Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ TauCeti.orbitCount σ = m + 1) := by
    ext σ; simp [S]
  change #S = n.stirlingFirst (m + 1)
  rw [hS, Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_fin]

/-- Subset-cycle weighted enumeration: for a fixed subset `A : Finset (Fin n)`, element lower-bound
weights `u : Fin n → ℕ` with `∑ j ∈ A, u j ≤ k`, and `s ≤ m + 1`, the number of
`x ∈ cowpOfTypeFinset n (m + 1) k` whose cycles refine `A ⊔ Aᶜ`, have `s` cycles inside `A` (and
`m + 1 - s` cycles disjoint from `A`), and satisfy `∑ j ∈ c, u j ≤ x.weight c` for every cycle
`c ⊆ A` equals
`(k - ∑ j ∈ A, u j) ^ m * (#A).stirlingFirst s * (n - #A).stirlingFirst (m + 1 - s)`. -/
theorem card_filter_cowp_cycles_subset_and_le_weight {n m k s : ℕ} (hs : s ≤ m + 1)
    (u : Fin n → ℕ) (A : Finset (Fin n)) (hA : ∑ j ∈ A, u j ≤ k) :
    #{x ∈ cowpOfTypeFinset n (m + 1) k |
        (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
        #{c ∈ permCycles x.perm | c ⊆ A} = s ∧
        (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)} =
      (k - ∑ j ∈ A, u j) ^ m * (#A).stirlingFirst s * (n - #A).stirlingFirst (m + 1 - s) := by
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      (∀ c ∈ permCycles σ, c ⊆ A ∨ Disjoint c A) ∧
      #{c ∈ permCycles σ | c ⊆ A} = s ∧
      #{c ∈ permCycles σ | Disjoint c A} = m + 1 - s
  have hcyc_part : ∀ σ : Equiv.Perm (Fin n),
      (∀ c ∈ permCycles σ, c ⊆ A ∨ Disjoint c A) →
      #{c ∈ permCycles σ | c ⊆ A} + #{c ∈ permCycles σ | Disjoint c A} = #(permCycles σ) :=
    fun σ hpart ↦ by
      have hdisj :
          Disjoint ((permCycles σ).filter (· ⊆ A)) ((permCycles σ).filter (Disjoint · A)) :=
        Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
          obtain ⟨x, hx⟩ := nonempty_of_mem_permCycles (Finset.mem_filter.mp hc1).1
          exact Finset.disjoint_left.mp (Finset.mem_filter.mp hc2).2 hx
            ((Finset.mem_filter.mp hc1).2 hx)
      have hunion : (permCycles σ).filter (· ⊆ A) ∪ (permCycles σ).filter (Disjoint · A) =
          permCycles σ := by
        ext c; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hc ↦ (hpart c hc).elim (fun h ↦ Or.inl ⟨hc, h⟩) (fun h ↦ Or.inr ⟨hc, h⟩)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let S := (cowpOfTypeFinset n (m + 1) k).filter fun x ↦
    (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
    #{c ∈ permCycles x.perm | c ⊆ A} = s ∧
    (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)
  have hmaps : ∀ x ∈ S, x.perm ∈ P := fun x hx ↦ by
    obtain ⟨hx_mem, hpart, hs_eq, _⟩ := Finset.mem_filter.mp hx
    have hm_eq := (mem_cowpOfTypeFinset_iff.mp hx_mem).1
    have hsum_c := hcyc_part x.perm hpart
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart, hs_eq, by omega⟩
  rw [show #{x ∈ cowpOfTypeFinset n (m + 1) k |
      (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
      #{c ∈ permCycles x.perm | c ⊆ A} = s ∧
      (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)} = #S from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ σ ∈ P, #{x ∈ S | x.perm = σ} = (k - ∑ j ∈ A, u j) ^ m := fun σ hσ ↦ by
    obtain ⟨-, hpart, hs_eq, ht_eq⟩ := Finset.mem_filter.mp hσ
    have hσ_card : #(permCycles σ) = m + 1 := by have h := hcyc_part σ hpart; omega
    let b : Finset (Fin n) → ℕ := fun c ↦ if c ⊆ A then ∑ j ∈ c, u j else 0
    have hb_sum : ∑ c ∈ permCycles σ, b c = ∑ j ∈ A, u j := by
      rw [← Finset.sum_filter (p := (· ⊆ A))]
      have hbi : ((permCycles σ).filter (· ⊆ A)).biUnion id = A := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        refine ⟨by rintro ⟨c, ⟨_, hcA⟩, hy⟩; exact hcA hy, fun hyA ↦ ?_⟩
        refine ⟨permCycleOfElem σ y, ⟨permCycleOfElem_mem_permCycles σ y, ?_⟩,
          self_mem_permCycleOfElem σ y⟩
        rcases hpart _ (permCycleOfElem_mem_permCycles σ y) with hsub | hdisj
        · exact hsub
        · exact absurd hyA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem σ y))
      have hp : (((permCycles σ).filter (· ⊆ A) : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))).PairwiseDisjoint id :=
        fun _ hc₁ _ hc₂ hne ↦ disjoint_of_mem_permCycles
          (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne
      calc ∑ c ∈ permCycles σ with c ⊆ A, ∑ j ∈ c, u j
          = ∑ y ∈ ((permCycles σ).filter (· ⊆ A)).biUnion id, u y := (Finset.sum_biUnion hp).symm
        _ = ∑ j ∈ A, u j := by rw [hbi]
    have hset_eq : S.filter (fun x ↦ x.perm = σ) =
        (cowpOfTypeFinset n (m + 1) k).filter
          (fun x ↦ x.perm = σ ∧ ∀ c ∈ permCycles σ, b c ≤ x.weight c) := by
      ext x; simp only [S, Finset.mem_filter]
      refine ⟨fun ⟨⟨hx, _, _, hw⟩, hxp⟩ ↦ ⟨hx, hxp, fun c hc ↦ ?_⟩,
        fun ⟨hx, hxp, hbw⟩ ↦ ⟨⟨hx, hxp ▸ hpart, hxp ▸ hs_eq, fun c hc hcA ↦ ?_⟩, hxp⟩⟩
      · simp only [b]; split_ifs with hcA
        · exact hw c (hxp ▸ hc) hcA
        · exact Nat.zero_le _
      · simpa [b, hcA] using hbw c (hxp ▸ hc)
    rw [hset_eq, card_filter_cowp_perm_eq_and_le_weight σ hσ_card b (hb_sum ▸ hA), hb_sum]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm,
    card_filter_permCycles_subset_eq A s (m + 1 - s)]
  ring

/-- Signed subset-cycle identity for a fixed subset `A : Finset (Fin n)` and element lower bounds
`u : Fin n → ℕ` with `∑ j ∈ A, u j ≤ k` and `m < n`:
$(-1)^{\#A} (k - \sum_{j \in A} u(j))^m P^{n - 1 - m}_{1 - \#A, n - 1 - \#A}$ equals the signed
sum of $(-1)^{\#\{c \in \mathrm{permCycles}\ x.\mathrm{perm} \mid c \subseteq A\}}$ over
`x ∈ cowpOfTypeFinset n (m + 1) k` whose cycles refine `A ⊔ Aᶜ` and satisfy
`∑ j ∈ c, u j ≤ x.weight c` on every cycle `c ⊆ A`. -/
theorem signed_elemSymmInterval_eq_sum_cowp_subset {n m k : ℕ} (hm : m < n) (u : Fin n → ℕ)
    (A : Finset (Fin n)) (hA : ∑ j ∈ A, u j ≤ k) :
    (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, u j : ℕ) : ℤ) ^ m *
        elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1) =
      ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
          (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
          (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c),
        (-1 : ℤ) ^ #{c ∈ permCycles x.perm | c ⊆ A} := by
  have hleA : #A ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  have hsum_pq : #A + (n - #A) = n := Nat.add_sub_of_le hleA
  have hstirl := neg_one_pow_mul_elemSymmInterval_eq_sum_stirlingFirst
    (p := #A) (q := n - #A) (M := m + 1) (by omega)
  rw [hsum_pq, show n - (m + 1) = n - 1 - m by omega, Nat.cast_sub hleA] at hstirl
  calc (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, u j : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1)
      = ((k - ∑ j ∈ A, u j : ℕ) : ℤ) ^ m *
          ((-1 : ℤ) ^ #A * elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1)) :=
          by ring
    _ = ∑ s ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ s *
            (((k - ∑ j ∈ A, u j) ^ m * (#A).stirlingFirst s *
              (n - #A).stirlingFirst (m + 1 - s) : ℕ) : ℤ) := by
          rw [hstirl, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring
    _ = ∑ s ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ s *
            (#{x ∈ cowpOfTypeFinset n (m + 1) k |
                (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
                #{c ∈ permCycles x.perm | c ⊆ A} = s ∧
                (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)} : ℤ) :=
          Finset.sum_congr rfl fun s hs ↦ by
            rw [card_filter_cowp_cycles_subset_and_le_weight
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) u A hA]
    _ = _ := by
          let T := (cowpOfTypeFinset n (m + 1) k).filter fun x ↦
            (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
            (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)
          have hmaps : ∀ x ∈ T, #{c ∈ permCycles x.perm | c ⊆ A} ∈ Finset.range (m + 2) :=
            fun x hx ↦ by
              have hcyc := (mem_cowpOfTypeFinset_iff.mp (Finset.mem_filter.mp hx).1).1
              have hle := Finset.card_filter_le (permCycles x.perm) (· ⊆ A)
              exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hfib_eq : T.filter (fun x ↦ #{c ∈ permCycles x.perm | c ⊆ A} = s) =
              (cowpOfTypeFinset n (m + 1) k).filter (fun x ↦
                (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
                #{c ∈ permCycles x.perm | c ⊆ A} = s ∧
                (∀ c ∈ permCycles x.perm, c ⊆ A → ∑ j ∈ c, u j ≤ x.weight c)) := by
            ext x; simp only [T, Finset.mem_filter]; tauto
          rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ s)
            (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul, mul_comm, hfib_eq]

/-- **Combinatorial formula for hypersimplex Ehrhart coefficients**:
for `m < n`, the alternating interval elementary symmetric sum
$\sum_{i = 0}^{k - 1} (-1)^i \binom{n}{i} (k - i)^m P^{n - 1 - m}_{-i + 1, n - 1 - i}$
equals the number of `(1, …, 1)`-compatible cycle-ordered weighted permutations of type
`(n, m + 1, k)`. -/
theorem card_compatible_cowp_eq_hypersimplex_coeff {n m k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hm : m < n) :
    (#{x ∈ cowpOfTypeFinset n (m + 1) k | x.IsCompatible (fun _ ↦ 1)} : ℤ) =
      ∑ i ∈ Finset.range k,
        (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) := by
  have hsub_sum : ∀ i ∈ Finset.range k,
      (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
        elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, (1 : ℕ) : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1) := fun i _ ↦ by
    have hcongr :
        (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, (1 : ℕ) : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1)) =
        ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (-1 : ℤ) ^ i * ((k - i : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (i : ℤ)) ((n : ℤ) - (i : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hcard : #A = i := (Finset.mem_powersetCard.mp hA).2
      have h1 : (∑ _j ∈ A, (1 : ℕ)) = i := by simp [hcard]
      rw [hcard, h1]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have helem : elemSymmInterval (n - 1 - m) (1 - (i : ℤ)) ((n : ℤ) - (i : ℤ) - 1) =
        elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) := by
      congr 1 <;> ring
    rw [helem]; ring
  rw [Finset.sum_congr rfl hsub_sum]
  have hterm_eq : ∀ i ∈ Finset.range k,
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, (1 : ℕ) : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
            (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
            (∀ c ∈ permCycles x.perm, c ⊆ A → #c ≤ x.weight c),
          (-1 : ℤ) ^ #{c ∈ permCycles x.perm | c ⊆ A} := fun i hi ↦ by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hcard : #A = i := (Finset.mem_powersetCard.mp hA).2
    have hle : ∑ j ∈ A, (1 : ℕ) ≤ k := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard]
      exact (Finset.mem_range.mp hi).le
    simpa using signed_elemSymmInterval_eq_sum_cowp_subset hm (fun _ ↦ 1) A hle
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_biUnion]
  · have hunion_eq :
        (Finset.range k).biUnion (fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i) =
          Finset.univ.filter fun A : Finset (Fin n) ↦ #A < k := by
      ext A; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun ⟨i, hik, hAi⟩ ↦ hAi ▸ hik, fun hAk ↦ ⟨#A, hAk, rfl⟩⟩
    have hsum_filt :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ #A < k),
          ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
              (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
              (∀ c ∈ permCycles x.perm, c ⊆ A → #c ≤ x.weight c),
            (-1 : ℤ) ^ #{c ∈ permCycles x.perm | c ⊆ A}) =
        ∑ A : Finset (Fin n),
          ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
            if #A < k ∧ (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
                (∀ c ∈ permCycles x.perm, c ⊆ A → #c ≤ x.weight c) then
              (-1 : ℤ) ^ #{c ∈ permCycles x.perm | c ⊆ A}
            else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hAk : #A < k
      · simp [hAk]
      · simp [hAk]
    rw [hunion_eq, hsum_filt, Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    let I : Finset (Finset (Fin n)) := (permCycles x.perm).filter fun c ↦ #c ≤ x.weight c
    have hbij_A : ∀ A : Finset (Fin n),
        (#A < k ∧ (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
          (∀ c ∈ permCycles x.perm, c ⊆ A → #c ≤ x.weight c)) ↔
        ∃ J ∈ I.powerset, J.biUnion id = A := fun A ↦ by
      constructor
      · rintro ⟨_, hpart, hw⟩
        refine ⟨(permCycles x.perm).filter (· ⊆ A), Finset.mem_powerset.mpr fun c hc ↦ ?_, ?_⟩
        · obtain ⟨hc_cyc, hcA⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hc_cyc, hw c hc_cyc hcA⟩
        · ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
          refine ⟨by rintro ⟨c, ⟨_, hcA⟩, hy⟩; exact hcA hy, fun hyA ↦ ?_⟩
          refine ⟨permCycleOfElem x.perm y, ⟨permCycleOfElem_mem_permCycles x.perm y, ?_⟩,
            self_mem_permCycleOfElem x.perm y⟩
          rcases hpart _ (permCycleOfElem_mem_permCycles x.perm y) with hsub | hdisj
          · exact hsub
          · exact absurd hyA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem x.perm y))
      · rintro ⟨J, hJ, rfl⟩
        have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
        have hJ_cyc : ∀ c ∈ J, c ∈ permCycles x.perm ∧ #c ≤ x.weight c := fun c hc ↦
          Finset.mem_filter.mp (hJ_sub hc)
        have hp : (J : Set (Finset (Fin n))).PairwiseDisjoint id :=
          fun _ hc₁ _ hc₂ hne ↦
            disjoint_of_mem_permCycles (hJ_cyc _ hc₁).1 (hJ_cyc _ hc₂).1 hne
        have hcard_lt : #(J.biUnion id) < k := by
          rw [Finset.card_biUnion hp]
          have hsum_le : ∑ c ∈ J, #c ≤ ∑ c ∈ J, x.weight c :=
            Finset.sum_le_sum fun c hc ↦ (hJ_cyc c hc).2
          have hw_le : ∑ c ∈ J, x.weight c ≤ x.totalWeight :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ (hJ_cyc c hc).1)
              (fun _ _ _ ↦ Nat.zero_le _)
          obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp hx
          have horb : TauCeti.orbitCount x.perm = m + 1 :=
            (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
          have hpos : 0 < #(permCycles x.perm) := by omega
          rcases eq_or_ne m 0 with rfl | hm0
          · have hJ_empty : J = ∅ := by
              by_contra hne
              obtain ⟨c, hcJ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              have hcard_one : #(permCycles x.perm) = 1 := by omega
              obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard_one
              have hbu := biUnion_permCycles x.perm
              simp only [hc₀, Finset.singleton_biUnion, id_eq] at hbu
              have hcard_c₀ : #c₀ = n := by rw [hbu, Finset.card_univ, Fintype.card_fin]
              have hcc₀ : c = c₀ := Finset.mem_singleton.mp (hc₀ ▸ (hJ_cyc c hcJ).1)
              have hcw_le : x.weight c ≤ x.totalWeight :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hJ_cyc c hcJ).1
              have hcle := (hJ_cyc c hcJ).2
              rw [hcc₀] at hcle hcw_le
              omega
            simp [hJ_empty, hk0]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            let u : Fin #(permCycles x.perm) := ⟨m - 1, by omega⟩
            have hu_val : (u : ℕ) = m - 1 := rfl
            have hu_succ : (⟨(u : ℕ) + 1, by omega⟩ : Fin #(permCycles x.perm)) =
                ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
              Fin.ext (by dsimp only; omega)
            have hlast_c :
                x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                permCycleOfElem x.perm ⟨0, by omega⟩ :=
              x.orderedCycle_last_eq_permCycleOfElem_zero (by omega) hpos
            have hmin_last : x.orderedCycleMin
                ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ = ⟨0, by omega⟩ := by
              rw [← x.min'_orderedCycle]
              have hzero_mem : (⟨0, by omega⟩ : Fin n) ∈
                  x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
                rw [hlast_c]; exact self_mem_permCycleOfElem x.perm _
              exact le_antisymm (Finset.min'_le _ _ hzero_mem)
                (Fin.le_def.mpr (Nat.zero_le _))
            have hmin_ne : x.orderedCycleMin u ≠ ⟨0, by omega⟩ := by
              intro heq
              have hc_eq : x.orderedCycle u =
                  x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
                rw [hlast_c]
                exact eq_permCycleOfElem_of_mem (x.orderedCycle_mem_permCycles u)
                  (heq ▸ x.min'_orderedCycle u ▸ Finset.min'_mem _ _)
              have hu_eq := x.orderedCycle_injective hc_eq
              have := congr_arg Fin.val hu_eq; dsimp only at this; omega
            have hdes_at : x.orderPerm.IsDescentAt u := by
              rw [x.isDescentAt_orderPerm_iff]
              refine ⟨by omega, ?_⟩
              rw [hu_succ, hmin_last]
              exact Nat.pos_of_ne_zero fun h0 ↦ hmin_ne (Fin.ext h0)
            have hdes_pos : 1 ≤ x.descentCount := by
              rw [CycleOrderedWeightedPerm.descentCount_def, Equiv.Perm.descentCount_def,
                Equiv.Perm.descentSet_def]
              refine Finset.card_pos.mpr ⟨u, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hdes_at
            have hid_eq : ∑ u ∈ J, #(id u) = ∑ c ∈ J, #c := rfl
            omega
        refine ⟨hcard_lt, fun c hc ↦ ?_, fun c hc hcA ↦ ?_⟩
        · by_cases hcJ : c ∈ J
          · left; exact Finset.subset_biUnion_of_mem id hcJ
          · right; refine Finset.disjoint_left.mpr fun y hy hyU ↦ ?_
            obtain ⟨c', hc'J, hyc'⟩ := Finset.mem_biUnion.mp hyU
            exact Finset.disjoint_left.mp
              (disjoint_of_mem_permCycles hc (hJ_cyc c' hc'J).1
                (fun hcc' ↦ hcJ (hcc' ▸ hc'J))) hy hyc'
        · by_cases hcJ : c ∈ J
          · exact (hJ_cyc c hcJ).2
          · obtain ⟨y, hy⟩ := nonempty_of_mem_permCycles hc
            obtain ⟨c', hc'J, hyc'⟩ := Finset.mem_biUnion.mp (hcA hy)
            exact absurd ((eq_permCycleOfElem_of_mem hc hy).trans
              (eq_permCycleOfElem_of_mem (hJ_cyc c' hc'J).1 hyc').symm)
              (fun hcc' ↦ hcJ (hcc' ▸ hc'J))
    have hsum_J :
        (∑ A : Finset (Fin n),
          if #A < k ∧ (∀ c ∈ permCycles x.perm, c ⊆ A ∨ Disjoint c A) ∧
              (∀ c ∈ permCycles x.perm, c ⊆ A → #c ≤ x.weight c) then
            (-1 : ℤ) ^ #{c ∈ permCycles x.perm | c ⊆ A}
          else 0) =
        ∑ J ∈ I.powerset, (-1 : ℤ) ^ #J := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun A ↦ (permCycles x.perm).filter (· ⊆ A)) (fun J ↦ J.biUnion id)
        ?_ ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨_, hpart, hw⟩ := (Finset.mem_filter.mp hA).2
        exact Finset.mem_powerset.mpr fun c hc ↦ by
          obtain ⟨hc_cyc, hcA⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hc_cyc, hw c hc_cyc hcA⟩
      · intro J hJ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbij_A (J.biUnion id)).mpr ⟨J, hJ, rfl⟩⟩
      · intro A hA
        obtain ⟨_, hpart, _⟩ := (Finset.mem_filter.mp hA).2
        ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        refine ⟨by rintro ⟨c, ⟨_, hcA⟩, hy⟩; exact hcA hy, fun hyA ↦ ?_⟩
        refine ⟨permCycleOfElem x.perm y, ⟨permCycleOfElem_mem_permCycles x.perm y, ?_⟩,
          self_mem_permCycleOfElem x.perm y⟩
        rcases hpart _ (permCycleOfElem_mem_permCycles x.perm y) with hsub | hdisj
        · exact hsub
        · exact absurd hyA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem x.perm y))
      · intro J hJ
        have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
        have hJ_cyc : ∀ c ∈ J, c ∈ permCycles x.perm := fun c hc ↦
          (Finset.mem_filter.mp (hJ_sub hc)).1
        ext c; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hc_cyc, hcU⟩ ↦ ?_,
          fun hcJ ↦ ⟨hJ_cyc c hcJ, Finset.subset_biUnion_of_mem id hcJ⟩⟩
        by_contra hcJ
        obtain ⟨y, hy⟩ := nonempty_of_mem_permCycles hc_cyc
        obtain ⟨c', hc'J, hyc'⟩ := Finset.mem_biUnion.mp (hcU hy)
        exact absurd ((eq_permCycleOfElem_of_mem hc_cyc hy).trans
          (eq_permCycleOfElem_of_mem (hJ_cyc c' hc'J) hyc').symm)
          (fun hcc' ↦ hcJ (hcc' ▸ hc'J))
      · intro A _
        rfl
    rw [hsum_J]
    by_cases hI : I = ∅
    · simp only [hI, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
      split
      · rfl
      · rename_i hnot
        exfalso; apply hnot
        rw [CycleOrderedWeightedPerm.isCompatible_ones_iff]
        intro c hc
        by_contra hlt
        have hmem : c ∈ I := Finset.mem_filter.mpr ⟨hc, Nat.not_lt.mp hlt⟩
        rw [hI] at hmem; exact Finset.notMem_empty c hmem
    · have halt : (∑ J ∈ I.powerset, (-1 : ℤ) ^ #J) = 0 := by
        simpa using (Finset.sum_powerset_neg_one_pow_card_of_nonempty
          (Finset.nonempty_iff_ne_empty.mpr hI))
      rw [halt]
      split
      · rename_i hcomp
        exfalso
        obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hI
        obtain ⟨hc_cyc, hcw⟩ := Finset.mem_filter.mp hc
        rw [CycleOrderedWeightedPerm.isCompatible_ones_iff] at hcomp
        exact Nat.not_lt.mpr hcw (hcomp c hc_cyc)
      · rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun A hAi hAj ↦ ?_
    have hi : #A = i := (Finset.mem_powersetCard.mp hAi).2
    have hj : #A = j := (Finset.mem_powersetCard.mp hAj).2
    exact hij (hi.symm.trans hj)

end Combinatorics

end Papers.arxiv_2303_04113
