module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Excess
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2306_14734.BooleanInterval

import PaperLib.Combinatorics.Additive.NonconsecutiveSubset
import Mathlib.Tactic.FinCases

/-!
# Fibonacci Enumeration of Boolean Intervals with Fixed Minimum

Formalizes the Fibonacci enumeration of nonconsecutive subsets of contiguous blocks, the fiber
size theorem for Boolean intervals in the right weak order on `Equiv.Perm (Fin n)` with fixed
minimal element, Tenner's adjacent-transposition special case, and the nontrivial-interval
corollary from Elder, Harris, Kretschmann, and Martínez Mori (*Parking functions, Fubini rankings,
and Boolean intervals in the weak order of $\mathfrak{S}_n$*,
`arxiv_v2.tex`).

## Main declarations

* **Nonconsecutive subsets and Fibonacci numbers**: `card_nonconsecutive_fin`,
  `card_nonconsecutive_subset_Icc`, `maximalBlocks`, `maximalBlocks_def`, `mem_maximalBlocks`,
  `maximalBlocks_empty`, `nonempty_of_mem_maximalBlocks`, `subset_of_mem_maximalBlocks`,
  `pairwiseDisjoint_maximalBlocks`, `biUnion_maximalBlocks`,
  `not_adj_of_mem_maximalBlocks_of_ne`, `card_nonconsecutive_subset_eq_prod_fib`,
  `one_le_prod_maximalBlocks_fib`.
* **Fixed-minimum Boolean interval enumeration**: `card_weakBooleanIntervalsFrom`,
  `card_weakBooleanIntervals_filter_fst`, `card_weakBooleanIntervalsFrom_eq_prod_maximalIntervals`.
* **Adjacent-transposition fibers**: `ascentSet_transposition`,
  `card_weakBooleanIntervalsFrom_transposition`,
  `card_weakBooleanIntervalsFrom_transposition_oneIndexed`.
* **Nontrivial Boolean intervals and witness**: `card_weakBooleanIntervalsFrom_ne`,
  `card_weakBooleanIntervalsFrom_ne_add_one`, `perm412356`, `perm412356_def`,
  `ascentSet_perm412356`, `card_weakBooleanIntervalsFrom_perm412356`,
  `card_weakBooleanIntervalsFrom_ne_perm412356`.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 1 (`\label{thm: size of fiber}`, lines 117–125) and Section 5 (lines 938–943):
    `card_nonconsecutive_fin`, `card_nonconsecutive_subset_Icc`, `maximalBlocks`,
    `card_nonconsecutive_subset_eq_prod_fib`, `card_weakBooleanIntervalsFrom`,
    `card_weakBooleanIntervals_filter_fst`,
    `card_weakBooleanIntervalsFrom_eq_prod_maximalIntervals`.
  - Section 4 (Example, lines 694–713): `perm412356`, `ascentSet_perm412356`.
  - Section 5 (`\cite[Proposition 5.9]{tenner2022interval}`, lines 947–952):
    `ascentSet_transposition`, `card_weakBooleanIntervalsFrom_transposition`,
    `card_weakBooleanIntervalsFrom_transposition_oneIndexed` (formalizing the proposition's
    product $F_{i+1} F_{n-i+1}$ over $\mathrm{Asc}(s_i) = [n-1] \setminus \{i\}$).
  - Section 5 (Corollary, lines 956–967): `card_weakBooleanIntervalsFrom_ne_add_one`,
    `card_weakBooleanIntervalsFrom_ne`, `card_weakBooleanIntervalsFrom_perm412356`,
    `card_weakBooleanIntervalsFrom_ne_perm412356`.
-/

public section

namespace Papers.arxiv_2306_14734

open TauCeti TauCeti.BraidGroup

/-! ### Nonconsecutive subsets of intervals and Fibonacci numbers -/

section FibonacciNonconsecutive

/-- The number of nonconsecutive subsets of a nonempty contiguous interval `Finset.Icc p q` in
`Fin m` equals `Nat.fib ((Finset.Icc p q).card + 2)`. -/
theorem card_nonconsecutive_subset_Icc {m : ℕ} (p q : Fin m) (hpq : p ≤ q) :
    (Finset.univ.filter fun J : Finset (Fin m) ↦ J ⊆ Finset.Icc p q ∧ IsNonconsecutive J).card =
      Nat.fib ((Finset.Icc p q).card + 2) := by
  have hpq' : (p : ℕ) ≤ (q : ℕ) := Fin.le_def.mp hpq
  have hfib := Finset.card_nonconsecutiveSubsets_Icc (p : ℕ) (q : ℕ) (by omega)
  have hidx : (q : ℕ) + 3 - (p : ℕ) = (Finset.Icc p q).card + 2 := by
    rw [Fin.card_Icc]
    omega
  rw [hidx] at hfib
  rw [← hfib]
  refine Finset.card_bij (fun J _ ↦ J.image Fin.val) ?_
    (fun _ _ _ _ h ↦ Finset.image_injective Fin.val_injective h) ?_
  · intro J hJ
    obtain ⟨hsub, hnc⟩ := (Finset.mem_filter.mp hJ).2
    refine Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨fun a ha ↦ ?_, isNonconsecutive_def J ▸ hnc⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpx, hxq⟩ := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨Fin.le_def.mp hpx, Fin.le_def.mp hxq⟩
  · intro s hs
    obtain ⟨hs_sub, hs_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hs
    let J : Finset (Fin m) := (Finset.Icc p q).filter fun x : Fin m ↦ (x : ℕ) ∈ s
    have hJ_img : J.image Fin.val = s := by
      ext a
      simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Fin.le_def]
      refine ⟨fun ⟨_, ⟨_, hxs⟩, hxa⟩ ↦ hxa ▸ hxs, fun has ↦ ?_⟩
      obtain ⟨hpa, haq⟩ := Finset.mem_Icc.mp (hs_sub has)
      exact ⟨⟨a, lt_of_le_of_lt haq q.isLt⟩, ⟨⟨hpa, haq⟩, has⟩, rfl⟩
    refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.filter_subset _ _, ?_⟩, hJ_img⟩
    rw [isNonconsecutive_def, hJ_img]
    exact hs_nc

/-- The number of nonconsecutive subsets of `Fin m` equals `Nat.fib (m + 2)`. -/
theorem card_nonconsecutive_fin (m : ℕ) :
    (Finset.univ.filter (IsNonconsecutive (m := m))).card = Nat.fib (m + 2) := by
  rcases m with _ | m
  · have hall : (Finset.univ.filter (IsNonconsecutive (m := 0))) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0,
        fun h ↦ h ▸ isNonconsecutive_empty 0⟩
    rw [hall, Finset.card_singleton]; decide
  · let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hIcc : Finset.Icc (0 : Fin (m + 1)) top = Finset.univ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_def, Fin.val_zero,
        Nat.zero_le, true_and, top]
      exact Nat.lt_succ_iff.mp x.isLt
    have hfilt : (Finset.univ.filter (IsNonconsecutive (m := m + 1))) =
        Finset.univ.filter fun J : Finset (Fin (m + 1)) ↦
          J ⊆ Finset.Icc 0 top ∧ IsNonconsecutive J := by
      ext J
      simp [hIcc]
    rw [hfilt, card_nonconsecutive_subset_Icc 0 top (Fin.zero_le top), hIcc, Finset.card_univ,
      Fintype.card_fin]

/-- The maximal contiguous blocks of a finite subset `S : Finset (Fin m)`. -/
def maximalBlocks {m : ℕ} (S : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (Combinatorics.maximalIntervals S).image fun pq ↦ Finset.Icc pq.1 pq.2

/-- Definitional unfolding of `maximalBlocks`. -/
theorem maximalBlocks_def {m : ℕ} (S : Finset (Fin m)) :
    maximalBlocks S = (Combinatorics.maximalIntervals S).image fun pq ↦ Finset.Icc pq.1 pq.2 :=
  (rfl)

/-- Membership in `maximalBlocks S`. -/
@[simp, grind =]
theorem mem_maximalBlocks {m : ℕ} {S b : Finset (Fin m)} :
    b ∈ maximalBlocks S ↔
      ∃ p q : Fin m, Combinatorics.IsMaximalInterval S p q ∧ b = Finset.Icc p q := by
  rw [maximalBlocks_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    exact ⟨p, q, (Combinatorics.mem_maximalIntervals S (p, q)).mp hpq, rfl⟩
  · rintro ⟨p, q, h, rfl⟩
    exact ⟨(p, q), (Combinatorics.mem_maximalIntervals S (p, q)).mpr h, rfl⟩

/-- The empty set has no maximal blocks. -/
@[simp]
theorem maximalBlocks_empty (m : ℕ) : maximalBlocks (∅ : Finset (Fin m)) = ∅ := by
  simp [maximalBlocks_def]

/-- Every maximal block of `S` is nonempty. -/
theorem nonempty_of_mem_maximalBlocks {m : ℕ} {S b : Finset (Fin m)} (hb : b ∈ maximalBlocks S) :
    b.Nonempty := by
  obtain ⟨p, q, h, rfl⟩ := mem_maximalBlocks.mp hb
  exact ⟨p, Finset.mem_Icc.mpr ⟨le_rfl, h.1⟩⟩

/-- Every maximal block of `S` is a subset of `S`. -/
theorem subset_of_mem_maximalBlocks {m : ℕ} {S b : Finset (Fin m)} (hb : b ∈ maximalBlocks S) :
    b ⊆ S := by
  obtain ⟨p, q, h, rfl⟩ := mem_maximalBlocks.mp hb
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hpj, hjq⟩
  exact h.mem_of_le_of_le hpj hjq

/-- Distinct maximal blocks of `S` are pairwise disjoint. -/
theorem pairwiseDisjoint_maximalBlocks {m : ℕ} (S : Finset (Fin m)) :
    (maximalBlocks S : Set (Finset (Fin m))).PairwiseDisjoint id := by
  intro b₁ hb₁ b₂ hb₂ hne
  obtain ⟨p₁, q₁, h₁, rfl⟩ := mem_maximalBlocks.mp (Finset.mem_coe.mp hb₁)
  obtain ⟨p₂, q₂, h₂, rfl⟩ := mem_maximalBlocks.mp (Finset.mem_coe.mp hb₂)
  exact h₁.disjoint_Icc h₂ fun heq ↦ hne (by cases heq; rfl)

/-- Every finite subset `S : Finset (Fin m)` is the disjoint union of its maximal blocks. -/
theorem biUnion_maximalBlocks {m : ℕ} (S : Finset (Fin m)) :
    (maximalBlocks S).biUnion id = S := by
  conv_rhs => rw [← Combinatorics.biUnion_maximalIntervals S]
  ext j
  simp only [maximalBlocks_def, Finset.mem_biUnion, Finset.mem_image, id_eq,
    exists_exists_and_eq_and]

/-- Elements in distinct maximal blocks of `S` are never consecutive. -/
theorem not_adj_of_mem_maximalBlocks_of_ne {m : ℕ} {S b₁ b₂ : Finset (Fin m)}
    (hb₁ : b₁ ∈ maximalBlocks S) (hb₂ : b₂ ∈ maximalBlocks S) (hne : b₁ ≠ b₂)
    {i j : Fin m} (hi : i ∈ b₁) (hj : j ∈ b₂) :
    (i : ℕ) + 1 ≠ (j : ℕ) ∧ (j : ℕ) + 1 ≠ (i : ℕ) := by
  obtain ⟨p₁, q₁, h₁, rfl⟩ := mem_maximalBlocks.mp hb₁
  obtain ⟨p₂, q₂, h₂, rfl⟩ := mem_maximalBlocks.mp hb₂
  have hdisj : Disjoint (Finset.Icc p₁ q₁) (Finset.Icc p₂ q₂) :=
    h₁.disjoint_Icc h₂ fun heq ↦ hne (by cases heq; rfl)
  have aux : ∀ {a₁ b₁ a₂ b₂ x y : Fin m},
      Combinatorics.IsMaximalInterval S a₁ b₁ → Combinatorics.IsMaximalInterval S a₂ b₂ →
      Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) →
      x ∈ Finset.Icc a₁ b₁ → y ∈ Finset.Icc a₂ b₂ → (x : ℕ) + 1 ≠ (y : ℕ) := by
    intro a₁ b₁ a₂ b₂ x y ha₁ ha₂ hd hx hy hxy
    have hxIcc := Finset.mem_Icc.mp hx
    have hyIcc := Finset.mem_Icc.mp hy
    by_cases hxb : x = b₁
    · exact ha₁.2.2.2 y (hxb ▸ hxy) (ha₂.mem_of_le_of_le hyIcc.1 hyIcc.2)
    · have hy_in : y ∈ Finset.Icc a₁ b₁ := by
        rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
        have hxlt : (x : ℕ) < b₁ := lt_of_le_of_ne (Fin.le_def.mp hxIcc.2) (fun h ↦ hxb (Fin.ext h))
        have hax : (a₁ : ℕ) ≤ x := Fin.le_def.mp hxIcc.1
        omega
      exact (Finset.disjoint_left.mp hd hy_in) hy
  exact ⟨aux h₁ h₂ hdisj hi hj, aux h₂ h₁ hdisj.symm hj hi⟩

/-- The number of nonconsecutive subsets of `S : Finset (Fin m)` equals
`∏ b ∈ maximalBlocks S, Nat.fib (b.card + 2)`. -/
theorem card_nonconsecutive_subset_eq_prod_fib {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter fun I : Finset (Fin m) ↦ I ⊆ S ∧ IsNonconsecutive I).card =
      ∏ b ∈ maximalBlocks S, Nat.fib (b.card + 2) := by
  let t (b : Finset (Fin m)) : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun J : Finset (Fin m) ↦ J ⊆ b ∧ IsNonconsecutive J
  have hprod : ((maximalBlocks S).pi t).card = ∏ b ∈ maximalBlocks S, Nat.fib (b.card + 2) := by
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    obtain ⟨p, q, h, rfl⟩ := mem_maximalBlocks.mp hb
    exact card_nonconsecutive_subset_Icc p q h.1
  rw [← hprod]
  refine Finset.card_bij (fun I _ b _ ↦ I ∩ b) ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_pi]
    intro b _
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.inter_subset_right,
      (Finset.mem_filter.mp hI).2.2.subset Finset.inter_subset_left⟩
  · intro I₁ hI₁ I₂ hI₂ heq
    have hsub : ∀ {A B : Finset (Fin m)},
        A ⊆ S → (∀ b (hb : b ∈ maximalBlocks S), A ∩ b = B ∩ b) → A ⊆ B := by
      intro A B hAS hAB x hx
      have hxS : x ∈ (maximalBlocks S).biUnion id := by rw [biUnion_maximalBlocks]; exact hAS hx
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxS
      exact (Finset.mem_inter.mp (hAB b hb ▸ Finset.mem_inter.mpr ⟨hx, hxb⟩)).1
    exact Finset.Subset.antisymm
      (hsub (Finset.mem_filter.mp hI₁).2.1 fun b hb ↦ by simpa using congr_fun (congr_fun heq b) hb)
      (hsub (Finset.mem_filter.mp hI₂).2.1 fun b hb ↦ by
        simpa using (congr_fun (congr_fun heq b) hb).symm)
  · intro g hg
    rw [Finset.mem_pi] at hg
    let I : Finset (Fin m) := (maximalBlocks S).attach.biUnion fun b ↦ g b.1 b.2
    refine ⟨I, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx
        exact subset_of_mem_maximalBlocks b.2 ((Finset.mem_filter.mp (hg b.1 b.2)).2.1 hxb)
      · rw [isNonconsecutive_iff]
        intro i j hi hj hij
        obtain ⟨b₁, _, hib₁⟩ := Finset.mem_biUnion.mp hi
        obtain ⟨b₂, _, hjb₂⟩ := Finset.mem_biUnion.mp hj
        have hg₁ := (Finset.mem_filter.mp (hg b₁.1 b₁.2)).2
        have hg₂ := (Finset.mem_filter.mp (hg b₂.1 b₂.2)).2
        by_cases hbb : b₁.1 = b₂.1
        · have hbb' : b₁ = b₂ := Subtype.ext hbb
          subst hbb'
          exact isNonconsecutive_iff.mp hg₁.2 hib₁ hjb₂ hij
        · exact not_adj_of_mem_maximalBlocks_of_ne b₁.2 b₂.2 hbb (hg₁.1 hib₁) (hg₂.1 hjb₂)
    · ext b hb x
      simp only [Finset.mem_inter, I, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists]
      refine ⟨?_, fun hxb ↦ ⟨⟨b, hb, hxb⟩, (Finset.mem_filter.mp (hg b hb)).2.1 hxb⟩⟩
      rintro ⟨⟨b', hb', hxb'⟩, hxb⟩
      have hgb' := (Finset.mem_filter.mp (hg b' hb')).2.1 hxb'
      have hbb' : b' = b := by
        by_contra hne
        exact (Finset.disjoint_left.mp (pairwiseDisjoint_maximalBlocks S hb' hb hne) hgb') hxb
      subst hbb'; exact hxb'

/-- Positivity of the Fibonacci product over `maximalBlocks S`. -/
theorem one_le_prod_maximalBlocks_fib {m : ℕ} (S : Finset (Fin m)) :
    1 ≤ ∏ b ∈ maximalBlocks S, Nat.fib (b.card + 2) :=
  Finset.one_le_prod fun _ _ ↦ Nat.fib_pos.mpr (by omega)

end FibonacciNonconsecutive

/-! ### Fixed-minimum Boolean interval fiber size -/

section FiberSize

/-- The number of Boolean intervals `[π, w]_R` in the right weak order on `Equiv.Perm (Fin n)`
with fixed minimal element `π` equals `∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2)`. -/
theorem card_weakBooleanIntervalsFrom {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (weakBooleanIntervalsFrom π).card =
      ∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2) := by
  have hcard := Fintype.card_congr (weakBooleanIntervalsFromEquivNonconsecutive π)
  rw [Fintype.card_coe, Fintype.card_subtype] at hcard
  exact hcard.trans (card_nonconsecutive_subset_eq_prod_fib (ascentSet π))

/-- Pair-finset form of `card_weakBooleanIntervalsFrom`. -/
theorem card_weakBooleanIntervals_filter_fst {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((weakBooleanIntervals n).filter fun p ↦ p.1 = π).card =
      ∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2) := by
  let f : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
    ⟨fun w ↦ (π, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hmap : (weakBooleanIntervals n).filter (fun p ↦ p.1 = π) =
      (weakBooleanIntervalsFrom π).map f := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, mem_weakBooleanIntervals, Finset.mem_map,
      mem_weakBooleanIntervalsFrom, f]
    refine ⟨fun ⟨hvw, h⟩ ↦ ⟨w, h ▸ hvw, by rw [h]; rfl⟩, fun ⟨w', hw', hpair⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hw', rfl⟩
  rw [hmap, Finset.card_map, card_weakBooleanIntervalsFrom]

/-- `Combinatorics.maximalIntervals` product form of `card_weakBooleanIntervalsFrom`. -/
theorem card_weakBooleanIntervalsFrom_eq_prod_maximalIntervals {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (weakBooleanIntervalsFrom π).card =
      ∏ pq ∈ Combinatorics.maximalIntervals (ascentSet π),
        Nat.fib ((Finset.Icc pq.1 pq.2).card + 2) := by
  rw [card_weakBooleanIntervalsFrom, maximalBlocks_def, Finset.prod_image]
  intro pq₁ hpq₁ pq₂ hpq₂ hIcc
  dsimp only at hIcc
  have h₁ := (Combinatorics.mem_maximalIntervals (ascentSet π) pq₁).mp hpq₁
  have h₂ := (Combinatorics.mem_maximalIntervals (ascentSet π) pq₂).mp hpq₂
  have hp1 : pq₁.1 ∈ Finset.Icc pq₂.1 pq₂.2 := hIcc ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₁.1⟩
  have hq1 : pq₁.2 ∈ Finset.Icc pq₂.1 pq₂.2 := hIcc ▸ Finset.mem_Icc.mpr ⟨h₁.1, le_rfl⟩
  have hp2 : pq₂.1 ∈ Finset.Icc pq₁.1 pq₁.2 := hIcc.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₂.1⟩
  have hq2 : pq₂.2 ∈ Finset.Icc pq₁.1 pq₁.2 := hIcc.symm ▸ Finset.mem_Icc.mpr ⟨h₂.1, le_rfl⟩
  exact Prod.ext (le_antisymm (Finset.mem_Icc.mp hp2).1 (Finset.mem_Icc.mp hp1).1)
    (le_antisymm (Finset.mem_Icc.mp hq1).2 (Finset.mem_Icc.mp hq2).2)

end FiberSize

/-! ### Tenner's adjacent-transposition fiber formula -/

section TranspositionFiber

/-- The ascent set of `transposition i` is `Finset.univ.erase i`. -/
@[simp]
theorem ascentSet_transposition {n : ℕ} (i : Fin (n - 1)) :
    ascentSet (transposition i) = Finset.univ.erase i := by
  ext j
  simp only [mem_ascentSet, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h hij
    subst hij
    simp only [transposition_apply_strand, transposition_apply_strandSucc, Fin.lt_def,
      val_strand, val_strandSucc] at h
    omega
  · intro hne
    rw [Fin.lt_def, val_transposition_apply, val_transposition_apply, val_strand, val_strandSucc]
    have h1 := j.isLt; have h2 := i.isLt
    have hv : (j : ℕ) ≠ i := fun h ↦ hne (Fin.ext h)
    split_ifs <;> omega

private lemma maximalBlocks_univ_erase {m : ℕ} (i : Fin m) :
    maximalBlocks ((Finset.univ : Finset (Fin m)).erase i) =
      (if hi0 : 0 < (i : ℕ) then {Finset.Icc ⟨0, i.pos⟩ ⟨(i : ℕ) - 1, by omega⟩} else ∅) ∪
        (if hi1 : (i : ℕ) + 1 < m then
          {Finset.Icc ⟨(i : ℕ) + 1, hi1⟩ ⟨m - 1, by omega⟩} else ∅) := by
  ext b
  simp only [mem_maximalBlocks, Finset.mem_union]
  constructor
  · rintro ⟨p, q, h, rfl⟩
    have hne_i : ∀ x, p ≤ x → x ≤ q → x ≠ i := fun x hpx hxq ↦
      (Finset.mem_erase.mp (h.mem_of_le_of_le hpx hxq)).1
    rcases lt_or_gt_of_ne (hne_i p le_rfl h.1) with hpi | hpi
    · have hqi : (q : ℕ) < i := Fin.lt_def.mp (lt_of_not_ge fun hle ↦
        hne_i i (le_of_lt hpi) hle rfl)
      have hp0 : (p : ℕ) = 0 := by
        by_contra hpos
        exact h.2.2.1 ⟨(p : ℕ) - 1, by omega⟩ (by simp only; omega)
          (by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; omega)
      have hq1 : (q : ℕ) + 1 = i := by
        by_contra hneq
        exact h.2.2.2 ⟨(q : ℕ) + 1, by omega⟩ rfl
          (by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; omega)
      left
      simp only [show 0 < (i : ℕ) by omega, ↓reduceDIte, Finset.mem_singleton]
      exact congrArg₂ Finset.Icc (Fin.ext hp0) (Fin.ext (by simp only; omega))
    · have hp_lt : (i : ℕ) < p := Fin.lt_def.mp hpi
      have hpq : (p : ℕ) ≤ q := Fin.le_def.mp h.1
      have hp1 : (p : ℕ) = (i : ℕ) + 1 := by
        by_contra hneq
        exact h.2.2.1 ⟨(p : ℕ) - 1, by omega⟩ (by simp only; omega)
          (by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; omega)
      have hqm : (q : ℕ) = m - 1 := by
        by_contra hneq
        exact h.2.2.2 ⟨(q : ℕ) + 1, by omega⟩ rfl
          (by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; omega)
      right
      simp only [show (i : ℕ) + 1 < m by omega, ↓reduceDIte, Finset.mem_singleton]
      exact congrArg₂ Finset.Icc (Fin.ext hp1) (Fin.ext hqm)
  · rintro (hleft | hright)
    · split_ifs at hleft with hi0
      · obtain rfl := Finset.mem_singleton.mp hleft
        refine ⟨⟨0, i.pos⟩, ⟨(i : ℕ) - 1, by omega⟩, ⟨Fin.le_def.mpr (Nat.zero_le _),
          fun j hpj hjq ↦ ?_, fun j hjp ↦ ?_, fun j hqj ↦ ?_⟩, rfl⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
          have := Fin.le_def.mp hjq; simp at this; omega
        · simp at hjp
        · simp only at hqj
          have hij : j = i := Fin.ext (by omega)
          subst hij; simp
      · simp at hleft
    · split_ifs at hright with hi1
      · obtain rfl := Finset.mem_singleton.mp hright
        refine ⟨⟨(i : ℕ) + 1, hi1⟩, ⟨m - 1, by omega⟩, ⟨Fin.le_def.mpr (by simp; omega),
          fun j hpj hjq ↦ ?_, fun j hjp ↦ ?_, fun j hqj ↦ ?_⟩, rfl⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
          have := Fin.le_def.mp hpj; simp at this; omega
        · simp only at hjp
          have hij : j = i := Fin.ext (by omega)
          subst hij; simp
        · simp only at hqj; omega
      · simp at hright

/-- Tenner's adjacent-transposition fiber formula (0-indexed form). -/
theorem card_weakBooleanIntervalsFrom_transposition {n : ℕ} (i : Fin (n - 1)) :
    (weakBooleanIntervalsFrom (transposition i)).card =
      Nat.fib ((i : ℕ) + 2) * Nat.fib (n - (i : ℕ)) := by
  rw [card_weakBooleanIntervalsFrom, ascentSet_transposition, maximalBlocks_univ_erase]
  by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < n - 1
  · have hne : Finset.Icc (⟨0, i.pos⟩ : Fin (n - 1)) ⟨(i : ℕ) - 1, by omega⟩ ≠
        Finset.Icc ⟨(i : ℕ) + 1, hi1⟩ ⟨n - 1 - 1, by omega⟩ := by
      intro heq
      have hmem : (⟨0, i.pos⟩ : Fin (n - 1)) ∈
          Finset.Icc (⟨(i : ℕ) + 1, hi1⟩ : Fin (n - 1)) ⟨n - 1 - 1, by omega⟩ :=
        heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_def.mpr (Nat.zero_le _)⟩
      simp [Fin.le_def] at hmem
    simp only [hi0, hi1, ↓reduceDIte, Finset.union_singleton]
    rw [Finset.prod_insert (Finset.notMem_singleton.mpr hne.symm), Finset.prod_singleton,
      Fin.card_Icc, Fin.card_Icc, mul_comm]
    congr 1 <;> congr 1 <;> simp <;> omega
  · have hni : n - (i : ℕ) = 2 := by have := i.isLt; omega
    simp only [hi0, hi1, ↓reduceDIte, Finset.union_empty, Finset.prod_singleton, Fin.card_Icc,
      hni, Nat.fib_two, mul_one]
    congr 1; simp; omega
  · have hi_eq : (i : ℕ) = 0 := by omega
    simp only [hi0, hi1, ↓reduceDIte, Finset.empty_union, Finset.prod_singleton, Fin.card_Icc]
    rw [hi_eq]
    simp only [zero_add, Nat.fib_two, one_mul, tsub_zero]
    congr 1; simp; omega
  · have hi_eq : (i : ℕ) = 0 := by omega
    have hn_eq : n = 2 := by have := i.isLt; omega
    simp only [hi0, hi1, ↓reduceDIte, Finset.empty_union, Finset.prod_empty]
    rw [hi_eq, hn_eq]; decide

/-- Tenner's adjacent-transposition fiber formula (1-indexed form matching `i ∈ [n - 1]`,
where `1 ≤ i` and `i ≤ n - 1` matches `[n - 1] = {1, ..., n - 1}` 1-to-1, which is nonempty
for `2 ≤ n` and maps `i` to the 0-indexed adjacent transposition `⟨i - 1, _⟩ : Fin (n - 1)`). -/
theorem card_weakBooleanIntervalsFrom_transposition_oneIndexed {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (weakBooleanIntervalsFrom (transposition (⟨i - 1, by omega⟩ : Fin (n - 1)))).card =
      Nat.fib (i + 1) * Nat.fib (n - i + 1) := by
  rw [card_weakBooleanIntervalsFrom_transposition]
  congr 2 <;> simp <;> omega

end TranspositionFiber

/-! ### Nontrivial Boolean intervals and concrete witness -/

section NontrivialCorollary

private lemma self_mem_weakBooleanIntervalsFrom {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ weakBooleanIntervalsFrom π := by
  rw [mem_weakBooleanIntervalsFrom, isWeakBooleanInterval_iff]
  exact ⟨∅, Finset.empty_subset _, isNonconsecutive_empty _, by simp⟩

/-- The number of nontrivial Boolean intervals `[π, w]_R` with `w ≠ π` equals
`∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2) - 1` (add-one form). -/
theorem card_weakBooleanIntervalsFrom_ne_add_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((weakBooleanIntervalsFrom π).filter (· ≠ π)).card + 1 =
      ∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2) := by
  have herase : (weakBooleanIntervalsFrom π).filter (· ≠ π) =
      (weakBooleanIntervalsFrom π).erase π := by
    ext w; simp [Finset.mem_erase, and_comm]
  rw [herase, Finset.card_erase_add_one (self_mem_weakBooleanIntervalsFrom π),
    card_weakBooleanIntervalsFrom]

/-- The number of nontrivial Boolean intervals `[π, w]_R` with `w ≠ π` equals
`(∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2)) - 1`. -/
theorem card_weakBooleanIntervalsFrom_ne {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((weakBooleanIntervalsFrom π).filter (· ≠ π)).card =
      (∏ b ∈ maximalBlocks (ascentSet π), Nat.fib (b.card + 2)) - 1 := by
  have h := card_weakBooleanIntervalsFrom_ne_add_one π
  omega

/-- The permutation `412356` in one-line notation, represented in `Equiv.Perm (Fin 6)`. -/
def perm412356 : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1

/-- Definitional unfolding of `perm412356`. -/
theorem perm412356_def :
    perm412356 = Equiv.swap (0 : Fin 6) 3 * Equiv.swap 3 2 * Equiv.swap 2 1 := (rfl)

/-- The permutation `412356` in `Equiv.Perm (Fin 6)` has ascent set `{1, 2, 3, 4}`. -/
theorem ascentSet_perm412356 :
    ascentSet perm412356 = Finset.Icc (1 : Fin 5) 4 := by
  ext j
  simp only [mem_ascentSet, perm412356_def, Equiv.Perm.mul_apply, Finset.mem_Icc, Fin.lt_def]
  rw [Fin.le_def, Fin.le_def]
  fin_cases j <;>
    simp [Equiv.swap_apply_def, Fin.ext_iff, val_strand, val_strandSucc]

/-- `412356` has `8` Boolean intervals `[π, w]_R` in the right weak order on
`Equiv.Perm (Fin 6)`. -/
theorem card_weakBooleanIntervalsFrom_perm412356 :
    (weakBooleanIntervalsFrom perm412356).card = 8 := by
  rw [card_weakBooleanIntervalsFrom, ascentSet_perm412356]
  have hblocks : maximalBlocks (Finset.Icc (1 : Fin 5) 4) = {Finset.Icc (1 : Fin 5) 4} := by
    ext b
    simp only [mem_maximalBlocks, Finset.mem_singleton]
    constructor
    · rintro ⟨p, q, h, rfl⟩
      have h14 := Finset.mem_Icc.mp h.left_mem
      have h14' := Finset.mem_Icc.mp h.right_mem
      rw [Fin.le_def] at h14 h14'
      have hp : p = 1 := by
        by_contra hne
        have hpred : (⟨(p : ℕ) - 1, by omega⟩ : Fin 5) ∈ Finset.Icc (1 : Fin 5) 4 := by
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; simp; omega
        exact h.2.2.1 ⟨(p : ℕ) - 1, by omega⟩ (by simp; omega) hpred
      have hq : q = 4 := by
        by_contra hne
        have hsucc : (⟨(q : ℕ) + 1, by omega⟩ : Fin 5) ∈ Finset.Icc (1 : Fin 5) 4 := by
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; simp; omega
        exact h.2.2.2 ⟨(q : ℕ) + 1, by omega⟩ rfl hsucc
      subst hp hq; rfl
    · rintro rfl
      refine ⟨1, 4, ⟨by decide, fun j hpj hjq ↦ Finset.mem_Icc.mpr ⟨hpj, hjq⟩,
        fun j hjp ↦ ?_, fun j hqj ↦ ?_⟩, rfl⟩
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; simp at hjp ⊢; omega
      · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; simp at hqj ⊢; omega
  rw [hblocks, Finset.prod_singleton, Fin.card_Icc]
  decide

/-- `412356` has `7` nontrivial Boolean intervals `[π, w]_R` (`w ≠ π`) in `Equiv.Perm (Fin 6)`. -/
theorem card_weakBooleanIntervalsFrom_ne_perm412356 :
    ((weakBooleanIntervalsFrom perm412356).filter (· ≠ perm412356)).card = 7 := by
  have h := card_weakBooleanIntervalsFrom_ne_add_one perm412356
  rw [← card_weakBooleanIntervalsFrom, card_weakBooleanIntervalsFrom_perm412356] at h
  omega

end NontrivialCorollary

end Papers.arxiv_2306_14734
