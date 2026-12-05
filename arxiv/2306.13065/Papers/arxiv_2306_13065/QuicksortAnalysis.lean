module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Jan Kretschmann, J.
   Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm", arXiv:2306.13065 (v1),
   https://arxiv.org/abs/2306.13065v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2306_13065.Quicksort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-Random Average-Case and Total Comparison Analysis of Quicksort

This module formalizes the uniform-random average-case comparison analysis ($Q_n$, Equations
(1)–(2)) and total-comparison formulas and recurrences ($A_n$, Equations (3) and (5)) for
`Quicksort` from Pamela E. Harris, Jan Kretschmann, and J. Carlos Martínez Mori, "Lucky Cars and
the Quicksort Algorithm" (`arXiv:2306.13065v1`).

Specifically, we define the total pivot comparisons `totalComparisonsWith` /
`quicksortTotalComparisons` ($A_n$) over all permutations `Equiv.Perm (Fin n)` and expected pivot
comparisons `expectedComparisonsWith` / `quicksortExpectedComparisons` ($Q_n = A_n / n!$),
establish pivot-strategy invariance (`expectedComparisonsWith_eq_quicksortExpectedComparisons`,
`totalComparisonsWith_eq_quicksortTotalComparisons`) via an explicit permutation decomposition
equivalence `permDecomp` and the order-embedding invariance theorem
`quicksortComparisonsWith_map_of_strictMono`, derive Equation (1)
($Q_n = (n - 1) + \frac{1}{n} \sum_{k=1}^n (Q_{k-1} + Q_{n-k})$), solve it to obtain Equation (2)
($Q_n = 2(n + 1) H_n - 4n = O(n \log n)$) and non-integrality ($Q_3 = 8/3 \notin \mathbb{Z}$),
establish Equation (3) ($A_n = n! Q_n = n! [2(n + 1) H_n - 4n]$) with small values $A_2 = 2$,
$A_3 = 16$, $A_4 = 116$, and prove the first-order recurrence and Equation (5) second-order
recurrence `SatisfiesMainRecurrence` ($f_n = 2n f_{n-1} - n(n - 1) f_{n-2} + 2(n - 1)!$,
$f_0 = f_1 = 0$) along with its uniqueness theorem `satisfiesMainRecurrence_unique`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `totalComparisonsWith`, `quicksortTotalComparisons`, `quicksortTotalComparisons_def`,
  `expectedComparisonsWith`, `expectedComparisonsWith_def`, `quicksortExpectedComparisons`,
  `quicksortExpectedComparisons_def`, and `*_zero` / `*_one` simp lemmas: total and expected
  pivot comparison counts over `Equiv.Perm (Fin n)`.
- `expectedComparisonsWith_rec`, `quicksortExpectedComparisons_rec`: Equation (1) recursive
  relation for $Q_n$ when $n \ge 1$.
- `expectedComparisonsWith_eq_quicksortExpectedComparisons`,
  `totalComparisonsWith_eq_quicksortTotalComparisons`: independence of $Q_n$ and $A_n$ from the
  position-based pivot selection strategy `PivotStrategy`.
- `mul_quicksortExpectedComparisons_rec`, `quicksortExpectedComparisons_eq_harmonic`,
  `quicksortExpectedComparisons_bigO_footnote`, `quicksortExpectedComparisons_isBigO_mul_log`,
  `quicksortExpectedComparisons_three`, `not_forall_exists_int_quicksortExpectedComparisons`:
  telescoping recurrence, Equation (2) harmonic closed form $Q_n = 2(n + 1) H_n - 4n$,
  $O(n \log n)$ asymptotic bound, and non-integrality of $Q_n$.
- `quicksortTotalComparisons_cast_eq_mul_expected`, `quicksortTotalComparisons_cast_eq_harmonic`,
  `quicksortTotalComparisons_two`, `quicksortTotalComparisons_three`,
  `quicksortTotalComparisons_four`: Equation (3) closed form for $A_n$ and concrete OEIS A288964
  values.
- `quicksortTotalComparisons_firstOrder_rec`, `SatisfiesMainRecurrence`,
  `satisfiesMainRecurrence_def`, `satisfiesMainRecurrence_unique`,
  `satisfiesMainRecurrence_quicksortTotalComparisons`,
  `quicksortTotalComparisons_secondOrder_nat`: Equation (5) second-order recurrence and uniqueness.

## Source correspondence

- `arxivVersion.tex` (`arXiv:2306.13065v1`):
  - Section 1 (Equations (1)–(3), lines 180–201): `expectedComparisonsWith_rec`,
    `quicksortExpectedComparisons_rec`, `quicksortExpectedComparisons_eq_harmonic`,
    `quicksortExpectedComparisons_bigO_footnote`, `quicksortExpectedComparisons_isBigO_mul_log`,
    `not_forall_exists_int_quicksortExpectedComparisons`,
    `quicksortTotalComparisons_cast_eq_mul_expected`,
    `quicksortTotalComparisons_cast_eq_harmonic`.
  - Section 2 (Proof of Theorem 1, Equation (5), lines 305–322):
    `mul_quicksortExpectedComparisons_rec`, `quicksortTotalComparisons_firstOrder_rec`,
    `SatisfiesMainRecurrence`, `satisfiesMainRecurrence_unique`,
    `satisfiesMainRecurrence_quicksortTotalComparisons`,
    `quicksortTotalComparisons_secondOrder_nat`.

## Formalization notes

None for the definitions, recurrences, closed forms, and asymptotic bounds in this module.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Uniform Random Orderings, Equation (1), Equation (2), Equation (3), and Equation (5) -/

/-- Total pivot comparisons made by `quicksortComparisonsWith pivot` over all permutations of
`Fin n`. -/
def totalComparisonsWith (pivot : PivotStrategy) (n : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), quicksortComparisonsWith pivot (List.ofFn σ)

/-- Total pivot comparisons made by `quicksort` over all permutations of `Fin n`. -/
def quicksortTotalComparisons (n : ℕ) : ℕ := totalComparisonsWith rightmostPivot n

/-- Definition lemma for `quicksortTotalComparisons`. -/
theorem quicksortTotalComparisons_def (n : ℕ) :
    quicksortTotalComparisons n = totalComparisonsWith rightmostPivot n := by rfl

/-- Expected number of pivot comparisons made by `quicksortWith pivot` on a uniform random
permutation of `Fin n`. -/
def expectedComparisonsWith (pivot : PivotStrategy) (n : ℕ) : ℚ :=
  (totalComparisonsWith pivot n : ℚ) / (n.factorial : ℚ)

/-- Definition lemma for `expectedComparisonsWith`. -/
theorem expectedComparisonsWith_def (pivot : PivotStrategy) (n : ℕ) :
    expectedComparisonsWith pivot n = (totalComparisonsWith pivot n : ℚ) / (n.factorial : ℚ) := by
  rfl

/-- Expected number of pivot comparisons made by `quicksort` on a uniform random permutation of
`Fin n`. -/
def quicksortExpectedComparisons (n : ℕ) : ℚ := expectedComparisonsWith rightmostPivot n

/-- Definition lemma for `quicksortExpectedComparisons`. -/
theorem quicksortExpectedComparisons_def (n : ℕ) :
    quicksortExpectedComparisons n = expectedComparisonsWith rightmostPivot n := by rfl

@[simp] theorem totalComparisonsWith_zero (pivot : PivotStrategy) :
    totalComparisonsWith pivot 0 = 0 := by simp [totalComparisonsWith]

@[simp] theorem totalComparisonsWith_one (pivot : PivotStrategy) :
    totalComparisonsWith pivot 1 = 0 := by simp [totalComparisonsWith]

@[simp] theorem quicksortTotalComparisons_zero : quicksortTotalComparisons 0 = 0 :=
  totalComparisonsWith_zero rightmostPivot

@[simp] theorem quicksortTotalComparisons_one : quicksortTotalComparisons 1 = 0 :=
  totalComparisonsWith_one rightmostPivot

@[simp] theorem expectedComparisonsWith_zero (pivot : PivotStrategy) :
    expectedComparisonsWith pivot 0 = 0 := by simp [expectedComparisonsWith]

@[simp] theorem expectedComparisonsWith_one (pivot : PivotStrategy) :
    expectedComparisonsWith pivot 1 = 0 := by simp [expectedComparisonsWith]

@[simp] theorem quicksortExpectedComparisons_zero : quicksortExpectedComparisons 0 = 0 :=
  expectedComparisonsWith_zero rightmostPivot

@[simp] theorem quicksortExpectedComparisons_one : quicksortExpectedComparisons 1 = 0 :=
  expectedComparisonsWith_one rightmostPivot

private lemma eraseIdx_ofFn_eq_ofFn_succAbove {n : ℕ} {α : Type*} (f : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    (List.ofFn f).eraseIdx i = List.ofFn (fun j : Fin n ↦ f (i.succAbove j)) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact i.isLt),
      List.length_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  · intro j hj1 hj2
    have hjn : j < n := by simpa using hj2
    rw [List.getElem_ofFn]
    by_cases hji : j < i
    · rw [List.getElem_eraseIdx_of_lt hj1 hji, List.getElem_ofFn]
      have hlt : Fin.castSucc ⟨j, hjn⟩ < i := hji
      simp [Fin.succAbove_of_castSucc_lt i ⟨j, hjn⟩ hlt]
    · rw [List.getElem_eraseIdx_of_ge hj1 (Nat.not_lt.mp hji), List.getElem_ofFn]
      have hle : i ≤ Fin.castSucc ⟨j, hjn⟩ := Nat.not_lt.mp hji
      simp [Fin.succAbove_of_le_castSucc i ⟨j, hjn⟩ hle]

private lemma list_ofFn_filter_eq_map {m : ℕ} (g : Fin m → Fin (m + 1)) (p : Fin (m + 1) → Bool) :
    (List.ofFn g).filter p = ((List.finRange m).filter (fun j ↦ p (g j))).map g := by
  rw [List.ofFn_eq_map, List.filter_map]
  rfl

private lemma finRange_filter_eq_sort {m : ℕ} (s : Finset (Fin m))
    [DecidablePred (· ∈ s)] :
    (List.finRange m).filter (fun j ↦ decide (j ∈ s)) = s.sort := by
  have hpw : ((List.finRange m).filter (fun j ↦ decide (j ∈ s))).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange m).imp (fun h ↦ h.le)).filter _
  have hnd : ((List.finRange m).filter (fun j ↦ decide (j ∈ s))).Nodup :=
    (List.nodup_finRange m).filter _
  have hperm : ((List.finRange m).filter (fun j ↦ decide (j ∈ s))).Perm s.sort :=
    (List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup s _)).mpr fun a ↦ by
      simp [List.mem_filter, Finset.mem_sort]
  exact hperm.eq_of_pairwise' hpw (Finset.pairwise_sort s _)

private noncomputable def ltOrderIsoFin {m : ℕ} (k : Fin (m + 1)) :
    Fin k.1 ≃o { y : Fin (m + 1) // y < k } :=
  (Finset.orderIsoOfFin (Finset.Iio k) (by rw [Fin.card_Iio])).trans
    ⟨⟨fun x ↦ ⟨x.1, Finset.mem_Iio.mp x.2⟩, fun x ↦ ⟨x.1, Finset.mem_Iio.mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private noncomputable def gtOrderIsoFin {m : ℕ} (k : Fin (m + 1)) :
    Fin (m - k.1) ≃o { y : Fin (m + 1) // k < y } :=
  (Finset.orderIsoOfFin (Finset.Ioi k) (by
    rw [Fin.card_Ioi, show m + 1 - 1 - k.1 = m - k.1 by omega])).trans
    ⟨⟨fun x ↦ ⟨x.1, Finset.mem_Ioi.mp x.2⟩, fun x ↦ ⟨x.1, Finset.mem_Ioi.mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma ltOrderIsoFin_strictMono {m : ℕ} (k : Fin (m + 1)) :
    StrictMono (fun b : Fin k.1 ↦ (ltOrderIsoFin k b).1) :=
  fun _ _ h ↦ (ltOrderIsoFin k).strictMono h

private lemma gtOrderIsoFin_strictMono {m : ℕ} (k : Fin (m + 1)) :
    StrictMono (fun b : Fin (m - k.1) ↦ (gtOrderIsoFin k b).1) :=
  fun _ _ h ↦ (gtOrderIsoFin k).strictMono h

private noncomputable def permDecompSet {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    Finset (Fin m) :=
  Finset.univ.filter fun j ↦ σ (i.succAbove j) < σ i

private lemma permDecompSet_card {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    (permDecompSet i σ).card = (σ i).1 := by
  have hmap : (permDecompSet i σ).image (fun j ↦ σ (i.succAbove j)) = Finset.Iio (σ i) := by
    ext y
    simp only [Finset.mem_image, permDecompSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iio]
    refine ⟨fun ⟨j, hj, hy⟩ ↦ hy ▸ hj, fun hy ↦ ?_⟩
    have hne : σ.symm y ≠ i := fun h ↦ hy.ne (by simpa using congrArg σ h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, by rwa [hj, Equiv.apply_symm_apply], by rw [hj, Equiv.apply_symm_apply]⟩
  have hinj : Set.InjOn (fun j ↦ σ (i.succAbove j)) (permDecompSet i σ) :=
    fun _ _ _ _ hab ↦ Fin.succAbove_right_injective (σ.injective hab)
  rw [← Finset.card_image_of_injOn hinj, hmap, Fin.card_Iio]

private lemma permDecompSet_compl_card {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    (permDecompSet i σ)ᶜ.card = m - (σ i).1 := by
  rw [Finset.card_compl, Fintype.card_fin, permDecompSet_card]

private noncomputable def permDecompLeft {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (σ i).1) :=
  let s := permDecompSet i σ
  let eL := ltOrderIsoFin (σ i)
  let eS := s.orderIsoOfFin (permDecompSet_card i σ)
  let gL : Fin (σ i).1 → Fin (σ i).1 := fun a ↦
    eL.symm ⟨σ (i.succAbove (eS a).1), (Finset.mem_filter.mp (eS a).2).2⟩
  have hgL : Function.Injective gL := fun a b hab ↦ by
    have hab' := congrArg (fun x ↦ (eL x).1) hab
    simp only [gL, OrderIso.apply_symm_apply] at hab'
    exact eS.injective (Subtype.ext (Fin.succAbove_right_injective (σ.injective hab')))
  Equiv.ofBijective gL hgL.bijective_of_finite

private noncomputable def permDecompRight {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m - (σ i).1)) :=
  let s := permDecompSet i σ
  let eR := gtOrderIsoFin (σ i)
  let eSc := sᶜ.orderIsoOfFin (permDecompSet_compl_card i σ)
  let gR : Fin (m - (σ i).1) → Fin (m - (σ i).1) := fun a ↦
    eR.symm ⟨σ (i.succAbove (eSc a).1), by
      have hne : σ (i.succAbove (eSc a).1) ≠ σ i := fun h ↦
        Fin.succAbove_ne i (eSc a).1 (σ.injective h)
      have hnot : ¬ σ (i.succAbove (eSc a).1) < σ i := by
        simpa [s, permDecompSet] using (eSc a).2
      exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
  have hgR : Function.Injective gR := fun a b hab ↦ by
    have hab' := congrArg (fun x ↦ (eR x).1) hab
    simp only [gR, OrderIso.apply_symm_apply] at hab'
    exact eSc.injective (Subtype.ext (Fin.succAbove_right_injective (σ.injective hab')))
  Equiv.ofBijective gR hgR.bijective_of_finite

private noncomputable def permDecompTo {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    Σ k : Fin (m + 1),
      Σ _s : { s : Finset (Fin m) // s.card = k.1 },
        Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1)) :=
  ⟨σ i, ⟨permDecompSet i σ, permDecompSet_card i σ⟩, permDecompLeft i σ, permDecompRight i σ⟩

private noncomputable def permDecompInvFun {m : ℕ} (i k : Fin (m + 1))
    (s : { s : Finset (Fin m) // s.card = k.1 })
    (τL : Equiv.Perm (Fin k.1)) (τR : Equiv.Perm (Fin (m - k.1))) (x : Fin (m + 1)) :
    Fin (m + 1) :=
  if hx : x = i then k
  else
    let j := (finSuccAboveEquiv i).symm ⟨x, hx⟩
    if hj : j ∈ s.1 then (ltOrderIsoFin k (τL ((s.1.orderIsoOfFin s.2).symm ⟨j, hj⟩))).1
    else (gtOrderIsoFin k (τR ((s.1ᶜ.orderIsoOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, s.2])).symm ⟨j, by simpa using hj⟩))).1

private noncomputable def permDecompInv {m : ℕ} (i : Fin (m + 1))
    (z : Σ k : Fin (m + 1),
      Σ _s : { s : Finset (Fin m) // s.card = k.1 },
        Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1))) :
    Equiv.Perm (Fin (m + 1)) :=
  let ⟨k, s, τL, τR⟩ := z
  have hf : Function.Injective (permDecompInvFun i k s τL τR) := by
    intro x₁ x₂ hfx
    by_cases h1 : x₁ = i <;> by_cases h2 : x₂ = i
    · exact h1.trans h2.symm
    · rw [permDecompInvFun, dite_eq_left h1, permDecompInvFun, dite_eq_right h2] at hfx
      dsimp only at hfx; split_ifs at hfx
      · exact False.elim ((ltOrderIsoFin k _).2.ne hfx.symm)
      · exact False.elim ((gtOrderIsoFin k _).2.ne' hfx.symm)
    · rw [permDecompInvFun, dite_eq_right h1, permDecompInvFun, dite_eq_left h2] at hfx
      dsimp only at hfx; split_ifs at hfx
      · exact False.elim ((ltOrderIsoFin k _).2.ne hfx)
      · exact False.elim ((gtOrderIsoFin k _).2.ne' hfx)
    · rw [permDecompInvFun, dite_eq_right h1, permDecompInvFun, dite_eq_right h2] at hfx
      dsimp only at hfx; split_ifs at hfx with h1m h2m h2m'
      · have h12 := ((s.1.orderIsoOfFin s.2).symm.injective
          (τL.injective ((ltOrderIsoFin k).injective (Subtype.ext hfx))))
        have hjj : (finSuccAboveEquiv i).symm ⟨x₁, h1⟩ =
            (finSuccAboveEquiv i).symm ⟨x₂, h2⟩ := by simpa using congrArg Subtype.val h12
        exact congrArg Subtype.val ((finSuccAboveEquiv i).symm.injective hjj)
      · exact False.elim (((ltOrderIsoFin k _).2.trans (gtOrderIsoFin k _).2).ne hfx)
      · exact False.elim (((ltOrderIsoFin k _).2.trans (gtOrderIsoFin k _).2).ne' hfx)
      · have h12 := ((s.1ᶜ.orderIsoOfFin _).symm.injective
          (τR.injective ((gtOrderIsoFin k).injective (Subtype.ext hfx))))
        have hjj : (finSuccAboveEquiv i).symm ⟨x₁, h1⟩ =
            (finSuccAboveEquiv i).symm ⟨x₂, h2⟩ := by simpa using congrArg Subtype.val h12
        exact congrArg Subtype.val ((finSuccAboveEquiv i).symm.injective hjj)
  Equiv.ofBijective (permDecompInvFun i k s τL τR) hf.bijective_of_finite

private lemma permDecompInv_at {m : ℕ} (i : Fin (m + 1)) (z) :
    permDecompInv i z i = z.1 := by
  rcases z with ⟨k, s, τL, τR⟩; simp [permDecompInv, permDecompInvFun]

private lemma orderIsoOfFin_symm_congr {m c : ℕ} (t : Finset (Fin m)) (ht : t.card = c)
    {a b : Fin m} (ha : a ∈ t) (hb : b ∈ t) (hab : a = b) :
    (t.orderIsoOfFin ht).symm ⟨a, ha⟩ = (t.orderIsoOfFin ht).symm ⟨b, hb⟩ := by subst hab; rfl

private lemma permDecompInv_succAbove_mem {m : ℕ} (i k : Fin (m + 1))
    (s : { s : Finset (Fin m) // s.card = k.1 })
    (τL : Equiv.Perm (Fin k.1)) (τR : Equiv.Perm (Fin (m - k.1))) {j : Fin m} (hj : j ∈ s.1) :
    permDecompInv i ⟨k, s, τL, τR⟩ (i.succAbove j) =
      (ltOrderIsoFin k (τL ((s.1.orderIsoOfFin s.2).symm ⟨j, hj⟩))).1 := by
  have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
  have hj_eq : (finSuccAboveEquiv i).symm ⟨i.succAbove j, hne⟩ = j := by
    rw [Equiv.symm_apply_eq, finSuccAboveEquiv_apply]
  change permDecompInvFun i k s τL τR (i.succAbove j) = _
  rw [permDecompInvFun, dite_eq_right hne]; dsimp only
  have hmem : (finSuccAboveEquiv i).symm ⟨i.succAbove j, hne⟩ ∈ s.1 := by rw [hj_eq]; exact hj
  rw [dite_eq_left hmem]
  exact congrArg (fun x ↦ (ltOrderIsoFin k (τL x)).1)
    (orderIsoOfFin_symm_congr s.1 s.2 hmem hj hj_eq)

private lemma permDecompInv_succAbove_notMem {m : ℕ} (i k : Fin (m + 1))
    (s : { s : Finset (Fin m) // s.card = k.1 })
    (τL : Equiv.Perm (Fin k.1)) (τR : Equiv.Perm (Fin (m - k.1))) {j : Fin m} (hj : j ∉ s.1) :
    permDecompInv i ⟨k, s, τL, τR⟩ (i.succAbove j) =
      (gtOrderIsoFin k (τR ((s.1ᶜ.orderIsoOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, s.2])).symm
        ⟨j, by simpa using hj⟩))).1 := by
  have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
  have hj_eq : (finSuccAboveEquiv i).symm ⟨i.succAbove j, hne⟩ = j := by
    rw [Equiv.symm_apply_eq, finSuccAboveEquiv_apply]
  change permDecompInvFun i k s τL τR (i.succAbove j) = _
  rw [permDecompInvFun, dite_eq_right hne]; dsimp only
  have hnot : (finSuccAboveEquiv i).symm ⟨i.succAbove j, hne⟩ ∉ s.1 := by rw [hj_eq]; exact hj
  rw [dite_eq_right hnot]
  exact congrArg (fun x ↦ (gtOrderIsoFin k (τR x)).1)
    (orderIsoOfFin_symm_congr s.1ᶜ _ (by simpa using hnot) (by simpa using hj) hj_eq)

private lemma sigma_decomp_eq {m : ℕ} {k₁ k₂ : Fin (m + 1)} (hk : k₁ = k₂)
    {s₁ : { s : Finset (Fin m) // s.card = k₁.1 }}
    {s₂ : { s : Finset (Fin m) // s.card = k₂.1 }} (hs : s₁.1 = s₂.1)
    {p₁ : Equiv.Perm (Fin k₁.1) × Equiv.Perm (Fin (m - k₁.1))}
    {p₂ : Equiv.Perm (Fin k₂.1) × Equiv.Perm (Fin (m - k₂.1))}
    (hL : ∀ a : Fin k₁.1, (p₁.1 a).1 = (p₂.1 (a.cast (by rw [hk]))).1)
    (hR : ∀ a : Fin (m - k₁.1), (p₁.2 a).1 = (p₂.2 (a.cast (by rw [hk]))).1) :
    (⟨k₁, s₁, p₁⟩ :
      Σ k : Fin (m + 1),
        Σ _s : { s : Finset (Fin m) // s.card = k.1 },
          Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1))) =
      ⟨k₂, s₂, p₂⟩ := by
  subst hk; obtain rfl : s₁ = s₂ := Subtype.ext hs
  have hp : p₁ = p₂ := Prod.ext (Equiv.ext fun a ↦ Fin.ext (hL a))
    (Equiv.ext fun a ↦ Fin.ext (hR a))
  subst hp; rfl

private lemma ltOrderIsoFin_symm_val_congr {m : ℕ} {k₁ k₂ : Fin (m + 1)} (hk : k₁ = k₂)
    (x : { y : Fin (m + 1) // y < k₁ }) :
    ((ltOrderIsoFin k₁).symm x).1 = ((ltOrderIsoFin k₂).symm ⟨x.1, hk ▸ x.2⟩).1 := by subst hk; rfl

private lemma gtOrderIsoFin_symm_val_congr {m : ℕ} {k₁ k₂ : Fin (m + 1)} (hk : k₁ = k₂)
    (x : { y : Fin (m + 1) // k₁ < y }) :
    ((gtOrderIsoFin k₁).symm x).1 = ((gtOrderIsoFin k₂).symm ⟨x.1, hk ▸ x.2⟩).1 := by subst hk; rfl

private lemma orderIsoOfFin_val_congr {m c₁ c₂ : ℕ} {s₁ s₂ : Finset (Fin m)} (hs : s₁ = s₂)
    (hc₁ : s₁.card = c₁) (hc₂ : s₂.card = c₂) (a : Fin c₁) :
    ((s₁.orderIsoOfFin hc₁) a).1 =
      ((s₂.orderIsoOfFin hc₂) (a.cast (by subst hs; exact hc₁.symm.trans hc₂))).1 := by
  subst hs; obtain rfl : c₁ = c₂ := hc₁.symm.trans hc₂; rfl

private lemma permDecompLeft_apply {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1)))
    (a : Fin (σ i).1) :
    (ltOrderIsoFin (σ i) (permDecompLeft i σ a)).1 =
      σ (i.succAbove ((permDecompSet i σ).orderIsoOfFin (permDecompSet_card i σ) a).1) := by
  change (ltOrderIsoFin (σ i) ((ltOrderIsoFin (σ i)).symm
    ⟨σ (i.succAbove ((permDecompSet i σ).orderIsoOfFin (permDecompSet_card i σ) a).1), _⟩)).1 = _
  rw [OrderIso.apply_symm_apply]

private lemma permDecompRight_apply {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m - (σ i).1)) :
    (gtOrderIsoFin (σ i) (permDecompRight i σ a)).1 =
      σ (i.succAbove ((permDecompSet i σ)ᶜ.orderIsoOfFin
        (permDecompSet_compl_card i σ) a).1) := by
  change (gtOrderIsoFin (σ i) ((gtOrderIsoFin (σ i)).symm
    ⟨σ (i.succAbove ((permDecompSet i σ)ᶜ.orderIsoOfFin
      (permDecompSet_compl_card i σ) a).1), _⟩)).1 = _
  rw [OrderIso.apply_symm_apply]

private noncomputable def permDecomp {m : ℕ} (i : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ k : Fin (m + 1),
        Σ _s : { s : Finset (Fin m) // s.card = k.1 },
          Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1)) where
  toFun := permDecompTo i
  invFun := permDecompInv i
  left_inv σ := by
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [permDecompInv_at, permDecompTo]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hxi
      subst hj
      by_cases hlt : σ (i.succAbove j) < σ i
      · have hjmem : j ∈ permDecompSet i σ := by simpa [permDecompSet] using hlt
        dsimp only [permDecompTo]
        rw [permDecompInv_succAbove_mem i _ _ _ _ hjmem, permDecompLeft_apply,
          OrderIso.apply_symm_apply]
      · have hjnot : j ∉ permDecompSet i σ := by simpa [permDecompSet] using hlt
        dsimp only [permDecompTo]
        rw [permDecompInv_succAbove_notMem i _ _ _ _ hjnot, permDecompRight_apply,
          OrderIso.apply_symm_apply]
  right_inv := by
    rintro ⟨k, ⟨s, hs⟩, τL, τR⟩
    let σ := permDecompInv i ⟨k, ⟨s, hs⟩, τL, τR⟩
    have hki : σ i = k := permDecompInv_at i _
    have hsi : permDecompSet i σ = s := by
      ext j; rw [permDecompSet, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hki]
      by_cases hj : j ∈ s
      · rw [permDecompInv_succAbove_mem i k ⟨s, hs⟩ τL τR hj]
        simp only [hj, iff_true]; exact (ltOrderIsoFin k _).2
      · rw [permDecompInv_succAbove_notMem i k ⟨s, hs⟩ τL τR hj]
        simp only [hj, iff_false, not_lt]; exact le_of_lt (gtOrderIsoFin k _).2
    have hsc_eq : (permDecompSet i σ)ᶜ = sᶜ := by rw [hsi]
    have hsc_card : sᶜ.card = m - k.1 := by rw [Finset.card_compl, Fintype.card_fin, hs]
    refine sigma_decomp_eq hki hsi ?_ ?_
    · intro a; dsimp only [permDecompTo]
      have h1 := permDecompLeft_apply i σ a
      have hmem : ((permDecompSet i σ).orderIsoOfFin (permDecompSet_card i σ) a).1 ∈ s :=
        hsi ▸ ((permDecompSet i σ).orderIsoOfFin (permDecompSet_card i σ) a).2
      rw [permDecompInv_succAbove_mem i k ⟨s, hs⟩ τL τR hmem] at h1
      have hlt_lhs : (ltOrderIsoFin (σ i) (permDecompLeft i σ a)).1 < k :=
        hki ▸ (ltOrderIsoFin (σ i) (permDecompLeft i σ a)).2
      have h2 := ltOrderIsoFin_symm_val_congr hki
        ⟨(ltOrderIsoFin (σ i) (permDecompLeft i σ a)).1, (ltOrderIsoFin (σ i) _).2⟩
      have hsub : (⟨(ltOrderIsoFin (σ i) (permDecompLeft i σ a)).1, hlt_lhs⟩ :
          { y : Fin (m + 1) // y < k }) =
          ltOrderIsoFin k (τL ((s.orderIsoOfFin hs).symm
            ⟨((permDecompSet i σ).orderIsoOfFin (permDecompSet_card i σ) a).1, hmem⟩)) :=
        Subtype.ext h1
      rw [Subtype.coe_eta, OrderIso.symm_apply_apply] at h2
      rw [hsub, OrderIso.symm_apply_apply] at h2
      rw [h2]; congr 2; rw [← RelIso.eq_symm_apply]; ext1
      exact orderIsoOfFin_val_congr hsi (permDecompSet_card i σ) hs a
    · intro a; dsimp only [permDecompTo]
      have h1 := permDecompRight_apply i σ a
      have hmemc : ((permDecompSet i σ)ᶜ.orderIsoOfFin
          (permDecompSet_compl_card i σ) a).1 ∈ sᶜ :=
        hsc_eq ▸ ((permDecompSet i σ)ᶜ.orderIsoOfFin (permDecompSet_compl_card i σ) a).2
      have hnot : ((permDecompSet i σ)ᶜ.orderIsoOfFin
          (permDecompSet_compl_card i σ) a).1 ∉ s := by simpa using hmemc
      rw [permDecompInv_succAbove_notMem i k ⟨s, hs⟩ τL τR hnot] at h1
      have hgt_lhs : k < (gtOrderIsoFin (σ i) (permDecompRight i σ a)).1 :=
        hki ▸ (gtOrderIsoFin (σ i) (permDecompRight i σ a)).2
      have h2 := gtOrderIsoFin_symm_val_congr hki
        ⟨(gtOrderIsoFin (σ i) (permDecompRight i σ a)).1, (gtOrderIsoFin (σ i) _).2⟩
      have hsub : (⟨(gtOrderIsoFin (σ i) (permDecompRight i σ a)).1, hgt_lhs⟩ :
          { y : Fin (m + 1) // k < y }) =
          gtOrderIsoFin k (τR ((sᶜ.orderIsoOfFin hsc_card).symm
            ⟨((permDecompSet i σ)ᶜ.orderIsoOfFin
              (permDecompSet_compl_card i σ) a).1, hmemc⟩)) :=
        Subtype.ext h1
      rw [Subtype.coe_eta, OrderIso.symm_apply_apply] at h2
      rw [hsub, OrderIso.symm_apply_apply] at h2
      rw [h2]; congr 2; rw [← RelIso.eq_symm_apply]; ext1
      exact orderIsoOfFin_val_congr hsc_eq (permDecompSet_compl_card i σ) hsc_card a

private lemma quicksortComparisonsWith_permDecomp (pivot : PivotStrategy) {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    quicksortComparisonsWith pivot (List.ofFn σ) =
      m + quicksortComparisonsWith pivot (List.ofFn (permDecomp (pivot m) σ).2.2.1) +
        quicksortComparisonsWith pivot (List.ofFn (permDecomp (pivot m) σ).2.2.2) := by
  set i := pivot m
  have hlen : (List.ofFn σ).length = m + 1 := List.length_ofFn
  rw [quicksortComparisonsWith_eq_of_length_eq_succ pivot hlen]
  set i' : Fin (List.ofFn σ).length := i.cast hlen.symm
  have hi_val : (i' : ℕ) = (i : ℕ) := rfl
  have hp : (List.ofFn σ)[i'] = σ i := by
    change (List.ofFn σ)[(i' : ℕ)] = σ i; rw [List.getElem_ofFn]; simp [hi_val]
  have hrest : (List.ofFn σ).eraseIdx i' =
      List.ofFn (fun j : Fin m ↦ σ (i.succAbove j)) := by
    rw [hi_val]; exact eraseIdx_ofFn_eq_ofFn_succAbove σ i
  set s := permDecompSet i σ
  have hs_card : s.card = (σ i).1 := permDecompSet_card i σ
  have hsc_card : sᶜ.card = m - (σ i).1 := permDecompSet_compl_card i σ
  have hL_map :
      ((List.ofFn σ).eraseIdx i').filter (fun x ↦ decide (x ≤ (List.ofFn σ)[i'])) =
        (List.ofFn (permDecompLeft i σ)).map (fun b ↦ (ltOrderIsoFin (σ i) b).1) := by
    rw [hp, hrest, list_ofFn_filter_eq_map]
    have hfilt : (List.finRange m).filter (fun j ↦ decide (σ (i.succAbove j) ≤ σ i)) =
        (List.finRange m).filter (fun j ↦ decide (j ∈ s)) := by
      refine List.filter_congr fun j _ ↦ ?_
      have hne : σ (i.succAbove j) ≠ σ i := fun h ↦ Fin.succAbove_ne i j (σ.injective h)
      simp [s, permDecompSet, hne.le_iff_lt]
    rw [hfilt, finRange_filter_eq_sort, ← Finset.listMap_orderEmbOfFin_finRange s hs_card,
      List.ofFn_eq_map, List.map_map, List.map_map]
    refine List.map_congr_left fun a _ ↦ (permDecompLeft_apply i σ a).symm
  have hR_map :
      ((List.ofFn σ).eraseIdx i').filter (fun x ↦ decide (¬ x ≤ (List.ofFn σ)[i'])) =
        (List.ofFn (permDecompRight i σ)).map (fun b ↦ (gtOrderIsoFin (σ i) b).1) := by
    rw [hp, hrest, list_ofFn_filter_eq_map]
    have hfilt : (List.finRange m).filter (fun j ↦ decide (¬ σ (i.succAbove j) ≤ σ i)) =
        (List.finRange m).filter (fun j ↦ decide (j ∈ sᶜ)) := by
      refine List.filter_congr fun j _ ↦ ?_
      have hne : σ (i.succAbove j) ≠ σ i := fun h ↦ Fin.succAbove_ne i j (σ.injective h)
      simp [s, permDecompSet, hne.symm.le_iff_lt]
    rw [hfilt, finRange_filter_eq_sort, ← Finset.listMap_orderEmbOfFin_finRange sᶜ hsc_card,
      List.ofFn_eq_map, List.map_map, List.map_map]
    refine List.map_congr_left fun a _ ↦ (permDecompRight_apply i σ a).symm
  change m + quicksortComparisonsWith pivot
      (((List.ofFn σ).eraseIdx i').filter (fun x ↦ decide (x ≤ (List.ofFn σ)[i']))) +
      quicksortComparisonsWith pivot
      (((List.ofFn σ).eraseIdx i').filter (fun x ↦ decide (¬ x ≤ (List.ofFn σ)[i']))) =
      m + quicksortComparisonsWith pivot (List.ofFn (permDecompLeft i σ)) +
        quicksortComparisonsWith pivot (List.ofFn (permDecompRight i σ))
  rw [hL_map, hR_map,
    quicksortComparisonsWith_map_of_strictMono pivot (ltOrderIsoFin_strictMono (σ i)),
    quicksortComparisonsWith_map_of_strictMono pivot (gtOrderIsoFin_strictMono (σ i))]

private lemma card_finset_card_eq {m r : ℕ} :
    Fintype.card { s : Finset (Fin m) // s.card = r } = Nat.choose m r := by
  let e : { s : Finset (Fin m) // s.card = r } ≃
      (Finset.univ.powersetCard r : Finset (Finset (Fin m))) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma totalComparisonsWith_succ (pivot : PivotStrategy) (m : ℕ) :
    totalComparisonsWith pivot (m + 1) =
      (m + 1).factorial * m +
        ∑ k : Fin (m + 1), Nat.choose m k.1 *
          ((m - k.1).factorial * totalComparisonsWith pivot k.1 +
            k.1.factorial * totalComparisonsWith pivot (m - k.1)) := by
  rw [totalComparisonsWith]
  calc
    ∑ σ : Equiv.Perm (Fin (m + 1)), quicksortComparisonsWith pivot (List.ofFn σ)
        = ∑ σ : Equiv.Perm (Fin (m + 1)),
            (m + quicksortComparisonsWith pivot (List.ofFn (permDecomp (pivot m) σ).2.2.1) +
              quicksortComparisonsWith pivot (List.ofFn (permDecomp (pivot m) σ).2.2.2)) :=
          Finset.sum_congr rfl fun σ _ ↦ quicksortComparisonsWith_permDecomp pivot σ
    _ = ∑ z : (Σ k : Fin (m + 1), Σ _s : { s : Finset (Fin m) // s.card = k.1 },
            Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1))),
          (m + quicksortComparisonsWith pivot (List.ofFn z.2.2.1) +
            quicksortComparisonsWith pivot (List.ofFn z.2.2.2)) :=
          Fintype.sum_equiv (permDecomp (pivot m)) _ _ fun _ ↦ rfl
    _ = ∑ k : Fin (m + 1), ∑ _s : { s : Finset (Fin m) // s.card = k.1 },
          ∑ τ : Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1)),
            (m + quicksortComparisonsWith pivot (List.ofFn τ.1) +
              quicksortComparisonsWith pivot (List.ofFn τ.2)) := by simp only [Fintype.sum_sigma]
    _ = ∑ k : Fin (m + 1), Nat.choose m k.1 *
          (k.1.factorial * (m - k.1).factorial * m +
            ((m - k.1).factorial * totalComparisonsWith pivot k.1 +
              k.1.factorial * totalComparisonsWith pivot (m - k.1))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinner :
              ∑ τ : Equiv.Perm (Fin k.1) × Equiv.Perm (Fin (m - k.1)),
                  (m + quicksortComparisonsWith pivot (List.ofFn τ.1) +
                    quicksortComparisonsWith pivot (List.ofFn τ.2)) =
                k.1.factorial * (m - k.1).factorial * m +
                  ((m - k.1).factorial * totalComparisonsWith pivot k.1 +
                    k.1.factorial * totalComparisonsWith pivot (m - k.1)) := by
            rw [Fintype.sum_prod_type]
            have hL :
                (∑ x : Equiv.Perm (Fin k.1), ∑ _y : Equiv.Perm (Fin (m - k.1)),
                  (m + quicksortComparisonsWith pivot (List.ofFn x))) =
                k.1.factorial * (m - k.1).factorial * m +
                  (m - k.1).factorial * totalComparisonsWith pivot k.1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, totalComparisonsWith]
              ring
            have hR :
                (∑ _x : Equiv.Perm (Fin k.1), ∑ y : Equiv.Perm (Fin (m - k.1)),
                  quicksortComparisonsWith pivot (List.ofFn y)) =
                k.1.factorial * totalComparisonsWith pivot (m - k.1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                smul_eq_mul, totalComparisonsWith]
            have hsplit :
                (∑ x : Equiv.Perm (Fin k.1), ∑ y : Equiv.Perm (Fin (m - k.1)),
                  (m + quicksortComparisonsWith pivot (List.ofFn x) +
                    quicksortComparisonsWith pivot (List.ofFn y))) =
                (∑ x : Equiv.Perm (Fin k.1), ∑ _y : Equiv.Perm (Fin (m - k.1)),
                  (m + quicksortComparisonsWith pivot (List.ofFn x))) +
                (∑ _x : Equiv.Perm (Fin k.1), ∑ y : Equiv.Perm (Fin (m - k.1)),
                  quicksortComparisonsWith pivot (List.ofFn y)) := by
              simp [Finset.sum_add_distrib]
            rw [hsplit, hL, hR]; ring
          simp only [hinner, Finset.sum_const, Finset.card_univ, card_finset_card_eq, smul_eq_mul]
    _ = (m + 1).factorial * m +
          ∑ k : Fin (m + 1), Nat.choose m k.1 *
            ((m - k.1).factorial * totalComparisonsWith pivot k.1 +
              k.1.factorial * totalComparisonsWith pivot (m - k.1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          have hchoose : ∀ k : Fin (m + 1),
              Nat.choose m k.1 * (k.1.factorial * (m - k.1).factorial * m) = m.factorial * m := by
            intro k
            calc Nat.choose m k.1 * (k.1.factorial * (m - k.1).factorial * m)
                  = (Nat.choose m k.1 * k.1.factorial * (m - k.1).factorial) * m := by ring
              _ = m.factorial * m := by
                rw [Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp k.2)]
          simp_rw [hchoose, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Nat.factorial_succ]; ring

/-- Expected comparison recurrence for any position-based pivot selection strategy when `1 ≤ n`. -/
theorem expectedComparisonsWith_rec (pivot : PivotStrategy) {n : ℕ} (hn : 1 ≤ n) :
    expectedComparisonsWith pivot n =
      ((n : ℚ) - 1) + ((n : ℚ))⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (expectedComparisonsWith pivot (k - 1) + expectedComparisonsWith pivot (n - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [expectedComparisonsWith, totalComparisonsWith_succ]
  push_cast
  have hfac_ne : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum_eq :
      (∑ k : Fin (m + 1),
          ((Nat.choose m k.1 : ℚ) *
            ((m - k.1).factorial * totalComparisonsWith pivot k.1 +
              k.1.factorial * totalComparisonsWith pivot (m - k.1)))) /
        ((m + 1).factorial : ℚ) =
      ((m + 1 : ℚ))⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
        (expectedComparisonsWith pivot (k - 1) + expectedComparisonsWith pivot (m + 1 - k)) := by
    rw [Finset.sum_div]
    have hIco :
        (∑ k ∈ Finset.Icc 1 (m + 1),
          (expectedComparisonsWith pivot (k - 1) + expectedComparisonsWith pivot (m + 1 - k))) =
        ∑ k : Fin (m + 1),
          (expectedComparisonsWith pivot k.1 + expectedComparisonsWith pivot (m - k.1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc,
        Fin.sum_univ_eq_sum_range (fun k ↦
          expectedComparisonsWith pivot k + expectedComparisonsWith pivot (m - k)) (m + 1),
        Finset.range_eq_Ico,
        ← Finset.sum_Ico_add' (fun k ↦
          expectedComparisonsWith pivot (k - 1) + expectedComparisonsWith pivot (m + 1 - k))
          0 (m + 1) 1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [show m + 1 - (k + 1) = m - k by omega]
    rw [hIco, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
    have hch : (Nat.choose m k.1 : ℚ) * (k.1.factorial : ℚ) * ((m - k.1).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hk_ne : (k.1.factorial : ℚ) ≠ 0 := by positivity
    have hmk_ne : ((m - k.1).factorial : ℚ) ≠ 0 := by positivity
    have hm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hch_ne : (Nat.choose m k.1 : ℚ) ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_mul] at hch; exact hm_ne hch.symm
    have hfac_succ : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [expectedComparisonsWith, expectedComparisonsWith, hfac_succ, ← hch]
    field_simp
  rw [add_div, mul_div_cancel_left₀ _ hfac_ne, hsum_eq]; ring

/-- Expected comparison recurrence for rightmost-pivot `quicksortExpectedComparisons` when
`1 ≤ n`. -/
theorem quicksortExpectedComparisons_rec {n : ℕ} (hn : 1 ≤ n) :
    quicksortExpectedComparisons n =
      ((n : ℚ) - 1) + ((n : ℚ))⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (quicksortExpectedComparisons (k - 1) + quicksortExpectedComparisons (n - k)) :=
  expectedComparisonsWith_rec rightmostPivot hn

/-- Expected comparisons are independent of the pivot selection strategy. -/
theorem expectedComparisonsWith_eq_quicksortExpectedComparisons (pivot : PivotStrategy) (n : ℕ) :
    expectedComparisonsWith pivot n = quicksortExpectedComparisons n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [expectedComparisonsWith_rec pivot hn, quicksortExpectedComparisons_rec hn]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      rw [ih (k - 1) (by omega), ih (m + 1 - k) (by omega)]

/-- Total comparisons over all permutations are independent of the pivot selection strategy. -/
theorem totalComparisonsWith_eq_quicksortTotalComparisons (pivot : PivotStrategy) (n : ℕ) :
    totalComparisonsWith pivot n = quicksortTotalComparisons n := by
  have h := expectedComparisonsWith_eq_quicksortExpectedComparisons pivot n
  rw [expectedComparisonsWith, quicksortExpectedComparisons, expectedComparisonsWith] at h
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj₀ hfac).mp h

/-- Telescoping first-order recurrence: $n Q_n = (n + 1) Q_{n - 1} + 2(n - 1)$ for $n \ge 1$. -/
theorem mul_quicksortExpectedComparisons_rec {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * quicksortExpectedComparisons n =
      ((n : ℚ) + 1) * quicksortExpectedComparisons (n - 1) + 2 * ((n : ℚ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m _ =>
    have hrec1 := quicksortExpectedComparisons_rec (n := m + 2) (by omega)
    have hrec0 := quicksortExpectedComparisons_rec (n := m + 1) (by omega)
    have hsum_symm : ∀ N : ℕ,
        ∑ k ∈ Finset.Icc 1 N,
          (quicksortExpectedComparisons (k - 1) + quicksortExpectedComparisons (N - k)) =
        2 * ∑ k ∈ Finset.range N, quicksortExpectedComparisons k := by
      intro N; rw [Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.Icc 1 N, quicksortExpectedComparisons (k - 1) =
          ∑ k ∈ Finset.range N, quicksortExpectedComparisons k := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico,
          ← Finset.sum_Ico_add' (fun k ↦ quicksortExpectedComparisons (k - 1)) 0 N 1]; simp
      have h2 : ∑ k ∈ Finset.Icc 1 N, quicksortExpectedComparisons (N - k) =
          ∑ k ∈ Finset.range N, quicksortExpectedComparisons k := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_reflect quicksortExpectedComparisons
          1 (le_refl (N + 1)), Nat.sub_self, Nat.add_sub_cancel, ← Nat.Ico_zero_eq_range]
      rw [h1, h2, two_mul]
    rw [hsum_symm (m + 2)] at hrec1; rw [hsum_symm (m + 1)] at hrec0
    have hsplit : ∑ k ∈ Finset.range (m + 2), quicksortExpectedComparisons k =
        (∑ k ∈ Finset.range (m + 1), quicksortExpectedComparisons k) +
          quicksortExpectedComparisons (m + 1) := Finset.sum_range_succ _ _
    have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm2_ne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 : ((m + 2 : ℕ) : ℚ) * quicksortExpectedComparisons (m + 2) =
        ((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) - 1) +
          2 * ∑ k ∈ Finset.range (m + 2), quicksortExpectedComparisons k := by
      rw [hrec1]; field_simp
    have h0 : ((m + 1 : ℕ) : ℚ) * quicksortExpectedComparisons (m + 1) =
        ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1) +
          2 * ∑ k ∈ Finset.range (m + 1), quicksortExpectedComparisons k := by
      rw [hrec0]; field_simp
    rw [hsplit] at h1; push_cast at h1 h0 ⊢; linarith

/-- Closed-form harmonic formula $Q_n = 2(n + 1) H_n - 4n$ for expected Quicksort comparisons. -/
theorem quicksortExpectedComparisons_eq_harmonic (n : ℕ) :
    quicksortExpectedComparisons n = 2 * ((n : ℚ) + 1) * harmonic n - 4 * (n : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrec := mul_quicksortExpectedComparisons_rec (n := m + 1) (by omega)
    rw [Nat.add_sub_cancel, ih] at hrec
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm1
    rw [hrec, harmonic_succ]; push_cast; field_simp; ring

/-- Explicit linearithmic upper bound: there exist `k : ℕ` and `C > 0` such that
$Q_n \le C \, n \log n$ for all $n \ge k$. -/
theorem quicksortExpectedComparisons_bigO_footnote :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, k ≤ n → (quicksortExpectedComparisons n : ℝ) ≤ C * ((n : ℝ) * Real.log n) := by
  refine ⟨3, 4, by norm_num, fun n hn ↦ ?_⟩
  have hQ : (quicksortExpectedComparisons n : ℝ) =
      2 * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
    exact_mod_cast quicksortExpectedComparisons_eq_harmonic n
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_one : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn_pos]
    exact le_trans Real.exp_one_lt_three.le (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_le : Real.log n ≤ (n : ℝ) * Real.log n := le_mul_of_one_le_left hlog_pos.le hn1
  have h1 : (quicksortExpectedComparisons n : ℝ) ≤
      2 * ((n : ℝ) + 1) * (1 + Real.log n) - 4 * (n : ℝ) := by rw [hQ]; gcongr
  linarith

/-- Asymptotic linearithmic bound $Q_n = O(n \log n)$ as $n \to \infty$. -/
theorem quicksortExpectedComparisons_isBigO_mul_log :
    (fun n : ℕ ↦ (quicksortExpectedComparisons n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  obtain ⟨k, C, _, hC⟩ := quicksortExpectedComparisons_bigO_footnote
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
  have hQ_nonneg : 0 ≤ (quicksortExpectedComparisons n : ℝ) := by
    rw [quicksortExpectedComparisons, expectedComparisonsWith]; positivity
  have hlog_nonneg : 0 ≤ (n : ℝ) * Real.log n := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact mul_nonneg (Nat.cast_nonneg n)
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))
  rw [Real.norm_of_nonneg hQ_nonneg, Real.norm_of_nonneg hlog_nonneg]; exact hC n hn

/-- Expected comparisons for $n = 3$: $Q_3 = 8/3$. -/
theorem quicksortExpectedComparisons_three : quicksortExpectedComparisons 3 = 8 / 3 := by
  rw [quicksortExpectedComparisons_eq_harmonic]; norm_num [harmonic, Finset.sum_range_succ]

/-- The sequence $Q_n$ is not integer-valued. -/
theorem not_forall_exists_int_quicksortExpectedComparisons :
    ¬ ∀ n : ℕ, ∃ z : ℤ, quicksortExpectedComparisons n = z := by
  intro h; obtain ⟨z, hz⟩ := h 3; rw [quicksortExpectedComparisons_three] at hz
  have h3 : (8 : ℚ) = 3 * (z : ℚ) := by linarith
  have h3z : (8 : ℤ) = 3 * z := by exact_mod_cast h3
  omega

/-- Relation between total and expected Quicksort comparisons: $A_n = n! \, Q_n$ in $\mathbb{Q}$. -/
theorem quicksortTotalComparisons_cast_eq_mul_expected (n : ℕ) :
    (quicksortTotalComparisons n : ℚ) = (n.factorial : ℚ) * quicksortExpectedComparisons n := by
  rw [quicksortExpectedComparisons, expectedComparisonsWith, quicksortTotalComparisons]
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Harmonic closed form $A_n = n! \left[2(n + 1) H_n - 4n\right]$ for total Quicksort
comparisons. -/
theorem quicksortTotalComparisons_cast_eq_harmonic (n : ℕ) :
    (quicksortTotalComparisons n : ℚ) =
      (n.factorial : ℚ) * (2 * ((n : ℚ) + 1) * harmonic n - 4 * (n : ℚ)) := by
  rw [quicksortTotalComparisons_cast_eq_mul_expected, quicksortExpectedComparisons_eq_harmonic]

/-- OEIS A288964 small value: $A_2 = 2$. -/
theorem quicksortTotalComparisons_two : quicksortTotalComparisons 2 = 2 := by
  have hq : (quicksortTotalComparisons 2 : ℚ) = 2 := by
    rw [quicksortTotalComparisons_cast_eq_harmonic]; norm_num [harmonic, Finset.sum_range_succ]
  exact_mod_cast hq

/-- OEIS A288964 small value: $A_3 = 16$. -/
theorem quicksortTotalComparisons_three : quicksortTotalComparisons 3 = 16 := by
  have hq : (quicksortTotalComparisons 3 : ℚ) = 16 := by
    rw [quicksortTotalComparisons_cast_eq_harmonic]; norm_num [harmonic, Finset.sum_range_succ]
  exact_mod_cast hq

/-- OEIS A288964 small value: $A_4 = 116$. -/
theorem quicksortTotalComparisons_four : quicksortTotalComparisons 4 = 116 := by
  have hq : (quicksortTotalComparisons 4 : ℚ) = 116 := by
    rw [quicksortTotalComparisons_cast_eq_harmonic]; norm_num [harmonic, Finset.sum_range_succ]
  exact_mod_cast hq

/-- First-order recurrence for total comparisons:
$A_n = (n + 1) A_{n - 1} + 2(n - 1)(n - 1)!$ for $n \ge 1$. -/
theorem quicksortTotalComparisons_firstOrder_rec {n : ℕ} (hn : 1 ≤ n) :
    quicksortTotalComparisons n =
      (n + 1) * quicksortTotalComparisons (n - 1) + 2 * (n - 1) * (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq : ((quicksortTotalComparisons (m + 1) : ℕ) : ℚ) =
      ((m + 2) * quicksortTotalComparisons m + 2 * m * m.factorial : ℕ) := by
    have hmul := mul_quicksortExpectedComparisons_rec (n := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hmul
    have hQ1 := quicksortTotalComparisons_cast_eq_mul_expected (m + 1)
    have hQ0 := quicksortTotalComparisons_cast_eq_mul_expected m
    rw [hQ1, Nat.factorial_succ]; push_cast at hmul hQ0 ⊢
    calc
      ((m : ℚ) + 1) * (m.factorial : ℚ) * quicksortExpectedComparisons (m + 1)
          = (m.factorial : ℚ) * (((m : ℚ) + 1) * quicksortExpectedComparisons (m + 1)) := by ring
      _ = (m.factorial : ℚ) * (((m : ℚ) + 2) * quicksortExpectedComparisons m + 2 * (m : ℚ)) := by
        rw [hmul]; ring
      _ = ((m : ℚ) + 2) * ((m.factorial : ℚ) * quicksortExpectedComparisons m) +
            2 * (m : ℚ) * (m.factorial : ℚ) := by ring
      _ = ((m : ℚ) + 2) * (quicksortTotalComparisons m : ℚ) +
            2 * (m : ℚ) * (m.factorial : ℚ) := by rw [← hQ0]
  exact_mod_cast hq

/-- Predicate asserting that `f : ℕ → ℤ` satisfies the second-order recurrence $f_0 = f_1 = 0$ and
$f_n = 2 n f_{n-1} - n(n-1) f_{n-2} + 2(n-1)!$ for $n \ge 2$. -/
@[expose] def SatisfiesMainRecurrence (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧
    ∀ n : ℕ, 2 ≤ n →
      f n = 2 * (n : ℤ) * f (n - 1) - (n : ℤ) * ((n : ℤ) - 1) * f (n - 2) +
        2 * ((n - 1).factorial : ℤ)

/-- Definition lemma for `SatisfiesMainRecurrence`. -/
theorem satisfiesMainRecurrence_def (f : ℕ → ℤ) :
    SatisfiesMainRecurrence f ↔
      f 0 = 0 ∧ f 1 = 0 ∧
        ∀ n : ℕ, 2 ≤ n →
          f n = 2 * (n : ℤ) * f (n - 1) - (n : ℤ) * ((n : ℤ) - 1) * f (n - 2) +
            2 * ((n - 1).factorial : ℤ) := Iff.rfl

/-- Uniqueness of solutions to the second-order recurrence `SatisfiesMainRecurrence`. -/
theorem satisfiesMainRecurrence_unique {f g : ℕ → ℤ}
    (hf : SatisfiesMainRecurrence f) (hg : SatisfiesMainRecurrence g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact hf.1.trans hg.1.symm
    · exact hf.2.1.trans hg.2.1.symm
    · have hk2 : 2 ≤ k + 2 := by omega
      rw [hf.2.2 (k + 2) hk2, hg.2.2 (k + 2) hk2,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        ih (k + 1) (by omega), ih k (by omega)]

/-- Total Quicksort comparisons satisfy the second-order recurrence `SatisfiesMainRecurrence`. -/
theorem satisfiesMainRecurrence_quicksortTotalComparisons :
    SatisfiesMainRecurrence (fun n ↦ (quicksortTotalComparisons n : ℤ)) := by
  refine ⟨by simp, by simp, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := quicksortTotalComparisons_firstOrder_rec (n := m + 2) (by omega)
  have h0 := quicksortTotalComparisons_firstOrder_rec (n := m + 1) (by omega)
  have h1z : (quicksortTotalComparisons (m + 2) : ℤ) =
      ((m + 3 : ℤ)) * (quicksortTotalComparisons (m + 1) : ℤ) +
        2 * ((m + 1 : ℤ)) * ((m + 1).factorial : ℤ) := by
    rw [show m + 2 - 1 = m + 1 by omega] at h1; exact_mod_cast h1
  have h0z : (quicksortTotalComparisons (m + 1) : ℤ) =
      ((m + 2 : ℤ)) * (quicksortTotalComparisons m : ℤ) +
        2 * (m : ℤ) * (m.factorial : ℤ) := by
    rw [show m + 1 - 1 = m by omega] at h0; exact_mod_cast h0
  have hfac : ((m + 1).factorial : ℤ) = ((m + 1 : ℤ)) * (m.factorial : ℤ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hs1 : m + 2 - 1 = m + 1 := by omega
  have hs2 : m + 2 - 2 = m := by omega
  change (quicksortTotalComparisons (m + 2) : ℤ) =
      2 * ((m + 2 : ℕ) : ℤ) * (quicksortTotalComparisons (m + 2 - 1) : ℤ) -
        ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1) *
          (quicksortTotalComparisons (m + 2 - 2) : ℤ) +
        2 * ((m + 2 - 1).factorial : ℤ)
  rw [hs1, hs2]; push_cast
  calc (quicksortTotalComparisons (m + 2) : ℤ)
        = (m + 3) * (quicksortTotalComparisons (m + 1) : ℤ) +
            2 * (m + 1) * ((m + 1).factorial : ℤ) := h1z
    _ = 2 * (m + 2) * (quicksortTotalComparisons (m + 1) : ℤ) -
          (m + 1) * (quicksortTotalComparisons (m + 1) : ℤ) +
          2 * (m + 1) * ((m + 1).factorial : ℤ) := by ring
    _ = 2 * (m + 2) * (quicksortTotalComparisons (m + 1) : ℤ) -
          (m + 1) * ((m + 2) * (quicksortTotalComparisons m : ℤ) +
            2 * m * (m.factorial : ℤ)) +
          2 * (m + 1) * ((m + 1).factorial : ℤ) := by rw [h0z]
    _ = 2 * ((m : ℤ) + 2) * (quicksortTotalComparisons (m + 1) : ℤ) -
          ((m : ℤ) + 2) * (((m : ℤ) + 2) - 1) * (quicksortTotalComparisons m : ℤ) +
          2 * ((m + 1).factorial : ℤ) := by rw [hfac]; ring

/-- Natural-number rearrangement of the second-order recurrence for total Quicksort comparisons
when $2 \le n$. -/
theorem quicksortTotalComparisons_secondOrder_nat {n : ℕ} (hn : 2 ≤ n) :
    quicksortTotalComparisons n + n * (n - 1) * quicksortTotalComparisons (n - 2) =
      2 * n * quicksortTotalComparisons (n - 1) + 2 * (n - 1).factorial := by
  have hz := satisfiesMainRecurrence_quicksortTotalComparisons.2.2 n hn
  zify [hn, (by omega : 1 ≤ n)]; linarith

end Papers.arxiv_2306_13065
