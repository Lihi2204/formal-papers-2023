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

public import Papers.arxiv_2303_04113.MainFormula
public import Papers.arxiv_2303_04113.Panhandle
public import Papers.arxiv_2303_04113.PanhandleInjections

import Mathlib.Algebra.Polynomial.Roots

/-!
# Ehrhart Positivity for Panhandle Matroids of Rank `n - 2`

This module proves Theorem 4.3 of Daniel McGinnis,
*Ehrhart positivity for a certain class of panhandle matroids* (`arXiv:2303.04113`), establishes
Ehrhart positivity (`Matroid.IsEhrhartPositive`) for every panhandle matroid
`\mathrm{Pan}_{k, n - 2, n}` with `2 ≤ n` and `1 ≤ k ≤ n - 1`, and constructs the explicit
counterexample at `n = 4, k = 3, m = 2` documenting the `k = n - 1, m = 2` boundary case in
Theorem 4.3.

## Main declarations

- `Papers.arxiv_2303_04113.LatticePolytope.panhandleMultiHypersimplexEhrPoly_three_four_eq`,
  `Papers.arxiv_2303_04113.LatticePolytope.factorial_mul_coeff_panhandle_three_four_two_eq_zero`:
  exact Ehrhart polynomial `X + 1` and vanishing `t^2` coefficient at `n = 4, k = 3`.
- `Papers.arxiv_2303_04113.Combinatorics.card_panhandleS3_add_S4_lt_S1_add_S2`,
  `Papers.arxiv_2303_04113.Combinatorics.card_panhandleS4_le_S1_add_S2`:
  strict inequality `#S₃ + #S₄ < #S₁ + #S₂` via disjoint injections `f₁ : S₃ → S₁ ∪ S₂` and
  `f₂ : S₄ → S₁ ∪ S₂` and an explicit unhit witness in `(S₁ ∪ S₂) \ (Im(f₁) ∪ Im(f₂))`, plus
  Remark 4.4's `#S₄ ≤ #S₁ + #S₂` inequality for arbitrary initial weights `cInit`.
- `Papers.arxiv_2303_04113.LatticePolytope.pos_factorial_mul_coeff_panhandle_one`,
  `Papers.arxiv_2303_04113.LatticePolytope.pos_factorial_mul_coeff_of_isEhrhartPoly_panhandle`:
  positivity of the `t^m` coefficient of `(n - 1)! * ehr(Δ_{k, (1^(n-2), 2), 1}, t)`.
- `Papers.arxiv_2303_04113.Matroid.isEhrhartPositive_panhandleMatroid_sub_two`:
  Ehrhart positivity of `\mathrm{Pan}_{k, n - 2, n}` for all `2 ≤ n` and `1 ≤ k ≤ n - 1`.

## Source correspondence

In `main.tex` (Section 4, lines 500–571):

- Theorem 4.3 (`\label{thm:positivity}`, lines 502–567):
  `Combinatorics.card_panhandleS3_add_S4_lt_S1_add_S2`,
  `LatticePolytope.pos_factorial_mul_coeff_panhandle_one`,
  `LatticePolytope.pos_factorial_mul_coeff_of_isEhrhartPoly_panhandle`,
  `Matroid.isEhrhartPositive_panhandleMatroid_sub_two`.
- Remark 4.4 (`lines 569–571`): `Combinatorics.card_panhandleS4_le_S1_add_S2`.

## Formalization Notes

- In `arXiv:2303.04113`, Theorem 4.3 (`\label{thm:positivity}`, lines 503 and 508) states
  `0 ≤ m ≤ 2 if k = n - 1` based on identifying `\Delta_{n-1, (1^{(n-2)}, 2), \mathbf{1}}` with a
  2-dimensional simplex; in fact it has affine dimension `1` and Ehrhart polynomial `t + 1`, so
  the `t^2` coefficient vanishes (`factorial_mul_coeff_panhandle_three_four_two_eq_zero`), while
  coefficients for `0 ≤ m ≤ 1` are strictly positive.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset Polynomial _root_.LatticePolytope _root_.Matroid
open scoped Pointwise

namespace Combinatorics

section StrictInequality

/-- Strict cardinality inequality `#S₃ + #S₄ < #S₁ + #S₂` for `2 ≤ m < n - 1` and `1 ≤ k ≤ n - 2`
(`cInit = fun _ ↦ 1`): the disjoint injections `panhandleInj1` and `panhandleInj2` embed `S₃ ⊔ S₄`
into `S₁ ∪ S₂`, missing the explicit witness constructed in `exists_unhit_panhandleS1`. -/
theorem card_panhandleS3_add_S4_lt_S1_add_S2 {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k)
    (hkn2 : k ≤ n - 2) (hm2 : 2 ≤ m) (hm : m < n - 1) :
    #(panhandleS3 k hn (fun _ ↦ 1) m) + #(panhandleS4 k hn (fun _ ↦ 1) m) <
      #(panhandleS1 k hn (fun _ ↦ 1) m) + #(panhandleS2 k hn (fun _ ↦ 1) m) := by
  let S₁ := panhandleS1 k hn (fun _ ↦ 1) m
  let S₂ := panhandleS2 k hn (fun _ ↦ 1) m
  let S₃ := panhandleS3 k hn (fun _ ↦ 1) m
  let S₄ := panhandleS4 k hn (fun _ ↦ 1) m
  have hdj12 : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [S₁, panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)),
      Finset.mem_filter] at hx1
    simp only [S₂, panhandleS2_def, Finset.mem_filter] at hx2
    exact hx2.2.2.2.1 (hx1.2 _ (permCycleOfElem_mem_permCycles x.perm (elemPrev n hn)))
  let I₁ := S₃.image (panhandleInj1 (k := k) (n := n) (m := m) hn hm2)
  let I₂ := S₄.image (panhandleInj2 (k := k) (n := n) (m := m) hn (fun _ ↦ 1) hm2)
  have hdjI : Disjoint I₁ I₂ := by
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hy2
    exact panhandleInj1_ne_panhandleInj2 hn (fun _ ↦ 1) hm2 hx₁ hx₂ heq.symm
  have hsubI : I₁ ∪ I₂ ⊆ S₁ ∪ S₂ := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
      exact panhandleInj1_mem_union hn hm2 hx₁
    · obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy2
      exact panhandleInj2_mem_union hn (fun _ ↦ 1) hm2 hx₂
  obtain ⟨w, hwS₁, hwsame⟩ := exists_unhit_panhandleS1 hn hk0 hkn2 hm2 hm
  have hw_not_I₁ : w ∉ I₁ := by
    intro hw
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hw
    have hx₁_mem : x₁ ∈ panhandleS3 k hn (fun _ ↦ 1) m := hx₁
    rw [panhandleInj1_def, dite_eq_left hx₁_mem, splitCycleCOWP_perm] at hwsame
    simp only [panhandleS3_def, Finset.mem_filter] at hx₁_mem
    obtain ⟨_, _, hne_pl, _, hlt_Cl⟩ := hx₁_mem
    have hp_not_Cl : elemPrev n hn ∉ permCycleOfElem x₁.perm (elemLast n hn) := fun hpCl ↦
      hne_pl (eq_permCycleOfElem_of_mem
        (permCycleOfElem_mem_permCycles x₁.perm (elemLast n hn)) hpCl).symm
    have hsum_Cl : ∑ j ∈ permCycleOfElem x₁.perm (elemLast n hn), cInitOnFin (fun _ ↦ 1) j =
        #(permCycleOfElem x₁.perm (elemLast n hn)) - 1 := by
      have hcap := panhandleCycleCap_one hn (permCycleOfElem x₁.perm (elemLast n hn))
      rw [panhandleCycleCap_def, ite_eq_left (Or.inr (self_mem_permCycleOfElem x₁.perm _)),
        ite_eq_right (fun h ↦ hp_not_Cl h.1)] at hcap
      omega
    have ha_mem : (x₁.perm ^
        (x₁.weight (permCycleOfElem x₁.perm (elemLast n hn)) + 1)) (elemLast n hn) ∈
        permCycleOfElem x₁.perm (elemLast n hn) :=
      (mem_permCycleOfElem_iff x₁.perm).mpr ⟨_, by rw [zpow_natCast]⟩
    have ha_ne : (x₁.perm ^
        (x₁.weight (permCycleOfElem x₁.perm (elemLast n hn)) + 1)) (elemLast n hn) ≠
        elemLast n hn := by
      intro heq
      have hdvd := (pow_apply_eq_self_iff_card_dvd x₁.perm _ _).mp heq
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      omega
    have hp_fix :
        permCycleOfElem (splitCyclePerm x₁.perm _ (elemLast n hn)) (elemPrev n hn) =
          permCycleOfElem x₁.perm (elemPrev n hn) :=
      permCycleOfElem_splitCyclePerm_of_not_mem ha_mem hp_not_Cl
    rw [hp_fix] at hwsame
    have hb_in : elemLast n hn ∈ permCycleOfElem x₁.perm (elemPrev n hn) := by
      rw [hwsame]; exact self_mem_permCycleOfElem _ _
    exact hp_not_Cl (eq_permCycleOfElem_of_mem
      (permCycleOfElem_mem_permCycles x₁.perm (elemPrev n hn)) hb_in ▸
      self_mem_permCycleOfElem x₁.perm (elemPrev n hn))
  have hw_not_I₂ : w ∉ I₂ := by
    intro hw
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hw
    have hx₂_mem : x₂ ∈ panhandleS4 k hn (fun _ ↦ 1) m := hx₂
    rw [panhandleInj2_def, dite_eq_left hx₂_mem, splitCycleCOWP_perm] at hwsame
    have hp_mem : elemPrev n hn ∈ permCycleOfElem x₂.perm (elemLast n hn) := by
      simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter] at hx₂_mem
      rw [← hx₂_mem.2.1]; exact self_mem_permCycleOfElem x₂.perm _
    obtain ⟨hdj, _⟩ := permCycleOfElem_splitCyclePerm_union hp_mem (elemPrev_ne_elemLast hn)
    have hmem_both :
        elemPrev n hn ∈
          permCycleOfElem (splitCyclePerm x₂.perm (elemPrev n hn) (elemLast n hn))
            (elemLast n hn) := by
      rw [← hwsame]; exact self_mem_permCycleOfElem _ (elemPrev n hn)
    exact Finset.disjoint_left.mp hdj
      (self_mem_permCycleOfElem _ (elemPrev n hn)) hmem_both
  have hw_not_I : w ∉ I₁ ∪ I₂ := by
    simp [hw_not_I₁, hw_not_I₂]
  have hsub_ins : insert w (I₁ ∪ I₂) ⊆ S₁ ∪ S₂ :=
    Finset.insert_subset (Finset.mem_union_left _ hwS₁) hsubI
  have hcard_le := Finset.card_le_card hsub_ins
  rw [Finset.card_insert_of_notMem hw_not_I, Finset.card_union_of_disjoint hdjI,
    Finset.card_union_of_disjoint hdj12,
    Finset.card_image_of_injOn (panhandleInj1_injOn hn hm2),
    Finset.card_image_of_injOn (panhandleInj2_injOn hn (fun _ ↦ 1) hm2)] at hcard_le
  exact hcard_le

/-- Strict cardinality inequality `#S₃ + #S₄ < #S₁ + #S₂` at the top degree `m = n - 1`
(`3 ≤ n`, `1 ≤ k ≤ n - 2`, `cInit = fun _ ↦ 1`): the disjoint injections `panhandleInj1` and
`panhandleInj2` map `S₃ ⊔ S₄` into `S₁ ∪ S₂`, while every image element has `y.perm = 1` with
`y.weight {elemLast} = 0` and either `y.weight {elemPrev} ≥ 0` or `cyclePredOfElem = {elemPrev}`;
in fact, for `m = n - 1` every `y ∈ cowpOfTypeFinset n n k` has `y.perm = 1`, so any element of
`Im(f₁) ∪ Im(f₂)` comes from splitting a 2-cycle containing `elemLast`, forcing its cyclic
predecessor `cyclePredOfElem` to be the split front singleton with weight `0` and forcing the
sum of weights to be at least `1` when `y ∈ Im(f₁)` or `elemPrev ∈ cyclePredOfElem` when
`y ∈ Im(f₂)`. Taking the explicit `0`-weight identity permutation `w ∈ S₁` with `k` cycle-order
descents and `cyclePredOfElem w elemLast ≠ {elemPrev}` (namely placing `{elemLast}` directly
after `{0}`, i.e. at position `0` in the cycle order, and `{elemPrev}` before the remaining
singletons so `cyclePredOfElem w elemLast = {0}`) gives `w ∈ S₁ \ (Im(f₁) ∪ Im(f₂))`! -/
private lemma card_panhandleS3_add_S4_lt_S1_add_S2_top {k n : ℕ} (hn3 : 3 ≤ n) (hk0 : 0 < k)
    (hkn2 : k ≤ n - 2) :
    #(panhandleS3 k (by omega : 2 ≤ n) (fun _ ↦ 1) (n - 1)) +
        #(panhandleS4 k (by omega : 2 ≤ n) (fun _ ↦ 1) (n - 1)) <
      #(panhandleS1 k (by omega : 2 ≤ n) (fun _ ↦ 1) (n - 1)) +
        #(panhandleS2 k (by omega : 2 ≤ n) (fun _ ↦ 1) (n - 1)) := by
  have hn : 2 ≤ n := by omega
  have hm2 : 2 ≤ n - 1 := by omega
  have hn0 : 0 < n := by omega
  let m := n - 1
  let S₁ := panhandleS1 k hn (fun _ ↦ 1) m
  let S₂ := panhandleS2 k hn (fun _ ↦ 1) m
  let S₃ := panhandleS3 k hn (fun _ ↦ 1) m
  let S₄ := panhandleS4 k hn (fun _ ↦ 1) m
  have hdj12 : Disjoint S₁ S₂ := disjoint_panhandleS1_panhandleS2 k hn (fun _ ↦ 1) m
  let I₁ := S₃.image (panhandleInj1 (k := k) (n := n) (m := m) hn hm2)
  let I₂ := S₄.image (panhandleInj2 (k := k) (n := n) (m := m) hn (fun _ ↦ 1) hm2)
  have hdjI : Disjoint I₁ I₂ := by
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hy2
    exact panhandleInj1_ne_panhandleInj2 hn (fun _ ↦ 1) hm2 hx₁ hx₂ heq.symm
  have hsubI : I₁ ∪ I₂ ⊆ S₁ ∪ S₂ := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
      exact panhandleInj1_mem_union hn hm2 hx₁
    · obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy2
      exact panhandleInj2_mem_union hn (fun _ ↦ 1) hm2 hx₂
  -- Construct an explicit `0`-weight identity permutation `w ∈ S₁` with `k` descents and
  -- `w.orderedCycle (n - 2) = {b}` (directly before `{0}` at index `n - 1`). Any preimage under
  -- either `splitCycleCOWP` map splits `Cl = {a, b}` at index `n - 3`, keeping `δ = 0` and
  -- forcing `totalWeight ≥ 1`.
  let p := elemPrev n hn
  let b := elemLast n hn
  let σ : Equiv.Perm (Fin n) := 1
  have hcyc_one : ∀ z : Fin n, permCycleOfElem σ z = {z} := fun z ↦ by
    ext y; simp [σ, mem_permCycleOfElem_iff, Equiv.Perm.sameCycle_one, eq_comm]
  let seqVal : Fin n → Fin n := fun i ↦
    if h1 : i.val < n - 2 - k then ⟨i.val + 1, by omega⟩
    else if h2 : i.val < n - 2 then ⟨n - 2 - (i.val - (n - 2 - k)), by omega⟩
    else if h3 : i.val = n - 2 then b
    else ⟨0, hn0⟩
  have hseq_inj : Function.Injective seqVal := by
    intro i₁ i₂ h
    have hv := congr_arg Fin.val h
    have := i₁.isLt; have := i₂.isLt
    dsimp [seqVal] at hv
    split_ifs at hv <;> simp only [b, elemLast_def] at hv <;> exact Fin.ext (by omega)
  let cyc : Fin n → Finset (Fin n) := fun i ↦ {seqVal i}
  have hmem : ∀ i : Fin n, cyc i ∈ permCycles σ := fun i ↦ by
    rw [mem_permCycles_iff]; exact ⟨seqVal i, hcyc_one (seqVal i)⟩
  have hinj : Function.Injective cyc := fun i₁ i₂ h ↦
    hseq_inj (Finset.singleton_injective h)
  have hcard : #(permCycles σ) = n := by
    have heq : permCycles σ = Finset.univ.image cyc := by
      ext C
      simp only [mem_permCycles_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, rfl⟩
        have hbij : Function.Bijective seqVal := Finite.injective_iff_bijective.mp hseq_inj
        obtain ⟨i, hi⟩ := hbij.2 z
        exact ⟨i, by simp [cyc, hi, hcyc_one]⟩
      · rintro ⟨i, rfl⟩; exact ⟨seqVal i, hcyc_one _⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hlast : cyc ⟨n - 1, by omega⟩ = permCycleOfElem σ ⟨0, hn0⟩ := by
    dsimp only [cyc, seqVal]
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), hcyc_one]
  let w := mkCOWPOfOrderedCycles hn0 hn0 σ cyc hmem hinj hcard hlast (fun _ ↦ 0)
  have hw_perm : w.perm = σ := rfl
  have hw_wt : w.totalWeight = 0 := by
    rw [totalWeight_mkCOWPOfOrderedCycles]; simp
  have hw_des : w.descentCount = k := by
    rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount, seqDesCount_eq_sum_range]
    let gTerm : ℕ → ℕ := fun i ↦
      if h : i + 1 < n then if seqVal ⟨i + 1, h⟩ < seqVal ⟨i, by omega⟩ then 1 else 0 else 0
    have hEqSum :
        (∑ i ∈ Finset.range (n - 1),
          if h : i + 1 < n then
            if (cyc ⟨i + 1, h⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
              (cyc ⟨i, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) then 1 else 0
          else 0) = ∑ i ∈ Finset.range (n - 1), gTerm i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [gTerm, cyc]
      simp only [Finset.min'_singleton]
    rw [hEqSum]
    have hsplit1 : n - 1 = (n - 2) + 1 := by omega
    rw [hsplit1, Finset.sum_range_succ]
    have hlast_g : gTerm (n - 2) = 1 := by
      dsimp [gTerm]; rw [dite_eq_left (by omega)]
      have h1 : seqVal ⟨n - 2 + 1, by omega⟩ = ⟨0, hn0⟩ := by
        dsimp only [seqVal]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have h2 : seqVal ⟨n - 2, by omega⟩ = b := by
        dsimp only [seqVal]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
      rw [h1, h2, ite_eq_left (by simp [Fin.lt_def, b, elemLast_def]; omega)]
    have hsplit2 : n - 2 = (n - 2 - k) + k := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hpref : ∑ i ∈ Finset.range (n - 2 - k), gTerm i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < n - 2 - k := Finset.mem_range.mp hi
      dsimp [gTerm]; rw [dite_eq_left (by omega)]
      refine ite_eq_right fun hlt ↦ ?_
      simp only [Fin.lt_def, seqVal] at hlt
      rw [dite_eq_left hi'] at hlt
      by_cases hi1 : i + 1 < n - 2 - k
      · rw [dite_eq_left hi1] at hlt; dsimp only at hlt; omega
      · rw [dite_eq_right hi1, dite_eq_left (by omega)] at hlt
        dsimp only at hlt; omega
    have hsuff : ∑ r ∈ Finset.range k, gTerm (n - 2 - k + r) = k - 1 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hdec : ∑ r ∈ Finset.range (k - 1), gTerm (n - 2 - k + r) = k - 1 := by
        have hall : ∀ r ∈ Finset.range (k - 1), gTerm (n - 2 - k + r) = 1 :=
          fun r hr ↦ by
            have hr' : r < k - 1 := Finset.mem_range.mp hr
            dsimp only [gTerm]; rw [dite_eq_left (by omega)]
            refine ite_eq_left ?_
            simp only [Fin.lt_def, seqVal]
            rw [dite_eq_right (by omega), dite_eq_left (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
            dsimp only; omega
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hbdry : gTerm (n - 2 - k + (k - 1)) = 0 := by
        dsimp only [gTerm]; rw [dite_eq_left (by omega)]
        refine ite_eq_right fun hlt ↦ ?_
        simp only [Fin.lt_def, seqVal] at hlt
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)] at hlt
        simp only [b, elemLast_def] at hlt; omega
      rw [show Finset.range k = Finset.range ((k - 1) + 1) from congr_arg Finset.range hk_eq,
        Finset.sum_range_succ, hdec, hbdry, Nat.add_zero]
    rw [hpref, hsuff, show n - 2 - k + k = n - 2 by omega, hlast_g]
    omega
  have hwS₁ : w ∈ S₁ := by
    simp only [S₁, panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter,
      mem_cowpOfTypeFinset_iff]
    refine ⟨⟨by rw [hw_perm, hcard]; omega, by omega⟩, fun C hC ↦ ?_⟩
    rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
    have hwt0 : w.weight C = 0 := by dsimp [w]; simp
    rw [hwt0]
    rw [hw_perm, mem_permCycles_iff] at hC
    obtain ⟨z, rfl⟩ := hC
    rw [hcyc_one]
    split_ifs with hboth
    · exfalso
      exact elemPrev_ne_elemLast hn
        ((Finset.mem_singleton.mp hboth.1).trans (Finset.mem_singleton.mp hboth.2).symm)
    · simp
  have hw_idx_b : (cycleIndexOfElem w b).val = n - 2 := by
    have hjb : cycleIndexOfElem w b = ⟨n - 2, by rw [hw_perm, hcard]; omega⟩ := by
      apply cycleIndexOfElem_eq_of_orderedCycle_eq
      have hoc := orderedCycle_mkCOWPOfOrderedCycles hn0 hn0 σ cyc hmem hinj hcard hlast
        (fun _ ↦ 0) ⟨n - 2, by rw [hcard]; omega⟩
      have hidx_eq : finCongr hcard ⟨n - 2, by rw [hcard]; omega⟩ = ⟨n - 2, by omega⟩ := rfl
      refine hoc.trans ?_
      rw [hidx_eq]
      dsimp only [cyc, seqVal]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left rfl, hw_perm, hcyc_one]
    exact congr_arg Fin.val hjb
  have hsplit_des_eq : ∀ (x : CycleOrderedWeightedPerm n)
      (hmx : 2 ≤ #(permCycles x.perm)) {a : Fin n}
      (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w' : Finset (Fin n) → ℕ),
      splitCycleCOWP hn0 x hmx ha hne w' = w →
      (splitCycleCOWP hn0 x hmx ha hne (fun _ ↦ 0)).descentCount = x.descentCount := by
    intro x hmx a ha hne w' hyeq
    have hcard_x : #(permCycles x.perm) = n - 1 := by
      have h1 := congr_arg (fun z : CycleOrderedWeightedPerm n ↦ #(permCycles z.perm)) hyeq
      rw [splitCycleCOWP_perm, (permCycles_splitCyclePerm ha hne).2, hw_perm, hcard] at h1
      omega
    have hperm_split : splitCyclePerm x.perm a b = 1 := by
      have h1 := congr_arg CycleOrderedWeightedPerm.perm hyeq
      rw [splitCycleCOWP_perm] at h1; exact h1
    have h0_not_Cf : ⟨0, hn0⟩ ∉ permCycleOfElem (splitCyclePerm x.perm a b) a := by
      intro h0Cf
      have hjb0 : cycleIndexOfElem (splitCycleCOWP hn0 x hmx ha hne w') b =
          ⟨0, by rw [splitCycleCOWP_perm, (permCycles_splitCyclePerm ha hne).2]; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_mem_zero _ _ _ _ _ _ h0Cf]
        simp [splitCycleCOWP_perm]
      have hval0 : (cycleIndexOfElem w b).val = 0 := by
        rw [← hyeq]; exact congr_arg Fin.val hjb0
      omega
    have hj0_val : (cycleIndexOfElem x b).val = n - 3 := by
      have hcard' : #(permCycles (splitCyclePerm x.perm a b)) = #(permCycles x.perm) + 1 :=
        (permCycles_splitCyclePerm ha hne).2
      have hj0_lt := (cycleIndexOfElem x b).isLt
      have hjb1 : cycleIndexOfElem (splitCycleCOWP hn0 x hmx ha hne w') b =
          ⟨(cycleIndexOfElem x b).val + 1, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_not_mem_zero _ _ _ _ _ _ h0_not_Cf]
        dsimp only; rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          splitCycleCOWP_perm]
      have hval : (cycleIndexOfElem w b).val = (cycleIndexOfElem x b).val + 1 := by
        rw [← hyeq]; exact congr_arg Fin.val hjb1
      omega
    have hCf_sing : permCycleOfElem (splitCyclePerm x.perm a b) a = {a} := by
      rw [hperm_split]; exact hcyc_one a
    have hCb_sing : permCycleOfElem (splitCyclePerm x.perm a b) b = {b} := by
      rw [hperm_split]; exact hcyc_one b
    have hCl_pair : permCycleOfElem x.perm b = {a, b} := by
      obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      rw [← hun, hCf_sing, hCb_sing]; ext z; simp
    have hmin_Cl : (permCycleOfElem x.perm b).min'
        (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles x.perm b)) = a := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by rw [hCl_pair]; exact Finset.mem_insert_self _ _)
      · apply Finset.le_min'; intro z hz
        rw [hCl_pair, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact le_rfl
        · simp [Fin.le_def, b, elemLast_def]; omega
    have ha_ne0 : a ≠ ⟨0, hn0⟩ := fun h0 ↦ h0_not_Cf (by rw [hCf_sing, h0]; simp)
    let M : Fin #(permCycles x.perm) → Fin n := fun j ↦
      (x.orderedCycle j).min' (nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles j))
    have hx_des : x.descentCount = seqDesCount M := by
      rw [descentCount_eq_card_orderedCycleMin, seqDesCount_def]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← x.min'_orderedCycle]
      dsimp [M]; rfl
    let y0 := splitCycleCOWP hn0 x hmx ha hne (fun _ ↦ 0)
    have hy0_card : #(permCycles y0.perm) = #(permCycles x.perm) + 1 := by
      dsimp only [y0]
      rw [splitCycleCOWP_perm, (permCycles_splitCyclePerm ha hne).2]
    have hdes_y0 : y0.descentCount = seqDesCount (insertTwoSeq M (cycleIndexOfElem x b) a b) := by
      rw [descentCount_eq_card_orderedCycleMin, seqDesCount_def]
      have hy_min : ∀ (idx : ℕ) (hk1 : idx < #(permCycles y0.perm))
          (hk2 : idx < #(permCycles x.perm) + 1),
          y0.orderedCycleMin ⟨idx, hk1⟩ =
            insertTwoSeq M (cycleIndexOfElem x b) a b ⟨idx, hk2⟩ := by
        intro idx hk1 hk2
        rw [← y0.min'_orderedCycle]
        have hoc := orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hmx ha hne (fun _ ↦ 0)
          h0_not_Cf ⟨idx, hk1⟩
        change ((splitCycleCOWP hn0 x hmx ha hne (fun _ ↦ 0)).orderedCycle ⟨idx, hk1⟩).min' _ = _
        have hmin_eq : ∀ {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty),
            A = B → A.min' hA = B.min' hB := by rintro A B hA hB rfl; rfl
        have hC_eq :
            (splitCycleCOWP hn0 x hmx ha hne (fun _ ↦ 0)).orderedCycle ⟨idx, hk1⟩ =
              if hlt : idx < (cycleIndexOfElem x b).val then x.orderedCycle ⟨idx, by
                have := (cycleIndexOfElem x b).isLt; omega⟩
              else if idx = (cycleIndexOfElem x b).val then {a}
              else if idx = (cycleIndexOfElem x b).val + 1 then {b}
              else x.orderedCycle ⟨idx - 1, by omega⟩ := by
          rw [hoc]
          dsimp only
          rw [hCf_sing, hCb_sing]
        rw [hmin_eq _ (by
          split_ifs
          · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
          · exact ⟨a, Finset.mem_singleton_self a⟩
          · exact ⟨b, Finset.mem_singleton_self b⟩
          · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)) hC_eq]
        dsimp only [insertTwoSeq_def, M]
        split_ifs with h1 h2 h3
        · rfl
        · exact Finset.min'_singleton a
        · exact Finset.min'_singleton b
        · rfl
      refine Finset.card_bij
        (fun i _ ↦ (⟨i.val, by have := i.isLt; omega⟩ : Fin (#(permCycles x.perm) + 1 - 1)))
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_)
      · have hdec := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hy_min _ _ _, ← hy_min _ _ _]
        exact hdec
      · refine ⟨⟨i.val, by have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        have hdec := (Finset.mem_filter.mp hi).2
        rw [hy_min _ _ _, hy_min _ _ _]
        exact hdec
    rw [hdes_y0, hx_des, seqDesCount_eq_sum_range, seqDesCount_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    have hM_j0 : M (cycleIndexOfElem x b) = a := by
      dsimp only [M]; simp only [orderedCycle_cycleIndexOfElem]; exact hmin_Cl
    have hM_last : M ⟨#(permCycles x.perm) - 1, by omega⟩ = ⟨0, hn0⟩ := by
      dsimp only [M]
      apply le_antisymm
      · apply Finset.min'_le
        rw [x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
        exact self_mem_permCycleOfElem x.perm _
      · exact Fin.le_def.mpr (Nat.zero_le _)
    have hlhs_split :
        (∑ i ∈ Finset.range #(permCycles x.perm),
          if h : i + 1 < #(permCycles x.perm) + 1 then
            if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i + 1, h⟩ <
               insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i, by omega⟩ then 1 else 0
          else 0) =
        (∑ i ∈ Finset.range (n - 3),
          if h : i + 1 < #(permCycles x.perm) + 1 then
            if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i + 1, h⟩ <
               insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i, by omega⟩ then 1 else 0
          else 0) +
        (if h : (n - 3) + 1 < #(permCycles x.perm) + 1 then
          if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨(n - 3) + 1, h⟩ <
             insertTwoSeq M (cycleIndexOfElem x b) a b ⟨n - 3, by omega⟩ then 1 else 0
         else 0) +
        (if h : (n - 3) + 1 + 1 < #(permCycles x.perm) + 1 then
          if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨(n - 3) + 1 + 1, h⟩ <
             insertTwoSeq M (cycleIndexOfElem x b) a b ⟨(n - 3) + 1, by omega⟩ then 1 else 0
         else 0) := by
      let fl : ℕ → ℕ := fun i ↦
        if h : i + 1 < #(permCycles x.perm) + 1 then
          if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i + 1, h⟩ <
             insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i, by omega⟩ then 1 else 0
        else 0
      change ∑ i ∈ Finset.range #(permCycles x.perm), fl i =
        (∑ i ∈ Finset.range (n - 3), fl i) + fl ((n - 3) + 1 - 1) + fl ((n - 3) + 1)
      have hsplit2 : #(permCycles x.perm) = (n - 3 + 1) + 1 := by omega
      have hsplit1 : n - 3 + 1 = (n - 3) + 1 := rfl
      rw [hsplit2, Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel]
    have hrhs_split :
        (∑ i ∈ Finset.range (#(permCycles x.perm) - 1),
          if h : i + 1 < #(permCycles x.perm) then
            if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0
          else 0) =
        (∑ i ∈ Finset.range (n - 3),
          if h : i + 1 < #(permCycles x.perm) then
            if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0
          else 0) +
        (if h : (n - 3) + 1 < #(permCycles x.perm) then
          if M ⟨(n - 3) + 1, h⟩ < M ⟨n - 3, by omega⟩ then 1 else 0
         else 0) := by
      let fr : ℕ → ℕ := fun i ↦
        if h : i + 1 < #(permCycles x.perm) then
          if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0
        else 0
      change ∑ i ∈ Finset.range (#(permCycles x.perm) - 1), fr i =
        (∑ i ∈ Finset.range (n - 3), fr i) + fr (n - 3)
      have hm_eq1 : #(permCycles x.perm) - 1 = (n - 3) + 1 := by omega
      rw [hm_eq1, Finset.sum_range_succ]
    rw [hlhs_split, hrhs_split]
    have hpref_eq :
        ∑ i ∈ Finset.range (n - 3),
          (if h : i + 1 < #(permCycles x.perm) + 1 then
            if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i + 1, h⟩ <
               insertTwoSeq M (cycleIndexOfElem x b) a b ⟨i, by omega⟩ then 1 else 0
           else 0) =
        ∑ i ∈ Finset.range (n - 3),
          (if h : i + 1 < #(permCycles x.perm) then
            if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0
           else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n - 3 := Finset.mem_range.mp hi
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have h2 := insertTwoSeq_of_lt M (cycleIndexOfElem x b) a b ⟨i, by omega⟩ (by dsimp; omega)
      rw [h2]
      by_cases hi1 : i + 1 < n - 3
      · rw [insertTwoSeq_of_lt M (cycleIndexOfElem x b) a b ⟨i + 1, by omega⟩ (by dsimp; omega)]
      · have heq_idx : (⟨i + 1, by omega⟩ : Fin #(permCycles x.perm)) = cycleIndexOfElem x b :=
          Fin.ext (by dsimp; omega)
        rw [insertTwoSeq_of_eq M (cycleIndexOfElem x b) a b ⟨i + 1, by omega⟩ (by dsimp; omega),
          heq_idx, hM_j0]
    rw [hpref_eq]
    have hstep1 :
        (if h : n - 3 + 1 < #(permCycles x.perm) + 1 then
          if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨n - 3 + 1, h⟩ <
             insertTwoSeq M (cycleIndexOfElem x b) a b ⟨n - 3, by omega⟩ then 1 else 0
         else 0) = 0 := by
      rw [dite_eq_left (by omega),
        insertTwoSeq_of_eq_succ M (cycleIndexOfElem x b) a b ⟨n - 3 + 1, by omega⟩
          (by dsimp; omega),
        insertTwoSeq_of_eq M (cycleIndexOfElem x b) a b ⟨n - 3, by omega⟩ (by dsimp; omega)]
      refine ite_eq_right fun hlt ↦ ?_
      simp only [Fin.lt_def, b, elemLast_def] at hlt; omega
    have hstep2 :
        (if h : n - 3 + 1 + 1 < #(permCycles x.perm) + 1 then
          if insertTwoSeq M (cycleIndexOfElem x b) a b ⟨n - 3 + 1 + 1, h⟩ <
             insertTwoSeq M (cycleIndexOfElem x b) a b ⟨n - 3 + 1, by omega⟩ then 1 else 0
         else 0) = 1 := by
      rw [dite_eq_left (by omega),
        insertTwoSeq_of_gt_succ M (cycleIndexOfElem x b) a b ⟨n - 3 + 1 + 1, by omega⟩
          (by dsimp; omega),
        insertTwoSeq_of_eq_succ M (cycleIndexOfElem x b) a b ⟨n - 3 + 1, by omega⟩
          (by dsimp; omega)]
      have hidx : (⟨n - 3 + 1 + 1 - 1, by omega⟩ : Fin #(permCycles x.perm)) =
          ⟨#(permCycles x.perm) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hM_last]
      exact ite_eq_left (by simp [Fin.lt_def, b, elemLast_def]; omega)
    have hstep_orig :
        (if h : n - 3 + 1 < #(permCycles x.perm) then
          if M ⟨n - 3 + 1, h⟩ < M ⟨n - 3, by omega⟩ then 1 else 0
         else 0) = 1 := by
      rw [dite_eq_left (by omega)]
      have hidx1 : (⟨n - 3 + 1, by omega⟩ : Fin #(permCycles x.perm)) =
          ⟨#(permCycles x.perm) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx0 : (⟨n - 3, by omega⟩ : Fin #(permCycles x.perm)) = cycleIndexOfElem x b :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx0, hM_last, hM_j0]
      refine ite_eq_left ?_
      simp only [Fin.lt_def]
      have : a.val ≠ 0 := fun hv ↦ ha_ne0 (Fin.ext hv)
      omega
    rw [hstep1, hstep2, hstep_orig]
  have hw_not_I₁ : w ∉ I₁ := by
    intro hw
    obtain ⟨x₁, hx₁, hyeq⟩ := Finset.mem_image.mp hw
    have hx₁_mem : x₁ ∈ panhandleS3 k hn (fun _ ↦ 1) m := hx₁
    rw [panhandleInj1_def, dite_eq_left hx₁_mem] at hyeq
    have hdes_eq := hsplit_des_eq x₁ _ _ _ _ hyeq
    have hx₁_mem' := hx₁_mem
    simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx₁_mem'
    obtain ⟨⟨_, hwt_des⟩, _, hne_pl, hnot_Cp, _⟩ := hx₁_mem'
    have hdes_w : w.descentCount = x₁.descentCount := by
      rw [← hyeq, descentCount_splitCycleCOWP_eq _ _ _ _ _ _ (fun _ ↦ 0), hdes_eq]
    have hwt_x1 : x₁.totalWeight = 0 := by omega
    have hCp_le : x₁.weight (permCycleOfElem x₁.perm p) ≤ x₁.totalWeight := by
      rw [CycleOrderedWeightedPerm.totalWeight_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (permCycleOfElem_mem_permCycles x₁.perm p)
    have hCp_ge1 : 1 ≤ x₁.weight (permCycleOfElem x₁.perm p) := by
      rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one] at hnot_Cp
      have hb_not_Cp : b ∉ permCycleOfElem x₁.perm p := fun hbCp ↦
        hne_pl (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x₁.perm p) hbCp)
      rw [ite_eq_right (fun h ↦ hb_not_Cp h.2)] at hnot_Cp
      have hpos := (nonempty_of_mem_permCycles
        (permCycleOfElem_mem_permCycles x₁.perm p)).card_pos
      have hnot_lt : ¬ (x₁.weight (permCycleOfElem x₁.perm p) <
          #(permCycleOfElem x₁.perm p)) := hnot_Cp
      omega
    omega
  have hw_not_I₂ : w ∉ I₂ := by
    intro hw
    obtain ⟨x₂, hx₂, hyeq⟩ := Finset.mem_image.mp hw
    have hx₂_mem : x₂ ∈ panhandleS4 k hn (fun _ ↦ 1) m := hx₂
    rw [panhandleInj2_def, dite_eq_left hx₂_mem] at hyeq
    have hdes_eq := hsplit_des_eq x₂ _ _ _ _ hyeq
    have hx₂_mem' := hx₂_mem
    simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
      mem_cowpOfTypeFinset_iff] at hx₂_mem'
    obtain ⟨⟨_, hwt_des⟩, hsame, hnot_C₀, _⟩ := hx₂_mem'
    have hdes_w : w.descentCount = x₂.descentCount := by
      rw [← hyeq, descentCount_splitCycleCOWP_eq _ _ _ _ _ _ (fun _ ↦ 0), hdes_eq]
    have hwt_x2 : x₂.totalWeight = 0 := by omega
    have hC₀_le : x₂.weight (permCycleOfElem x₂.perm p) ≤ x₂.totalWeight := by
      rw [CycleOrderedWeightedPerm.totalWeight_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (permCycleOfElem_mem_permCycles x₂.perm p)
    have hC₀_ge1 : 1 ≤ x₂.weight (permCycleOfElem x₂.perm p) := by
      rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one] at hnot_C₀
      have hb_mem : b ∈ permCycleOfElem x₂.perm p := by
        change b ∈ permCycleOfElem x₂.perm (elemPrev n hn)
        rw [hsame]; exact self_mem_permCycleOfElem x₂.perm b
      rw [ite_eq_left ⟨self_mem_permCycleOfElem x₂.perm p, hb_mem⟩] at hnot_C₀
      have h2_le : 2 ≤ #(permCycleOfElem x₂.perm p) := by
        rw [← Finset.card_pair (elemPrev_ne_elemLast hn)]
        exact Finset.card_le_card
          (Finset.insert_subset (self_mem_permCycleOfElem x₂.perm p)
            (Finset.singleton_subset_iff.mpr hb_mem))
      have hnot_lt : ¬ (x₂.weight (permCycleOfElem x₂.perm p) <
          #(permCycleOfElem x₂.perm p) - 1) := hnot_C₀
      omega
    omega
  have hw_not_I : w ∉ I₁ ∪ I₂ := by simp [hw_not_I₁, hw_not_I₂]
  have hsub_ins : insert w (I₁ ∪ I₂) ⊆ S₁ ∪ S₂ :=
    Finset.insert_subset (Finset.mem_union_left _ hwS₁) hsubI
  have hcard_le := Finset.card_le_card hsub_ins
  rw [Finset.card_insert_of_notMem hw_not_I, Finset.card_union_of_disjoint hdjI,
    Finset.card_union_of_disjoint hdj12,
    Finset.card_image_of_injOn (panhandleInj1_injOn hn hm2),
    Finset.card_image_of_injOn (panhandleInj2_injOn hn (fun _ ↦ 1) hm2)] at hcard_le
  exact hcard_le

/-- For `2 ≤ n`, arbitrary initial weights `cInit : Fin (n - 2) → ℕ`, and `2 ≤ m`, the map
`panhandleInj2` restricts to an injection `S₄ → S₁ ∪ S₂`, so `#S₄ ≤ #S₁ + #S₂`. -/
theorem card_panhandleS4_le_S1_add_S2 {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (hm2 : 2 ≤ m) :
    #(panhandleS4 k hn cInit m) ≤
      #(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) := by
  have hsub : (panhandleS4 k hn cInit m).image (panhandleInj2 (k := k) hn cInit hm2) ⊆
      panhandleS1 k hn cInit m ∪ panhandleS2 k hn cInit m := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact panhandleInj2_mem_union hn cInit hm2 hx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (panhandleInj2_injOn hn cInit hm2),
    Finset.card_union_of_disjoint (disjoint_panhandleS1_panhandleS2 k hn cInit m)] at hcard
  exact hcard

end StrictInequality

end Combinatorics

namespace LatticePolytope

section EhrhartPositivity

/-- For `m ≤ 1` and any `2 ≤ n`, `1 ≤ k < n`, the coefficient of `t^m` in
`(n - 1)! * ehr(Δ_{k, (1^(n-2), 2), 1}, t)` is strictly positive. -/
theorem pos_factorial_mul_coeff_panhandle_one_of_le_one
    {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hkn : k < n) (hm : m ≤ 1) :
    0 < ((n - 1).factorial : ℝ) *
      (panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1)).coeff m := by
  have hext : Combinatorics.extendPanhandleC (fun _ : Fin (n - 2) ↦ 1) = fun _ ↦ 1 := by
    ext i; simp [Combinatorics.extendPanhandleC_def]
  rw [← hext, Combinatorics.factorial_mul_coeff_panhandle_eq_sub k hn hk0 (by omega)
    (fun _ ↦ 1) (fun _ ↦ le_rfl) (by simp; omega)]
  rw [Combinatorics.panhandleS3_eq_empty_of_le_one k hn _ hm,
    Combinatorics.panhandleS4_eq_empty_of_le_one k hn _ hm]
  simp only [Finset.card_empty, Nat.add_zero, Int.ofNat_zero, Int.cast_zero, sub_zero,
    Int.cast_natCast, Nat.cast_pos]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · obtain ⟨x, hx⟩ := Combinatorics.nonempty_panhandleS1_zero hn hkn
    exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx⟩) (Nat.le_add_right _ _)
  · by_cases hn2 : n = 2
    · subst hn2
      have hk1 : k = 1 := by omega
      subst hk1
      have hcard_pos : 0 < #(Combinatorics.panhandleS1 1 hn (fun _ ↦ 1) 1) := by
        let σ : Equiv.Perm (Fin 2) := 1
        have hcycs : Combinatorics.permCycles σ = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
          ext C
          simp only [Combinatorics.mem_permCycles_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨z, rfl⟩
            fin_cases z
            · left; ext y
              simp [σ, Combinatorics.mem_permCycleOfElem_iff, Equiv.Perm.sameCycle_one, eq_comm]
            · right; ext y
              simp [σ, Combinatorics.mem_permCycleOfElem_iff, Equiv.Perm.sameCycle_one, eq_comm]
          · rintro (rfl | rfl)
            · exact ⟨0, by ext y; simp [σ, Combinatorics.mem_permCycleOfElem_iff,
                Equiv.Perm.sameCycle_one, eq_comm]⟩
            · exact ⟨1, by ext y; simp [σ, Combinatorics.mem_permCycleOfElem_iff,
                Equiv.Perm.sameCycle_one, eq_comm]⟩
        let cyc : Fin 2 → Finset (Fin 2) := fun i ↦
          if i.val = 0 then {(1 : Fin 2)} else {(0 : Fin 2)}
        have hmem : ∀ i, cyc i ∈ Combinatorics.permCycles σ := fun i ↦ by
          rw [hcycs]; fin_cases i <;> simp [cyc]
        have hinj : Function.Injective cyc := fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> simp [cyc] at h ⊢
        have hcard : #(Combinatorics.permCycles σ) = 2 := by
          rw [hcycs, Finset.card_pair]; simp
        have hlast : cyc 1 = Combinatorics.permCycleOfElem σ ⟨0, by omega⟩ := by
          ext y
          simp [cyc, σ, Combinatorics.mem_permCycleOfElem_iff, Equiv.Perm.sameCycle_one, eq_comm]
        let x := Combinatorics.mkCOWPOfOrderedCycles (by omega : 0 < 2) (by omega : 0 < 2) σ cyc
          hmem hinj hcard hlast (fun _ ↦ 0)
        refine Finset.card_pos.mpr ⟨x, ?_⟩
        simp only [Combinatorics.panhandleS1_def, ite_eq_left (Or.inr Nat.one_pos),
          Finset.mem_filter, Combinatorics.mem_cowpOfTypeFinset_iff]
        refine ⟨⟨hcard, ?_⟩, fun C hC ↦ ?_⟩
        · have hwt : x.totalWeight = 0 := by
            rw [Combinatorics.totalWeight_mkCOWPOfOrderedCycles]; simp
          have hdes : x.descentCount = 1 := by
            rw [Combinatorics.descentCount_mkCOWPOfOrderedCycles]
            have : (Finset.univ.filter fun i : Fin 1 ↦
                (cyc ⟨i.val + 1, by omega⟩).min'
                  (Combinatorics.nonempty_of_mem_permCycles (hmem _)) <
                (cyc ⟨i.val, by omega⟩).min'
                  (Combinatorics.nonempty_of_mem_permCycles (hmem _))) =
                Finset.univ := by
              ext i; fin_cases i; simp [cyc]
            rw [this]; simp
          omega
        · rw [Combinatorics.isProperlyPanhandleWeighted_def, Combinatorics.panhandleCycleCap_one]
          have hwt0 : x.weight C = 0 := by dsimp [x]; simp
          rw [hwt0]
          have hC' : C ∈ Combinatorics.permCycles σ := hC
          rw [hcycs, Finset.mem_insert, Finset.mem_singleton] at hC'
          rcases hC' with rfl | rfl <;>
            simp [Combinatorics.elemPrev_def, Combinatorics.elemLast_def]
      exact Nat.lt_of_lt_of_le hcard_pos (Nat.le_add_right _ _)
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨x, hx⟩ := Combinatorics.nonempty_panhandleS1_one hn3 hk0 hkn
      exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx⟩) (Nat.le_add_right _ _)

/-- For `2 ≤ n` and `1 ≤ k ≤ n - 1`, every coefficient `[t^m]` of
`(n - 1)! * ehr(Δ_{k, (1^(n-2), 2), 1}, t)` with `0 ≤ m ≤ n - 1` (if `k ≤ n - 2`) or
`0 ≤ m ≤ 1` (if `k = n - 1`) is strictly positive. -/
theorem pos_factorial_mul_coeff_panhandle_one
    {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hkn : k < n)
    (hm : (k ≤ n - 2 ∧ m ≤ n - 1) ∨ (k = n - 1 ∧ m ≤ 1)) :
    0 < ((n - 1).factorial : ℝ) *
      (panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1)).coeff m := by
  by_cases hm1 : m ≤ 1
  · exact pos_factorial_mul_coeff_panhandle_one_of_le_one hn hk0 hkn hm1
  · have hrange : k ≤ n - 2 ∧ m ≤ n - 1 := by
      rcases hm with h1 | h2
      · exact h1
      · omega
    have hext : Combinatorics.extendPanhandleC (fun _ : Fin (n - 2) ↦ 1) = fun _ ↦ 1 := by
      ext i; simp [Combinatorics.extendPanhandleC_def]
    rw [← hext, Combinatorics.factorial_mul_coeff_panhandle_eq_sub k hn hk0 (by omega)
      (fun _ ↦ 1) (fun _ ↦ le_rfl) (by simp; omega)]
    have hlt : #(Combinatorics.panhandleS3 k hn (fun _ ↦ 1) m) +
        #(Combinatorics.panhandleS4 k hn (fun _ ↦ 1) m) <
        #(Combinatorics.panhandleS1 k hn (fun _ ↦ 1) m) +
        #(Combinatorics.panhandleS2 k hn (fun _ ↦ 1) m) := by
      rcases eq_or_lt_of_le hrange.2 with rfl | hmlt
      · exact Combinatorics.card_panhandleS3_add_S4_lt_S1_add_S2_top (by omega) hk0 hrange.1
      · exact Combinatorics.card_panhandleS3_add_S4_lt_S1_add_S2
          hn hk0 hrange.1 (by omega) hmlt
    have hsub : (0 : ℤ) <
        ((#(Combinatorics.panhandleS1 k hn (fun _ ↦ 1) m) +
            #(Combinatorics.panhandleS2 k hn (fun _ ↦ 1) m) : ℕ) : ℤ) -
          ((#(Combinatorics.panhandleS3 k hn (fun _ ↦ 1) m) +
            #(Combinatorics.panhandleS4 k hn (fun _ ↦ 1) m) : ℕ) : ℤ) := by
      omega
    have hreal := Int.cast_pos (R := ℝ).mpr hsub
    rwa [Int.cast_sub] at hreal

/-- Arbitrary-Ehrhart-polynomial form of panhandle coefficient positivity: for `2 ≤ n` and
`1 ≤ k ≤ n - 1`, any polynomial `p : ℝ[X]` satisfying
`(Matroid.panhandleMatroid k (n - 2) n).IsEhrhartPoly p` has `0 < ((n - 1)! : ℝ) * p.coeff m`
whenever `(k ≤ n - 2 ∧ m ≤ n - 1) ∨ (k = n - 1 ∧ m ≤ 1)`. -/
theorem pos_factorial_mul_coeff_of_isEhrhartPoly_panhandle
    {k n m : ℕ} {p : ℝ[X]} (hn : 2 ≤ n) (hk0 : 0 < k) (hkn : k < n)
    (hm : (k ≤ n - 2 ∧ m ≤ n - 1) ∨ (k = n - 1 ∧ m ≤ 1))
    (hp : (Matroid.panhandleMatroid k (n - 2) n).IsEhrhartPoly p) :
    0 < ((n - 1).factorial : ℝ) * p.coeff m := by
  have hq := isEhrhartPoly_panhandleMatroid_sub_two hn hk0 (by omega)
  have hpq : p = panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1) := by
    have hsub : p - panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
      refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨t, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Matroid.isEhrhartPoly_iff.mp hp t, Matroid.isEhrhartPoly_iff.mp hq t, sub_self]
    exact sub_eq_zero.mp hsub
  rw [hpq]
  exact pos_factorial_mul_coeff_panhandle_one hn hk0 hkn hm

/-- Explicit Ehrhart polynomial `X + 1` of `\Delta_{3, (1, 1, 2), \mathbf{1}}` (the base polytope
of `\mathrm{Pan}_{3, 2, 4}`). -/
theorem panhandleMultiHypersimplexEhrPoly_three_four_eq :
    panhandleMultiHypersimplexEhrPoly 3 4 (fun _ ↦ 1) = Polynomial.X + 1 := by
  let P := panhandleMultiHypersimplexEhrPoly 3 4 (fun _ ↦ 1)
  have hdegP : P.natDegree ≤ 3 :=
    natDegree_panhandleMultiHypersimplexEhrPoly_le 3 (by omega) (fun _ ↦ 1)
  have hdegQ : (Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hdegSub : (P - (Polynomial.X + 1)).natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegP (by omega))
  let pts : Finset ℝ := {0, 1, 2, 3}
  have hpts_card : pts.card = 4 := by
    simp only [pts]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have heval : ∀ r ∈ pts, (P - (Polynomial.X + 1)).eval r = 0 := by
    intro r hr
    have hnat : ∃ t : ℕ, (t : ℝ) = r := by
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    obtain ⟨t, rfl⟩ := hnat
    rw [Polynomial.eval_sub,
      eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount (k := 3) (n := 4) (c := fun _ ↦ 1)
        (by omega) (by omega) (fun _ ↦ le_rfl) (by simp) t,
      weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope (k := 3) (n := 4)
        (by omega) (by omega),
      ← Matroid.ehrhartCount_eq_ehrCount,
      Matroid.ehrhartCount_panhandleMatroid_sub_one_sub_two (n := 4) (by omega) t]
    simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (P - (Polynomial.X + 1)) pts heval (by omega))

/-- Concrete boundary counterexample for the `k = n - 1, m = 2` range: at `n = 4, k = 3, m = 2`,
the coefficient of `t^2` in `3! * ehr(Δ_{3, (1, 1, 2), 1}, t)` is `0` rather than strictly
positive. -/
theorem factorial_mul_coeff_panhandle_three_four_two_eq_zero :
    ((4 - 1).factorial : ℝ) *
      (panhandleMultiHypersimplexEhrPoly 3 4 (fun _ ↦ 1)).coeff 2 = 0 := by
  rw [panhandleMultiHypersimplexEhrPoly_three_four_eq]
  simp [Polynomial.coeff_X, Polynomial.coeff_one]

end EhrhartPositivity

end LatticePolytope

namespace Matroid

section PanhandleEhrhartPositive

/-- Every panhandle matroid `\mathrm{Pan}_{k, n - 2, n}` with `2 ≤ n` and `1 ≤ k ≤ n - 1` is
Ehrhart positive (`Matroid.IsEhrhartPositive`). -/
theorem isEhrhartPositive_panhandleMatroid_sub_two {k n : ℕ} (hn : 2 ≤ n)
    (hk0 : 0 < k) (hkn : k < n) :
    (panhandleMatroid k (n - 2) n).IsEhrhartPositive := by
  by_cases htop : k = n - 1
  · subst htop; exact isEhrhartPositive_panhandleMatroid_sub_one_sub_two hn
  · have hkn2 : k ≤ n - 2 := by omega
    have hn3 : 3 ≤ n := by omega
    let P := LatticePolytope.panhandleMultiHypersimplexEhrPoly k n (fun _ ↦ 1)
    have hcoeff_pos : ∀ m ≤ n - 1, 0 < P.coeff m := fun m hm ↦ by
      have hmul := LatticePolytope.pos_factorial_mul_coeff_panhandle_one
        hn hk0 hkn (Or.inl ⟨hkn2, hm⟩)
      have hfac : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact pos_of_mul_pos_right hmul hfac.le
    have hdeg_le : P.natDegree ≤ n - 1 :=
      LatticePolytope.natDegree_panhandleMultiHypersimplexEhrPoly_le k hn (fun _ ↦ 1)
    have hdeg_ge : n - 1 ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hcoeff_pos (n - 1) le_rfl).ne'
    rw [isEhrhartPositive_iff]
    refine ⟨P, fun t ↦ ?_, ?_, ?_⟩
    · rw [LatticePolytope.eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount
        hn hk0 (fun _ ↦ le_rfl) (by simp; omega) t,
        LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope
          hn (by omega),
        ← Matroid.ehrhartCount_eq_ehrCount]
    · rw [basePolytopeDim_panhandleMatroid_sub_two hn3 hk0 hkn2]
      exact le_antisymm hdeg_le hdeg_ge
    · rw [basePolytopeDim_panhandleMatroid_sub_two hn3 hk0 hkn2]
      exact hcoeff_pos

end PanhandleEhrhartPositive

end Matroid

end Papers.arxiv_2303_04113
