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

public import Papers.arxiv_2303_04113.PanhandleCombSets

/-!
# Combinatorial Formula for Panhandle Matroid Ehrhart Coefficients

This module proves Theorem 4.2 of Daniel McGinnis, *Ehrhart positivity for a
certain class of panhandle matroids* (`arXiv:2303.04113`), expressing the coefficient of `t^m`
in `(n - 1)! * ehr(Δ_{k, (1^(n-2), 2), (c₁, …, c_{n-2}, 1)}, t)` as `#S₁ + #S₂ - #S₃ - #S₄`.

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.factorial_mul_coeff_panhandle_eq_sub`:
  Theorem 4.2, equating the `t^m` coefficient of
  `(n - 1)! * ehr(Δ_{k, (1^(n-2), 2), (c₁, …, c_{n-2}, 1)}, t)` to
  `#S₁ + #S₂ - #S₃ - #S₄`.

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.2 (`\label{thm:main}`, lines 366–496):
  `Combinatorics.factorial_mul_coeff_panhandle_eq_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset Polynomial

namespace Combinatorics

section MainTheorem

/-- For `2 ≤ n`, `1 ≤ k ≤ 1 + ∑ u, cInit u`, `0 ≤ m < n`, and `cInit : Fin (n - 2) → ℕ` with
`∀ u, 1 ≤ cInit u`, the coefficient of `t^m` in
`(n - 1)! * panhandleMultiHypersimplexEhrPoly k n (extendPanhandleC cInit)` equals
`(#S₁ + #S₂) - (#S₃ + #S₄)`. -/
theorem factorial_mul_coeff_panhandle_eq_sub
    (k : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hm : m < n)
    (cInit : Fin (n - 2) → ℕ) (hcInit : ∀ u, 1 ≤ cInit u)
    (hk_le : k ≤ 1 + ∑ u : Fin (n - 2), cInit u) :
    ((n - 1).factorial : ℝ) *
        (LatticePolytope.panhandleMultiHypersimplexEhrPoly k n (extendPanhandleC cInit)).coeff
          m =
      (((#(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) : ℕ) : ℤ) -
        ((#(panhandleS3 k hn cInit m) + #(panhandleS4 k hn cInit m) : ℕ) : ℤ) : ℝ) := by
  let c := extendPanhandleC cInit
  have hcInit_eq : (fun u : Fin (n - 2) ↦ c ⟨u.val, by omega⟩) = cInit :=
    funext fun u ↦ extendPanhandleC_of_lt hn cInit u
  have hcLast_eq : c ⟨n - 2, by omega⟩ = 1 := extendPanhandleC_last hn cInit
  let u0 : Fin n → ℕ := cInitOnFin cInit
  let uPrev : Fin n → ℕ := fun j ↦ if j = elemPrev n hn then 1 else cInitOnFin cInit j
  let uLast : Fin n → ℕ := fun j ↦ if j = elemLast n hn then 1 else cInitOnFin cInit j
  have ha1 :
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) =
      ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
        if ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
            x.weight C < ∑ j ∈ C, cInitOnFin cInit j then (1 : ℤ) else 0 := by
    have h := panhandle_block_sum_eq hn hk0 hm cInit hcInit ∅ (Finset.empty_subset _) u0
      (fun j hj ↦ by simp [u0, cInitOnFin_def, hj]) (Or.inl rfl)
    simp only [Finset.sum_empty, Nat.sub_zero, Finset.card_empty, Nat.add_zero, pow_zero,
      one_mul, Finset.disjoint_empty_right, not_true_eq_false, IsEmpty.forall_iff] at h
    have hLHS :
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) =
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (i : ℤ)) ((n : ℤ) - (i : ℤ) - 1) *
            (subsetWeightCount cInit i v : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 2
      exact congr_arg₂ (elemSymmInterval (n - 1 - m)) (by ring) (by ring)
    rw [hLHS, h]
    simp only [implies_true, true_and, Finset.filter_false, Finset.card_empty, pow_zero]
  have ha_prev : ∀ {m' : ℕ} (hm' : m' < n),
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
          elemSymmInterval (n - 1 - m') (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) =
      ∑ x ∈ cowpOfTypeFinset n (m' + 1) k,
        if (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
           permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
           ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) then
          (1 : ℤ) else 0 := fun {m'} hm' ↦ by
    rcases eq_or_ne m' 0 with rfl | hm'0
    · have hlhs0 :
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (0 : ℕ) *
              elemSymmInterval (n - 1 - 0) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        by_cases hile : i ≤ n - 2
        · have helem0 : elemSymmInterval (n - 1 - 0) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) = 0 := by
            have hlen : #(Finset.Icc (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ))) = n - 1 - 0 := by
              rw [Int.card_Icc]; omega
            rw [elemSymmInterval_def, ← hlen, Finset.powersetCard_self, Finset.sum_singleton]
            exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl
          simp only [helem0, mul_zero, zero_mul, Finset.sum_const_zero]
        · rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
      have hrhs0 :
          (∑ x ∈ cowpOfTypeFinset n (0 + 1) k,
            if (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
               permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
               ¬ IsProperlyPanhandleWeighted hn cInit x
                 (permCycleOfElem x.perm (elemPrev n hn)) then
              (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
        have horb : TauCeti.orbitCount x.perm = 1 :=
          (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
        have hcard1 : #(permCycles x.perm) = 1 := by omega
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
        have hp_eq : permCycleOfElem x.perm (elemPrev n hn) = c₀ :=
          Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
        have hl_eq : permCycleOfElem x.perm (elemLast n hn) = c₀ :=
          Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
        simp [hp_eq.trans hl_eq.symm]
      rw [hlhs0, hrhs0]
    · have h := panhandle_block_sum_eq hn hk0 hm' cInit hcInit {elemPrev n hn}
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) uPrev
        (fun j hj ↦ by
          have hne : j ≠ elemPrev n hn := fun h ↦ by subst h; simp [elemPrev_def] at hj
          simp [uPrev, hne, cInitOnFin_def, hj])
        (Or.inr (Nat.pos_of_ne_zero hm'0))
      simp only [Finset.sum_singleton, uPrev, ite_true, Finset.card_singleton, pow_one,
        neg_mul, one_mul, Finset.disjoint_singleton_right] at h
      have hLHS :
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
              elemSymmInterval (n - 1 - m') (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) =
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
              elemSymmInterval (n - 1 - m')
                (1 - ((i + 1 : ℕ) : ℤ)) ((n : ℤ) - ((i + 1 : ℕ) : ℤ) - 1) *
              (subsetWeightCount cInit i v : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 2
        exact congr_arg₂ (elemSymmInterval (n - 1 - m')) (by push_cast; ring) (by push_cast; ring)
      rw [hLHS, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff :
          ((∀ C ∈ permCycles x.perm, elemPrev n hn ∈ C →
              (∀ j ∈ C, j.val < n - 2 ∨ j = elemPrev n hn) ∧
              ∑ j ∈ C, (if j = elemPrev n hn then 1 else cInitOnFin cInit j) ≤ x.weight C) ∧
           (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j)) ↔
          ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
           permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
           ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn))) := by
        let Cp := permCycleOfElem x.perm (elemPrev n hn)
        have hCp_cyc : Cp ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
        have hp_Cp : elemPrev n hn ∈ Cp := self_mem_permCycleOfElem _ _
        have hcap_Cp : panhandleCycleCap hn cInit Cp =
            ∑ j ∈ Cp, (if j = elemPrev n hn then 1 else cInitOnFin cInit j) := by
          dsimp only [Cp] at hp_Cp ⊢
          rw [panhandleCycleCap_def, ite_eq_left (Or.inl hp_Cp), ← Finset.add_sum_erase Cp _ hp_Cp,
            cInitOnFin_elemPrev, zero_add]
          conv_rhs => rw [← Finset.add_sum_erase Cp _ hp_Cp]
          simp only [ite_true]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨hCp_elts, hCp_wt⟩ := h1 Cp hCp_cyc hp_Cp
          refine ⟨h2, ?_, ?_⟩
          · intro heq
            have hl_Cp : elemLast n hn ∈ permCycleOfElem x.perm (elemPrev n hn) :=
              heq ▸ self_mem_permCycleOfElem x.perm (elemLast n hn)
            rcases hCp_elts (elemLast n hn) hl_Cp with hlt | heq'
            · simp [elemLast_def] at hlt; omega
            · exact elemLast_ne_elemPrev hn heq'
          · rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cp]; exact hCp_wt
        · rintro ⟨h2, hne, himp⟩
          refine ⟨fun C hc_cyc hpC ↦ ?_, h2⟩
          have hCCp : C = Cp := eq_permCycleOfElem_of_mem hc_cyc hpC
          dsimp only [Cp] at hCCp
          subst hCCp
          refine ⟨fun j hjC ↦ ?_, ?_⟩
          · by_cases hjp : j = elemPrev n hn
            · exact Or.inr hjp
            · by_cases hjl : j = elemLast n hn
              · rw [hjl] at hjC
                exact absurd (eq_permCycleOfElem_of_mem hc_cyc hjC) hne
              · left
                have := j.isLt
                simp only [Fin.ext_iff, elemPrev_def, elemLast_def] at hjp hjl
                omega
          · rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cp] at himp; exact himp
      simp only [not_not, Finset.mem_singleton]
      by_cases hcond :
          (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
          permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
          ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn))
      · have h1 : #{C ∈ permCycles x.perm | elemPrev n hn ∈ C} = 1 := by
          have heq : (permCycles x.perm).filter (fun C ↦ elemPrev n hn ∈ C) =
              {permCycleOfElem x.perm (elemPrev n hn)} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hc, hp⟩ ↦ eq_permCycleOfElem_of_mem hc hp,
              fun h ↦ h ▸ ⟨permCycleOfElem_mem_permCycles _ _, self_mem_permCycleOfElem _ _⟩⟩
          rw [heq, Finset.card_singleton]
        rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, h1, pow_one]; ring
      · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, neg_zero]
  have ha2_last :
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) =
      ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
        if (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
           permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
           ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemLast n hn)) then
          (1 : ℤ) else 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · have hlhs0 :
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (0 : ℕ) *
              elemSymmInterval (n - 1 - 0) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        by_cases hile : i ≤ n - 2
        · have helem0 : elemSymmInterval (n - 1 - 0) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) = 0 := by
            have hlen : #(Finset.Icc (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ))) = n - 1 - 0 := by
              rw [Int.card_Icc]; omega
            rw [elemSymmInterval_def, ← hlen, Finset.powersetCard_self, Finset.sum_singleton]
            exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl
          simp only [helem0, mul_zero, zero_mul, Finset.sum_const_zero]
        · rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
      have hrhs0 :
          (∑ x ∈ cowpOfTypeFinset n (0 + 1) k,
            if (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
               permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
               ¬ IsProperlyPanhandleWeighted hn cInit x
                 (permCycleOfElem x.perm (elemLast n hn)) then
              (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
        have horb : TauCeti.orbitCount x.perm = 1 :=
          (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
        have hcard1 : #(permCycles x.perm) = 1 := by omega
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
        have hp_eq : permCycleOfElem x.perm (elemPrev n hn) = c₀ :=
          Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
        have hl_eq : permCycleOfElem x.perm (elemLast n hn) = c₀ :=
          Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
        simp [hp_eq.trans hl_eq.symm]
      rw [hlhs0, hrhs0]
    · have h := panhandle_block_sum_eq hn hk0 hm cInit hcInit {elemLast n hn}
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) uLast
        (fun j hj ↦ by
          have hne : j ≠ elemLast n hn := fun h ↦ by subst h; simp [elemLast_def] at hj; omega
          simp [uLast, hne, cInitOnFin_def, hj])
        (Or.inr (Nat.pos_of_ne_zero hm0))
      simp only [Finset.sum_singleton, uLast, ite_true, Finset.card_singleton, pow_one,
        neg_mul, one_mul, Finset.disjoint_singleton_right] at h
      have hLHS :
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) =
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m)
                (1 - ((i + 1 : ℕ) : ℤ)) ((n : ℤ) - ((i + 1 : ℕ) : ℤ) - 1) *
              (subsetWeightCount cInit i v : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 2
        exact congr_arg₂ (elemSymmInterval (n - 1 - m)) (by push_cast; ring) (by push_cast; ring)
      rw [hLHS, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff :
          ((∀ C ∈ permCycles x.perm, elemLast n hn ∈ C →
              (∀ j ∈ C, j.val < n - 2 ∨ j = elemLast n hn) ∧
              ∑ j ∈ C, (if j = elemLast n hn then 1 else cInitOnFin cInit j) ≤ x.weight C) ∧
           (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j)) ↔
          ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
           permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
           ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemLast n hn))) := by
        let Cl := permCycleOfElem x.perm (elemLast n hn)
        have hCl_cyc : Cl ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
        have hl_Cl : elemLast n hn ∈ Cl := self_mem_permCycleOfElem _ _
        have hcap_Cl : panhandleCycleCap hn cInit Cl =
            ∑ j ∈ Cl, (if j = elemLast n hn then 1 else cInitOnFin cInit j) := by
          dsimp only [Cl] at hl_Cl ⊢
          rw [panhandleCycleCap_def, ite_eq_left (Or.inr hl_Cl), ← Finset.add_sum_erase Cl _ hl_Cl,
            cInitOnFin_elemLast, zero_add]
          conv_rhs => rw [← Finset.add_sum_erase Cl _ hl_Cl]
          simp only [ite_true]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨hCl_elts, hCl_wt⟩ := h1 Cl hCl_cyc hl_Cl
          refine ⟨h2, ?_, ?_⟩
          · intro heq
            have hp_Cl : elemPrev n hn ∈ permCycleOfElem x.perm (elemLast n hn) :=
              heq ▸ self_mem_permCycleOfElem x.perm (elemPrev n hn)
            rcases hCl_elts (elemPrev n hn) hp_Cl with hlt | heq'
            · simp [elemPrev_def] at hlt
            · exact elemLast_ne_elemPrev hn heq'.symm
          · rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cl]; exact hCl_wt
        · rintro ⟨h2, hne, himp⟩
          refine ⟨fun C hc_cyc hlC ↦ ?_, h2⟩
          have hCCl : C = Cl := eq_permCycleOfElem_of_mem hc_cyc hlC
          subst hCCl
          refine ⟨fun j hjC ↦ ?_, ?_⟩
          · by_cases hjl : j = elemLast n hn
            · exact Or.inr hjl
            · by_cases hjp : j = elemPrev n hn
              · rw [hjp] at hjC
                exact absurd (eq_permCycleOfElem_of_mem hc_cyc hjC).symm hne
              · left
                have := j.isLt
                simp only [Fin.ext_iff, elemPrev_def, elemLast_def] at hjp hjl
                omega
          · rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cl] at himp; exact himp
      simp only [not_not, Finset.mem_singleton]
      by_cases hcond :
          (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
              x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
          permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
          ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemLast n hn))
      · have h1 : #{C ∈ permCycles x.perm | elemLast n hn ∈ C} = 1 := by
          have heq : (permCycles x.perm).filter (fun C ↦ elemLast n hn ∈ C) =
              {permCycleOfElem x.perm (elemLast n hn)} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hc, hl⟩ ↦ eq_permCycleOfElem_of_mem hc hl,
              fun h ↦ h ▸ ⟨permCycleOfElem_mem_permCycles _ _, self_mem_permCycleOfElem _ _⟩⟩
          rw [heq, Finset.card_singleton]
        rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, h1, pow_one]; ring
      · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, neg_zero]
  have ha_pair_zero :
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (0 : ℕ) *
          elemSymmInterval (n - 1 - 0) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hilt : i < n - 2
    · have helem0 : elemSymmInterval (n - 1 - 0) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) = 0 := by
        have hlen : #(Finset.Icc (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ))) = n - 1 - 0 := by
          rw [Int.card_Icc]; omega
        rw [elemSymmInterval_def, ← hlen, Finset.powersetCard_self, Finset.sum_singleton]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl
      rw [helem0]; simp
    · by_cases hieq : i = n - 2
      · subst hieq
        have hsub0 : ∀ v ∈ Finset.range (k - 1), subsetWeightCount cInit (n - 2) v = 0 :=
          fun v hv ↦ by
          rw [Finset.mem_range] at hv
          rw [subsetWeightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro I hI hsum
          have hI_univ : I = Finset.univ :=
            Finset.eq_univ_of_card I
              ((Finset.mem_powersetCard.mp hI).2.trans (Fintype.card_fin (n - 2)).symm)
          subst hI_univ
          omega
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [hsub0 v hv]; simp
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [subsetWeightCount_eq_zero_of_gt cInit (by omega)]; simp
  have ha_pair : ∀ {m' : ℕ} (hm' : m' < n),
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
          elemSymmInterval (n - 1 - m') (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) =
      ∑ x ∈ cowpOfTypeFinset n (m' + 1) k,
        if ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
            x.weight C < ∑ j ∈ C, cInitOnFin cInit j then
          if permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) then
            if 0 < m' ∧ ¬ IsProperlyPanhandleWeighted hn cInit x
              (permCycleOfElem x.perm (elemPrev n hn)) then
              (-1 : ℤ) else 0
          else
            if ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
               ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j ≤
                 x.weight (permCycleOfElem x.perm (elemLast n hn)) then
              (1 : ℤ) else 0
        else 0 := fun {m'} hm' ↦ by
    rcases eq_or_ne m' 0 with rfl | hm'0
    · rw [ha_pair_zero]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
      have horb : TauCeti.orbitCount x.perm = 1 :=
        (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
      have hcard1 : #(permCycles x.perm) = 1 := by omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
      have hsame : permCycleOfElem x.perm (elemPrev n hn) =
          permCycleOfElem x.perm (elemLast n hn) :=
        (Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)).trans
          (Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)).symm
      simp [hsame]
    · have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'0
      let B2 : Finset (Fin n) := {elemPrev n hn, elemLast n hn}
      have hcardB2 : #B2 = 2 := Finset.card_pair (elemPrev_ne_elemLast hn)
      have hsumB2 : ∑ j ∈ B2, uPrev j = 1 := by
        simp [B2, Finset.sum_pair (elemPrev_ne_elemLast hn), uPrev, elemLast_ne_elemPrev hn]
      have h := panhandle_block_sum_eq hn hk0 hm' cInit hcInit B2 (Subset.refl _) uPrev
        (fun j hj ↦ by
          have hne : j ≠ elemPrev n hn := fun h ↦ by subst h; simp [elemPrev_def] at hj
          simp [uPrev, hne, cInitOnFin_def, hj])
        (Or.inr hm'pos)
      rw [hsumB2, hcardB2] at h
      simp only [show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul] at h
      have hLHS :
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
              elemSymmInterval (n - 1 - m') (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) =
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m' *
              elemSymmInterval (n - 1 - m')
                (1 - ((i + 2 : ℕ) : ℤ)) ((n : ℤ) - ((i + 2 : ℕ) : ℤ) - 1) *
              (subsetWeightCount cInit i v : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 2
        exact congr_arg₂ (elemSymmInterval (n - 1 - m')) (by push_cast; ring) (by push_cast; ring)
      rw [hLHS, h]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let Cp := permCycleOfElem x.perm (elemPrev n hn)
      let Cl := permCycleOfElem x.perm (elemLast n hn)
      have hCp_cyc : Cp ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
      have hCl_cyc : Cl ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
      have hp_Cp : elemPrev n hn ∈ Cp := self_mem_permCycleOfElem _ _
      have hl_Cl : elemLast n hn ∈ Cl := self_mem_permCycleOfElem _ _
      have hall_dom : ∀ C : Finset (Fin n), ∀ j ∈ C, j.val < n - 2 ∨ j ∈ B2 := fun C j _ ↦ by
        simp only [B2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          elemPrev_def, elemLast_def]
        have := j.isLt; omega
      have hcap_Cp : panhandleCycleCap hn cInit Cp = ∑ j ∈ Cp, uPrev j := by
        dsimp only [Cp] at hp_Cp ⊢
        rw [panhandleCycleCap_def, ite_eq_left (Or.inl hp_Cp), ← Finset.add_sum_erase Cp _ hp_Cp,
          cInitOnFin_elemPrev, zero_add]
        conv_rhs => rw [← Finset.add_sum_erase Cp _ hp_Cp]
        simp only [uPrev, ite_true]
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [ite_eq_right (Finset.ne_of_mem_erase hj)]
      by_cases hother : ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
          x.weight C < ∑ j ∈ C, cInitOnFin cInit j
      · simp only [eq_true hother, eq_true hm'pos, and_true, true_and, ite_true]
        by_cases hsame : Cp = Cl
        · rw [ite_eq_left hsame]
          have hfilter_eq : (permCycles x.perm).filter (fun C ↦ ¬ Disjoint C B2) = {Cp} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hcC, hnd⟩ ↦ ?_, fun h ↦ h ▸ ⟨hCp_cyc,
              Finset.not_disjoint_iff.mpr ⟨elemPrev n hn, hp_Cp, Finset.mem_insert_self _ _⟩⟩⟩
            obtain ⟨y, hyC, hyB⟩ := Finset.not_disjoint_iff.mp hnd
            rcases Finset.mem_insert.mp hyB with rfl | hlast
            · exact eq_permCycleOfElem_of_mem hcC hyC
            · rw [Finset.mem_singleton] at hlast; subst hlast
              exact (eq_permCycleOfElem_of_mem hcC hyC).trans hsame.symm
          by_cases himp : ¬ IsProperlyPanhandleWeighted hn cInit x Cp
          · have hforced : ∀ C ∈ permCycles x.perm, ¬ Disjoint C B2 →
                (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B2) ∧ ∑ j ∈ C, uPrev j ≤ x.weight C := by
              intro C hcC hnd
              have hCCp : C = Cp :=
                Finset.mem_singleton.mp (hfilter_eq ▸ Finset.mem_filter.mpr ⟨hcC, hnd⟩)
              subst hCCp
              refine ⟨hall_dom Cp, ?_⟩
              rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cp] at himp; exact himp
            rw [ite_eq_left hforced, ite_eq_left himp, hfilter_eq, Finset.card_singleton, pow_one]
          · have hnot_forced : ¬ (∀ C ∈ permCycles x.perm, ¬ Disjoint C B2 →
                (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B2) ∧ ∑ j ∈ C, uPrev j ≤ x.weight C) := by
              intro hf; apply himp
              have hle := (hf Cp hCp_cyc
                (Finset.not_disjoint_iff.mpr
                  ⟨elemPrev n hn, hp_Cp, (Finset.mem_insert_self _ _ : elemPrev n hn ∈ B2)⟩)).2
              rw [isProperlyPanhandleWeighted_def, hcap_Cp]; omega
            rw [ite_eq_right hnot_forced, ite_eq_right himp]
        · rw [ite_eq_right hsame]
          have hcap_Cl : panhandleCycleCap hn cInit Cl = 1 + ∑ j ∈ Cl, cInitOnFin cInit j := by
            dsimp only [Cl] at hl_Cl
            rw [panhandleCycleCap_def, ite_eq_left (Or.inr hl_Cl)]
          have hsum_Cl : ∑ j ∈ Cl, uPrev j = ∑ j ∈ Cl, cInitOnFin cInit j := by
            refine Finset.sum_congr rfl fun j hjCl ↦ ?_
            have hjp : j ≠ elemPrev n hn := fun h ↦ by
              subst h; exact hsame (eq_permCycleOfElem_of_mem hCl_cyc hjCl).symm
            simp [uPrev, hjp]
          have hfilter_eq : (permCycles x.perm).filter (fun C ↦ ¬ Disjoint C B2) = {Cp, Cl} := by
            ext C; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hcC, hnd⟩ ↦ ?_, ?_⟩
            · obtain ⟨y, hyC, hyB⟩ := Finset.not_disjoint_iff.mp hnd
              rcases Finset.mem_insert.mp hyB with rfl | hlast
              · exact Or.inl (eq_permCycleOfElem_of_mem hcC hyC)
              · rw [Finset.mem_singleton] at hlast; subst hlast
                exact Or.inr (eq_permCycleOfElem_of_mem hcC hyC)
            · rintro (rfl | rfl)
              · exact ⟨hCp_cyc, Finset.not_disjoint_iff.mpr
                  ⟨elemPrev n hn, hp_Cp, (Finset.mem_insert_self _ _ : elemPrev n hn ∈ B2)⟩⟩
              · exact ⟨hCl_cyc, Finset.not_disjoint_iff.mpr
                  ⟨elemLast n hn, hl_Cl,
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
                      elemLast n hn ∈ B2)⟩⟩
          by_cases hcond : ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
              ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl
          · have hforced : ∀ C ∈ permCycles x.perm, ¬ Disjoint C B2 →
                (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B2) ∧ ∑ j ∈ C, uPrev j ≤ x.weight C := by
              intro C hcC hnd
              have hmem := hfilter_eq ▸ Finset.mem_filter.mpr ⟨hcC, hnd⟩
              rcases Finset.mem_insert.mp hmem with rfl | hlast
              · refine ⟨hall_dom Cp, ?_⟩
                rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cp] at hcond; exact hcond.1
              · rw [Finset.mem_singleton] at hlast; subst hlast
                refine ⟨hall_dom Cl, ?_⟩
                rw [hsum_Cl]; exact hcond.2
            rw [ite_eq_left hforced, ite_eq_left hcond, hfilter_eq,
              Finset.card_pair hsame]; norm_num
          · have hnot_forced : ¬ (∀ C ∈ permCycles x.perm, ¬ Disjoint C B2 →
                (∀ j ∈ C, j.val < n - 2 ∨ j ∈ B2) ∧ ∑ j ∈ C, uPrev j ≤ x.weight C) := by
              intro hf; apply hcond
              have hle1 := (hf Cp hCp_cyc
                (Finset.not_disjoint_iff.mpr
                  ⟨elemPrev n hn, hp_Cp, (Finset.mem_insert_self _ _ : elemPrev n hn ∈ B2)⟩)).2
              have hle2 := (hf Cl hCl_cyc
                (Finset.not_disjoint_iff.mpr
                  ⟨elemLast n hn, hl_Cl,
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
                      elemLast n hn ∈ B2)⟩)).2
              rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cp]
              rw [hsum_Cl] at hle2
              exact ⟨hle1, hle2⟩
            rw [ite_eq_right hnot_forced, ite_eq_right hcond]
      · rw [ite_eq_right hother, ite_eq_right fun h ↦ hother h.2]
  have hS12 :
      (∑ x ∈ cowpOfTypeFinset n (m + 1) k,
        if ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
            x.weight C < ∑ j ∈ C, cInitOnFin cInit j then (1 : ℤ) else 0) +
      (-2) *
        (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
            (subsetWeightCount cInit i v : ℤ)) +
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
          (subsetWeightCount cInit i v : ℤ)) =
      (#(panhandleS1 k hn cInit m) : ℤ) + (#(panhandleS2 k hn cInit m) : ℤ) := by
    have h2_split :
        (-2 : ℤ) *
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) =
        -(∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
        -(∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) := by ring
    rw [h2_split]
    nth_rw 1 [ha_prev hm]
    rw [ha2_last, ha_pair hm]
    have hS1_sum : (#(panhandleS1 k hn cInit m) : ℤ) =
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
          if k < n - 1 ∨ 0 < m then
            if IsPanhandleCompatible hn cInit x then (1 : ℤ) else 0
          else (1 : ℤ) := by
      by_cases hcase : k < n - 1 ∨ 0 < m
      · simp only [panhandleS1_def, ite_eq_left hcase, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> rfl
      · simp only [panhandleS1_def, ite_eq_right hcase, Finset.card_eq_sum_ones, Nat.cast_sum]
        rfl
    have hS2_sum : (#(panhandleS2 k hn cInit m) : ℤ) =
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
          if (∀ C ∈ permCycles x.perm,
                elemPrev n hn ∉ C → IsProperlyPanhandleWeighted hn cInit x C) ∧
             permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
             ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
             x.weight (permCycleOfElem x.perm (elemLast n hn)) =
               ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j then
            (1 : ℤ) else 0 := by
      simp only [panhandleS2_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [hS1_sum, hS2_sum]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    let Cp := permCycleOfElem x.perm (elemPrev n hn)
    let Cl := permCycleOfElem x.perm (elemLast n hn)
    have hCp_cyc : Cp ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
    have hCl_cyc : Cl ∈ permCycles x.perm := permCycleOfElem_mem_permCycles _ _
    have hl_Cl : elemLast n hn ∈ Cl := self_mem_permCycleOfElem _ _
    have hcap_Cl : panhandleCycleCap hn cInit Cl = 1 + ∑ j ∈ Cl, cInitOnFin cInit j := by
      dsimp only [Cl] at hl_Cl
      rw [panhandleCycleCap_def, ite_eq_left (Or.inr hl_Cl)]
    by_cases hcase : k < n - 1 ∨ 0 < m
    · rw [ite_eq_left hcase]
      have hpos_m_iff :
          0 < m ∧ ¬ IsProperlyPanhandleWeighted hn cInit x
            (permCycleOfElem x.perm (elemPrev n hn)) ↔
          ¬ IsProperlyPanhandleWeighted hn cInit x
            (permCycleOfElem x.perm (elemPrev n hn)) := by
        rcases hcase with hlt_k | hm_pos
        · rcases eq_or_ne m 0 with rfl | hm0
          · obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp hx
            have horb : TauCeti.orbitCount x.perm = 1 :=
              (card_permCycles_eq_orbitCount x.perm).symm.trans hcyc
            have hcard1 : #(permCycles x.perm) = 1 := by omega
            obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
            have hbu := biUnion_permCycles x.perm
            simp only [hc₀, Finset.singleton_biUnion, id_eq] at hbu
            have hCp_eq : Cp = Finset.univ :=
              (Finset.mem_singleton.mp (hc₀ ▸ hCp_cyc)).trans hbu
            have hcap_ge : n - 1 ≤ panhandleCycleCap hn cInit Cp := by
              rw [hCp_eq]
              simp only [panhandleCycleCap_def, Finset.mem_univ, true_or, ite_true]
              have huniv_eq : (Finset.univ : Finset (Fin n)) =
                  (Finset.univ : Finset (Fin (n - 2))).image
                    (fun u ↦ (⟨u.val, by omega⟩ : Fin n)) ∪
                  {elemPrev n hn, elemLast n hn} := by
                ext j; have hj_lt := j.isLt
                simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
                  Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                  elemPrev_def, elemLast_def, true_iff]
                by_cases hj1 : j.val < n - 2
                · left; exact ⟨⟨j.val, hj1⟩, rfl⟩
                · right; omega
              have hdisj_u : Disjoint
                  ((Finset.univ : Finset (Fin (n - 2))).image
                    (fun u ↦ (⟨u.val, by omega⟩ : Fin n)))
                  {elemPrev n hn, elemLast n hn} := by
                refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
                obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj1
                have hu_lt := u.isLt
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                  elemPrev_def, elemLast_def] at hj2
                omega
              have hge_n2 : n - 2 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), cInitOnFin cInit j := by
                rw [huniv_eq, Finset.sum_union hdisj_u, Finset.sum_image]
                · have h1 : n - 2 ≤ ∑ u₀ : Fin (n - 2), cInitOnFin cInit ⟨u₀.val, by omega⟩ := by
                    calc n - 2 = ∑ _u₀ : Fin (n - 2), (1 : ℕ) := by simp
                      _ ≤ ∑ u₀ : Fin (n - 2), cInitOnFin cInit ⟨u₀.val, by omega⟩ :=
                        Finset.sum_le_sum fun u₀ _ ↦ by
                          simp only [cInitOnFin_def, u₀.isLt, ↓reduceDIte]
                          exact hcInit u₀
                  omega
                · intro a _ b _ h; exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)
              omega
            have htot_le : x.totalWeight ≤ k := by omega
            have hw_le : x.weight Cp ≤ k :=
              (Finset.single_le_sum (f := x.weight) (fun _ _ ↦ Nat.zero_le _) hCp_cyc).trans htot_le
            have hprop : IsProperlyPanhandleWeighted hn cInit x Cp := by
              rw [isProperlyPanhandleWeighted_def]; omega
            exact ⟨fun h ↦ absurd hprop h.2, fun h ↦ absurd hprop h⟩
          · simp [Nat.pos_of_ne_zero hm0]
        · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm_pos, h⟩⟩
      simp_rw [hpos_m_iff]
      by_cases hother : ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
          x.weight C < ∑ j ∈ C, cInitOnFin cInit j
      · rw [ite_eq_left hother, ite_eq_left hother]
        have hother_iff :
            (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
              IsProperlyPanhandleWeighted hn cInit x C) := fun C _ hnp hnl ↦ by
          have hClt : ∀ j ∈ C, j.val < n - 2 := fun j hjC ↦ by
            have h1 : j ≠ elemPrev n hn := fun h ↦ hnp (h ▸ hjC)
            have h2 : j ≠ elemLast n hn := fun h ↦ hnl (h ▸ hjC)
            have := j.isLt
            simp only [ne_eq, Fin.ext_iff, elemPrev_def, elemLast_def] at h1 h2
            omega
          simp [isProperlyPanhandleWeighted_def, panhandleCycleCap_def, hnp, hnl, hother C ‹_› hClt]
        by_cases hsame : Cp = Cl
        · rw [ite_eq_left hsame]
          have hne_f : ¬ (Cp ≠ Cl) := not_not.mpr hsame
          have hnot_s2 : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
              IsProperlyPanhandleWeighted hn cInit x C) ∧
              Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
              x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hne_f h.2.1
          dsimp only [Cp, Cl] at hnot_s2
          rw [ite_eq_right (fun h ↦ hne_f h.2.1), ite_eq_right (fun h ↦ hne_f h.2.1),
            ite_eq_right hnot_s2]
          by_cases himp : ¬ IsProperlyPanhandleWeighted hn cInit x Cp
          · have hnot_comp : ¬ IsPanhandleCompatible hn cInit x := fun h ↦ himp (h Cp hCp_cyc)
            have himp' :
                ¬ IsProperlyPanhandleWeighted hn cInit x
                  (permCycleOfElem x.perm (elemPrev n hn)) := himp
            rw [ite_eq_left himp', ite_eq_right hnot_comp]; ring
          · have hcomp : IsPanhandleCompatible hn cInit x := fun C hcC ↦ by
              by_cases h1 : elemPrev n hn ∈ C
              · rw [eq_permCycleOfElem_of_mem hcC h1]; exact not_not.mp himp
              · by_cases h2 : elemLast n hn ∈ C
                · rw [eq_permCycleOfElem_of_mem hcC h2]
                  change IsProperlyPanhandleWeighted hn cInit x Cl
                  rw [← hsame]; exact not_not.mp himp
                · exact hother_iff C hcC h1 h2
            have himp' :
                ¬ ¬ IsProperlyPanhandleWeighted hn cInit x
                  (permCycleOfElem x.perm (elemPrev n hn)) := himp
            rw [ite_eq_right himp', ite_eq_left hcomp]; ring
        · rw [ite_eq_right hsame]
          by_cases himp_p : ¬ IsProperlyPanhandleWeighted hn cInit x Cp
          · have hnot_comp : ¬ IsPanhandleCompatible hn cInit x := fun h ↦ himp_p (h Cp hCp_cyc)
            have hc_prev :
                (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp :=
              ⟨hother, hsame, himp_p⟩
            dsimp only [Cp, Cl] at hc_prev
            by_cases hle_l : ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl
            · have hc_pair :
                  ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl := ⟨himp_p, hle_l⟩
              dsimp only [Cp, Cl] at hc_pair
              by_cases himp_l : ¬ IsProperlyPanhandleWeighted hn cInit x Cl
              · have hc_last :
                    (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                      x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cl :=
                  ⟨hother, hsame, himp_l⟩
                have hne_eq : x.weight Cl ≠ ∑ j ∈ Cl, cInitOnFin cInit j := by
                  rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cl] at himp_l; omega
                have hnot_s2 : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
                    IsProperlyPanhandleWeighted hn cInit x C) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hne_eq h.2.2.2
                dsimp only [Cp, Cl] at hc_last hnot_s2
                rw [ite_eq_left hc_prev, ite_eq_left hc_last, ite_eq_left hc_pair,
                  ite_eq_right hnot_comp, ite_eq_right hnot_s2]; ring
              · have hc_last : ¬ ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                    x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cl) :=
                  fun h ↦ himp_l h.2.2
                have heq_l : x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j := by
                  rw [isProperlyPanhandleWeighted_def, not_lt, hcap_Cl] at himp_l; omega
                have h_no_prev : ∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
                    IsProperlyPanhandleWeighted hn cInit x C := fun C hcC hnp ↦ by
                  by_cases hnl : elemLast n hn ∈ C
                  · rw [eq_permCycleOfElem_of_mem hcC hnl]; exact not_not.mp himp_l
                  · exact hother_iff C hcC hnp hnl
                have hs2_yes : (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
                    IsProperlyPanhandleWeighted hn cInit x C) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j :=
                  ⟨h_no_prev, hsame, himp_p, heq_l⟩
                dsimp only [Cp, Cl] at hc_last hs2_yes
                rw [ite_eq_left hc_prev, ite_eq_right hc_last, ite_eq_left hc_pair,
                  ite_eq_right hnot_comp, ite_eq_left hs2_yes]; ring
            · have hprop_l : IsProperlyPanhandleWeighted hn cInit x Cl := by
                rw [isProperlyPanhandleWeighted_def, hcap_Cl]; omega
              have hc_last : ¬ ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cl) :=
                fun h ↦ h.2.2 hprop_l
              have hc_pair : ¬ (¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl) :=
                fun h ↦ hle_l h.2
              have hne_eq : x.weight Cl ≠ ∑ j ∈ Cl, cInitOnFin cInit j := by omega
              have hnot_s2 : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
                  IsProperlyPanhandleWeighted hn cInit x C) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hne_eq h.2.2.2
              dsimp only [Cp, Cl] at hc_last hc_pair hnot_s2
              rw [ite_eq_left hc_prev, ite_eq_right hc_last, ite_eq_right hc_pair,
                ite_eq_right hnot_comp, ite_eq_right hnot_s2]; ring
          · have hc_prev : ¬ ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp) :=
              fun h ↦ himp_p h.2.2
            have hc_pair : ¬ (¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl) :=
              fun h ↦ himp_p h.1
            have hnot_s2 : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
                IsProperlyPanhandleWeighted hn cInit x C) ∧
                Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j) :=
              fun h ↦ himp_p h.2.2.1
            dsimp only [Cp, Cl] at hc_prev hc_pair hnot_s2
            by_cases himp_l : ¬ IsProperlyPanhandleWeighted hn cInit x Cl
            · have hnot_comp : ¬ IsPanhandleCompatible hn cInit x := fun h ↦ himp_l (h Cl hCl_cyc)
              have hc_last :
                  (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                    x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cl :=
                ⟨hother, hsame, himp_l⟩
              dsimp only [Cp, Cl] at hc_last
              rw [ite_eq_right hc_prev, ite_eq_left hc_last, ite_eq_right hc_pair,
                ite_eq_right hnot_comp, ite_eq_right hnot_s2]; ring
            · have hcomp : IsPanhandleCompatible hn cInit x := fun C hcC ↦ by
                by_cases h1 : elemPrev n hn ∈ C
                · rw [eq_permCycleOfElem_of_mem hcC h1]; exact not_not.mp himp_p
                · by_cases h2 : elemLast n hn ∈ C
                  · rw [eq_permCycleOfElem_of_mem hcC h2]; exact not_not.mp himp_l
                  · exact hother_iff C hcC h1 h2
              have hc_last : ¬ ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cl) :=
                fun h ↦ himp_l h.2.2
              dsimp only [Cp, Cl] at hc_last
              rw [ite_eq_right hc_prev, ite_eq_right hc_last, ite_eq_right hc_pair,
                ite_eq_left hcomp, ite_eq_right hnot_s2]; ring
      · rw [ite_eq_right hother, ite_eq_right hother]
        have hnot_comp : ¬ IsPanhandleCompatible hn cInit x := by
          intro hcomp; apply hother; intro C hcC hClt
          have h1 : elemPrev n hn ∉ C := fun h ↦ by have := hClt _ h; simp [elemPrev_def] at this
          have h2 : elemLast n hn ∉ C := fun h ↦ by
            have := hClt _ h; simp [elemLast_def] at this; omega
          simpa [isProperlyPanhandleWeighted_def, panhandleCycleCap_def, h1, h2] using hcomp C hcC
        have hnot_s2 : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C →
            IsProperlyPanhandleWeighted hn cInit x C) ∧
            Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
            x.weight Cl = ∑ j ∈ Cl, cInitOnFin cInit j) := by
          rintro ⟨h1, _, _, _⟩; apply hother; intro C hcC hClt
          have hnp : elemPrev n hn ∉ C := fun h ↦ by have := hClt _ h; simp [elemPrev_def] at this
          have hnl : elemLast n hn ∉ C := fun h ↦ by
            have := hClt _ h; simp [elemLast_def] at this; omega
          simpa [isProperlyPanhandleWeighted_def, panhandleCycleCap_def, hnp, hnl] using
            h1 C hcC hnp
        rw [ite_eq_right (fun h ↦ hother h.1), ite_eq_right (fun h ↦ hother h.1),
          ite_eq_right hnot_comp, ite_eq_right hnot_s2]; ring
    · have hm0 : m = 0 := by omega
      obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
      have horb : TauCeti.orbitCount x.perm = 1 :=
        (card_permCycles_eq_orbitCount x.perm).symm.trans (hcyc.trans (by omega))
      have hcard1 : #(permCycles x.perm) = 1 := by omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
      have hbu := biUnion_permCycles x.perm
      simp only [hc₀, Finset.singleton_biUnion, id_eq] at hbu
      have hother : ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
          x.weight C < ∑ j ∈ C, cInitOnFin cInit j := fun C hcC hClt ↦ by
        have hC_univ : C = Finset.univ := (Finset.mem_singleton.mp (hc₀ ▸ hcC)).trans hbu
        have := hClt ⟨n - 1, by omega⟩ (hC_univ ▸ Finset.mem_univ _)
        dsimp at this; omega
      have hsame : Cp = Cl :=
        (Finset.mem_singleton.mp (hc₀ ▸ hCp_cyc)).trans
          (Finset.mem_singleton.mp (hc₀ ▸ hCl_cyc)).symm
      have hne_f : ¬ (Cp ≠ Cl) := not_not.mpr hsame
      rw [ite_eq_right hcase, ite_eq_left hother, ite_eq_left hother, ite_eq_left hsame,
        ite_eq_right (fun h ↦ hne_f h.2.1), ite_eq_right (fun h ↦ hne_f h.2.1),
        ite_eq_right (fun h ↦ by rw [hm0] at h; exact Nat.not_lt_zero 0 h.1),
        ite_eq_right (fun h ↦ hne_f h.2.1)]
      ring
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero := LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_zero k hn c
    dsimp only at hzero
    rw [hcInit_eq, hcLast_eq] at hzero
    rw [hzero]
    have hS3_0 : panhandleS3 k hn cInit 0 = ∅ := by
      ext x
      simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff, Finset.notMem_empty,
        iff_false, not_and]
      intro hcyc _ _ _
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hpos : 0 < #(permCycles x.perm) := permCycles_pos x.perm
      have := hcyc.1
      omega
    have hS4_0 : panhandleS4 k hn cInit 0 = ∅ := by simp [panhandleS4_def]
    rw [← ha1] at hS12
    simp only [hS3_0, hS4_0, Finset.card_empty, Nat.add_zero, Int.ofNat_zero]
    have h12_real := (congr_arg (Int.cast (R := ℝ)) hS12).trans
      (Int.cast_add (R := ℝ) (#(panhandleS1 k hn cInit 0) : ℤ) (#(panhandleS2 k hn cInit 0) : ℤ))
    convert h12_real using 1
    · simp only [pow_zero, Nat.sub_zero, one_mul]
    · push_cast; ring
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_le : m ≤ n - 1 := by omega
    have hpos :=
      LatticePolytope.factorial_mul_coeff_panhandleMultiHypersimplexEhrPoly_of_pos
        k hn hm_pos hm_le c
    rw [hcInit_eq, hcLast_eq] at hpos
    rw [hpos]
    have hm1_lt : m - 1 < n := by omega
    have hm1_succ : m - 1 + 1 = m := by omega
    have hS34 :
        (-(1 : ℤ)) *
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
              elemSymmInterval (n - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
        (1 : ℤ) *
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
              elemSymmInterval (n - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) =
        -((#(panhandleS3 k hn cInit m) : ℤ) + (#(panhandleS4 k hn cInit m) : ℤ)) := by
      have h4 := ha_prev hm1_lt
      have h5 := ha_pair hm1_lt
      rw [show n - 1 - (m - 1) = n - m by omega, hm1_succ] at h4 h5
      rw [h4, h5]
      have hS3_sum : (#(panhandleS3 k hn cInit m) : ℤ) =
          ∑ x ∈ cowpOfTypeFinset n m k,
            if (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                  IsProperlyPanhandleWeighted hn cInit x C) ∧
               permCycleOfElem x.perm (elemPrev n hn) ≠ permCycleOfElem x.perm (elemLast n hn) ∧
               ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
               x.weight (permCycleOfElem x.perm (elemLast n hn)) <
                 ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin cInit j then
              (1 : ℤ) else 0 := by
        simp only [panhandleS3_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> rfl
      have hS4_sum : (#(panhandleS4 k hn cInit m) : ℤ) =
          ∑ x ∈ cowpOfTypeFinset n m k,
            if 1 < m ∧
               permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) ∧
               ¬ IsProperlyPanhandleWeighted hn cInit x (permCycleOfElem x.perm (elemPrev n hn)) ∧
               (∀ C ∈ permCycles x.perm, C ≠ permCycleOfElem x.perm (elemPrev n hn) →
                 IsProperlyPanhandleWeighted hn cInit x C) then
              (1 : ℤ) else 0 := by
        by_cases hm1 : 1 < m
        · rw [panhandleS4_def, ite_eq_left hm1, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [eq_true hm1, true_and]
          split_ifs <;> rfl
        · rw [panhandleS4_def, ite_eq_right hm1, Finset.card_empty, Nat.cast_zero]
          symm
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          simp [hm1]
      have hpos_iff : 0 < m - 1 ↔ 1 < m := by omega
      simp only [hS3_sum, hS4_sum, hpos_iff, neg_one_mul, one_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      let Cp := permCycleOfElem x.perm (elemPrev n hn)
      let Cl := permCycleOfElem x.perm (elemLast n hn)
      by_cases hm1 : 1 < m
      · simp only [eq_true hm1, true_and]
        by_cases hother : ∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
            x.weight C < ∑ j ∈ C, cInitOnFin cInit j
        · rw [ite_eq_left hother]
          have hother_iff :
              (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                IsProperlyPanhandleWeighted hn cInit x C) := fun C _ hnp hnl ↦ by
            have hClt : ∀ j ∈ C, j.val < n - 2 := fun j hjC ↦ by
              have h1 : j ≠ elemPrev n hn := fun h ↦ hnp (h ▸ hjC)
              have h2 : j ≠ elemLast n hn := fun h ↦ hnl (h ▸ hjC)
              have := j.isLt
              simp only [ne_eq, Fin.ext_iff, elemPrev_def, elemLast_def] at h1 h2
              omega
            simp [isProperlyPanhandleWeighted_def, panhandleCycleCap_def, hnp, hnl,
              hother C ‹_› hClt]
          by_cases hsame : Cp = Cl
          · rw [ite_eq_left hsame]
            have hne_f : ¬ (Cp ≠ Cl) := not_not.mpr hsame
            rw [ite_eq_right (fun h ↦ hne_f h.2.1)]
            by_cases himp : ¬ IsProperlyPanhandleWeighted hn cInit x Cp
            · have hrest_prop : ∀ C ∈ permCycles x.perm, C ≠ Cp →
                  IsProperlyPanhandleWeighted hn cInit x C := fun C hcC hneC ↦ by
                have hnp : elemPrev n hn ∉ C := fun h ↦ hneC (eq_permCycleOfElem_of_mem hcC h)
                have hnl : elemLast n hn ∉ C := fun h ↦
                  hneC ((eq_permCycleOfElem_of_mem hcC h).trans hsame.symm)
                exact hother_iff C hcC hnp hnl
              have hs3_no : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                  IsProperlyPanhandleWeighted hn cInit x C) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hne_f h.2.1
              have hs4_yes : Cp = Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  (∀ C ∈ permCycles x.perm, C ≠ Cp → IsProperlyPanhandleWeighted hn cInit x C) :=
                ⟨hsame, himp, hrest_prop⟩
              dsimp only [Cp, Cl] at hs3_no hs4_yes
              rw [ite_eq_left himp, ite_eq_right hs3_no, ite_eq_left hs4_yes]; ring
            · have hs3_no : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                  IsProperlyPanhandleWeighted hn cInit x C) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hne_f h.2.1
              have hs4_no : ¬ (Cp = Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  (∀ C ∈ permCycles x.perm, C ≠ Cp → IsProperlyPanhandleWeighted hn cInit x C)) :=
                fun h ↦ himp h.2.1
              dsimp only [Cp, Cl] at hs3_no hs4_no
              rw [ite_eq_right himp, ite_eq_right hs3_no, ite_eq_right hs4_no]; ring
          · rw [ite_eq_right hsame]
            have hs4_no : ¬ (Cp = Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                (∀ C ∈ permCycles x.perm, C ≠ Cp → IsProperlyPanhandleWeighted hn cInit x C)) :=
              fun h ↦ hsame h.1
            dsimp only [Cp, Cl] at hs4_no
            by_cases himp_p : ¬ IsProperlyPanhandleWeighted hn cInit x Cp
            · by_cases hle_l : ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl
              · have hnot_lt : ¬ (x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) := not_lt.mpr hle_l
                have hc_prev :
                    (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                      x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp :=
                  ⟨hother, hsame, himp_p⟩
                have hc_pair :
                    ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl := ⟨himp_p, hle_l⟩
                have hs3_no : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                    IsProperlyPanhandleWeighted hn cInit x C) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hnot_lt h.2.2.2
                dsimp only [Cp, Cl] at hc_prev hc_pair hs3_no
                rw [ite_eq_left hc_prev, ite_eq_left hc_pair, ite_eq_right hs3_no,
                  ite_eq_right hs4_no]; ring
              · have hlt_l : x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j := not_le.mp hle_l
                have hc_prev :
                    (∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                      x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp :=
                  ⟨hother, hsame, himp_p⟩
                have hc_pair : ¬ (¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl) := fun h ↦ hle_l h.2
                have hs3_yes : (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                    IsProperlyPanhandleWeighted hn cInit x C) ∧
                    Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                    x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j :=
                  ⟨hother_iff, hsame, himp_p, hlt_l⟩
                dsimp only [Cp, Cl] at hc_prev hc_pair hs3_yes
                rw [ite_eq_left hc_prev, ite_eq_right hc_pair, ite_eq_left hs3_yes,
                  ite_eq_right hs4_no]; ring
            · have hc_prev : ¬ ((∀ C ∈ permCycles x.perm, (∀ j ∈ C, j.val < n - 2) →
                  x.weight C < ∑ j ∈ C, cInitOnFin cInit j) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp) :=
                fun h ↦ himp_p h.2.2
              have hc_pair : ¬ (¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  ∑ j ∈ Cl, cInitOnFin cInit j ≤ x.weight Cl) :=
                fun h ↦ himp_p h.1
              have hs3_no : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
                  IsProperlyPanhandleWeighted hn cInit x C) ∧
                  Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                  x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) :=
                fun h ↦ himp_p h.2.2.1
              dsimp only [Cp, Cl] at hc_prev hc_pair hs3_no
              rw [ite_eq_right hc_prev, ite_eq_right hc_pair, ite_eq_right hs3_no,
                ite_eq_right hs4_no]; ring
        · rw [ite_eq_right hother]
          have hnot_other : ¬ (∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
              IsProperlyPanhandleWeighted hn cInit x C) := by
            intro h1; apply hother; intro C hcC hClt
            have hnp : elemPrev n hn ∉ C := fun h ↦ by have := hClt _ h; simp [elemPrev_def] at this
            have hnl : elemLast n hn ∉ C := fun h ↦ by
              have := hClt _ h; simp [elemLast_def] at this; omega
            simpa [isProperlyPanhandleWeighted_def, panhandleCycleCap_def, hnp, hnl] using
              h1 C hcC hnp hnl
          have hs3_no : ¬ ((∀ C ∈ permCycles x.perm, elemPrev n hn ∉ C → elemLast n hn ∉ C →
              IsProperlyPanhandleWeighted hn cInit x C) ∧
              Cp ≠ Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
              x.weight Cl < ∑ j ∈ Cl, cInitOnFin cInit j) := fun h ↦ hnot_other h.1
          dsimp only [Cp, Cl] at hs3_no
          by_cases hsame : Cp = Cl
          · have hnot_rest : ¬ (∀ C ∈ permCycles x.perm, C ≠ Cp →
                IsProperlyPanhandleWeighted hn cInit x C) := by
              intro h1; apply hnot_other; intro C hcC hnp hnl
              exact h1 C hcC (fun hCCp ↦ hnp (hCCp ▸ self_mem_permCycleOfElem x.perm _))
            have hs4_no : ¬ (Cp = Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                (∀ C ∈ permCycles x.perm, C ≠ Cp → IsProperlyPanhandleWeighted hn cInit x C)) :=
              fun h ↦ hnot_rest h.2.2
            dsimp only [Cp, Cl] at hs4_no
            rw [ite_eq_right (fun h ↦ hother h.1), ite_eq_right hs3_no, ite_eq_right hs4_no]; ring
          · have hs4_no : ¬ (Cp = Cl ∧ ¬ IsProperlyPanhandleWeighted hn cInit x Cp ∧
                (∀ C ∈ permCycles x.perm, C ≠ Cp → IsProperlyPanhandleWeighted hn cInit x C)) :=
              fun h ↦ hsame h.1
            dsimp only [Cp, Cl] at hs4_no
            rw [ite_eq_right (fun h ↦ hother h.1), ite_eq_right hs3_no, ite_eq_right hs4_no]; ring
      · have hm1_eq : m = 1 := by omega
        obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
        have horb : TauCeti.orbitCount x.perm = 1 :=
          (card_permCycles_eq_orbitCount x.perm).symm.trans (hcyc.trans hm1_eq)
        have hcard1 : #(permCycles x.perm) = 1 := by omega
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
        have hsame : Cp = Cl :=
          (Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)).trans
            (Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)).symm
        dsimp only [Cp, Cl] at hsame
        simp [hm1, hsame]
    have htotal_int :
        ((∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
          (-2) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
          (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
              elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
          (-(1 : ℤ)) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
              elemSymmInterval (n - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ)) +
          (1 : ℤ) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
              elemSymmInterval (n - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
              (subsetWeightCount cInit i v : ℤ))) =
        ((#(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) : ℕ) : ℤ) -
          ((#(panhandleS3 k hn cInit m) + #(panhandleS4 k hn cInit m) : ℕ) : ℤ) := by
      calc _ = ((∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
                ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
                  elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
                  (subsetWeightCount cInit i v : ℤ)) +
              (-2) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
                ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
                  elemSymmInterval (n - 1 - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
                  (subsetWeightCount cInit i v : ℤ)) +
              (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
                ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ m *
                  elemSymmInterval (n - 1 - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
                  (subsetWeightCount cInit i v : ℤ))) +
            ((-(1 : ℤ)) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
                ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
                  elemSymmInterval (n - m) (-(i : ℤ)) ((n : ℤ) - 2 - (i : ℤ)) *
                  (subsetWeightCount cInit i v : ℤ)) +
              (1 : ℤ) * (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
                ∑ v ∈ Finset.range (k - 1), ((k - v - 1 : ℕ) : ℤ) ^ (m - 1) *
                  elemSymmInterval (n - m) (-(i : ℤ) - 1) ((n : ℤ) - 3 - (i : ℤ)) *
                  (subsetWeightCount cInit i v : ℤ))) := by ring
        _ = ((#(panhandleS1 k hn cInit m) : ℤ) + (#(panhandleS2 k hn cInit m) : ℤ)) +
              (-((#(panhandleS3 k hn cInit m) : ℤ) + (#(panhandleS4 k hn cInit m) : ℤ))) := by
            rw [ha1, hS12, hS34]
        _ = ((#(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) : ℕ) : ℤ) -
              ((#(panhandleS3 k hn cInit m) + #(panhandleS4 k hn cInit m) : ℕ) : ℤ) := by
            push_cast; ring
    have htotal_real := (congr_arg (Int.cast (R := ℝ)) htotal_int).trans
      (Int.cast_sub (R := ℝ)
        ((#(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) : ℕ) : ℤ)
        ((#(panhandleS3 k hn cInit m) + #(panhandleS4 k hn cInit m) : ℕ) : ℤ))
    convert htotal_real using 1

/-- `panhandleS1 k hn cInit m` and `panhandleS2 k hn cInit m` are disjoint whenever `k < n - 1` or
`0 < m`, or when `m = 0` (since `panhandleS2` requires `elemPrev` and `elemLast` to lie in
distinct cycles). -/
theorem disjoint_panhandleS1_panhandleS2
    (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Disjoint (panhandleS1 k hn cInit m) (panhandleS2 k hn cInit m) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  simp only [panhandleS2_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx2
  obtain ⟨⟨hcyc, _⟩, _, hne, hnot_prev, _⟩ := hx2
  by_cases hm0 : m = 0
  · subst hm0
    have hcard1 : #(permCycles x.perm) = 1 := hcyc
    obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hcard1
    have hp : permCycleOfElem x.perm (elemPrev n hn) = C₀ :=
      Finset.mem_singleton.mp (hC₀ ▸ permCycleOfElem_mem_permCycles _ _)
    have hl : permCycleOfElem x.perm (elemLast n hn) = C₀ :=
      Finset.mem_singleton.mp (hC₀ ▸ permCycleOfElem_mem_permCycles _ _)
    exact hne (hp.trans hl.symm)
  · simp only [panhandleS1_def, ite_eq_left (Or.inr (Nat.pos_of_ne_zero hm0)),
      Finset.mem_filter] at hx1
    exact hnot_prev (hx1.2 _ (permCycleOfElem_mem_permCycles _ _))

/-- `panhandleS3 k hn cInit m` and `panhandleS4 k hn cInit m` are always disjoint (since elements
of `S₃` place `elemPrev` and `elemLast` in distinct cycles, whereas elements of `S₄` place them in
the same cycle). -/
theorem disjoint_panhandleS3_panhandleS4
    (k : ℕ) {n : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (m : ℕ) :
    Disjoint (panhandleS3 k hn cInit m) (panhandleS4 k hn cInit m) := by
  refine Finset.disjoint_left.mpr fun x hx3 hx4 ↦ ?_
  simp only [panhandleS3_def, Finset.mem_filter] at hx3
  simp only [panhandleS4_def] at hx4
  split_ifs at hx4 with hm1
  · simp only [Finset.mem_filter] at hx4
    exact hx3.2.2.1 hx4.2.1
  · exact Finset.notMem_empty x hx4

/-- Union-cardinality form of the signed panhandle Ehrhart coefficient formula:
`((n - 1)! : ℝ) * [t^m] ehr(Δ_{k, (1^(n-2), 2), (c₁, …, c_{n-2}, 1)}, t) =
#(S₁ ∪ S₂) - #(S₃ ∪ S₄)`. -/
theorem factorial_mul_coeff_panhandle_eq_sub_union
    (k : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hm : m < n)
    (cInit : Fin (n - 2) → ℕ) (hcInit : ∀ u, 1 ≤ cInit u)
    (hk_le : k ≤ 1 + ∑ u : Fin (n - 2), cInit u) :
    ((n - 1).factorial : ℝ) *
        (LatticePolytope.panhandleMultiHypersimplexEhrPoly k n (extendPanhandleC cInit)).coeff
          m =
      ((#(panhandleS1 k hn cInit m ∪ panhandleS2 k hn cInit m) : ℕ) : ℝ) -
        ((#(panhandleS3 k hn cInit m ∪ panhandleS4 k hn cInit m) : ℕ) : ℝ) := by
  rw [factorial_mul_coeff_panhandle_eq_sub k hn hk0 hm cInit hcInit hk_le,
    Finset.card_union_of_disjoint (disjoint_panhandleS1_panhandleS2 k hn cInit m),
    Finset.card_union_of_disjoint (disjoint_panhandleS3_panhandleS4 k hn cInit m)]
  push_cast; rfl

/-- Arbitrary-Ehrhart-polynomial form: any polynomial `p : ℝ[X]` that evaluates to the Ehrhart
count `ehrCount (weightedMultiHypersimplex k (panhandleBlockSizes n) (extendPanhandleC cInit))`
at all `t : ℕ` has `((n - 1)! : ℝ) * p.coeff m = (#S₁ + #S₂) - (#S₃ + #S₄) =
#(S₁ ∪ S₂) - #(S₃ ∪ S₄)`. -/
theorem factorial_mul_coeff_eq_sub_of_eval_eq_ehrCount
    {p : ℝ[X]} (k : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hm : m < n)
    (cInit : Fin (n - 2) → ℕ) (hcInit : ∀ u, 1 ≤ cInit u)
    (hk_le : k ≤ 1 + ∑ u : Fin (n - 2), cInit u)
    (hp : ∀ t : ℕ, p.eval (t : ℝ) =
      (LatticePolytope.ehrCount
        (LatticePolytope.weightedMultiHypersimplex (n := n) k
          (LatticePolytope.panhandleBlockSizes n) (extendPanhandleC cInit)) t : ℝ)) :
    ((n - 1).factorial : ℝ) * p.coeff m =
      (((#(panhandleS1 k hn cInit m) + #(panhandleS2 k hn cInit m) : ℕ) : ℤ) -
        ((#(panhandleS3 k hn cInit m) + #(panhandleS4 k hn cInit m) : ℕ) : ℤ) : ℝ) ∧
    ((n - 1).factorial : ℝ) * p.coeff m =
      ((#(panhandleS1 k hn cInit m ∪ panhandleS2 k hn cInit m) : ℕ) : ℝ) -
        ((#(panhandleS3 k hn cInit m ∪ panhandleS4 k hn cInit m) : ℕ) : ℝ) := by
  have hc_pos : ∀ i : Fin (n - 1), 1 ≤ extendPanhandleC cInit i := fun i ↦ by
    by_cases hi : i.val < n - 2
    · rw [extendPanhandleC_def, dite_eq_left hi]; exact hcInit ⟨i.val, hi⟩
    · rw [extendPanhandleC_def, dite_eq_right hi]
  have hsum_c : ∑ i : Fin (n - 1), extendPanhandleC cInit i =
      1 + ∑ u : Fin (n - 2), cInit u := by
    have hsplit := Fin.sum_univ_castSucc
      (f := fun i : Fin ((n - 2) + 1) ↦ extendPanhandleC cInit ⟨i.val, by omega⟩)
    have hreidx : ∑ i : Fin (n - 1), extendPanhandleC cInit i =
        ∑ i : Fin ((n - 2) + 1), extendPanhandleC cInit ⟨i.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
    rw [hreidx, hsplit]
    have hinit : ∑ i : Fin (n - 2), extendPanhandleC cInit ⟨(Fin.castSucc i).val, by omega⟩ =
        ∑ u : Fin (n - 2), cInit u :=
      Finset.sum_congr rfl fun u _ ↦ extendPanhandleC_of_lt hn cInit u
    have hlast : extendPanhandleC cInit ⟨(Fin.last (n - 2)).val, by omega⟩ = 1 :=
      extendPanhandleC_last hn cInit
    rw [hinit, hlast, add_comm]
  have hp_eq : p = LatticePolytope.panhandleMultiHypersimplexEhrPoly k n
      (extendPanhandleC cInit) := by
    have hsub : p - LatticePolytope.panhandleMultiHypersimplexEhrPoly k n
        (extendPanhandleC cInit) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
      refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨t, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, hp,
        LatticePolytope.eval_panhandleMultiHypersimplexEhrPoly_eq_ehrCount hn hk0 hc_pos
          (hsum_c ▸ hk_le) t, sub_self]
    exact sub_eq_zero.mp hsub
  rw [hp_eq]
  exact ⟨factorial_mul_coeff_panhandle_eq_sub k hn hk0 hm cInit hcInit hk_le,
    factorial_mul_coeff_panhandle_eq_sub_union k hn hk0 hm cInit hcInit hk_le⟩

end MainTheorem

end Combinatorics

end Papers.arxiv_2303_04113
