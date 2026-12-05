module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08321.SymmetricInverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Degenerate Witnesses and Sharpness Examples

Joint-hypothesis non-vacuity witnesses for the main definitions and theorems of
Rystsov and Szykuła, *Reset thresholds of transformation monoids* (`arXiv:2309.08321`),
together with a sharpness witness showing that the standing assumption `|S| > 2` is necessary
for Proposition 12 under congruence-based primitivity.

## Main results

- `witness_weaklySingular_primitive_fin3`: a concrete 3-state weakly singular automaton with
  primitive cyclic permutation group `C_3` (proper subgroup of `S_3`) jointly satisfying
  Theorems 7, 9, 11, 13, Proposition 12, Corollaries 10 and 14, and Theorem 16.
- `witness_onePoint_nonsimple_fin4`: a concrete 4-state non-simple one-point singular (kernel
  type `(3, 1)`) paired with a primitive permutation group (`S_4`), jointly satisfying
  Theorems 9, 13, Lemma 15, and Theorem 16.
- `witness_theorem17_fin4`: concrete instantiation of Theorem 17 at `n = 4` giving
  `rt(R_4) = rt(I_3(Fin 3)) = 6`.
- `sharpness_prop12_card_two`: on `Fin 2`, the trivial permutation group `⊥` satisfies
  `IsPrimitivePermGroup ⊥` yet is not transitive, confirming sharpness of `2 < |S|` in
  Proposition 12.
-/

public section

namespace Papers.arxiv_2309_08321

/-- Simple singular on `Fin 3` merging `0` and `1` to `0` and fixing `2`. -/
def cerny3Singular : Transform (Fin 3) :=
  ofFun fun s ↦ if s = 1 then 0 else s

/-- Cyclic shift `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3` generating the primitive group `C_3`. -/
def cerny3Cycle : Transform (Fin 3) :=
  ofFun fun s ↦ s + 1

/-- The 3-state Černý automaton `(Fin 3, {cerny3Singular, cerny3Cycle})`. -/
def cerny3Automaton : MonoidalAutomaton (Fin 3) :=
  ⟨insert cerny3Singular {cerny3Cycle}⟩

/-- Joint-hypothesis non-vacuity witness for Theorems 7, 9, 11, 13, Proposition 12,
Corollaries 10 and 14, and Theorem 16 on `Fin 3` with proper primitive subgroup `C_3`. -/
theorem witness_weaklySingular_primitive_fin3 :
    2 < Nat.card (Fin 3) ∧
      IsWeaklySingularAutomaton cerny3Automaton cerny3Singular {cerny3Cycle} ∧
      IsPrimitivePermGroup (Submonoid.closure ({cerny3Cycle} : Set (Transform (Fin 3)))) ∧
      IsCompletelyReachable cerny3Automaton ∧
      resetThreshold cerny3Automaton ≤ 2 * (Nat.card (Fin 3) - 1) * (Nat.card (Fin 3) - 2) + 1 ∧
      monoidResetThreshold cerny3Automaton.transitionMonoid ≤
        2 * (Nat.card (Fin 3) - 1) * (Nat.card (Fin 3) - 2) + 1 := by
  have hcard : 2 < Nat.card (Fin 3) := by rw [Nat.card_fin]; omega
  have hcycle_perm : IsPermutation cerny3Cycle := by
    rw [isPermutation_iff]
    constructor
    · intro a b hab
      simp only [cerny3Cycle, eval_ofFun] at hab
      exact add_right_cancel hab
    · intro b
      exact ⟨b - 1, by simp only [cerny3Cycle, eval_ofFun, sub_add_cancel]⟩
  have hY_perm : ∀ g ∈ ({cerny3Cycle} : Set (Transform (Fin 3))), IsPermutation g := by
    rintro g rfl
    exact hcycle_perm
  have hcoim : coimageSet cerny3Singular = {1} := by
    ext y
    rw [mem_coimageSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      exact hy y (by simp only [cerny3Singular, eval_ofFun, hne, ↓reduceIte])
    · rintro rfl s hs
      simp only [cerny3Singular, eval_ofFun] at hs
      fin_cases s <;> simp at hs
  have hf_simple : IsSimpleSingular cerny3Singular := by
    rw [isSimpleSingular_iff, corank_eq_ncard_coimageSet, hcoim, Set.ncard_singleton]
  have hws : IsWeaklySingularAutomaton cerny3Automaton cerny3Singular {cerny3Cycle} :=
    isWeaklySingularAutomaton_iff.mpr ⟨hf_simple, hY_perm, rfl⟩
  have hC3_mem : cerny3Cycle ∈ Submonoid.closure ({cerny3Cycle} : Set (Transform (Fin 3))) :=
    Submonoid.subset_closure rfl
  have hprim : IsPrimitivePermGroup
      (Submonoid.closure ({cerny3Cycle} : Set (Transform (Fin 3)))) := by
    refine isPrimitivePermGroup_iff.mpr ⟨isPermSubmonoid_closure hY_perm, fun r hr ↦ ?_⟩
    obtain ⟨hreqv, hrG⟩ := isGroupCongruence_iff.mp hr
    have hstep3 : ∀ a b : Fin 3, r a b → r (a + 1) (b + 1) := fun a b hab ↦ by
      simpa only [cerny3Cycle, eval_ofFun] using hrG cerny3Cycle hC3_mem a b hab
    by_cases h01 : r 0 1
    · right
      have h12 : r 1 2 := hstep3 0 1 h01
      have h02 : r 0 2 := hreqv.trans h01 h12
      intro s t
      fin_cases s <;> fin_cases t
      · exact hreqv.refl 0
      · exact h01
      · exact h02
      · exact hreqv.symm h01
      · exact hreqv.refl 1
      · exact h12
      · exact hreqv.symm h02
      · exact hreqv.symm h12
      · exact hreqv.refl 2
    · by_cases h12 : r 1 2
      · exfalso
        have h20 : r 2 0 := hstep3 1 2 h12
        have h01' : r 0 1 := hstep3 2 0 h20
        exact h01 h01'
      · by_cases h02 : r 0 2
        · exfalso
          have h10 : r 1 0 := hstep3 0 2 h02
          exact h01 (hreqv.symm h10)
        · left
          intro s t
          constructor
          · intro hst
            fin_cases s <;> fin_cases t
            · rfl
            · exact absurd hst h01
            · exact absurd hst h02
            · exact absurd (hreqv.symm hst) h01
            · rfl
            · exact absurd hst h12
            · exact absurd (hreqv.symm hst) h02
            · exact absurd (hreqv.symm hst) h12
            · rfl
          · rintro rfl
            exact hreqv.refl s
  obtain ⟨hcr, hrt⟩ :=
    weaklySingular_primitive_completelyReachable_and_resetThreshold_le hcard hws hprim
  have hf_op : IsOnePointSingular cerny3Singular := isOnePointSingular_of_isSimpleSingular hf_simple
  have hf_rank : rank cerny3Singular = 2 := by
    have hrc := rank_add_corank cerny3Singular
    rw [isSimpleSingular_iff.mp hf_simple, Nat.card_fin] at hrc
    omega
  have hsr : maxSingularRank cerny3Automaton.transitionMonoid = 2 := by
    apply le_antisymm
    · refine maxSingularRank_le fun g _ hgsing ↦ ?_
      have hlt := isSingular_iff_rank_lt_card.mp hgsing
      rw [Nat.card_fin] at hlt
      omega
    · rw [← hf_rank]
      exact rank_le_maxSingularRank
        (Submonoid.subset_closure (Set.mem_insert cerny3Singular _))
        (isOnePointSingular_iff.mp hf_op).1
  have hG_le : Submonoid.closure ({cerny3Cycle} : Set (Transform (Fin 3))) ≤
      cerny3Automaton.transitionMonoid :=
    Submonoid.closure_mono (Set.subset_insert _ _)
  have hM_rt := (monoidResetThreshold_le_of_onePoint_and_primitive hcard
    ⟨cerny3Singular, Submonoid.subset_closure (Set.mem_insert _ _), hf_op, hf_rank.trans hsr.symm⟩
    ⟨Submonoid.closure {cerny3Cycle}, hG_le, hprim⟩).2
  exact ⟨hcard, hws, hprim, hcr, hrt, hM_rt⟩

/-- Non-simple one-point singular on `Fin 4` of kernel type `(3, 1)` sending `0, 1, 2 ↦ 0`
and fixing `3`. -/
def onePoint4Singular : Transform (Fin 4) :=
  ofFun fun s ↦ if s = 3 then 3 else 0

/-- 4-cycle `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` on `Fin 4`. -/
def cycle4 : Transform (Fin 4) :=
  ofFun fun s ↦ s + 1

/-- Transposition swapping `0` and `1` on `Fin 4`. -/
def swap4 : Transform (Fin 4) :=
  ofFun (Equiv.swap (0 : Fin 4) 1)

/-- Concrete non-simple one-point automaton on `Fin 4` with generators
`{onePoint4Singular, cycle4, swap4}`. -/
def onePoint4Automaton : MonoidalAutomaton (Fin 4) :=
  ⟨insert onePoint4Singular {cycle4, swap4}⟩

/-- Joint-hypothesis non-vacuity witness for non-simple one-point automata (kernel type `(3, 1)`):
jointly satisfies Lemma 4, Theorems 9 and 13, Lemma 15, and Theorem 16 on `Fin 4`. -/
theorem witness_onePoint_nonsimple_fin4 :
    2 < Nat.card (Fin 4) ∧
      IsOnePointAutomaton onePoint4Automaton onePoint4Singular {cycle4, swap4} ∧
      ¬ IsSimpleSingular onePoint4Singular ∧
      IsPrimitivePermGroup (Submonoid.closure ({cycle4, swap4} : Set (Transform (Fin 4)))) ∧
      resetThreshold onePoint4Automaton ≤
        2 * (Nat.card (Fin 4) - 1) * (Nat.card (Fin 4) - 2) + 1 ∧
      monoidResetThreshold onePoint4Automaton.transitionMonoid ≤
        2 * (Nat.card (Fin 4) - 1) * (Nat.card (Fin 4) - 2) + 1 := by
  have hcard : 2 < Nat.card (Fin 4) := by rw [Nat.card_fin]; omega
  have hc4_perm : IsPermutation cycle4 := by
    rw [isPermutation_iff]
    exact ⟨fun a b hab ↦ add_right_cancel (by simpa only [cycle4, eval_ofFun] using hab),
      fun b ↦ ⟨b - 1, by simp only [cycle4, eval_ofFun, sub_add_cancel]⟩⟩
  have hs4_perm : IsPermutation swap4 := by
    rw [isPermutation_iff]
    have heq : eval swap4 = ⇑(Equiv.swap (0 : Fin 4) 1) := funext fun s ↦ eval_ofFun _ s
    rw [heq]
    exact (Equiv.swap (0 : Fin 4) 1).bijective
  have hY_perm : ∀ g ∈ ({cycle4, swap4} : Set (Transform (Fin 4))), IsPermutation g := by
    rintro g (rfl | rfl)
    · exact hc4_perm
    · exact hs4_perm
  have hf_sing : IsSingular onePoint4Singular := by
    rw [isSingular_iff_exists_merge]
    refine ⟨0, 1, by decide, ?_⟩
    simp only [onePoint4Singular, eval_ofFun]
    decide
  have hf_op : IsOnePointSingular onePoint4Singular := by
    rw [isOnePointSingular_iff]
    refine ⟨hf_sing, 0, fun s t hst hne ↦ ?_⟩
    simp only [onePoint4Singular, eval_ofFun] at hst ⊢
    fin_cases s <;> fin_cases t <;> simp_all
  have him : imageSet onePoint4Singular = {0, 3} := by
    ext y
    rw [mem_imageSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩
      simp only [onePoint4Singular, eval_ofFun]
      fin_cases s <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp only [onePoint4Singular, eval_ofFun]; decide⟩
      · exact ⟨3, by simp only [onePoint4Singular, eval_ofFun]; decide⟩
  have hf_rank : rank onePoint4Singular = 2 := by
    rw [rank_eq_ncard_imageSet, him, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)]
  have hf_not_simple : ¬ IsSimpleSingular onePoint4Singular := by
    rw [isSimpleSingular_iff]
    have hrc := rank_add_corank onePoint4Singular
    rw [hf_rank, Nat.card_fin] at hrc
    omega
  have hop : IsOnePointAutomaton onePoint4Automaton onePoint4Singular {cycle4, swap4} :=
    isOnePointAutomaton_iff.mpr ⟨hf_op, hY_perm, rfl⟩
  have hc4_mem : cycle4 ∈ Submonoid.closure ({cycle4, swap4} : Set (Transform (Fin 4))) :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  have hs4_mem : swap4 ∈ Submonoid.closure ({cycle4, swap4} : Set (Transform (Fin 4))) :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hprim : IsPrimitivePermGroup
      (Submonoid.closure ({cycle4, swap4} : Set (Transform (Fin 4)))) := by
    refine isPrimitivePermGroup_iff.mpr ⟨isPermSubmonoid_closure hY_perm, fun r hr ↦ ?_⟩
    obtain ⟨hreqv, hrG⟩ := isGroupCongruence_iff.mp hr
    have hstep_c : ∀ a b : Fin 4, r a b → r (a + 1) (b + 1) := fun a b hab ↦ by
      simpa only [cycle4, eval_ofFun] using hrG cycle4 hc4_mem a b hab
    have hstep_s : ∀ a b : Fin 4, r a b →
        r (Equiv.swap (0 : Fin 4) 1 a) (Equiv.swap (0 : Fin 4) 1 b) := fun a b hab ↦ by
      simpa only [swap4, eval_ofFun] using hrG swap4 hs4_mem a b hab
    have huniv_of_01 : r 0 1 → ∀ s t : Fin 4, r s t := by
      intro h01
      have h12 : r 1 2 := hstep_c 0 1 h01
      have h23 : r 2 3 := hstep_c 1 2 h12
      have h02 : r 0 2 := hreqv.trans h01 h12
      have h03 : r 0 3 := hreqv.trans h02 h23
      have h13 : r 1 3 := hreqv.trans h12 h23
      intro s t
      fin_cases s <;> fin_cases t
      · exact hreqv.refl 0
      · exact h01
      · exact h02
      · exact h03
      · exact hreqv.symm h01
      · exact hreqv.refl 1
      · exact h12
      · exact h13
      · exact hreqv.symm h02
      · exact hreqv.symm h12
      · exact hreqv.refl 2
      · exact h23
      · exact hreqv.symm h03
      · exact hreqv.symm h13
      · exact hreqv.symm h23
      · exact hreqv.refl 3
    by_cases h01 : r 0 1
    · exact Or.inr (huniv_of_01 h01)
    · by_cases h12 : r 1 2
      · have h23 := hstep_c 1 2 h12
        have h30 := hstep_c 2 3 h23
        exact Or.inr (huniv_of_01 (hstep_c 3 0 h30))
      · by_cases h23 : r 2 3
        · have h30 := hstep_c 2 3 h23
          exact Or.inr (huniv_of_01 (hstep_c 3 0 h30))
        · by_cases h03 : r 0 3
          · exact Or.inr (huniv_of_01 (hreqv.symm (hstep_c 0 3 h03)))
          · by_cases h02 : r 0 2
            · have h12' : r 1 2 := by
                have := hstep_s 0 2 h02
                simpa only [Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0)
                    (by decide : (2 : Fin 4) ≠ 1)] using this
              exact absurd h12' h12
            · by_cases h13 : r 1 3
              · have h03' : r 0 3 := by
                  have := hstep_s 1 3 h13
                  simpa only [Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0)
                      (by decide : (3 : Fin 4) ≠ 1)] using this
                exact absurd h03' h03
              · left
                intro s t
                constructor
                · intro hst
                  fin_cases s <;> fin_cases t
                  · rfl
                  · exact absurd hst h01
                  · exact absurd hst h02
                  · exact absurd hst h03
                  · exact absurd (hreqv.symm hst) h01
                  · rfl
                  · exact absurd hst h12
                  · exact absurd hst h13
                  · exact absurd (hreqv.symm hst) h02
                  · exact absurd (hreqv.symm hst) h12
                  · rfl
                  · exact absurd hst h23
                  · exact absurd (hreqv.symm hst) h03
                  · exact absurd (hreqv.symm hst) h13
                  · exact absurd (hreqv.symm hst) h23
                  · rfl
                · rintro rfl
                  exact hreqv.refl s
  have hrt := (onePoint_primitive_stronglyConnected_and_resetThreshold_le hcard hop hprim).2
  have hsr : maxSingularRank onePoint4Automaton.transitionMonoid = 2 := by
    apply le_antisymm
    · refine maxSingularRank_le fun g hgM hgsing ↦ ?_
      obtain ⟨w, hwX, rfl⟩ := mem_closure_iff_exists_list.mp hgM
      have hex_f : onePoint4Singular ∈ w := by
        by_contra hno
        have hall_perm : IsPermutation w.prod := by
          clear hgsing
          have haux : ∀ l : List (Transform (Fin 4)),
              (∀ x ∈ l, x ∈ onePoint4Automaton.generators) →
              onePoint4Singular ∉ l → IsPermutation l.prod := by
            intro l
            induction l with
            | nil => intro _ _; exact isPermutation_one
            | cons a t ih =>
              intro hl hnot
              rw [List.prod_cons]
              have haX := hl a (List.mem_cons_self ..)
              have ha_ne : a ≠ onePoint4Singular := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
              have ha_perm : IsPermutation a := by
                rcases haX with rfl | hY
                · exact absurd rfl ha_ne
                · exact hY_perm a hY
              exact isPermutation_mul ha_perm
                (ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
                  (fun h ↦ hnot (List.mem_cons_of_mem a h)))
          exact haux w hwX hno
        exact (isSingular_iff.mp hgsing) hall_perm
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hex_f
      rw [List.prod_append, List.prod_cons]
      calc
        rank (l₁.prod * (onePoint4Singular * l₂.prod))
            ≤ rank (onePoint4Singular * l₂.prod) := rank_mul_le_right _ _
        _ ≤ rank onePoint4Singular := rank_mul_le_left _ _
        _ = 2 := hf_rank
    · rw [← hf_rank]
      exact rank_le_maxSingularRank
        (Submonoid.subset_closure (Set.mem_insert onePoint4Singular _)) hf_sing
  have hG_le : Submonoid.closure ({cycle4, swap4} : Set (Transform (Fin 4))) ≤
      onePoint4Automaton.transitionMonoid :=
    Submonoid.closure_mono (Set.subset_insert _ _)
  have hM_rt := (monoidResetThreshold_le_of_onePoint_and_primitive hcard
    ⟨onePoint4Singular, Submonoid.subset_closure (Set.mem_insert _ _), hf_op,
      hf_rank.trans hsr.symm⟩
    ⟨Submonoid.closure {cycle4, swap4}, hG_le, hprim⟩).2
  exact ⟨hcard, hop, hf_not_simple, hprim, hrt, hM_rt⟩

/-- Concrete instantiation of Theorem 17 at `n = 4`: `rt(R_4) = rt(I_3(Fin 3)) = 6`. -/
theorem witness_theorem17_fin4 :
    resetThreshold (rystsovAutomaton 4 (by omega)) = 6 ∧
      zeroResetThreshold (PartialBij (Fin 3)) = 6 := by
  exact ⟨resetThreshold_rystsovAutomaton 4 (by omega), zeroResetThreshold_partialBij 4 (by omega)⟩

/-- Sharpness witness for Proposition 12: when `|S| = 2`, the trivial permutation group `⊥`
satisfies congruence-based primitivity `IsPrimitivePermGroup ⊥` yet is not transitive,
demonstrating that the standing assumption `2 < |S|` is sharp. -/
theorem sharpness_prop12_card_two :
    IsPrimitivePermGroup (⊥ : Submonoid (Transform (Fin 2))) ∧
      ¬ IsTransitive (⊥ : Submonoid (Transform (Fin 2))) := by
  constructor
  · refine isPrimitivePermGroup_iff.mpr ⟨isPermSubmonoid_iff.mpr ?_, fun r hr ↦ ?_⟩
    · intro g hg
      rw [Submonoid.mem_bot.mp hg]
      exact isPermutation_one
    · obtain ⟨hreqv, _⟩ := isGroupCongruence_iff.mp hr
      by_cases h01 : r 0 1
      · right
        intro s t
        fin_cases s <;> fin_cases t
        · exact hreqv.refl 0
        · exact h01
        · exact hreqv.symm h01
        · exact hreqv.refl 1
      · left
        intro s t
        constructor
        · intro hst
          fin_cases s <;> fin_cases t
          · rfl
          · exact absurd hst h01
          · exact absurd (hreqv.symm hst) h01
          · rfl
        · rintro rfl
          exact hreqv.refl s
  · rw [isTransitive_iff]
    intro htrans
    obtain ⟨g, hg, hg0⟩ := htrans 0 1
    rw [Submonoid.mem_bot.mp hg, eval_one] at hg0
    exact absurd hg0 (by decide)

end Papers.arxiv_2309_08321
