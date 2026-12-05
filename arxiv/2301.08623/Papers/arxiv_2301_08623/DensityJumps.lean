module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.JumpMeasure
public import Papers.arxiv_2301_08623.MatchingClassification

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Remark 3.2): Jump Counts of Invariant Densities on Matching Intervals

Formalizes Remark 3.2 following the proof of Theorem 1.1 in Subsection 3.1 of Dajani and
Sanderson (`arXiv:2301.08623v1`) on the number of discontinuity points (`jumpSet`, `numJumps`) of
the invariant densities `f_α` and `g_α` across each matching interval `I_d`:
- `inv_wordVal_mem_matchingInterval`: `1 / v(d) ∈ I_d` for every `d ∈ ℳ`.
- `fDensity_numJumps_on_matchingInterval`: for each `d ∈ ℳ`, `numJumps (fDensity α) (Ioo (-1) 1)`
  and `numJumps (fDensity α) univ` take constant values `N` (`4 * d.length - 2`) and `N + 2`
  outside a finite exceptional set `F`, and strictly decrease at `α = 1 / v(d)`.
- `gDensity_numJumps_on_matchingInterval` and `gDensity_numJumps_Icc_on_matchingInterval`: for
  each `d ∈ ℳ`, `numJumps (gDensity α) (Ioo (-1) 1)` (and `Icc (-1) 1`) equals a constant `N₁`
  and `numJumps (gDensity α) univ` equals a constant `N₂ ≥ N₁ + 2` outside `F`, and each drops
  strictly at `α = 1 / v(d)`.

## Source correspondence
Compiled LaTeX lines 932–935 (Remark after Theorem `main_measure_thm` proof) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex`
(`arXiv:2301.08623v1`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology

/-! ### Jump set and jump count API -/

/-- The set of discontinuity points of `h` lying in `s`. -/
@[expose] def jumpSet (h : ℝ → ℝ) (s : Set ℝ) : Set ℝ :=
  {x ∈ s | ¬ ContinuousAt h x}

/-- The number of discontinuity points of `h` in `s`. -/
@[expose] noncomputable def numJumps (h : ℝ → ℝ) (s : Set ℝ) : ℕ :=
  (jumpSet h s).ncard

lemma jumpSet_def (h : ℝ → ℝ) (s : Set ℝ) :
    jumpSet h s = {x ∈ s | ¬ ContinuousAt h x} := rfl

@[simp]
lemma mem_jumpSet_iff (h : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    x ∈ jumpSet h s ↔ x ∈ s ∧ ¬ ContinuousAt h x := Iff.rfl

lemma numJumps_def :
    numJumps = fun (h : ℝ → ℝ) (s : Set ℝ) => (jumpSet h s).ncard := rfl

@[simp]
lemma numJumps_apply (h : ℝ → ℝ) (s : Set ℝ) :
    numJumps h s = (jumpSet h s).ncard := rfl

/-! ### Affine endpoint structure on matching intervals -/

private noncomputable def pCoeff (d : List ℤ) (t : ℕ) : ℝ :=
  β ^ t * wordVal (d.take t)

private noncomputable def qCoeff (d : List ℤ) (t : ℕ) : ℝ :=
  β ^ t * (1 - wordVal ((negWord (phiWord d)).take t))

private noncomputable def epConst (j : Fin 4) (t : ℕ) : ℝ :=
  if j = 0 ∨ j = 1 then -(β ^ t) else β ^ t

private noncomputable def epSlope (d : List ℤ) (j : Fin 4) (t : ℕ) : ℝ :=
  if j = 0 then -(pCoeff d t)
  else if j = 1 then -(qCoeff d t)
  else if j = 2 then qCoeff d t
  else pCoeff d t

private noncomputable def ep (d : List ℤ) (k : Fin 4 × ℕ) (α : ℝ) : ℝ :=
  epConst k.1 k.2 - epSlope d k.1 k.2 * α

private def isInnerIdx (d : List ℤ) (k : Fin 4 × Fin d.length) : Prop :=
  if k.1 = 0 ∨ k.1 = 3 then d.getD k.2.1 0 = 0 else (phiWord d).getD k.2.1 0 = 0

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

private lemma getD_of_lt' {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma getD_take' {α : Type*} (l : List α) {k i : ℕ} (a : α) (h : i < k) :
    (l.take k).getD i a = l.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

private lemma matchingInterval_infinite {d : List ℤ} (hd : HasPropertyM d) :
    (matchingInterval d).Infinite := by
  by_cases h10 : d = [1, 0]
  · subst h10; rw [matchingInterval_one_zero]
    exact (Ioo_infinite one_add_inv_β_sq_lt_β).mono Ioo_subset_Ioc_self
  · obtain ⟨α, hα⟩ := (I_delta_nonempty_etc hd).1
    simp only [matchingInterval_def, h10, ↓reduceIte, mem_Ioo] at hα ⊢
    exact Ioo_infinite (hα.1.trans hα.2)

private lemma pCoeff_pos {d : List ℤ} (hd : IsAdmissibleBlockForm d) {t : ℕ} (ht : 1 ≤ t) :
    0 < pCoeff d t := by
  have hm := adm_length_ge_two hd
  have hbin := isBinaryNoConsecOnes_take (isBinaryNoConsecOnes_of_adm hd) t
  have hlen : 0 < (d.take t).length := by rw [List.length_take]; omega
  have h0 : (d.take t).getD 0 0 = 1 := by rw [getD_take' d 0 (by omega), adm_head_digit hd]
  have hval : 1 / β ≤ wordVal (d.take t) := by
    rw [wordVal_def, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlen), h0]
    simp only [zero_add, pow_one, Int.cast_one]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      div_nonneg (getD_nonneg_of_binary hbin i) (pow_nonneg β_pos.le _))
  exact mul_pos (pow_pos β_pos t) (inv_β_pos.trans_le hval)

private lemma epSlope_ne_zero {d : List ℤ} (hd : IsAdmissibleBlockForm d)
    {j : Fin 4} {t : ℕ} (h0 : ¬ (j = 0 ∧ t = 0)) (h3 : ¬ (j = 3 ∧ t = 0)) :
    epSlope d j t ≠ 0 := by
  have hq : 0 < qCoeff d t := mul_pos (pow_pos β_pos t) (sub_pos.mpr (wordVal_lt_one_of_binary
    (isBinaryNoConsecOnes_take (isBinaryNoConsecOnes_negPhi_of_adm hd) t)))
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact neg_ne_zero.mpr (pCoeff_pos hd (Nat.pos_of_ne_zero fun ht => h0 ⟨rfl, ht⟩)).ne'
  · exact neg_ne_zero.mpr hq.ne'
  · exact hq.ne'
  · exact (pCoeff_pos hd (Nat.pos_of_ne_zero fun ht => h3 ⟨rfl, ht⟩)).ne'

private lemma S_iterate_eq_ep {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) {t : ℕ} (ht : t ≤ d.length) :
    (S α)^[t] 1 = ep d (3, t) α ∧ (S α)^[t] (-1) = ep d (0, t) α ∧
    (S α)^[t] (1 - α) = ep d (2, t) α ∧ (S α)^[t] (α - 1) = ep d (1, t) α := by
  obtain ⟨hw, he, _, _⟩ := I_d_determines_expansions hd hα
  have hd_dig : ∀ j < d.length, dSeq α j = d.getD j 0 := fun j hj => by
    rw [← matchingWord_getD_of_lt α hj, hw]
  have he_dig : ∀ j < d.length, eSeq α j = (phiWord d).getD j 0 := fun j hj => by
    have h := congrArg (fun l : List ℤ => l.getD j 0) he
    rwa [getD_of_lt' (List.ofFn _) 0 (by rw [List.length_ofFn]; exact hj),
      List.getElem_ofFn] at h
  have he_neg (j : ℕ) (hj : j < d.length) :
      (phiWord d).getD j 0 = -(negWord (phiWord d)).getD j 0 := by
    have hlen : (phiWord d).length = d.length := phiWord_length hd.1
    rw [negWord_def, getD_of_lt' (List.map _ _) 0 (by rw [List.length_map, hlen]; exact hj),
      List.getElem_map, ← getD_of_lt' (phiWord d) 0 (by omega)]; ring
  have he_len : (negWord (phiWord d)).length = d.length := by
    rw [negWord_length, phiWord_length hd.1]
  have hp : (S α)^[t] 1 = ep d (3, t) α := by
    rw [S_iterate_eq, ep, epConst, epSlope]; simp only [Fin.reduceEq, or_self, ↓reduceIte, pCoeff]
    have hsum : ∑ j ∈ Finset.range t, (sSeq α 1 j : ℝ) / β ^ (j + 1) = wordVal (d.take t) := by
      rw [wordVal_def, List.length_take_of_le ht]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [← dSeq_def, hd_dig j (lt_of_lt_of_le hj_lt ht), getD_take' d 0 hj_lt]
    rw [hsum]; ring
  have hq : (S α)^[t] (1 - α) = ep d (2, t) α := by
    rw [S_iterate_eq, ep, epConst, epSlope]; simp only [Fin.reduceEq, or_self, ↓reduceIte, qCoeff]
    have hsum : ∑ j ∈ Finset.range t, (sSeq α (1 - α) j : ℝ) / β ^ (j + 1) =
        -wordVal ((negWord (phiWord d)).take t) := by
      rw [wordVal_def, List.length_take_of_le (he_len ▸ ht), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [← eSeq_def, he_dig j (lt_of_lt_of_le hj_lt ht),
        he_neg j (lt_of_lt_of_le hj_lt ht), getD_take' (negWord (phiWord d)) 0 hj_lt,
        Int.cast_neg, neg_div]
    rw [hsum]; ring
  refine ⟨hp, ?_, hq, ?_⟩
  · rw [show (-1 : ℝ) = -(1 : ℝ) by ring, S_iterate_neg, hp]
    simp only [ep, epConst, epSlope, Fin.reduceEq, or_self, true_or, ↓reduceIte]; ring
  · rw [show α - 1 = -(1 - α) by ring, S_iterate_neg, hq]
    simp only [ep, epConst, epSlope, Fin.reduceEq, or_self, or_true, ↓reduceIte]; ring

private lemma ep_pair_distinct {d : List ℤ} (hd : HasPropertyM d)
    {k₁ k₂ : Fin 4 × Fin d.length} (hne : k₁ ≠ k₂) :
    (epConst k₁.1 k₁.2.1, epSlope d k₁.1 k₁.2.1) ≠
      (epConst k₂.1 k₂.2.1, epSlope d k₂.1 k₂.2.1) := by
  rcases k₁ with ⟨j₁, t₁⟩; rcases k₂ with ⟨j₂, t₂⟩
  intro heq; obtain ⟨hc, hs⟩ := Prod.mk.inj heq
  have hpow_eq : β ^ t₁.1 = β ^ t₂.1 := by
    have habs := congrArg abs hc; simp only [epConst] at habs
    split_ifs at habs <;> simpa only [abs_neg, abs_of_pos (pow_pos β_pos _)] using habs
  have ht_eq : t₁ = t₂ := Fin.ext ((pow_right_strictMono₀ one_lt_β).injective hpow_eq)
  subst ht_eq
  have hj_ne : j₁ ≠ j₂ := fun hj => hne (congrArg (·, t₁) hj)
  have hsign : (j₁ = 0 ∨ j₁ = 1) ↔ (j₂ = 0 ∨ j₂ = 1) := by
    simp only [epConst] at hc
    by_cases h1 : j₁ = 0 ∨ j₁ = 1 <;> by_cases h2 : j₂ = 0 ∨ j₂ = 1 <;>
      simp only [h1, h2, ↓reduceIte] at hc
    · exact iff_of_true h1 h2
    · exfalso; linarith [pow_pos β_pos t₁.1]
    · exfalso; linarith [pow_pos β_pos t₁.1]
    · exact iff_of_false h1 h2
  obtain ⟨α, hα⟩ := (I_delta_nonempty_etc hd).1
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  obtain ⟨_, _, _, hm⟩ := I_d_determines_expansions hd hα
  have hne_it := (S_iterate_matchingIndex_eq ⟨hαIoc.1.le, hαIoc.2⟩ hm).2.2 t₁.1 t₁.2
  have hpq : pCoeff d t₁.1 = qCoeff d t₁.1 := by
    rcases fin4_cases j₁ with rfl | rfl | rfl | rfl
    · have hj2 : j₂ = 1 := by
        rcases hsign.mp (Or.inl rfl) with rfl | rfl
        · exact absurd rfl hj_ne
        · rfl
      subst hj2; simp only [epSlope, Fin.reduceEq, ↓reduceIte] at hs; linarith
    · have hj2 : j₂ = 0 := by
        rcases hsign.mp (Or.inr rfl) with rfl | rfl
        · rfl
        · exact absurd rfl hj_ne
      subst hj2; simp only [epSlope, Fin.reduceEq, ↓reduceIte] at hs; linarith
    · have hj2 : j₂ = 3 := by
        have h' : ¬ (j₂ = 0 ∨ j₂ = 1) := mt hsign.mpr (by decide)
        rcases fin4_cases j₂ with rfl | rfl | rfl | rfl <;> simp_all
      subst hj2; simp only [epSlope, Fin.reduceEq, ↓reduceIte] at hs; linarith
    · have hj2 : j₂ = 2 := by
        have h' : ¬ (j₂ = 0 ∨ j₂ = 1) := mt hsign.mpr (by decide)
        rcases fin4_cases j₂ with rfl | rfl | rfl | rfl <;> simp_all
      subst hj2; simp only [epSlope, Fin.reduceEq, ↓reduceIte] at hs; linarith
  obtain ⟨hp, _, hq, _⟩ := S_iterate_eq_ep hd hα t₁.2.le
  rw [hp, hq] at hne_it
  simp only [ep, epConst, epSlope, Fin.reduceEq, or_self, ↓reduceIte, hpq] at hne_it
  exact hne_it rfl

private lemma finite_affine_eq {a₁ b₁ a₂ b₂ : ℝ} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    {α : ℝ | a₁ - b₁ * α = a₂ - b₂ * α}.Finite := by
  by_cases hb : b₁ = b₂
  · subst hb; have ha : a₁ ≠ a₂ := fun h => hne (Prod.ext h rfl)
    have hemp : {α : ℝ | a₁ - b₁ * α = a₂ - b₁ * α} = ∅ := by
      ext α; simp only [mem_ofPred_eq, mem_empty_iff_false,
        iff_false]; exact fun h => ha (by linarith)
    rw [hemp]; exact finite_empty
  · refine (finite_singleton ((a₁ - a₂) / (b₁ - b₂))).subset fun α hα => ?_
    simp only [mem_ofPred_eq, mem_singleton_iff] at hα ⊢
    exact (eq_div_iff (sub_ne_zero.mpr hb)).mpr (by linarith)

private lemma fUnnorm_eq_ep_sum {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (x : ℝ) :
    fUnnorm α x = ∑ t : Fin d.length, (1 / β ^ (t.1 + 1)) *
      ((Ico (ep d (0, t.1) α) (ep d (1, t.1) α)).indicator 1 x +
       (Ico (ep d (2, t.1) α) (ep d (3, t.1) α)).indicator 1 x) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  obtain ⟨_, _, _, hm⟩ := I_d_determines_expansions hd hα
  rw [fUnnorm_eq_finset_sum_of_matching ⟨hαIoc.1.le, hαIoc.2⟩ hm x, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨hp, hnp, hq, hnq⟩ := S_iterate_eq_ep hd hα t.2.le
  rw [hTerm_def, show (S α)^[t.1] (-1) = ep d (0, t.1) α from hnp,
    show (S α)^[t.1] (α - 1) = ep d (1, t.1) α from hnq, hq, hp]

private lemma ep_ordered_and_mem_Icc {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (t : Fin d.length) :
    ep d (0, t.1) α < ep d (1, t.1) α ∧ ep d (2, t.1) α < ep d (3, t.1) α ∧
    ∀ j : Fin 4, ep d (j, t.1) α ∈ Icc (-1 : ℝ) 1 := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hαIoc.1.le, hαIoc.2⟩
  obtain ⟨_, _, _, hm⟩ := I_d_determines_expansions hd hα
  obtain ⟨hp, hnp, hq, hnq⟩ := S_iterate_eq_ep hd hα t.2.le
  have hlt23 : ep d (2, t.1) α < ep d (3, t.1) α := by
    rw [← hp, ← hq]
    have hdiff := difference_ge_div_β_of_ne hαIcc
      ((S_iterate_matchingIndex_eq hαIcc hm).2.2 t.1 t.2)
    have : 0 < α / β := div_pos (by linarith [hαIoc.1]) β_pos; linarith
  have hlt01 : ep d (0, t.1) α < ep d (1, t.1) α := by
    rw [← hnp, ← hnq, show (-1 : ℝ) = -(1 : ℝ) by ring, show α - 1 = -(1 - α) by ring,
      S_iterate_neg, S_iterate_neg, neg_lt_neg_iff, hp, hq]; exact hlt23
  have h1 := S_iterate_mem_Icc hαIcc (x := 1) ⟨by norm_num, le_rfl⟩ t.1
  have h2 := S_iterate_mem_Icc hαIcc (x := 1 - α)
    ⟨by linarith [hαIcc.2, β_lt_two], by linarith [hαIcc.1]⟩ t.1
  refine ⟨hlt01, hlt23, fun j => ?_⟩
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rw [← hnp, show (-1 : ℝ) = -(1 : ℝ) by ring, S_iterate_neg]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · rw [← hnq, show α - 1 = -(1 - α) by ring, S_iterate_neg]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · rw [← hq]; exact h2
  · rw [← hp]; exact h1

private lemma mem_Icc_inv_β_iff_isInnerIdx {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (k : Fin 4 × Fin d.length) :
    ep d (k.1, k.2.1) α ∈ Icc (-(1 / β)) (1 / β) ↔ isInnerIdx d k := by
  obtain ⟨hw, he, _, _⟩ := I_d_determines_expansions hd hα
  have hd_dig : dSeq α k.2.1 = d.getD k.2.1 0 := by rw [← matchingWord_getD_of_lt α k.2.2, hw]
  have he_dig : eSeq α k.2.1 = (phiWord d).getD k.2.1 0 := by
    have h := congrArg (fun l : List ℤ => l.getD k.2.1 0) he
    rwa [getD_of_lt' (List.ofFn _) 0 (by rw [List.length_ofFn]; exact k.2.2),
      List.getElem_ofFn] at h
  obtain ⟨hp, hnp, hq, hnq⟩ := S_iterate_eq_ep hd hα k.2.2.le
  rw [← J_zero_def]; rcases k with ⟨j, t⟩
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · simp only [isInnerIdx, true_or, ↓reduceIte]
    rw [← hnp, show (-1 : ℝ) = -(1 : ℝ) by ring, S_iterate_neg, neg_mem_J_zero_iff,
      ← digitT_eq_zero_iff, ← sSeq_def, ← dSeq_def, hd_dig]
  · simp only [isInnerIdx, Fin.reduceEq, or_self, ↓reduceIte]
    rw [← hnq, show α - 1 = -(1 - α) by ring, S_iterate_neg, neg_mem_J_zero_iff,
      ← digitT_eq_zero_iff, ← sSeq_def, ← eSeq_def, he_dig]
  · simp only [isInnerIdx, Fin.reduceEq, or_self, ↓reduceIte]
    rw [← hq, ← digitT_eq_zero_iff, ← sSeq_def, ← eSeq_def, he_dig]
  · simp only [isInnerIdx, or_true, ↓reduceIte]
    rw [← hp, ← digitT_eq_zero_iff, ← sSeq_def, ← dSeq_def, hd_dig]

/-! ### Continuity away from endpoints and discontinuity at isolated endpoints -/

private lemma continuousAt_fUnnorm_of_ne {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) {x : ℝ}
    (hne : ∀ k : Fin 4 × Fin d.length, x ≠ ep d (k.1, k.2.1) α) :
    ContinuousAt (fUnnorm α) x := by
  let U : Fin 4 × Fin d.length → Set ℝ := fun k =>
    if x < ep d (k.1, k.2.1) α then Iio (ep d (k.1, k.2.1) α) else Ioi (ep d (k.1, k.2.1) α)
  have hU_open (k : Fin 4 × Fin d.length) : IsOpen (U k) := by
    dsimp only [U]; split_ifs <;> [exact isOpen_Iio; exact isOpen_Ioi]
  have hU_mem (k : Fin 4 × Fin d.length) : x ∈ U k := by
    dsimp only [U]; split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) (hne k).symm
  have hIco_const (j₁ j₂ : Fin 4) (t : Fin d.length) {y : ℝ}
      (hy₁ : y ∈ U (j₁, t)) (hy₂ : y ∈ U (j₂, t)) :
      (Ico (ep d (j₁, t.1) α) (ep d (j₂, t.1) α)).indicator (1 : ℝ → ℝ) y =
        (Ico (ep d (j₁, t.1) α) (ep d (j₂, t.1) α)).indicator (1 : ℝ → ℝ) x := by
    dsimp only [U] at hy₁ hy₂
    by_cases h1 : x < ep d (j₁, t.1) α
    · simp only [h1, ↓reduceIte, mem_Iio] at hy₁
      rw [indicator_of_notMem (fun (h : x ∈ Ico _ _) => h1.not_ge h.1),
        indicator_of_notMem (fun (h : y ∈ Ico _ _) => hy₁.not_ge h.1)]
    · push Not at h1; simp only [not_lt.mpr h1, ↓reduceIte, mem_Ioi] at hy₁
      by_cases h2 : x < ep d (j₂, t.1) α
      · simp only [h2, ↓reduceIte, mem_Iio] at hy₂
        rw [indicator_of_mem (show x ∈ Ico _ _ from ⟨h1, h2⟩),
          indicator_of_mem (show y ∈ Ico _ _ from ⟨hy₁.le, hy₂⟩)]; rfl
      · push Not at h2; simp only [not_lt.mpr h2, ↓reduceIte, mem_Ioi] at hy₂
        rw [indicator_of_notMem (fun (h : x ∈ Ico _ _) => h2.not_gt h.2),
          indicator_of_notMem (fun (h : y ∈ Ico _ _) => hy₂.le.not_gt h.2)]
  refine (continuousAt_const (y := fUnnorm α x)).congr ?_
  filter_upwards [(isOpen_iInter_of_finite hU_open).mem_nhds (mem_iInter.mpr hU_mem)] with y hy
  rw [fUnnorm_eq_ep_sum hd hα y, fUnnorm_eq_ep_sum hd hα x]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hy' := mem_iInter.mp hy
  rw [hIco_const 0 1 t (hy' (0, t)) (hy' (1, t)), hIco_const 2 3 t (hy' (2, t)) (hy' (3, t))]

private lemma ind_Ico_diff_left {a b y₁ y₂ : ℝ} (h1 : y₁ < a) (h2 : a ≤ y₂) (h3 : y₂ < b) :
    (Ico a b).indicator (1 : ℝ → ℝ) y₂ - (Ico a b).indicator (1 : ℝ → ℝ) y₁ = 1 := by
  rw [indicator_of_mem (show y₂ ∈ Ico a b from ⟨h2, h3⟩),
    indicator_of_notMem (fun (h : y₁ ∈ Ico a b) => h1.not_ge h.1), Pi.one_apply, sub_zero]

private lemma ind_Ico_diff_right {a b y₁ y₂ : ℝ} (h1 : a ≤ y₁) (h2 : y₁ < b) (h3 : b ≤ y₂) :
    (Ico a b).indicator (1 : ℝ → ℝ) y₂ - (Ico a b).indicator (1 : ℝ → ℝ) y₁ = -1 := by
  rw [indicator_of_notMem (fun (h : y₂ ∈ Ico a b) => h3.not_gt h.2),
    indicator_of_mem (show y₁ ∈ Ico a b from ⟨h1, h2⟩), Pi.one_apply, zero_sub]

private lemma not_continuousAt_fUnnorm_of_isolated {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) {k₀ : Fin 4 × Fin d.length}
    (hiso : ∀ k : Fin 4 × Fin d.length, k ≠ k₀ → ep d (k.1, k.2.1) α ≠ ep d (k₀.1, k₀.2.1) α) :
    ¬ ContinuousAt (fUnnorm α) (ep d (k₀.1, k₀.2.1) α) := by
  intro hcont
  set x₀ := ep d (k₀.1, k₀.2.1) α
  let U₀ : Set ℝ := ⋂ k ∈ (Finset.univ : Finset (Fin 4 × Fin d.length)).erase k₀,
    ({ep d (k.1, k.2.1) α} : Set ℝ)ᶜ
  have hU₀_mem : x₀ ∈ U₀ := by
    simp only [U₀, mem_iInter, Finset.mem_erase, mem_compl_iff, mem_singleton_iff]
    exact fun k ⟨hk, _⟩ => (hiso k hk).symm
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_biInter_finset fun _ _ => isOpen_compl_singleton) x₀ hU₀_mem
  have hη : 0 < (1 / β ^ (k₀.2.1 + 1)) / 2 := by positivity [β_pos]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont _ hη
  set ε := min r δ₀ / 2; have hε_pos : 0 < ε := by positivity
  set y₁ := x₀ - ε; set y₂ := x₀ + ε
  have havoid (k : Fin 4 × Fin d.length) (hk : k ≠ k₀) :
      ep d (k.1, k.2.1) α < y₁ ∨ y₂ < ep d (k.1, k.2.1) α := by
    by_contra hnot; push Not at hnot
    have hlt_r : ε < r := lt_of_lt_of_le (half_lt_self (lt_min hr_pos hδ₀_pos)) (min_le_left _ _)
    have hmemU := hr_sub (show ep d (k.1, k.2.1) α ∈ Metric.ball x₀ r from by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hnot.1],
        by linarith [hnot.2]⟩)
    simp only [mem_iInter, Finset.mem_erase, mem_compl_iff, mem_singleton_iff] at hmemU
    exact hmemU k ⟨hk, Finset.mem_univ k⟩ rfl
  have hIco_same (j₁ j₂ : Fin 4) (t : Fin d.length) (h1 : (j₁, t) ≠ k₀) (h2 : (j₂, t) ≠ k₀) :
      (Ico (ep d (j₁, t.1) α) (ep d (j₂, t.1) α)).indicator (1 : ℝ → ℝ) y₁ =
        (Ico (ep d (j₁, t.1) α) (ep d (j₂, t.1) α)).indicator (1 : ℝ → ℝ) y₂ := by
    rcases havoid (j₁, t) h1 with h1a | h1b <;> rcases havoid (j₂, t) h2 with h2a | h2b
    · rw [indicator_of_notMem (fun (h : y₁ ∈ Ico _ _) => by linarith [h.2]),
        indicator_of_notMem (fun (h : y₂ ∈ Ico _ _) => by linarith [h.2])]
    · rw [indicator_of_mem (show y₁ ∈ Ico _ _ from ⟨h1a.le, by linarith⟩),
        indicator_of_mem (show y₂ ∈ Ico _ _ from ⟨by linarith, h2b⟩)]; rfl
    · rw [indicator_of_notMem (fun (h : y₁ ∈ Ico _ _) => by linarith [h.1]),
        indicator_of_notMem (fun (h : y₂ ∈ Ico _ _) => by linarith [h.1])]
    · rw [indicator_of_notMem (fun (h : y₁ ∈ Ico _ _) => by linarith [h.1]),
        indicator_of_notMem (fun (h : y₂ ∈ Ico _ _) => by linarith [h.1])]
  have hdiff_ne : ∀ t : Fin d.length, t ≠ k₀.2 →
      (1 / β ^ (t.1 + 1)) * ((Ico (ep d (0, t.1) α) (ep d (1, t.1) α)).indicator 1 y₂ +
        (Ico (ep d (2, t.1) α) (ep d (3, t.1) α)).indicator 1 y₂) -
      (1 / β ^ (t.1 + 1)) * ((Ico (ep d (0, t.1) α) (ep d (1, t.1) α)).indicator 1 y₁ +
        (Ico (ep d (2, t.1) α) (ep d (3, t.1) α)).indicator 1 y₁) = 0 := fun t ht => by
    rw [hIco_same 0 1 t (fun h => ht (congrArg Prod.snd h)) (fun h => ht (congrArg Prod.snd h)),
      hIco_same 2 3 t (fun h => ht (congrArg Prod.snd h)) (fun h => ht (congrArg Prod.snd h)),
      sub_self]
  have hjump_t :
      |(Ico (ep d (0, k₀.2.1) α) (ep d (1, k₀.2.1) α)).indicator (1 : ℝ → ℝ) y₂ +
        (Ico (ep d (2, k₀.2.1) α) (ep d (3, k₀.2.1) α)).indicator (1 : ℝ → ℝ) y₂ -
      ((Ico (ep d (0, k₀.2.1) α) (ep d (1, k₀.2.1) α)).indicator (1 : ℝ → ℝ) y₁ +
        (Ico (ep d (2, k₀.2.1) α) (ep d (3, k₀.2.1) α)).indicator (1 : ℝ → ℝ) y₁)| = 1 := by
    obtain ⟨hlt01, hlt23, _⟩ := ep_ordered_and_mem_Icc hd hα k₀.2
    rcases k₀ with ⟨j₀, t₀⟩; dsimp only at x₀ havoid ⊢
    rcases fin4_cases j₀ with rfl | rfl | rfl | rfl
    · have hb : y₂ < ep d (1, t₀.1) α := (havoid (1, t₀) (by simp)).resolve_left fun h =>
        by linarith [hlt01]
      rw [add_sub_add_comm, hIco_same 2 3 t₀ (by simp) (by simp), sub_self, add_zero,
        ind_Ico_diff_left (by linarith) (by linarith) hb, abs_one]
    · have ha : ep d (0, t₀.1) α < y₁ := (havoid (0, t₀) (by simp)).resolve_right fun h =>
        by linarith [hlt01]
      rw [add_sub_add_comm, hIco_same 2 3 t₀ (by simp) (by simp), sub_self, add_zero,
        ind_Ico_diff_right ha.le (by linarith) (by linarith), abs_neg, abs_one]
    · have hb : y₂ < ep d (3, t₀.1) α := (havoid (3, t₀) (by simp)).resolve_left fun h =>
        by linarith [hlt23]
      rw [add_sub_add_comm, hIco_same 0 1 t₀ (by simp) (by simp), sub_self, zero_add,
        ind_Ico_diff_left (by linarith) (by linarith) hb, abs_one]
    · have ha : ep d (2, t₀.1) α < y₁ := (havoid (2, t₀) (by simp)).resolve_right fun h =>
        by linarith [hlt23]
      rw [add_sub_add_comm, hIco_same 0 1 t₀ (by simp) (by simp), sub_self, zero_add,
        ind_Ico_diff_right ha.le (by linarith) (by linarith), abs_neg, abs_one]
  have hf_diff : |fUnnorm α y₂ - fUnnorm α y₁| = 1 / β ^ (k₀.2.1 + 1) := by
    rw [fUnnorm_eq_ep_sum hd hα y₂, fUnnorm_eq_ep_sum hd hα y₁, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k₀.2 (fun t _ ht => hdiff_ne t ht)
        (fun h => absurd (Finset.mem_univ _) h),
      ← mul_sub, abs_mul, abs_of_pos (by positivity [β_pos]), hjump_t, mul_one]
  have hy₁_lt : dist y₁ x₀ < δ₀ := by
    rw [Real.dist_eq, show y₁ - x₀ = -ε by ring, abs_neg, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hr_pos hδ₀_pos)) (min_le_right _ _)
  have hy₂_lt : dist y₂ x₀ < δ₀ := by
    rw [Real.dist_eq, show y₂ - x₀ = ε by ring, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hr_pos hδ₀_pos)) (min_le_right _ _)
  have h1 := hδ₀ hy₁_lt; have h2 := hδ₀ hy₂_lt; rw [Real.dist_eq] at h1 h2
  have htri := (abs_sub_le (fUnnorm α y₂) (fUnnorm α x₀) (fUnnorm α y₁)).trans_eq' (by ring)
  rw [abs_sub_comm (fUnnorm α x₀) (fUnnorm α y₁)] at htri; linarith

/-! ### Reductions between `fDensity`, `gDensity`, and `fUnnorm` -/

private lemma continuousAt_fDensity_iff {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (x : ℝ) :
    ContinuousAt (fDensity α) x ↔ ContinuousAt (fUnnorm α) x := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hα1 : α ≠ 1 := ne_of_gt hαIoc.1
  have hcp := normConst_pos hαIoc
  have hfn : fDensity α = fun y => (1 / normConst α) * fUnnorm α y := by
    ext y; simp only [fDensity_def, hα1, ↓reduceIte]
  rw [hfn]; refine ⟨fun h => ?_, fun h => continuousAt_const.mul h⟩
  have hinv : fUnnorm α = fun y => normConst α * ((1 / normConst α) * fUnnorm α y) := by
    ext y; field_simp [hcp.ne']
  rw [hinv]; exact continuousAt_const.mul h

private lemma numJumps_fDensity_eq {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (s : Set ℝ) :
    numJumps (fDensity α) s = numJumps (fUnnorm α) s := by
  simp only [numJumps_apply, jumpSet_def]; congr 1; ext x
  simp only [mem_ofPred_eq, continuousAt_fDensity_iff hd hα]

private lemma continuousAt_gDensity_iff {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (x : ℝ) :
    ContinuousAt (gDensity α) x ↔ ContinuousAt (fUnnorm α) (x / β) := by
  have hαIoc := (I_delta_nonempty_etc hd).2 hα
  have hα1 : α ≠ 1 := ne_of_gt hαIoc.1
  have hJ0_pos : 0 < (nuMeasure α).real J_zero := nuMeasure_J_zero_pos ⟨hαIoc.1.le, hαIoc.2⟩
  set c : ℝ := 1 / (β * (nuMeasure α).real J_zero)
  have hc_pos : 0 < c := by positivity [β_pos, hJ0_pos]
  have hfn : gDensity α = fun y => c * fDensity α (y / β) := by
    ext y; simp only [gDensity_def, hα1, ↓reduceIte, c]; ring
  rw [hfn, ← continuousAt_fDensity_iff hd hα (x / β)]
  refine ⟨fun h => ?_, fun h => continuousAt_const.mul
    (ContinuousAt.comp (g := fDensity α) (f := fun y => y / β) h (continuousAt_id.div_const β))⟩
  have hcomp : ContinuousAt (fun z : ℝ => (1 / c) * ((fun y => c * fDensity α (y / β)) (β * z)))
      (x / β) :=
    continuousAt_const.mul (h.comp_of_eq (continuousAt_const.mul continuousAt_id)
      (mul_div_cancel₀ x β_ne_zero))
  refine hcomp.congr (Eventually.of_forall fun z => ?_); dsimp only
  rw [mul_div_cancel_left₀ z β_ne_zero, ← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]

private lemma numJumps_gDensity_eq_image {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (s : Set ℝ) :
    numJumps (gDensity α) s = numJumps (fUnnorm α) ((fun x => x / β) '' s) := by
  have heq : jumpSet (gDensity α) s = (fun y => β * y) '' jumpSet (fUnnorm α) ((· / β) '' s) := by
    ext x; simp only [mem_jumpSet_iff, mem_image, continuousAt_gDensity_iff hd hα]
    refine ⟨fun ⟨hxs, hnc⟩ => ⟨x / β, ⟨⟨x, hxs, rfl⟩, hnc⟩, mul_div_cancel₀ x β_ne_zero⟩,
      fun ⟨y, ⟨⟨z, hzs, hzy⟩, hnc⟩, hx⟩ => ?_⟩
    subst hx; rw [mul_div_cancel_left₀ y β_ne_zero]
    exact ⟨(show β * y = z by rw [← hzy, mul_div_cancel₀ z β_ne_zero]) ▸ hzs, hnc⟩
  rw [numJumps_apply, numJumps_apply, heq]
  exact Set.ncard_image_of_injective _ (mul_right_injective₀ β_ne_zero)

private lemma image_div_β_univ : (fun x : ℝ => x / β) '' univ = univ := by
  ext y; simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨β * y, mul_div_cancel_left₀ y β_ne_zero⟩

private lemma image_div_β_Ioo :
    (fun x : ℝ => x / β) '' Ioo (-1 : ℝ) 1 = Ioo (-(1 / β)) (1 / β) := by
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hx⟩ => hx ▸ ⟨?_, div_lt_div_of_pos_right hx2 β_pos⟩,
    fun ⟨hy1, hy2⟩ => ⟨β * y, ⟨?_, ?_⟩, mul_div_cancel_left₀ y β_ne_zero⟩⟩
  · rw [← neg_div]; exact div_lt_div_of_pos_right hx1 β_pos
  · have := mul_lt_mul_of_pos_left hy1 β_pos; rwa [mul_neg, mul_one_div_cancel β_ne_zero] at this
  · have := mul_lt_mul_of_pos_left hy2 β_pos; rwa [mul_one_div_cancel β_ne_zero] at this

private lemma image_div_β_Icc :
    (fun x : ℝ => x / β) '' Icc (-1 : ℝ) 1 = Icc (-(1 / β)) (1 / β) := by
  ext y; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hx⟩ => hx ▸ ⟨?_, div_le_div_of_nonneg_right hx2 β_pos.le⟩,
    fun ⟨hy1, hy2⟩ => ⟨β * y, ⟨?_, ?_⟩, mul_div_cancel_left₀ y β_ne_zero⟩⟩
  · rw [← neg_div]; exact div_le_div_of_nonneg_right hx1 β_pos.le
  · have := mul_le_mul_of_nonneg_left hy1 β_pos.le
    rwa [mul_neg, mul_one_div_cancel β_ne_zero] at this
  · have := mul_le_mul_of_nonneg_left hy2 β_pos.le; rwa [mul_one_div_cancel β_ne_zero] at this

/-! ### Shared jump-count lemmas on matching intervals -/

private lemma bad_param_set_finite {d : List ℤ} (hd : HasPropertyM d) :
    {α : ℝ |
      (∃ k₁ k₂ : Fin 4 × Fin d.length, k₁ ≠ k₂ ∧
        ep d (k₁.1, k₁.2.1) α = ep d (k₂.1, k₂.2.1) α) ∨
      (∃ k : Fin 4 × Fin d.length,
        ¬ (k.1 = 0 ∧ k.2.1 = 0) ∧ ¬ (k.1 = 3 ∧ k.2.1 = 0) ∧
        ep d (k.1, k.2.1) α ∈ ({-1, -(1 / β), 1 / β, 1} : Set ℝ))}.Finite := by
  have h1 : {α : ℝ | ∃ k₁ k₂ : Fin 4 × Fin d.length, k₁ ≠ k₂ ∧
      ep d (k₁.1, k₁.2.1) α = ep d (k₂.1, k₂.2.1) α}.Finite := by
    have heq : {α : ℝ | ∃ k₁ k₂ : Fin 4 × Fin d.length, k₁ ≠ k₂ ∧
        ep d (k₁.1, k₁.2.1) α = ep d (k₂.1, k₂.2.1) α} =
        ⋃ p ∈ {p : (Fin 4 × Fin d.length) × (Fin 4 × Fin d.length) | p.1 ≠ p.2},
          {α : ℝ | ep d (p.1.1, p.1.2.1) α = ep d (p.2.1, p.2.2.1) α} := by
      ext α; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun ⟨k₁, k₂, hne, h⟩ => ⟨(k₁, k₂), hne, h⟩, fun ⟨⟨k₁, k₂⟩, hne, h⟩ => ⟨k₁, k₂, hne, h⟩⟩
    rw [heq]
    exact (Set.toFinite _).biUnion fun ⟨k₁, k₂⟩ hne => finite_affine_eq (ep_pair_distinct hd hne)
  let cs : Fin 4 → ℝ := ![-1, -(1 / β), 1 / β, 1]
  have h2 : {α : ℝ | ∃ k : Fin 4 × Fin d.length,
      ¬ (k.1 = 0 ∧ k.2.1 = 0) ∧ ¬ (k.1 = 3 ∧ k.2.1 = 0) ∧
      ep d (k.1, k.2.1) α ∈ ({-1, -(1 / β), 1 / β, 1} : Set ℝ)}.Finite := by
    have heq : {α : ℝ | ∃ k : Fin 4 × Fin d.length,
        ¬ (k.1 = 0 ∧ k.2.1 = 0) ∧ ¬ (k.1 = 3 ∧ k.2.1 = 0) ∧
        ep d (k.1, k.2.1) α ∈ ({-1, -(1 / β), 1 / β, 1} : Set ℝ)} =
        ⋃ p : (Fin 4 × Fin d.length) × Fin 4,
          if _ : ¬ (p.1.1 = 0 ∧ p.1.2.1 = 0) ∧ ¬ (p.1.1 = 3 ∧ p.1.2.1 = 0) then
            {α : ℝ | ep d (p.1.1, p.1.2.1) α = cs p.2}
          else ∅ := by
      ext α; simp only [mem_ofPred_eq, mem_iUnion, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨k, h0, h3, hc⟩
        rcases hc with h | h | h | h
        · exact ⟨(k, 0), by simp [h0, h3, h, cs]⟩
        · exact ⟨(k, 1), by simp [h0, h3, h, cs]⟩
        · exact ⟨(k, 2), by simp [h0, h3, h, cs]⟩
        · exact ⟨(k, 3), by simp [h0, h3, h, cs]⟩
      · rintro ⟨⟨k, i⟩, h⟩; split_ifs at h with hne
        · refine ⟨k, hne.1, hne.2, ?_⟩
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp_all [cs]
        · exact h.elim
    rw [heq]; refine finite_iUnion fun ⟨k, i⟩ => ?_
    split_ifs with hne
    · simpa only [ep, zero_mul, sub_zero] using
        finite_affine_eq (a₁ := epConst k.1 k.2.1) (b₁ := epSlope d k.1 k.2.1) (a₂ := cs i)
          (b₂ := 0) fun heq_p => epSlope_ne_zero hd.1 hne.1 hne.2 (congrArg Prod.snd heq_p)
    · exact finite_empty
  exact h1.union h2

/-- For every matching word `d ∈ ℳ`, the parameter `1 / v(d)` lies in `I_d`. -/
theorem inv_wordVal_mem_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    1 / wordVal d ∈ matchingInterval d := by
  by_cases h10 : d = [1, 0]
  · subst h10; rw [show wordVal [1, 0] = 1 / β by simp [wordVal_cons, wordVal_nil],
      one_div_one_div, matchingInterval_one_zero]; exact ⟨one_add_inv_β_sq_lt_β, le_rfl⟩
  · simp only [matchingInterval_def, h10, ↓reduceIte]
    exact alphaMinus_lt_inv_wordVal_lt_alphaPlus hd.1 h10

private lemma collision_at_inv_wordVal {d : List ℤ} (hd : HasPropertyM d) :
    ∃ kₐ k_b : Fin 4 × Fin d.length, kₐ ≠ k_b ∧
      ¬ (kₐ.1 = 0 ∧ kₐ.2.1 = 0) ∧ ¬ (kₐ.1 = 3 ∧ kₐ.2.1 = 0) ∧
      ¬ (k_b.1 = 0 ∧ k_b.2.1 = 0) ∧ ¬ (k_b.1 = 3 ∧ k_b.2.1 = 0) ∧
      isInnerIdx d kₐ ∧ isInnerIdx d k_b ∧
      ep d (kₐ.1, kₐ.2.1) (1 / wordVal d) = ep d (k_b.1, k_b.2.1) (1 / wordVal d) := by
  set α₀ := 1 / wordVal d; have hα₀ := inv_wordVal_mem_matchingInterval hd
  have hα₀Ioc := (I_delta_nonempty_etc hd).2 hα₀
  have hα₀Icc : α₀ ∈ Icc (1 : ℝ) β := ⟨hα₀Ioc.1.le, hα₀Ioc.2⟩
  have hw_pos : 0 < wordVal d := by
    have h1lt : 1 < 1 / wordVal d := hα₀Ioc.1; rw [one_div] at h1lt
    exact inv_pos.mp (zero_lt_one.trans h1lt)
  obtain ⟨hw, he, _, hm⟩ := I_d_determines_expansions hd hα₀
  have hm2 : 2 ≤ d.length := adm_length_ge_two hd.1
  have hmt : d.length - 1 < d.length := by omega
  have hm_succ : d.length - 1 + 1 = d.length := by omega
  have hSm1 : (S α₀)^[d.length] 1 = 0 := by
    rw [S_iterate_eq]
    have hsum : ∑ j ∈ Finset.range d.length, (sSeq α₀ 1 j : ℝ) / β ^ (j + 1) = wordVal d := by
      rw [wordVal_def]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [← dSeq_def, ← matchingWord_getD_of_lt α₀ (Finset.mem_range.mp hj), hw]
    rw [hsum, show α₀ * wordVal d = 1 from div_mul_cancel₀ 1 hw_pos.ne', sub_self, mul_zero]
  have hSm2 : (S α₀)^[d.length] (1 - α₀) = 0 := by
    rw [← (S_iterate_matchingIndex_eq hα₀Icc hm).2.1, hSm1]
  have hiter1 : (S α₀)^[d.length] 1 = S α₀ ((S α₀)^[d.length - 1] 1) := by
    conv_lhs => rw [← hm_succ, Function.iterate_succ_apply']
  have hiter2 : (S α₀)^[d.length] (1 - α₀) = S α₀ ((S α₀)^[d.length - 1] (1 - α₀)) := by
    conv_lhs => rw [← hm_succ, Function.iterate_succ_apply']
  rcases (isBinaryNoConsecOnes_of_adm hd.1).1 (d.getD (d.length - 1) 0)
      (by rw [getD_of_lt' d 0 hmt]; exact List.getElem_mem hmt) with hd0 | hd1
  · have hdig0 : dSeq α₀ (d.length - 1) = 0 := by rw [← matchingWord_getD_of_lt α₀ hmt, hw, hd0]
    have hP0 : (S α₀)^[d.length - 1] 1 = 0 := (mul_eq_zero.mp <| by
      rw [← S_of_mem_J_zero (digitT_eq_zero_iff.mp hdig0), ← hiter1, hSm1]).resolve_left β_ne_zero
    obtain ⟨hp, hnp, _, _⟩ := S_iterate_eq_ep hd hα₀ hmt.le
    refine ⟨(0, ⟨d.length - 1, hmt⟩), (3, ⟨d.length - 1, hmt⟩), by simp,
      by simp; omega, by simp, by simp, by simp; omega,
      by simp only [isInnerIdx, hd0, true_or, ↓reduceIte],
      by simp only [isInnerIdx, hd0, or_true, ↓reduceIte], ?_⟩
    rw [← hp, ← hnp, show (-1 : ℝ) = -(1 : ℝ) by ring, S_iterate_neg, hP0, neg_zero]
  · have hne10 : d ≠ [1, 0] := fun h => by subst h; norm_num at hd1
    have hm4 : 4 ≤ d.length := adm_length_ge_four hd.1 hne10
    have hedig0 : eSeq α₀ (d.length - 1) = 0 := by
      rcases (matching_final_digits hα₀Icc hm (by omega)).2.2 with h | h <;>
        simp only [Prod.mk.injEq] at h
      · have : dSeq α₀ (d.length - 1) = 1 := by rw [← matchingWord_getD_of_lt α₀ hmt, hw, hd1]
        omega
      · exact h.2.2.2
    have he0 : (phiWord d).getD (d.length - 1) 0 = 0 := by
      have h := congrArg (fun l : List ℤ => l.getD (d.length - 1) 0) he
      rw [getD_of_lt' (List.ofFn _) 0 (by rw [List.length_ofFn]; exact hmt),
        List.getElem_ofFn, hedig0] at h
      exact h.symm
    have hQ0 : (S α₀)^[d.length - 1] (1 - α₀) = 0 := (mul_eq_zero.mp <| by
      rw [← S_of_mem_J_zero (digitT_eq_zero_iff.mp hedig0), ← hiter2, hSm2]).resolve_left β_ne_zero
    obtain ⟨_, _, hq, hnq⟩ := S_iterate_eq_ep hd hα₀ hmt.le
    refine ⟨(1, ⟨d.length - 1, hmt⟩), (2, ⟨d.length - 1, hmt⟩), by simp,
      by simp, by simp, by simp, by simp,
      by simp only [isInnerIdx, he0, Fin.reduceEq, or_self, ↓reduceIte],
      by simp only [isInnerIdx, he0, Fin.reduceEq, or_self, ↓reduceIte], ?_⟩
    rw [← hq, ← hnq, show α₀ - 1 = -(1 - α₀) by ring, S_iterate_neg, hQ0, neg_zero]

private lemma card_image_lt_of_collision {α₀ : ℝ} {d : List ℤ}
    (S : Finset (Fin 4 × Fin d.length)) {kₐ k_b : Fin 4 × Fin d.length}
    (ha : kₐ ∈ S) (hb : k_b ∈ S) (hne : kₐ ≠ k_b)
    (heq : ep d (kₐ.1, kₐ.2.1) α₀ = ep d (k_b.1, k_b.2.1) α₀) :
    (S.image (fun k => ep d (k.1, k.2.1) α₀)).card < S.card := by
  classical
  have him : S.image (fun k => ep d (k.1, k.2.1) α₀) =
      (S.erase kₐ).image (fun k => ep d (k.1, k.2.1) α₀) := by
    ext y; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨k, hk, hfk⟩ => ?_, fun ⟨k, ⟨_, hk⟩, hfk⟩ => ⟨k, hk, hfk⟩⟩
    by_cases hka : k = kₐ
    · subst hka; exact ⟨k_b, ⟨hne.symm, hb⟩, heq.symm.trans hfk⟩
    · exact ⟨k, ⟨hka, hk⟩, hfk⟩
  rw [him]; exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem ha)

private lemma jumpSet_fUnnorm_subset {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d) (U : Set ℝ) (S : Finset (Fin 4 × Fin d.length))
    (hS : ∀ k : Fin 4 × Fin d.length, ep d (k.1, k.2.1) α ∈ U → k ∈ S) :
    jumpSet (fUnnorm α) U ⊆ ↑(S.image (fun k => ep d (k.1, k.2.1) α)) := by
  intro x ⟨hxU, hnc⟩; by_contra hnot; apply hnc
  refine continuousAt_fUnnorm_of_ne hd hα fun k hxk => hnot ?_
  rw [Finset.coe_image, mem_image]; exact ⟨k, Finset.mem_coe.mpr (hS k (hxk ▸ hxU)), hxk.symm⟩

private lemma numJumps_fUnnorm_eq_of_good {d : List ℤ} (hd : HasPropertyM d) {α : ℝ}
    (hα : α ∈ matchingInterval d)
    (hiso : ∀ k₁ k₂ : Fin 4 × Fin d.length, k₁ ≠ k₂ →
      ep d (k₁.1, k₁.2.1) α ≠ ep d (k₂.1, k₂.2.1) α)
    (U : Set ℝ) (S : Finset (Fin 4 × Fin d.length))
    (hS : ∀ k : Fin 4 × Fin d.length, ep d (k.1, k.2.1) α ∈ U ↔ k ∈ S) :
    numJumps (fUnnorm α) U = S.card := by
  have heq : jumpSet (fUnnorm α) U = ↑(S.image (fun k => ep d (k.1, k.2.1) α)) := by
    refine Subset.antisymm (jumpSet_fUnnorm_subset hd hα U S fun k hk => (hS k).mp hk) ?_
    rintro x hx; rw [Finset.coe_image, mem_image] at hx; obtain ⟨k, hkS, rfl⟩ := hx
    exact ⟨(hS k).mpr (Finset.mem_coe.mp hkS),
      not_continuousAt_fUnnorm_of_isolated hd hα fun k' hk' => hiso k' k hk'⟩
  rw [numJumps_apply, heq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  exact fun k₁ k₂ h => by_contra fun hne => hiso k₁ k₂ hne h

private lemma numJumps_fUnnorm_all_sets {d : List ℤ} (hd : HasPropertyM d) :
    ∃ (F : Finset ℝ) (N_mid N_in : ℕ),
      N_mid + 2 = 4 * d.length ∧ N_in + 2 ≤ 4 * d.length ∧
      (∀ α ∈ matchingInterval d, α ∉ (F : Set ℝ) →
        numJumps (fUnnorm α) (Ioo (-1) 1) = N_mid ∧
        numJumps (fUnnorm α) univ = 4 * d.length ∧
        numJumps (fUnnorm α) (Ioo (-(1 / β)) (1 / β)) = N_in ∧
        numJumps (fUnnorm α) (Icc (-(1 / β)) (1 / β)) = N_in) ∧
      numJumps (fUnnorm (1 / wordVal d)) (Ioo (-1) 1) < N_mid ∧
      numJumps (fUnnorm (1 / wordVal d)) univ < 4 * d.length ∧
      numJumps (fUnnorm (1 / wordVal d)) (Ioo (-(1 / β)) (1 / β)) < N_in ∧
      numJumps (fUnnorm (1 / wordVal d)) (Icc (-(1 / β)) (1 / β)) < N_in := by
  classical
  have hfin := bad_param_set_finite hd; let F : Finset ℝ := hfin.toFinset
  have hm2 : 2 ≤ d.length := adm_length_ge_two hd.1
  let k_neg : Fin 4 × Fin d.length := (0, ⟨0, by omega⟩)
  let k_pos : Fin 4 × Fin d.length := (3, ⟨0, by omega⟩)
  have hne_np : k_neg ≠ k_pos := by simp [k_neg, k_pos]
  let S_mid : Finset (Fin 4 × Fin d.length) :=
    (Finset.univ : Finset (Fin 4 × Fin d.length)).filter (fun k => k ≠ k_neg ∧ k ≠ k_pos)
  let S_inner : Finset (Fin 4 × Fin d.length) :=
    (Finset.univ : Finset (Fin 4 × Fin d.length)).filter (isInnerIdx d)
  have hcard_univ : (Finset.univ : Finset (Fin 4 × Fin d.length)).card = 4 * d.length := by simp
  have hcard_mid : S_mid.card + 2 = 4 * d.length := by
    have hS : S_mid = (Finset.univ.erase k_neg).erase k_pos := by
      ext k; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_comm]
    rw [hS, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_np.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
    have h8 : 8 ≤ 4 * d.length := by omega
    omega
  have hS_sub : S_inner ⊆ S_mid := fun k hk => by
    rw [Finset.mem_filter] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_, fun h => ?_⟩
    · have := hk.2; rw [h] at this
      simp only [isInnerIdx, k_neg, true_or, ↓reduceIte,
        adm_head_digit hd.1] at this; norm_num at this
    · have := hk.2; rw [h] at this
      simp only [isInnerIdx, k_pos, or_true, ↓reduceIte,
        adm_head_digit hd.1] at this; norm_num at this
  have hle_N : S_inner.card + 2 ≤ 4 * d.length := by
    linarith [Finset.card_le_card hS_sub, hcard_mid]
  have hmem_mid {α : ℝ} (_hα : α ∈ matchingInterval d) {k : Fin 4 × Fin d.length}
      (hk : ep d (k.1, k.2.1) α ∈ Ioo (-1 : ℝ) 1) : k ∈ S_mid := by
    simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hk; have : ep d (0, 0) α = -1 := by simp [ep, epConst, epSlope, pCoeff, wordVal_nil]
      linarith [hk.1]
    · rw [h] at hk; have : ep d (3, 0) α = 1 := by simp [ep, epConst, epSlope, pCoeff, wordVal_nil]
      linarith [hk.2]
  have hα₀ := inv_wordVal_mem_matchingInterval hd
  obtain ⟨kₐ, k_b, hne, _, _, _, _, ha_in, hb_in, heq⟩ := collision_at_inv_wordVal hd
  have ha_in' : kₐ ∈ S_inner := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_in⟩
  have hb_in' : k_b ∈ S_inner := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_in⟩
  have hdrop (U : Set ℝ) (S : Finset (Fin 4 × Fin d.length)) (haS : kₐ ∈ S) (hbS : k_b ∈ S)
      (hU : ∀ k, ep d (k.1, k.2.1) (1 / wordVal d) ∈ U → k ∈ S) :
      numJumps (fUnnorm (1 / wordVal d)) U < S.card := by
    rw [numJumps_apply]
    exact lt_of_le_of_lt ((Set.ncard_le_ncard (jumpSet_fUnnorm_subset hd hα₀ U S hU)
      (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _))
      (card_image_lt_of_collision S haS hbS hne heq)
  refine ⟨F, S_mid.card, S_inner.card, hcard_mid, hle_N, fun α hα hαF => ?_,
    hdrop (Ioo (-1) 1) S_mid (hS_sub ha_in') (hS_sub hb_in') (fun _ => hmem_mid hα₀),
    hcard_univ ▸ hdrop univ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _),
    hdrop (Ioo (-(1 / β)) (1 / β)) S_inner ha_in' hb_in' (fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_Icc_inv_β_iff_isInnerIdx hd hα₀ k).mp ⟨hk.1.le, hk.2.le⟩⟩),
    hdrop (Icc (-(1 / β)) (1 / β)) S_inner ha_in' hb_in' (fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_Icc_inv_β_iff_isInnerIdx hd hα₀ k).mp hk⟩)⟩
  have hnot : α ∉ _ := fun h => hαF (hfin.mem_toFinset.mpr h)
  have hiso : ∀ k₁ k₂ : Fin 4 × Fin d.length, k₁ ≠ k₂ →
      ep d (k₁.1, k₁.2.1) α ≠ ep d (k₂.1, k₂.2.1) α :=
    fun k₁ k₂ hne' h => hnot (Or.inl ⟨k₁, k₂, hne', h⟩)
  have hk_not03 {k : Fin 4 × Fin d.length} (hk : k ∈ S_mid) :
      ¬ (k.1 = 0 ∧ k.2.1 = 0) ∧ ¬ (k.1 = 3 ∧ k.2.1 = 0) := by
    simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨fun h => hk.1 (Prod.ext h.1 (Fin.ext h.2)), fun h => hk.2 (Prod.ext h.1 (Fin.ext h.2))⟩
  have hIoo_iff (k : Fin 4 × Fin d.length) : ep d (k.1, k.2.1) α ∈ Ioo (-1 : ℝ) 1 ↔ k ∈ S_mid := by
    refine ⟨hmem_mid hα, fun hk => ?_⟩
    have hIcc := (ep_ordered_and_mem_Icc hd hα k.2).2.2 k.1; obtain ⟨h0, h3⟩ := hk_not03 hk
    exact ⟨lt_of_le_of_ne hIcc.1 fun h => hnot (Or.inr ⟨k, h0, h3, by simp [h.symm]⟩),
      lt_of_le_of_ne hIcc.2 fun h => hnot (Or.inr ⟨k, h0, h3, by simp [h]⟩)⟩
  have hIccβ_iff (k : Fin 4 × Fin d.length) :
      ep d (k.1, k.2.1) α ∈ Icc (-(1 / β)) (1 / β) ↔ k ∈ S_inner := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact mem_Icc_inv_β_iff_isInnerIdx hd hα k
  have hIooβ_iff (k : Fin 4 × Fin d.length) :
      ep d (k.1, k.2.1) α ∈ Ioo (-(1 / β)) (1 / β) ↔ k ∈ S_inner := by
    rw [← hIccβ_iff k]
    refine ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h => ?_⟩
    obtain ⟨h0, h3⟩ := hk_not03 (hS_sub ((hIccβ_iff k).mp h))
    exact ⟨lt_of_le_of_ne h.1 fun heq' => hnot (Or.inr ⟨k, h0, h3, by simp [heq'.symm]⟩),
      lt_of_le_of_ne h.2 fun heq' => hnot (Or.inr ⟨k, h0, h3, by simp [heq']⟩)⟩
  exact ⟨numJumps_fUnnorm_eq_of_good hd hα hiso (Ioo (-1) 1) S_mid hIoo_iff,
    hcard_univ ▸ numJumps_fUnnorm_eq_of_good hd hα hiso univ Finset.univ (fun _ => by simp),
    numJumps_fUnnorm_eq_of_good hd hα hiso (Ioo (-(1 / β)) (1 / β)) S_inner hIooβ_iff,
    numJumps_fUnnorm_eq_of_good hd hα hiso (Icc (-(1 / β)) (1 / β)) S_inner hIccβ_iff⟩

/-! ### Main theorems -/

/-- Remark (`.tex:932–935`, `f_α`): on every matching interval `I_d`, the number of discontinuities
of `f_α` on `(-1, 1)` and on `ℝ` is constant (`N` and `N + 2`) outside a finite exceptional set `F`,
strictly decreases at `α = 1 / v(d)`, and is non-constant on `I_d`. -/
theorem fDensity_numJumps_on_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    ∃ (F : Finset ℝ) (N : ℕ),
      (∀ α ∈ matchingInterval d, α ∉ (F : Set ℝ) →
        numJumps (fDensity α) (Ioo (-1) 1) = N ∧ numJumps (fDensity α) univ = N + 2) ∧
      numJumps (fDensity (1 / wordVal d)) (Ioo (-1) 1) < N ∧
      numJumps (fDensity (1 / wordVal d)) univ < N + 2 ∧
      ¬ (∀ α₁ ∈ matchingInterval d, ∀ α₂ ∈ matchingInterval d,
        numJumps (fDensity α₁) (Ioo (-1) 1) = numJumps (fDensity α₂) (Ioo (-1) 1)) := by
  obtain ⟨F, N_mid, _, hmid, _, hgen, h1, h2, _, _⟩ := numJumps_fUnnorm_all_sets hd
  have hα₀ := inv_wordVal_mem_matchingInterval hd
  refine ⟨F, N_mid, fun α hα hF => ?_, ?_, ?_, fun hconst => ?_⟩
  · rw [numJumps_fDensity_eq hd hα, numJumps_fDensity_eq hd hα, hmid]
    exact ⟨(hgen α hα hF).1, (hgen α hα hF).2.1⟩
  · rw [numJumps_fDensity_eq hd hα₀]; exact h1
  · rw [numJumps_fDensity_eq hd hα₀, hmid]; exact h2
  · obtain ⟨α₁, hα₁, hα₁F⟩ :=
      ((matchingInterval_infinite hd).sdiff (Finset.finite_toSet F)).nonempty
    have hc := hconst (1 / wordVal d) hα₀ α₁ hα₁
    rw [numJumps_fDensity_eq hd hα₀, numJumps_fDensity_eq hd hα₁, (hgen α₁ hα₁ hα₁F).1] at hc
    omega

/-- Remark (`.tex:932–935`, `g_α`): on every matching interval `I_d`, the number of discontinuities
of `g_α` on `(-1, 1)` and on `ℝ` is constant (`N₁` and `N₂` with `N₁ + 2 ≤ N₂`) outside a finite
exceptional set `F`, strictly decreases at `α = 1 / v(d)`, and is non-constant on `I_d`. -/
theorem gDensity_numJumps_on_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    ∃ (F : Finset ℝ) (N₁ N₂ : ℕ), N₁ + 2 ≤ N₂ ∧
      (∀ α ∈ matchingInterval d, α ∉ (F : Set ℝ) →
        numJumps (gDensity α) (Ioo (-1) 1) = N₁ ∧ numJumps (gDensity α) univ = N₂) ∧
      numJumps (gDensity (1 / wordVal d)) (Ioo (-1) 1) < N₁ ∧
      numJumps (gDensity (1 / wordVal d)) univ < N₂ ∧
      ¬ (∀ α₁ ∈ matchingInterval d, ∀ α₂ ∈ matchingInterval d,
        numJumps (gDensity α₁) (Ioo (-1) 1) = numJumps (gDensity α₂) (Ioo (-1) 1)) := by
  obtain ⟨F, _, N_in, _, hle, hgen, _, h2, h3, _⟩ := numJumps_fUnnorm_all_sets hd
  have hα₀ := inv_wordVal_mem_matchingInterval hd
  refine ⟨F, N_in, 4 * d.length, hle, fun α hα hF => ?_, ?_, ?_, fun hconst => ?_⟩
  · rw [numJumps_gDensity_eq_image hd hα, image_div_β_Ioo,
      numJumps_gDensity_eq_image hd hα, image_div_β_univ]
    exact ⟨(hgen α hα hF).2.2.1, (hgen α hα hF).2.1⟩
  · rw [numJumps_gDensity_eq_image hd hα₀, image_div_β_Ioo]; exact h3
  · rw [numJumps_gDensity_eq_image hd hα₀, image_div_β_univ]; exact h2
  · obtain ⟨α₁, hα₁, hα₁F⟩ :=
      ((matchingInterval_infinite hd).sdiff (Finset.finite_toSet F)).nonempty
    have hc := hconst (1 / wordVal d) hα₀ α₁ hα₁
    rw [numJumps_gDensity_eq_image hd hα₀, image_div_β_Ioo,
      numJumps_gDensity_eq_image hd hα₁, image_div_β_Ioo, (hgen α₁ hα₁ hα₁F).2.2.1] at hc
    omega

/-- Remark (`.tex:932–935`, `g_α` on `[-1, 1]`): the generic jump count of `g_α` on `[-1, 1]`
equals the generic jump count `N₁` on `(-1, 1)` outside `F` and drops below `N₁` at
`α = 1 / v(d)`. -/
theorem gDensity_numJumps_Icc_on_matchingInterval {d : List ℤ} (hd : HasPropertyM d) :
    ∃ (F : Finset ℝ) (N₁ : ℕ),
      (∀ α ∈ matchingInterval d, α ∉ (F : Set ℝ) →
        numJumps (gDensity α) (Ioo (-1) 1) = N₁ ∧ numJumps (gDensity α) (Icc (-1) 1) = N₁) ∧
      numJumps (gDensity (1 / wordVal d)) (Ioo (-1) 1) < N₁ ∧
      numJumps (gDensity (1 / wordVal d)) (Icc (-1) 1) < N₁ := by
  obtain ⟨F, _, N_in, _, _, hgen, _, _, h3, h4⟩ := numJumps_fUnnorm_all_sets hd
  have hα₀ := inv_wordVal_mem_matchingInterval hd
  refine ⟨F, N_in, fun α hα hF => ?_, ?_, ?_⟩
  · rw [numJumps_gDensity_eq_image hd hα, image_div_β_Ioo,
      numJumps_gDensity_eq_image hd hα, image_div_β_Icc]
    exact ⟨(hgen α hα hF).2.2.1, (hgen α hα hF).2.2.2⟩
  · rw [numJumps_gDensity_eq_image hd hα₀, image_div_β_Ioo]; exact h3
  · rw [numJumps_gDensity_eq_image hd hα₀, image_div_β_Icc]; exact h4

end Papers.arxiv_2301_08623
