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

public import Papers.arxiv_2301_08623.Cascades
public import Papers.arxiv_2301_08623.MatchingAE
public import Papers.arxiv_2301_08623.ReciprocalExpansions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 (Part 2a): Exceptional Matching Words, Proposition 2.11, and Normalizer Sum

This module formalizes the first part of Subsection 2.2's classification and Section 3.2's
orbit-difference block decomposition for symmetric golden maps `S_α` (`α ∈ [1, β]`) in Dajani
and Sanderson (arXiv:2301.08623).

## Main declarations
- `matchingWord_length`, `matchingWord_getD_of_lt`: basic accessors for `matchingWord`.
- `hasPropertyM_one_zero`, `hasPropertyM_one_zero_zero_one`: Property `M` for the exceptional
  words `10` and `1001`, and explicit interval formulas `matchingInterval_one_zero` and
  `matchingInterval_one_zero_zero_one`.
- `matching_implies_property_M`: Proposition 2.11 (`matching_implies_property_M`), showing that
  every matching word `d = d_1 ⋯ d_{m(α)}` satisfies Property `M` and `φ(d) = e_1 ⋯ e_{m(α)}`,
  together with `isUnexceptionalM_matchingWord` for `α ∈ (1, 1 + 1/β³)`.
- `orbit_diff_blockWord` and `sum_orbit_diff_eq_mul_wordVal_XiWord`: exact orbit differences
  `S_α^t(1) - S_α^t(1 - α)` along the admissible block decomposition and the resulting
  normalizer sum `∑_{t=0}^{m-1} β^{-(t+1)} (S_α^t(1) - S_α^t(1 - α)) = α v(Ξ(d))` used in
  Equation (15) of Subsection 3.2.

## Source correspondence
Compiled LaTeX lines 463–479 (`matching_implies_property_M`) and lines 978–989
(`normalizer_computation`) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex`
(arXiv:2301.08623v1).
-/

public section

namespace Papers.arxiv_2301_08623

open Set

/-! ### List, sequence, and block-position helpers -/

private lemma getD_of_lt {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma getD_append_left {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : i < u.length) :
    (u ++ v).getD i a = u.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : u.length ≤ i) :
    (u ++ v).getD i a = v.getD (i - u.length) a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma list_ext_getD {w₁ w₂ : List ℤ} (hlen : w₁.length = w₂.length)
    (h : ∀ i < w₁.length, w₁.getD i 0 = w₂.getD i 0) : w₁ = w₂ := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hi := h i h1
  rwa [getD_of_lt w₁ 0 h1, getD_of_lt w₂ 0 h2] at hi

private lemma ofFn_shift_eq_append (f : ℕ → ℤ) (j n : ℕ) (a b : List ℤ)
    (hlen : a.length + b.length = n)
    (ha : List.ofFn (fun i : Fin a.length => f (j + i)) = a)
    (hb : List.ofFn (fun i : Fin b.length => f (j + a.length + i)) = b) :
    List.ofFn (fun i : Fin n => f (j + i)) = a ++ b := by
  apply list_ext_getD (by simp only [List.length_ofFn, List.length_append, hlen])
  intro i hi; simp only [List.length_ofFn] at hi
  rw [getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi)]; simp only [List.getElem_ofFn]
  by_cases hia : i < a.length
  · rw [getD_append_left _ _ 0 hia, ← ha,
      getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hia)]
    simp only [List.getElem_ofFn]
  · rw [getD_append_right _ _ 0 (by omega), ← hb,
      getD_of_lt _ 0 (by simp only [List.length_ofFn]; omega)]
    simp only [List.getElem_ofFn, show j + a.length + (i - a.length) = j + i by omega]

/-- The matching word `matchingWord α m` has length `m`. -/
lemma matchingWord_length (α : ℝ) (m : ℕ) : (matchingWord α m).length = m := by
  simp only [matchingWord_def, List.length_ofFn]

/-- For `i < m`, the `i`-th digit of `matchingWord α m` equals `dSeq α i`. -/
lemma matchingWord_getD_of_lt (α : ℝ) {m i : ℕ} (hi : i < m) :
    (matchingWord α m).getD i 0 = dSeq α i := by
  rw [matchingWord_def, getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi)]
  simp only [List.getElem_ofFn]

private lemma blockPos_zero (bs : List (Fin 3)) : blockPos bs 0 = 1 := by
  simp [blockPos_def]

private lemma blockPos_succ (bs : List (Fin 3)) {k : ℕ} (hk : k < bs.length) :
    blockPos bs (k + 1) = blockPos bs k + (wBlock (bs.getD k 0)).length := by
  simp only [blockPos_def, getD_of_lt bs 0 hk, List.take_succ_eq_append_getElem hk,
    List.flatMap_append, List.flatMap_singleton, List.length_append]
  omega

private lemma blockPos_length_eq (bs : List (Fin 3)) :
    blockPos bs bs.length = (blockWord bs).length - 1 := by
  simp [blockPos_def, blockWord_def]; omega

private lemma shift_sSeq (α x : ℝ) (j : ℕ) : shift j (sSeq α x) = sSeq α ((S α)^[j] x) := by
  ext k
  rw [shift_def, sSeq_def, sSeq_def, ← Function.iterate_add_apply, Nat.add_comm k j]

private lemma seqLe_shift_padZero_of_sSeq {α : ℝ} {m : ℕ} {d u : List ℤ}
    (hd_bin : IsBinaryNoConsecOnes d) (hu_len : u.length = m)
    {s : ℕ → ℤ} (hs_u : ∀ i < m, s i = u.getD i 0)
    (hs_le : ∀ j : ℕ, seqLe (shift j s) (dSeq α))
    (hd_eq : ∀ i < m, dSeq α i = d.getD i 0) (j : ℕ) :
    seqLe (shift j (padZero u)) (padZero d) := by
  by_contra hnot
  obtain ⟨k, hpre, hlt⟩ := not_seqLe_iff_seqLt.mp hnot
  simp only [shift_def, padZero_def] at hpre hlt
  have hd_nn : (0 : ℝ) ≤ (d.getD k 0 : ℝ) := getD_nonneg_of_binary hd_bin k
  have hu_pos : 0 < u.getD (k + j) 0 := by
    have : (d.getD k 0 : ℝ) < (u.getD (k + j) 0 : ℝ) := by exact_mod_cast hlt
    have : (0 : ℝ) < (u.getD (k + j) 0 : ℝ) := lt_of_le_of_lt hd_nn this
    exact_mod_cast this
  have hkj_lt : k + j < m := by
    by_contra hge
    have h0 : u.getD (k + j) 0 = 0 := padZero_getD_eq_zero (by omega)
    omega
  have hk_lt : k < m := by omega
  refine not_seqLt_iff_seqLe.mpr (hs_le j) ⟨k, fun i hi => ?_, ?_⟩
  · simp only [shift_def]
    rw [hd_eq i (by omega), hpre i hi, hs_u (i + j) (by omega)]
  · simp only [shift_def]
    rw [hd_eq k hk_lt, hs_u (k + j) hkj_lt]; exact hlt

private lemma blockPos_mono (bs : List (Fin 3)) {a b : ℕ} (hab : a ≤ b) :
    blockPos bs a ≤ blockPos bs b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [blockPos_def, List.take_add_one, List.flatMap_append, List.length_append] at ih ⊢
    omega

/-! ### Exceptional matching words and intervals -/

private lemma hasPropertyM_of_fin {d e : List ℤ} (hadm : IsAdmissibleBlockForm d)
    {n : ℕ} (hdlen : d.length = n) (he_eq : negWord (phiWord d) = e) (helen : e.length = n)
    (hfin : ∀ w ∈ ([d, e] : List (List ℤ)), ∀ j < n,
      (∀ k < n, w.getD (k + j) 0 = d.getD k 0) ∨
        ∃ k < n, (∀ i < k, w.getD (i + j) 0 = d.getD i 0) ∧ w.getD (k + j) 0 < d.getD k 0) :
    HasPropertyM d := by
  refine ⟨hadm, fun j => ?_⟩
  rw [he_eq]
  have hcheck (w : List ℤ) (hwmem : w ∈ ([d, e] : List (List ℤ))) (hwlen : w.length = n) :
      seqLe (shift j (padZero w)) (padZero d) := by
    by_cases hj : j < n
    · rcases hfin w hwmem j hj with hall | ⟨k, _, hpre, hlt⟩
      · left; ext k
        by_cases hk : k < n
        · exact hall k hk
        · simp [shift_def, padZero_getD_eq_zero (show w.length ≤ k + j by omega),
            padZero_getD_eq_zero (show d.length ≤ k by omega)]
      · exact Or.inr ⟨k, hpre, hlt⟩
    · right; refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      have hd0 : padZero d 0 = 1 := by rcases hadm with rfl | ⟨_, _, rfl⟩ <;> rfl
      simp only [shift_def, padZero_getD_eq_zero (show w.length ≤ 0 + j by omega), hd0]; norm_num
  exact ⟨hcheck d (by simp) hdlen, hcheck e (by simp) helen⟩

/-- The exceptional word `[1, 0]` satisfies Property `M`. -/
theorem hasPropertyM_one_zero : HasPropertyM [1, 0] :=
  hasPropertyM_of_fin (e := [0, 1]) (Or.inl rfl) rfl rfl rfl (by decide)

/-- The exceptional word `[1, 0, 0, 1]` satisfies Property `M`. -/
theorem hasPropertyM_one_zero_zero_one : HasPropertyM [1, 0, 0, 1] :=
  hasPropertyM_of_fin (e := [0, 0, 1, 0])
    (Or.inr ⟨[0], ⟨by decide, by decide, by decide⟩, rfl⟩) rfl (by decide) rfl (by decide)

/-- Explicit formula `I_{10} = (1 + 1/β², β]`. -/
theorem matchingInterval_one_zero : matchingInterval [1, 0] = Ioc (1 + 1 / β ^ 2) β := rfl

/-- Explicit formula `I_{1001} = (1 + 1/β³, 1 + 1/β²)`. -/
theorem matchingInterval_one_zero_zero_one :
    matchingInterval [1, 0, 0, 1] = Ioo (1 + 1 / β ^ 3) (1 + 1 / β ^ 2) := by
  have hβ := β_ne_zero
  have hv : wordVal [1, 0, 0, 1] = 1 / β + 1 / β ^ 4 := by
    simp [wordVal_cons, wordVal_nil]; field_simp
  have hne : ([1, 0, 0, 1] : List ℤ) ≠ [1, 0] := by decide
  have hm : alphaMinus [1, 0, 0, 1] = 1 + 1 / β ^ 3 := by
    simp only [alphaMinus_def, hne, ↓reduceIte, hv, List.length_cons, List.length_nil,
      List.getLastD_cons, List.getLastD_nil, Int.toNat_one, pow_one]
    have hden : β ^ 4 * (1 / β + 1 / β ^ 4) + β ≠ 0 := by positivity [β_pos]
    rw [div_eq_iff hden, inv_β_pow_four_eq, inv_β_cube_eq, β_pow_four, inv_β_eq]
    nlinarith [β_sq]
  have hp : alphaPlus [1, 0, 0, 1] = 1 + 1 / β ^ 2 := by
    simp only [alphaPlus_def, hne, ↓reduceIte, hv, List.length_cons, List.length_nil,
      List.getLastD_cons, List.getLastD_nil, Int.toNat_one, Nat.sub_self, pow_zero]
    have hden : β ^ 4 * (1 / β + 1 / β ^ 4) - 1 ≠ 0 := by
      have : β ^ 4 * (1 / β + 1 / β ^ 4) - 1 = β ^ 3 := by field_simp; ring
      rw [this]; exact pow_ne_zero 3 hβ
    rw [div_eq_iff hden, inv_β_pow_four_eq, inv_β_sq_eq, β_pow_four, inv_β_eq]
    nlinarith [β_sq]
  simp only [matchingInterval_def, hne, ↓reduceIte, hm, hp]

/-! ### Cycle decomposition in the difference graph, Proposition 2.11, and Section 3.2 blocks -/

private lemma cycle_decomp_of_diff_eq_div_β {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) (hm3 : 3 ≤ m) :
    ∀ (rem j : ℕ), m - 3 - j = rem → j ≤ m - 3 →
      (S α)^[j] 1 - (S α)^[j] (1 - α) = α / β →
      ∃ bsInit : List (Fin 3),
        j + (bsInit.flatMap wBlock).length = m - 3 ∧
        List.ofFn (fun i : Fin (m - 3 - j) => dSeq α (j + i)) = bsInit.flatMap wBlock ∧
        List.ofFn (fun i : Fin (m - 3 - j) => eSeq α (j + i)) =
          negWord ((bsInit.map dualBlock).flatMap wBlock) ∧
        ∀ k < bsInit.length,
          let p := j + ((bsInit.take k).flatMap wBlock).length
          (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
          (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
          (bsInit.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
  obtain ⟨_, _, hne_lt⟩ := S_iterate_matchingIndex_eq hα hm
  obtain ⟨hdiff_m3, _, hfin_dig⟩ := matching_final_digits hα hm (by omega)
  have hα0 : 0 < α := by linarith [hα.1]
  have hα_ne_div : α ≠ α / β := fun h => by
    nlinarith [(eq_div_iff β_ne_zero).mp h, one_lt_β]
  have hα_ne_βα : α ≠ β * α := fun h => by nlinarith [one_lt_β]
  have hβα_ne_div : β * α ≠ α / β := fun h => by
    nlinarith [one_lt_β, div_lt_self hα0 one_lt_β]
  have hdiff_m2 : (S α)^[m - 2] 1 - (S α)^[m - 2] (1 - α) = α := by
    have htr := (transition_of_diff_eq_div_β hα hdiff_m3).2
    have h00 : dSeq α (m - 3) = 0 ∧ eSeq α (m - 3) = 0 := by
      rcases hfin_dig with h | h <;> simp only [Prod.mk.injEq] at h <;> exact ⟨h.1.1, h.2.1⟩
    rw [show m - 3 + 1 = m - 2 by omega, h00.1, h00.2] at htr; simpa using htr
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro j hrem hj_le hj_diff
    by_cases hrem0 : rem = 0
    · subst hrem0; have hrem_eq : m - 3 = j := by omega
      refine ⟨[], by simp; omega,
        list_ext_getD (by simp [hrem_eq]) fun i hi => by simp [hrem_eq] at hi,
        list_ext_getD (by simp [negWord_length, hrem_eq]) fun i hi => by simp [hrem_eq] at hi,
        fun k hk => by simp at hk⟩
    · have hj_lt : j < m - 3 := by omega
      obtain ⟨hp0, hnext0⟩ := transition_of_diff_eq_div_β hα hj_diff
      have h00 : dSeq α j = 0 ∧ eSeq α j = 0 := by
        rcases hp0 with h | h | h
        · obtain ⟨hd, he⟩ := Prod.mk.inj h
          rw [hd, he] at hnext0; simp only [one_ne_zero, false_and, ↓reduceIte] at hnext0
          exact absurd (sub_eq_zero.mp hnext0) (hne_lt (j + 1) (by omega))
        · obtain ⟨hd, he⟩ := Prod.mk.inj h
          rw [hd, he, ite_eq_right (by decide : ¬ ((0 : ℤ) = 0 ∧ (-1 : ℤ) = 0))] at hnext0
          exact absurd (sub_eq_zero.mp hnext0) (hne_lt (j + 1) (by omega))
        · exact Prod.mk.inj h
      have hj1_diff : (S α)^[j + 1] 1 - (S α)^[j + 1] (1 - α) = α := by
        rw [h00.1, h00.2] at hnext0; simpa using hnext0
      obtain ⟨hp1, hnext1⟩ := transition_of_diff_eq_α hα hj1_diff
      have prepend_step (b : Fin 3) (len : ℕ) (hlen_eq : (wBlock b).length = len)
          (hdb_len : (wBlock (dualBlock b)).length = len) (hj_step : j + len ≤ m - 3)
          (hdiff_step : (S α)^[j + len] 1 - (S α)^[j + len] (1 - α) = α / β)
          (hd_blk : List.ofFn (fun i : Fin len => dSeq α (j + i)) = wBlock b)
          (he_blk : List.ofFn (fun i : Fin len => eSeq α (j + i)) =
            negWord (wBlock (dualBlock b)))
          (hb1 : b = 1 → (S α)^[j + 2] 1 - (S α)^[j + 2] (1 - α) = β * α) :
          ∃ bsInit : List (Fin 3),
            j + (bsInit.flatMap wBlock).length = m - 3 ∧
            List.ofFn (fun i : Fin (m - 3 - j) => dSeq α (j + i)) = bsInit.flatMap wBlock ∧
            List.ofFn (fun i : Fin (m - 3 - j) => eSeq α (j + i)) =
              negWord ((bsInit.map dualBlock).flatMap wBlock) ∧
            ∀ k < bsInit.length,
              let p := j + ((bsInit.take k).flatMap wBlock).length
              (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
              (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
              (bsInit.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
        have hlen_pos : 0 < len := by
          have : 0 < (wBlock b).length := by fin_cases b <;> decide
          omega
        obtain ⟨bs', hlen', hd', he', horb'⟩ :=
          ih (m - 3 - (j + len)) (by omega) (j + len) rfl hj_step hdiff_step
        refine ⟨b :: bs', by simp only [List.flatMap_cons, List.length_append, hlen_eq]; omega,
          ?_, ?_, ?_⟩
        · rw [List.flatMap_cons]
          exact ofFn_shift_eq_append (dSeq α) j (m - 3 - j) (wBlock b) (bs'.flatMap wBlock)
            (by simp only [hlen_eq]; omega) (by cases hlen_eq; exact hd_blk)
            (by rw [show (bs'.flatMap wBlock).length = m - 3 - (j + len) by omega]; cases hlen_eq
                exact hd')
        · rw [List.map_cons, List.flatMap_cons, negWord_append]
          exact ofFn_shift_eq_append (eSeq α) j (m - 3 - j)
            (negWord (wBlock (dualBlock b))) (negWord ((bs'.map dualBlock).flatMap wBlock))
            (by simp only [negWord_length, hdb_len, flatMap_wBlock_dual_length]; omega)
            (by rw [negWord_length] at *; cases hdb_len; exact he_blk)
            (by rw [negWord_length (wBlock (dualBlock b)), negWord_length,
                  show ((bs'.map dualBlock).flatMap wBlock).length = m - 3 - (j + len) by
                    rw [flatMap_wBlock_dual_length]; omega]; cases hdb_len; exact he')
        · intro k hk; cases k with
          | zero =>
            simp only [List.take_zero, List.flatMap_nil, List.length_nil, add_zero,
              List.getD_cons_zero]
            exact ⟨hj_diff, hj1_diff, hb1⟩
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, hlen_eq,
              List.getD_cons_succ, ← Nat.add_assoc]
            exact horb' k' hk
      have two_step (b : Fin 3) (hb_len : (wBlock b).length = 2)
          (hdb_len : (wBlock (dualBlock b)).length = 2)
          (hd_w : wBlock b = [0, dSeq α (j + 1)])
          (he_w : wBlock (dualBlock b) = [0, -eSeq α (j + 1)])
          (hj2_diff : (S α)^[j + 2] 1 - (S α)^[j + 2] (1 - α) = α / β) :
          ∃ bsInit : List (Fin 3),
            j + (bsInit.flatMap wBlock).length = m - 3 ∧
            List.ofFn (fun i : Fin (m - 3 - j) => dSeq α (j + i)) = bsInit.flatMap wBlock ∧
            List.ofFn (fun i : Fin (m - 3 - j) => eSeq α (j + i)) =
              negWord ((bsInit.map dualBlock).flatMap wBlock) ∧
            ∀ k < bsInit.length,
              let p := j + ((bsInit.take k).flatMap wBlock).length
              (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
              (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
              (bsInit.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
        have hj2_le : j + 2 ≤ m - 3 := by
          by_contra hgt; have heq : j + 2 = m - 2 := by have := hj_lt; omega
          rw [heq, hdiff_m2] at hj2_diff; exact hα_ne_div hj2_diff
        refine prepend_step b 2 hb_len hdb_len hj2_le hj2_diff
          (list_ext_getD (by simp [hb_len]) fun i hi => by
            simp at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hd_w, h00.1])
          (list_ext_getD (by simp [hdb_len, negWord_length]) fun i hi => by
            simp at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp [he_w, negWord_def, h00.2])
          (fun h => by subst h; cases hb_len)
      rcases hp1 with h10 | h01 | h00_1
      · obtain ⟨hd1, he1⟩ := Prod.mk.inj h10
        exact two_step 2 rfl rfl (by simp [wBlock_two, hd1])
          (by simp [dualBlock_two, wBlock_zero, he1])
          (by rw [hd1, he1] at hnext1; simpa using hnext1)
      · obtain ⟨hd1, he1⟩ := Prod.mk.inj h01
        exact two_step 0 rfl rfl (by simp [wBlock_zero, hd1])
          (by simp [dualBlock_zero, wBlock_two, he1])
          (by rw [hd1, he1] at hnext1; simpa using hnext1)
      · obtain ⟨hd1, he1⟩ := Prod.mk.inj h00_1
        have hj2_diff : (S α)^[j + 2] 1 - (S α)^[j + 2] (1 - α) = β * α := by
          rw [hd1, he1] at hnext1; simpa using hnext1
        have hj3_le : j + 3 ≤ m - 3 := by
          by_contra hgt
          rcases (show j + 2 = m - 3 ∨ j + 2 = m - 2 by have := hj_lt; omega) with heq | heq
          · rw [heq, hdiff_m3] at hj2_diff; exact hβα_ne_div hj2_diff.symm
          · rw [heq, hdiff_m2] at hj2_diff; exact hα_ne_βα hj2_diff
        obtain ⟨hp2, hj3_diff⟩ := transition_of_diff_eq_β_mul_α hα hj2_diff
        obtain ⟨hd2, he2⟩ := Prod.mk.inj hp2
        refine prepend_step 1 3 rfl rfl hj3_le (by simpa [Nat.add_assoc] using hj3_diff)
          (list_ext_getD (by simp [wBlock_one]) fun i hi => by
            simp at hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
              simp [wBlock_one, h00.1, hd1, hd2])
          (list_ext_getD (by simp [dualBlock_one, wBlock_one, negWord_length]) fun i hi => by
            simp at hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
              simp [dualBlock_one, wBlock_one, negWord_def, h00.2, he1, he2])
          (fun _ => hj2_diff)

private lemma unexceptional_matchingWord_decomp {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) (1 + 1 / β ^ 3))
    {m : ℕ} (hm : matchingIndex α = (m : ℕ∞)) :
    4 ≤ m ∧
    ∃ bs : List (Fin 3), ValidBlocks bs ∧ bs.headD 0 = 2 ∧
      matchingWord α m = blockWord bs ∧
      List.ofFn (fun i : Fin m => eSeq α i) = phiWord (matchingWord α m) ∧
      ∀ k < bs.length,
        let p := blockPos bs k
        (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
        (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
        (bs.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
  have hαIcc : α ∈ Icc (1 : ℝ) β :=
    ⟨hα.1.le, (hα.2.trans (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le⟩
  obtain ⟨_, hmeq, _⟩ := S_iterate_matchingIndex_eq hαIcc hm
  obtain ⟨hS1, gS1, hS2, gS2, _, _, hd_init, he_init⟩ := orbit_case_v hα
  have hd0123 := Prod.mk.inj hd_init
  have hd123 := Prod.mk.inj hd0123.2
  have hd23 := Prod.mk.inj hd123.2
  have he012 := Prod.mk.inj he_init
  have he12 := Prod.mk.inj he012.2
  have hdiff1 : (S α)^[1] 1 - (S α)^[1] (1 - α) = α / β := by
    rw [Function.iterate_one, S_one, S_one_sub_α hαIcc, div_eq_mul_one_div, inv_β_eq]; ring
  have hm4 : 4 ≤ m := by
    by_contra hlt4
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
    · rw [Function.iterate_one] at hmeq
      have : (0 : ℝ) < 1 / β ^ 2 := by positivity [β_pos]
      linarith [hS1.1, gS1.2]
    · linarith [hS2.1, gS2.2, inv_β_pos]
    · have htr2 := (transition_of_diff_eq_div_β hαIcc hdiff1).2
      rw [hd123.1, he12.1] at htr2; simp only [and_self, ↓reduceIte] at htr2
      have htr3 := (transition_of_diff_eq_α hαIcc htr2).2
      rw [hd23.1, he12.2] at htr3; simp only [one_ne_zero, false_and, ↓reduceIte] at htr3
      rw [hmeq, sub_self] at htr3; linarith [div_pos (by linarith [hαIcc.1] : 0 < α) β_pos]
  obtain ⟨hdiff_m3, _, hfin_dig⟩ := matching_final_digits hαIcc hm (by omega)
  have hdiff_m2 : (S α)^[m - 2] 1 - (S α)^[m - 2] (1 - α) = α := by
    have htr := (transition_of_diff_eq_div_β hαIcc hdiff_m3).2
    have h00 : dSeq α (m - 3) = 0 ∧ eSeq α (m - 3) = 0 := by
      rcases hfin_dig with h | h <;> simp only [Prod.mk.injEq] at h <;> exact ⟨h.1.1, h.2.1⟩
    rw [show m - 3 + 1 = m - 2 by omega, h00.1, h00.2] at htr; simpa using htr
  obtain ⟨bsInit, hlen_init, hd_init_fn, he_init_fn, horb_init⟩ :=
    cycle_decomp_of_diff_eq_div_β hαIcc hm (by omega) (m - 4) 1 (by omega) (by omega) hdiff1
  have split_m3 (f : ℕ → ℤ) (p : List ℤ) (suf : List ℤ) (hp_len : p.length = m - 3)
      (hp_fn : List.ofFn (fun i : Fin (m - 3) => f (0 + i)) = p)
      (hsuf_eq : [f (m - 3), f (m - 2), f (m - 1)] = suf) :
      List.ofFn (fun i : Fin m => f i) = p ++ suf := by
    have hsuf_len : suf.length = 3 := by rw [← hsuf_eq]; rfl
    conv_lhs => rw [show m = p.length + 3 by omega]; arg 1; ext i; rw [← Nat.zero_add (i : ℕ)]
    refine ofFn_shift_eq_append f 0 _ p suf (by omega) (by rw [hp_len]; exact hp_fn) ?_
    rw [← hsuf_eq]
    refine list_ext_getD (by simp only [List.length_ofFn, List.length_cons, List.length_nil])
      fun i hi => ?_
    simp only [List.length_ofFn, List.length_cons, List.length_nil] at hi
    rw [getD_of_lt _ 0 (by simp only [List.length_ofFn]; exact hi)]
    simp only [List.getElem_ofFn, zero_add, hp_len]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega]
  have build_bs (bLast : Fin 3) (hbLast : bLast = 0 ∨ bLast = 2)
      (hd_end : [dSeq α (m - 3), dSeq α (m - 2), dSeq α (m - 1)] =
        wBlock bLast ++ [blockEndDigit bLast])
      (he_end : [eSeq α (m - 3), eSeq α (m - 2), eSeq α (m - 1)] =
        negWord (wBlock (dualBlock bLast) ++ [blockEndDigit (dualBlock bLast)])) :
      ∃ bs : List (Fin 3), ValidBlocks bs ∧ bs.headD 0 = 2 ∧
        matchingWord α m = blockWord bs ∧
        List.ofFn (fun i : Fin m => eSeq α i) = phiWord (matchingWord α m) ∧
        ∀ k < bs.length,
          let p := blockPos bs k
          (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
          (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
          (bs.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
    let bs := bsInit ++ [bLast]
    have hne_bs : bs ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast_bs : bs.getLast hne_bs ≠ 1 := by
      rw [List.getLast_append_singleton]; rcases hbLast with rfl | rfl <;> decide
    have hd_full : matchingWord α m = blockWord bs := by
      rw [matchingWord_def,
        show blockWord bs = (([1] : List ℤ) ++ bsInit.flatMap wBlock) ++
          (wBlock bLast ++ [blockEndDigit bLast]) by
          simp only [bs, blockWord_def, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.getLastD_concat, List.append_assoc]]
      refine split_m3 (dSeq α) _ _ (by simp only [List.length_append, List.length_singleton]; omega)
        ?_ hd_end
      rw [show m - 3 = ([1] : List ℤ).length + (bsInit.flatMap wBlock).length by
        simp only [List.length_singleton]; omega]
      exact ofFn_shift_eq_append (dSeq α) 0 _ [1] (bsInit.flatMap wBlock) rfl
        (by simp [hd0123.1])
        (by rw [show (bsInit.flatMap wBlock).length = m - 3 - 1 by omega]
            simpa only [List.length_singleton, Nat.add_comm 0, zero_add] using hd_init_fn)
    have hhead_bs : bs.headD 0 = 2 := by
      have hd2 : (matchingWord α m).getD 2 0 = 1 := by
        rw [matchingWord_getD_of_lt α (by omega)]; exact hd23.1
      rw [hd_full] at hd2
      rcases bsInit with _ | ⟨b0, _⟩
      · simp only [bs, List.nil_append, List.headD_cons] at hd2 ⊢
        fin_cases bLast <;> simp [blockWord_def, wBlock_zero, wBlock_one] at hd2 ⊢
      · simp only [bs, List.cons_append, List.headD_cons] at hd2 ⊢
        fin_cases b0 <;> simp [blockWord_def, wBlock_zero, wBlock_one] at hd2 ⊢
    have hhead_eq : bs.head hne_bs = bs.headD 0 := by rcases bsInit with _ | ⟨_, _⟩ <;> rfl
    have hvalid : ValidBlocks bs := ⟨hne_bs, hlast_bs, fun _ => hhead_eq.trans hhead_bs⟩
    have he_full : List.ofFn (fun i : Fin m => eSeq α i) = phiWord (matchingWord α m) := by
      rw [hd_full, phiWord_blockWord hvalid, phiBlocks_def,
        show bs.flatMap (fun i => wBlock (dualBlock i)) = (bs.map dualBlock).flatMap wBlock by
          rw [List.flatMap_map],
        show negWord ([0] ++ (bs.map dualBlock).flatMap wBlock ++
          [blockEndDigit (dualBlock (bs.getLastD 0))]) =
          (negWord [0] ++ negWord ((bsInit.map dualBlock).flatMap wBlock)) ++
            negWord (wBlock (dualBlock bLast) ++ [blockEndDigit (dualBlock bLast)]) by
          simp only [bs, List.getLastD_concat, List.map_append, List.map_cons, List.map_nil,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            negWord_append, List.append_assoc]]
      refine split_m3 (eSeq α) _ _ (by simp only [List.length_append, negWord_length,
        List.length_singleton, flatMap_wBlock_dual_length]; omega) ?_ he_end
      rw [show m - 3 = (negWord [0]).length +
          (negWord ((bsInit.map dualBlock).flatMap wBlock)).length by
        simp only [negWord_length, List.length_singleton, flatMap_wBlock_dual_length]; omega]
      exact ofFn_shift_eq_append (eSeq α) 0 _ _ _ rfl (by simp [negWord_def, he012.1])
        (by rw [negWord_length, show ((bsInit.map dualBlock).flatMap wBlock).length =
              m - 3 - 1 by rw [flatMap_wBlock_dual_length]; omega]
            simpa only [negWord_length, List.length_singleton, Nat.add_comm 0, zero_add] using
              he_init_fn)
    refine ⟨bs, hvalid, hhead_bs, hd_full, he_full, fun k hk => ?_⟩
    simp only [bs, List.length_append, List.length_singleton] at hk
    by_cases hk_init : k < bsInit.length
    · dsimp only
      rw [show blockPos bs k = 1 + ((bsInit.take k).flatMap wBlock).length by
            simp only [bs, blockPos_def, List.take_append_of_le_length hk_init.le],
          getD_append_left bsInit [bLast] 0 hk_init]
      exact horb_init k hk_init
    · obtain rfl : k = bsInit.length := by omega
      dsimp only
      rw [show blockPos bs bsInit.length = m - 3 by
            simp only [bs, blockPos_def, List.take_left]; omega,
        getD_append_right bsInit [bLast] 0 le_rfl]
      simp only [Nat.sub_self, List.getD_cons_zero]
      refine ⟨hdiff_m3, by rw [show m - 3 + 1 = m - 2 by omega]; exact hdiff_m2, fun hb1 => ?_⟩
      rcases hbLast with rfl | rfl <;> simp at hb1
  refine ⟨hm4, ?_⟩
  rcases hfin_dig with h | h <;> simp only [Prod.mk.injEq] at h
  · exact build_bs 2 (Or.inr rfl)
      (by simp [wBlock_two, blockEndDigit_two, h.1.1, h.1.2.1, h.1.2.2])
      (by simp [dualBlock_two, wBlock_zero, blockEndDigit_zero, negWord_def,
        h.2.1, h.2.2.1, h.2.2.2])
  · exact build_bs 0 (Or.inl rfl)
      (by simp [wBlock_zero, blockEndDigit_zero, h.1.1, h.1.2.1, h.1.2.2])
      (by simp [dualBlock_zero, wBlock_two, blockEndDigit_two, negWord_def,
        h.2.1, h.2.2.1, h.2.2.2])

/-- Proposition 2.11 (`matching_implies_property_M`): if `α ∈ [1, β]` has matching with index
`m(α) = m`, then the matching word `d = d_1 ⋯ d_m` satisfies Property `M` and `φ(d)` equals the
first `m` digits of the `S_α`-expansion of `1 - α`. -/
theorem matching_implies_property_M {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) :
    HasPropertyM (matchingWord α m) ∧
      phiWord (matchingWord α m) = List.ofFn (fun i : Fin m => eSeq α i) ∧
      ∀ i < m, (phiWord (matchingWord α m)).getD i 0 = eSeq α i := by
  have hm_match : HasSMatching α :=
    (matchingIndex_lt_top_iff hα).mpr (hm ▸ ENat.natCast_lt_top m)
  suffices hmain : HasPropertyM (matchingWord α m) ∧
      phiWord (matchingWord α m) = List.ofFn (fun i : Fin m => eSeq α i) by
    refine ⟨hmain.1, hmain.2, fun i hi => ?_⟩
    rw [hmain.2, getD_of_lt (List.ofFn _) 0 (by simp only [List.length_ofFn]; exact hi),
      List.getElem_ofFn]
  rcases eq_or_lt_of_le hα.1 with rfl | h1lt
  · exact absurd hm_match orbit_case_vi.2.2
  by_cases hlt_cube : α < 1 + 1 / β ^ 3
  · obtain ⟨_, bs, hbs, _, hd_eq, he_eq, _⟩ := unexceptional_matchingWord_decomp ⟨h1lt, hlt_cube⟩ hm
    have hadm : IsAdmissibleBlockForm (matchingWord α m) := Or.inr ⟨bs, hbs, hd_eq⟩
    have hd_bin := isBinaryNoConsecOnes_of_adm hadm
    have he_len : (negWord (phiWord (matchingWord α m))).length = m := by
      rw [negWord_length, phiWord_length hadm, matchingWord_length]
    have hd_le : ∀ j : ℕ, seqLe (shift j (dSeq α)) (dSeq α) := fun j => by
      change seqLe (shift j (sSeq α 1)) (sSeq α 1)
      rw [shift_sSeq, ← lexicographical_ordering_S_le hα
        (S_iterate_mem_Icc hα ⟨by norm_num, le_rfl⟩ j) ⟨by norm_num, le_rfl⟩]
      exact (S_iterate_mem_Icc hα ⟨by norm_num, le_rfl⟩ j).2
    have he_le : ∀ j : ℕ, seqLe (shift j (sSeq α (α - 1))) (dSeq α) := fun j => by
      have ha1 : α - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2, β_lt_two]⟩
      change seqLe (shift j (sSeq α (α - 1))) (sSeq α 1)
      rw [shift_sSeq, ← lexicographical_ordering_S_le hα
        (S_iterate_mem_Icc hα ha1 j) ⟨by norm_num, le_rfl⟩]
      exact (S_iterate_mem_Icc hα ha1 j).2
    have hs_e : ∀ i < m, sSeq α (α - 1) i = (negWord (phiWord (matchingWord α m))).getD i 0 := by
      intro i hi
      have hlen_p : (phiWord (matchingWord α m)).length = m := by
        rw [phiWord_length hadm, matchingWord_length]
      have he_i : (phiWord (matchingWord α m)).getD i 0 = eSeq α i := by
        rw [← he_eq, getD_of_lt (List.ofFn _) 0 (by simp only [List.length_ofFn]; exact hi),
          List.getElem_ofFn]
      rw [show α - 1 = -(1 - α) by ring, sSeq_neg, ← eSeq_def, ← he_i,
        negWord_def, getD_of_lt (List.map _ _) 0 (by simp [hlen_p]; omega), List.getElem_map,
        getD_of_lt _ 0 (by omega)]
    refine ⟨⟨hadm, fun j => ⟨?_, ?_⟩⟩, he_eq.symm⟩
    · exact seqLe_shift_padZero_of_sSeq hd_bin (matchingWord_length α m)
        (fun i hi => (matchingWord_getD_of_lt α hi).symm)
        hd_le (fun i hi => (matchingWord_getD_of_lt α hi).symm) j
    · exact seqLe_shift_padZero_of_sSeq hd_bin he_len
        hs_e he_le (fun i hi => (matchingWord_getD_of_lt α hi).symm) j
  push Not at hlt_cube
  rcases eq_or_lt_of_le hlt_cube with rfl | hgt_cube
  · exact absurd hm_match orbit_case_iv.2.2.1
  rcases lt_trichotomy α (1 + 1 / β ^ 2) with hlt_sq | rfl | hgt_sq
  · obtain ⟨_, _, _, hm4, hds, hes, _⟩ := orbit_case_iii ⟨hgt_cube, hlt_sq⟩
    simp only [Prod.mk.injEq] at hds hes
    obtain rfl : m = 4 := Nat.cast_injective (hm.symm.trans hm4)
    rw [show matchingWord α 4 = [1, 0, 0, 1] by
      simp [matchingWord_def, List.ofFn_succ, hds.1, hds.2.1, hds.2.2.1, hds.2.2.2],
      show List.ofFn (fun i : Fin 4 => eSeq α i) = [0, 0, -1, 0] by
      simp [List.ofFn_succ, hes.1, hes.2.1, hes.2.2.1, hes.2.2.2]]
    exact ⟨hasPropertyM_one_zero_zero_one, rfl⟩
  · exact absurd hm_match orbit_case_ii.2.2.1
  · obtain ⟨_, _, _, _, _, _, hm2, hd0, hd1, he0, he1⟩ := orbit_case_i ⟨hgt_sq, hα.2⟩
    obtain rfl : m = 2 := Nat.cast_injective (hm.symm.trans hm2)
    rw [show matchingWord α 2 = [1, 0] by simp [matchingWord_def, List.ofFn_succ, hd0, hd1],
      show List.ofFn (fun i : Fin 2 => eSeq α i) = [0, -1] by
      simp [List.ofFn_succ, he0, he1]]
    exact ⟨hasPropertyM_one_zero, rfl⟩

/-- For `α ∈ (1, 1 + 1/β³)` with matching index `m`, the matching word `matchingWord α m` is
unexceptional (`∈ ℳ_U`). -/
theorem isUnexceptionalM_matchingWord {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) (1 + 1 / β ^ 3)) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) : IsUnexceptionalM (matchingWord α m) := by
  have hαIcc : α ∈ Icc (1 : ℝ) β :=
    ⟨hα.1.le, (hα.2.trans (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le⟩
  obtain ⟨hm4, _, _, _, _, _, _⟩ := unexceptional_matchingWord_decomp hα hm
  refine ⟨(matching_implies_property_M hαIcc hm).1, ?_, ?_⟩
  · intro h10
    have hlen := congrArg List.length h10
    rw [matchingWord_length] at hlen; simp at hlen; omega
  · intro h1001
    have h2 : (matchingWord α m).getD 2 0 = 1 := by
      rw [matchingWord_getD_of_lt α (by omega)]
      exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (orbit_case_v hα).2.2.2.2.2.2.1).2).2).1
    rw [h1001] at h2; simp at h2

/-- Orbit differences `(S α)^[t] 1 - (S α)^[t] (1 - α)` along the admissible block decomposition
of a matching word `d = blockWord bs` (Section 3.2, Eq. (15)). -/
theorem orbit_diff_blockWord {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hd : matchingWord α m = blockWord bs) :
    (S α)^[0] 1 - (S α)^[0] (1 - α) = α ∧
    (S α)^[m - 1] 1 - (S α)^[m - 1] (1 - α) = α / β ∧
    ∀ k < bs.length,
      let p := blockPos bs k
      (S α)^[p] 1 - (S α)^[p] (1 - α) = α / β ∧
      (S α)^[p + 1] 1 - (S α)^[p + 1] (1 - α) = α ∧
      (bs.getD k 0 = 1 → (S α)^[p + 2] 1 - (S α)^[p + 2] (1 - α) = β * α) := by
  have hm_len : m = (blockWord bs).length := by rw [← matchingWord_length α m, hd]
  have hm4 : 4 ≤ m := hm_len ▸ blockWord_length_ge_four hbs.1
  have hdiff_m1 : (S α)^[m - 1] 1 - (S α)^[m - 1] (1 - α) = α / β :=
    (matching_final_digits hα hm (by omega)).2.1
  refine ⟨by simp, hdiff_m1, ?_⟩
  have hm_top := (matchingIndex_lt_top_iff hα).mpr (hm ▸ ENat.natCast_lt_top m)
  rcases eq_or_lt_of_le hα.1 with rfl | h1lt
  · exact absurd hm_top orbit_case_vi.2.2
  by_cases hlt_cube : α < 1 + 1 / β ^ 3
  · obtain ⟨_, bs', hbs', _, hd', _, horb'⟩ := unexceptional_matchingWord_decomp ⟨h1lt, hlt_cube⟩ hm
    obtain rfl : bs' = bs := blockWord_injective hbs' hbs (hd'.symm.trans hd)
    exact horb'
  push Not at hlt_cube
  rcases eq_or_lt_of_le hlt_cube with rfl | hgt_cube
  · exact absurd hm_top orbit_case_iv.2.2.1
  rcases lt_trichotomy α (1 + 1 / β ^ 2) with hlt_sq | rfl | hgt_sq
  · obtain ⟨_, _, _, hm4', hds, _, _⟩ := orbit_case_iii ⟨hgt_cube, hlt_sq⟩
    simp only [Prod.mk.injEq] at hds
    obtain rfl : m = 4 := Nat.cast_injective (hm.symm.trans hm4')
    have hd_1001 : matchingWord α 4 = [1, 0, 0, 1] := by
      simp [matchingWord_def, List.ofFn_succ, hds.1, hds.2.1, hds.2.2.1, hds.2.2.2]
    obtain rfl : bs = [0] :=
      blockWord_injective hbs ⟨by decide, by decide, by decide⟩ (hd.symm.trans hd_1001)
    intro k hk; simp only [List.length_singleton, Nat.lt_one_iff] at hk; subst hk
    refine ⟨?_, ?_, fun h => by cases h⟩
    · simp only [blockPos_zero, Function.iterate_one, S_one, S_one_sub_α hα]
      rw [div_eq_mul_inv, ← one_div, inv_β_eq]; ring
    · have hJ1 : β - α ∈ J_zero := by
        rw [J_zero_def, mem_Icc, inv_β_eq]
        constructor <;> linarith [hα.1, hα.2, three_halves_lt_β]
      have hJ2 : β * (1 - α) ∈ J_zero := by
        rw [J_zero_def, mem_Icc, inv_β_eq]
        have hβ2 : 0 < β ^ 2 := sq_pos_of_pos β_pos
        have hα_mul : α * β ^ 2 < β ^ 2 + 1 := by
          have := (lt_div_iff₀ hβ2).mp (by linarith [hlt_sq] : α - 1 < 1 / β ^ 2); nlinarith
        constructor <;> nlinarith [β_sq, β_pos, hα.1, three_halves_lt_β]
      simp only [blockPos_zero, show 1 + 1 = 2 by omega, Function.iterate_succ_apply',
        Function.iterate_zero_apply, S_one, S_one_sub_α hα]
      rw [S_of_mem_J_zero hJ1, S_of_mem_J_zero hJ2]; nlinarith [β_sq]
  · exact absurd hm_top orbit_case_ii.2.2.1
  · obtain ⟨_, _, _, _, _, _, hm2, _, _, _, _⟩ := orbit_case_i ⟨hgt_sq, hα.2⟩
    have : m = 2 := Nat.cast_injective (hm.symm.trans hm2)
    omega

/-- Equation (15) normalizer sum: for `α ∈ [1, β]` with matching index `m` and matching word
`d = matchingWord α m`, `∑_{t=0}^{m-1} β^{-(t+1)} (S_α^t(1) - S_α^t(1 - α)) = α v(Ξ(d))`. -/
theorem sum_orbit_diff_eq_mul_wordVal_XiWord {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) :
    ∑ t ∈ Finset.range m, (1 / β ^ (t + 1)) * ((S α)^[t] 1 - (S α)^[t] (1 - α)) =
      α * wordVal (XiWord (matchingWord α m)) := by
  have hadm := (matching_implies_property_M hα hm).1.1
  have hβ := β_ne_zero
  rcases hadm with h10 | ⟨bs, hbs, hbw⟩
  · have hm_eq : m = 2 := by
      have := congrArg List.length h10; rw [matchingWord_length] at this; exact this
    subst hm_eq
    have hm_top := (matchingIndex_lt_top_iff hα).mpr (hm ▸ ENat.natCast_lt_top 2)
    have hgt_sq : 1 + 1 / β ^ 2 < α := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hα.1 with rfl | h1lt
      · exact orbit_case_vi.2.2 hm_top
      by_cases hlt3 : α < 1 + 1 / β ^ 3
      · obtain ⟨hm4, _⟩ := unexceptional_matchingWord_decomp ⟨h1lt, hlt3⟩ hm; omega
      push Not at hlt3
      rcases eq_or_lt_of_le hlt3 with rfl | hgt3
      · exact orbit_case_iv.2.2.1 hm_top
      rcases lt_or_eq_of_le hle with hlt2 | rfl
      · obtain ⟨_, _, _, hm4, _⟩ := orbit_case_iii ⟨hgt3, hlt2⟩
        have h24 : (2 : ℕ) = 4 := Nat.cast_injective (hm.symm.trans hm4)
        norm_num at h24
      · exact orbit_case_ii.2.2.1 hm_top
    rw [h10, show wordVal (XiWord [1, 0]) = 1 / β + 1 / β ^ 3 by
      simp [XiWord_def, wordVal_def, Finset.sum_range_succ],
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Function.iterate_zero_apply, Function.iterate_one, sub_sub_cancel,
      S_one, S_one_sub_α hα]
    rw [show β - α - β * (1 - α) = α * (β - 1) by ring, ← inv_β_eq]
    field_simp; ring
  · have hm_len : m = (blockWord bs).length := by rw [← matchingWord_length α m, hbw]
    obtain ⟨hdiff0, hdiff_m1, horb⟩ := orbit_diff_blockWord hα hm hbs hbw
    have hm_le := hm_len.le
    have hm4 : 4 ≤ m := hm_len ▸ blockWord_length_ge_four hbs.1
    have hsplit : Finset.range m =
        insert 0 (insert (m - 1) (Finset.biUnion (Finset.range bs.length)
          (fun k => Finset.Ico (blockPos bs k) (blockPos bs (k + 1))))) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Ico]
      refine ⟨fun ht => ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
        · exact Or.inl rfl
        by_cases htm1 : t = m - 1
        · exact Or.inr (Or.inl htm1)
        · right; right
          have hex : ∃ k ≤ bs.length, t < blockPos bs k :=
            ⟨bs.length, le_rfl, by rw [blockPos_length_eq]; omega⟩
          classical
          let k₁ := Nat.find hex
          have hk₁_spec := Nat.find_spec hex
          have hk₁_pos : 0 < k₁ := by
            by_contra h0; have hk10 : k₁ = 0 := Nat.eq_zero_of_not_pos h0
            have hlt0 : t < blockPos bs 0 := hk10 ▸ hk₁_spec.2
            simp only [blockPos_def, List.take_zero, List.flatMap_nil, List.length_nil] at hlt0
            omega
          refine ⟨k₁ - 1, by omega, ?_, ?_⟩
          · by_contra hnot; exact Nat.find_min hex (by omega : k₁ - 1 < k₁) ⟨by omega, by omega⟩
          · rw [show k₁ - 1 + 1 = k₁ by omega]; exact hk₁_spec.2
      · rintro (rfl | rfl | ⟨k, hk, hlo, hhi⟩)
        · omega
        · omega
        · have hmono := blockPos_mono bs (show k + 1 ≤ bs.length by omega)
          rw [blockPos_length_eq] at hmono; omega
    have hdisj_mid : (Finset.range bs.length : Set ℕ).PairwiseDisjoint
        (fun k => Finset.Ico (blockPos bs k) (blockPos bs (k + 1))) := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro t ht1 ht2; simp only [Finset.mem_Ico] at ht1 ht2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have := blockPos_mono bs (show k₁ + 1 ≤ k₂ by omega); omega
      · exact hne rfl
      · have := blockPos_mono bs (show k₂ + 1 ≤ k₁ by omega); omega
    have hnot0 : (0 : ℕ) ∉ insert (m - 1) (Finset.biUnion (Finset.range bs.length)
        (fun k => Finset.Ico (blockPos bs k) (blockPos bs (k + 1)))) := by
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, not_or,
        not_exists, not_and]
      exact ⟨by omega, fun k _ h0 _ => by simp only [blockPos_def] at h0; omega⟩
    have hnotm1 : (m - 1 : ℕ) ∉ Finset.biUnion (Finset.range bs.length)
        (fun k => Finset.Ico (blockPos bs k) (blockPos bs (k + 1))) := by
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, not_exists, not_and]
      intro k hk _ hlt; have hmono := blockPos_mono bs (show k + 1 ≤ bs.length by omega)
      rw [blockPos_length_eq] at hmono; omega
    have hblk_sum : ∀ k ∈ Finset.range bs.length,
        ∑ t ∈ Finset.Ico (blockPos bs k) (blockPos bs (k + 1)),
          (1 / β ^ (t + 1)) * ((S α)^[t] 1 - (S α)^[t] (1 - α)) =
        α * (((wBlock (bs.getD k 0)).length : ℝ) / β ^ (blockPos bs k + 2)) := by
      intro k hk; have hk_lt := Finset.mem_range.mp hk
      obtain ⟨hd0, hd1, hd2⟩ := horb k hk_lt
      rw [blockPos_succ bs hk_lt]; set p := blockPos bs k
      have hβp : β ^ (p + 3) ≠ 0 := pow_ne_zero _ hβ
      have hβp4 : β ^ (p + 4) ≠ 0 := pow_ne_zero _ hβ
      have sum2 (hlen : (wBlock (bs.getD k 0)).length = 2) :
          ∑ t ∈ Finset.Ico p (p + (wBlock (bs.getD k 0)).length),
            (1 / β ^ (t + 1)) * ((S α)^[t] 1 - (S α)^[t] (1 - α)) =
          α * (((wBlock (bs.getD k 0)).length : ℝ) / β ^ (p + 2)) := by
        rw [hlen, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
          Finset.Ico_self, Finset.sum_empty, zero_add, hd0, hd1]
        have h1 : (1 / β ^ (p + 1)) * (α / β) + (1 / β ^ (p + 1 + 1)) * α =
            α * ((2 : ℝ) / β ^ (p + 2)) := by
          rw [show p + 1 + 1 = p + 2 by omega, pow_succ]; field_simp; ring
        simpa [Nat.cast_ofNat] using h1
      generalize hb : bs.getD k 0 = b at hd2 sum2 ⊢
      fin_cases b
      · exact sum2 rfl
      · have hw1 : (wBlock ⟨1, by omega⟩).length = 3 := rfl
        rw [hw1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
          Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add,
          hd0, hd1, hd2 rfl]
        have h1 : (1 / β ^ (p + 1)) * (α / β) + (1 / β ^ (p + 1 + 1)) * α +
            (1 / β ^ (p + 2 + 1)) * (β * α) = α * ((3 : ℝ) / β ^ (p + 2)) := by
          rw [show p + 1 + 1 = p + 2 by omega, show p + 2 + 1 = p + 3 by omega,
            pow_succ _ (p + 2), pow_succ _ (p + 1)]
          field_simp; ring
        simpa [Nat.cast_ofNat] using h1
      · exact sum2 rfl
    rw [hsplit, Finset.sum_insert hnot0, Finset.sum_insert hnotm1, Finset.sum_biUnion hdisj_mid,
      Finset.sum_congr rfl hblk_sum, ← Finset.mul_sum, hdiff0, hdiff_m1, hbw,
      wordVal_XiWord_blockWord hbs, ← hm_len]
    simp only [zero_add, pow_one]
    rw [show m - 1 + 1 = m by omega,
      show 1 / β ^ m * (α / β) = α * (1 / β ^ (m + 1)) by rw [pow_succ]; field_simp]
    ring

end Papers.arxiv_2301_08623
