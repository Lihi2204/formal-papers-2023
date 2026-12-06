module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.ThreeOneThreeWords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6 Derivations: $\zeta_1^{\mathfrak{m}}(3_m)$ and $r \equiv 3 \pmod 6$

This module establishes Goncharov coaction derivations on $\zeta_1^{\mathfrak{m}}(3_m)$ and the
$r \equiv 3 \pmod 6$ derivation formula for $\sum_{a+b=m,\, 2 \nmid b}
\zeta^{\mathfrak{m}}(3_a, 1, 3_b)$ in Section 6 of Ce Xu and Jianqiang Zhao, *On some unramified
families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_five_one_three`,
  `Papers.arxiv_2309_06925.deriv_mod_three_one_three`,
  `Papers.arxiv_2309_06925.deriv_mod_one_one_three`: exact $D_r$ formulas on
  $\zeta_1^{\mathfrak{m}}(3_m)$ for odd $r \equiv 5, 3, 1 \pmod 6$.
- `Papers.arxiv_2309_06925.deriv_mod_three_sumMotivicThreeOneThree`:
  $D_r \sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b) =
  \zeta^{\mathfrak{l}}(3_{r/3}) \otimes \sum_{a+b=m-r/3,\, 2 \nmid b}
  \zeta^{\mathfrak{m}}(3_a, 1, 3_b)$ for $r \equiv 3 \pmod 6$.

## Source correspondence

Corresponds to Subsubsection 6.2.1 (`\label{sec:D_6n+3-1bar2k1}`, `\label{equ:type(i)Contr313}`)
of `main.tex` (`arXiv:2309.06925v1`):
- Equations `(6.3)` (`\label{equ:D_r1bar2k1}`) and `(6.6)` (`\label{equ:type(i)Contr313}`):
  `deriv_mod_three_sumMotivicThreeOneThree`, `deriv_mod_three_one_three`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section OneThreeDerivations

private lemma deriv_pair_of_reverse {w : List LevelTwoLetter} {r p q N : ℕ} {S : Finset ℕ}
    {τ : ℕ → ℕ} (hodd : Odd r) (hq_le : q + r ≤ w.length) (hqN : q < N)
    (hτp : τ p = q) (hqS : q ∉ S) (hτq : τ q = p)
    (hquot : cutQuot w r q = cutQuot w r p)
    (hl : cutLeft .zero w .pos p = cutRight .zero w .pos r q)
    (hr : cutRight .zero w .pos r p = cutLeft .zero w .pos q)
    (hsub : cutSub w r p = (cutSub w r q).reverse) :
    cutTerm r .zero w .pos p = 0 ∨
      (τ p ∈ Finset.range N ∧ τ p ∉ S ∧ τ (τ p) = p ∧
        cutTerm r .zero w .pos p + cutTerm r .zero w .pos (τ p) = 0) := by
  rw [hτp]
  exact Or.inr ⟨Finset.mem_range.mpr hqN, hqS, hτq, by
    rw [add_comm]
    exact cutTerm_add_eq_zero_of_reverse hodd hq_le hquot hl hr hsub⟩

private lemma deriv_pair_fwd {w : List LevelTwoLetter} {r p q N : ℕ} {S : Finset ℕ}
    {τ : ℕ → ℕ} (hodd : Odd r) (hp_le : p + r ≤ w.length) (hqN : q < N)
    (hτp : τ p = q) (hqS : q ∉ S) (hτq : τ q = p)
    (hquot : cutQuot w r p = cutQuot w r q)
    (hl : cutLeft .zero w .pos q = cutRight .zero w .pos r p)
    (hr : cutRight .zero w .pos r q = cutLeft .zero w .pos p)
    (hsub : cutSub w r q = (cutSub w r p).reverse) :
    cutTerm r .zero w .pos p = 0 ∨
      (τ p ∈ Finset.range N ∧ τ p ∉ S ∧ τ (τ p) = p ∧
        cutTerm r .zero w .pos p + cutTerm r .zero w .pos (τ p) = 0) := by
  rw [hτp]
  exact Or.inr ⟨Finset.mem_range.mpr hqN, hqS, hτq,
    cutTerm_add_eq_zero_of_reverse hodd hp_le hquot hl hr hsub⟩

private lemma getElem_ofFn_reverse {α : Type*} {n : ℕ} (f : Fin n → α) {j : ℕ}
    (hj : j < (List.ofFn f).reverse.length) :
    (List.ofFn f).reverse[j]'hj = f ⟨n - 1 - j, by simp at hj; omega⟩ := by
  rw [List.getElem_reverse]
  have hidx : (List.ofFn f)[(List.ofFn f).length - 1 - j]'(by simp at hj ⊢; omega) =
      (List.ofFn f)[n - 1 - j]'(by simp at hj ⊢; omega) := by
    congr 1; rw [List.length_ofFn]
  rw [hidx, List.getElem_ofFn]

private lemma getElem_cutSub_reverse {w : List LevelTwoLetter} {r p j : ℕ}
    (hp : p + r ≤ w.length) (hj : j < (cutSub w r p).reverse.length) :
    (cutSub w r p).reverse[j]'hj =
      w[p + (r - 1 - j)]'(by
        rw [List.length_reverse, length_cutSub_of_add_le hp] at hj; omega) := by
  have hl : (cutSub w r p).length = r := length_cutSub_of_add_le hp
  rw [List.getElem_reverse]
  have hidx : (cutSub w r p)[(cutSub w r p).length - 1 - j]'(by
      rw [List.length_reverse] at hj; omega) =
      (cutSub w r p)[r - 1 - j]'(by rw [List.length_reverse, hl] at hj; rw [hl]; omega) := by
    congr 1; rw [hl]
  rw [hidx]
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]

private lemma word_one_three_getElem {m i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 3 * m + 1) :
    (.zero :: word3 m)[i]'(by simp [length_word3]; omega) =
      if i % 3 = 1 then .pos else .zero := by
  have hidx : (.zero :: word3 m)[i]'(by simp [length_word3]; omega) =
      (.zero :: word3 m)[(i - 1) + 1]'(by simp [length_word3]; omega) := by
    congr 1; omega
  rw [hidx, List.getElem_cons_succ, word3_getElem (by omega)]
  simp only [show ((i - 1) % 3 = 0) ↔ (i % 3 = 1) by omega]

private lemma cutLeft_word_one_three {m p : ℕ} (hp : p ≤ 3 * m + 1) :
    cutLeft .zero (.zero :: word3 m) .pos p =
      if 2 ≤ p ∧ p % 3 = 2 then .pos else .zero := by
  cases p with
  | zero => simp [cutLeft_zero]
  | succ p' =>
    have hlt : p' < (.zero :: word3 m).length := by simp [length_word3]; omega
    rw [cutLeft_succ_of_lt hlt]
    cases p' with
    | zero => simp
    | succ p'' =>
      rw [List.getElem_cons_succ, word3_getElem (by omega)]
      simp only [show 2 ≤ p'' + 1 + 1 by omega, true_and,
        show (p'' % 3 = 0) ↔ ((p'' + 1 + 1) % 3 = 2) by omega]

private lemma cutRight_word_one_three {m r p : ℕ} (hr : 1 ≤ r) (hp : p + r ≤ 3 * m + 1) :
    cutRight .zero (.zero :: word3 m) .pos r p =
      if (p + r) % 3 = 1 then .pos else .zero := by
  have hlen : (.zero :: word3 m).length = 3 * m + 1 := by simp [length_word3]
  rcases eq_or_lt_of_le hp with hEq | hLt
  · rw [cutRight_of_add_eq_length (hEq.trans hlen.symm), hEq,
      show (3 * m + 1) % 3 = 1 by omega]
    simp
  · rw [cutRight_of_add_lt_length (hlen ▸ hLt), word_one_three_getElem (by omega) hLt]

/-- For odd $r \equiv 5 \pmod 6$, $D_r \zeta_1^{\mathfrak{m}}(3_m) = 0$. -/
theorem deriv_mod_five_one_three {m r : ℕ} (hodd : Odd r) (hr : r < 3 * m + 1)
    (hr5 : r % 6 = 5) :
    motivicDeriv r (motivicMZV 1 (List.replicate m 3) (pos_replicate_three m)) = 0 := by
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
    List.replicate_one, List.singleton_append, motivicDeriv_iterInt_eq_sum hodd,
    List.length_cons, length_word3]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_le : p + r ≤ 3 * m + 1 := by have := Finset.mem_range.mp hp; omega
  refine cutTerm_eq_zero_of_same_end hodd.pos (by simp [length_word3]; omega) ?_
  rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p % 3 = 0) ∨ (1 ≤ p ∧ p % 3 = 1) ∨
      (1 ≤ p ∧ p % 3 = 2)) with rfl | ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨hp1, h2⟩
  · simp [show r % 3 ≠ 1 by omega]
  · simp [show ¬ (2 ≤ p ∧ p % 3 = 2) by omega, show (p + r) % 3 ≠ 1 by omega]
  · simp [show ¬ (2 ≤ p ∧ p % 3 = 2) by omega, show (p + r) % 3 ≠ 1 by omega]
  · have hp2 : 2 ≤ p := by omega
    simp [hp2, h2, show (p + r) % 3 = 1 by omega]

/-- For odd $r \equiv 3 \pmod 6$,
$D_r \zeta_1^{\mathfrak{m}}(3_m) = \zeta^{\mathfrak{l}}(3_{r/3}) \otimes
\zeta_1^{\mathfrak{m}}(3_{m - r/3})$. -/
theorem deriv_mod_three_one_three {m r : ℕ} (hodd : Odd r) (hr : r < 3 * m + 1)
    (hr3 : r % 6 = 3) :
    motivicDeriv r (motivicMZV 1 (List.replicate m 3) (pos_replicate_three m)) =
      motivicProjLie r (motivicMZV 0 (List.replicate (r / 3) 3)
          (pos_replicate_three (r / 3))) ⊗ₜ[ℚ]
        motivicMZV 1 (List.replicate (m - r / 3) 3) (pos_replicate_three (m - r / 3)) := by
  set w := .zero :: word3 m
  have hlen : w.length = 3 * m + 1 := by simp [w, length_word3]
  have hq : r = 3 * (r / 3) := by omega
  have hm_ge : r / 3 ≤ m := by omega
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
    List.replicate_one, List.singleton_append, motivicDeriv_iterInt_eq_sum hodd, hlen]
  change ∑ p ∈ Finset.range (3 * m + 1 + 1 - r), cutTerm r .zero w .pos p = _
  let S : Finset ℕ := {3 * m + 1 - r}
  have hS : ∀ p ∈ S, p < 3 * m + 1 + 1 - r := by
    intro p hp; rw [Finset.mem_singleton.mp hp]; omega
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 1 then p + 1 else p - 1
  have hsurv : ∑ p ∈ Finset.range (3 * m + 1 + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ S, cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * m + 1 + 1 - r) (cutTerm r .zero w .pos) S hS τ ?_
    intro p hp hpS
    have hp_le : p + r ≤ 3 * m + 1 := by have := Finset.mem_range.mp hp; omega
    have hp_ne : p ≠ 3 * m + 1 - r := by simpa [S] using hpS
    rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p % 3 = 0) ∨ (1 ≤ p ∧ p % 3 = 1) ∨
        (1 ≤ p ∧ p % 3 = 2)) with rfl | ⟨_, hp0⟩ | ⟨hp1, hp1m⟩ | ⟨hp1, hp2m⟩
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
      simp [show r % 3 ≠ 1 by omega]
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
      simp [show ¬ (2 ≤ p ∧ p % 3 = 2) by omega, show (p + r) % 3 ≠ 1 by omega]
    · have hp_lt : p + 1 + r ≤ 3 * m + 1 := by omega
      have hτp : τ p = p + 1 := by simp [τ, hp1m]
      have hτp' : τ (p + 1) = p := by simp [τ, show (p + 1) % 3 ≠ 1 by omega]
      have hnS : p + 1 ∉ S := by simp [S]; omega
      refine deriv_pair_fwd hodd (by rw [hlen]; exact hp_le) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
      · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; exact hp_lt) ?_
        have he1 : w[p] = .pos := by
          change (.zero :: word3 m)[p]'_ = .pos
          rw [word_one_three_getElem hp1 (by omega)]
          simp [hp1m]
        have he2 : w[p + r] = .pos := by
          change (.zero :: word3 m)[p + r]'_ = .pos
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p + r) % 3 = 1 by omega]
        exact he1.trans he2.symm
      · rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
        simp [show 2 ≤ p + 1 by omega, show (p + 1) % 3 = 2 by omega,
          show (p + r) % 3 = 1 by omega]
      · rw [cutRight_word_one_three hodd.pos hp_lt, cutLeft_word_one_three (by omega)]
        simp [show (p + 1 + r) % 3 ≠ 1 by omega, show ¬ (2 ≤ p ∧ p % 3 = 2) by omega]
      · apply List.ext_getElem
        · rw [length_cutSub_of_add_le (by rw [hlen]; exact hp_lt), List.length_reverse,
            length_cutSub_of_add_le (by rw [hlen]; exact hp_le)]
        · intro j hj1 _
          have hjr : j < r := by
            rwa [length_cutSub_of_add_le (by rw [hlen]; exact hp_lt)] at hj1
          rw [getElem_cutSub_reverse (by rw [hlen]; exact hp_le)]
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, w]
          rw [word_one_three_getElem (by omega) (by omega),
            word_one_three_getElem (by omega) (by omega)]
          have hiff : (p + 1 + j) % 3 = 1 ↔ (p + (r - 1 - j)) % 3 = 1 := by omega
          simp [hiff]
    · have hp2 : 2 ≤ p := by omega
      have hτp : τ p = p - 1 := by simp [τ, show p % 3 ≠ 1 by omega]
      have hτp' : τ (p - 1) = p := by
        simp [τ, show (p - 1) % 3 = 1 by omega]; omega
      have hnS : p - 1 ∉ S := by simp [S]; omega
      have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      refine deriv_pair_of_reverse hodd (by rw [hlen]; omega) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
      · rw [← hpm1]
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        have he1 : w[p - 1] = .pos := by
          change (.zero :: word3 m)[p - 1]'_ = .pos
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p - 1) % 3 = 1 by omega]
        have he2 : w[p - 1 + r] = .pos := by
          change (.zero :: word3 m)[p - 1 + r]'_ = .pos
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p - 1 + r) % 3 = 1 by omega]
        exact he1.trans he2.symm
      · rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos (by omega)]
        simp [hp2, hp2m, show (p - 1 + r) % 3 = 1 by omega]
      · rw [cutRight_word_one_three hodd.pos (by omega), cutLeft_word_one_three (by omega)]
        simp [show (p + r) % 3 ≠ 1 by omega, show ¬ (2 ≤ p - 1 ∧ (p - 1) % 3 = 2) by omega]
      · apply List.ext_getElem
        · rw [length_cutSub_of_add_le (by rw [hlen]; exact hp_le), List.length_reverse,
            length_cutSub_of_add_le (by rw [hlen]; omega)]
        · intro j hj1 _
          have hjr : j < r := by
            rwa [length_cutSub_of_add_le (by rw [hlen]; exact hp_le)] at hj1
          rw [getElem_cutSub_reverse (by rw [hlen]; omega)]
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, w]
          rw [word_one_three_getElem (by omega) (by omega),
            word_one_three_getElem (by omega) (by omega)]
          have hiff : (p + j) % 3 = 1 ↔ (p - 1 + (r - 1 - j)) % 3 = 1 := by omega
          simp [hiff]
  rw [hsurv]
  dsimp only [S]
  rw [Finset.sum_singleton, cutTerm_def,
    cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos (by omega)]
  have hL : ¬ (2 ≤ 3 * m + 1 - r ∧ (3 * m + 1 - r) % 3 = 2) := by omega
  have hR : (3 * m + 1 - r + r) % 3 = 1 := by omega
  simp only [hL, ↓reduceIte, hR]
  have hsub : cutSub w r (3 * m + 1 - r) = word3 (r / 3) := by
    have hls : (cutSub w r (3 * m + 1 - r)).length = r :=
      length_cutSub_of_add_le (by rw [hlen]; omega)
    apply List.ext_getElem (by rw [hls, length_word3]; omega)
    intro j hj1 _
    have hjr : j < r := hls ▸ hj1
    simp only [cutSub_def, List.getElem_take, List.getElem_drop, w]
    rw [word_one_three_getElem (by omega) (by omega), word3_getElem (by omega)]
    have hiff : (3 * m + 1 - r + j) % 3 = 1 ↔ j % 3 = 0 := by omega
    simp [hiff]
  have hquot : cutQuot w r (3 * m + 1 - r) = .zero :: word3 (m - r / 3) := by
    rw [cutQuot_def, List.drop_of_length_le (by rw [hlen]; omega), List.append_nil]
    apply List.ext_getElem (by simp [hlen, length_word3]; omega)
    intro j hj1 _
    have hjl : j < 3 * m + 1 - r := by simp [hlen] at hj1; omega
    rw [List.getElem_take]
    cases j with
    | zero => simp [w]
    | succ j' =>
      simp only [w, List.getElem_cons_succ]
      rw [word3_getElem (by omega), word3_getElem (by omega)]
  rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt,
    motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
    eulerWord_replicate_three, List.replicate_zero, List.nil_append,
    List.replicate_one, List.singleton_append]

/-- For odd $r \equiv 1 \pmod 6$ ($r \ge 7$),
$D_r \zeta_1^{\mathfrak{m}}(3_m) = \zeta_1^{\mathfrak{l}}(3_{r/3}) \otimes
\zeta^{\mathfrak{m}}(3_{m - r/3})$. -/
theorem deriv_mod_one_one_three {m r : ℕ} (hodd : Odd r) (hr : r < 3 * m + 1)
    (hr1 : r % 6 = 1) (hr7 : 7 ≤ r) :
    motivicDeriv r (motivicMZV 1 (List.replicate m 3) (pos_replicate_three m)) =
      motivicProjLie r (motivicMZV 1 (List.replicate (r / 3) 3)
          (pos_replicate_three (r / 3))) ⊗ₜ[ℚ]
        motivicMZV 0 (List.replicate (m - r / 3) 3) (pos_replicate_three (m - r / 3)) := by
  set w := .zero :: word3 m
  have hlen : w.length = 3 * m + 1 := by simp [w, length_word3]
  have hqm : r / 3 < m := by omega
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
    List.replicate_one, List.singleton_append, motivicDeriv_iterInt_eq_sum hodd, hlen]
  change ∑ p ∈ Finset.range (3 * m + 1 + 1 - r), cutTerm r .zero w .pos p = _
  let S : Finset ℕ := {0}
  have hS : ∀ p ∈ S, p < 3 * m + 1 + 1 - r := by
    intro p hp; rw [Finset.mem_singleton.mp hp]; omega
  let τ : ℕ → ℕ := fun p ↦ if p % 3 = 2 then p + 1 else p - 1
  have hsurv : ∑ p ∈ Finset.range (3 * m + 1 + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ S, cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * m + 1 + 1 - r) (cutTerm r .zero w .pos) S hS τ ?_
    intro p hp hpS
    have hp_le : p + r ≤ 3 * m + 1 := by have := Finset.mem_range.mp hp; omega
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (by simpa [S] using hpS)
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2 ∨ p % 3 = 0) with hp1m | hp2m | hp0m
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
      rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
      simp [show ¬ (2 ≤ p ∧ p % 3 = 2) by omega, show (p + r) % 3 ≠ 1 by omega]
    · have hp2 : 2 ≤ p := by omega
      have hp_lt : p + 1 + r ≤ 3 * m + 1 := by omega
      have hτp : τ p = p + 1 := by simp [τ, hp2m]
      have hτp' : τ (p + 1) = p := by simp [τ, show (p + 1) % 3 ≠ 2 by omega]
      have hnS : p + 1 ∉ S := by simp [S]
      refine deriv_pair_fwd hodd (by rw [hlen]; exact hp_le) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
      · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; exact hp_lt) ?_
        have he1 : w[p] = .zero := by
          change (.zero :: word3 m)[p]'_ = .zero
          rw [word_one_three_getElem hp_pos (by omega)]
          simp [hp2m]
        have he2 : w[p + r] = .zero := by
          change (.zero :: word3 m)[p + r]'_ = .zero
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p + r) % 3 ≠ 1 by omega]
        exact he1.trans he2.symm
      · rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos hp_le]
        simp [show (p + 1) % 3 ≠ 2 by omega, show (p + r) % 3 ≠ 1 by omega]
      · rw [cutRight_word_one_three hodd.pos hp_lt, cutLeft_word_one_three (by omega)]
        simp [hp2, hp2m, show (p + 1 + r) % 3 = 1 by omega]
      · apply List.ext_getElem
        · rw [length_cutSub_of_add_le (by rw [hlen]; exact hp_lt), List.length_reverse,
            length_cutSub_of_add_le (by rw [hlen]; exact hp_le)]
        · intro j hj1 _
          have hjr : j < r := by
            rwa [length_cutSub_of_add_le (by rw [hlen]; exact hp_lt)] at hj1
          rw [getElem_cutSub_reverse (by rw [hlen]; exact hp_le)]
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, w]
          rw [word_one_three_getElem (by omega) (by omega),
            word_one_three_getElem (by omega) (by omega)]
          have hiff : (p + 1 + j) % 3 = 1 ↔ (p + (r - 1 - j)) % 3 = 1 := by omega
          simp [hiff]
    · have hp3 : 3 ≤ p := by omega
      have hτp : τ p = p - 1 := by simp [τ, hp0m]
      have hτp' : τ (p - 1) = p := by simp [τ, show (p - 1) % 3 = 2 by omega]; omega
      have hnS : p - 1 ∉ S := by simp [S]; omega
      have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
      refine deriv_pair_of_reverse hodd (by rw [hlen]; omega) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
      · rw [← hpm1]
        refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
        have he1 : w[p - 1] = .zero := by
          change (.zero :: word3 m)[p - 1]'_ = .zero
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p - 1) % 3 ≠ 1 by omega]
        have he2 : w[p - 1 + r] = .zero := by
          change (.zero :: word3 m)[p - 1 + r]'_ = .zero
          rw [word_one_three_getElem (by omega) (by omega)]
          simp [show (p - 1 + r) % 3 ≠ 1 by omega]
        exact he1.trans he2.symm
      · rw [cutLeft_word_one_three (by omega), cutRight_word_one_three hodd.pos (by omega)]
        simp [show ¬ (2 ≤ p ∧ p % 3 = 2) by omega, show (p - 1 + r) % 3 ≠ 1 by omega]
      · rw [cutRight_word_one_three hodd.pos (by omega), cutLeft_word_one_three (by omega)]
        simp [show 2 ≤ p - 1 by omega, show (p - 1) % 3 = 2 by omega, show (p + r) % 3 = 1 by omega]
      · apply List.ext_getElem
        · rw [length_cutSub_of_add_le (by rw [hlen]; exact hp_le), List.length_reverse,
            length_cutSub_of_add_le (by rw [hlen]; omega)]
        · intro j hj1 _
          have hjr : j < r := by
            rwa [length_cutSub_of_add_le (by rw [hlen]; exact hp_le)] at hj1
          rw [getElem_cutSub_reverse (by rw [hlen]; omega)]
          simp only [cutSub_def, List.getElem_take, List.getElem_drop, w]
          rw [word_one_three_getElem (by omega) (by omega),
            word_one_three_getElem (by omega) (by omega)]
          have hiff : (p + j) % 3 = 1 ↔ (p - 1 + (r - 1 - j)) % 3 = 1 := by omega
          simp [hiff]
  rw [hsurv]
  dsimp only [S]
  rw [Finset.sum_singleton, cutTerm_def, cutLeft_zero,
    cutRight_word_one_three hodd.pos (by omega)]
  simp only [show (0 + r) % 3 = 1 by omega, ↓reduceIte]
  have hsub : cutSub w r 0 = .zero :: word3 (r / 3) := by
    have hls : (cutSub w r 0).length = r := length_cutSub_of_add_le (by rw [hlen]; omega)
    apply List.ext_getElem (by rw [hls, List.length_cons, length_word3]; omega)
    intro j hj1 _
    have hjr : j < r := hls ▸ hj1
    simp only [cutSub_def, List.drop_zero, List.getElem_take, w]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_cons_succ]
      rw [word3_getElem (by omega), word3_getElem (by omega)]
  have hquot : cutQuot w r 0 = word3 (m - r / 3) := by
    rw [cutQuot_def, List.take_zero, List.nil_append]
    apply List.ext_getElem (by simp [hlen, length_word3]; omega)
    intro j hj1 _
    simp only [w, List.getElem_drop, List.length_drop, hlen] at hj1 ⊢
    rw [word_one_three_getElem (by omega) (by omega), word3_getElem (by omega)]
    have hiff : (r + j) % 3 = 1 ↔ j % 3 = 0 := by omega
    simp [hiff]
  rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt,
    motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
    eulerWord_replicate_three, List.replicate_zero, List.nil_append,
    List.replicate_one, List.singleton_append]

end OneThreeDerivations

section DerivModThreeWord313

private lemma deriv_mod_three_word313 {a b r : ℕ} (hodd : Odd r) (hr : r ≤ 3 * (a + b) + 1)
    (hr3 : r % 6 = 3) :
    motivicDeriv r (motivicMZV 0 (threeOneThreeList (a + b) a)
        (pos_threeOneThreeList (a + b) a)) =
      if r / 3 ≤ a then
        motivicProjLie r (motivicMZV 0 (List.replicate (r / 3) 3)
            (pos_replicate_three (r / 3))) ⊗ₜ[ℚ]
          motivicMZV 0 (threeOneThreeList (a + b - r / 3) (a - r / 3))
            (pos_threeOneThreeList (a + b - r / 3) (a - r / 3))
      else 0 := by
  set w := word313 a b
  have hlen : w.length = 3 * a + 1 + 3 * b := length_word313 a b
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeOneThree,
    motivicDeriv_iterInt_eq_sum hodd, hlen]
  change ∑ p ∈ Finset.range (3 * a + 1 + 3 * b + 1 - r), cutTerm r .zero w .pos p = _
  let S : Finset ℕ := if r ≤ 3 * a then {3 * a - r} else ∅
  have hS : ∀ p ∈ S, p < 3 * a + 1 + 3 * b + 1 - r := by
    intro p hp; dsimp only [S] at hp
    split_ifs at hp with hle
    · rw [Finset.mem_singleton.mp hp]; omega
    · simp at hp
  let τ : ℕ → ℕ := fun p ↦
    if p + r < 3 * a then (if p % 3 = 0 then p + 1 else p - 1)
    else (if p % 3 = 2 then p + 2 else p - 2)
  have hsurv : ∑ p ∈ Finset.range (3 * a + 1 + 3 * b + 1 - r), cutTerm r .zero w .pos p =
      ∑ p ∈ S, cutTerm r .zero w .pos p := by
    refine sum_range_eq_sum_survivors (3 * a + 1 + 3 * b + 1 - r)
      (cutTerm r .zero w .pos) S hS τ ?_
    intro p hp hpS
    have hp_le : p + r ≤ 3 * a + 1 + 3 * b := by have := Finset.mem_range.mp hp; omega
    by_cases hpre : p + r < 3 * a
    · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
      · have hτp : τ p = p + 1 := by simp [τ, hpre, hp3]
        have hτp' : τ (p + 1) = p := by
          simp [τ, show p + 1 + r < 3 * a by omega, show (p + 1) % 3 ≠ 0 by omega]
        have hnS : p + 1 ∉ S := by
          dsimp only [S]; split_ifs with hle <;> simp; omega
        refine deriv_pair_fwd hodd (by rw [hlen]; exact hp_le) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
        · refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
          rw [word313_getElem_lt (by omega), word313_getElem_lt (by omega)]
          simp [hp3, show (p + r) % 3 = 0 by omega]
        · rw [cutLeft_word313_le (by omega), cutRight_word313_le (by omega)]
          simp [show (p + 1) % 3 = 1 by omega, show (p + r) % 3 = 0 by omega]
        · rw [cutRight_word313_le (by omega), cutLeft_word313_le (by omega)]
          simp [show (p + 1 + r) % 3 ≠ 0 by omega, show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega]
        · rw [cutSub_word3_slice (by omega), cutSub_word3_slice (by omega)]
          apply List.ext_getElem (by simp)
          intro j hj1 _
          have hjr : j < r := by simpa using hj1
          rw [List.getElem_ofFn, getElem_ofFn_reverse]
          dsimp only
          have hiff : (p + 1 + j) % 3 = 0 ↔ (p + (r - 1 - j)) % 3 = 0 := by omega
          simp [hiff]
      · have hτp : τ p = p - 1 := by simp [τ, hpre, hp3]
        have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp3
        have hτp' : τ (p - 1) = p := by
          simp [τ, show p - 1 + r < 3 * a by omega, show (p - 1) % 3 = 0 by omega]; omega
        have hnS : p - 1 ∉ S := by
          dsimp only [S]; split_ifs with hle <;> simp; omega
        have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
        refine deriv_pair_of_reverse hodd (by rw [hlen]; omega) (by omega) hτp hnS hτp' ?_ ?_ ?_ ?_
        · rw [← hpm1]
          refine cutQuot_eq_succ_of_getElem_eq (by rw [hlen]; omega) ?_
          rw [word313_getElem_lt (by omega), word313_getElem_lt (by omega)]
          simp [show (p - 1) % 3 = 0 by omega, show (p - 1 + r) % 3 = 0 by omega]
        · rw [cutLeft_word313_le (by omega), cutRight_word313_le (by omega)]
          simp [show p ≠ 0 by omega, hp3, show (p - 1 + r) % 3 = 0 by omega]
        · rw [cutRight_word313_le (by omega), cutLeft_word313_le (by omega)]
          simp [show (p + r) % 3 ≠ 0 by omega, show ¬ (p - 1 ≠ 0 ∧ (p - 1) % 3 = 1) by omega]
        · rw [cutSub_word3_slice (by omega), cutSub_word3_slice (by omega)]
          apply List.ext_getElem (by simp)
          intro j hj1 _
          have hjr : j < r := by simpa using hj1
          rw [List.getElem_ofFn, getElem_ofFn_reverse]
          dsimp only
          have hiff : (p + j) % 3 = 0 ↔ (p - 1 + (r - 1 - j)) % 3 = 0 := by omega
          simp [hiff]
      · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
        rw [cutLeft_word313_le (by omega), cutRight_word313_le (by omega)]
        simp [show ¬ (p ≠ 0 ∧ p % 3 = 1) by omega, show (p + r) % 3 ≠ 0 by omega]
    · have hnot_eq : p + r ≠ 3 * a := by
        intro hEq
        apply hpS
        dsimp only [S]
        have hle : r ≤ 3 * a := by omega
        simp [hle]; omega
      have hgt : 3 * a + 1 ≤ p + r := by omega
      by_cases hp_le_a : p ≤ 3 * a
      · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
        rw [cutLeft_word313_le hp_le_a, cutRight_word313_gt hgt hp_le]
        rcases (by omega : p = 0 ∨ (p ≠ 0 ∧ p % 3 = 0) ∨ (p ≠ 0 ∧ p % 3 = 1) ∨
            (p ≠ 0 ∧ p % 3 = 2)) with rfl | ⟨_, h0⟩ | ⟨hn0, h1⟩ | ⟨_, h2⟩
        · simp [show r % 3 ≠ 1 by omega]
        · simp [h0, show (p + r) % 3 ≠ 1 by omega]
        · simp [hn0, h1, show (p + r) % 3 = 1 by omega]
        · simp [h2, show (p + r) % 3 ≠ 1 by omega]
      · have hp_ge : 3 * a + 1 ≤ p := by omega
        rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
        · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
          rw [cutLeft_word313_mid, cutRight_word313_gt hgt hp_le]
          simp [show (3 * a + 1 + r) % 3 = 1 by omega]
        · rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3 | hp3
          · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; exact hp_le) ?_)
            rw [cutLeft_word313_gt hp_gt (by omega), cutRight_word313_gt hgt hp_le]
            simp [hp3, show (p + r) % 3 ≠ 1 by omega]
          · have hτp : τ p = p - 2 := by simp [τ, show ¬ (p + r < 3 * a) by omega, hp3]
            have hp_ge4 : 3 * a + 4 ≤ p := by omega
            have hτp' : τ (p - 2) = p := by
              simp [τ, show ¬ (p - 2 + r < 3 * a) by omega, show (p - 2) % 3 = 2 by omega]
              omega
            have hnS : p - 2 ∉ S := by
              dsimp only [S]; split_ifs <;> simp; omega
            have hpm2 : p - 2 + 2 = p := by omega
            refine deriv_pair_of_reverse hodd (by rw [hlen]; omega) (by omega) hτp hnS hτp'
              ?_ ?_ ?_ ?_
            · refine cutQuot_eq_of_eq_prefix_suffix (by omega) (by rw [hlen]; exact hp_le) ?_
              apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
              have hj2 : j = 0 ∨ j = 1 := by simp [hlen] at hj1; omega
              simp only [List.getElem_take, List.getElem_drop]
              rw [word313_getElem_gt (by omega) (by omega),
                word313_getElem_gt (by omega) (by omega)]
              rcases hj2 with rfl | rfl <;>
                simp [show (p - 2 + r) % 3 ≠ 1 by omega, show (p - 2) % 3 ≠ 1 by omega,
                  show (p - 2 + r + 1) % 3 ≠ 1 by omega, show (p - 2 + 1) % 3 ≠ 1 by omega]
            · rw [cutLeft_word313_gt hp_gt (by omega), cutRight_word313_gt (by omega) (by omega)]
              simp [hp3, show (p - 2 + r) % 3 ≠ 1 by omega]
            · rw [cutRight_word313_gt hgt hp_le, cutLeft_word313_gt (by omega) (by omega)]
              simp [show (p + r) % 3 = 1 by omega, show (p - 2) % 3 = 2 by omega]
            · rw [cutSub_word3_tail_slice hp_gt.le hp_le,
                cutSub_word3_tail_slice (by omega) (by omega)]
              apply List.ext_getElem (by simp)
              intro j hj1 _
              have hjr : j < r := by simpa using hj1
              rw [List.getElem_ofFn, getElem_ofFn_reverse]
              dsimp only
              have hiff : (p + j) % 3 = 1 ↔ (p - 2 + (r - 1 - j)) % 3 = 1 := by omega
              simp [hiff]
          · have hp_lt : p + 2 + r ≤ 3 * a + 1 + 3 * b := by omega
            have hτp : τ p = p + 2 := by simp [τ, show ¬ (p + r < 3 * a) by omega, hp3]
            have hτp' : τ (p + 2) = p := by
              simp [τ, show ¬ (p + 2 + r < 3 * a) by omega, show (p + 2) % 3 ≠ 2 by omega]
            have hnS : p + 2 ∉ S := by
              dsimp only [S]; split_ifs <;> simp; omega
            refine deriv_pair_fwd hodd (by rw [hlen]; exact hp_le) (by omega) hτp hnS hτp'
              ?_ ?_ ?_ ?_
            · refine cutQuot_eq_of_eq_prefix_suffix (by omega) (by rw [hlen]; exact hp_lt) ?_
              apply List.ext_getElem (by simp [hlen]; omega) (fun j hj1 _ ↦ ?_)
              have hj2 : j = 0 ∨ j = 1 := by simp [hlen] at hj1; omega
              simp only [List.getElem_take, List.getElem_drop]
              rw [word313_getElem_gt (by omega) (by omega),
                word313_getElem_gt (by omega) (by omega)]
              rcases hj2 with rfl | rfl <;>
                simp [show (p + r) % 3 ≠ 1 by omega, show p % 3 ≠ 1 by omega,
                  show (p + r + 1) % 3 ≠ 1 by omega, show (p + 1) % 3 ≠ 1 by omega]
            · rw [cutLeft_word313_gt (by omega) (by omega), cutRight_word313_gt hgt hp_le]
              simp [show (p + 2) % 3 = 1 by omega, show (p + r) % 3 ≠ 1 by omega]
            · rw [cutRight_word313_gt (by omega) hp_lt, cutLeft_word313_gt hp_gt (by omega)]
              simp [show (p + 2 + r) % 3 = 1 by omega, hp3]
            · rw [cutSub_word3_tail_slice (by omega) hp_lt,
                cutSub_word3_tail_slice hp_gt.le hp_le]
              apply List.ext_getElem (by simp)
              intro j hj1 _
              have hjr : j < r := by simpa using hj1
              rw [List.getElem_ofFn, getElem_ofFn_reverse]
              dsimp only
              have hiff : (p + 2 + j) % 3 = 1 ↔ (p + (r - 1 - j)) % 3 = 1 := by omega
              simp [hiff]
  rw [hsurv]
  dsimp only [S]
  have hrq : r = 3 * (r / 3) := by omega
  have hle_iff : r ≤ 3 * a ↔ r / 3 ≤ a := by omega
  by_cases hle : r / 3 ≤ a
  · have hle' : r ≤ 3 * a := hle_iff.mpr hle
    simp only [hle, hle', ↓reduceIte]
    rw [Finset.sum_singleton, cutTerm_def, cutLeft_word313_le (by omega),
      cutRight_word313_le (by omega)]
    simp only [show ¬ (3 * a - r ≠ 0 ∧ (3 * a - r) % 3 = 1) by omega,
      show (3 * a - r + r) % 3 = 0 by omega, ↓reduceIte]
    have hsub : cutSub w r (3 * a - r) = word3 (r / 3) := by
      rw [cutSub_word3_slice (by omega)]
      apply List.ext_getElem (by rw [List.length_ofFn, length_word3]; omega)
      intro j hj1 _
      have hjr : j < r := by simpa using hj1
      rw [List.getElem_ofFn, word3_getElem (by omega)]
      have hiff : (3 * a - r + j) % 3 = 0 ↔ j % 3 = 0 := by omega
      simp [hiff]
    have hquot : cutQuot w r (3 * a - r) = word313 (a - r / 3) b := by
      rw [cutQuot_word313_pre (by omega), word313_def]
      congr 2
      have hcut : cutQuot (word3 a) r (3 * a - r) = word3 (a - r / 3) := by
        rw [cutQuot_def, List.drop_of_length_le (by rw [length_word3]; omega), List.append_nil]
        apply List.ext_getElem (by simp [length_word3]; omega)
        intro j hj1 _
        have hj' : j < 3 * a - r := by simp [length_word3] at hj1; omega
        rw [List.getElem_take, word3_getElem (by omega), word3_getElem (by omega)]
      exact hcut
    rw [hsub, hquot, motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt,
      eulerWord_replicate_three, List.replicate_zero, List.nil_append,
      show a + b - r / 3 = (a - r / 3) + b by omega,
      motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeOneThree]
  · have hle' : ¬ r ≤ 3 * a := fun h ↦ hle (hle_iff.mp h)
    simp only [hle, hle', ↓reduceIte, Finset.sum_empty]

/-- For odd $r \equiv 3 \pmod 6$ with $r < 3m + 1$,
$D_r \sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b) =
\zeta^{\mathfrak{l}}(3_{r/3}) \otimes \sum_{a+b=m-r/3,\, 2 \nmid b}
\zeta^{\mathfrak{m}}(3_a, 1, 3_b)$. -/
theorem deriv_mod_three_sumMotivicThreeOneThree {m r : ℕ} (hodd : Odd r)
    (hr : r < 3 * m + 1) (hr3 : r % 6 = 3) :
    motivicDeriv r (sumMotivicThreeOneThree m) =
      motivicProjLie r (motivicMZV 0 (List.replicate (r / 3) 3)
          (pos_replicate_three (r / 3))) ⊗ₜ[ℚ]
        sumMotivicThreeOneThree (m - r / 3) := by
  have hqm : r / 3 ≤ m := by omega
  rw [sumMotivicThreeOneThree_def, sumMotivicThreeOneThree_def, map_sum, tmul_sum]
  have hcongr :
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          motivicDeriv r (motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a)) =
        ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
          if r / 3 ≤ a then
            motivicProjLie r (motivicMZV 0 (List.replicate (r / 3) 3)
                (pos_replicate_three (r / 3))) ⊗ₜ[ℚ]
              motivicMZV 0 (threeOneThreeList (m - r / 3) (a - r / 3))
                (pos_threeOneThreeList (m - r / 3) (a - r / 3))
          else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    set b := m - a
    have hab : a + b = m := Nat.add_sub_cancel' ham
    have h1 := deriv_mod_three_word313 (a := a) (b := b) hodd (by omega) hr3
    simpa [hab] using h1
  rw [hcongr, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ a - r / 3) ?_ ?_ ?_ ?_
  · intro a ha
    have ha1 := Finset.mem_filter.mp ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha1.1).1)
    have hnd := (Finset.mem_filter.mp ha1.1).2
    have hle : r / 3 ≤ a := ha1.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show m - r / 3 - (a - r / 3) = m - a by omega]
  · intro a₁ ha₁ a₂ ha₂ hEq
    have h1 : r / 3 ≤ a₁ := (Finset.mem_filter.mp ha₁).2
    have h2 : r / 3 ≤ a₂ := (Finset.mem_filter.mp ha₂).2
    omega
  · intro a' ha'
    have h1 := Finset.mem_filter.mp ha'
    have ha'm : a' ≤ m - r / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1)
    refine ⟨a' + r / 3, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩, by omega⟩
    rw [show m - (a' + r / 3) = m - r / 3 - a' by omega]
    exact h1.2
  · intro _ _; rfl

end DerivModThreeWord313

end Papers.arxiv_2309_06925
