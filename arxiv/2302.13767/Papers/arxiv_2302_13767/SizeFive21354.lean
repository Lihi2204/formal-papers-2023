module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.SizeFive21354NotTwoB

import Mathlib.Data.Nat.Choose.Sum

/-!
# Enumeration of `F_n(321, 21354)`

Main module for Subsection 4.2 of Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v3`, staged in
`Fishburn.tex`), completing the `π₃ ≠ k + 1` subcase of
`F_n^{<k 1 \bar{2}>}(321, 21354)` and proving under standard Lean axioms that
`|F_n(321, 21354)| = 2 ^ n - n.choose 2 - 1` for every `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2302_13767.card_fishburn21354NotPrefix_two`:
  `|F_n^{<k 1 \bar{2}>}(321, 21354)| = (n - 2).choose (k - 1)` (`3 ≤ k ≤ n - 1`).
- `Papers.arxiv_2302_13767.card_fishburn21354NotPrefix`:
  `|F_n^{<k 1 2 ... \bar{i}>}(321, 21354)| = (n - i).choose (k - i + 1)`.
- `Papers.arxiv_2302_13767.card_fishburn21354Prefix_one`:
  `|F_n^{<k 1>}(321, 21354)| = (n - 1).choose (k - 1) - 1` (`2 ≤ k ≤ n - 1`).
- `Papers.arxiv_2302_13767.thm_321_21354`, `Papers.arxiv_2302_13767.thm_321_21354_int`:
  main enumeration `|F_n(321, 21354)| = 2 ^ n - n.choose 2 - 1` (`1 ≤ n`).
- `Papers.arxiv_2302_13767.size_five_21354_witnesses`: concrete `Fin 4` and `Fin 5` witnesses.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`), Subsection 4.2:
  Theorem  / `\eqref{eq21354}` (lines 951–956) and proof (lines 963–1068).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section CaseAEnumeration

private def caseAG {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) (v : Fin n) : Fin n :=
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  if hv0 : v.val = 0 then ⟨1, by omega⟩
  else if hv1 : v.val = 1 then ⟨3, by omega⟩
  else if hv2 : v.val < k₀ then
    ⟨4 + ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).val,
      by have := ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).isLt; omega⟩
  else if hv3 : v.val = k₀ then ⟨0, by omega⟩
  else if hv4 : v.val < m₀ then
    ⟨4 + ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val + (v.val - (k₀ + 1)),
      by have := ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).isLt; omega⟩
  else if hv5 : v.val = m₀ then ⟨2, by omega⟩
  else
    let cw := ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val
    if cw < ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val then
      ⟨4 + cw, by have := ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).isLt; omega⟩
    else
      ⟨4 + cw + (m₀ - k₀ - 2),
        by have := ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).isLt; omega⟩

private lemma caseAG_zero {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hv : v.val = 0) : (caseAG hk₀ hm₁ hm₂ T hT v).val = 1 := by
  dsimp only [caseAG]; rw [dite_eq_left hv]

private lemma caseAG_one {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hv : v.val = 1) : (caseAG hk₀ hm₁ hm₂ T hT v).val = 3 := by
  dsimp only [caseAG]; rw [dite_eq_right (by omega), dite_eq_left hv]

private lemma caseAG_below {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hv2 : 2 ≤ v.val) (hvk : v.val < k₀) :
    (caseAG hk₀ hm₁ hm₂ T hT v).val = 4 + ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).val := by
  dsimp only [caseAG]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hvk]

private lemma caseAG_head {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hv : v.val = k₀) : (caseAG hk₀ hm₁ hm₂ T hT v).val = 0 := by
  dsimp only [caseAG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hv]

private lemma caseAG_mid {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hkv : k₀ + 1 ≤ v.val) (hvm : v.val < m₀) :
    (caseAG hk₀ hm₁ hm₂ T hT v).val =
      4 + ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val + (v.val - (k₀ + 1)) := by
  dsimp only [caseAG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hvm]

private lemma caseAG_m0 {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) {v : Fin n}
    (hv : v.val = m₀) : (caseAG hk₀ hm₁ hm₂ T hT v).val = 2 := by
  dsimp only [caseAG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hv]

private lemma caseAG_above {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1)
    (hTc : Tᶜ.card = n - 1 - m₀) {v : Fin n} (hmv : m₀ < v.val) :
    (caseAG hk₀ hm₁ hm₂ T hT v).val =
      let cw := ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val
      if cw < ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val then 4 + cw
      else 4 + cw + (m₀ - k₀ - 2) := by
  dsimp only [caseAG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  split_ifs <;> rfl

private lemma caseAG_lt_m0 {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1)
    {u v : Fin n} (huv : u < v) (hvm : v.val < m₀) (hvk : v.val ≠ k₀) :
    caseAG hk₀ hm₁ hm₂ T hT u < caseAG hk₀ hm₁ hm₂ T hT v := by
  have huv' : u.val < v.val := huv; rw [Fin.lt_def]
  have hbelow_lt : ∀ {x : Fin n} (hx1 : 2 ≤ x.val) (hx2 : x.val < k₀),
      ((T.orderEmbOfFin hT) ⟨x.val - 2, by omega⟩).val <
        ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val := fun _ _ ↦
    (T.orderEmbOfFin hT).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
  rcases (by omega : v.val = 1 ∨ (2 ≤ v.val ∧ v.val < k₀) ∨ (k₀ + 1 ≤ v.val ∧ v.val < m₀)) with
    hv1 | ⟨hv2a, hv2b⟩ | ⟨hv3a, hv3b⟩
  · rw [caseAG_zero hk₀ hm₁ hm₂ T hT (by omega), caseAG_one hk₀ hm₁ hm₂ T hT hv1]; omega
  · rw [caseAG_below hk₀ hm₁ hm₂ T hT hv2a hv2b]
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ 2 ≤ u.val) with hu0 | hu1 | hu2
    · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hu0]; omega
    · rw [caseAG_one hk₀ hm₁ hm₂ T hT hu1]; omega
    · rw [caseAG_below hk₀ hm₁ hm₂ T hT hu2 (by omega)]
      exact Nat.add_lt_add_left
        ((T.orderEmbOfFin hT).strictMono (Fin.lt_def.mpr (by dsimp only; omega))) 4
  · rw [caseAG_mid hk₀ hm₁ hm₂ T hT hv3a hv3b]
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ (2 ≤ u.val ∧ u.val < k₀) ∨
        u.val = k₀ ∨ k₀ + 1 ≤ u.val) with hu0 | hu1 | ⟨hu2a, hu2b⟩ | hu3 | hu4
    · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hu0]; omega
    · rw [caseAG_one hk₀ hm₁ hm₂ T hT hu1]; omega
    · rw [caseAG_below hk₀ hm₁ hm₂ T hT hu2a hu2b]; have := hbelow_lt hu2a hu2b; omega
    · rw [caseAG_head hk₀ hm₁ hm₂ T hT hu3]; omega
    · rw [caseAG_mid hk₀ hm₁ hm₂ T hT hu4 (by omega)]; omega

private lemma caseAG_lt_above {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1)
    {u v : Fin n} (hu : m₀ ≤ u.val) (huv : u < v) :
    caseAG hk₀ hm₁ hm₂ T hT u < caseAG hk₀ hm₁ hm₂ T hT v := by
  have huv' : u.val < v.val := huv
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have hv_gt : m₀ < v.val := by omega
  rw [Fin.lt_def, caseAG_above hk₀ hm₁ hm₂ T hT hTc (v := v) hv_gt]
  rcases eq_or_lt_of_le hu with hum | hum
  · rw [caseAG_m0 hk₀ hm₁ hm₂ T hT hum.symm]; dsimp only; split_ifs <;> omega
  · rw [caseAG_above hk₀ hm₁ hm₂ T hT hTc hum]
    have hcw : ((Tᶜ.orderEmbOfFin hTc) ⟨u.val - (m₀ + 1), by omega⟩).val <
        ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val :=
      (Tᶜ.orderEmbOfFin hTc).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
    dsimp only; split_ifs <;> omega

private lemma caseAG_inj {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) :
    Function.Injective (caseAG hk₀ hm₁ hm₂ T hT) := by
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have hne : ∀ u v : Fin n, u < v → caseAG hk₀ hm₁ hm₂ T hT u ≠ caseAG hk₀ hm₁ hm₂ T hT v :=
    fun u v huv heq ↦ by
      have huv' : u.val < v.val := huv
      by_cases hvm : v.val < m₀
      · by_cases hvk : v.val = k₀
        · have heqv := congrArg Fin.val heq
          rw [caseAG_head hk₀ hm₁ hm₂ T hT hvk] at heqv
          rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ 2 ≤ u.val) with hu0 | hu1 | hu2
          · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hu0] at heqv; omega
          · rw [caseAG_one hk₀ hm₁ hm₂ T hT hu1] at heqv; omega
          · rw [caseAG_below hk₀ hm₁ hm₂ T hT hu2 (by omega)] at heqv; omega
        · exact (caseAG_lt_m0 hk₀ hm₁ hm₂ T hT huv hvm hvk).ne heq
      · by_cases hu : m₀ ≤ u.val
        · exact (caseAG_lt_above hk₀ hm₁ hm₂ T hT hu huv).ne heq
        · have heqv := congrArg Fin.val heq
          have hlo : (caseAG hk₀ hm₁ hm₂ T hT u).val ≠ 2 := by
            rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ (2 ≤ u.val ∧ u.val < k₀) ∨
                u.val = k₀ ∨ k₀ + 1 ≤ u.val) with hu0 | hu1 | ⟨hu2a, hu2b⟩ | hu3 | hu4
            · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hu0]; omega
            · rw [caseAG_one hk₀ hm₁ hm₂ T hT hu1]; omega
            · rw [caseAG_below hk₀ hm₁ hm₂ T hT hu2a hu2b]; omega
            · rw [caseAG_head hk₀ hm₁ hm₂ T hT hu3]; omega
            · rw [caseAG_mid hk₀ hm₁ hm₂ T hT hu4 (by omega)]; omega
          rcases eq_or_lt_of_le (not_lt.mp hvm) with hvm0 | hvm0
          · rw [caseAG_m0 hk₀ hm₁ hm₂ T hT hvm0.symm] at heqv; omega
          · rw [caseAG_above hk₀ hm₁ hm₂ T hT hTc hvm0] at heqv; dsimp only at heqv
            have hdisj : ∀ j : Fin (k₀ - 1),
                ((T.orderEmbOfFin hT) j).val ≠
                  ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val := fun j h ↦
              (Finset.mem_compl.mp (Tᶜ.orderEmbOfFin_mem hTc ⟨v.val - (m₀ + 1), by omega⟩))
                (Fin.ext h ▸ T.orderEmbOfFin_mem hT j)
            have hjB_ne := hdisj ⟨k₀ - 2, by omega⟩
            rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ (2 ≤ u.val ∧ u.val < k₀) ∨
                u.val = k₀ ∨ k₀ + 1 ≤ u.val) with hu0 | hu1 | ⟨hu2a, hu2b⟩ | hu3 | hu4
            · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hu0] at heqv; split_ifs at heqv <;> omega
            · rw [caseAG_one hk₀ hm₁ hm₂ T hT hu1] at heqv; split_ifs at heqv <;> omega
            · rw [caseAG_below hk₀ hm₁ hm₂ T hT hu2a hu2b] at heqv
              have hne_u := hdisj ⟨u.val - 2, by omega⟩
              have hlt_u : ((T.orderEmbOfFin hT) ⟨u.val - 2, by omega⟩).val <
                  ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val :=
                (T.orderEmbOfFin hT).strictMono (Fin.lt_def.mpr (by dsimp only; omega))
              split_ifs at heqv <;> omega
            · rw [caseAG_head hk₀ hm₁ hm₂ T hT hu3] at heqv; split_ifs at heqv <;> omega
            · rw [caseAG_mid hk₀ hm₁ hm₂ T hT hu4 (by omega)] at heqv
              split_ifs at heqv <;> omega
  intro u v heq; rcases lt_trichotomy u v with h | rfl | h
  · exact absurd heq (hne u v h)
  · rfl
  · exact absurd heq.symm (hne v u h)

private noncomputable def caseAPerm {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) :
    Perm (Fin n) :=
  (Equiv.ofBijective (caseAG hk₀ hm₁ hm₂ T hT)
    (Finite.injective_iff_bijective.mp (caseAG_inj hk₀ hm₁ hm₂ T hT))).symm

private lemma caseAPerm_symm_val {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1)
    (v : Fin n) : (caseAPerm hk₀ hm₁ hm₂ T hT).symm v = caseAG hk₀ hm₁ hm₂ T hT v := rfl

private lemma caseAPerm_apply_caseAG {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1)
    (v : Fin n) : caseAPerm hk₀ hm₁ hm₂ T hT (caseAG hk₀ hm₁ hm₂ T hT v) = v :=
  (Equiv.ofBijective (caseAG hk₀ hm₁ hm₂ T hT) _).symm_apply_apply v

private lemma caseAPerm_mem {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1) :
    let ω := caseAPerm hk₀ hm₁ hm₂ T hT
    ω ∈ fishburn21354NotPrefix n (k₀ + 1) 2 ∧ (ω ⟨2, by omega⟩).val ≠ k₀ + 1 := by
  intro ω
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have hω0 : ω ⟨0, by omega⟩ = ⟨k₀, by omega⟩ :=
    (Fin.ext (caseAG_head hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseAG hk₀ hm₁ hm₂ T hT ⟨k₀, by omega⟩ = ⟨0, by omega⟩) ▸
      caseAPerm_apply_caseAG hk₀ hm₁ hm₂ T hT _
  have hω1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
    (Fin.ext (caseAG_zero hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseAG hk₀ hm₁ hm₂ T hT ⟨0, by omega⟩ = ⟨1, by omega⟩) ▸
      caseAPerm_apply_caseAG hk₀ hm₁ hm₂ T hT _
  have hω2 : ω ⟨2, by omega⟩ = ⟨m₀, by omega⟩ :=
    (Fin.ext (caseAG_m0 hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseAG hk₀ hm₁ hm₂ T hT ⟨m₀, by omega⟩ = ⟨2, by omega⟩) ▸
      caseAPerm_apply_caseAG hk₀ hm₁ hm₂ T hT _
  have hω3 : ω ⟨3, by omega⟩ = ⟨1, by omega⟩ :=
    (Fin.ext (caseAG_one hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseAG hk₀ hm₁ hm₂ T hT ⟨1, by omega⟩ = ⟨3, by omega⟩) ▸
      caseAPerm_apply_caseAG hk₀ hm₁ hm₂ T hT _
  have hinv_m0 : ∀ a b : Fin n, a < b → ω b < ω a → (ω a).val < m₀ →
      (ω a).val = k₀ ∧ (ω b).val < k₀ := fun a b hab hba ham ↦ by
    have hga : caseAG hk₀ hm₁ hm₂ T hT (ω a) < caseAG hk₀ hm₁ hm₂ T hT (ω b) := by
      change ω.symm (ω a) < ω.symm (ω b)
      rw [ω.symm_apply_apply, ω.symm_apply_apply]; exact hab
    by_contra hnot
    exact hga.asymm (caseAG_lt_m0 hk₀ hm₁ hm₂ T hT hba ham fun hk ↦
      hnot ⟨hk, by have : (ω b).val < (ω a).val := hba; omega⟩)
  have hnot_abv : ∀ a b : Fin n, a < b → ω b < ω a → m₀ ≤ (ω b).val → False :=
    fun a b hab hba hbm ↦ by
      have hga : caseAG hk₀ hm₁ hm₂ T hT (ω a) < caseAG hk₀ hm₁ hm₂ T hT (ω b) := by
        change ω.symm (ω a) < ω.symm (ω b)
        rw [ω.symm_apply_apply, ω.symm_apply_apply]; exact hab
      exact hga.asymm (caseAG_lt_above hk₀ hm₁ hm₂ T hT hbm hba)
  have hfb : ω.IsFishburn := by
    rw [isFishburn_iff_forall]; intro i k j hik hkj hji hikv _
    have hij : i < j := (Fin.lt_def.mpr (by omega)).trans hkj
    have hlt' : (ω i).val < (ω k).val := hikv
    by_cases him : (ω i).val < m₀
    · have hi0 : i = ⟨0, by omega⟩ := ω.injective (hω0 ▸ Fin.ext (hinv_m0 i j hij hji him).1)
      have hk1 : k = ⟨1, by omega⟩ := Fin.ext (by rw [hi0] at hik; exact hik)
      rw [hi0, hk1, hω0, hω1] at hlt'; dsimp only at hlt'; omega
    · by_cases hie : (ω i).val = m₀
      · have hi2 : i = ⟨2, by omega⟩ := ω.injective (hω2 ▸ Fin.ext hie)
        have hk3 : k = ⟨3, by omega⟩ := Fin.ext (by rw [hi2] at hik; exact hik)
        rw [hi2, hk3, hω2, hω3] at hlt'; dsimp only at hlt'; omega
      · exact hnot_abv i j hij hji (by omega)
  have h321 : ω.AvoidsPattern PatternPerm.perm321 := (avoidsPattern_perm321_iff ω).mpr
    fun a b c hab hbc ⟨hcb, hba⟩ ↦ by
      by_cases hbm : (ω b).val < m₀
      · have hb0 : b = ⟨0, by omega⟩ := ω.injective (hω0 ▸ Fin.ext (hinv_m0 b c hbc hcb hbm).1)
        have : a.val < b.val := hab; rw [hb0] at this; dsimp only at this; omega
      · exact hnot_abv a b hab hba (not_lt.mp hbm)
  have h21354 : ω.AvoidsPattern perm21354 := (avoidsPattern_perm21354_iff ω).mpr
    fun a b c d e hab hbc hcd hde ⟨hba, hac, hce, hed⟩ ↦ by
      have hdm : m₀ < (ω d).val := by
        have hd3 : 3 ≤ d.val := by
          have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
          omega
        by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hdm' | hdm'
        · have hd0 : d = ⟨0, by omega⟩ := ω.injective (hω0 ▸ Fin.ext (hinv_m0 d e hde hed hdm').1)
          rw [hd0] at hd3; dsimp only at hd3; omega
        · have hd2 : d = ⟨2, by omega⟩ := ω.injective (hω2 ▸ Fin.ext hdm')
          rw [hd2] at hd3; dsimp only at hd3; omega
      have hem : (ω e).val < m₀ := by by_contra hge; exact hnot_abv d e hde hed (not_lt.mp hge)
      have ha0 : (ω a).val = k₀ := (hinv_m0 a b hab hba (by
        have : (ω a).val < (ω c).val := hac; have : (ω c).val < (ω e).val := hce; omega)).1
      have hc_val := congrArg Fin.val (ω.symm_apply_apply c)
      have he_val := congrArg Fin.val (ω.symm_apply_apply e)
      have hd_val := congrArg Fin.val (ω.symm_apply_apply d)
      have hkc : k₀ < (ω c).val := by have : (ω a).val < (ω c).val := hac; omega
      have hce' : (ω c).val < (ω e).val := hce
      rw [caseAPerm_symm_val, caseAG_mid hk₀ hm₁ hm₂ T hT hkc (by omega)] at hc_val
      rw [caseAPerm_symm_val, caseAG_mid hk₀ hm₁ hm₂ T hT (by omega) hem] at he_val
      rw [caseAPerm_symm_val, caseAG_above hk₀ hm₁ hm₂ T hT hTc hdm] at hd_val
      have hcd' : c.val < d.val := hcd; have hde' : d.val < e.val := hde
      dsimp only at hd_val; split_ifs at hd_val
      · omega
      · have hne : ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val ≠
            ((Tᶜ.orderEmbOfFin hTc) ⟨(ω d).val - (m₀ + 1), by omega⟩).val := fun h ↦
          (Finset.mem_compl.mp (Tᶜ.orderEmbOfFin_mem hTc ⟨(ω d).val - (m₀ + 1), by omega⟩))
            (Fin.ext h ▸ T.orderEmbOfFin_mem hT ⟨k₀ - 2, by omega⟩)
        omega
  refine ⟨?_, by rw [hω2]; dsimp only; omega⟩
  rw [mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega),
    mem_fishburn21354Prefix_of le_rfl (by omega) (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨⟨hfb, h321, h21354⟩, congrArg Fin.val hω0, fun j ↦ ?_⟩, ?_⟩
  · fin_cases j; exact congrArg Fin.val hω1
  · rw [hω2]; dsimp only; omega

private lemma card_notTwo_caseA {n k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2) :
    ((fishburn21354NotPrefix n (k₀ + 1) 2).filter fun ω ↦ (ω ⟨2, by omega⟩).val ≠ k₀ + 1).card =
      ∑ m₀ ∈ Finset.Icc (k₀ + 2) (n - 1), (n - 1 - m₀ + (k₀ - 1)).choose (k₀ - 1) := by
  let Sa := (fishburn21354NotPrefix n (k₀ + 1) 2).filter fun ω ↦ (ω ⟨2, by omega⟩).val ≠ k₀ + 1
  let I := Finset.Icc (k₀ + 2) (n - 1)
  let M_fn := fun m₀ : ℕ ↦ (k₀ - 1) + (n - 1 - m₀)
  let S_dom := I.sigma fun m₀ ↦ (Finset.univ : Finset (Fin (M_fn m₀))).powersetCard (k₀ - 1)
  have hm_val : ∀ {m₀ : ℕ} (hm₁ : k₀ + 2 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
      (T : Finset (Fin ((k₀ - 1) + (n - 1 - m₀)))) (hT : T.card = k₀ - 1),
      (caseAPerm hk₀ hm₁ hm₂ T hT ⟨2, by omega⟩).val = m₀ := fun {m₀} hm₁ hm₂ T hT ↦
    congrArg Fin.val <|
      (Fin.ext (caseAG_m0 hk₀ hm₁ hm₂ T hT rfl) :
        caseAG hk₀ hm₁ hm₂ T hT ⟨m₀, by omega⟩ = (⟨2, by omega⟩ : Fin n)) ▸
        caseAPerm_apply_caseAG hk₀ hm₁ hm₂ T hT _
  have hcard : S_dom.card = Sa.card := by
    refine Finset.card_bij
      (fun a ha ↦ caseAPerm hk₀
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).1
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).2 a.2
        (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp ha).2).2)
      (fun a ha ↦ Finset.mem_filter.mpr (caseAPerm_mem hk₀ _ _ _ _))
      (fun ⟨m₁, T₁⟩ h₁ ⟨m₂, T₂⟩ h₂ heq ↦ ?_) (fun ω hω_mem ↦ ?_)
    · have hm₁ := Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).1
      have hm₂ := Finset.mem_Icc.mp (Finset.mem_sigma.mp h₂).1
      have hT₁ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₁).2).2
      have hT₂ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₂).2).2
      dsimp only [Sigma.fst, Sigma.snd] at hm₁ hm₂ hT₁ hT₂ heq
      have hm_eq : m₁ = m₂ := by
        have hv2 := congrArg (fun σ : Perm (Fin n) ↦ (σ ⟨2, by omega⟩).val) heq
        calc m₁ = (caseAPerm hk₀ hm₁.1 hm₁.2 T₁ hT₁ ⟨2, by omega⟩).val :=
              (hm_val hm₁.1 hm₁.2 T₁ hT₁).symm
          _ = (caseAPerm hk₀ hm₂.1 hm₂.2 T₂ hT₂ ⟨2, by omega⟩).val := hv2
          _ = m₂ := hm_val hm₂.1 hm₂.2 T₂ hT₂
      subst hm_eq; dsimp only [M_fn] at T₁ T₂
      have hj12 : ((T₁.orderEmbOfFin hT₁) ⟨k₀ - 2, by omega⟩).val =
          ((T₂.orderEmbOfFin hT₂) ⟨k₀ - 2, by omega⟩).val := by
        have hv := congrArg (fun σ : Perm (Fin n) ↦ (σ.symm ⟨k₀ + 1, by omega⟩).val) heq
        have h1' := caseAG_mid hk₀ hm₁.1 hm₁.2 T₁ hT₁
          (v := ⟨k₀ + 1, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        have h2' := caseAG_mid hk₀ hm₂.1 hm₂.2 T₂ hT₂
          (v := ⟨k₀ + 1, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        have hve := h1'.symm.trans (hv.trans h2')
        dsimp only at hve; omega
      have hEmb : T₁.orderEmbOfFin hT₁ = T₂.orderEmbOfFin hT₂ := by
        ext i; by_cases hi : i.val < k₀ - 2
        · have hv := congrArg (fun σ : Perm (Fin n) ↦ (σ.symm ⟨i.val + 2, by omega⟩).val) heq
          have hidx : (⟨(⟨i.val + 2, by omega⟩ : Fin n).val - 2,
              by dsimp only; omega⟩ : Fin (k₀ - 1)) = i :=
            Fin.ext (by dsimp only; omega)
          have h1' := caseAG_below hk₀ hm₁.1 hm₁.2 T₁ hT₁
            (v := ⟨i.val + 2, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
          have h2' := caseAG_below hk₀ hm₂.1 hm₂.2 T₂ hT₂
            (v := ⟨i.val + 2, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
          simp only [hidx] at h1' h2'
          have hve := h1'.symm.trans (hv.trans h2')
          omega
        · rw [show i = ⟨k₀ - 2, by omega⟩ from Fin.ext (by dsimp only; have := i.isLt; omega)]
          exact hj12
      have hTeq : T₁ = T₂ := by
        rw [← Finset.image_orderEmbOfFin_univ T₁ hT₁,
          ← Finset.image_orderEmbOfFin_univ T₂ hT₂, hEmb]
      exact Sigma.ext rfl (heq_of_eq hTeq)
    · rcases Finset.mem_filter.mp hω_mem with ⟨hω, h2⟩
      rcases (mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega) ω).mp hω with ⟨hp, _⟩
      rcases (mem_fishburn21354Prefix_of le_rfl (by omega) (by omega) ω).mp hp with ⟨hmem, h0, h1⟩
      rcases mem_fishburnAvoiding_pair.mp hmem with ⟨hfb, h321, h21354⟩
      have h0' : (ω ⟨0, by omega⟩).val = k₀ := by omega
      have h1' : (ω ⟨1, by omega⟩).val = 0 := h1 ⟨0, Nat.zero_lt_one⟩
      let p₁ := ω.symm ⟨1, by omega⟩
      have hp₁ : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hp₁_3 := notTwo_p1_ge_three_21354 hk₀ hk₂ hω
      have hmid := notTwo_mid_ge_and_inc_21354 hk₀ hk₂ hω
      have h2_ge := hmid.1 ⟨2, by omega⟩ le_rfl (by dsimp only; omega)
      let m₀ := (ω ⟨2, by omega⟩).val
      have hm₁ : k₀ + 2 ≤ m₀ := by omega
      have hm₂ : m₀ ≤ n - 1 := by have := (ω ⟨2, by omega⟩).isLt; omega
      have hm₀ : (ω ⟨2, by omega⟩).val = m₀ := rfl
      have hp₁_eq : p₁.val = 3 := by
        by_contra hne; have hp₁_4 : 4 ≤ p₁.val := by omega
        let y := ω.symm ⟨m₀ - 1, by omega⟩
        have hyv : (ω y).val = m₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
        have hy_gt : p₁ < y := Fin.lt_def.mpr <| by
          by_contra hle; have hle' : y.val ≤ p₁.val := not_lt.mp hle
          have hy0 := symm_val_ne_of_apply_eq_21354 h0'
            (show (⟨m₀ - 1, by omega⟩ : Fin n).val ≠ k₀ by dsimp only; omega)
          have hy1 := symm_val_ne_of_apply_eq_21354 h1'
            (show (⟨m₀ - 1, by omega⟩ : Fin n).val ≠ 0 by dsimp only; omega)
          have hyp := symm_val_ne_of_apply_eq_21354 hp₁
            (show (⟨m₀ - 1, by omega⟩ : Fin n).val ≠ 1 by dsimp only; omega)
          have hy2 := symm_val_ne_of_apply_eq_21354 hm₀
            (show (⟨m₀ - 1, by omega⟩ : Fin n).val ≠ m₀ by dsimp only; omega)
          dsimp only [y] at hy0 hy1 hyp hy2
          have h2y : (ω ⟨2, by omega⟩).val < (ω y).val :=
            hmid.2 ⟨2, by omega⟩ y le_rfl (Fin.lt_def.mpr (by dsimp only; omega)) (by omega)
          omega
        exact (isFishburn_iff_forall ω).mp hfb ⟨2, by omega⟩ ⟨3, by omega⟩ y rfl
          (Fin.lt_def.mpr (lt_trans hp₁_4 hy_gt))
          (Fin.lt_def.mpr (by dsimp only [m₀] at hyv ⊢; omega))
          (hmid.2 ⟨2, by omega⟩ ⟨3, by omega⟩ le_rfl (Fin.lt_def.mpr (by dsimp only; omega)) hp₁_4)
          (by dsimp only [m₀] at hyv; omega)
      have hω3 : (ω ⟨3, by omega⟩).val = 1 := by
        rw [show (⟨3, by omega⟩ : Fin n) = p₁ from Fin.ext hp₁_eq.symm]; exact hp₁
      have hsym_ge4 : ∀ v : Fin n, v.val ≠ 0 → v.val ≠ 1 → v.val ≠ k₀ → v.val ≠ m₀ →
          4 ≤ (ω.symm v).val := fun v hv0 hv1 hvk hvm ↦ by
        have hn0 := symm_val_ne_of_apply_eq_21354 h0' hvk
        have hn1 := symm_val_ne_of_apply_eq_21354 h1' hv0
        have hn2 := symm_val_ne_of_apply_eq_21354 hm₀ hvm
        have hn3 := symm_val_ne_of_apply_eq_21354 hω3 hv1
        dsimp only at hn0 hn1 hn2 hn3; omega
      have hAB : ∀ a b : Fin n, 4 ≤ a.val → 4 ≤ b.val → (ω a).val < k₀ →
          k₀ < (ω b).val → (ω b).val < m₀ → a < b := fun a b ha4 hb4 hak hbk hbm ↦ by
        by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · omega
        · exact (avoidsPattern_perm321_iff ω).mp h321 ⟨2, by omega⟩ b a
            (Fin.lt_def.mpr (by dsimp only; omega)) hba
            ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by rw [hm₀]; omega)⟩
      have hB_sm : ∀ a b : Fin n, 4 ≤ a.val → a < b →
          k₀ < (ω a).val → (ω a).val < m₀ → k₀ < (ω b).val → (ω b).val < m₀ → ω a < ω b :=
        fun a b ha4 hab hka ham hkb hbm ↦ by
          rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
          · exact hlt
          · exact absurd ⟨hgt, Fin.lt_def.mpr (by rw [hm₀]; omega)⟩
              ((avoidsPattern_perm321_iff ω).mp h321 ⟨2, by omega⟩ a b
                (Fin.lt_def.mpr (by dsimp only; omega)) hab)
      let q₁ := ω.symm ⟨k₀ + 1, by omega⟩; let q₂ := ω.symm ⟨m₀ - 1, by omega⟩
      have hq₁_val : (ω q₁).val = k₀ + 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hq₂_val : (ω q₂).val = m₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hq₁_4 : 4 ≤ q₁.val := hsym_ge4 ⟨k₀ + 1, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      have hq₂_4 : 4 ≤ q₂.val := hsym_ge4 ⟨m₀ - 1, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      have hq₁₂ : q₁ ≤ q₂ := by
        by_contra hlt; have h21 : q₂ < q₁ := not_le.mp hlt
        have := hB_sm q₂ q₁ hq₂_4 h21 (by rw [hq₂_val]; omega) (by rw [hq₂_val]; omega)
          (by rw [hq₁_val]; omega) (by rw [hq₁_val]; omega)
        rw [Fin.lt_def, hq₁_val, hq₂_val] at this; omega
      have hno_C : ∀ x : Fin n, q₁ < x → x < q₂ → ¬ m₀ < (ω x).val := fun x h1x hx2 hmx ↦ by
        have h12 : q₁ ≠ q₂ := (lt_trans h1x hx2).ne
        have hne_val : (ω q₁).val ≠ (ω q₂).val := fun h ↦ h12 (ω.injective (Fin.ext h))
        rw [hq₁_val, hq₂_val] at hne_val
        exact (avoidsPattern_perm21354_iff ω).mp h21354 ⟨0, by omega⟩ ⟨1, by omega⟩ q₁ x q₂
          (Fin.lt_def.mpr Nat.zero_lt_one) (Fin.lt_def.mpr (by dsimp only; omega)) h1x hx2
          ⟨Fin.lt_def.mpr (by rw [h1', h0']; omega),
           Fin.lt_def.mpr (by rw [h0', hq₁_val]; omega),
           Fin.lt_def.mpr (by rw [hq₁_val, hq₂_val]; omega),
           Fin.lt_def.mpr (by rw [hq₂_val]; omega)⟩
      have hmid_B : ∀ x : Fin n, q₁.val ≤ x.val → x.val ≤ q₂.val →
          k₀ + 1 ≤ (ω x).val ∧ (ω x).val ≤ m₀ - 1 := fun x hx1 hx2 ↦ by
        have hne0 := val_ne_of_apply_eq_21354 h1' (show x.val ≠ 1 by omega)
        have hne1 := val_ne_of_apply_eq_21354 hω3 (show x.val ≠ 3 by omega)
        have hnek := val_ne_of_apply_eq_21354 h0' (show x.val ≠ 0 by omega)
        have hnem := val_ne_of_apply_eq_21354 hm₀ (show x.val ≠ 2 by omega)
        have hnotA : ¬ (ω x).val < k₀ := fun hk ↦ by
          have := hAB x q₁ (by omega) hq₁_4 hk (by rw [hq₁_val]; omega) (by rw [hq₁_val]; omega)
          omega
        have hnotC : ¬ m₀ < (ω x).val := fun hm ↦ by
          rcases eq_or_lt_of_le (show q₁ ≤ x from hx1) with rfl | h1x
          · rw [hq₁_val] at hm; omega
          · rcases eq_or_lt_of_le (show x ≤ q₂ from hx2) with rfl | hx2'
            · rw [hq₂_val] at hm; omega
            · exact hno_C x h1x hx2' hm
        omega
      have hB_symm : ∀ v : Fin n, k₀ + 1 ≤ v.val → v.val ≤ m₀ - 1 →
          q₁.val ≤ (ω.symm v).val ∧ (ω.symm v).val ≤ q₂.val := fun v hv1 hv2 ↦ by
        let y := ω.symm v; have hyv : (ω y).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
        have hy4 := hsym_ge4 v (by omega) (by omega) (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · by_contra hlt; have hy1 : y < q₁ := not_le.mp hlt
          have := hB_sm y q₁ hy4 hy1 (by rw [hyv]; omega) (by rw [hyv]; omega)
            (by rw [hq₁_val]; omega) (by rw [hq₁_val]; omega)
          rw [Fin.lt_def, hyv, hq₁_val] at this; omega
        · by_contra hlt; have h2y : q₂ < y := not_le.mp hlt
          have := hB_sm q₂ y hq₂_4 h2y (by rw [hq₂_val]; omega) (by rw [hq₂_val]; omega)
            (by rw [hyv]; omega) (by rw [hyv]; omega)
          rw [Fin.lt_def, hyv, hq₂_val] at this; omega
      let L := m₀ - k₀ - 1
      have hB_img : (Finset.Icc q₁ q₂).image ω =
          Finset.Icc ⟨k₀ + 1, by omega⟩ ⟨m₀ - 1, by omega⟩ := by
        ext v; rw [Finset.mem_image, Finset.mem_Icc]
        refine ⟨?_, fun ⟨hv1, hv2⟩ ↦ ?_⟩
        · rintro ⟨x, hx, rfl⟩; rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩; exact hmid_B x hx1 hx2
        · have hs := hB_symm v hv1 hv2
          exact ⟨ω.symm v, Finset.mem_Icc.mpr ⟨hs.1, hs.2⟩, ω.apply_symm_apply v⟩
      have hq_diff : q₂.val - q₁.val + 1 = L := by
        have hc := congrArg Finset.card hB_img
        rw [Finset.card_image_of_injective _ ω.injective, Fin.card_Icc, Fin.card_Icc] at hc
        dsimp only at hc; omega
      have hB_consec : ∀ u : Fin L,
          (ω ⟨q₁.val + u.val, by have := u.isLt; omega⟩).val = k₀ + 1 + u.val := fun u ↦ by
        let φ : Fin L → Fin L := fun j ↦
          ⟨(ω ⟨q₁.val + j.val, by have := j.isLt; omega⟩).val - (k₀ + 1), by
            have := hmid_B ⟨q₁.val + j.val, by have := j.isLt; omega⟩
              (by dsimp only; omega) (by dsimp only; have := j.isLt; omega); omega⟩
        have hφ : StrictMono φ := fun a b hab ↦ Fin.lt_def.mpr <| by
          have ha := hmid_B ⟨q₁.val + a.val, by have := a.isLt; omega⟩
            (by dsimp only; omega) (by dsimp only; have := a.isLt; omega)
          have hb := hmid_B ⟨q₁.val + b.val, by have := b.isLt; omega⟩
            (by dsimp only; omega) (by dsimp only; have := b.isLt; omega)
          have hlt : (ω ⟨q₁.val + a.val, by have := a.isLt; omega⟩).val <
              (ω ⟨q₁.val + b.val, by have := b.isLt; omega⟩).val :=
            hB_sm _ _ (by dsimp only; omega)
              (Fin.lt_def.mpr (by dsimp only; exact Nat.add_lt_add_left hab q₁.val))
              (by omega) (by omega) (by omega) (by omega)
          dsimp only [φ]; omega
        have h1 := strictMono_fin_eq_id_21354 φ hφ u
        have hm := hmid_B ⟨q₁.val + u.val, by have := u.isLt; omega⟩
          (by dsimp only; omega) (by dsimp only; have := u.isLt; omega)
        dsimp only [φ] at h1; omega
      have hC_inc : ∀ a b : Fin n, a < b → m₀ < (ω a).val → m₀ < (ω b).val → ω a < ω b :=
        fun _ _ hab ha hb ↦
          notTwo_C_inc_21354 (by omega) hk₀ h21354 h0' h1' (by omega) (by omega) hab ha hb
      let jB := q₁.val - 4; have hq₂_lt := q₂.isLt; let M := (k₀ - 1) + (n - 1 - m₀)
      have hjB_lt : jB < M := by omega
      have hsym_A : ∀ i : Fin (k₀ - 2),
          4 ≤ (ω.symm ⟨i.val + 2, by have := i.isLt; omega⟩).val ∧
            (ω.symm ⟨i.val + 2, by have := i.isLt; omega⟩).val < q₁.val := fun i ↦ by
        have hi_lt := i.isLt
        have hy4 := hsym_ge4 ⟨i.val + 2, by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        have hyv : (ω (ω.symm ⟨i.val + 2, by omega⟩)).val = i.val + 2 :=
          congrArg Fin.val (ω.apply_symm_apply _)
        exact ⟨hy4, hAB _ q₁ hy4 hq₁_4 (by rw [hyv]; omega)
          (by rw [hq₁_val]; omega) (by rw [hq₁_val]; omega)⟩
      have hsm_lt := strictMono_below_head_21354 (by omega : k₀ < n) h321 h0'
      let fA : Fin (k₀ - 1) → Fin M := fun j ↦
        if hj : j.val < k₀ - 2 then
          ⟨(ω.symm ⟨j.val + 2, by omega⟩).val - 4,
            by have h := (hsym_A ⟨j.val, hj⟩).2; dsimp only at h; omega⟩
        else ⟨jB, hjB_lt⟩
      have hfA_mono : StrictMono fA := fun a b hab ↦ Fin.lt_def.mpr <| by
        have hab' : a.val < b.val := hab
        by_cases hb : b.val < k₀ - 2
        · have ha : a.val < k₀ - 2 := by omega
          have ha' := hsym_A ⟨a.val, ha⟩; have hb' := hsym_A ⟨b.val, hb⟩
          have hsm := hsm_lt (show (⟨a.val + 2, by omega⟩ : Fin k₀) <
            ⟨b.val + 2, by omega⟩ from Fin.lt_def.mpr (by dsimp only; omega))
          dsimp only [fA]; rw [dite_eq_left ha, dite_eq_left hb]
          dsimp only at ha' hb' hsm ⊢; omega
        · have ha : a.val < k₀ - 2 := by have := b.isLt; omega
          have ha' := hsym_A ⟨a.val, ha⟩
          dsimp only [fA]; rw [dite_eq_left ha, dite_eq_right hb]; dsimp only at ha' ⊢; omega
      let T : Finset (Fin M) := Finset.univ.image fA
      have hT : T.card = k₀ - 1 := by
        rw [Finset.card_image_of_injective _ hfA_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
      have hT_emb : ∀ i : Fin (k₀ - 1), (T.orderEmbOfFin hT) i = fA i :=
        fun i ↦ orderEmbOfFin_image_eq_21354 hfA_mono hT i
      have hC_pos : ∀ w : Fin (n - 1 - m₀),
          let p := (ω.symm ⟨m₀ + 1 + w.val, by have := w.isLt; omega⟩).val
          (4 ≤ p ∧ p < q₁.val) ∨ q₁.val + L ≤ p := fun w ↦ by
        have hw_lt := w.isLt
        have hy4 := hsym_ge4 ⟨m₀ + 1 + w.val, by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        dsimp only
        by_cases hlt : (ω.symm ⟨m₀ + 1 + w.val, by omega⟩).val < q₁.val
        · exact Or.inl ⟨hy4, hlt⟩
        · right; by_contra hlt2
          have hm := hmid_B (ω.symm ⟨m₀ + 1 + w.val, by omega⟩) (not_lt.mp hlt) (by omega)
          rw [congrArg Fin.val (ω.apply_symm_apply _)] at hm; dsimp only at hm; omega
      let gA : Fin (n - 1 - m₀) → Fin M := fun j ↦
        let p := (ω.symm ⟨m₀ + 1 + j.val, by have := j.isLt; omega⟩).val
        if hp : p < q₁.val then ⟨p - 4, by have := hC_pos j; omega⟩
        else ⟨p - 4 - (L - 1),
          by have := hC_pos j; have := (ω.symm ⟨m₀ + 1 + j.val, by have := j.isLt; omega⟩).isLt
             omega⟩
      have hgA_mono : StrictMono gA := fun a b hab ↦ Fin.lt_def.mpr <| by
        have ha := hC_pos a; have hb := hC_pos b
        have hlt : ω.symm ⟨m₀ + 1 + a.val, by have := a.isLt; omega⟩ <
            ω.symm ⟨m₀ + 1 + b.val, by have := b.isLt; omega⟩ := by
          by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hba
          · have := congrArg Fin.val (ω.symm.injective heq); dsimp only at this; omega
          · have hc := hC_inc _ _ hba (by rw [ω.apply_symm_apply]; dsimp only; omega)
              (by rw [ω.apply_symm_apply]; dsimp only; omega)
            rw [ω.apply_symm_apply, ω.apply_symm_apply, Fin.lt_def] at hc
            dsimp only at hc; exact hab.not_ge (by omega)
        have hlt' : (ω.symm ⟨m₀ + 1 + a.val, _⟩).val < (ω.symm ⟨m₀ + 1 + b.val, _⟩).val := hlt
        dsimp only [gA] at ha hb ⊢
        split_ifs <;> rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2 <;>
          (dsimp only at *; omega)
      have hC_emb : ∀ w : Fin (n - 1 - m₀), (Tᶜ.orderEmbOfFin hTc) w = gA w :=
        fun w ↦ orderEmbOfFin_compl_image_eq_21354 (f := fA) hgA_mono (fun i w' hiw ↦ by
          have hc := hC_pos w'; have hv := congrArg Fin.val hiw
          by_cases hi : i.val < k₀ - 2
          · have ha' := hsym_A ⟨i.val, hi⟩
            dsimp only [fA, gA] at hc hv; rw [dite_eq_left hi] at hv
            split_ifs at hv <;> rcases hc with hc1 | hc2 <;> try (dsimp only at ha' hv; omega)
            dsimp only at ha' hv
            have hseq := congrArg Fin.val (ω.symm.injective
              (Fin.ext (by omega :
                (ω.symm ⟨i.val + 2, by omega⟩).val =
                  (ω.symm ⟨m₀ + 1 + w'.val, by omega⟩).val)))
            dsimp only at hseq; have := w'.isLt; omega
          · dsimp only [fA, gA] at hc hv; rw [dite_eq_right hi] at hv
            split_ifs at hv <;> rcases hc with hc1 | hc2 <;> (dsimp only at *; omega)) hTc w
      have hjB_eq : ((T.orderEmbOfFin hT) ⟨k₀ - 2, by omega⟩).val = jB := by
        have h := congrArg Fin.val (hT_emb ⟨k₀ - 2, by omega⟩)
        dsimp only [fA] at h; rw [dite_eq_right (lt_irrefl _)] at h; exact h
      refine ⟨⟨m₀, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁, hm₂⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩, Equiv.symm_bijective.injective ?_⟩
      ext v; rw [caseAPerm_symm_val]
      rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ (2 ≤ v.val ∧ v.val < k₀) ∨
          v.val = k₀ ∨ (k₀ + 1 ≤ v.val ∧ v.val < m₀) ∨ v.val = m₀ ∨ m₀ < v.val) with
        hv0 | hv1 | ⟨hv2a, hv2b⟩ | hv3 | ⟨hv4a, hv4b⟩ | hv5 | hv6
      · rw [caseAG_zero hk₀ hm₁ hm₂ T hT hv0, show v = ⟨0, by omega⟩ from Fin.ext hv0,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext h1'.symm)]
      · rw [caseAG_one hk₀ hm₁ hm₂ T hT hv1, show v = ⟨1, by omega⟩ from Fin.ext hv1,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext hω3.symm)]
      · rw [caseAG_below hk₀ hm₁ hm₂ T hT hv2a hv2b]
        have h1 := congrArg Fin.val (hT_emb ⟨v.val - 2, by omega⟩)
        dsimp only [fA] at h1; rw [dite_eq_left (by omega)] at h1
        have ha := hsym_A ⟨v.val - 2, by omega⟩; dsimp only at ha h1
        rw [show (⟨v.val - 2 + 2, by omega⟩ : Fin n) = v from
          Fin.ext (by dsimp only; omega)] at h1 ha
        omega
      · rw [caseAG_head hk₀ hm₁ hm₂ T hT hv3, show v = ⟨k₀, by omega⟩ from Fin.ext hv3,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext h0'.symm)]
      · rw [caseAG_mid hk₀ hm₁ hm₂ T hT hv4a hv4b]
        have hbc := hB_consec ⟨v.val - (k₀ + 1), by omega⟩
        dsimp only at hbc
        have hsym := congrArg Fin.val ((Equiv.symm_apply_eq ω).mpr
          (Fin.ext (by omega) : ω ⟨q₁.val + (v.val - (k₀ + 1)), by omega⟩ = v).symm)
        dsimp only at hsym; rw [hjB_eq]; omega
      · rw [caseAG_m0 hk₀ hm₁ hm₂ T hT hv5, show v = ⟨m₀, by omega⟩ from Fin.ext hv5,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext rfl)]
      · rw [caseAG_above hk₀ hm₁ hm₂ T hT hTc hv6]
        have h1 := congrArg Fin.val (hC_emb ⟨v.val - (m₀ + 1), by omega⟩)
        have hc := hC_pos ⟨v.val - (m₀ + 1), by omega⟩
        have hωv : (ω.symm ⟨m₀ + 1 + (v.val - (m₀ + 1)), by omega⟩).val = (ω.symm v).val :=
          congrArg (fun x ↦ (ω.symm x).val) (Fin.ext (by dsimp only; omega))
        dsimp only [gA] at h1 hc
        dsimp only; rw [hjB_eq]
        split_ifs at h1 <;> split_ifs <;> rcases hc with hc1 | hc2 <;>
          (dsimp only at *; omega)
  rw [← hcard, sum_sigma_powersetCard_21354 I M_fn (k₀ - 1)]
  exact Finset.sum_congr rfl fun m₀ _ ↦ by dsimp only [M_fn]; rw [Nat.add_comm]

end CaseAEnumeration

section NotTwoAndMainEnumeration

private lemma sum_Icc_succ_bot {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Icc a b, f x) = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  have heq : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

private lemma sum_Icc_choose_rev (n r a : ℕ) (ha : a ≤ n + 1) :
    (∑ m₀ ∈ Finset.Icc a n, (n - m₀ + r).choose r) = (n + 1 - a + r).choose (r + 1) := by
  by_cases hgt : n < a
  · have h_eq : a = n + 1 := by omega
    subst h_eq
    simp
  · have han : a ≤ n := Nat.le_of_not_lt hgt
    have hbij : (∑ m₀ ∈ Finset.Icc a n, (n - m₀ + r).choose r) =
        ∑ m ∈ Finset.Icc r (n - a + r), m.choose r :=
      Finset.sum_bij (fun m₀ _ ↦ n - m₀ + r)
        (fun m₀ hm₀ ↦ by
          rcases Finset.mem_Icc.mp hm₀ with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun x hx y hy hxy ↦ by
          rcases Finset.mem_Icc.mp hx with ⟨_, hx2⟩
          rcases Finset.mem_Icc.mp hy with ⟨_, hy2⟩; omega)
        (fun m hm ↦ by
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
          exact ⟨n - (m - r), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Nat.sum_Icc_choose (n - a + r) r]; congr 1; omega

/-- For `3 ≤ k ≤ n - 1`, `|F_n^{<k 1 \bar{2}>}(321, 21354)| = (n - 2).choose (k - 1)`. -/
theorem card_fishburn21354NotPrefix_two {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 1) :
    (fishburn21354NotPrefix n k 2).card = (n - 2).choose (k - 1) := by
  let k₀ := k - 1
  have hk_eq : k = k₀ + 1 := by omega
  rw [hk_eq]
  have hsplit : (fishburn21354NotPrefix n (k₀ + 1) 2).card =
      ((fishburn21354NotPrefix n (k₀ + 1) 2).filter
        fun ω ↦ (ω ⟨2, by omega⟩).val = k₀ + 1).card +
      ((fishburn21354NotPrefix n (k₀ + 1) 2).filter
        fun ω ↦ ¬ (ω ⟨2, by omega⟩).val = k₀ + 1).card := by
    simpa using (Finset.card_filter_add_card_filter_not
      (s := fishburn21354NotPrefix n (k₀ + 1) 2)
      (fun ω : Perm (Fin n) ↦ (ω ⟨2, by omega⟩).val = k₀ + 1)).symm
  have hB := card_notTwo_caseB_21354 (n := n) (k₀ := k₀) (by omega) (by omega)
  have hA := card_notTwo_caseA (n := n) (k₀ := k₀) (by omega) (by omega)
  have hsumB := sum_Icc_choose_rev (n - 1) (k₀ - 2) (k₀ + 1) (by omega)
  have hsumA := sum_Icc_choose_rev (n - 1) (k₀ - 1) (k₀ + 2) (by omega)
  rw [hsplit, hB, hA, hsumB, hsumA]
  have hch := Nat.choose_succ_succ (n - 3) (k₀ - 1)
  simp only [Nat.succ_eq_add_one] at hch
  rw [show n - 3 + 1 = n - 2 by omega, show k₀ - 1 + 1 = k₀ by omega] at hch
  rw [show n - 1 + 1 - (k₀ + 1) + (k₀ - 2) = n - 3 by omega,
    show k₀ - 2 + 1 = k₀ - 1 by omega,
    show n - 1 + 1 - (k₀ + 2) + (k₀ - 1) = n - 3 by omega,
    show k₀ - 1 + 1 = k₀ by omega, ← hch, show k₀ + 1 - 1 = k₀ by omega]

/-- For `2 ≤ i ≤ k - 1` and `k ≤ n - 1`,
`|F_n^{<k 1 2 ... \bar{i}>}(321, 21354)| = (n - i).choose (k - i + 1)`. -/
theorem card_fishburn21354NotPrefix {n k i : ℕ} (hi : 2 ≤ i) (hik : i ≤ k - 1) (hkn : k ≤ n - 1) :
    (fishburn21354NotPrefix n k i).card = (n - i).choose (k - i + 1) := by
  by_cases hi2 : i = 2
  · subst hi2; rw [card_fishburn21354NotPrefix_two (by omega) hkn]; congr 1; omega
  · rw [card_fishburn21354NotPrefix_collapse (by omega) hik (by omega),
      card_fishburn21354NotPrefix_two (by omega) (by omega)]
    congr 1 <;> omega

private lemma card_fishburn21354Prefix_step {n k l : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k - 1)
    (hkn : k ≤ n) :
    (fishburn21354Prefix n k (l - 1)).card =
      (fishburn21354Prefix n k l).card + (fishburn21354NotPrefix n k l).card := by
  have hpart : fishburn21354Prefix n k (l - 1) =
      fishburn21354Prefix n k l ∪ fishburn21354NotPrefix n k l := by
    ext ω; rw [Finset.mem_union, mem_fishburn21354Prefix_of (by omega) (by omega) hkn,
      mem_fishburn21354Prefix_of (by omega) hlk hkn,
      mem_fishburn21354NotPrefix_of hl hlk hkn,
      mem_fishburn21354Prefix_of (by omega) (by omega) hkn]
    constructor
    · rintro ⟨hm, h0, hpre⟩
      by_cases hlv : (ω ⟨l, by omega⟩).val = l - 1
      · left; refine ⟨hm, h0, fun j ↦ ?_⟩
        by_cases hj : j.val = l - 1
        · rw [show (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n) = ⟨l, by omega⟩ from
            Fin.ext (by dsimp only; omega), hlv, hj]
        · exact hpre ⟨j.val, by have := j.isLt; omega⟩
      · exact Or.inr ⟨⟨hm, h0, hpre⟩, hlv⟩
    · rintro (⟨hm, h0, hpre⟩ | ⟨⟨hm, h0, hpre⟩, _⟩)
      · exact ⟨hm, h0, fun j ↦ hpre ⟨j.val, by have := j.isLt; omega⟩⟩
      · exact ⟨hm, h0, hpre⟩
  have hdisj : Disjoint (fishburn21354Prefix n k l) (fishburn21354NotPrefix n k l) := by
    rw [Finset.disjoint_left]; intro ω hp hnp
    have hp' := ((mem_fishburn21354Prefix_of (by omega) hlk hkn ω).mp hp).2.2 ⟨l - 1, by omega⟩
    have hnp' := ((mem_fishburn21354NotPrefix_of hl hlk hkn ω).mp hnp).2
    rw [show (⟨(l - 1) + 1, by omega⟩ : Fin n) = ⟨l, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at hp'
    exact hnp' hp'
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- For `2 ≤ k ≤ n - 1`, `|F_n^{<k 1>}(321, 21354)| = (n - 1).choose (k - 1) - 1`. -/
theorem card_fishburn21354Prefix_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    (fishburn21354Prefix n k 1).card = (n - 1).choose (k - 1) - 1 := by
  by_cases hk2_eq : k = 2
  · subst hk2_eq; have hn2 : (n - 2) + 2 = n := by omega
    have himg : fishburn21354Prefix n 2 1 =
        (fishburnAvoiding (n - 2) [PatternPerm.perm321, PatternPerm.perm132]).image
          (fun τ ↦ castPerm hn2 (prependTwoOne τ)) := by
      ext ω; rw [Finset.mem_image, mem_fishburn21354Prefix_of le_rfl le_rfl (by omega) ω,
        mem_fishburnAvoiding_pair]
      constructor
      · rintro ⟨⟨hfb, h321, h21354⟩, h0, h1⟩
        let ωc : {σ : Perm (Fin ((n - 2) + 2)) // σ 0 = 1 ∧ σ 1 = 0} :=
          ⟨castPerm hn2.symm ω, Fin.ext (by rw [castPerm_apply, Fin.val_cast]; exact h0),
            Fin.ext (by rw [castPerm_apply, Fin.val_cast]; exact h1 ⟨0, Nat.zero_lt_one⟩)⟩
        let τ := prependTwoOneEquiv (n - 2) ωc
        have hpre : castPerm hn2 (prependTwoOne τ) = ω := by
          rw [prependTwoOne_prependTwoOneEquiv, castPerm_castPerm hn2.symm hn2 ω, castPerm_refl]
        refine ⟨τ, mem_fishburnAvoiding_pair.mpr ⟨?_, ?_, ?_⟩, hpre⟩
        · rw [← isFishburn_prependTwoOne_iff, ← isFishburn_castPerm_21354_iff hn2, hpre]; exact hfb
        · rw [← avoidsPattern_prependTwoOne_perm321_iff, ← avoidsPattern_castPerm_iff hn2, hpre]
          exact h321
        · rw [← avoidsPattern_prependTwoOne_directSum_perm21_iff, ← perm21354_eq_directSum,
            ← avoidsPattern_castPerm_iff hn2, hpre]
          exact h21354
      · rintro ⟨τ, hτ, rfl⟩
        rcases mem_fishburnAvoiding_pair.mp hτ with ⟨hfb, h321, h132⟩
        refine ⟨⟨(isFishburn_castPerm_21354_iff hn2 _).mpr
            ((isFishburn_prependTwoOne_iff τ).mpr hfb),
          (avoidsPattern_castPerm_iff hn2 _ _).mpr
            ((avoidsPattern_prependTwoOne_perm321_iff τ).mpr h321),
          (avoidsPattern_castPerm_iff hn2 _ _).mpr (perm21354_eq_directSum ▸
            (avoidsPattern_prependTwoOne_directSum_perm21_iff τ _).mpr h132)⟩,
          by rw [castPerm_apply, Fin.val_cast]; rfl, fun j ↦ by fin_cases j; rfl⟩
    rw [himg, Finset.card_image_of_injective _
      (fun _ _ h ↦ prependTwoOne_injective (castPerm_injective hn2 h)),
      lem_321_132 (by omega), Nat.choose_one_right]; omega
  · have hk3 : 3 ≤ k := by omega
    have htele : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrk : r ≤ k - 1) →
        (fishburn21354Prefix n k r).card = (fishburn21354Prefix n k (k - 1)).card +
          ∑ i ∈ Finset.Icc (r + 1) (k - 1), (fishburn21354NotPrefix n k i).card := fun r ↦ by
      obtain ⟨d, hd⟩ : ∃ d, k - 1 - r = d := ⟨k - 1 - r, rfl⟩
      induction d generalizing r with
      | zero =>
        intro hr1 hrk; rw [show r = k - 1 by omega, Finset.Icc_eq_empty (by omega),
          Finset.sum_empty, add_zero]
      | succ d ih =>
        intro hr1 hrk
        have ih' := ih (r + 1) (by omega) (by omega) (by omega)
        have hst := card_fishburn21354Prefix_step (n := n) (k := k) (l := r + 1)
          (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hst
        rw [sum_Icc_succ_bot (by omega : r + 1 ≤ k - 1), hst]
        omega
    have h1 := htele 1 le_rfl (by omega)
    rw [card_fishburn21354Prefix_full (by omega) hkn] at h1
    have hnot : (∑ i ∈ Finset.Icc 2 (k - 1), (fishburn21354NotPrefix n k i).card) =
        ∑ i ∈ Finset.Icc 2 (k - 1), (n - i).choose (k - i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨h1', h2'⟩; exact card_fishburn21354NotPrefix h1' h2' hkn
    have htop : (n - k).choose (k - k + 1) = n - k := by simp
    have hIcc : (∑ i ∈ Finset.Icc 2 k, (n - i).choose (k - i + 1)) =
        (n - k) + ∑ i ∈ Finset.Icc 2 (k - 1), (n - i).choose (k - i + 1) := by
      rw [show k = (k - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show k - 1 + 1 = k by omega, htop, add_comm]
    have hsym : (∑ i ∈ Finset.Icc 2 k, (n - i).choose (k - i + 1)) =
        ∑ j ∈ Finset.Icc (n - k) (n - 2), j.choose (n - k - 1) :=
      Finset.sum_bij (fun i _ ↦ n - i)
        (fun i hi ↦ by
          rcases Finset.mem_Icc.mp hi with ⟨h1', h2'⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩; omega)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by
          rcases Finset.mem_Icc.mp hi with ⟨_, h2'⟩
          rw [← Nat.choose_symm (by omega : k - i + 1 ≤ n - i)]; congr 1; omega)
    have hfull := Nat.sum_Icc_choose (n - 2) (n - k - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show n - k - 1 + 1 = n - k by omega] at hfull
    have hbot : (∑ m ∈ Finset.Icc (n - k - 1) (n - 2), m.choose (n - k - 1)) =
        1 + ∑ j ∈ Finset.Icc (n - k) (n - 2), j.choose (n - k - 1) := by
      rw [sum_Icc_succ_bot (by omega : n - k - 1 ≤ n - 2), Nat.choose_self,
        show n - k - 1 + 1 = n - k by omega]
    rw [hbot] at hfull
    rw [h1, hnot, ← hIcc, hsym, ← Nat.choose_symm (by omega : k - 1 ≤ n - 1),
      show n - 1 - (k - 1) = n - k by omega]; omega

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]

private lemma choose_two_add_one_le_pow (n : ℕ) (hn : 1 ≤ n) : n.choose 2 + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have ih' := ih (Nat.pos_of_ne_zero hm0)
      rw [choose_two_succ m, pow_succ]
      have hm_lt : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self; omega

private lemma card_fishburnAvoidingPos2_perm21354 {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2 n [perm21354]).card = 2 ^ (n - 1) - n + 1 := by
  have hpart : fishburnAvoidingPos2 n [perm21354] =
      (Finset.Icc 2 n).biUnion fun k ↦ fishburn21354Prefix n k 1 := by
    ext ω; rw [Finset.mem_biUnion, mem_fishburnAvoidingPos2_of_lt (by omega)]
    simp only [Finset.mem_Icc, mem_fishburn21354Prefix]
    constructor
    · rintro ⟨hmem, h1⟩
      have h0_pos : 1 ≤ (ω ⟨0, by omega⟩).val := Nat.pos_of_ne_zero fun hz ↦ by
        have := congrArg Fin.val (ω.injective (Fin.ext (hz.trans (congrArg Fin.val h1).symm)))
        dsimp only at this; omega
      have h0_lt := (ω ⟨0, by omega⟩).isLt
      refine ⟨(ω ⟨0, by omega⟩).val + 1, ⟨by omega, by omega⟩, ⟨le_rfl, by omega, by omega⟩,
        hmem, by omega, fun j ↦ by fin_cases j; exact congrArg Fin.val h1⟩
    · rintro ⟨k, _, _, hmem, _, h1⟩; exact ⟨hmem, Fin.ext (h1 ⟨0, Nat.zero_lt_one⟩)⟩
  rw [hpart, Finset.card_biUnion]
  · rw [show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show (n - 1) + 1 = n by omega, card_fishburn21354Prefix_top (by omega)]
    have hmid : (∑ k ∈ Finset.Icc 2 (n - 1), (fishburn21354Prefix n k 1).card) =
        ∑ k ∈ Finset.Icc 2 (n - 1), ((n - 1).choose (k - 1) - 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩; exact card_fishburn21354Prefix_one hk2 hkn
    have hadd : (∑ k ∈ Finset.Icc 2 (n - 1), ((n - 1).choose (k - 1) - 1)) + (n - 2) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (n - 1).choose (k - 1) := by
      trans ∑ k ∈ Finset.Icc 2 (n - 1), ((n - 1).choose (k - 1) - 1 + 1)
      · rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
        congr 1
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have := Nat.choose_pos
            (by rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩; omega : k - 1 ≤ n - 1)
          omega
    have hshift : (∑ k ∈ Finset.Icc 2 (n - 1), (n - 1).choose (k - 1)) =
        ∑ j ∈ Finset.Icc 1 (n - 2), (n - 1).choose j :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by
          rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩; omega)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hpow := Nat.sum_range_choose (n - 1)
    have hdecomp : (∑ m ∈ Finset.range (n - 1 + 1), (n - 1).choose m) =
        1 + (∑ j ∈ Finset.Icc 1 (n - 2), (n - 1).choose j) + 1 := by
      have hIco : Finset.Ico 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 2)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Finset.sum_range_succ, Nat.choose_self, Finset.range_eq_Ico, hIco,
        Finset.sum_insert (by simp), Nat.choose_zero_right]
    rw [hdecomp] at hpow
    have hlt_pow : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
    have hle : n ≤ 2 ^ (n - 1) := by omega
    rw [hmid]; omega
  · intro a ha b hb hab
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ω ha' hb'
    rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩; rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
    have ha0 := ((mem_fishburn21354Prefix_of le_rfl (by omega) ha2 ω).mp ha').2.1
    have hb0 := ((mem_fishburn21354Prefix_of le_rfl (by omega) hb2 ω).mp hb').2.1; omega

/-- For `1 ≤ n`, `|F_n(321, 21354)| = 2 ^ n - n.choose 2 - 1`. -/
theorem thm_321_21354 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm21354]).card = 2 ^ n - n.choose 2 - 1 := by
  by_cases hn4 : n < 4
  · match n, hn, hn4 with | 1, _, _ => decide | 2, _, _ => decide | 3, _, _ => decide
  · have hge4 : 4 ≤ n := not_lt.mp hn4; clear hn hn4
    induction n, hge4 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hm1 : 1 ≤ m := by omega
      have h0 : ∀ σ ∈ [perm21354], (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0 := by decide
      rw [card_fishburnAvoiding_perm321_eq_add (by omega),
        card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero m [perm21354] h0,
        ih, card_fishburnAvoidingPos2_perm21354 (by omega), Nat.add_sub_cancel]
      have hle := choose_two_add_one_le_pow m hm1
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hch := choose_two_succ m
      have hm_le : m + 1 ≤ 2 ^ m := by have := Nat.lt_two_pow_self (n := m); omega
      omega

/-- Integer-valued formulation of `|F_n(321, 21354)| = 2 ^ n - n.choose 2 - 1` for `1 ≤ n`. -/
theorem thm_321_21354_int {n : ℕ} (hn : 1 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm21354]).card : ℤ) =
      (2 : ℤ) ^ n - (n.choose 2 : ℤ) - 1 := by
  rw [thm_321_21354 hn]; have hle := choose_two_add_one_le_pow n hn
  zify [show n.choose 2 ≤ 2 ^ n by omega, show 1 ≤ 2 ^ n - n.choose 2 by omega]

end NotTwoAndMainEnumeration

section NonVacuityWitnesses

/-- Concrete `Fin 4` and `Fin 5` evaluation witnesses for `F_n(321, 21354)` and its prefix
slices. -/
theorem size_five_21354_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, perm21354]).card = 9 ∧
      (fishburnAvoidingPos1 4 [perm21354]).card = 4 ∧
      (fishburnAvoidingPos2 4 [perm21354]).card = 5 ∧
      (fishburn21354Prefix 5 3 1).card = 5 ∧
      (fishburn21354Prefix 5 3 2).card = 2 ∧
      (fishburn21354NotPrefix 5 3 2).card = 3 ∧
      (fishburn21354Prefix 5 4 1).card = 3 := by
  decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
