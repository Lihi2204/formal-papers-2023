module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.SizeFive21354Prefix

/-!
# Case B Enumeration for `F_n^{<k 1 \bar{2}>}(321, 21354)`

Second module for Subsection 4.2 of Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), enumerating the subcase `π₃ = k + 1` of
`F_n^{<k 1 \bar{2}>}(321, 21354)` (`k₀ = k - 1`, `ω 2 = k₀ + 1`) via a bijection with pairs
`(m₀, T)` (`k₀ + 1 ≤ m₀ ≤ n - 1`, `|T| = k₀ - 2`).

## Main declarations

- `Papers.arxiv_2302_13767.card_notTwo_caseB_21354`:
  exact binomial-sum enumeration of `{ω ∈ F_n^{<(k₀+1) 1 \bar{2}>} | ω 2 = k₀ + 1}`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`), Subsection 4.2:
  subcase `(i)` (`π₃ = k + 1`) in the proof of Theorem  (lines 982–1000).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section CaseBEnumeration

private def caseBG {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) (v : Fin n) : Fin n :=
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  if hv0 : v.val = 0 then ⟨1, by omega⟩
  else if hv1 : v.val = 1 then ⟨m₀ - k₀ + 2, by omega⟩
  else if hv2 : v.val < k₀ then
    ⟨m₀ - k₀ + 3 + ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).val,
      by have := ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).isLt; omega⟩
  else if hvk : v.val = k₀ then ⟨0, by omega⟩
  else if hvm : v.val ≤ m₀ then ⟨v.val - k₀ + 1, by omega⟩
  else ⟨m₀ - k₀ + 3 + ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val,
    by have := ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).isLt; omega⟩

private lemma caseBG_zero {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) {v : Fin n}
    (hv : v.val = 0) : (caseBG hk₀ hm₁ hm₂ T hT v).val = 1 := by
  dsimp only [caseBG]; rw [dite_eq_left hv]

private lemma caseBG_one {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) {v : Fin n}
    (hv : v.val = 1) : (caseBG hk₀ hm₁ hm₂ T hT v).val = m₀ - k₀ + 2 := by
  dsimp only [caseBG]; rw [dite_eq_right (by omega), dite_eq_left hv]

private lemma caseBG_below {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) {v : Fin n}
    (hv2 : 2 ≤ v.val) (hvk : v.val < k₀) :
    (caseBG hk₀ hm₁ hm₂ T hT v).val =
      m₀ - k₀ + 3 + ((T.orderEmbOfFin hT) ⟨v.val - 2, by omega⟩).val := by
  dsimp only [caseBG]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hvk]

private lemma caseBG_head {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) {v : Fin n}
    (hv : v.val = k₀) : (caseBG hk₀ hm₁ hm₂ T hT v).val = 0 := by
  dsimp only [caseBG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hv]

private lemma caseBG_mid {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) {v : Fin n}
    (hkv : k₀ + 1 ≤ v.val) (hvm : v.val ≤ m₀) :
    (caseBG hk₀ hm₁ hm₂ T hT v).val = v.val - k₀ + 1 := by
  dsimp only [caseBG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hvm]

private lemma caseBG_above {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2)
    (hTc : Tᶜ.card = n - 1 - m₀) {v : Fin n} (hmv : m₀ < v.val) :
    (caseBG hk₀ hm₁ hm₂ T hT v).val =
      m₀ - k₀ + 3 + ((Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩).val := by
  dsimp only [caseBG]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma caseBG_lt_below {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2)
    {u v : Fin n} (huv : u < v) (hv : v.val < k₀) :
    caseBG hk₀ hm₁ hm₂ T hT u < caseBG hk₀ hm₁ hm₂ T hT v := by
  have huv' : u.val < v.val := huv; rw [Fin.lt_def]
  rcases (by omega : v.val = 1 ∨ 2 ≤ v.val) with hv1 | hv2
  · rw [caseBG_zero hk₀ hm₁ hm₂ T hT (by omega), caseBG_one hk₀ hm₁ hm₂ T hT hv1]; omega
  · rw [caseBG_below hk₀ hm₁ hm₂ T hT hv2 hv]
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ 2 ≤ u.val) with hu0 | hu1 | hu2
    · rw [caseBG_zero hk₀ hm₁ hm₂ T hT hu0]; omega
    · rw [caseBG_one hk₀ hm₁ hm₂ T hT hu1]; omega
    · rw [caseBG_below hk₀ hm₁ hm₂ T hT hu2 (by omega)]
      exact Nat.add_lt_add_left
        ((T.orderEmbOfFin hT).strictMono (Fin.lt_def.mpr (by dsimp only; omega))) _

private lemma caseBG_lt_above {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2)
    {u v : Fin n} (hu : k₀ ≤ u.val) (huv : u < v) :
    caseBG hk₀ hm₁ hm₂ T hT u < caseBG hk₀ hm₁ hm₂ T hT v := by
  have huv' : u.val < v.val := huv
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  rw [Fin.lt_def]
  rcases (by omega : u.val = k₀ ∨ (k₀ + 1 ≤ u.val ∧ u.val ≤ m₀) ∨ m₀ < u.val) with
    hu0 | ⟨hu1, hu2⟩ | hu3
  · rw [caseBG_head hk₀ hm₁ hm₂ T hT hu0]
    rcases (by omega : v.val ≤ m₀ ∨ m₀ < v.val) with hv1 | hv2
    · rw [caseBG_mid hk₀ hm₁ hm₂ T hT (by omega) hv1]; omega
    · rw [caseBG_above hk₀ hm₁ hm₂ T hT hTc hv2]; omega
  · rw [caseBG_mid hk₀ hm₁ hm₂ T hT hu1 hu2]
    rcases (by omega : v.val ≤ m₀ ∨ m₀ < v.val) with hv1 | hv2
    · rw [caseBG_mid hk₀ hm₁ hm₂ T hT (by omega) hv1]; omega
    · rw [caseBG_above hk₀ hm₁ hm₂ T hT hTc hv2]; omega
  · rw [caseBG_above hk₀ hm₁ hm₂ T hT hTc hu3, caseBG_above hk₀ hm₁ hm₂ T hT hTc (by omega)]
    exact Nat.add_lt_add_left
      ((Tᶜ.orderEmbOfFin hTc).strictMono (Fin.lt_def.mpr (by dsimp only; omega))) _

private lemma caseBG_inj {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) :
    Function.Injective (caseBG hk₀ hm₁ hm₂ T hT) := by
  have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have hne : ∀ u v : Fin n, u < v → caseBG hk₀ hm₁ hm₂ T hT u ≠ caseBG hk₀ hm₁ hm₂ T hT v :=
    fun u v huv heq ↦ by
      by_cases hv : v.val < k₀
      · exact (caseBG_lt_below hk₀ hm₁ hm₂ T hT huv hv).ne heq
      · by_cases hu : k₀ ≤ u.val
        · exact (caseBG_lt_above hk₀ hm₁ hm₂ T hT hu huv).ne heq
        · have heqv := congrArg Fin.val heq
          rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ 2 ≤ u.val) with hu0 | hu1 | hu2 <;>
            rcases (by omega : v.val = k₀ ∨ (k₀ + 1 ≤ v.val ∧ v.val ≤ m₀) ∨ m₀ < v.val) with
              hv0 | ⟨hv1, hv2⟩ | hv3
          · rw [caseBG_zero hk₀ hm₁ hm₂ T hT hu0, caseBG_head hk₀ hm₁ hm₂ T hT hv0] at heqv; omega
          · rw [caseBG_zero hk₀ hm₁ hm₂ T hT hu0, caseBG_mid hk₀ hm₁ hm₂ T hT hv1 hv2] at heqv
            omega
          · rw [caseBG_zero hk₀ hm₁ hm₂ T hT hu0, caseBG_above hk₀ hm₁ hm₂ T hT hTc hv3] at heqv
            omega
          · rw [caseBG_one hk₀ hm₁ hm₂ T hT hu1, caseBG_head hk₀ hm₁ hm₂ T hT hv0] at heqv; omega
          · rw [caseBG_one hk₀ hm₁ hm₂ T hT hu1, caseBG_mid hk₀ hm₁ hm₂ T hT hv1 hv2] at heqv
            omega
          · rw [caseBG_one hk₀ hm₁ hm₂ T hT hu1, caseBG_above hk₀ hm₁ hm₂ T hT hTc hv3] at heqv
            omega
          · rw [caseBG_below hk₀ hm₁ hm₂ T hT hu2 (by omega),
              caseBG_head hk₀ hm₁ hm₂ T hT hv0] at heqv; omega
          · rw [caseBG_below hk₀ hm₁ hm₂ T hT hu2 (by omega),
              caseBG_mid hk₀ hm₁ hm₂ T hT hv1 hv2] at heqv; omega
          · rw [caseBG_below hk₀ hm₁ hm₂ T hT hu2 (by omega),
              caseBG_above hk₀ hm₁ hm₂ T hT hTc hv3] at heqv
            have hmemT := T.orderEmbOfFin_mem hT ⟨u.val - 2, by omega⟩
            have hmemC := Tᶜ.orderEmbOfFin_mem hTc ⟨v.val - (m₀ + 1), by omega⟩
            rw [show (T.orderEmbOfFin hT) ⟨u.val - 2, by omega⟩ =
                (Tᶜ.orderEmbOfFin hTc) ⟨v.val - (m₀ + 1), by omega⟩ from
              Fin.ext (by omega)] at hmemT
            exact (Finset.mem_compl.mp hmemC) hmemT
  intro u v heq; rcases lt_trichotomy u v with h | rfl | h
  · exact absurd heq (hne u v h)
  · rfl
  · exact absurd heq.symm (hne v u h)

private noncomputable def caseBPerm {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) :
    Perm (Fin n) :=
  (Equiv.ofBijective (caseBG hk₀ hm₁ hm₂ T hT)
    (Finite.injective_iff_bijective.mp (caseBG_inj hk₀ hm₁ hm₂ T hT))).symm

private lemma caseBPerm_symm_val {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2)
    (v : Fin n) : (caseBPerm hk₀ hm₁ hm₂ T hT).symm v = caseBG hk₀ hm₁ hm₂ T hT v := rfl

private lemma caseBPerm_apply_caseBG {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀)
    (hm₂ : m₀ ≤ n - 1) (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2)
    (v : Fin n) : caseBPerm hk₀ hm₁ hm₂ T hT (caseBG hk₀ hm₁ hm₂ T hT v) = v :=
  (Equiv.ofBijective (caseBG hk₀ hm₁ hm₂ T hT) _).symm_apply_apply v

private lemma caseBPerm_mem {n k₀ m₀ : ℕ} (hk₀ : 2 ≤ k₀) (hm₁ : k₀ + 1 ≤ m₀) (hm₂ : m₀ ≤ n - 1)
    (T : Finset (Fin ((k₀ - 2) + (n - 1 - m₀)))) (hT : T.card = k₀ - 2) :
    let ω := caseBPerm hk₀ hm₁ hm₂ T hT
    ω ∈ fishburn21354NotPrefix n (k₀ + 1) 2 ∧ (ω ⟨2, by omega⟩).val = k₀ + 1 := by
  intro ω
  have hω0 : ω ⟨0, by omega⟩ = ⟨k₀, by omega⟩ :=
    (Fin.ext (caseBG_head hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseBG hk₀ hm₁ hm₂ T hT ⟨k₀, by omega⟩ = ⟨0, by omega⟩) ▸
      caseBPerm_apply_caseBG hk₀ hm₁ hm₂ T hT _
  have hω1 : ω ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
    (Fin.ext (caseBG_zero hk₀ hm₁ hm₂ T hT (by dsimp only)) :
      caseBG hk₀ hm₁ hm₂ T hT ⟨0, by omega⟩ = ⟨1, by omega⟩) ▸
      caseBPerm_apply_caseBG hk₀ hm₁ hm₂ T hT _
  have hω2 : ω ⟨2, by omega⟩ = ⟨k₀ + 1, by omega⟩ :=
    (Fin.ext (by rw [caseBG_mid hk₀ hm₁ hm₂ T hT le_rfl hm₁]; dsimp only; omega) :
      caseBG hk₀ hm₁ hm₂ T hT ⟨k₀ + 1, by omega⟩ = ⟨2, by omega⟩) ▸
      caseBPerm_apply_caseBG hk₀ hm₁ hm₂ T hT _
  have hinv_split : ∀ a b : Fin n, a < b → ω b < ω a → (ω b).val < k₀ ∧ k₀ ≤ (ω a).val :=
    fun a b hab hba ↦ by
      have hga : caseBG hk₀ hm₁ hm₂ T hT (ω a) < caseBG hk₀ hm₁ hm₂ T hT (ω b) := by
        change ω.symm (ω a) < ω.symm (ω b)
        rw [ω.symm_apply_apply, ω.symm_apply_apply]; exact hab
      refine ⟨?_, ?_⟩
      · by_contra hge; exact hga.asymm (caseBG_lt_above hk₀ hm₁ hm₂ T hT (not_lt.mp hge) hba)
      · by_contra hlt; exact hga.asymm (caseBG_lt_below hk₀ hm₁ hm₂ T hT hba (not_le.mp hlt))
  have hfb : ω.IsFishburn := by
    rw [isFishburn_iff_forall]; intro i k j hik hkj hji hikv _
    have hsp := hinv_split i j ((Fin.lt_def.mpr (by omega)).trans hkj) hji
    have hi0 : i = ⟨0, by omega⟩ := ω.injective (hω0 ▸ Fin.ext (by omega : (ω i).val = k₀))
    have hk1 : k = ⟨1, by omega⟩ := Fin.ext (by rw [hi0] at hik; exact hik)
    have hlt' : (ω i).val < (ω k).val := hikv
    rw [hi0, hk1, hω0, hω1] at hlt'; dsimp only at hlt'; omega
  have h321 : ω.AvoidsPattern PatternPerm.perm321 := (avoidsPattern_perm321_iff ω).mpr
    fun a b c hab hbc ⟨hcb, hba⟩ ↦ by
      have h1 := (hinv_split a b hab hba).1; have h2 := (hinv_split b c hbc hcb).2; omega
  have h21354 : ω.AvoidsPattern perm21354 := (avoidsPattern_perm21354_iff ω).mpr
    fun a b c d e hab hbc hcd hde ⟨hba, hac, hce, hed⟩ ↦ by
      have h1 := (hinv_split a b hab hba).2; have h2 := (hinv_split d e hde hed).1
      have : (ω a).val < (ω c).val := hac; have : (ω c).val < (ω e).val := hce; omega
  refine ⟨?_, by rw [hω2]⟩
  rw [mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega),
    mem_fishburn21354Prefix_of le_rfl (by omega) (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨⟨hfb, h321, h21354⟩, congrArg Fin.val hω0, fun j ↦ ?_⟩, ?_⟩
  · fin_cases j; exact congrArg Fin.val hω1
  · rw [hω2]; dsimp only; omega

/-- Enumeration of the `ω 2 = k₀ + 1` subcase of `F_n^{<(k₀+1) 1 \bar{2}>}(321, 21354)`. -/
theorem card_notTwo_caseB_21354 {n k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2) :
    ((fishburn21354NotPrefix n (k₀ + 1) 2).filter fun ω ↦ (ω ⟨2, by omega⟩).val = k₀ + 1).card =
      ∑ m₀ ∈ Finset.Icc (k₀ + 1) (n - 1), (n - 1 - m₀ + (k₀ - 2)).choose (k₀ - 2) := by
  let Sb := (fishburn21354NotPrefix n (k₀ + 1) 2).filter fun ω ↦ (ω ⟨2, by omega⟩).val = k₀ + 1
  let I := Finset.Icc (k₀ + 1) (n - 1)
  let M_fn := fun m₀ : ℕ ↦ (k₀ - 2) + (n - 1 - m₀)
  let S_dom := I.sigma fun m₀ ↦ (Finset.univ : Finset (Fin (M_fn m₀))).powersetCard (k₀ - 2)
  have hcard : S_dom.card = Sb.card := by
    refine Finset.card_bij
      (fun a ha ↦ caseBPerm hk₀
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).1
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).2 a.2
        (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp ha).2).2)
      (fun a ha ↦ Finset.mem_filter.mpr (caseBPerm_mem hk₀ _ _ _ _))
      (fun ⟨m₁, T₁⟩ h₁ ⟨m₂, T₂⟩ h₂ heq ↦ ?_) (fun ω hω_mem ↦ ?_)
    · have hm₁ := Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).1
      have hm₂ := Finset.mem_Icc.mp (Finset.mem_sigma.mp h₂).1
      have hT₁ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₁).2).2
      have hT₂ := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₂).2).2
      dsimp only [Sigma.fst, Sigma.snd] at hm₁ hm₂ hT₁ hT₂ heq
      have hp := congrArg (fun σ : Perm (Fin n) ↦ (σ.symm ⟨1, by omega⟩).val) heq
      rw [caseBPerm_symm_val, caseBPerm_symm_val,
        caseBG_one hk₀ hm₁.1 hm₁.2 T₁ hT₁ rfl, caseBG_one hk₀ hm₂.1 hm₂.2 T₂ hT₂ rfl] at hp
      have hm_eq : m₁ = m₂ := by omega
      subst hm_eq; dsimp only [M_fn] at T₁ T₂
      have hEmb : T₁.orderEmbOfFin hT₁ = T₂.orderEmbOfFin hT₂ := by
        ext i; have hi := i.isLt
        have hv := congrArg (fun σ : Perm (Fin n) ↦ (σ.symm ⟨i.val + 2, by omega⟩).val) heq
        have hidx : (⟨(⟨i.val + 2, by omega⟩ : Fin n).val - 2,
            by dsimp only; omega⟩ : Fin (k₀ - 2)) = i :=
          Fin.ext (by dsimp only; omega)
        have h1' := caseBG_below hk₀ hm₁.1 hm₁.2 T₁ hT₁
          (v := ⟨i.val + 2, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        have h2' := caseBG_below hk₀ hm₂.1 hm₂.2 T₂ hT₂
          (v := ⟨i.val + 2, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
        simp only [hidx] at h1' h2'
        have hve := h1'.symm.trans (hv.trans h2')
        omega
      have hTeq : T₁ = T₂ := by
        rw [← Finset.image_orderEmbOfFin_univ T₁ hT₁,
          ← Finset.image_orderEmbOfFin_univ T₂ hT₂, hEmb]
      exact Sigma.ext rfl (heq_of_eq hTeq)
    · rcases Finset.mem_filter.mp hω_mem with ⟨hω, h2⟩
      rcases (mem_fishburn21354NotPrefix_of le_rfl (by omega) (by omega) ω).mp hω with ⟨hp, _⟩
      rcases (mem_fishburn21354Prefix_of le_rfl (by omega) (by omega) ω).mp hp with ⟨hmem, h0, h1⟩
      rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, h21354⟩
      have h0' : (ω ⟨0, by omega⟩).val = k₀ := by omega
      have h1' : (ω ⟨1, by omega⟩).val = 0 := h1 ⟨0, Nat.zero_lt_one⟩
      let p₁ := ω.symm ⟨1, by omega⟩
      have hp₁ : (ω p₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hp₁_3 := notTwo_p1_ge_three_21354 hk₀ hk₂ hω
      have hinc := (notTwo_mid_ge_and_inc_21354 hk₀ hk₂ hω).2
      have hconsec : ∀ t : ℕ, (ht2 : 2 ≤ t) → (htp : t < p₁.val) →
          (ω ⟨t, by have := p₁.isLt; omega⟩).val = k₀ + t - 1 := fun t ↦ by
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro ht2 htp; by_cases hte2 : t = 2
          · subst hte2; exact h2
          · have hih := ih (t - 1) (by omega) (by omega) (by omega)
            have hlt : (ω ⟨t - 1, by have := p₁.isLt; omega⟩).val <
                (ω ⟨t, by have := p₁.isLt; omega⟩).val :=
              hinc ⟨t - 1, by have := p₁.isLt; omega⟩ ⟨t, by have := p₁.isLt; omega⟩
                (by dsimp only; omega) (Fin.lt_def.mpr (by dsimp only; omega)) htp
            by_contra hne
            let y := ω.symm ⟨(ω ⟨t, by have := p₁.isLt; omega⟩).val - 1,
              by have := (ω ⟨t, by have := p₁.isLt; omega⟩).isLt; omega⟩
            have hyv : (ω y).val = (ω ⟨t, by have := p₁.isLt; omega⟩).val - 1 :=
              congrArg Fin.val (ω.apply_symm_apply _)
            have hyp : p₁.val < y.val := by
              by_contra hle; have hy_le : y.val ≤ p₁.val := not_lt.mp hle
              have hy0 := symm_val_ne_of_apply_eq_21354 h0'
                (show (⟨(ω ⟨t, by have := p₁.isLt; omega⟩).val - 1, by omega⟩ : Fin n).val ≠ k₀ by
                  dsimp only; omega)
              have hy1 := symm_val_ne_of_apply_eq_21354 h1'
                (show (⟨(ω ⟨t, by have := p₁.isLt; omega⟩).val - 1, by omega⟩ : Fin n).val ≠ 0 by
                  dsimp only; omega)
              have hyp1 := symm_val_ne_of_apply_eq_21354 hp₁
                (show (⟨(ω ⟨t, by have := p₁.isLt; omega⟩).val - 1, by omega⟩ : Fin n).val ≠ 1 by
                  dsimp only; omega)
              dsimp only [y] at hy0 hy1 hyp1
              by_cases hyt : y.val < t
              · have := ih y.val hyt (by omega) (by omega)
                rw [show (⟨y.val, by have := p₁.isLt; omega⟩ : Fin n) = y from Fin.ext rfl] at this
                omega
              · by_cases hyet : y.val = t
                · rw [show y = ⟨t, by have := p₁.isLt; omega⟩ from Fin.ext hyet] at hyv; omega
                · have hlt2 : (ω ⟨t, by have := p₁.isLt; omega⟩).val < (ω y).val :=
                    hinc ⟨t, by have := p₁.isLt; omega⟩ y (by dsimp only; omega)
                      (Fin.lt_def.mpr (by dsimp only; omega)) (by omega)
                  omega
            exact (avoidsPattern_perm21354_iff ω).mp h21354 ⟨0, by omega⟩ ⟨1, by omega⟩
              ⟨2, by omega⟩ ⟨t, by have := p₁.isLt; omega⟩ y (Fin.lt_def.mpr Nat.zero_lt_one)
              (Fin.lt_def.mpr Nat.one_lt_two) (Fin.lt_def.mpr (by dsimp only; omega))
              (Fin.lt_def.mpr (lt_trans (by dsimp only; exact htp) hyp))
              ⟨Fin.lt_def.mpr (by rw [h1', h0']; omega), Fin.lt_def.mpr (by rw [h0', h2]; omega),
               Fin.lt_def.mpr (by rw [h2, hyv]; omega), Fin.lt_def.mpr (by rw [hyv]; omega)⟩
      let m₀ := k₀ + (p₁.val - 2)
      have hm₀_lt := (ω ⟨p₁.val - 1, by have := p₁.isLt; omega⟩).isLt
      have hlast := hconsec (p₁.val - 1) (by omega) (by omega)
      have hm₁ : k₀ + 1 ≤ m₀ := by omega
      have hm₂ : m₀ ≤ n - 1 := by omega
      have hp₁_m₀ : p₁.val = m₀ - k₀ + 2 := by omega
      have hC_inc : ∀ a b : Fin n, a < b → m₀ < (ω a).val → m₀ < (ω b).val → ω a < ω b :=
        fun _ _ hab ha hb ↦
          notTwo_C_inc_21354 (by omega) hk₀ h21354 h0' h1' (by omega) (by omega) hab ha hb
      have hsm_lt := strictMono_below_head_21354 (by omega : k₀ < n) h321 h0'
      have hsym_gt : ∀ v : Fin n, (2 ≤ v.val ∧ v.val < k₀) ∨ m₀ < v.val →
          p₁.val + 1 ≤ (ω.symm v).val := fun v hv ↦ by
        by_contra hlt; let y := ω.symm v
        have hyv : (ω y).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
        have hy0 := symm_val_ne_of_apply_eq_21354 h0' (y := v)
          (by rcases hv with ⟨_, _⟩ | _ <;> omega)
        have hy1 := symm_val_ne_of_apply_eq_21354 h1' (y := v)
          (by rcases hv with ⟨_, _⟩ | _ <;> omega)
        have hyp := symm_val_ne_of_apply_eq_21354 hp₁ (y := v)
          (by rcases hv with ⟨_, _⟩ | _ <;> omega)
        dsimp only [y] at hy0 hy1 hyp
        have hcy := hconsec y.val (by omega) (by omega)
        rw [show (⟨y.val, by have := p₁.isLt; omega⟩ : Fin n) = y from Fin.ext rfl] at hcy
        rcases hv with ⟨_, _⟩ | _ <;> omega
      have hsym_A : ∀ i : Fin (k₀ - 2),
          p₁.val + 1 ≤ (ω.symm ⟨i.val + 2, by have := i.isLt; omega⟩).val := fun i ↦
        hsym_gt ⟨i.val + 2, by have := i.isLt; omega⟩
          (Or.inl ⟨by dsimp only; omega, by dsimp only; have := i.isLt; omega⟩)
      have hsym_C : ∀ w : Fin (n - 1 - m₀),
          p₁.val + 1 ≤ (ω.symm ⟨m₀ + 1 + w.val, by have := w.isLt; omega⟩).val :=
        fun w ↦ hsym_gt ⟨m₀ + 1 + w.val, by have := w.isLt; omega⟩ (Or.inr (by dsimp only; omega))
      let M := (k₀ - 2) + (n - 1 - m₀)
      let fB : Fin (k₀ - 2) → Fin M := fun i ↦
        ⟨(ω.symm ⟨i.val + 2, by have := i.isLt; omega⟩).val - (p₁.val + 1),
          by have := hsym_A i; have := (ω.symm ⟨i.val + 2, by have := i.isLt; omega⟩).isLt; omega⟩
      have hfB_mono : StrictMono fB := fun a b hab ↦ Fin.lt_def.mpr <| by
        have ha1 := hsym_A a; have hb1 := hsym_A b; have ha_lt := a.isLt; have hb_lt := b.isLt
        have hsm := hsm_lt (show (⟨a.val + 2, by omega⟩ : Fin k₀) < ⟨b.val + 2, by omega⟩ from
          Fin.lt_def.mpr (by dsimp only; omega))
        dsimp only [fB] at *; omega
      let gB : Fin (n - 1 - m₀) → Fin M := fun w ↦
        ⟨(ω.symm ⟨m₀ + 1 + w.val, by have := w.isLt; omega⟩).val - (p₁.val + 1),
          by have := hsym_C w
             have := (ω.symm ⟨m₀ + 1 + w.val, by have := w.isLt; omega⟩).isLt; omega⟩
      have hgB_mono : StrictMono gB := fun a b hab ↦ Fin.lt_def.mpr <| by
        have ha1 := hsym_C a; have hb1 := hsym_C b
        have hlt : ω.symm ⟨m₀ + 1 + a.val, by have := a.isLt; omega⟩ <
            ω.symm ⟨m₀ + 1 + b.val, by have := b.isLt; omega⟩ := by
          by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hba
          · have := congrArg Fin.val (ω.symm.injective heq); dsimp only at this; omega
          · have hc := hC_inc _ _ hba (by rw [ω.apply_symm_apply]; dsimp only; omega)
              (by rw [ω.apply_symm_apply]; dsimp only; omega)
            rw [ω.apply_symm_apply, ω.apply_symm_apply, Fin.lt_def] at hc
            dsimp only at hc; exact hab.not_ge (by omega)
        have hlt' : (ω.symm ⟨m₀ + 1 + a.val, _⟩).val < (ω.symm ⟨m₀ + 1 + b.val, _⟩).val := hlt
        dsimp only [gB]; omega
      let T : Finset (Fin M) := Finset.univ.image fB
      have hT : T.card = k₀ - 2 := by
        rw [Finset.card_image_of_injective _ hfB_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hTc : Tᶜ.card = n - 1 - m₀ := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
      have hT_emb : ∀ i : Fin (k₀ - 2), (T.orderEmbOfFin hT) i = fB i :=
        fun i ↦ orderEmbOfFin_image_eq_21354 hfB_mono hT i
      have hC_emb : ∀ w : Fin (n - 1 - m₀), (Tᶜ.orderEmbOfFin hTc) w = gB w :=
        fun w ↦ orderEmbOfFin_compl_image_eq_21354 (f := fB) hgB_mono (fun i w' hiw ↦ by
          have ha1 := hsym_A i; have hb1 := hsym_C w'; have hi_lt := i.isLt; have hw_lt := w'.isLt
          have hv := congrArg Fin.val hiw; dsimp only [fB, gB] at hv
          have hseq := congrArg Fin.val (ω.symm.injective
            (Fin.ext (by omega :
              (ω.symm ⟨i.val + 2, by omega⟩).val = (ω.symm ⟨m₀ + 1 + w'.val, by omega⟩).val)))
          dsimp only at hseq; omega) hTc w
      refine ⟨⟨m₀, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁, hm₂⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩, Equiv.symm_bijective.injective ?_⟩
      ext v; rw [caseBPerm_symm_val]
      rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ (2 ≤ v.val ∧ v.val < k₀) ∨
          v.val = k₀ ∨ (k₀ + 1 ≤ v.val ∧ v.val ≤ m₀) ∨ m₀ < v.val) with
        hv0 | hv1 | ⟨hv2a, hv2b⟩ | hv3 | ⟨hv4a, hv4b⟩ | hv5
      · rw [caseBG_zero hk₀ hm₁ hm₂ T hT hv0, show v = ⟨0, by omega⟩ from Fin.ext hv0,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext h1'.symm)]
      · rw [caseBG_one hk₀ hm₁ hm₂ T hT hv1, show v = ⟨1, by omega⟩ from Fin.ext hv1]
        exact hp₁_m₀.symm
      · rw [caseBG_below hk₀ hm₁ hm₂ T hT hv2a hv2b]
        have h1 := congrArg Fin.val (hT_emb ⟨v.val - 2, by omega⟩)
        have hge := hsym_A ⟨v.val - 2, by omega⟩; dsimp only [fB] at h1
        rw [show (⟨v.val - 2 + 2, by omega⟩ : Fin n) = v from
          Fin.ext (by dsimp only; omega)] at h1 hge
        omega
      · rw [caseBG_head hk₀ hm₁ hm₂ T hT hv3, show v = ⟨k₀, by omega⟩ from Fin.ext hv3,
          (Equiv.symm_apply_eq ω).mpr (Fin.ext h0'.symm)]
      · rw [caseBG_mid hk₀ hm₁ hm₂ T hT hv4a hv4b]
        have hcy := hconsec (v.val - k₀ + 1) (by omega) (by omega)
        have heq : ω ⟨v.val - k₀ + 1, by omega⟩ = v := Fin.ext (by omega)
        have hs := congrArg Fin.val ((Equiv.symm_apply_eq ω).mpr heq.symm)
        dsimp only at hs; exact hs.symm
      · rw [caseBG_above hk₀ hm₁ hm₂ T hT hTc hv5]
        have h1 := congrArg Fin.val (hC_emb ⟨v.val - (m₀ + 1), by omega⟩)
        have hge := hsym_C ⟨v.val - (m₀ + 1), by omega⟩; dsimp only [gB] at h1
        rw [show (⟨m₀ + 1 + (v.val - (m₀ + 1)), by omega⟩ : Fin n) = v from
          Fin.ext (by dsimp only; omega)] at h1 hge
        omega
  rw [← hcard, sum_sigma_powersetCard_21354 I M_fn (k₀ - 2)]
  exact Finset.sum_congr rfl fun m₀ _ ↦ by dsimp only [M_fn]; rw [Nat.add_comm]

end CaseBEnumeration

end Papers.arxiv_2302_13767
