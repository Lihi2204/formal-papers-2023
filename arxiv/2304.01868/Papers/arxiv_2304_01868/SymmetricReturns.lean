module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v4, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.Defs

/-!
# Combinatorial Invariants and Minimal Symmetric Returns Under Rauzy–Veech Induction

Formalizes the combinatorial structure of minimal symmetric returns along Rauzy–Veech orbits of
symmetric interval exchange transformations, used to prove the center-position renormalization
lemma in Przemysław Berk and Frank Trujillo, *"On the ergodicity of infinite antisymmetric
extensions of symmetric IETs"* (`arXiv:2304.01868v4`, *J. Eur. Math. Soc.*, 2025), under standard
Lean axioms:

1. **Deletion invariants and first bottom-return rigidity**:
   Starting from a symmetric permutation pair `π` (`2 ≤ Fintype.card 𝒜`), after a Type-0 Rauzy
   step the label `botRightLabel π` stays at top position `0`, and by strong induction on alphabet
   size `d = Fintype.card 𝒜` the first step along any Rauzy path where `botRightLabel π` reaches
   bottom position `d - 1` lands at `π` itself.
2. **Minimal symmetric returns (`exists_first_symmetric_return_of_typeZero`,
   `exists_first_symmetric_return_of_typeOne`)**:
   Along any infinitely Rauzy–Veech inducible orbit starting at symmetric `π` whose total domain
   length tends to `0`, the first positive step `n₁ ≥ 1` with
   `IsSymmetricPermPair (rauzyVeechPermIter n₁ π ℓ)` returns to `π` itself and has total domain
   length equal to `ℓ (topRightLabel π)` (in the Type-0 case
   `ℓ (botRightLabel π) < ℓ (topRightLabel π)`) or `ℓ (botRightLabel π)` (in the Type-1 case
   `ℓ (topRightLabel π) < ℓ (botRightLabel π)`).

## Main declarations

- `Papers.arxiv_2304_01868.coe_top_botRightLabel_iter`: invariance of
  `(p.top (botRightLabel π) : ℕ) = 0` along Rauzy–Veech iterates starting from a symmetric
  permutation pair.
- `Papers.arxiv_2304_01868.rauzyVeechIter_swap`,
  `Papers.arxiv_2304_01868.isInfinitelyRauzyInducible_swap`: `PermPair.swap` duality for
  Rauzy–Veech iterates and infinite inducibility.
- `Papers.arxiv_2304_01868.exists_first_symmetric_return_of_typeZero`: first symmetric return
  in the Type-0 case.
- `Papers.arxiv_2304_01868.exists_first_symmetric_return_of_typeOne`: first symmetric return
  in the Type-1 case.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v4`), Section 6
  (`\label{sc:centers}`, combinatorial prerequisite for Lemma 6.1
  `\label{lem: positions_of_centers}`).

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv_2304_01868/README.md`).
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Combinatorial Invariants and Minimal Symmetric Returns -/

section MinimalSymmetricReturn

private lemma coe_rvCycle_apply {m : ℕ} (k i : Fin m) :
    (rvCycle k i : ℕ) =
      if (i : ℕ) ≤ (k : ℕ) then (i : ℕ)
      else if (i : ℕ) + 1 < m then (i : ℕ) + 1
      else if (k : ℕ) + 1 < m then (k : ℕ) + 1
      else (i : ℕ) := by
  rw [rvCycle_def]
  split_ifs <;> rfl

private lemma coe_top_eq_zero_fvStepPerm {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {p : PermPair 𝒜} {α : 𝒜} (hα : (p.top α : ℕ) = 0) (t : Bool) :
    ((fvStepPerm t p).top α : ℕ) = 0 := by
  cases t
  · rw [fvStepPerm_false, rvZeroPerm_top]
    exact hα
  · rw [fvStepPerm_true, PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot,
      coe_rvCycle_of_le (by omega)]
    exact hα

private lemma coe_bot_eq_zero_fvStepPerm {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {p : PermPair 𝒜} {α : 𝒜} (hα : (p.bot α : ℕ) = 0) (t : Bool) :
    ((fvStepPerm t p).bot α : ℕ) = 0 := by
  have hswap : (p.swap.top α : ℕ) = 0 := hα
  have h := coe_top_eq_zero_fvStepPerm hswap (!t)
  rwa [fvStepPerm_swap, PermPair.swap_top] at h

private lemma coe_top_eq_zero_fvPathPerm {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {p : PermPair 𝒜} {α : 𝒜} (hα : (p.top α : ℕ) = 0) (w : List Bool) :
    ((fvPathPerm w p).top α : ℕ) = 0 := by
  induction w generalizing p with
  | nil => simpa using hα
  | cons t w ih =>
    rw [fvPathPerm_cons]
    exact ih (coe_top_eq_zero_fvStepPerm hα t)

private lemma coe_bot_eq_zero_fvPathPerm {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {p : PermPair 𝒜} {α : 𝒜} (hα : (p.bot α : ℕ) = 0) (w : List Bool) :
    ((fvPathPerm w p).bot α : ℕ) = 0 := by
  induction w generalizing p with
  | nil => simpa using hα
  | cons t w ih =>
    rw [fvPathPerm_cons]
    exact ih (coe_bot_eq_zero_fvStepPerm hα t)

/-- Along any Rauzy–Veech orbit starting from a symmetric permutation pair `π`, the label
`botRightLabel π` remains fixed at top position `0`. -/
theorem coe_top_botRightLabel_iter {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (ℓ : 𝒜 → ℝ) (n : ℕ) :
    ((rauzyVeechPermIter n π ℓ).top (botRightLabel π) : ℕ) = 0 := by
  induction n with
  | zero => exact hπ.coe_top_botRightLabel
  | succ k ih =>
    rw [rauzyVeechPermIter_succ, rauzyVeechStep_def]
    dsimp only
    split_ifs
    · exact coe_top_eq_zero_fvStepPerm ih false
    · exact coe_top_eq_zero_fvStepPerm ih true

private lemma card_sub_eq {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] (α₀ : 𝒜) :
    Fintype.card {β : 𝒜 // β ≠ α₀} = Fintype.card 𝒜 - 1 := by
  simp [ne_eq]

private noncomputable def delTopZeroPerm {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) (p : PermPair 𝒜) (α₀ : 𝒜) (hα₀ : (p.top α₀ : ℕ) = 0) :
    PermPair {β : 𝒜 // β ≠ α₀} :=
  have hcard : Fintype.card {β : 𝒜 // β ≠ α₀} = Fintype.card 𝒜 - 1 := card_sub_eq α₀
  { top :=
      { toFun := fun β ↦
          ⟨(p.top β.1 : ℕ) - 1, by
            have hlt := (p.top β.1).isLt
            have hne : (p.top β.1 : ℕ) ≠ 0 := fun h0 ↦
              β.2 (p.top.injective (Fin.ext (h0.trans hα₀.symm)))
            omega⟩
        invFun := fun j ↦
          ⟨p.top.symm ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩, fun heq ↦ by
            have hval : (p.top (p.top.symm ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩) : ℕ) =
                (j : ℕ) + 1 := by simp
            rw [heq, hα₀] at hval
            omega⟩
        left_inv := fun β ↦ by
          ext
          have hne : (p.top β.1 : ℕ) ≠ 0 := fun h0 ↦
            β.2 (p.top.injective (Fin.ext (h0.trans hα₀.symm)))
          have hsub : (p.top β.1 : ℕ) - 1 + 1 = (p.top β.1 : ℕ) := by omega
          simp [hsub]
        right_inv := fun j ↦ by ext; simp }
    bot :=
      { toFun := fun β ↦
          ⟨if (p.bot β.1 : ℕ) < (p.bot α₀ : ℕ) then (p.bot β.1 : ℕ) else (p.bot β.1 : ℕ) - 1, by
            have hlt := (p.bot β.1).isLt
            have hlt0 := (p.bot α₀).isLt
            have hne : (p.bot β.1 : ℕ) ≠ (p.bot α₀ : ℕ) := fun h ↦
              β.2 (p.bot.injective (Fin.ext h))
            split_ifs <;> omega⟩
        invFun := fun j ↦
          ⟨p.bot.symm ⟨if (j : ℕ) < (p.bot α₀ : ℕ) then (j : ℕ) else (j : ℕ) + 1, by
            have := j.isLt; have := (p.bot α₀).isLt; split_ifs <;> omega⟩, fun heq ↦ by
            have hval : (p.bot (p.bot.symm
                ⟨if (j : ℕ) < (p.bot α₀ : ℕ) then (j : ℕ) else (j : ℕ) + 1, by
                  have := j.isLt; have := (p.bot α₀).isLt; split_ifs <;> omega⟩) : ℕ) =
                if (j : ℕ) < (p.bot α₀ : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by simp
            rw [heq] at hval
            split_ifs at hval <;> omega⟩
        left_inv := fun β ↦ by
          ext
          have hne : (p.bot β.1 : ℕ) ≠ (p.bot α₀ : ℕ) := fun h ↦
            β.2 (p.bot.injective (Fin.ext h))
          by_cases hlt : (p.bot β.1 : ℕ) < (p.bot α₀ : ℕ)
          · simp [hlt]
          · have hnlt : ¬ (p.bot β.1 : ℕ) - 1 < (p.bot α₀ : ℕ) := by omega
            have hsub : (p.bot β.1 : ℕ) - 1 + 1 = (p.bot β.1 : ℕ) := by omega
            simp [hlt, hnlt, hsub]
        right_inv := fun j ↦ by
          ext
          by_cases hlt : (j : ℕ) < (p.bot α₀ : ℕ)
          · simp [hlt]
          · have hnlt : ¬ (j : ℕ) + 1 < (p.bot α₀ : ℕ) := by omega
            simp [hlt, hnlt] } }

private lemma coe_delTopZeroPerm_top {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) (p : PermPair 𝒜) (α₀ : 𝒜) (hα₀ : (p.top α₀ : ℕ) = 0)
    (β : {γ : 𝒜 // γ ≠ α₀}) :
    ((delTopZeroPerm hd p α₀ hα₀).top β : ℕ) = (p.top β.1 : ℕ) - 1 :=
  rfl

private lemma coe_delTopZeroPerm_bot {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) (p : PermPair 𝒜) (α₀ : 𝒜) (hα₀ : (p.top α₀ : ℕ) = 0)
    (β : {γ : 𝒜 // γ ≠ α₀}) :
    ((delTopZeroPerm hd p α₀ hα₀).bot β : ℕ) =
      if (p.bot β.1 : ℕ) < (p.bot α₀ : ℕ) then (p.bot β.1 : ℕ) else (p.bot β.1 : ℕ) - 1 :=
  rfl

private lemma eq_of_delTopZeroPerm_eq {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) {p₁ p₂ : PermPair 𝒜} {α₀ : 𝒜}
    (ht₁ : (p₁.top α₀ : ℕ) = 0) (ht₂ : (p₂.top α₀ : ℕ) = 0)
    (hb : p₁.bot α₀ = p₂.bot α₀)
    (hdel : delTopZeroPerm hd p₁ α₀ ht₁ = delTopZeroPerm hd p₂ α₀ ht₂) :
    p₁ = p₂ := by
  ext β
  · by_cases hβ : β = α₀
    · subst hβ; omega
    · have hne₁ : (p₁.top β : ℕ) ≠ 0 := fun h ↦
        hβ (p₁.top.injective (Fin.ext (h.trans ht₁.symm)))
      have hne₂ : (p₂.top β : ℕ) ≠ 0 := fun h ↦
        hβ (p₂.top.injective (Fin.ext (h.trans ht₂.symm)))
      have h := congrArg (fun q : PermPair {γ : 𝒜 // γ ≠ α₀} ↦ (q.top ⟨β, hβ⟩ : ℕ)) hdel
      simp only [coe_delTopZeroPerm_top] at h
      omega
  · by_cases hβ : β = α₀
    · subst hβ; exact congrArg Fin.val hb
    · have hne₁ : (p₁.bot β : ℕ) ≠ (p₁.bot α₀ : ℕ) := fun h ↦
        hβ (p₁.bot.injective (Fin.ext h))
      have hne₂ : (p₂.bot β : ℕ) ≠ (p₂.bot α₀ : ℕ) := fun h ↦
        hβ (p₂.bot.injective (Fin.ext h))
      have hb_val : (p₁.bot α₀ : ℕ) = (p₂.bot α₀ : ℕ) := congrArg Fin.val hb
      have h := congrArg (fun q : PermPair {γ : 𝒜 // γ ≠ α₀} ↦ (q.bot ⟨β, hβ⟩ : ℕ)) hdel
      simp only [coe_delTopZeroPerm_bot, ← hb_val] at h
      split_ifs at h <;> omega

private lemma delTopZeroPerm_fvStepPerm {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty 𝒜]
    (hd : 3 ≤ Fintype.card 𝒜) {p : PermPair 𝒜} {α₀ : 𝒜}
    (htop : (p.top α₀ : ℕ) = 0) (hbot : (p.bot α₀ : ℕ) < Fintype.card 𝒜 - 1) (t : Bool) :
    have : Nonempty {β : 𝒜 // β ≠ α₀} :=
      Fintype.card_pos_iff.mp (by rw [card_sub_eq]; omega)
    delTopZeroPerm (by omega) (fvStepPerm t p) α₀ (coe_top_eq_zero_fvStepPerm htop t) =
      fvStepPerm t (delTopZeroPerm (by omega) p α₀ htop) := by
  have : Nonempty {β : 𝒜 // β ≠ α₀} :=
    Fintype.card_pos_iff.mp (by rw [card_sub_eq]; omega)
  have hcard := card_sub_eq α₀
  set q := delTopZeroPerm (by omega) p α₀ htop
  have hw_ne : topRightLabel p ≠ α₀ := fun h ↦ by
    have := coe_top_topRightLabel p; rw [h, htop] at this; omega
  have hl_ne : botRightLabel p ≠ α₀ := fun h ↦ by
    have := coe_bot_botRightLabel p; rw [h] at this; omega
  have hw_q : topRightLabel q = (⟨topRightLabel p, hw_ne⟩ : {β : 𝒜 // β ≠ α₀}) := by
    rw [eq_comm, top_eq_topRightLabel_iff, coe_delTopZeroPerm_top, coe_top_topRightLabel, hcard]
  have hl_q : botRightLabel q = (⟨botRightLabel p, hl_ne⟩ : {β : 𝒜 // β ≠ α₀}) := by
    rw [eq_comm, bot_eq_botRightLabel_iff, coe_delTopZeroPerm_bot, coe_bot_botRightLabel, hcard]
    have : ¬ Fintype.card 𝒜 - 1 < (p.bot α₀ : ℕ) := by omega
    simp only [this, ↓reduceIte]
  cases t
  · ext β
    · simp only [fvStepPerm_false, rvZeroPerm_top, coe_delTopZeroPerm_top, q]
    · simp only [fvStepPerm_false, rvZeroPerm_bot_apply, coe_delTopZeroPerm_bot, hw_q,
        coe_rvCycle_apply, q, hcard]
      have hk_ne : (p.bot (topRightLabel p) : ℕ) ≠ (p.bot α₀ : ℕ) := fun h ↦
        hw_ne (p.bot.injective (Fin.ext h))
      have hj_ne : (p.bot β.1 : ℕ) ≠ (p.bot α₀ : ℕ) := fun h ↦
        β.2 (p.bot.injective (Fin.ext h))
      have hj_lt : (p.bot β.1 : ℕ) < Fintype.card 𝒜 := (p.bot β.1).isLt
      have hk_lt : (p.bot (topRightLabel p) : ℕ) < Fintype.card 𝒜 := (p.bot (topRightLabel p)).isLt
      generalize (p.bot β.1 : ℕ) = b at hj_ne hj_lt ⊢
      generalize (p.bot α₀ : ℕ) = a at hbot hk_ne hj_ne ⊢
      generalize (p.bot (topRightLabel p) : ℕ) = k at hk_ne hk_lt ⊢
      have ha1 : a + 1 < Fintype.card 𝒜 := by omega
      simp only [ha1, ↓reduceIte]
      by_cases hba : b < a <;> by_cases hka : k < a <;> simp only [hba, hka, ↓reduceIte]
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
  · ext β
    · simp only [fvStepPerm_true, PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot,
        topRightLabel_swap, coe_delTopZeroPerm_top, hl_q, coe_rvCycle_apply, q, hcard]
      have hk_ne : (p.top (botRightLabel p) : ℕ) ≠ 0 := fun h ↦
        hl_ne (p.top.injective (Fin.ext (h.trans htop.symm)))
      have hj_ne : (p.top β.1 : ℕ) ≠ 0 := fun h ↦
        β.2 (p.top.injective (Fin.ext (h.trans htop.symm)))
      have hj_lt : (p.top β.1 : ℕ) < Fintype.card 𝒜 := (p.top β.1).isLt
      have hk_lt : (p.top (botRightLabel p) : ℕ) < Fintype.card 𝒜 := (p.top (botRightLabel p)).isLt
      generalize (p.top β.1 : ℕ) = b at hj_ne hj_lt ⊢
      generalize (p.top (botRightLabel p) : ℕ) = k at hk_ne hk_lt ⊢
      split_ifs <;> omega
    · simp only [fvStepPerm_true, PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top,
        coe_delTopZeroPerm_bot, q]
      rfl

private lemma delTopZeroPerm_fvPathPerm {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty 𝒜]
    (hd : 3 ≤ Fintype.card 𝒜) {p : PermPair 𝒜} {α₀ : 𝒜}
    (htop : (p.top α₀ : ℕ) = 0) (w : List Bool)
    (hbot : ∀ k < w.length, ((fvPathPerm (w.take k) p).bot α₀ : ℕ) < Fintype.card 𝒜 - 1) :
    have : Nonempty {β : 𝒜 // β ≠ α₀} :=
      Fintype.card_pos_iff.mp (by rw [card_sub_eq]; omega)
    delTopZeroPerm (by omega) (fvPathPerm w p) α₀ (coe_top_eq_zero_fvPathPerm htop w) =
      fvPathPerm w (delTopZeroPerm (by omega) p α₀ htop) := by
  have : Nonempty {β : 𝒜 // β ≠ α₀} :=
    Fintype.card_pos_iff.mp (by rw [card_sub_eq]; omega)
  induction w generalizing p with
  | nil => rfl
  | cons t w ih =>
    have hb0 : (p.bot α₀ : ℕ) < Fintype.card 𝒜 - 1 := by
      simpa using hbot 0 (by simp)
    have hstep := delTopZeroPerm_fvStepPerm hd htop hb0 t
    have hbot' : ∀ k < w.length,
        ((fvPathPerm (w.take k) (fvStepPerm t p)).bot α₀ : ℕ) < Fintype.card 𝒜 - 1 :=
      fun k hk ↦ by simpa [List.take_succ_cons, fvPathPerm_cons] using hbot (k + 1) (by simp [hk])
    simp only [fvPathPerm_cons]
    rw [ih (coe_top_eq_zero_fvStepPerm htop t) hbot', hstep]

private lemma isSymmetricPermPair_del_rvZeroPerm {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    [Nonempty 𝒜] (hd : 3 ≤ Fintype.card 𝒜) {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) :
    let α₁ := botRightLabel π
    let p₁ := fvStepPerm false π
    let htop : (p₁.top α₁ : ℕ) = 0 := coe_top_eq_zero_fvStepPerm hπ.coe_top_botRightLabel false
    IsSymmetricPermPair (delTopZeroPerm (by omega) p₁ α₁ htop) ∧
      ((fvStepPerm false π).bot (botRightLabel π) : ℕ) = 1 := by
  intro α₁ p₁ htop
  have hb_α₁ : (p₁.bot α₁ : ℕ) = 1 := by
    simp only [p₁, α₁, fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
      hπ.coe_bot_topRightLabel, coe_bot_botRightLabel]
    split_ifs <;> omega
  refine ⟨isSymmetricPermPair_iff_add_val.mpr fun β ↦ ?_, hb_α₁⟩
  rw [coe_delTopZeroPerm_top, coe_delTopZeroPerm_bot, card_sub_eq, hb_α₁]
  have hsum := hπ.add_val_eq β.1
  have ht_ne : (π.top β.1 : ℕ) ≠ 0 := fun h0 ↦
    β.2 (π.top.injective (Fin.ext (h0.trans hπ.coe_top_botRightLabel.symm)))
  have hb_lt : (π.bot β.1 : ℕ) < Fintype.card 𝒜 - 1 := bot_lt_card_sub_one_iff.mpr β.2
  have hp₁_top : (p₁.top β.1 : ℕ) = (π.top β.1 : ℕ) := rfl
  have hp₁_bot : (p₁.bot β.1 : ℕ) =
      if (π.bot β.1 : ℕ) = 0 then 0 else (π.bot β.1 : ℕ) + 1 := by
    simp only [p₁, fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
      hπ.coe_bot_topRightLabel]
    split_ifs <;> omega
  rw [hp₁_top, hp₁_bot]
  split_ifs <;> omega

private lemma del_eq_pi_iff {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty 𝒜]
    (hd : 3 ≤ Fintype.card 𝒜) {π p : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (htop : (p.top (botRightLabel π) : ℕ) = 0)
    (hbot : (p.bot (botRightLabel π) : ℕ) = Fintype.card 𝒜 - 1)
    (hdel : delTopZeroPerm (by omega) p (botRightLabel π) htop =
      delTopZeroPerm (by omega) (fvStepPerm false π) (botRightLabel π)
        (coe_top_eq_zero_fvStepPerm hπ.coe_top_botRightLabel false)) :
    p = π := by
  set α₁ := botRightLabel π
  set p₁ := fvStepPerm false π
  have hb₁ : (p₁.bot α₁ : ℕ) = 1 := (isSymmetricPermPair_del_rvZeroPerm hd hπ).2
  ext β
  · by_cases hβ : β = α₁
    · subst hβ; rw [htop, hπ.coe_top_botRightLabel]
    · have h := congrArg (fun q ↦ (q.top ⟨β, hβ⟩ : ℕ)) hdel
      simp only [coe_delTopZeroPerm_top, fvStepPerm_false, rvZeroPerm_top] at h
      have hne₁ : (p.top β : ℕ) ≠ 0 := fun h0 ↦ hβ (p.top.injective (Fin.ext (h0.trans htop.symm)))
      have hne₂ : (π.top β : ℕ) ≠ 0 := fun h0 ↦
        hβ (π.top.injective (Fin.ext (h0.trans hπ.coe_top_botRightLabel.symm)))
      omega
  · by_cases hβ : β = α₁
    · subst hβ; rw [hbot, coe_bot_botRightLabel]
    · have h := congrArg (fun q ↦ (q.bot ⟨β, hβ⟩ : ℕ)) hdel
      simp only [coe_delTopZeroPerm_bot] at h
      change (if (p.bot β : ℕ) < (p.bot α₁ : ℕ) then (p.bot β : ℕ) else (p.bot β : ℕ) - 1) =
        (if (p₁.bot β : ℕ) < (p₁.bot α₁ : ℕ) then (p₁.bot β : ℕ) else (p₁.bot β : ℕ) - 1) at h
      have hbot' : (p.bot α₁ : ℕ) = Fintype.card 𝒜 - 1 := hbot
      have hp_lt : (p.bot β : ℕ) < Fintype.card 𝒜 - 1 := by
        have hlt := (p.bot β).isLt
        have hne : (p.bot β : ℕ) ≠ Fintype.card 𝒜 - 1 := fun heq ↦
          hβ (p.bot.injective (Fin.ext (heq.trans hbot.symm)))
        omega
      have hπ_lt : (π.bot β : ℕ) < Fintype.card 𝒜 - 1 := bot_lt_card_sub_one_iff.mpr hβ
      have hp₁_bot : (p₁.bot β : ℕ) =
          if (π.bot β : ℕ) = 0 then 0 else (π.bot β : ℕ) + 1 := by
        simp only [p₁, fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
          hπ.coe_bot_topRightLabel]
        split_ifs <;> omega
      rw [hbot', hb₁, hp₁_bot] at h
      split_ifs at h <;> omega

/-- Phase-B adjacency invariant: if `(p.top α₁ : ℕ) = 0`, `(p.top α₂ : ℕ) = 1`, and
`(p.bot α₁ : ℕ) = (p.bot α₂ : ℕ) + 1` with `(p.bot α₁ : ℕ) < d - 1`, then every Rauzy step
preserves all three equalities. -/
private lemma phaseB_step_invariant {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (hd : 3 ≤ Fintype.card 𝒜) {p : PermPair 𝒜} {α₁ α₂ : 𝒜}
    (ht₁ : (p.top α₁ : ℕ) = 0) (ht₂ : (p.top α₂ : ℕ) = 1)
    (hadj : (p.bot α₁ : ℕ) = (p.bot α₂ : ℕ) + 1)
    (hlt : (p.bot α₁ : ℕ) < Fintype.card 𝒜 - 1) (t : Bool) :
    ((fvStepPerm t p).top α₁ : ℕ) = 0 ∧
      ((fvStepPerm t p).top α₂ : ℕ) = 1 ∧
      ((fvStepPerm t p).bot α₁ : ℕ) = ((fvStepPerm t p).bot α₂ : ℕ) + 1 := by
  refine ⟨coe_top_eq_zero_fvStepPerm ht₁ t, ?_, ?_⟩
  · cases t
    · simpa [fvStepPerm_false, rvZeroPerm_top] using ht₂
    · simp only [fvStepPerm_true, PermPair.swap_top, rvZeroPerm_bot_apply, PermPair.swap_bot,
        topRightLabel_swap, coe_rvCycle_apply, ht₂]
      have hl_ne : botRightLabel p ≠ α₁ := fun h ↦ by
        have := coe_bot_botRightLabel p; rw [h] at this; omega
      have hk_ne : (p.top (botRightLabel p) : ℕ) ≠ 0 := fun h ↦
        hl_ne (p.top.injective (Fin.ext (h.trans ht₁.symm)))
      split_ifs <;> omega
  · cases t
    · simp only [fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply]
      have hw_ne₁ : topRightLabel p ≠ α₁ := fun h ↦ by
        have := coe_top_topRightLabel p; rw [h, ht₁] at this; omega
      have hw_ne₂ : topRightLabel p ≠ α₂ := fun h ↦ by
        have := coe_top_topRightLabel p; rw [h, ht₂] at this; omega
      have hk₁ : (p.bot (topRightLabel p) : ℕ) ≠ (p.bot α₁ : ℕ) := fun h ↦
        hw_ne₁ (p.bot.injective (Fin.ext h))
      have hk₂ : (p.bot (topRightLabel p) : ℕ) ≠ (p.bot α₂ : ℕ) := fun h ↦
        hw_ne₂ (p.bot.injective (Fin.ext h))
      split_ifs <;> omega
    · simpa [fvStepPerm_true, PermPair.swap_bot, rvZeroPerm_top] using hadj

private lemma phaseB_path_invariant {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (hd : 3 ≤ Fintype.card 𝒜) {p : PermPair 𝒜} {α₁ α₂ : 𝒜}
    (ht₁ : (p.top α₁ : ℕ) = 0) (ht₂ : (p.top α₂ : ℕ) = 1)
    (hadj : (p.bot α₁ : ℕ) = (p.bot α₂ : ℕ) + 1) (w : List Bool)
    (hlt : ∀ k < w.length, ((fvPathPerm (w.take k) p).bot α₁ : ℕ) < Fintype.card 𝒜 - 1) :
    ((fvPathPerm w p).top α₁ : ℕ) = 0 ∧
      ((fvPathPerm w p).top α₂ : ℕ) = 1 ∧
      ((fvPathPerm w p).bot α₁ : ℕ) = ((fvPathPerm w p).bot α₂ : ℕ) + 1 := by
  induction w generalizing p with
  | nil => exact ⟨ht₁, ht₂, hadj⟩
  | cons t w ih =>
    have hb0 : (p.bot α₁ : ℕ) < Fintype.card 𝒜 - 1 := by simpa using hlt 0 (by simp)
    obtain ⟨ht₁', ht₂', hadj'⟩ := phaseB_step_invariant hd ht₁ ht₂ hadj hb0 t
    have hlt' : ∀ k < w.length,
        ((fvPathPerm (w.take k) (fvStepPerm t p)).bot α₁ : ℕ) < Fintype.card 𝒜 - 1 :=
      fun k hk ↦ by simpa [List.take_succ_cons, fvPathPerm_cons] using hlt (k + 1) (by simp [hk])
    exact ih ht₁' ht₂' hadj' hlt'

/-- Core combinatorial theorem by strong induction on alphabet size `d ≥ 2`: starting from
`fvStepPerm false π` for symmetric `π`, the first step along any path `w` where `botRightLabel π`
reaches bottom position `d - 1` lands at `π` itself. -/
private theorem fvPathPerm_eq_self_of_first_bot_return_aux :
    ∀ d : ℕ, 2 ≤ d →
      ∀ {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜], Fintype.card 𝒜 = d →
      ∀ {π : PermPair 𝒜}, IsSymmetricPermPair π →
      ∀ w : List Bool,
        (∀ k < w.length,
          ((fvPathPerm (w.take k) (fvStepPerm false π)).bot (botRightLabel π) : ℕ) < d - 1) →
        ((fvPathPerm w (fvStepPerm false π)).bot (botRightLabel π) : ℕ) = d - 1 →
        fvPathPerm w (fvStepPerm false π) = π := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd 𝒜 _ _ hcard π hπ w hlt hlast
    classical
    by_cases hd2 : d = 2
    · -- Base case d = 2: fvStepPerm false π = π and w = []
      have hp₁_bot : ((fvStepPerm false π).bot (botRightLabel π) : ℕ) = d - 1 := by
        simp only [fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
          hπ.coe_bot_topRightLabel, coe_bot_botRightLabel, hcard, hd2]
        split_ifs <;> omega
      cases w with
      | nil =>
        simp only [fvPathPerm_nil, fvStepPerm_false]
        ext β
        · rfl
        · simp only [rvZeroPerm_bot_apply, coe_rvCycle_apply, hπ.coe_bot_topRightLabel, hcard, hd2]
          have := (π.bot β).isLt
          split_ifs <;> omega
      | cons t ws =>
        have h0 := hlt 0 (by simp)
        simp only [List.take_zero, fvPathPerm_nil, hp₁_bot] at h0
        omega
    · -- Inductive step d ≥ 3
      have hd3 : 3 ≤ Fintype.card 𝒜 := by omega
      set α₁ := botRightLabel π
      set p₁ := fvStepPerm false π
      have hcard' : Fintype.card {β : 𝒜 // β ≠ α₁} = d - 1 := by rw [card_sub_eq, hcard]
      have : Nonempty {β : 𝒜 // β ≠ α₁} := Fintype.card_pos_iff.mp (by omega)
      have htop₁ : (p₁.top α₁ : ℕ) = 0 :=
        coe_top_eq_zero_fvStepPerm hπ.coe_top_botRightLabel false
      obtain ⟨hπ'_sym, hb₁_raw⟩ := isSymmetricPermPair_del_rvZeroPerm hd3 hπ
      have hb₁ : (p₁.bot α₁ : ℕ) = 1 := hb₁_raw
      set π' := delTopZeroPerm (by omega) p₁ α₁ htop₁
      -- Dual Type-1 excursion lemma on π' from strong IH at d - 1 < d
      have hdual : ∀ u : List Bool,
          (∀ k < u.length,
            ((fvPathPerm (u.take k) (fvStepPerm true π')).top (topRightLabel π') : ℕ) < d - 2) →
          ((fvPathPerm u (fvStepPerm true π')).top (topRightLabel π') : ℕ) = d - 2 →
          fvPathPerm u (fvStepPerm true π') = π' := by
        intro u hu_lt hu_last
        have hsw_step : fvStepPerm false π'.swap = (fvStepPerm true π').swap := by
          simp
        have hu_map_lt : ∀ k < (u.map (!·)).length,
            ((fvPathPerm ((u.map (!·)).take k) (fvStepPerm false π'.swap)).bot
              (botRightLabel π'.swap) : ℕ) < (d - 1) - 1 := by
          intro k hk
          rw [List.length_map] at hk
          rw [← List.map_take, hsw_step, rvPathPerm_swap, PermPair.swap_bot, botRightLabel_swap]
          exact (hu_lt k hk).trans_eq (by omega)
        have hu_map_last :
            ((fvPathPerm (u.map (!·)) (fvStepPerm false π'.swap)).bot
              (botRightLabel π'.swap) : ℕ) = (d - 1) - 1 := by
          rw [hsw_step, rvPathPerm_swap, PermPair.swap_bot, botRightLabel_swap]
          omega
        have hres := ih (d - 1) (by omega) (by omega) hcard' hπ'_sym.swap (u.map (!·))
          hu_map_lt hu_map_last
        rw [hsw_step, rvPathPerm_swap] at hres
        simpa [PermPair.swap_swap] using congrArg PermPair.swap hres
      -- Any prefix u keeping (fvPathPerm (u.take j) p₁).bot α₁ = 1 and ending with
      -- topRightLabel = topRightLabel π returns p₁ to p₁
      have hphaseA : ∀ m : ℕ, ∀ u : List Bool, u.length = m →
          (∀ j ≤ u.length, ((fvPathPerm (u.take j) p₁).bot α₁ : ℕ) = 1) →
          ((fvPathPerm u π').top (topRightLabel π') : ℕ) = d - 2 →
          fvPathPerm u p₁ = p₁ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro u hum hu_bot hu_top
          cases u with
          | nil => rfl
          | cons t us =>
            -- t cannot be false because [false] from p₁ sends bot α₁ from 1 to 2
            have ht : t = true := by
              cases t
              · exfalso
                have h1 := hu_bot 1 (by simp)
                simp only [List.take_succ_cons, List.take_zero, fvPathPerm_cons,
                  fvPathPerm_nil] at h1
                have hb2 : ((fvStepPerm false p₁).bot α₁ : ℕ) = 2 := by
                  have htop_p₁ : topRightLabel p₁ = topRightLabel π := by
                    simp [p₁, fvStepPerm_false, topRightLabel_def, rvZeroPerm_top]
                  have hb_tr : (p₁.bot (topRightLabel p₁) : ℕ) = 0 := by
                    rw [htop_p₁]
                    exact coe_bot_eq_zero_fvStepPerm hπ.coe_bot_topRightLabel false
                  simp only [fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
                    hb_tr, hb₁, hcard]
                  split_ifs <;> omega
                omega
              · rfl
            subst ht
            -- Find the first k ≤ us.length where topRightLabel π' reaches top d - 2
            have hex : ∃ k ≤ us.length,
                ((fvPathPerm (us.take k) (fvStepPerm true π')).top (topRightLabel π') : ℕ) =
                  d - 2 :=
              ⟨us.length, le_rfl, by simpa [fvPathPerm_cons] using hu_top⟩
            let k₀ := Nat.find hex
            have hk₀_le : k₀ ≤ us.length := (Nat.find_spec hex).1
            have hk₀_eq :
                ((fvPathPerm (us.take k₀) (fvStepPerm true π')).top (topRightLabel π') : ℕ) =
                  d - 2 := (Nat.find_spec hex).2
            have hk₀_lt : ∀ j < k₀,
                ((fvPathPerm ((us.take k₀).take j) (fvStepPerm true π')).top
                  (topRightLabel π') : ℕ) < d - 2 := by
              intro j hj
              rw [List.take_take, Nat.min_eq_left hj.le]
              have hne : ((fvPathPerm (us.take j) (fvStepPerm true π')).top
                  (topRightLabel π') : ℕ) ≠ d - 2 :=
                fun heq ↦ Nat.find_min hex hj ⟨hj.le.trans hk₀_le, heq⟩
              have hlt_card := ((fvPathPerm (us.take j) (fvStepPerm true π')).top
                (topRightLabel π')).isLt
              omega
            have hret_q : fvPathPerm (true :: us.take k₀) π' = π' := by
              rw [fvPathPerm_cons]
              exact hdual (us.take k₀) (by simpa [List.length_take_of_le hk₀_le] using hk₀_lt)
                hk₀_eq
            have hdel_seg :
                delTopZeroPerm (by omega) (fvPathPerm (true :: us.take k₀) p₁) α₁
                  (coe_top_eq_zero_fvPathPerm htop₁ _) =
                fvPathPerm (true :: us.take k₀) π' := by
              refine delTopZeroPerm_fvPathPerm hd3 htop₁ (true :: us.take k₀) fun j hj ↦ ?_
              have hj_le : j ≤ (true :: us).length := by
                simp only [List.length_cons, List.length_take_of_le hk₀_le] at hj ⊢; omega
              have htake : (true :: us.take k₀).take j = (true :: us).take j := by
                cases j with
                | zero => rfl
                | succ r =>
                  simp only [List.length_cons, List.length_take_of_le hk₀_le] at hj
                  simp [List.take_take, Nat.min_eq_left (by omega : r ≤ k₀)]
              rw [htake, hu_bot j hj_le]
              omega
            have hret_p₁ : fvPathPerm (true :: us.take k₀) p₁ = p₁ := by
              refine eq_of_delTopZeroPerm_eq (by omega)
                (coe_top_eq_zero_fvPathPerm htop₁ _) htop₁ ?_ (hdel_seg.trans hret_q)
              ext
              have htake : (true :: us.take k₀) = (true :: us).take (k₀ + 1) := by simp
              rw [htake, hu_bot (k₀ + 1) (by simp [hk₀_le]), hb₁]
            have hsplit : (true :: us) = (true :: us.take k₀) ++ us.drop k₀ := by
              simp [List.take_append_drop]
            rw [hsplit, fvPathPerm_append, hret_p₁]
            have hlen_lt : (us.drop k₀).length < m := by
              simp only [List.length_drop, List.length_cons] at hum ⊢
              omega
            refine ihm (us.drop k₀).length hlen_lt (us.drop k₀) rfl (fun j hj ↦ ?_) ?_
            · have hj' : k₀ + 1 + j ≤ (true :: us).length := by
                simp only [List.length_drop] at hj; simp; omega
              have htake_eq : (true :: us).take (k₀ + 1 + j) =
                  (true :: us.take k₀) ++ (us.drop k₀).take j := by
                have hlen : (true :: us.take k₀).length = k₀ + 1 := by
                  simp [List.length_take_of_le hk₀_le]
                conv_lhs => rw [hsplit]
                rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen,
                  show k₀ + 1 + j - (k₀ + 1) = j by omega]
              have hb := hu_bot (k₀ + 1 + j) hj'
              rwa [htake_eq, fvPathPerm_append, hret_p₁] at hb
            · have hu_top' := hu_top
              rwa [hsplit, fvPathPerm_append, hret_q] at hu_top'
      -- Now locate the first step k₁ < w.length after which bot α₁ exceeds 1
      have hw_ne : w ≠ [] := by
        rintro rfl
        simp only [fvPathPerm_nil] at hlast
        omega
      have hex_gt1 : ∃ j ≤ w.length, 1 < ((fvPathPerm (w.take j) p₁).bot α₁ : ℕ) :=
        ⟨w.length, le_rfl, by rw [List.take_length, hlast]; omega⟩
      let j₁ := Nat.find hex_gt1
      have hj₁_pos : 1 ≤ j₁ := by
        by_contra h0
        have hj0 : j₁ = 0 := by omega
        have hgt : 1 < ((fvPathPerm (w.take j₁) p₁).bot α₁ : ℕ) := (Nat.find_spec hex_gt1).2
        rw [hj0, List.take_zero, fvPathPerm_nil] at hgt
        change 1 < ((fvStepPerm false π).bot (botRightLabel π) : ℕ) at hgt
        rw [hb₁] at hgt
        omega
      let k₁ := j₁ - 1
      have hj₁_eq : j₁ = k₁ + 1 := by omega
      have hk₁_lt : k₁ < w.length := by
        have := (Nat.find_spec hex_gt1).1; omega
      have hk₁_le1 : ∀ j ≤ k₁, ((fvPathPerm (w.take j) p₁).bot α₁ : ℕ) = 1 := by
        intro j hj
        have hnot : ¬ 1 < ((fvPathPerm (w.take j) p₁).bot α₁ : ℕ) :=
          fun hgt ↦ Nat.find_min hex_gt1 (by omega) ⟨by omega, hgt⟩
        have hne0 : ((fvPathPerm (w.take j) p₁).bot α₁ : ℕ) ≠ 0 := by
          intro h0
          have hb_d : ((fvPathPerm (w.take j) p₁).bot (topRightLabel π) : ℕ) = 0 :=
            coe_bot_eq_zero_fvPathPerm
              (coe_bot_eq_zero_fvStepPerm hπ.coe_bot_topRightLabel false) (w.take j)
          have heq := (fvPathPerm (w.take j) p₁).bot.injective (Fin.ext (h0.trans hb_d.symm))
          exact (hπ.isIrreduciblePermPair (by omega)).topRightLabel_ne_botRightLabel (by omega)
            heq.symm
        omega
      -- Decompose w.take (k₁ + 1) = w.take k₁ ++ [t₁]
      set u := w.take k₁
      set t₁ := w[k₁]
      have htake_succ : w.take (k₁ + 1) = u ++ [t₁] := List.take_succ_eq_append_getElem hk₁_lt
      have hgt_succ : 1 < ((fvPathPerm (u ++ [t₁]) p₁).bot α₁ : ℕ) := by
        rw [← htake_succ, ← hj₁_eq]
        exact (Nat.find_spec hex_gt1).2
      have hu_bot1 : ((fvPathPerm u p₁).bot α₁ : ℕ) = 1 := hk₁_le1 k₁ le_rfl
      -- Since bot α₁ increases from 1 at step t₁, t₁ = false and topRightLabel (fvPathPerm u p₁)
      -- has bot = 0, i.e. equals topRightLabel π
      have ht₁_false : t₁ = false := by
        cases htb : t₁
        · rfl
        · exfalso
          rw [htb, fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil, fvStepPerm_true,
            PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top, hu_bot1] at hgt_succ
          omega
      have htr_u : topRightLabel (fvPathPerm u p₁) = topRightLabel π := by
        have hstep_b := hgt_succ
        rw [ht₁_false, fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil, fvStepPerm_false,
          rvZeroPerm_bot_apply, coe_rvCycle_apply, hu_bot1] at hstep_b
        have hb0_tr : ((fvPathPerm u p₁).bot (topRightLabel π) : ℕ) = 0 :=
          coe_bot_eq_zero_fvPathPerm
            (coe_bot_eq_zero_fvStepPerm hπ.coe_bot_topRightLabel false) u
        have h0 : ((fvPathPerm u p₁).bot (topRightLabel (fvPathPerm u p₁)) : ℕ) = 0 := by
          split_ifs at hstep_b <;> omega
        exact (fvPathPerm u p₁).bot.injective (Fin.ext (h0.trans hb0_tr.symm))
      have hu_top_q : ((fvPathPerm u π').top (topRightLabel π') : ℕ) = d - 2 := by
        have hdel_u : delTopZeroPerm (by omega) (fvPathPerm u p₁) α₁
            (coe_top_eq_zero_fvPathPerm htop₁ u) = fvPathPerm u π' := by
          refine delTopZeroPerm_fvPathPerm hd3 htop₁ u fun j hj ↦ ?_
          have hj_le : j ≤ k₁ := by rw [List.length_take_of_le hk₁_lt.le] at hj; omega
          rw [List.take_take, Nat.min_eq_left hj_le, hk₁_le1 j hj_le]
          omega
        have htr_π' : topRightLabel π' =
            ⟨topRightLabel π, ((hπ.isIrreduciblePermPair (by omega)).topRightLabel_ne_botRightLabel
              (by omega))⟩ := by
          rw [eq_comm, top_eq_topRightLabel_iff, coe_delTopZeroPerm_top, hcard']
          simp only [p₁, fvStepPerm_false, rvZeroPerm_top, coe_top_topRightLabel, hcard]
        rw [← hdel_u, htr_π', coe_delTopZeroPerm_top]
        dsimp only
        rw [← htr_u, coe_top_topRightLabel, hcard]
        omega
      have hu_ret : fvPathPerm u p₁ = p₁ := by
        refine hphaseA u.length u rfl (fun j hj ↦ ?_) hu_top_q
        have hj_le : j ≤ k₁ := by rw [List.length_take_of_le hk₁_lt.le] at hj; omega
        rw [List.take_take, Nat.min_eq_left hj_le]
        exact hk₁_le1 j hj_le
      -- Now enter Phase B at p₂ := fvStepPerm false p₁ with tail v := w.drop (k₁ + 1)
      set p₂ := fvStepPerm false p₁
      set v := w.drop (k₁ + 1)
      have hw_split : w = w.take (k₁ + 1) ++ v := (List.take_append_drop (k₁ + 1) w).symm
      have hp_after_u : fvPathPerm (w.take (k₁ + 1)) p₁ = p₂ := by
        rw [htake_succ, ht₁_false, fvPathPerm_append, hu_ret, fvPathPerm_cons, fvPathPerm_nil]
      let α₂ : 𝒜 := π.top.symm ⟨1, by omega⟩
      have hα₂_ne : α₂ ≠ α₁ := fun h ↦ by
        have h1 : (π.top α₂ : ℕ) = 1 := by simp [α₂]
        rw [h, hπ.coe_top_botRightLabel] at h1; omega
      have hα₂_br : (⟨α₂, hα₂_ne⟩ : {β : 𝒜 // β ≠ α₁}) = botRightLabel π' := by
        rw [bot_eq_botRightLabel_iff]
        have hsum' := hπ'_sym.add_val_eq ⟨α₂, hα₂_ne⟩
        have ht_α₂ : (π'.top ⟨α₂, hα₂_ne⟩ : ℕ) = 0 := by
          simp [π', coe_delTopZeroPerm_top, p₁, fvStepPerm_false, rvZeroPerm_top, α₂]
        rw [ht_α₂] at hsum'
        change 0 + (π'.bot ⟨α₂, hα₂_ne⟩ : ℕ) + 1 = Fintype.card {β // β ≠ α₁} at hsum'
        omega
      have hp₂_init : (p₂.top α₁ : ℕ) = 0 ∧ (p₂.top α₂ : ℕ) = 1 ∧
          (p₂.bot α₁ : ℕ) = (p₂.bot α₂ : ℕ) + 1 := by
        have htr_p₁ : topRightLabel p₁ = topRightLabel π := by
          simp [p₁, fvStepPerm_false, topRightLabel_def, rvZeroPerm_top]
        have hb0_p₁ : (p₁.bot (topRightLabel p₁) : ℕ) = 0 := by
          rw [htr_p₁]; exact coe_bot_eq_zero_fvStepPerm hπ.coe_bot_topRightLabel false
        have hb_α₂_π : (π.bot α₂ : ℕ) = d - 2 := by
          have hsum := hπ.add_val_eq α₂
          have ht : (π.top α₂ : ℕ) = 1 := by simp [α₂]
          omega
        have hb_α₂_p₁ : (p₁.bot α₂ : ℕ) = d - 1 := by
          simp only [p₁, fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
            hπ.coe_bot_topRightLabel, hb_α₂_π, hcard]
          split_ifs <;> omega
        refine ⟨coe_top_eq_zero_fvStepPerm htop₁ false, ?_, ?_⟩
        · simp [p₂, p₁, fvStepPerm_false, rvZeroPerm_top, α₂]
        · simp only [p₂, fvStepPerm_false, rvZeroPerm_bot_apply, coe_rvCycle_apply,
            hb0_p₁, hb₁, hb_α₂_p₁, hcard]
          split_ifs <;> omega
      have hv_lt : ∀ m < v.length,
          ((fvPathPerm (v.take m) p₂).bot α₁ : ℕ) < Fintype.card 𝒜 - 1 := by
        intro m hm
        have hm' : k₁ + 1 + m < w.length := by simp only [v, List.length_drop] at hm; omega
        have htake_v : w.take (k₁ + 1 + m) = w.take (k₁ + 1) ++ v.take m := by
          conv_lhs => rw [hw_split]
          rw [List.take_append]
          simp [List.length_take_of_le (by omega : k₁ + 1 ≤ w.length)]
        have hb := hlt (k₁ + 1 + m) hm'
        rwa [htake_v, fvPathPerm_append, hp_after_u, ← hcard] at hb
      -- Check that del along v satisfies the strong IH hypotheses on π' (size d - 1)
      have hdel_p₂ : delTopZeroPerm (by omega) p₂ α₁ hp₂_init.1 = fvStepPerm false π' :=
        delTopZeroPerm_fvStepPerm hd3 htop₁ (by rw [hb₁]; omega) false
      have hv_del_lt : ∀ m < v.length,
          ((fvPathPerm (v.take m) (fvStepPerm false π')).bot (botRightLabel π') : ℕ) <
            (d - 1) - 1 := by
        intro m hm
        have hinv_m := phaseB_path_invariant hd3 hp₂_init.1 hp₂_init.2.1 hp₂_init.2.2 (v.take m)
          fun j hj ↦ by
            rw [List.length_take_of_le hm.le] at hj
            rw [List.take_take, Nat.min_eq_left hj.le]
            exact hv_lt j (hj.trans hm)
        have hdel_m := delTopZeroPerm_fvPathPerm hd3 hp₂_init.1 (v.take m) fun j hj ↦ by
          rw [List.length_take_of_le hm.le] at hj
          rw [List.take_take, Nat.min_eq_left hj.le]
          exact hv_lt j (hj.trans hm)
        rw [hdel_p₂] at hdel_m
        rw [← hα₂_br, ← hdel_m, coe_delTopZeroPerm_bot]
        dsimp only
        have hlt_m := hv_lt m hm
        split_ifs <;> omega
      have hv_end : fvPathPerm w p₁ = fvPathPerm v p₂ := by
        conv_lhs => rw [hw_split]
        rw [fvPathPerm_append, hp_after_u]
      have hinv_v := phaseB_path_invariant hd3 hp₂_init.1 hp₂_init.2.1 hp₂_init.2.2 v hv_lt
      have hdel_v := delTopZeroPerm_fvPathPerm hd3 hp₂_init.1 v hv_lt
      rw [hdel_p₂] at hdel_v
      have hv_del_last :
          ((fvPathPerm v (fvStepPerm false π')).bot (botRightLabel π') : ℕ) = (d - 1) - 1 := by
        rw [← hα₂_br, ← hdel_v, coe_delTopZeroPerm_bot]
        dsimp only
        have hlast' : ((fvPathPerm v p₂).bot α₁ : ℕ) = d - 1 := by rwa [← hv_end]
        split_ifs <;> omega
      have hv_ret : fvPathPerm v (fvStepPerm false π') = π' :=
        ih (d - 1) (by omega) (by omega) hcard' hπ'_sym v hv_del_lt hv_del_last
      have hbot_v : ((fvPathPerm v p₂).bot α₁ : ℕ) = Fintype.card 𝒜 - 1 := by
        have hlast' : ((fvPathPerm v p₂).bot α₁ : ℕ) = d - 1 := by rwa [← hv_end]
        omega
      rw [hv_end]
      exact del_eq_pi_iff hd3 hπ hinv_v.1 hbot_v (hdel_v.trans hv_ret)

/-- One-step conservation of the partial length sum `∑_{p.bot β ≤ p.bot α₁} λ_β` while
`(p.bot α₁ : ℕ) < Fintype.card 𝒜 - 1` and `(p.top α₁ : ℕ) = 0`. -/
private lemma sum_bot_le_rauzyVeechStep {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (hd : 2 ≤ Fintype.card 𝒜) {p : PermPair 𝒜} (hp : IsIrreduciblePermPair p)
    {α₁ : 𝒜} (htop : (p.top α₁ : ℕ) = 0) (hbot : (p.bot α₁ : ℕ) < Fintype.card 𝒜 - 1)
    {ℓ : 𝒜 → ℝ} (hne : ℓ (topRightLabel p) ≠ ℓ (botRightLabel p)) :
    (∑ β with (rauzyVeechStep p ℓ).1.bot β ≤ (rauzyVeechStep p ℓ).1.bot α₁,
      (rauzyVeechStep p ℓ).2 β) =
      ∑ β with p.bot β ≤ p.bot α₁, ℓ β := by
  classical
  have hw_ne_l : topRightLabel p ≠ botRightLabel p := hp.topRightLabel_ne_botRightLabel hd
  have hw_ne_α₁ : topRightLabel p ≠ α₁ := fun h ↦ by
    have := coe_top_topRightLabel p; rw [h, htop] at this; omega
  have hl_not : ¬ p.bot (botRightLabel p) ≤ p.bot α₁ := by
    rw [Fin.le_def, coe_bot_botRightLabel]; omega
  by_cases htype0 : ℓ (botRightLabel p) < ℓ (topRightLabel p)
  · rw [rauzyVeechStep_of_typeZero htype0]
    dsimp only
    by_cases hwk : p.bot α₁ < p.bot (topRightLabel p)
    · -- topRightLabel p is after α₁ in bot: filter set and restricted lengths are both unchanged
      have hset : Finset.univ.filter
          (fun β ↦ (rvZeroPerm p).bot β ≤ (rvZeroPerm p).bot α₁) =
          Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁) := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          rvZeroPerm_bot_apply, coe_rvCycle_apply]
        have := (p.bot β).isLt
        have := (p.bot (topRightLabel p)).isLt
        have := Fin.lt_def.mp hwk
        split_ifs <;> omega
      rw [hset]
      refine Finset.sum_congr rfl fun β hβ ↦ rvZeroLen_of_ne p ℓ fun hβw ↦ ?_
      subst hβw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exact not_lt_of_ge hβ hwk
    · -- topRightLabel p is before α₁ in bot: botRightLabel p joins the filter set
      have hwk' : (p.bot (topRightLabel p) : ℕ) < (p.bot α₁ : ℕ) := by
        have hne_b : (p.bot (topRightLabel p) : ℕ) ≠ (p.bot α₁ : ℕ) := fun h ↦
          hw_ne_α₁ (p.bot.injective (Fin.ext h))
        have := not_lt.mp hwk; rw [Fin.le_def] at this; omega
      have hset : Finset.univ.filter
          (fun β ↦ (rvZeroPerm p).bot β ≤ (rvZeroPerm p).bot α₁) =
          insert (botRightLabel p) (Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁)) := by
        ext β
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          rvZeroPerm_bot_apply, coe_rvCycle_apply]
        constructor
        · intro hle
          by_cases hβl : β = botRightLabel p
          · exact Or.inl hβl
          · right
            have hβ_lt : (p.bot β : ℕ) < Fintype.card 𝒜 - 1 := bot_lt_card_sub_one_iff.mpr hβl
            split_ifs at hle <;> omega
        · rintro (rfl | hle)
          · have hbl : (p.bot (botRightLabel p) : ℕ) = Fintype.card 𝒜 - 1 :=
              coe_bot_botRightLabel p
            split_ifs <;> omega
          · split_ifs <;> omega
      have hl_notMem : botRightLabel p ∉ Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁) := by
        simp [hl_not]
      have hw_mem : topRightLabel p ∈ Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact hwk'.le
      rw [hset, Finset.sum_insert hl_notMem, rvZeroLen_of_ne p ℓ hw_ne_l.symm,
        ← Finset.add_sum_erase _ _ hw_mem, rvZeroLen_topRightLabel]
      have herase : ∑ x ∈ (Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁)).erase (topRightLabel p),
          rvZeroLen p ℓ x =
          ∑ x ∈ (Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁)).erase (topRightLabel p), ℓ x :=
        Finset.sum_congr rfl fun x hx ↦ rvZeroLen_of_ne p ℓ (Finset.ne_of_mem_erase hx)
      rw [herase]
      have hadd := Finset.add_sum_erase (Finset.univ.filter (fun β ↦ p.bot β ≤ p.bot α₁)) ℓ hw_mem
      linarith
  · -- Type 1: bot is unchanged and botRightLabel p is outside the filter set
    have htype1 : ℓ (topRightLabel p) < ℓ (botRightLabel p) :=
      lt_of_le_of_ne (not_lt.mp htype0) hne
    rw [rauzyVeechStep_of_typeOne htype1]
    simp only [PermPair.swap_bot, rvZeroPerm_top, PermPair.swap_top]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    refine rvZeroLen_of_ne p.swap ℓ ?_
    rw [topRightLabel_swap]
    rintro rfl
    exact hl_not hβ

/-- Minimal symmetric return in the Type-0 case `ℓ (botRightLabel π) < ℓ (topRightLabel π)`:
there is a least `n₁ ≥ 1` with `IsSymmetricPermPair (rauzyVeechPermIter n₁ π ℓ)`, and at `n₁`
we have `rauzyVeechPermIter n₁ π ℓ = π` and
`ietTotalLength (rauzyVeechLenIter n₁ π ℓ) = ℓ (topRightLabel π)`. -/
theorem exists_first_symmetric_return_of_typeZero {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π ℓ)) atTop (𝓝 0))
    (hlt0 : ℓ (botRightLabel π) < ℓ (topRightLabel π)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ k : ℕ, 1 ≤ k → k < n₁ → ¬ IsSymmetricPermPair (rauzyVeechPermIter k π ℓ)) ∧
      rauzyVeechPermIter n₁ π ℓ = π ∧
      ietTotalLength (rauzyVeechLenIter n₁ π ℓ) = ℓ (topRightLabel π) := by
  classical
  set α₁ := botRightLabel π
  set α_d := topRightLabel π
  have hπ_irred := hπ.isIrreduciblePermPair hd
  -- Step 0 -> 1 partial sum = ℓ α_d
  have hstep1 : rauzyVeechIter 1 π ℓ = (rvZeroPerm π, rvZeroLen π ℓ) := by
    simpa using rauzyVeechStep_of_typeZero hlt0
  have hp1_eq : rauzyVeechPermIter 1 π ℓ = fvStepPerm false π := by
    rw [rauzyVeechPermIter_def, hstep1, fvStepPerm_false]
  have hsum1 : (∑ β with (rauzyVeechPermIter 1 π ℓ).bot β ≤ (rauzyVeechPermIter 1 π ℓ).bot α₁,
      rauzyVeechLenIter 1 π ℓ β) = ℓ α_d := by
    have h0_lt : (π.bot α_d : ℕ) = 0 := hπ.coe_bot_topRightLabel
    have hα₁_bot : (π.bot α₁ : ℕ) = Fintype.card 𝒜 - 1 := coe_bot_botRightLabel π
    have hne_1d : α₁ ≠ α_d := (hπ_irred.topRightLabel_ne_botRightLabel hd).symm
    have hset1 : Finset.univ.filter
        (fun β ↦ (rauzyVeechPermIter 1 π ℓ).bot β ≤ (rauzyVeechPermIter 1 π ℓ).bot α₁) =
        {α_d, α₁} := by
      ext β
      rw [hp1_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.le_def, fvStepPerm_false, rvZeroPerm_bot_apply,
        coe_rvCycle_apply, hπ.coe_bot_topRightLabel, hα₁_bot]
      constructor
      · intro hle
        by_cases hβd : β = α_d
        · exact Or.inl hβd
        · by_cases hβ1 : β = α₁
          · exact Or.inr hβ1
          · exfalso
            have hlt_b : (π.bot β : ℕ) < Fintype.card 𝒜 - 1 := bot_lt_card_sub_one_iff.mpr hβ1
            have hgt_b : 0 < (π.bot β : ℕ) := by
              have hne0 : (π.bot β : ℕ) ≠ 0 := fun h ↦
                hβd (π.bot.injective (Fin.ext (h.trans h0_lt.symm)))
              omega
            split_ifs at hle <;> omega
      · rintro (rfl | rfl)
        · rw [h0_lt]; split_ifs <;> omega
        · rw [hα₁_bot]
    have hlen1 : rauzyVeechLenIter 1 π ℓ = rvZeroLen π ℓ := congrArg Prod.snd hstep1
    rw [hset1, hlen1, Finset.sum_pair hne_1d.symm, rvZeroLen_topRightLabel,
      rvZeroLen_of_ne π ℓ hne_1d]
    dsimp [α_d, α₁]; ring
  -- Partial sum invariant as long as bot α₁ < d - 1 on 1 .. k - 1
  have hsum_inv : ∀ k : ℕ, 1 ≤ k →
      (∀ j : ℕ, 1 ≤ j → j < k →
        ((rauzyVeechPermIter j π ℓ).bot α₁ : ℕ) < Fintype.card 𝒜 - 1) →
      (∑ β with (rauzyVeechPermIter k π ℓ).bot β ≤ (rauzyVeechPermIter k π ℓ).bot α₁,
        rauzyVeechLenIter k π ℓ β) = ℓ α_d := by
    intro k hk hlt_j
    induction k with
    | zero => omega
    | succ m ihm =>
      by_cases hm0 : m = 0
      · subst hm0; exact hsum1
      · have hm1 : 1 ≤ m := by omega
        have hprev := ihm hm1 fun j hj1 hj2 ↦ hlt_j j hj1 (Nat.lt_succ_of_lt hj2)
        rw [rauzyVeechPermIter_succ, rauzyVeechLenIter_succ,
          sum_bot_le_rauzyVeechStep hd (hind.isIrreduciblePermPair hπ_irred hd m)
            (coe_top_botRightLabel_iter hπ ℓ m) (hlt_j m hm1 (Nat.lt_succ_self m)) (hind.2 m),
          hprev]
  -- Total length → 0 forces bot α₁ = d - 1 at some k ≥ 1
  have hex_ret : ∃ k : ℕ, 1 ≤ k ∧
      ((rauzyVeechPermIter k π ℓ).bot α₁ : ℕ) = Fintype.card 𝒜 - 1 := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ j : ℕ, 1 ≤ j →
        ((rauzyVeechPermIter j π ℓ).bot α₁ : ℕ) < Fintype.card 𝒜 - 1 := by
      intro j hj
      have hne := hnone j hj
      have := ((rauzyVeechPermIter j π ℓ).bot α₁).isLt
      omega
    have hge : ∀ k : ℕ, 1 ≤ k → ℓ α_d ≤ ietTotalLength (rauzyVeechLenIter k π ℓ) := by
      intro k hk
      rw [← hsum_inv k hk fun j hj _ ↦ hlt_all j hj, ietTotalLength_apply]
      exact Finset.sum_le_univ_sum_of_nonneg (hind.isPosLengthVec hπ_irred hd k).nonneg
    have hpos_d : 0 < ℓ α_d := hind.1 α_d
    obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 (ℓ α_d) hpos_d |> eventually_atTop.mp
    have h1 := hN (max N 1) (le_max_left N 1)
    have h2 := hge (max N 1) (le_max_right N 1)
    linarith
  let n₁ := Nat.find hex_ret
  obtain ⟨hn₁_ge1, hn₁_bot⟩ := Nat.find_spec hex_ret
  have hn₁_min : ∀ j : ℕ, 1 ≤ j → j < n₁ →
      ((rauzyVeechPermIter j π ℓ).bot α₁ : ℕ) < Fintype.card 𝒜 - 1 := by
    intro j hj1 hj2
    have hne : ((rauzyVeechPermIter j π ℓ).bot α₁ : ℕ) ≠ Fintype.card 𝒜 - 1 :=
      fun heq ↦ Nat.find_min hex_ret hj2 ⟨hj1, heq⟩
    have := ((rauzyVeechPermIter j π ℓ).bot α₁).isLt
    omega
  refine ⟨n₁, hn₁_ge1, ?_, ?_, ?_⟩
  · intro k hk1 hk2 hsym
    have hsum_k := hsym.add_val_eq α₁
    rw [coe_top_botRightLabel_iter hπ ℓ k] at hsum_k
    have hlt_k := hn₁_min k hk1 hk2
    omega
  · -- Relate rauzyVeechPermIter n₁ π ℓ to fvPathPerm along rvOrbitWord from step 1
    set w := rvOrbitWord (rauzyVeechPermIter 1 π ℓ) (rauzyVeechLenIter 1 π ℓ) (n₁ - 1)
    have hiter_eq : ∀ m ≤ n₁ - 1,
        fvPathPerm (w.take m) (fvStepPerm false π) = rauzyVeechPermIter (1 + m) π ℓ := by
      intro m hm
      have htake_w : w.take m =
          rvOrbitWord (rauzyVeechPermIter 1 π ℓ) (rauzyVeechLenIter 1 π ℓ) m := by
        have hadd := rvOrbitWord_add (rauzyVeechPermIter 1 π ℓ) (rauzyVeechLenIter 1 π ℓ)
          m (n₁ - 1 - m)
        rw [show m + (n₁ - 1 - m) = n₁ - 1 by omega] at hadd
        dsimp only [w]
        rw [hadd, List.take_append_of_le_length (by simp)]
        simp
      rw [htake_w, ← hp1_eq,
        (fvPathPerm_and_mat_rvOrbitWord fun r hr ↦ by
          have hsh := rauzyVeechIter_add 1 r π ℓ
          rw [show rauzyVeechPermIter r (rauzyVeechPermIter 1 π ℓ) (rauzyVeechLenIter 1 π ℓ) =
              rauzyVeechPermIter (1 + r) π ℓ from (congrArg Prod.fst hsh).symm,
            show rauzyVeechLenIter r (rauzyVeechPermIter 1 π ℓ) (rauzyVeechLenIter 1 π ℓ) =
              rauzyVeechLenIter (1 + r) π ℓ from (congrArg Prod.snd hsh).symm]
          exact hind.2 (1 + r)).1]
      exact (congrArg Prod.fst (rauzyVeechIter_add 1 m π ℓ)).symm
    have hw_len : w.length = n₁ - 1 := rvOrbitWord_length ..
    have hw_end := hiter_eq (n₁ - 1) le_rfl
    rw [← hw_len, List.take_length, show 1 + w.length = n₁ by omega] at hw_end
    rw [← hw_end]
    refine fvPathPerm_eq_self_of_first_bot_return_aux (Fintype.card 𝒜) hd rfl hπ w
      (fun m hm ↦ ?_) (by rwa [hw_end])
    rw [hiter_eq m (by omega)]
    exact hn₁_min (1 + m) (by omega) (by omega)
  · have hsum_n₁ := hsum_inv n₁ hn₁_ge1 hn₁_min
    have huniv : Finset.univ.filter
        (fun β ↦ (rauzyVeechPermIter n₁ π ℓ).bot β ≤ (rauzyVeechPermIter n₁ π ℓ).bot α₁) =
        Finset.univ := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      have hbot_n₁ : ((rauzyVeechPermIter n₁ π ℓ).bot α₁ : ℕ) = Fintype.card 𝒜 - 1 := hn₁_bot
      have := ((rauzyVeechPermIter n₁ π ℓ).bot β).isLt
      omega
    rwa [huniv, ← ietTotalLength_apply] at hsum_n₁

/-- `PermPair.swap` duality for Rauzy–Veech iterates along an infinitely inducible orbit. -/
theorem rauzyVeechIter_swap {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    rauzyVeechPermIter n π.swap ℓ = (rauzyVeechPermIter n π ℓ).swap ∧
      rauzyVeechLenIter n π.swap ℓ = rauzyVeechLenIter n π ℓ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [rauzyVeechPermIter_succ, rauzyVeechLenIter_succ, ih.1, ih.2,
      rauzyVeechStep_swap (hind.2 k), ← rauzyVeechPermIter_succ, ← rauzyVeechLenIter_succ]
    exact ⟨rfl, rfl⟩

/-- `PermPair.swap` preserves infinite Rauzy–Veech inducibility. -/
theorem isInfinitelyRauzyInducible_swap {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) :
    IsInfinitelyRauzyInducible π.swap ℓ := by
  rw [isInfinitelyRauzyInducible_iff]
  refine ⟨hind.1, fun n ↦ ?_⟩
  obtain ⟨hp, hl⟩ := rauzyVeechIter_swap hind n
  rw [hp, hl, topRightLabel_swap, botRightLabel_swap]
  exact (hind.2 n).symm

/-- Minimal symmetric return in the Type-1 case `ℓ (topRightLabel π) < ℓ (botRightLabel π)`,
deduced from the Type-0 case by `PermPair.swap` duality. -/
theorem exists_first_symmetric_return_of_typeOne {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π ℓ)) atTop (𝓝 0))
    (hlt1 : ℓ (topRightLabel π) < ℓ (botRightLabel π)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ k : ℕ, 1 ≤ k → k < n₁ → ¬ IsSymmetricPermPair (rauzyVeechPermIter k π ℓ)) ∧
      rauzyVeechPermIter n₁ π ℓ = π ∧
      ietTotalLength (rauzyVeechLenIter n₁ π ℓ) = ℓ (botRightLabel π) := by
  have hind_sw := isInfinitelyRauzyInducible_swap hind
  have htend_sw : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π.swap ℓ)) atTop (𝓝 0) := by
    simpa [(rauzyVeechIter_swap hind _).2] using htend
  have hlt0_sw : ℓ (botRightLabel π.swap) < ℓ (topRightLabel π.swap) := by
    simpa [botRightLabel_swap, topRightLabel_swap] using hlt1
  obtain ⟨n₁, hn₁_ge, hn₁_min, hn₁_perm, hn₁_len⟩ :=
    exists_first_symmetric_return_of_typeZero hπ.swap hd hind_sw htend_sw hlt0_sw
  refine ⟨n₁, hn₁_ge, fun k hk1 hk2 hsym ↦ ?_, ?_, ?_⟩
  · exact hn₁_min k hk1 hk2 (by rw [(rauzyVeechIter_swap hind k).1]; exact hsym.swap)
  · rw [(rauzyVeechIter_swap hind n₁).1] at hn₁_perm
    simpa [PermPair.swap_swap] using congrArg PermPair.swap hn₁_perm
  · rwa [(rauzyVeechIter_swap hind n₁).2, topRightLabel_swap] at hn₁_len

end MinimalSymmetricReturn

end Papers.arxiv_2304_01868
