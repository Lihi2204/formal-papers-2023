module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17613.ReducedWords

import Mathlib.Tactic.FinCases

/-!
# Reduced-Word Classification and Staircase Ferrers Graph Isomorphism

This module proves under standard Lean axioms Proposition 2.3, Proposition 2.4, Example 2.5, and
the braid-relation edge count of Theorem 2.7 of `arXiv:2310.17613v1` on the canonical Coxeter
carriers `CoxeterSystem.ReducedWord`, `CoxeterSystem.reducedWordGraph`, and
`CoxeterSystem.IsBraidMoveOfLen`: classifying all reduced words of `zPerm r hr` (`r ≥ 4`) as
`zCellWord`, constructing the explicit graph isomorphism
`reducedWordGraphIsoStaircaseGraph : (TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr) ≃g
staircaseGraph (r - 1)` together with the family-level bijection `staircaseFamilyEquivZIndex` and
pairwise graph non-isomorphism `nonempty_reducedWordGraphIso_zPerm_iff`, counting the exact
`r - 2 = ℓ(λ) - 1` length-three braid-relation edges (`card_braidMoveEdges_zPerm`), and verifying
concrete witnesses at `r = 4` (`σ = 4231`) and `r = 6` (`σ = 236451`).

## Main declarations

- `Papers.«arxiv-2310.17613».isReduced_zCellWord`,
  `Papers.«arxiv-2310.17613».wordProd_zCellWord`,
  `Papers.«arxiv-2310.17613».mem_reducedWords_zPerm_iff_exists_zCellWord`,
  `Papers.«arxiv-2310.17613».reducedWordsZPermEquivStaircase`,
  `Papers.«arxiv-2310.17613».card_reducedWords_zPerm`,
  `Papers.«arxiv-2310.17613».reducedWordGraphIsoStaircaseGraph`,
  `Papers.«arxiv-2310.17613».reducedWordGraphIsoPartitionGraph`,
  `Papers.«arxiv-2310.17613».staircaseFamilyEquivZIndex`,
  `Papers.«arxiv-2310.17613».reducedWordGraphIsoPartitionGraph_staircaseFamilyEquivZIndex`,
  `Papers.«arxiv-2310.17613».nonempty_reducedWordGraphIso_zPerm_iff`,
  `Papers.«arxiv-2310.17613».braidMoveEdges`,
  `Papers.«arxiv-2310.17613».card_braidMoveEdges_zPerm`,
  `Papers.«arxiv-2310.17613».mem_reducedWords_zPerm_four_iff`,
  `Papers.«arxiv-2310.17613».reducedWordGraphIsoStaircaseGraph_four`,
  `Papers.«arxiv-2310.17613».card_reducedWords_zPerm_four`,
  `Papers.«arxiv-2310.17613».reducedWordGraphIsoStaircaseGraph_six`,
  `Papers.«arxiv-2310.17613».card_reducedWords_zPerm_six`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, lines 198–339):

- Concrete witness `σ = 4231` and Figure 3 (lines 198–216): `mem_reducedWords_zPerm_four_iff`,
  `reducedWordGraphIsoStaircaseGraph_four`, `card_reducedWords_zPerm_four`.
- Proposition 2.3 (lines 225–230): `mem_reducedWords_zPerm_iff_exists_zCellWord`,
  `reducedWordsZPermEquivStaircase`, `card_reducedWords_zPerm`.
- Proposition 2.4 (lines 234–239): `reducedWordGraphIsoStaircaseGraph`,
  `reducedWordGraphIsoPartitionGraph`, `staircaseFamilyEquivZIndex`,
  `reducedWordGraphIsoPartitionGraph_staircaseFamilyEquivZIndex`,
  `nonempty_reducedWordGraphIso_zPerm_iff`.
- Example 2.5 (lines 240–281, `σ = 236451`): `reducedWordGraphIsoStaircaseGraph_six`,
  `card_reducedWords_zPerm_six`.
- Theorem 2.7 braid-relation edge count (lines 334–339): `braidMoveEdges`,
  `mem_braidMoveEdges_iff`, `card_braidMoveEdges_zPerm`.
-/

@[expose] public section

namespace Papers.arxiv_2310_17613

private theorem wordProd_four_tPerm_mem_iff {b c d : Fin 3}
    (hprod : (TauCeti.permCoxeterSystem 4).wordProd [0, b, c, d] = tPerm 4 (by omega)) :
    (b = 1 ∧ c = 2 ∧ d = 0) ∨ (b = 1 ∧ c = 0 ∧ d = 2) := by
  have hval := congrArg (fun σ : Equiv.Perm (Fin 4) ↦
    ((σ 0 : ℕ), (σ 1 : ℕ), (σ 2 : ℕ), (σ 3 : ℕ))) hprod
  simp only [TauCeti.permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Equiv.Perm.coe_mul, Function.comp_apply, tPerm_val_apply] at hval
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [TauCeti.BraidGroup.val_transposition_apply] at hval <;>
    simp_all

private theorem tCellWord_eq_of_isReduced_four {ω : List (Fin 3)}
    (hred : (TauCeti.permCoxeterSystem 4).IsReduced ω)
    (hprod : (TauCeti.permCoxeterSystem 4).wordProd ω = tPerm 4 (by omega)) :
    ∃ a < 3, ω = tCellWord 4 a := by
  have hlen : ω.length = 4 := by rw [← hred.eq, hprod, length_tPerm_four]
  rcases ω with _ | ⟨x, ω'⟩
  · simp at hlen
  · obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
    rw [isLeftDescent_tPerm_iff (by omega : 4 ≤ 4)] at hdesc
    rcases hdesc with hx0 | hx1
    · have hx : x = 0 := Fin.ext hx0
      subst hx
      rcases ω' with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      rcases wordProd_four_tPerm_mem_iff hprod with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · have hx : x = 1 := Fin.ext (by omega)
      subst hx
      rw [TauCeti.permCoxeterSystem_simple,
        show (1 : Fin 3) = ⟨4 - 3, by omega⟩ from rfl,
        transposition_mul_tPerm_eq_finRotate (by omega)] at hprod'
      have hfin := finRange_unique_isReduced_finRotate 2 ω' hred' hprod'
      exact ⟨2, by omega, by rw [hfin]; rfl⟩

private theorem tCellWord_eq_of_isReduced :
    ∀ (r : ℕ) (hr : 4 ≤ r) {ω : List (Fin (r - 1))},
      (TauCeti.permCoxeterSystem r).IsReduced ω →
      (TauCeti.permCoxeterSystem r).wordProd ω = tPerm r hr →
      ∃ a < r - 1, ω = tCellWord r a
  | 0, hr, _, _, _ => by omega
  | 1, hr, _, _, _ => by omega
  | 2, hr, _, _, _ => by omega
  | 3, hr, _, _, _ => by omega
  | 4, _, _, hred, hprod => tCellWord_eq_of_isReduced_four hred hprod
  | r + 5, hr, ω, hred, hprod => by
    rcases ω with _ | ⟨x, ω'⟩
    · exfalso
      have h1 : (tPerm (r + 5) hr 0 : ℕ) = 1 := by
        rw [tPerm_val_apply, Fin.val_zero]
        simp [show 0 + 4 < r + 5 by omega]
      have h0 : ((TauCeti.permCoxeterSystem (r + 5)).wordProd [] 0 : ℕ) = 0 := by simp
      rw [hprod] at h0
      omega
    · obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
      rw [isLeftDescent_tPerm_iff hr] at hdesc
      rcases hdesc with hx0 | hxtop
      · have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hx0
        rw [hx] at hprod' ⊢
        have hdec : (TauCeti.permCoxeterSystem (r + 5)).wordProd ω' =
            Equiv.Perm.decomposeFin'Symm 0 (tPerm (r + 4) (by omega)) := by
          rw [hprod', TauCeti.permCoxeterSystem_simple,
            decomposeFin'Symm_zero_tPerm (n := r + 3) (by omega)]
        obtain ⟨ω₀, rfl, hred₀, hprod₀⟩ :=
          exists_map_succ_of_isReduced_decomposeFin'Symm_zero ω' _ hred' hdec
        obtain ⟨a, ha, rfl⟩ := tCellWord_eq_of_isReduced (r + 4) (by omega) hred₀ hprod₀
        refine ⟨a, by omega, ?_⟩
        exact (tCellWord_add_five_of_ne r (by omega)).symm
      · have hlt : r + 2 < r + 5 - 1 := by omega
        have hx : x = ⟨r + 2, hlt⟩ := Fin.ext (by dsimp; omega)
        rw [hx] at hprod' ⊢
        have hrot : (TauCeti.permCoxeterSystem (r + 5)).wordProd ω' = finRotate (r + 5) := by
          rw [hprod', TauCeti.permCoxeterSystem_simple]
          exact transposition_mul_tPerm_eq_finRotate hr
        have hfin := finRange_unique_isReduced_finRotate (r + 3) ω' hred' hrot
        refine ⟨r + 3, by omega, ?_⟩
        rw [hfin, tCellWord_add_five_top]

private theorem tCellWord_injective :
    ∀ {r : ℕ} (_hr : 4 ≤ r) {a₁ a₂ : ℕ}, a₁ < r - 1 → a₂ < r - 1 →
      tCellWord r a₁ = tCellWord r a₂ → a₁ = a₂
  | 0, hr, _, _, _, _, _ => by omega
  | 1, hr, _, _, _, _, _ => by omega
  | 2, hr, _, _, _, _, _ => by omega
  | 3, hr, _, _, _, _, _ => by omega
  | 4, _, a₁, a₂, ha₁, ha₂, h => by
    rcases a₁ with _ | _ | _ | _ <;> rcases a₂ with _ | _ | _ | _ <;>
      first | rfl | omega | (simp at h)
  | r + 5, hr, a₁, a₂, ha₁, ha₂, h => by
    rw [tCellWord_add_five, tCellWord_add_five] at h
    split_ifs at h with h1 h2
    · omega
    · exfalso
      have hhead := congrArg (Option.map Fin.val ∘ List.head?) h
      simp at hhead
    · exfalso
      have hhead := congrArg (Option.map Fin.val ∘ List.head?) h
      simp at hhead
    · have htail := (List.cons.inj h).2
      have hmap := (List.map_injective_iff.mpr (Fin.succ_injective (n := r + 3))) htail
      exact tCellWord_injective (r := r + 4) (by omega) (by omega) (by omega) hmap

private theorem zCellWord_wordProd_and_isReduced :
    ∀ (r : ℕ) (hr : 4 ≤ r) {a b : ℕ} (_hab : a + b < r - 1),
      (TauCeti.permCoxeterSystem r).IsReduced (zCellWord r a b) ∧
      (TauCeti.permCoxeterSystem r).wordProd (zCellWord r a b) = zPerm r hr
  | 0, hr, _, _, _ => by omega
  | 1, hr, _, _, _ => by omega
  | 2, hr, _, _, _ => by omega
  | 3, hr, _, _, _ => by omega
  | 4, hr, a, b, hab => by
    have hprod : (TauCeti.permCoxeterSystem 4).wordProd (zCellWord 4 a b) = zPerm 4 hr := by
      rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;>
        first
        | omega
        | (ext x; rw [TauCeti.permCoxeterSystem_wordProd, zPerm_val_apply];
            fin_cases x <;> simp [TauCeti.BraidGroup.val_transposition_apply])
    have hlen : (zCellWord 4 a b).length = 5 := by
      rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> first | omega | simp
    refine ⟨?_, hprod⟩
    rw [CoxeterSystem.IsReduced, hprod, length_zPerm hr, hlen]
  | r + 5, hr, a, 0, hab => by
    rw [zCellWord_add_five_zero]
    have hdesc : (TauCeti.permCoxeterSystem (r + 5)).IsLeftDescent (zPerm (r + 5) hr)
        ⟨r + 3, by omega⟩ := (isLeftDescent_zPerm_iff hr).mpr (.inr rfl)
    obtain ⟨ht_red, ht_prod⟩ := tCellWord_wordProd_and_isReduced (r + 5) hr (by omega : a < r + 4)
    refine isReduced_cons_of_isLeftDescent _ hdesc ht_red ?_
    rw [ht_prod, TauCeti.permCoxeterSystem_simple]
    rfl
  | r + 5, hr, a, b + 1, hab => by
    rw [zCellWord_add_five_succ]
    have hdesc : (TauCeti.permCoxeterSystem (r + 5)).IsLeftDescent (zPerm (r + 5) hr)
        ⟨0, by omega⟩ := (isLeftDescent_zPerm_iff hr).mpr (.inl rfl)
    obtain ⟨ih_red, ih_prod⟩ := zCellWord_wordProd_and_isReduced (r + 4) (by omega)
      (by omega : a + b < (r + 4) - 1)
    refine isReduced_cons_of_isLeftDescent _ hdesc ((isReduced_map_succ_iff _).mpr ih_red) ?_
    rw [wordProd_map_succ, ih_prod, TauCeti.permCoxeterSystem_simple]
    exact decomposeFin'Symm_zero_zPerm (n := r + 3) (by omega)

/-- Every `zCellWord r a b` (`a + b < r - 1`) is reduced. -/
theorem isReduced_zCellWord {r : ℕ} (hr : 4 ≤ r) {a b : ℕ} (hab : a + b < r - 1) :
    (TauCeti.permCoxeterSystem r).IsReduced (zCellWord r a b) :=
  (zCellWord_wordProd_and_isReduced r hr hab).1

/-- Every `zCellWord r a b` (`a + b < r - 1`) evaluates to `zPerm r hr`. -/
theorem wordProd_zCellWord {r : ℕ} (hr : 4 ≤ r) {a b : ℕ} (hab : a + b < r - 1) :
    (TauCeti.permCoxeterSystem r).wordProd (zCellWord r a b) = zPerm r hr :=
  (zCellWord_wordProd_and_isReduced r hr hab).2

private theorem wordProd_four_zPerm_mem_iff {b c d e : Fin 3}
    (hprod : (TauCeti.permCoxeterSystem 4).wordProd [0, b, c, d, e] = zPerm 4 (by omega)) :
    (b = 1 ∧ c = 2 ∧ d = 1 ∧ e = 0) ∨
      (b = 2 ∧ c = 1 ∧ d = 2 ∧ e = 0) ∨
      (b = 2 ∧ c = 1 ∧ d = 0 ∧ e = 2) := by
  have h0b : b ≠ 0 := by
    intro hb
    subst hb
    have hlt := (TauCeti.permCoxeterSystem 4).length_wordProd_le [c, d, e]
    have heq : (TauCeti.permCoxeterSystem 4).wordProd [0, 0, c, d, e] =
        (TauCeti.permCoxeterSystem 4).wordProd [c, d, e] := by
      simp [CoxeterSystem.wordProd_cons, ← mul_assoc]
    rw [← heq, hprod, length_zPerm (by omega)] at hlt
    simp at hlt
  have hval := congrArg (fun σ : Equiv.Perm (Fin 4) ↦
    ((σ 0 : ℕ), (σ 1 : ℕ), (σ 2 : ℕ), (σ 3 : ℕ))) hprod
  simp only [TauCeti.permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Equiv.Perm.coe_mul, Function.comp_apply, zPerm_val_apply] at hval
  fin_cases b
  · exact absurd rfl h0b
  · fin_cases c <;> fin_cases d <;> fin_cases e <;>
      simp only [TauCeti.BraidGroup.val_transposition_apply] at hval <;>
      simp_all
  · fin_cases c <;> fin_cases d <;> fin_cases e <;>
      simp only [TauCeti.BraidGroup.val_transposition_apply] at hval <;>
      simp_all

private theorem zCellWord_eq_of_isReduced_four {ω : List (Fin 3)}
    (hred : (TauCeti.permCoxeterSystem 4).IsReduced ω)
    (hprod : (TauCeti.permCoxeterSystem 4).wordProd ω = zPerm 4 (by omega)) :
    ∃ a b : ℕ, a + b < 3 ∧ ω = zCellWord 4 a b := by
  have hlen : ω.length = 5 := by rw [← hred.eq, hprod, length_zPerm (by omega)]
  rcases ω with _ | ⟨x, ω'⟩
  · simp at hlen
  · obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
    rw [isLeftDescent_zPerm_iff (by omega : 4 ≤ 4)] at hdesc
    rcases hdesc with hx0 | hx2
    · have hx : x = 0 := Fin.ext hx0
      subst hx
      rcases ω' with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hlen
      rcases wordProd_four_zPerm_mem_iff hprod with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨0, 2, by omega, rfl⟩
      · exact ⟨0, 1, by omega, rfl⟩
      · exact ⟨1, 1, by omega, rfl⟩
    · have hx : x = 2 := Fin.ext (by omega)
      subst hx
      rw [TauCeti.permCoxeterSystem_simple,
        show (2 : Fin 3) = ⟨4 - 2, by omega⟩ from rfl,
        transposition_mul_zPerm_eq_tPerm (by omega)] at hprod'
      obtain ⟨a, ha, rfl⟩ := tCellWord_eq_of_isReduced_four hred' hprod'
      rcases a with _ | _ | _
      · exact ⟨0, 0, by omega, rfl⟩
      · exact ⟨1, 0, by omega, rfl⟩
      · exact ⟨2, 0, by omega, rfl⟩

private theorem zCellWord_eq_of_isReduced :
    ∀ (r : ℕ) (hr : 4 ≤ r) {ω : List (Fin (r - 1))},
      (TauCeti.permCoxeterSystem r).IsReduced ω →
      (TauCeti.permCoxeterSystem r).wordProd ω = zPerm r hr →
      ∃ a b : ℕ, a + b < r - 1 ∧ ω = zCellWord r a b
  | 0, hr, _, _, _ => by omega
  | 1, hr, _, _, _ => by omega
  | 2, hr, _, _, _ => by omega
  | 3, hr, _, _, _ => by omega
  | 4, _, _, hred, hprod => zCellWord_eq_of_isReduced_four hred hprod
  | r + 5, hr, ω, hred, hprod => by
    rcases ω with _ | ⟨x, ω'⟩
    · exfalso
      have h1 : (zPerm (r + 5) hr 0 : ℕ) = 1 := by
        rw [zPerm_val_apply, Fin.val_zero]
        simp [show 0 + 4 < r + 5 by omega]
      have h0 : ((TauCeti.permCoxeterSystem (r + 5)).wordProd [] 0 : ℕ) = 0 := by simp
      rw [hprod] at h0
      omega
    · obtain ⟨hdesc, hred', hprod'⟩ := isLeftDescent_of_isReduced_cons _ hred hprod
      rw [isLeftDescent_zPerm_iff hr] at hdesc
      rcases hdesc with hx0 | hxtop
      · have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hx0
        rw [hx] at hprod' ⊢
        have hdec : (TauCeti.permCoxeterSystem (r + 5)).wordProd ω' =
            Equiv.Perm.decomposeFin'Symm 0 (zPerm (r + 4) (by omega)) := by
          rw [hprod', TauCeti.permCoxeterSystem_simple,
            decomposeFin'Symm_zero_zPerm (n := r + 3) (by omega)]
        obtain ⟨ω₀, rfl, hred₀, hprod₀⟩ :=
          exists_map_succ_of_isReduced_decomposeFin'Symm_zero ω' _ hred' hdec
        obtain ⟨a, b, hab, rfl⟩ := zCellWord_eq_of_isReduced (r + 4) (by omega) hred₀ hprod₀
        exact ⟨a, b + 1, by omega, rfl⟩
      · have hlt : r + 3 < r + 5 - 1 := by omega
        have hx : x = ⟨r + 3, hlt⟩ := Fin.ext (by dsimp; omega)
        rw [hx] at hprod' ⊢
        have ht : (TauCeti.permCoxeterSystem (r + 5)).wordProd ω' = tPerm (r + 5) hr := by
          rw [hprod', TauCeti.permCoxeterSystem_simple]
          rfl
        obtain ⟨a, ha, rfl⟩ := tCellWord_eq_of_isReduced (r + 5) hr hred' ht
        exact ⟨a, 0, by omega, rfl⟩

private theorem zCellWord_injective :
    ∀ {r : ℕ} (_hr : 4 ≤ r) {a₁ b₁ a₂ b₂ : ℕ}, a₁ + b₁ < r - 1 → a₂ + b₂ < r - 1 →
      zCellWord r a₁ b₁ = zCellWord r a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | 0, hr, _, _, _, _, _, _, _ => by omega
  | 1, hr, _, _, _, _, _, _, _ => by omega
  | 2, hr, _, _, _, _, _, _, _ => by omega
  | 3, hr, _, _, _, _, _, _, _ => by omega
  | 4, _, a₁, b₁, a₂, b₂, hab₁, hab₂, h => by
    rcases a₁ with _ | _ | _ | _ <;> rcases b₁ with _ | _ | _ | _ <;>
      rcases a₂ with _ | _ | _ | _ <;> rcases b₂ with _ | _ | _ | _ <;>
      first | exact ⟨rfl, rfl⟩ | omega | (simp at h)
  | r + 5, hr, a₁, 0, a₂, 0, hab₁, hab₂, h => by
    rw [zCellWord_add_five_zero, zCellWord_add_five_zero] at h
    have htail := (List.cons.inj h).2
    exact ⟨tCellWord_injective hr (by omega) (by omega) htail, rfl⟩
  | r + 5, hr, a₁, 0, a₂, b₂ + 1, _, _, h => by
    exfalso
    rw [zCellWord_add_five_zero, zCellWord_add_five_succ] at h
    have hhead := congrArg (Option.map Fin.val ∘ List.head?) h
    simp at hhead
  | r + 5, hr, a₁, b₁ + 1, a₂, 0, _, _, h => by
    exfalso
    rw [zCellWord_add_five_succ, zCellWord_add_five_zero] at h
    have hhead := congrArg (Option.map Fin.val ∘ List.head?) h
    simp at hhead
  | r + 5, hr, a₁, b₁ + 1, a₂, b₂ + 1, hab₁, hab₂, h => by
    rw [zCellWord_add_five_succ, zCellWord_add_five_succ] at h
    have htail := (List.cons.inj h).2
    have hmap := (List.map_injective_iff.mpr (Fin.succ_injective (n := r + 3))) htail
    obtain ⟨ha, hb⟩ := zCellWord_injective (r := r + 4) (by omega) (by omega) (by omega) hmap
    exact ⟨ha, congrArg Nat.succ hb⟩

/-- Every reduced word for `zPerm r hr` (`r ≥ 4`) is uniquely `zCellWord r c.1.1 c.1.2` for a cell
`c ∈ YoungDiagram.staircase (r - 1)`. -/
theorem mem_reducedWords_zPerm_iff_exists_zCellWord {r : ℕ} (hr : 4 ≤ r)
    {ω : List (Fin (r - 1))} :
    ((TauCeti.permCoxeterSystem r).IsReduced ω ∧
      (TauCeti.permCoxeterSystem r).wordProd ω = zPerm r hr) ↔
      ∃! c : YoungDiagram.staircase (r - 1), ω = zCellWord r c.1.1 c.1.2 := by
  constructor
  · rintro ⟨hred, hprod⟩
    obtain ⟨a, b, hab, rfl⟩ := zCellWord_eq_of_isReduced r hr hred hprod
    refine ⟨⟨(a, b), mem_staircase_iff.mpr hab⟩, rfl, ?_⟩
    rintro ⟨⟨a', b'⟩, hc'⟩ h'
    have hab' : a' + b' < r - 1 := mem_staircase_iff.mp hc'
    obtain ⟨rfl, rfl⟩ := zCellWord_injective hr hab' hab h'.symm
    rfl
  · rintro ⟨⟨⟨a, b⟩, hc⟩, rfl, -⟩
    exact zCellWord_wordProd_and_isReduced r hr (mem_staircase_iff.mp hc)

/-- Canonical `Equiv` between `(TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr)` (`r ≥ 4`)
and cells of `YoungDiagram.staircase (r - 1)`. -/
noncomputable def reducedWordsZPermEquivStaircase {r : ℕ} (hr : 4 ≤ r) :
    (TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr) ≃
      YoungDiagram.staircase (r - 1) :=
  (Equiv.ofBijective
    (fun c : YoungDiagram.staircase (r - 1) ↦
      (⟨zCellWord r c.1.1 c.1.2,
        isReduced_zCellWord hr (mem_staircase_iff.mp c.2),
        wordProd_zCellWord hr (mem_staircase_iff.mp c.2)⟩ :
        (TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr)))
    ⟨fun ⟨⟨a₁, b₁⟩, hc₁⟩ ⟨⟨a₂, b₂⟩, hc₂⟩ h ↦ by
      have heq := congrArg Subtype.val h
      obtain ⟨rfl, rfl⟩ := zCellWord_injective hr (mem_staircase_iff.mp hc₁)
        (mem_staircase_iff.mp hc₂) heq
      rfl,
    fun ⟨ω, hred, hprod⟩ ↦ by
      obtain ⟨c, hc, -⟩ := (mem_reducedWords_zPerm_iff_exists_zCellWord hr).mp ⟨hred, hprod⟩
      exact ⟨c, Subtype.ext hc.symm⟩⟩).symm

/-- For every `r ≥ 4`, the number of reduced words of `zPerm r hr` equals
`((TauCeti.permCoxeterSystem r).length (zPerm r hr) - 1).choose 2 = r.choose 2`. -/
theorem card_reducedWords_zPerm {r : ℕ} (hr : 4 ≤ r) :
    Nat.card ((TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr)) =
      ((TauCeti.permCoxeterSystem r).length (zPerm r hr) - 1).choose 2 := by
  rw [Nat.card_congr (reducedWordsZPermEquivStaircase hr), Nat.card_eq_fintype_card,
    card_verts_staircaseGraph, triangularNumber_def, length_zPerm hr]
  congr 1
  omega

private theorem exists_map_succ_of_forall_ne_zero {n : ℕ} :
    ∀ l : List (Fin (n + 1)), (∀ x ∈ l, x ≠ 0) → ∃ l₀ : List (Fin n), l = l₀.map Fin.succ
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨x₀, rfl⟩ := Fin.eq_succ_of_ne_zero (h x (List.mem_cons_self))
    obtain ⟨l₀, rfl⟩ :=
      exists_map_succ_of_forall_ne_zero l (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    exact ⟨x₀ :: l₀, rfl⟩

private theorem mem_braidWord_coxeterMatrixA {m : ℕ} (i j : Fin m) :
    i ∈ CoxeterSystem.braidWord (CoxeterMatrix.A m) i j ∧
      j ∈ CoxeterSystem.braidWord (CoxeterMatrix.A m) i j := by
  have hm : CoxeterMatrix.A m i j = 1 ∨ CoxeterMatrix.A m i j = 2 ∨ CoxeterMatrix.A m i j = 3 := by
    rw [TauCeti.coxeterMatrixA_apply]
    split_ifs <;> simp_all
  rcases hm with hm1 | hm2 | hm3
  · have hij : i = j := by
      rw [TauCeti.coxeterMatrixA_apply] at hm1
      split_ifs at hm1 with h
      · exact h
      · omega
      · omega
    subst hij
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord]
  · simp [CoxeterSystem.braidWord, hm2, CoxeterSystem.alternatingWord]
  · simp [CoxeterSystem.braidWord, hm3, CoxeterSystem.alternatingWord]

private theorem alternatingWord_map_succ {n : ℕ} (k : ℕ) (i j : Fin n) :
    (CoxeterSystem.alternatingWord i j k).map Fin.succ =
      CoxeterSystem.alternatingWord i.succ j.succ k := by
  induction k generalizing i j with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ k ih =>
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.map_append,
      List.map_singleton]
    rw [ih j i]

private theorem braidWord_coxeterMatrixA_map_succ {n : ℕ} (i j : Fin n) :
    (CoxeterSystem.braidWord (CoxeterMatrix.A n) i j).map Fin.succ =
      CoxeterSystem.braidWord (CoxeterMatrix.A (n + 1)) i.succ j.succ := by
  have hM : CoxeterMatrix.A (n + 1) i.succ j.succ = CoxeterMatrix.A n i j := by
    simp only [TauCeti.coxeterMatrixA_apply, Fin.succ_inj, Fin.val_succ]
    split_ifs <;> omega
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM]
  exact alternatingWord_map_succ (CoxeterMatrix.A n i j) i j

private theorem isBraidMove_iff_exists {B : Type*} {M : CoxeterMatrix B} {u v : List B} :
    CoxeterSystem.IsBraidMove M u v ↔
      ∃ pre suf i j,
        u = pre ++ CoxeterSystem.braidWord M i j ++ suf ∧
          v = pre ++ CoxeterSystem.braidWord M j i ++ suf :=
  ⟨fun h ↦ by cases h; exact ⟨_, _, _, _, rfl, rfl⟩,
    by rintro ⟨pre, suf, i, j, rfl, rfl⟩; exact .mk pre suf i j⟩

private theorem isBraidMove_map_succ_iff {n : ℕ} {w₁ w₂ : List (Fin n)} :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A (n + 1)) (w₁.map Fin.succ) (w₂.map Fin.succ) ↔
      CoxeterSystem.IsBraidMove (CoxeterMatrix.A n) w₁ w₂ := by
  constructor
  · intro h
    obtain ⟨pre, suf, i, j, h1, h2⟩ := isBraidMove_iff_exists.mp h
    have hne0 : ∀ x ∈ pre ++ CoxeterSystem.braidWord (CoxeterMatrix.A (n + 1)) i j ++ suf,
        x ≠ 0 := by
      intro x hx
      rw [← h1, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact Fin.succ_ne_zero y
    obtain ⟨pre₀, rfl⟩ := exists_map_succ_of_forall_ne_zero pre fun x hx ↦
      hne0 x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx))))
    obtain ⟨suf₀, rfl⟩ := exists_map_succ_of_forall_ne_zero suf fun x hx ↦
      hne0 x (List.mem_append.mpr (.inr hx))
    have hi : i ≠ 0 := hne0 i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (mem_braidWord_coxeterMatrixA i j).1))))
    have hj : j ≠ 0 := hne0 j (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (mem_braidWord_coxeterMatrixA i j).2))))
    obtain ⟨i₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    rw [← braidWord_coxeterMatrixA_map_succ, ← List.map_append, ← List.map_append] at h1
    rw [← braidWord_coxeterMatrixA_map_succ, ← List.map_append, ← List.map_append] at h2
    have hw₁ := (List.map_injective_iff.mpr (Fin.succ_injective (n := n))) h1
    have hw₂ := (List.map_injective_iff.mpr (Fin.succ_injective (n := n))) h2
    rw [hw₁, hw₂]
    exact CoxeterSystem.IsBraidMove.mk pre₀ suf₀ i₀ j₀
  · intro h
    obtain ⟨pre, suf, i, j, rfl, rfl⟩ := isBraidMove_iff_exists.mp h
    simpa only [List.map_append, braidWord_coxeterMatrixA_map_succ] using
      CoxeterSystem.IsBraidMove.mk (M := CoxeterMatrix.A (n + 1))
        (pre.map Fin.succ) (suf.map Fin.succ) i.succ j.succ

private theorem head?_braidWord_coxeterMatrixA {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (CoxeterSystem.braidWord (CoxeterMatrix.A m) i j).head? ≠
      (CoxeterSystem.braidWord (CoxeterMatrix.A m) j i).head? := by
  have hm : CoxeterMatrix.A m i j = 2 ∨ CoxeterMatrix.A m i j = 3 := by
    rw [TauCeti.coxeterMatrixA_apply]
    split_ifs <;> simp_all
  rcases hm with hm2 | hm3
  · have hm2' : CoxeterMatrix.A m j i = 2 := by rw [CoxeterMatrix.symmetric]; exact hm2
    simp only [CoxeterSystem.braidWord, hm2, hm2', CoxeterSystem.alternatingWord,
      List.concat_eq_append, List.nil_append, List.singleton_append, List.head?_cons, ne_eq,
      Option.some.injEq]
    exact hij
  · have hm3' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm3
    simp only [CoxeterSystem.braidWord, hm3, hm3', CoxeterSystem.alternatingWord,
      List.concat_eq_append, List.nil_append, List.cons_append, List.head?_cons, ne_eq,
      Option.some.injEq]
    exact hij.symm

private theorem isBraidMove_cons_same_iff {m : ℕ} {a : Fin m} {w₁ w₂ : List (Fin m)}
    (hne : w₁ ≠ w₂) :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A m) (a :: w₁) (a :: w₂) ↔
      CoxeterSystem.IsBraidMove (CoxeterMatrix.A m) w₁ w₂ := by
  constructor
  · intro h
    obtain ⟨pre, suf, i, j, h1, h2⟩ := isBraidMove_iff_exists.mp h
    rcases pre with _ | ⟨b, pre'⟩
    · exfalso
      have hij : i ≠ j := by
        intro hij
        subst hij
        exact hne (List.cons.inj (h1.trans h2.symm)).2
      have hhead1 := congrArg List.head? h1
      have hhead2 := congrArg List.head? h2
      have hne1 : CoxeterSystem.braidWord (CoxeterMatrix.A m) i j ≠ [] :=
        List.ne_nil_of_mem (mem_braidWord_coxeterMatrixA i j).1
      have hne2 : CoxeterSystem.braidWord (CoxeterMatrix.A m) j i ≠ [] :=
        List.ne_nil_of_mem (mem_braidWord_coxeterMatrixA j i).1
      rw [List.nil_append, List.head?_append_of_ne_nil _ hne1] at hhead1
      rw [List.nil_append, List.head?_append_of_ne_nil _ hne2] at hhead2
      exact head?_braidWord_coxeterMatrixA hij (hhead1.symm.trans hhead2)
    · rw [List.cons_append, List.cons_append] at h1 h2
      rw [(List.cons.inj h1).2, (List.cons.inj h2).2]
      exact CoxeterSystem.IsBraidMove.mk pre' suf i j
  · exact CoxeterSystem.IsBraidMove.append_left [a]

private theorem isBraidMove_cons_comm_iff {m : ℕ} {b₁ b₂ : Fin m}
    (hdist : (b₁ : ℕ) + 2 ≤ b₂ ∨ (b₂ : ℕ) + 2 ≤ b₁) {w₁ w₂ : List (Fin m)} :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A m) (b₁ :: w₁) (b₂ :: w₂) ↔
      ∃ suf : List (Fin m), w₁ = b₂ :: suf ∧ w₂ = b₁ :: suf := by
  constructor
  · intro h
    obtain ⟨pre, suf, i, j, h1, h2⟩ := isBraidMove_iff_exists.mp h
    rcases pre with _ | ⟨b, pre'⟩
    · have hij : i ≠ j := by
        intro hij
        subst hij
        have hhead := congrArg List.head? (h1.trans h2.symm)
        simp only [List.head?_cons, Option.some.injEq] at hhead
        omega
      have hm : CoxeterMatrix.A m i j = 2 ∨ CoxeterMatrix.A m i j = 3 := by
        rw [TauCeti.coxeterMatrixA_apply]
        split_ifs <;> simp_all
      rcases hm with hm2 | hm3
      · have hm2' : CoxeterMatrix.A m j i = 2 := by rw [CoxeterMatrix.symmetric]; exact hm2
        simp only [List.nil_append, CoxeterSystem.braidWord, hm2, hm2',
          CoxeterSystem.alternatingWord, List.concat_eq_append, List.cons_append] at h1 h2
        rcases List.cons.inj h1 with ⟨rfl, hw1⟩
        rcases List.cons.inj h2 with ⟨rfl, hw2⟩
        exact ⟨suf, hw1, hw2⟩
      · have hm3' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm3
        have hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
          rw [TauCeti.coxeterMatrixA_apply] at hm3
          split_ifs at hm3 with _ h3
          · omega
          · exact h3.symm
          · omega
        simp only [List.nil_append, CoxeterSystem.braidWord, hm3, hm3',
          CoxeterSystem.alternatingWord, List.concat_eq_append, List.cons_append] at h1 h2
        rcases List.cons.inj h1 with ⟨rfl, _⟩
        rcases List.cons.inj h2 with ⟨rfl, _⟩
        omega
    · exfalso
      rw [List.cons_append, List.cons_append] at h1 h2
      have hb1 := (List.cons.inj h1).1
      have hb2 := (List.cons.inj h2).1
      omega
  · rintro ⟨suf, rfl, rfl⟩
    have hm : CoxeterMatrix.A m b₁ b₂ = 2 := TauCeti.coxeterMatrixA_eq_two hdist
    have hm' : CoxeterMatrix.A m b₂ b₁ = 2 := by rw [CoxeterMatrix.symmetric]; exact hm
    have hw : CoxeterSystem.IsBraidMove (CoxeterMatrix.A m)
        ([] ++ CoxeterSystem.braidWord (CoxeterMatrix.A m) b₁ b₂ ++ suf)
        ([] ++ CoxeterSystem.braidWord (CoxeterMatrix.A m) b₂ b₁ ++ suf) :=
      CoxeterSystem.IsBraidMove.mk [] suf b₁ b₂
    simpa only [List.nil_append, CoxeterSystem.braidWord, hm, hm',
      CoxeterSystem.alternatingWord, List.concat_eq_append, List.singleton_append,
      List.cons_append] using hw

private def isBraidMove3 : List (Fin 3) → List (Fin 3) → Bool
  | a :: u, b :: v =>
    (a == b && isBraidMove3 u v) ||
      ((List.take 2 (a :: u) == [0, 2] && List.take 2 (b :: v) == [2, 0] ||
        List.take 2 (a :: u) == [2, 0] && List.take 2 (b :: v) == [0, 2]) &&
        List.drop 2 (a :: u) == List.drop 2 (b :: v)) ||
      ((List.take 3 (a :: u) == [1, 0, 1] && List.take 3 (b :: v) == [0, 1, 0] ||
        List.take 3 (a :: u) == [0, 1, 0] && List.take 3 (b :: v) == [1, 0, 1] ||
        List.take 3 (a :: u) == [2, 1, 2] && List.take 3 (b :: v) == [1, 2, 1] ||
        List.take 3 (a :: u) == [1, 2, 1] && List.take 3 (b :: v) == [2, 1, 2]) &&
        List.drop 3 (a :: u) == List.drop 3 (b :: v))
  | _, _ => false

private theorem isBraidMove3_of_isBraidMove :
    ∀ {u v : List (Fin 3)}, u ≠ v →
      CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3) u v → isBraidMove3 u v = true := by
  intro u v hne hmove
  obtain ⟨pre, suf, i, j, rfl, rfl⟩ := isBraidMove_iff_exists.mp hmove
  induction pre with
  | nil =>
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · exact absurd rfl hne
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · simp [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_apply,
        CoxeterSystem.alternatingWord, isBraidMove3]
    · exact absurd rfl hne
  | cons c pre' ih =>
    have ih' : isBraidMove3
        (pre' ++ (CoxeterSystem.braidWord (CoxeterMatrix.A 3) i j ++ suf))
        (pre' ++ (CoxeterSystem.braidWord (CoxeterMatrix.A 3) j i ++ suf)) = true := by
      simpa only [List.append_assoc] using
        ih (fun heq ↦ hne (congrArg (c :: ·) heq)) (.mk pre' suf i j)
    simp only [List.cons_append, List.append_assoc]
    rw [isBraidMove3, ih']
    simp

private theorem isBraidMove_of_isBraidMove3 :
    ∀ {u v : List (Fin 3)}, isBraidMove3 u v = true →
      CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3) u v
  | [], v, h => by rcases v with _ | ⟨_, _⟩ <;> simp [isBraidMove3] at h
  | _ :: _, [], h => by simp [isBraidMove3] at h
  | a :: u, b :: v, h => by
    simp only [isBraidMove3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, hrec⟩ | ⟨h2, hd2⟩) | ⟨h3, hd3⟩
    · exact CoxeterSystem.IsBraidMove.append_left [a] (isBraidMove_of_isBraidMove3 hrec)
    · have hmk : ∀ {i j : Fin 3}, CoxeterMatrix.A 3 i j = 2 →
          List.take 2 (a :: u) = [i, j] → List.take 2 (b :: v) = [j, i] →
          CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3) (a :: u) (b :: v) := by
        intro i j hM hu hv
        have hM' : CoxeterMatrix.A 3 j i = 2 := by rw [CoxeterMatrix.symmetric]; exact hM
        have hw := CoxeterSystem.IsBraidMove.mk (M := CoxeterMatrix.A 3) []
          (List.drop 2 (a :: u)) i j
        rw [List.nil_append, CoxeterSystem.braidWord, hM, CoxeterSystem.braidWord, hM',
          CoxeterSystem.alternatingWord, CoxeterSystem.alternatingWord] at hw
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
          List.singleton_append] at hw
        convert hw using 1
        · rw [← List.take_append_drop 2 (a :: u), hu]; simp
        · rw [← List.take_append_drop 2 (b :: v), hv, hd2]
      rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hmk (TauCeti.coxeterMatrixA_eq_two (by decide)) hu hv
      · exact hmk (TauCeti.coxeterMatrixA_eq_two (by decide)) hu hv
    · have hmk3 : ∀ {i j : Fin 3}, CoxeterMatrix.A 3 i j = 3 →
          List.take 3 (a :: u) = [j, i, j] → List.take 3 (b :: v) = [i, j, i] →
          CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3) (a :: u) (b :: v) := by
        intro i j hM hu hv
        have hM' : CoxeterMatrix.A 3 j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hM
        have hw := CoxeterSystem.IsBraidMove.mk (M := CoxeterMatrix.A 3) []
          (List.drop 3 (a :: u)) i j
        rw [List.nil_append, CoxeterSystem.braidWord, hM, CoxeterSystem.braidWord, hM',
          CoxeterSystem.alternatingWord, CoxeterSystem.alternatingWord] at hw
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
          List.cons_append] at hw
        convert hw using 1
        · rw [← List.take_append_drop 3 (a :: u), hu]; simp
        · rw [← List.take_append_drop 3 (b :: v), hv, hd3]; simp
      rcases h3 with ((⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩
      · exact hmk3 (TauCeti.coxeterMatrixA_eq_three (by decide)) hu hv
      · exact hmk3 (TauCeti.coxeterMatrixA_eq_three (by decide)) hu hv
      · exact hmk3 (TauCeti.coxeterMatrixA_eq_three (by decide)) hu hv
      · exact hmk3 (TauCeti.coxeterMatrixA_eq_three (by decide)) hu hv

private theorem isBraidMove3_iff {u v : List (Fin 3)} (hne : u ≠ v) :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3) u v ↔ isBraidMove3 u v = true :=
  ⟨isBraidMove3_of_isBraidMove hne, isBraidMove_of_isBraidMove3⟩

private theorem tCellWord_adj_top_iff {r a₂ : ℕ} (ha₂ : a₂ < r + 4) (h2 : a₂ ≠ r + 3) :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
      (⟨r + 2, by omega⟩ :: List.finRange (r + 4))
      (⟨0, by omega⟩ :: (tCellWord (r + 4) a₂).map Fin.succ) ↔ a₂ = r + 2 := by
  have hcomm := fun {w₁ w₂} ↦ isBraidMove_cons_comm_iff (m := r + 4)
    (b₁ := (⟨r + 2, by omega⟩ : Fin (r + 4))) (b₂ := ⟨0, by omega⟩) (Or.inr (by simp))
    (w₁ := w₁) (w₂ := w₂)
  constructor
  · intro hmove
    obtain ⟨suf, hs1, hs2⟩ := hcomm.mp hmove
    have hsuf : suf = (List.finRange (r + 3)).map Fin.succ := by
      rw [List.finRange_succ] at hs1
      exact (List.cons.inj hs1).2.symm
    have hcell2 : tCellWord (r + 4) a₂ = ⟨r + 1, by omega⟩ :: List.finRange (r + 3) := by
      refine (List.map_injective_iff.mpr (Fin.succ_injective (n := r + 3))) ?_
      simpa [Fin.succ_mk, hsuf] using hs2
    have heq : tCellWord (r + 4) a₂ = tCellWord (r + 4) (r + 2) := by
      rcases r with _ | r'
      · exact hcell2.trans (by simp [List.finRange_succ] :
          tCellWord 4 2 = (1 : Fin 3) :: List.finRange 3).symm
      · exact hcell2.trans (tCellWord_add_five_top r').symm
    exact tCellWord_injective (r := r + 4) (by omega) (by omega) (by omega) heq
  · rintro rfl
    refine hcomm.mpr ⟨(List.finRange (r + 3)).map Fin.succ, ?_, ?_⟩
    · rw [List.finRange_succ]; rfl
    · have hcell2 : tCellWord (r + 4) (r + 2) = ⟨r + 1, by omega⟩ :: List.finRange (r + 3) := by
        rcases r with _ | r'
        · simp [List.finRange_succ]
        · exact tCellWord_add_five_top r'
      rw [hcell2, List.map_cons]; rfl

private theorem tCellWord_adj_iff :
    ∀ (r : ℕ) (_hr : 4 ≤ r) (a₁ a₂ : ℕ) (_ha₁ : a₁ < r - 1) (_ha₂ : a₂ < r - 1),
      (a₁ ≠ a₂ ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r - 1))
        (tCellWord r a₁) (tCellWord r a₂)) ↔
        (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁)
  | 0, hr, _, _, _, _ => by omega
  | 1, hr, _, _, _, _ => by omega
  | 2, hr, _, _, _, _ => by omega
  | 3, hr, _, _, _, _ => by omega
  | 4, _, a₁, a₂, ha₁, ha₂ => by
    have ha₁' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have ha₂' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    change (a₁ ≠ a₂ ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3)
      (tCellWord 4 a₁) (tCellWord 4 a₂)) ↔ (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁)
    rcases ha₁' with rfl | rfl | rfl <;> rcases ha₂' with rfl | rfl | rfl
    all_goals
      first
      | (simp; done)
      | (rw [and_congr_right fun _ ↦ isBraidMove3_iff (by decide)]; simp [isBraidMove3])
  | r + 5, hr, a₁, a₂, ha₁, ha₂ => by
    rw [tCellWord_add_five, tCellWord_add_five]
    by_cases h1 : a₁ = r + 3 <;> by_cases h2 : a₂ = r + 3
    · subst h1; subst h2; simp
    · subst h1
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      change (r + 3 ≠ a₂ ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4)) _ _) ↔ _
      rw [and_iff_right (Ne.symm h2), tCellWord_adj_top_iff (by omega) h2]
      omega
    · subst h2
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      change (a₁ ≠ r + 3 ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4)) _ _) ↔ _
      rw [and_iff_right h1,
        show (CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4)) _ _) ↔
          CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
            (⟨r + 2, by omega⟩ :: List.finRange (r + 4))
            (⟨0, by omega⟩ :: (tCellWord (r + 4) a₁).map Fin.succ) from
          ⟨CoxeterSystem.IsBraidMove.symm, CoxeterSystem.IsBraidMove.symm⟩,
        tCellWord_adj_top_iff (by omega) h1]
      omega
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, ne_eq]
      by_cases ha_eq : a₁ = a₂
      · subst ha_eq; simp
      · have hmap_ne : (tCellWord (r + 4) a₁).map Fin.succ ≠ (tCellWord (r + 4) a₂).map Fin.succ :=
          fun h ↦ ha_eq (tCellWord_injective (r := r + 4) (by omega) (by omega) (by omega)
            ((List.map_injective_iff.mpr (Fin.succ_injective (n := r + 3))) h))
        have hmove : CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 5 - 1))
            (⟨0, by omega⟩ :: (tCellWord (r + 4) a₁).map Fin.succ)
            (⟨0, by omega⟩ :: (tCellWord (r + 4) a₂).map Fin.succ) ↔
            CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4 - 1))
              (tCellWord (r + 4) a₁) (tCellWord (r + 4) a₂) :=
          (isBraidMove_cons_same_iff (m := r + 4) (a := (0 : Fin (r + 4))) hmap_ne).trans
            (isBraidMove_map_succ_iff (n := r + 3))
        rw [and_congr_right (fun _ ↦ hmove)]
        exact tCellWord_adj_iff (r + 4) (by omega) a₁ a₂ (by omega) (by omega)

private theorem zCellWord_adj_four_iff {a₁ b₁ a₂ b₂ : ℕ} (hab₁ : a₁ + b₁ < 3)
    (hab₂ : a₂ + b₂ < 3) :
    ((a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A 3)
      (zCellWord 4 a₁ b₁) (zCellWord 4 a₂ b₂)) ↔
      ((a₁ : ℤ) - a₂).natAbs + ((b₁ : ℤ) - b₂).natAbs = 1 := by
  have ha₁ : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
  have hb₁ : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
  have ha₂ : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
  have hb₂ : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 := by omega
  rcases ha₁ with rfl | rfl | rfl <;> rcases hb₁ with rfl | rfl | rfl <;>
    rcases ha₂ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl <;>
    try omega
  all_goals
    first
    | (simp; done)
    | (rw [and_congr_right fun _ ↦ isBraidMove3_iff (by decide)]; simp [isBraidMove3])

private theorem zCellWord_adj_zero_succ_iff {r a₁ a₂ b₂ : ℕ} (hab₁ : a₁ < r + 4)
    (hab₂ : a₂ + (b₂ + 1) < r + 4) :
    CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
      (zCellWord (r + 5) a₁ 0) (zCellWord (r + 5) a₂ (b₂ + 1)) ↔
      a₁ = a₂ ∧ b₂ = 0 := by
  rw [zCellWord_add_five_zero, zCellWord_add_five_succ]
  have hcomm := fun {w₁ w₂} ↦ isBraidMove_cons_comm_iff (m := r + 4)
    (b₁ := (⟨r + 3, by omega⟩ : Fin (r + 4))) (b₂ := ⟨0, by omega⟩) (Or.inr (by simp))
    (w₁ := w₁) (w₂ := w₂)
  constructor
  · intro hmove
    obtain ⟨suf, hs1, hs2⟩ := hcomm.mp hmove
    have ha1_lt : a₁ < r + 3 := by
      by_contra hnot
      have ha1_eq : a₁ = r + 3 := by omega
      subst ha1_eq
      have hhead : (tCellWord (r + 5) (r + 3)).head? = some ⟨r + 2, by omega⟩ := by
        rw [tCellWord_add_five_top, List.head?_cons]
      rw [hs1, List.head?_cons] at hhead
      have hval := congrArg (Option.map Fin.val) hhead
      simp at hval
    have hs1' : (tCellWord (r + 4) a₁).map Fin.succ = suf := by
      rw [tCellWord_add_five_of_ne r (a := a₁) (by omega)] at hs1
      exact (List.cons.inj hs1).2
    rcases r with _ | r'
    · have ha1' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
      have ha2' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
      have hb2' : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 := by omega
      rw [← hs1'] at hs2
      rcases ha1' with rfl | rfl | rfl <;> rcases ha2' with rfl | rfl | rfl <;>
        rcases hb2' with rfl | rfl | rfl <;>
        first | (exfalso; revert hab₂; decide) | (simp; done) | (simp at hs2)
    · have hb2_eq : b₂ = 0 := by
        rcases b₂ with _ | b₂'
        · rfl
        · exfalso
          rw [zCellWord_add_five_succ, List.map_cons] at hs2
          have hval := congrArg Fin.val (List.cons.inj hs2).1
          simp only [Fin.val_succ] at hval; omega
      subst hb2_eq
      rw [zCellWord_add_five_zero, List.map_cons] at hs2
      have heq : tCellWord (r' + 5) a₁ = tCellWord (r' + 5) a₂ :=
        (List.map_injective_iff.mpr (Fin.succ_injective (n := r' + 4)))
          (hs1'.trans (List.cons.inj hs2).2.symm)
      exact ⟨tCellWord_injective (r := r' + 5) (by omega) (by omega) (by omega) heq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases r with _ | r'
    · have ha1' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
      rcases ha1' with rfl | rfl | rfl
      · exact hcomm.mpr ⟨(tCellWord 4 0).map Fin.succ,
          tCellWord_add_five_of_ne 0 (by omega), by simp⟩
      · exact hcomm.mpr ⟨(tCellWord 4 1).map Fin.succ,
          tCellWord_add_five_of_ne 0 (by omega), by simp⟩
      · exact hcomm.mpr ⟨(tCellWord 4 2).map Fin.succ,
          tCellWord_add_five_of_ne 0 (by omega), by simp⟩
    · refine hcomm.mpr ⟨(tCellWord (r' + 5) a₁).map Fin.succ,
        tCellWord_add_five_of_ne (r' + 1) (by omega), ?_⟩
      rw [zCellWord_add_five_zero, List.map_cons]; rfl

private theorem zCellWord_adj_iff :
    ∀ (r : ℕ) (_hr : 4 ≤ r) (a₁ b₁ a₂ b₂ : ℕ) (_hab₁ : a₁ + b₁ < r - 1) (_hab₂ : a₂ + b₂ < r - 1),
      ((a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r - 1))
        (zCellWord r a₁ b₁) (zCellWord r a₂ b₂)) ↔
        ((a₁ : ℤ) - a₂).natAbs + ((b₁ : ℤ) - b₂).natAbs = 1
  | 0, hr, _, _, _, _, _, _ => by omega
  | 1, hr, _, _, _, _, _, _ => by omega
  | 2, hr, _, _, _, _, _, _ => by omega
  | 3, hr, _, _, _, _, _, _ => by omega
  | 4, _, a₁, b₁, a₂, b₂, hab₁, hab₂ => zCellWord_adj_four_iff hab₁ hab₂
  | r + 5, hr, a₁, 0, a₂, 0, hab₁, hab₂ => by
    rw [zCellWord_add_five_zero, zCellWord_add_five_zero]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · have hne : tCellWord (r + 5) a₁ ≠ tCellWord (r + 5) a₂ :=
        fun h ↦ ha (tCellWord_injective hr (by omega) (by omega) h)
      have hsame := isBraidMove_cons_same_iff (a := (⟨r + 3, by omega⟩ : Fin (r + 4))) hne
      have ht := tCellWord_adj_iff (r + 5) hr a₁ a₂ (by omega) (by omega)
      simp only [Nat.cast_zero, sub_self, Int.natAbs_zero, add_zero, ne_eq] at ht ⊢
      exact ⟨fun h ↦ by rcases ht.mp ⟨ha, hsame.mp h.2⟩ with hlt | hgt <;> omega,
        fun _ ↦ ⟨.inl ha, hsame.mpr (ht.mpr (by omega)).2⟩⟩
  | r + 5, _, a₁, 0, a₂, b₂ + 1, hab₁, hab₂ => by
    change ((a₁ ≠ a₂ ∨ 0 ≠ b₂ + 1) ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
      (zCellWord (r + 5) a₁ 0) (zCellWord (r + 5) a₂ (b₂ + 1))) ↔ _
    rw [and_iff_right (.inr (Nat.zero_ne_add_one b₂)),
      zCellWord_adj_zero_succ_iff (by omega) (by omega)]
    omega
  | r + 5, _, a₁, b₁ + 1, a₂, 0, hab₁, hab₂ => by
    change ((a₁ ≠ a₂ ∨ b₁ + 1 ≠ 0) ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
      (zCellWord (r + 5) a₁ (b₁ + 1)) (zCellWord (r + 5) a₂ 0)) ↔ _
    rw [and_iff_right (.inr (Nat.add_one_ne_zero b₁)),
      show CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
          (zCellWord (r + 5) a₁ (b₁ + 1)) (zCellWord (r + 5) a₂ 0) ↔
        CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4))
          (zCellWord (r + 5) a₂ 0) (zCellWord (r + 5) a₁ (b₁ + 1)) from
        ⟨CoxeterSystem.IsBraidMove.symm, CoxeterSystem.IsBraidMove.symm⟩,
      zCellWord_adj_zero_succ_iff (by omega) (by omega)]
    omega
  | r + 5, hr, a₁, b₁ + 1, a₂, b₂ + 1, hab₁, hab₂ => by
    rw [zCellWord_add_five_succ, zCellWord_add_five_succ]
    by_cases hpair : a₁ = a₂ ∧ b₁ = b₂
    · rcases hpair with ⟨rfl, rfl⟩; simp
    · have hmap_ne : (zCellWord (r + 4) a₁ b₁).map Fin.succ ≠
          (zCellWord (r + 4) a₂ b₂).map Fin.succ :=
        fun h ↦ hpair (zCellWord_injective (r := r + 4) (by omega) (by omega) (by omega)
          ((List.map_injective_iff.mpr (Fin.succ_injective (n := r + 3))) h))
      have hne_or : (a₁ ≠ a₂ ∨ b₁ + 1 ≠ b₂ + 1) ↔ (a₁ ≠ a₂ ∨ b₁ ≠ b₂) := by omega
      have hmove : CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 5 - 1))
          (⟨0, by omega⟩ :: (zCellWord (r + 4) a₁ b₁).map Fin.succ)
          (⟨0, by omega⟩ :: (zCellWord (r + 4) a₂ b₂).map Fin.succ) ↔
          CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r + 4 - 1))
            (zCellWord (r + 4) a₁ b₁) (zCellWord (r + 4) a₂ b₂) :=
        (isBraidMove_cons_same_iff (m := r + 4) (a := (0 : Fin (r + 4))) hmap_ne).trans
          (isBraidMove_map_succ_iff (n := r + 3))
      rw [hne_or, and_congr_right (fun _ ↦ hmove),
        zCellWord_adj_iff (r + 4) (by omega) a₁ b₁ a₂ b₂ (by omega) (by omega)]
      omega

private theorem reducedWordGraph_adj_iff_isBraidMove {r : ℕ} {w : Equiv.Perm (Fin r)}
    {u v : (TauCeti.permCoxeterSystem r).ReducedWord w} :
    ((TauCeti.permCoxeterSystem r).reducedWordGraph w).Adj u v ↔
      u ≠ v ∧ CoxeterSystem.IsBraidMove (CoxeterMatrix.A (r - 1)) u.1 v.1 := by
  rw [CoxeterSystem.reducedWordGraph_adj_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fun h ↦ hm.ne (congrArg Subtype.val h), hm.isBraidMove⟩
  · rintro ⟨hne, hm⟩
    exact hm.eq_or_exists_isBraidMoveOfLen.resolve_left fun h ↦ hne (Subtype.ext h)

/-- For every `r ≥ 4`, `(TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)` is isomorphic
to the staircase Ferrers graph `staircaseGraph (r - 1)`. -/
noncomputable def reducedWordGraphIsoStaircaseGraph {r : ℕ} (hr : 4 ≤ r) :
    (TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr) ≃g staircaseGraph (r - 1) :=
  ({ toEquiv := (reducedWordsZPermEquivStaircase hr).symm
     map_rel_iff' := by
       intro ⟨⟨a₁, b₁⟩, hc₁⟩ ⟨⟨a₂, b₂⟩, hc₂⟩
       have hab₁ : a₁ + b₁ < r - 1 := mem_staircase_iff.mp hc₁
       have hab₂ : a₂ + b₂ < r - 1 := mem_staircase_iff.mp hc₂
       let f := (reducedWordsZPermEquivStaircase hr).symm
       have hne_iff : f ⟨(a₁, b₁), hc₁⟩ ≠ f ⟨(a₂, b₂), hc₂⟩ ↔ (a₁ ≠ a₂ ∨ b₁ ≠ b₂) := by
         rw [ne_eq, f.injective.eq_iff, Subtype.mk.injEq, Prod.mk.injEq, not_and_or]
       rw [reducedWordGraph_adj_iff_isBraidMove]
       exact (and_congr_left' hne_iff).trans (zCellWord_adj_iff r hr a₁ b₁ a₂ b₂ hab₁ hab₂) } :
    staircaseGraph (r - 1) ≃g
      (TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)).symm

/-- For any staircase partition `p : n.Partition` with `3 ≤ p.parts.card`,
`(TauCeti.permCoxeterSystem (p.parts.card + 1)).reducedWordGraph (zPerm (p.parts.card + 1) _)` is
isomorphic to `partitionGraph p`. -/
noncomputable def reducedWordGraphIsoPartitionGraph {n : ℕ} (p : n.Partition)
    (hp : IsStaircase p) (hparts : 3 ≤ p.parts.card) :
    (TauCeti.permCoxeterSystem (p.parts.card + 1)).reducedWordGraph
        (zPerm (p.parts.card + 1) (by omega)) ≃g partitionGraph p :=
  (reducedWordGraphIsoStaircaseGraph (r := p.parts.card + 1) (by omega)).trans
    (partitionGraphIsoStaircaseGraph p hp.eq_staircase_of_card_parts.2.1).symm

/-- Explicit bijection between the set $\mathcal{P}_\lambda$ of staircase partitions of length at
least `3` (`{p : Σ n : ℕ, n.Partition // IsStaircase p.2 ∧ 3 ≤ p.2.parts.card}`) and the index set
`{r : ℕ // 4 ≤ r}` parametrizing the family $\mathcal{Z}$ via `r = ℓ(λ) + 1`. -/
def staircaseFamilyEquivZIndex :
    {p : Σ n : ℕ, n.Partition // IsStaircase p.2 ∧ 3 ≤ p.2.parts.card} ≃ {r : ℕ // 4 ≤ r} where
  toFun x := ⟨x.1.2.parts.card + 1, by have := x.2.2; omega⟩
  invFun r :=
    ⟨⟨triangularNumber (r.1 - 1), staircasePartition (r.1 - 1)⟩,
      isStaircase_staircasePartition (by have := r.2; omega),
      by rw [card_parts_staircasePartition]; have := r.2; omega⟩
  left_inv := by
    rintro ⟨⟨n, p⟩, hp, hparts⟩
    dsimp only at hp hparts ⊢
    obtain ⟨-, hdiag, hn_eq⟩ := hp.eq_staircase_of_card_parts
    apply Subtype.ext
    dsimp only [Nat.add_sub_cancel]
    generalize p.parts.card = k at hdiag hn_eq ⊢
    subst hn_eq
    congr 1
    exact YoungDiagram.ofPartition_injective ((ofPartition_staircasePartition k).trans hdiag.symm)
  right_inv := by
    rintro ⟨r, hr⟩
    apply Subtype.ext
    dsimp only
    rw [card_parts_staircasePartition]
    omega

@[simp]
theorem staircaseFamilyEquivZIndex_coe
    (x : {p : Σ n : ℕ, n.Partition // IsStaircase p.2 ∧ 3 ≤ p.2.parts.card}) :
    (staircaseFamilyEquivZIndex x : ℕ) = x.1.2.parts.card + 1 :=
  rfl

/-- Under `staircaseFamilyEquivZIndex`, every staircase partition `x` (`3 ≤ x.1.2.parts.card`) has
Ferrers graph `partitionGraph x.1.2` isomorphic to the corresponding reduced-word graph in
$\mathcal{B}$. -/
noncomputable def reducedWordGraphIsoPartitionGraph_staircaseFamilyEquivZIndex
    (x : {p : Σ n : ℕ, n.Partition // IsStaircase p.2 ∧ 3 ≤ p.2.parts.card}) :
    (TauCeti.permCoxeterSystem (staircaseFamilyEquivZIndex x).1).reducedWordGraph
        (zPerm (staircaseFamilyEquivZIndex x).1 (staircaseFamilyEquivZIndex x).2) ≃g
      partitionGraph x.1.2 :=
  reducedWordGraphIsoPartitionGraph x.1.2 x.2.1 x.2.2

/-- Distinct indices `r₁, r₂ ≥ 4` produce non-isomorphic reduced-word graphs in $\mathcal{B}$:
`(permCoxeterSystem r₁).reducedWordGraph (zPerm r₁ hr₁) ≃g
(permCoxeterSystem r₂).reducedWordGraph (zPerm r₂ hr₂)` is nonempty iff `r₁ = r₂`. -/
theorem nonempty_reducedWordGraphIso_zPerm_iff {r₁ r₂ : ℕ} (hr₁ : 4 ≤ r₁) (hr₂ : 4 ≤ r₂) :
    Nonempty
        (((TauCeti.permCoxeterSystem r₁).reducedWordGraph (zPerm r₁ hr₁)) ≃g
          ((TauCeti.permCoxeterSystem r₂).reducedWordGraph (zPerm r₂ hr₂))) ↔
      r₁ = r₂ := by
  constructor
  · rintro ⟨iso⟩
    have hcard := Nat.card_congr iso.toEquiv
    rw [card_reducedWords_zPerm hr₁, card_reducedWords_zPerm hr₂, length_zPerm hr₁,
      length_zPerm hr₂, Nat.add_sub_cancel, Nat.add_sub_cancel] at hcard
    have hmul : r₁ * (r₁ - 1) = r₂ * (r₂ - 1) := by
      have h1 := Nat.choose_two_right r₁
      have h2 := Nat.choose_two_right r₂
      have hd1 : 2 ∣ r₁ * (r₁ - 1) := Nat.even_mul_pred_self r₁ |>.two_dvd
      have hd2 : 2 ∣ r₂ * (r₂ - 1) := Nat.even_mul_pred_self r₂ |>.two_dvd
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r₁ * (r₁ - 1) < r₂ * (r₂ - 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt (by omega)
      omega
    · have : r₂ * (r₂ - 1) < r₁ * (r₁ - 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hgt (by omega)
      omega
  · rintro rfl
    exact ⟨SimpleGraph.Iso.refl⟩

private theorem braidWord_eq_of_coxeterMatrixA_eq_three {m : ℕ} {i j : Fin m}
    (h : CoxeterMatrix.A m i j = 3) :
    CoxeterSystem.braidWord (CoxeterMatrix.A m) i j = [j, i, j] := by
  simp [CoxeterSystem.braidWord, h, CoxeterSystem.alternatingWord]

private theorem isBraidMoveOfLen_three_iff_braidWord {m : ℕ} {u v : List (Fin m)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 u v ↔
      ∃ (pre suf : List (Fin m)) (i j : Fin m),
        CoxeterMatrix.A m i j = 3 ∧
          u = pre ++ CoxeterSystem.braidWord (CoxeterMatrix.A m) i j ++ suf ∧
          v = pre ++ CoxeterSystem.braidWord (CoxeterMatrix.A m) j i ++ suf := by
  rw [CoxeterSystem.isBraidMoveOfLen_iff]
  constructor
  · rintro ⟨pre, suf, i, j, -, hm, -, rfl, rfl⟩
    have hm' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm
    refine ⟨pre, suf, j, i, hm', ?_, ?_⟩
    · simp [CoxeterSystem.leftBraidWord_def, hm, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.braidWord, hm',
        CoxeterSystem.alternatingWord]
    · simp [CoxeterSystem.leftBraidWord_def, hm', CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.braidWord, hm,
        CoxeterSystem.alternatingWord]
  · rintro ⟨pre, suf, i, j, hm, rfl, rfl⟩
    have hm' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm
    have hji : j ≠ i := fun h ↦ by
      subst h
      rw [TauCeti.coxeterMatrixA_apply] at hm
      simp at hm
    refine ⟨pre, suf, j, i, hji, hm', by decide, ?_, ?_⟩
    · simp [CoxeterSystem.leftBraidWord_def, hm', CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.braidWord, hm,
        CoxeterSystem.alternatingWord]
    · simp [CoxeterSystem.leftBraidWord_def, hm, CoxeterSystem.leftAlternatingWord_succ,
        CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.braidWord, hm',
        CoxeterSystem.alternatingWord]

private theorem isBraidMoveOfLen_three_comm {m : ℕ} (u v : List (Fin m)) :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 u v ↔
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 v u :=
  ⟨CoxeterSystem.IsBraidMoveOfLen.symm, CoxeterSystem.IsBraidMoveOfLen.symm⟩

private theorem isBraidMoveOfLen_three_cons_same_iff {m : ℕ} {a : Fin m}
    {w₁ w₂ : List (Fin m)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 (a :: w₁) (a :: w₂) ↔
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 w₁ w₂ := by
  rw [isBraidMoveOfLen_three_iff_braidWord, isBraidMoveOfLen_three_iff_braidWord]
  constructor
  · rintro ⟨pre, suf, i, j, hm, h1, h2⟩
    have hm' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm
    rcases pre with _ | ⟨b, pre'⟩
    · exfalso
      rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hm, List.cons_append] at h1
      rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hm', List.cons_append] at h2
      have hji : j = i := (List.cons.inj h1).1.symm.trans (List.cons.inj h2).1
      subst hji
      rw [TauCeti.coxeterMatrixA_apply] at hm
      simp at hm
    · rw [List.cons_append, List.cons_append] at h1 h2
      exact ⟨pre', suf, i, j, hm, (List.cons.inj h1).2, (List.cons.inj h2).2⟩
  · rintro ⟨pre, suf, i, j, hm, rfl, rfl⟩
    exact ⟨a :: pre, suf, i, j, hm, rfl, rfl⟩

private theorem isBraidMoveOfLen_three_map_succ_iff {n : ℕ} {w₁ w₂ : List (Fin n)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n + 1)) 3
        (w₁.map Fin.succ) (w₂.map Fin.succ) ↔
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A n) 3 w₁ w₂ := by
  rw [isBraidMoveOfLen_three_iff_braidWord, isBraidMoveOfLen_three_iff_braidWord]
  constructor
  · rintro ⟨pre, suf, i, j, hm, h1, h2⟩
    have hne0 : ∀ x ∈ pre ++ CoxeterSystem.braidWord (CoxeterMatrix.A (n + 1)) i j ++ suf,
        x ≠ 0 := by
      intro x hx
      rw [← h1, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact Fin.succ_ne_zero y
    obtain ⟨pre₀, rfl⟩ := exists_map_succ_of_forall_ne_zero pre fun x hx ↦
      hne0 x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx))))
    obtain ⟨suf₀, rfl⟩ := exists_map_succ_of_forall_ne_zero suf fun x hx ↦
      hne0 x (List.mem_append.mpr (.inr hx))
    have hi0 := hne0 i (List.mem_append.mpr
      (.inl (List.mem_append.mpr (.inr (mem_braidWord_coxeterMatrixA i j).1))))
    have hj0 := hne0 j (List.mem_append.mpr
      (.inl (List.mem_append.mpr (.inr (mem_braidWord_coxeterMatrixA i j).2))))
    obtain ⟨i₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    have hm₀ : CoxeterMatrix.A n i₀ j₀ = 3 := by
      simp only [TauCeti.coxeterMatrixA_apply, Fin.succ_inj, Fin.val_succ] at hm ⊢
      split_ifs at hm ⊢ <;> omega
    rw [← braidWord_coxeterMatrixA_map_succ, ← List.map_append, ← List.map_append] at h1 h2
    exact ⟨pre₀, suf₀, i₀, j₀, hm₀,
      (List.map_injective_iff.mpr (Fin.succ_injective (n := n))) h1,
      (List.map_injective_iff.mpr (Fin.succ_injective (n := n))) h2⟩
  · rintro ⟨pre, suf, i, j, hm, rfl, rfl⟩
    have hm' : CoxeterMatrix.A (n + 1) i.succ j.succ = 3 := by
      simp only [TauCeti.coxeterMatrixA_apply, Fin.succ_inj, Fin.val_succ] at hm ⊢
      split_ifs at hm ⊢ <;> omega
    refine ⟨pre.map Fin.succ, suf.map Fin.succ, i.succ, j.succ, hm', ?_, ?_⟩ <;>
      simp [braidWord_coxeterMatrixA_map_succ]

private theorem not_isBraidMoveOfLen_three_cons_of_dist {m : ℕ} {b₁ b₂ : Fin m}
    (hdist : (b₁ : ℕ) + 2 ≤ b₂ ∨ (b₂ : ℕ) + 2 ≤ b₁) (w₁ w₂ : List (Fin m)) :
    ¬ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A m) 3 (b₁ :: w₁) (b₂ :: w₂) := by
  rw [isBraidMoveOfLen_three_iff_braidWord]
  rintro ⟨pre, suf, i, j, hm, h1, h2⟩
  have hm' : CoxeterMatrix.A m j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hm
  rcases pre with _ | ⟨b, pre'⟩
  · rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hm, List.cons_append] at h1
    rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hm', List.cons_append] at h2
    rcases List.cons.inj h1 with ⟨rfl, -⟩
    rcases List.cons.inj h2 with ⟨rfl, -⟩
    have h2' := TauCeti.coxeterMatrixA_eq_two hdist
    omega
  · rw [List.cons_append, List.cons_append] at h1 h2
    have hb1 := (List.cons.inj h1).1
    have hb2 := (List.cons.inj h2).1
    subst hb1; subst hb2
    omega

private def isLengthThreeBraidMove3 : List (Fin 3) → List (Fin 3) → Bool
  | a :: u, b :: v =>
    (a == b && isLengthThreeBraidMove3 u v) ||
      ((List.take 3 (a :: u) == [1, 0, 1] && List.take 3 (b :: v) == [0, 1, 0] ||
        List.take 3 (a :: u) == [0, 1, 0] && List.take 3 (b :: v) == [1, 0, 1] ||
        List.take 3 (a :: u) == [2, 1, 2] && List.take 3 (b :: v) == [1, 2, 1] ||
        List.take 3 (a :: u) == [1, 2, 1] && List.take 3 (b :: v) == [2, 1, 2]) &&
        List.drop 3 (a :: u) == List.drop 3 (b :: v))
  | _, _ => false

private theorem isLengthThreeBraidMove3_of_move {u v : List (Fin 3)}
    (hmove : CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3 u v) :
    isLengthThreeBraidMove3 u v = true := by
  obtain ⟨pre, suf, i, j, hm, rfl, rfl⟩ := isBraidMoveOfLen_three_iff_braidWord.mp hmove
  clear hmove
  induction pre with
  | nil =>
    fin_cases i <;> fin_cases j <;>
      simp_all [TauCeti.coxeterMatrixA_apply, CoxeterSystem.braidWord,
        CoxeterSystem.alternatingWord, isLengthThreeBraidMove3]
  | cons c pre' ih =>
    have ih' : isLengthThreeBraidMove3
        (pre' ++ (CoxeterSystem.braidWord (CoxeterMatrix.A 3) i j ++ suf))
        (pre' ++ (CoxeterSystem.braidWord (CoxeterMatrix.A 3) j i ++ suf)) = true := by
      simpa only [List.append_assoc] using ih
    simp only [List.cons_append, List.append_assoc]
    rw [isLengthThreeBraidMove3, ih']
    simp

private theorem move_of_isLengthThreeBraidMove3 :
    ∀ {u v : List (Fin 3)}, isLengthThreeBraidMove3 u v = true →
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3 u v
  | [], v, h => by rcases v with _ | ⟨_, _⟩ <;> simp [isLengthThreeBraidMove3] at h
  | _ :: _, [], h => by simp [isLengthThreeBraidMove3] at h
  | a :: u, b :: v, h => by
    simp only [isLengthThreeBraidMove3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrec⟩ | ⟨h3, hd3⟩
    · exact isBraidMoveOfLen_three_cons_same_iff.mpr (move_of_isLengthThreeBraidMove3 hrec)
    · have hmk3 : ∀ {i j : Fin 3}, CoxeterMatrix.A 3 i j = 3 →
          List.take 3 (a :: u) = [j, i, j] → List.take 3 (b :: v) = [i, j, i] →
          CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3 (a :: u) (b :: v) := by
        intro i j hM hu hv
        have hM' : CoxeterMatrix.A 3 j i = 3 := by rw [CoxeterMatrix.symmetric]; exact hM
        refine isBraidMoveOfLen_three_iff_braidWord.mpr ⟨[], List.drop 3 (a :: u), i, j, hM, ?_, ?_⟩
        · rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hM, ← hu,
            List.take_append_drop]
        · rw [List.nil_append, braidWord_eq_of_coxeterMatrixA_eq_three hM', hd3, ← hv,
            List.take_append_drop]
      rcases h3 with ((⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩ <;>
        exact hmk3 (TauCeti.coxeterMatrixA_eq_three (by decide)) hu hv

private theorem isLengthThreeBraidMove3_iff {u v : List (Fin 3)} :
    CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3 u v ↔
      isLengthThreeBraidMove3 u v = true :=
  ⟨isLengthThreeBraidMove3_of_move, move_of_isLengthThreeBraidMove3⟩

private theorem tCellWord_isBraidMoveOfLen_three_iff :
    ∀ (r : ℕ) (_hr : 4 ≤ r) {a₁ a₂ : ℕ} (_ha₁ : a₁ < r - 1) (_ha₂ : a₂ < r - 1),
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3
          (tCellWord r a₁) (tCellWord r a₂) ↔
        (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 2 ∧ a₂ = 1)
  | 0, hr, _, _, _, _ => by omega
  | 1, hr, _, _, _, _ => by omega
  | 2, hr, _, _, _, _ => by omega
  | 3, hr, _, _, _, _ => by omega
  | 4, _, a₁, a₂, ha₁, ha₂ => by
    have ha₁' : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have ha₂' : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    change CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3
        (tCellWord 4 a₁) (tCellWord 4 a₂) ↔
      (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 2 ∧ a₂ = 1)
    rw [isLengthThreeBraidMove3_iff]
    rcases ha₁' with rfl | rfl | rfl <;> rcases ha₂' with rfl | rfl | rfl <;>
      simp [isLengthThreeBraidMove3]
  | r + 5, hr, a₁, a₂, ha₁, ha₂ => by
    rw [tCellWord_add_five, tCellWord_add_five]
    by_cases h1 : a₁ = r + 3 <;> by_cases h2 : a₂ = r + 3
    · subst h1; subst h2
      exact ⟨fun h ↦ absurd rfl h.ne, by omega⟩
    · subst h1
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      exact ⟨fun h ↦ absurd h
        (not_isBraidMoveOfLen_three_cons_of_dist (Or.inr (by simp)) _ _), by omega⟩
    · subst h2
      simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      exact ⟨fun h ↦ absurd h
        (not_isBraidMoveOfLen_three_cons_of_dist (Or.inl (by simp)) _ _), by omega⟩
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [isBraidMoveOfLen_three_cons_same_iff]
      change CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r + 3 + 1)) 3 _ _ ↔ _
      rw [isBraidMoveOfLen_three_map_succ_iff]
      exact tCellWord_isBraidMoveOfLen_three_iff (r + 4) (by omega) (by omega) (by omega)

private theorem zCellWord_isBraidMoveOfLen_three_iff :
    ∀ (r : ℕ) (_hr : 4 ≤ r) {a₁ b₁ a₂ b₂ : ℕ}
      (_hab₁ : a₁ + b₁ < r - 1) (_hab₂ : a₂ + b₂ < r - 1),
      CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3
          (zCellWord r a₁ b₁) (zCellWord r a₂ b₂) ↔
        (a₁ = 0 ∧ a₂ = 0 ∧ ((b₁ = r - 3 ∧ b₂ = r - 2) ∨ (b₁ = r - 2 ∧ b₂ = r - 3))) ∨
          (b₁ = b₂ ∧ ((a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 2 ∧ a₂ = 1)))
  | 0, hr, _, _, _, _, _, _ => by omega
  | 1, hr, _, _, _, _, _, _ => by omega
  | 2, hr, _, _, _, _, _, _ => by omega
  | 3, hr, _, _, _, _, _, _ => by omega
  | 4, _, a₁, b₁, a₂, b₂, hab₁, hab₂ => by
    have ha₁ : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have hb₁ : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
    have ha₂ : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    have hb₂ : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 := by omega
    change CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A 3) 3
        (zCellWord 4 a₁ b₁) (zCellWord 4 a₂ b₂) ↔ _
    rw [isLengthThreeBraidMove3_iff]
    rcases ha₁ with rfl | rfl | rfl <;> rcases hb₁ with rfl | rfl | rfl <;>
      rcases ha₂ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl <;>
      first | omega | simp [isLengthThreeBraidMove3]
  | r + 5, hr, a₁, 0, a₂, 0, hab₁, hab₂ => by
    rw [zCellWord_add_five_zero, zCellWord_add_five_zero, isBraidMoveOfLen_three_cons_same_iff,
      tCellWord_isBraidMoveOfLen_three_iff (r + 5) hr (by omega) (by omega)]
    omega
  | r + 5, hr, a₁, 0, a₂, b₂ + 1, _, _ => by
    rw [zCellWord_add_five_zero, zCellWord_add_five_succ]
    exact ⟨fun h ↦ absurd h
      (not_isBraidMoveOfLen_three_cons_of_dist (Or.inr (by simp)) _ _), by omega⟩
  | r + 5, hr, a₁, b₁ + 1, a₂, 0, _, _ => by
    rw [zCellWord_add_five_succ, zCellWord_add_five_zero]
    exact ⟨fun h ↦ absurd h
      (not_isBraidMoveOfLen_three_cons_of_dist (Or.inl (by simp)) _ _), by omega⟩
  | r + 5, hr, a₁, b₁ + 1, a₂, b₂ + 1, hab₁, hab₂ => by
    rw [zCellWord_add_five_succ, zCellWord_add_five_succ, isBraidMoveOfLen_three_cons_same_iff]
    change CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r + 3 + 1)) 3 _ _ ↔ _
    rw [isBraidMoveOfLen_three_map_succ_iff]
    exact (zCellWord_isBraidMoveOfLen_three_iff (r + 4) (by omega) (by omega) (by omega)).trans
      (by omega)

/-- The finite set of unordered edges of
`(TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)` (`r ≥ 4`) whose endpoints differ by a
length-three braid move (`CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3`). -/
noncomputable def braidMoveEdges {r : ℕ} (hr : 4 ≤ r) :
    Finset (Sym2 ((TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr))) := by
  classical
  let f := (reducedWordsZPermEquivStaircase hr).symm
  exact ((staircaseGraph (r - 1)).edgeFinset.map
    ⟨Sym2.map f, Sym2.map.injective f.injective⟩).filter
    (Sym2.lift ⟨fun u v ↦ CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3 u.1 v.1,
      fun _ _ ↦ propext ⟨CoxeterSystem.IsBraidMoveOfLen.symm,
        CoxeterSystem.IsBraidMoveOfLen.symm⟩⟩)

/-- Membership in `braidMoveEdges hr`: two reduced words `u, v` form a braid-relation edge iff
they are adjacent in `(TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)` and differ by
`CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3`. -/
@[simp]
theorem mem_braidMoveEdges_iff {r : ℕ} (hr : 4 ≤ r)
    {u v : (TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr)} :
    s(u, v) ∈ braidMoveEdges hr ↔
      ((TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)).Adj u v ∧
        CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3 u.1 v.1 := by
  classical
  dsimp only [braidMoveEdges]
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, Sym2.lift_mk]
  refine and_congr_left fun _ ↦ ?_
  let e := reducedWordsZPermEquivStaircase hr
  have hmap : s(u, v) = Sym2.map e.symm s(e u, e v) := by simp [e]
  constructor
  · rintro ⟨a, ha, heq⟩
    have ha_eq : a = s(e u, e v) :=
      Sym2.map.injective e.symm.injective (heq.trans hmap)
    rw [ha_eq, SimpleGraph.mem_edgeFinset] at ha
    exact (reducedWordGraphIsoStaircaseGraph hr).map_rel_iff.mp ha
  · intro hadj
    refine ⟨s(e u, e v), ?_, hmap.symm⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (reducedWordGraphIsoStaircaseGraph hr).map_rel_iff.mpr hadj

/-- For every `r ≥ 4` (`r = ℓ(λ) + 1`),
`(TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)` has `r - 2` (`= ℓ(λ) - 1`) edges
given by the length-three braid relation. -/
theorem card_braidMoveEdges_zPerm {r : ℕ} (hr : 4 ≤ r) :
    (braidMoveEdges hr).card = r - 2 := by
  classical
  let f := (reducedWordsZPermEquivStaircase hr).symm
  let emb : Sym2 (YoungDiagram.staircase (r - 1)) ↪
      Sym2 ((TauCeti.permCoxeterSystem r).ReducedWord (zPerm r hr)) :=
    ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  let eh : Sym2 (YoungDiagram.staircase (r - 1)) :=
    s(⟨(0, r - 3), mem_staircase_iff.mpr (by omega)⟩,
      ⟨(0, r - 2), mem_staircase_iff.mpr (by omega)⟩)
  let evFun (b : Fin (r - 3)) : Sym2 (YoungDiagram.staircase (r - 1)) :=
    s(⟨(1, b.1), mem_staircase_iff.mpr (by have := b.isLt; omega)⟩,
      ⟨(2, b.1), mem_staircase_iff.mpr (by have := b.isLt; omega)⟩)
  have hev_inj : Function.Injective evFun := fun b₁ b₂ h ↦ by
    simp only [evFun, Sym2.eq_iff, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  let S : Finset (Sym2 (YoungDiagram.staircase (r - 1))) :=
    insert eh (Finset.univ.image evFun)
  have heh_notMem : eh ∉ Finset.univ.image evFun := by
    simp [eh, evFun]
  have hset : braidMoveEdges hr = S.map emb := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨⟨⟨a₁, b₁⟩, hc₁⟩, rfl⟩ := f.surjective u
      obtain ⟨⟨⟨a₂, b₂⟩, hc₂⟩, rfl⟩ := f.surjective v
      have hab₁ : a₁ + b₁ < r - 1 := mem_staircase_iff.mp hc₁
      have hab₂ : a₂ + b₂ < r - 1 := mem_staircase_iff.mp hc₂
      have hf_val : ∀ (a b : ℕ) (hc : (a, b) ∈ YoungDiagram.staircase (r - 1)),
          (f ⟨(a, b), hc⟩).1 = zCellWord r a b := fun _ _ _ ↦ rfl
      change s(f ⟨(a₁, b₁), hc₁⟩, f ⟨(a₂, b₂), hc₂⟩) ∈ braidMoveEdges hr ↔
        emb s(⟨(a₁, b₁), hc₁⟩, ⟨(a₂, b₂), hc₂⟩) ∈ S.map emb
      rw [mem_braidMoveEdges_iff, Finset.mem_map', hf_val, hf_val]
      have hadj_of_move :
          CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (r - 1)) 3
              (zCellWord r a₁ b₁) (zCellWord r a₂ b₂) →
            ((TauCeti.permCoxeterSystem r).reducedWordGraph (zPerm r hr)).Adj
              (f ⟨(a₁, b₁), hc₁⟩) (f ⟨(a₂, b₂), hc₂⟩) :=
        fun hm ↦ CoxeterSystem.reducedWordGraph_adj_iff _ _ _ |>.mpr ⟨3, hm⟩
      rw [and_iff_right_of_imp hadj_of_move,
        zCellWord_isBraidMoveOfLen_three_iff r hr hab₁ hab₂]
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        eh, evFun, Sym2.eq_iff, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro (h0 | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · left; omega
        · exact .inr ⟨⟨b₁, by omega⟩, by simp⟩
        · exact .inr ⟨⟨b₁, by omega⟩, by simp⟩
      · rintro (h0 | ⟨⟨b, hb_lt⟩, hb⟩)
        · left; omega
        · right; omega
  rw [hset, Finset.card_map, Finset.card_insert_of_notMem heh_notMem,
    Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Explicit characterization of the six reduced words of `zPerm 4` (`σ = 4231`), corresponding in
1-indexed generators to `{32123, 31213, 13213, 31231, 13231, 12321}`. -/
theorem mem_reducedWords_zPerm_four_iff {ω : List (Fin 3)} :
    ((TauCeti.permCoxeterSystem 4).IsReduced ω ∧
      (TauCeti.permCoxeterSystem 4).wordProd ω = zPerm 4 (by omega)) ↔
      ω = [2, 1, 0, 1, 2] ∨ ω = [2, 0, 1, 0, 2] ∨ ω = [0, 2, 1, 0, 2] ∨
        ω = [2, 0, 1, 2, 0] ∨ ω = [0, 2, 1, 2, 0] ∨ ω = [0, 1, 2, 1, 0] := by
  rw [mem_reducedWords_zPerm_iff_exists_zCellWord (r := 4) (by omega)]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hc⟩, rfl, -⟩
    have hab : a + b < 3 := mem_staircase_iff.mp hc
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | omega | simp
  · have hcell : ∀ (a b : ℕ) (hab : a + b < 3),
        ∃! c : YoungDiagram.staircase 3, zCellWord 4 a b = zCellWord 4 c.1.1 c.1.2 := fun a b hab ↦
      (mem_reducedWords_zPerm_iff_exists_zCellWord (r := 4) (by omega)).mp
        ⟨isReduced_zCellWord (by omega) hab, wordProd_zCellWord (by omega) hab⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa using hcell 2 0 (by omega)
    · simpa using hcell 1 0 (by omega)
    · simpa using hcell 1 1 (by omega)
    · simpa using hcell 0 0 (by omega)
    · simpa using hcell 0 1 (by omega)
    · simpa using hcell 0 2 (by omega)

/-- Concrete `r = 4` graph isomorphism (`σ = 4231`, staircase `(3, 2, 1)`):
`(TauCeti.permCoxeterSystem 4).reducedWordGraph (zPerm 4 _)` is isomorphic to `staircaseGraph 3`. -/
noncomputable def reducedWordGraphIsoStaircaseGraph_four :
    (TauCeti.permCoxeterSystem 4).reducedWordGraph (zPerm 4 (by omega)) ≃g staircaseGraph 3 :=
  reducedWordGraphIsoStaircaseGraph (r := 4) (by omega)

/-- Concrete `r = 4` witness (`σ = 4231`): `zPerm 4` has `6` reduced words. -/
theorem card_reducedWords_zPerm_four :
    Nat.card ((TauCeti.permCoxeterSystem 4).ReducedWord (zPerm 4 (by omega))) = 6 := by
  have h := card_reducedWords_zPerm (r := 4) (by omega)
  rw [length_zPerm (by omega)] at h
  exact h

/-- Concrete `r = 6` graph isomorphism (`σ = 236451`, staircase `(5, 4, 3, 2, 1)`):
`(TauCeti.permCoxeterSystem 6).reducedWordGraph (zPerm 6 _)` is isomorphic to `staircaseGraph 5`. -/
noncomputable def reducedWordGraphIsoStaircaseGraph_six :
    (TauCeti.permCoxeterSystem 6).reducedWordGraph (zPerm 6 (by omega)) ≃g staircaseGraph 5 :=
  reducedWordGraphIsoStaircaseGraph (r := 6) (by omega)

/-- Concrete `r = 6` witness (`σ = 236451`): `zPerm 6` has `15` reduced words. -/
theorem card_reducedWords_zPerm_six :
    Nat.card ((TauCeti.permCoxeterSystem 6).ReducedWord (zPerm 6 (by omega))) = 15 := by
  have h := card_reducedWords_zPerm (r := 6) (by omega)
  rw [length_zPerm (by omega)] at h
  exact h

end Papers.arxiv_2310_17613
