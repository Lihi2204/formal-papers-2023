module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_04439.BoxingIntervals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Automorphisms of `𝒫_{fin,0}(ℕ)` (`arXiv:2312.04439`, Theorem `thm:main`)

This module formalizes Theorem `thm:main` (`sect_2.tex:329–467`) and the surjective-endomorphism
corollary (`sect_2.tex:470`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`):

1. **Inductive classification on `boxingDimNat` (`aut_eq_refl_of_fix_zeroTwoThree`)**:
   every automorphism `f` of `𝒫_{fin,0}(ℕ)` fixing `{0, 2, 3}` is the identity. Proved by strong
   induction on `boxingDimNat X`, handling all first-difference endpoint orderings (`x_v < y_v` and
   `y_v < x_v`, plus the final-upper case via `reversion` conjugation) directly without swapping
   `f` and `f⁻¹` when `r < s`.
2. **Main theorem (`thm:main`, `aut_eq_refl_or_reversion`)**: every automorphism of `𝒫_{fin,0}(ℕ)`
   is either the identity or `reversion` (`X ↦ max X - X`), yielding the group isomorphism
   `autMulEquivZModTwo` (`Multiplicative (AddAut 𝒫_{fin,0}(ℕ)) ≃* Multiplicative (ZMod 2)`),
   `natCard_aut_eq_two`, `surjective_endo_eq_id_or_reversion`, and `addAutHom_nat_not_surjective`.

## Main declarations

* `Papers.«arxiv-2312.04439».aut_eq_refl_of_fix_zeroTwoThree`
* `Papers.«arxiv-2312.04439».aut_eq_refl_or_reversion`
* `Papers.«arxiv-2312.04439».surjective_endo_eq_id_or_reversion`
* `Papers.«arxiv-2312.04439».autMulEquivZModTwo`
* `Papers.«arxiv-2312.04439».natCard_aut_eq_two`
* `Papers.«arxiv-2312.04439».addAutHom_nat_not_surjective`

## Source correspondence (`arXiv:2312.04439`)

* `sect_2.tex:329–467` (`\label{thm:main}`): `aut_eq_refl_of_fix_zeroTwoThree`,
  `aut_eq_refl_or_reversion`, `autMulEquivZModTwo`, `natCard_aut_eq_two`.
* `sect_2.tex:470` (Section 3 Remark): `surjective_endo_eq_id_or_reversion`.
* `sect_1.tex:38`, `sect_2.tex:499`: `addAutHom_nat_not_surjective`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Inductive proof of Theorem `thm:main` (`sect_2.tex:329–467`) -/

section MainTheoremProof

private lemma aut_eq_refl_of_boxingDimNat_le (n : ℕ) :
    ∀ f : AddAut (ReducedFinAddPowerMonoid ℕ), f zeroTwoThree = zeroTwoThree →
      ∀ X : ReducedFinAddPowerMonoid ℕ, boxingDimNat X ≤ n → f X = X := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf X hX_le
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have := boxingDimNat_pos X
      omega
    · have h1 : boxingDimNat X = 1 := le_antisymm hX_le (boxingDimNat_pos X)
      rw [(boxingDimNat_eq_one_iff X).mp h1, aut_natIcc f (natMax X)]
    · set r := n - 1
      have hr : 1 ≤ r := by omega
      have hn_eq : n = r + 1 := by omega
      have hIH : ∀ g : AddAut (ReducedFinAddPowerMonoid ℕ), g zeroTwoThree = zeroTwoThree →
          ∀ S : ReducedFinAddPowerMonoid ℕ, boxingDimNat S ≤ r → g S = S := fun g hg S hS ↦
        ih r (by omega) g hg S hS
      by_contra hne
      have hX_dim0 : boxingDimNat X = r + 1 := by
        by_contra hnot
        exact hne (hIH f hf X (by omega))
      have hex_k : ∃ k : ℕ, ∃ S : ReducedFinAddPowerMonoid ℕ,
          boxingDimNat S = r + 1 ∧ f S ≠ S ∧ boxingDimNat (f S) = k :=
        ⟨boxingDimNat (f X), X, hX_dim0, hne, rfl⟩
      classical
      let kMin := Nat.find hex_k
      obtain ⟨X₀, hX_dim, hXY, hkMin⟩ := Nat.find_spec hex_k
      have hX_min : ∀ S : ReducedFinAddPowerMonoid ℕ,
          boxingDimNat S = r + 1 → boxingDimNat (f S) < boxingDimNat (f X₀) → f S = S := by
        intro S hS_dim hS_lt
        by_contra hS_ne
        have hspec := Nat.find_min hex_k (m := boxingDimNat (f S)) (hkMin ▸ hS_lt)
        exact hspec ⟨S, hS_dim, hS_ne, rfl⟩
      set Y := f X₀
      set s := boxingDimNat Y - 1
      have hY_dim : boxingDimNat Y = s + 1 := by
        have := boxingDimNat_pos Y
        omega
      have hrs : r ≤ s := by
        by_contra hsr
        have hY_fixed : f Y = Y := hIH f hf Y (by omega)
        exact hXY (f.injective hY_fixed)
      obtain ⟨loX, hiX, hleX, hsepX, hloX0, hhiX_last, hcovX⟩ :=
        exists_ordered_nat_intervals hX_dim
      obtain ⟨loY, hiY, hleY, hsepY, hloY0, hhiY_last, hcovY⟩ :=
        exists_ordered_nat_intervals hY_dim
      have hmaxY : natMax Y = natMax X₀ := natMax_aut f X₀
      have hex_diff : ∃ u : ℕ, ∃ hu : u ≤ r,
          loX ⟨u, Nat.lt_succ_of_le hu⟩ ≠ loY ⟨u, Nat.lt_succ_of_le (hu.trans hrs)⟩ ∨
            hiX ⟨u, Nat.lt_succ_of_le hu⟩ ≠ hiY ⟨u, Nat.lt_succ_of_le (hu.trans hrs)⟩ := by
        by_contra hsame
        push Not at hsame
        rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
        · apply hXY
          ext z
          rw [hcovY z, hcovX z]
          constructor
          · rintro ⟨j, hj1, hj2⟩
            have hj_le : j.1 ≤ r := by have := j.isLt; omega
            have h1 := hsame j.1 hj_le
            have hj_eqY : (⟨j.1, Nat.lt_succ_of_le (hj_le.trans hrs)⟩ : Fin (s + 1)) = j :=
              Fin.ext rfl
            rw [hj_eqY] at h1
            refine ⟨⟨j.1, Nat.lt_succ_of_le hj_le⟩, ?_, ?_⟩
            · rw [h1.1]; exact hj1
            · rw [h1.2]; exact hj2
          · rintro ⟨i, hi1, hi2⟩
            have hi_le : i.1 ≤ r := Nat.le_of_lt_succ i.isLt
            have h1 := hsame i.1 hi_le
            have hi_eqX : (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (r + 1)) = i := Fin.ext rfl
            rw [hi_eqX] at h1
            refine ⟨⟨i.1, Nat.lt_succ_of_le (hi_le.trans hrs)⟩, ?_, ?_⟩
            · rw [← h1.1]; exact hi1
            · rw [← h1.2]; exact hi2
        · have hhi_r := (hsame r le_rfl).2
          have hsep_r : hiY ⟨r, by omega⟩ + 2 ≤ loY (Fin.last s) :=
            sep_intervals_mono_all hleY hsepY (Fin.lt_def.mpr (by simpa using hrs_lt))
          have hlastX : (⟨r, Nat.lt_succ_of_le le_rfl⟩ : Fin (r + 1)) = Fin.last r := rfl
          have hle_last := hleY (Fin.last s)
          rw [hlastX, hhiX_last] at hhi_r
          rw [hhiY_last, hmaxY] at hle_last
          omega
      let u := Nat.find hex_diff
      obtain ⟨hur, hu_diff⟩ := Nat.find_spec hex_diff
      have hu_lt_prev : ∀ (i : ℕ) (hi : i < u),
          loX ⟨i, Nat.lt_succ_of_le (le_trans hi.le hur)⟩ =
            loY ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi.le hur) hrs)⟩ ∧
          hiX ⟨i, Nat.lt_succ_of_le (le_trans hi.le hur)⟩ =
            hiY ⟨i, Nat.lt_succ_of_le (le_trans (le_trans hi.le hur) hrs)⟩ := by
        intro i hi
        have := Nat.find_min hex_diff hi
        push Not at this
        exact this (le_trans hi.le hur)
      by_cases hlo_ne : loX ⟨u, by omega⟩ ≠ loY ⟨u, by omega⟩
      · have hu_pos : 1 ≤ u := by
          by_contra hu0
          have hu_eq : u = 0 := by omega
          have h0X : (⟨u, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hu_eq
          have h0Y : (⟨u, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext hu_eq
          rw [h0X, h0Y] at hlo_ne
          exact hlo_ne (hloX0.trans hloY0.symm)
        set uX : Fin (r + 1) := ⟨u, by omega⟩
        set uY : Fin (s + 1) := ⟨u, by omega⟩
        set uPrevX : Fin (r + 1) := ⟨u - 1, by omega⟩
        set uPrevY : Fin (s + 1) := ⟨u - 1, by omega⟩
        have hprev_hi : hiX uPrevX = hiY uPrevY :=
          (hu_lt_prev (u - 1) (by omega)).2
        rcases lt_or_gt_of_ne hlo_ne with hlt | hgt
        · -- Case A1: `loX u < loY u`
          have hlo_lt : loX uX < loY uY := hlt
          have hgapX : hiX uPrevX + 2 ≤ loX uX := by
            have h := hsepX ⟨u - 1, by omega⟩
            have hc : (⟨u - 1, by omega⟩ : Fin r).castSucc = uPrevX := Fin.ext rfl
            have hs : (⟨u - 1, by omega⟩ : Fin r).succ = uX := Fin.ext (by dsimp [uX]; omega)
            rwa [hc, hs] at h
          set d := loX uX - hiX uPrevX - 1
          set S := X₀ + natIcc d
          have hS_dim : boxingDimNat S ≤ r :=
            add_natIcc_merge_boxingDimNat_le hr loX hiX hleX hcovX uX hu_pos hgapX
          have hS_fixed : f S = S := hIH f hf S hS_dim
          have hSY : S = Y + natIcc d := by
            calc S = f S := hS_fixed.symm
              _ = f X₀ + f (natIcc d) := map_add f _ _
              _ = Y + natIcc d := by rw [aut_natIcc f d]
          have hx_in_S : loX uX ∈ S :=
            mem_add.mpr ⟨loX uX, (hcovX _).mpr ⟨uX, le_rfl, hleX uX⟩, 0, (natIcc d).zero_mem,
              add_zero _⟩
          have hx_in_Y : loX uX ∈ Y + natIcc d := hSY ▸ hx_in_S
          obtain ⟨y, hy, t, ht, hyt⟩ := mem_add.mp hx_in_Y
          rw [mem_natIcc] at ht
          obtain ⟨j, hj1, hj2⟩ := (hcovY y).mp hy
          rcases le_or_gt j.1 (u - 1) with hju | hju
          · have hj_le : hiY j ≤ hiY uPrevY := by
              rcases eq_or_lt_of_le (show j ≤ uPrevY from hju) with hjeq | hjlt
              · rw [hjeq]
              · have := sep_intervals_mono_all hleY hsepY hjlt
                have := hleY uPrevY
                omega
            omega
          · have hju_le : uY ≤ j := Fin.mk_le_mk.mpr (by omega)
            have hlo_le : loY uY ≤ loY j := by
              rcases eq_or_lt_of_le hju_le with hjeq | hjlt
              · rw [hjeq]
              · have := sep_intervals_mono_all hleY hsepY hjlt
                have := hleY uY
                omega
            omega
        · -- Case A2: `loY u < loX u`
          have hlo_gt : loY uY < loX uX := hgt
          have hgapY : hiY uPrevY + 2 ≤ loY uY := by
            have h := hsepY ⟨u - 1, by omega⟩
            have hc : (⟨u - 1, by omega⟩ : Fin s).castSucc = uPrevY := Fin.ext rfl
            have hs : (⟨u - 1, by omega⟩ : Fin s).succ = uY := Fin.ext (by dsimp [uY]; omega)
            rwa [hc, hs] at h
          set d := loY uY - hiY uPrevY - 1
          set S := X₀ + natIcc d
          have hS_le : boxingDimNat S ≤ r + 1 :=
            add_natIcc_boxingDimNat_le loX hiX hleX hcovX d
          have hfS_eq : f S = Y + natIcc d := by
            rw [map_add, aut_natIcc f d]
          have hfS_dim : boxingDimNat (f S) ≤ s := by
            rw [hfS_eq]
            exact add_natIcc_merge_boxingDimNat_le (by omega) loY hiY hleY hcovY uY hu_pos hgapY
          have hS_fixed_of_lt : f S = S := by
            rcases eq_or_lt_of_le hS_le with hS_eq | hS_lt
            · exact hX_min S hS_eq (by omega)
            · exact hIH f hf S (by omega)
          have hSY : S = Y + natIcc d := hS_fixed_of_lt.symm.trans hfS_eq
          have hy_in_fS : loY uY ∈ Y + natIcc d :=
            mem_add.mpr ⟨loY uY, (hcovY _).mpr ⟨uY, le_rfl, hleY uY⟩, 0, (natIcc d).zero_mem,
              add_zero _⟩
          have hy_in_S : loY uY ∈ S := hSY.symm ▸ hy_in_fS
          obtain ⟨x, hx, t, ht, hxt⟩ := mem_add.mp hy_in_S
          rw [mem_natIcc] at ht
          obtain ⟨j, hj1, hj2⟩ := (hcovX x).mp hx
          rcases le_or_gt j.1 (u - 1) with hju | hju
          · have hj_le : hiX j ≤ hiX uPrevX := by
              rcases eq_or_lt_of_le (show j ≤ uPrevX from hju) with hjeq | hjlt
              · rw [hjeq]
              · have := sep_intervals_mono_all hleX hsepX hjlt
                have := hleX uPrevX
                omega
            omega
          · have hju_le : uX ≤ j := Fin.mk_le_mk.mpr (by omega)
            have hlo_le : loX uX ≤ loX j := by
              rcases eq_or_lt_of_le hju_le with hjeq | hjlt
              · rw [hjeq]
              · have := sep_intervals_mono_all hleX hsepX hjlt
                have := hleX uX
                omega
            omega
      · push Not at hlo_ne
        have hhi_ne : hiX ⟨u, by omega⟩ ≠ hiY ⟨u, by omega⟩ :=
          hu_diff.resolve_left (not_not.mpr hlo_ne)
        rcases eq_or_lt_of_le hur with hur_eq | hur_lt
        · -- Case B3: `u = r`, `y_hi r < x_hi r = μ`, `r < s` -> conjugate by `reversion`
          have hrs_lt : r < s := by
            rcases eq_or_lt_of_le hrs with hrs_eq | hlt
            · exfalso
              have h1 : (⟨u, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hur_eq
              have h2 : (⟨u, by omega⟩ : Fin (s + 1)) = Fin.last s :=
                Fin.ext (hur_eq.trans hrs_eq)
              rw [h1, h2] at hhi_ne
              exact hhi_ne (hhiX_last.trans (hmaxY.symm.trans hhiY_last.symm))
            · exact hlt
          let g := (reversion.trans f).trans reversion
          have hg023 : g zeroTwoThree = zeroTwoThree := by
            dsimp [g]
            simp only [reversion_zeroTwoThree,
              aut_zeroOneThree_of_fix_zeroTwoThree f hf, reversion_zeroOneThree]
          set X' := reversion X₀
          set Y' := g X'
          have hY'_eq : Y' = reversion Y := by
            dsimp [Y', g, X']
            simp only [reversion_reversion, Y]
          have hX'_dim : boxingDimNat X' = r + 1 := (boxingDimNat_reversion X₀).trans hX_dim
          have hY'_dim : boxingDimNat Y' = s + 1 := by
            rw [hY'_eq, boxingDimNat_reversion, hY_dim]
          obtain ⟨loX', hiX', hleX', hsepX', hloX'0, hhiX'_last, hcovX'⟩ :=
            exists_ordered_nat_intervals hX'_dim
          obtain ⟨loY', hiY', hleY', hsepY', hloY'0, hhiY'_last, hcovY'⟩ :=
            exists_ordered_nat_intervals hY'_dim
          have hlo'_eq : loX' ⟨0, by omega⟩ = loY' ⟨0, by omega⟩ := by
            change loX' 0 = loY' 0
            exact hloX'0.trans hloY'0.symm
          have hhiX'_0 : hiX' 0 = natMax X₀ - loX (Fin.last r) :=
            reversion_first_hi_eq hr loX hiX hleX hsepX hhiX_last hcovX
              loX' hiX' hleX' hsepX' hloX'0 hcovX'
          have hhiY'_0 : hiY' 0 = natMax Y - loY (Fin.last s) := by
            have hcovY'_rev : ∀ z, z ∈ reversion Y ↔ ∃ i, loY' i ≤ z ∧ z ≤ hiY' i :=
              fun z ↦ hY'_eq ▸ hcovY' z
            exact reversion_first_hi_eq (by omega) loY hiY hleY hsepY hhiY_last hcovY
              loY' hiY' hleY' hsepY' hloY'0 hcovY'_rev
          have hlo_r_eq : loX (Fin.last r) = loY ⟨r, by omega⟩ := by
            have h1 : (⟨u, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hur_eq
            have h2 : (⟨u, by omega⟩ : Fin (s + 1)) = ⟨r, by omega⟩ := Fin.ext hur_eq
            rwa [← h1, ← h2]
          have hsep_rs : hiY ⟨r, by omega⟩ + 2 ≤ loY (Fin.last s) :=
            sep_intervals_mono_all hleY hsepY (Fin.lt_def.mpr (by simpa using hrs_lt))
          have hle_lastY := hhiY_last ▸ hleY (Fin.last s)
          have hhi_lt' : hiY' ⟨0, by omega⟩ < hiX' ⟨0, by omega⟩ := by
            change hiY' 0 < hiX' 0
            rw [hhiX'_0, hhiY'_0, hmaxY]
            have := hleY ⟨r, by omega⟩
            omega
          exact caseB2_elim hIH hg023 loX' hiX' hleX' hsepX' hhiX'_last hcovX'
            loY' hiY' hleY' hsepY' hhiY'_last hcovY' (u := 0) hr (by omega) hlo'_eq hhi_lt'
        · rcases lt_or_gt_of_ne hhi_ne with hhi_lt | hhi_gt
          · -- Case B1: `u < r`, `hiX u < hiY u`
            set uX : Fin (r + 1) := ⟨u, by omega⟩
            set uY : Fin (s + 1) := ⟨u, by omega⟩
            set c := hiY uY + 1
            set Mlast := max (loX (Fin.last r)) (loY (Fin.last s))
            set nZ := c + Mlast + 2
            set b := nZ * c + nZ * (nZ + 1) / 2
            have han : c + 1 ≤ nZ := by omega
            have hc1 : 1 ≤ c := by omega
            have hb_ge : c + Mlast ≤ b := by
              have hmul : nZ * 1 ≤ nZ * c := Nat.mul_le_mul_left nZ hc1
              omega
            have hcb : c ≤ b := by omega
            have hXZ_eq : ∀ z, z ∈ X₀ + natTwoInterval c b ↔
                z ∈ X₀ ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax X₀ + b := by
              intro z
              have h1 := add_natTwoInterval_mem_iff (A := X₀) (p := loX (Fin.last r)) (c := c)
                (b := b) hc1 hcb (hhiX_last ▸ hleX (Fin.last r))
                (fun x hx1 hx2 ↦ (hcovX x).mpr ⟨Fin.last r, hx1, hhiX_last.symm ▸ hx2⟩)
                (by omega) z
              simpa [mem_natTwoInterval] using h1
            have hYZ_eq : ∀ z, z ∈ Y + natTwoInterval c b ↔
                z ∈ Y ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax X₀ + b := by
              intro z
              have h1 := add_natTwoInterval_mem_iff (A := Y) (p := loY (Fin.last s)) (c := c)
                (b := b) hc1 hcb (hhiY_last ▸ hleY (Fin.last s))
                (fun y hy1 hy2 ↦ (hcovY y).mpr ⟨Fin.last s, hy1, hhiY_last.symm ▸ hy2⟩)
                (by omega) z
              simpa [mem_natTwoInterval, hmaxY] using h1
            have hloY_mono : ∀ i : Fin (s + 1), uY ≤ i → loY uY ≤ loY i := fun i hui ↦ by
              rcases eq_or_lt_of_le hui with rfl | hlt
              · exact le_rfl
              · have := sep_intervals_mono_all hleY hsepY hlt
                have := hleY uY
                omega
            have hhiY_le : ∀ i : Fin (s + 1), hiY i ≤ natMax Y := fun i ↦
              le_natMax ((hcovY _).mpr ⟨i, hleY i, le_rfl⟩)
            have hc_lt_mu : c < natMax X₀ := by
              have hus : u < s := by omega
              have hlt : hiY uY + 2 ≤ loY (Fin.last s) :=
                sep_intervals_mono_all hleY hsepY (Fin.lt_def.mpr (by dsimp [uY]; simpa using hus))
              have hle_last := hleY (Fin.last s)
              rw [hhiY_last, hmaxY] at hle_last
              omega
            have hfXZ_dim : boxingDimNat (f (X₀ + natTwoInterval c b)) ≤ u + 1 := by
              have hZ_fix : f (natTwoInterval c b) = natTwoInterval c b :=
                aut_natTwoInterval_sum_bound hf han
              rw [map_add, hZ_fix]
              have hYZ_eq' : ∀ z, z ∈ Y + natTwoInterval c b ↔
                  z ∈ Y ∨ z = 0 ∨ c ≤ z ∧ z ≤ natMax Y + b := by
                intro z; rw [hYZ_eq z, hmaxY]
              exact union_natTwoInterval_tail_boxingDimNat_le loY hiY hcovY uY
                (by have := hleY uY; omega) le_rfl hloY_mono hhiY_le hYZ_eq'
            have hXZ_dim : boxingDimNat (X₀ + natTwoInterval c b) ≤ r + 1 := by
              let lo' : Fin (r + 1) → ℕ :=
                fun i ↦ if i.1 < r then loX i else min (loX (Fin.last r)) c
              let hi' : Fin (r + 1) → ℕ :=
                fun i ↦ if i.1 < r then hiX i else natMax X₀ + b
              refine boxingDimNat_le_of_cover lo' hi' fun z ↦ ?_
              rw [hXZ_eq z]
              constructor
              · rintro (hzX | rfl | ⟨hcz, hzb⟩)
                · obtain ⟨j, hj1, hj2⟩ := (hcovX z).mp hzX
                  by_cases hjr : j.1 < r
                  · refine ⟨j, ?_, ?_⟩
                    · simp only [lo', hjr, ↓reduceIte]; exact hj1
                    · simp only [hi', hjr, ↓reduceIte]; exact hj2
                  · have hj_eq : j = Fin.last r := Fin.ext (by have := j.isLt; simp; omega)
                    rw [hj_eq] at hj1 hj2
                    rw [hhiX_last] at hj2
                    refine ⟨Fin.last r, ?_, ?_⟩
                    · simp only [lo', Fin.val_last, lt_self_iff_false, ↓reduceIte]
                      exact min_le_of_left_le hj1
                    · simp only [hi', Fin.val_last, lt_self_iff_false, ↓reduceIte]
                      omega
                · refine ⟨0, ?_, ?_⟩
                  · simp only [lo', Fin.val_zero, show 0 < r from hr, ↓reduceIte, hloX0]
                    exact Nat.zero_le _
                  · simp only [hi', Fin.val_zero, show 0 < r from hr, ↓reduceIte]
                    exact Nat.zero_le _
                · refine ⟨Fin.last r, ?_, ?_⟩
                  · simp only [lo', Fin.val_last, lt_self_iff_false, ↓reduceIte]
                    exact min_le_of_right_le hcz
                  · simp only [hi', Fin.val_last, lt_self_iff_false, ↓reduceIte]
                    exact hzb
              · rintro ⟨i, hi1, hi2⟩
                dsimp [lo', hi'] at hi1 hi2
                split_ifs at hi1 hi2 with hir
                · exact Or.inl ((hcovX z).mpr ⟨i, hi1, hi2⟩)
                · by_cases hzc : c ≤ z
                  · exact Or.inr (Or.inr ⟨hzc, hi2⟩)
                  · have hzx : loX (Fin.last r) ≤ z := by omega
                    exact Or.inl ((hcovX z).mpr ⟨Fin.last r, hzx, by omega⟩)
            have hXZ_fixed : f (X₀ + natTwoInterval c b) = X₀ + natTwoInterval c b := by
              rcases eq_or_lt_of_le hXZ_dim with hEq | hLt
              · exact hX_min (X₀ + natTwoInterval c b) hEq (by omega)
              · exact hIH f hf (X₀ + natTwoInterval c b) (by omega)
            have hZ_fixed : f (natTwoInterval c b) = natTwoInterval c b :=
              aut_natTwoInterval_sum_bound hf han
            have hsum_eq : Y + natTwoInterval c b = X₀ + natTwoInterval c b := by
              calc Y + natTwoInterval c b = f X₀ + f (natTwoInterval c b) := by rw [hZ_fixed]
                _ = f (X₀ + natTwoInterval c b) := (map_add f _ _).symm
                _ = X₀ + natTwoInterval c b := hXZ_fixed
            set w := hiX uX + 1
            have hw_in_YZ : w ∈ Y + natTwoInterval c b := by
              rw [hYZ_eq]
              refine Or.inl ((hcovY w).mpr ⟨uY, ?_, ?_⟩)
              · have := hleX uX; omega
              · omega
            have hw_in_XZ : w ∈ X₀ + natTwoInterval c b := hsum_eq ▸ hw_in_YZ
            rw [hXZ_eq] at hw_in_XZ
            rcases hw_in_XZ with hwX | hw0 | ⟨hwc, _⟩
            · obtain ⟨j, hj1, hj2⟩ := (hcovX w).mp hwX
              rcases le_or_gt j.1 u with hju | hju
              · have hj_le : hiX j ≤ hiX uX := by
                  rcases eq_or_lt_of_le (show j ≤ uX from hju) with hjeq | hjlt
                  · rw [hjeq]
                  · have := sep_intervals_mono_all hleX hsepX hjlt
                    have := hleX uX
                    omega
                omega
              · have hu_lt : uX < j := Fin.mk_lt_mk.mpr hju
                have := sep_intervals_mono_all hleX hsepX hu_lt
                omega
            · omega
            · omega
          · -- Case B2: `u < r`, `hiY u < hiX u`
            exact caseB2_elim hIH hf loX hiX hleX hsepX hhiX_last hcovX
              loY hiY hleY hsepY hhiY_last hcovY hur_lt (by omega) hlo_ne hhi_gt

end MainTheoremProof

/-! ### 2. Main Theorem `thm:main` and `ZMod 2` group isomorphism -/

section MainTheoremCorollaries

/-- Every automorphism of `𝒫_{fin,0}(ℕ)` fixing `{0, 2, 3}` is the identity (`sect_2.tex:335`). -/
theorem aut_eq_refl_of_fix_zeroTwoThree {f : AddAut (ReducedFinAddPowerMonoid ℕ)}
    (hf : f zeroTwoThree = zeroTwoThree) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) :=
  DFunLike.ext f _ fun X ↦ aut_eq_refl_of_boxingDimNat_le (boxingDimNat X) f hf X le_rfl

/-- **Main Theorem (`thm:main`)**: the only automorphisms of `𝒫_{fin,0}(ℕ)` are the identity and
the reversion map `X ↦ max X - X` (`sect_2.tex:329–331`). -/
theorem aut_eq_refl_or_reversion (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) ∨ f = reversion := by
  rcases aut_zeroTwoThree f with h013 | h023
  · right
    have hrev_fix : reversal f zeroTwoThree = zeroTwoThree := by
      rw [reversal_apply, h013, reversion_zeroOneThree]
    have hrev_id : reversal f = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) :=
      aut_eq_refl_of_fix_zeroTwoThree hrev_fix
    calc f = reversal (reversal f) := (reversal_involutive f).symm
      _ = reversal (AddEquiv.refl (ReducedFinAddPowerMonoid ℕ)) := by rw [hrev_id]
      _ = reversion := rfl
  · left
    exact aut_eq_refl_of_fix_zeroTwoThree h023

/-- Section 3 Remark (`sect_2.tex:470`): the only surjective endomorphisms of `𝒫_{fin,0}(ℕ)`
are the identity and `reversion`. -/
theorem surjective_endo_eq_id_or_reversion
    (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ)
    (hf : Function.Surjective f) :
    f = AddMonoidHom.id (ReducedFinAddPowerMonoid ℕ) ∨
      f = reversion.toAddMonoidHom := by
  obtain ⟨φ, rfl⟩ := (endo_surjective_iff_aut f).mp hf
  rcases aut_eq_refl_or_reversion φ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Group isomorphism between `Multiplicative (AddAut (ReducedFinAddPowerMonoid ℕ))` and
`Multiplicative (ZMod 2)` (`sect_2.tex:486`). -/
noncomputable def autMulEquivZModTwo :
    Multiplicative (AddAut (ReducedFinAddPowerMonoid ℕ)) ≃* Multiplicative (ZMod 2) where
  toFun x := by
    classical
    exact if x.toAdd = AddEquiv.refl _ then Multiplicative.ofAdd (0 : ZMod 2)
      else Multiplicative.ofAdd (1 : ZMod 2)
  invFun y := if y.toAdd = 0 then Multiplicative.ofAdd (AddEquiv.refl _)
    else Multiplicative.ofAdd reversion
  left_inv x := by
    classical
    rcases aut_eq_refl_or_reversion x.toAdd with hx | hx
    · apply Multiplicative.toAdd.injective
      change (if (if x.toAdd = AddEquiv.refl _ then (0 : ZMod 2) else 1) = 0 then
        AddEquiv.refl _ else reversion) = x.toAdd
      simp [hx]
    · apply Multiplicative.toAdd.injective
      change (if (if x.toAdd = AddEquiv.refl _ then (0 : ZMod 2) else 1) = 0 then
        AddEquiv.refl _ else reversion) = x.toAdd
      simp [hx, reversion_ne_refl]
  right_inv y := by
    classical
    rcases eq_or_ne y.toAdd 0 with hy | hy
    · apply Multiplicative.toAdd.injective
      have h0 : AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) = 0 := rfl
      simp [hy, h0]
    · have hy1 : y.toAdd = 1 := by
        have hlt : y.toAdd.val < 2 := ZMod.val_lt y.toAdd
        have hne0 : y.toAdd.val ≠ 0 := fun h0 ↦ hy (ZMod.val_injective 2 (by simpa using h0))
        exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
      apply Multiplicative.toAdd.injective
      simp [hy1, reversion_ne_refl]
  map_mul' x y := by
    classical
    have hrev : reversion ≠ AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := reversion_ne_refl
    have hrr : reversion + reversion = (0 : AddAut (ReducedFinAddPowerMonoid ℕ)) :=
      reversion_trans_reversion
    have h0 : AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) = 0 := rfl
    rcases aut_eq_refl_or_reversion x.toAdd with hx | hx <;>
      rcases aut_eq_refl_or_reversion y.toAdd with hy | hy
    · have hxy : (x * y).toAdd = AddEquiv.refl _ := by rw [toAdd_mul, hx, hy, h0, zero_add]
      simp only [hx, hy, hxy, ↓reduceIte]
      rfl
    · have hxy : (x * y).toAdd = reversion := by rw [toAdd_mul, hx, hy, h0, zero_add]
      simp only [hx, hy, hxy, hrev, ↓reduceIte]
      rfl
    · have hxy : (x * y).toAdd = reversion := by rw [toAdd_mul, hx, hy, h0, add_zero]
      simp only [hx, hy, hxy, hrev, ↓reduceIte]
      rfl
    · have hxy : (x * y).toAdd = AddEquiv.refl _ := by rw [toAdd_mul, hx, hy, hrr, ← h0]
      simp only [hx, hy, hxy, hrev, ↓reduceIte]
      decide

/-- The automorphism group of `𝒫_{fin,0}(ℕ)` has cardinality `2` (`sect_2.tex:486`). -/
theorem natCard_aut_eq_two : Nat.card (AddAut (ReducedFinAddPowerMonoid ℕ)) = 2 := by
  have h1 : Nat.card (AddAut (ReducedFinAddPowerMonoid ℕ)) =
      Nat.card (Multiplicative (AddAut (ReducedFinAddPowerMonoid ℕ))) :=
    Nat.card_congr Multiplicative.ofAdd
  rw [h1, Nat.card_congr autMulEquivZModTwo.toEquiv]
  have h2 : Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
    Nat.card_congr Multiplicative.toAdd
  rw [h2, Nat.card_zmod]

/-- Section 1 & 4: the augmentation embedding `Aut(ℕ, +) ↪ Aut(𝒫_{fin,0}(ℕ))` is not surjective
(`sect_1.tex:38`, `sect_2.tex:499`). -/
theorem addAutHom_nat_not_surjective :
    ¬ Function.Surjective (ReducedFinAddPowerMonoid.addAutHom (M := ℕ)) := by
  intro hsurj
  obtain ⟨φ, hφ⟩ := hsurj reversion
  exact reversion_notMem_range_addAutHom ⟨φ, hφ⟩

end MainTheoremCorollaries

end Papers.arxiv_2312_04439
