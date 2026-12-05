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

public import Papers.arxiv_2312_04439.GapSet

import Mathlib.Tactic.Linarith

/-!
# Disproofs and Sharp Repairs for `arXiv:2312.04439v2` and Historical Draft Notes

This module formalizes compiling counterexamples on genuine carriers (satisfying every standing and
local assumption of the source paper) and sharp repaired statements for the proof discrepancy in
the compiled `v2` source (`{main.tex,sect_1.tex,sect_2.tex}`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439v2`), together with two historical
`v1` draft notes that are already resolved or omitted in `v2`:

1. **Reversal evaluation identity (`sect_2.tex:193–195`, Eq. `equ:involutive-behavior`)**:
   the proof of Lemma `lem:reversion` writes `f*(f*(X)) = max f*(X) - f*(X) = f(X)`. Taking
   `f = reversion` (`f* = id`) and `X = {0, 1, 3}` gives
   `f*(f*(X)) = {0, 1, 3} ≠ {0, 2, 3} = f(X)` (`reversal_apply_self_counterexample`). The sharp
   identity corresponding to `max f*(X) - f*(X)` is `reversion (reversal f X) = f X`
   (`reversion_reversal_apply`).
2. **Historical `v1` draft note — maximum-gap shift equality (resolved in `v2` `sect_2.tex`)**:
   an earlier `v1` draft used `h = d - 2` for `d := maxGap(f(X)) ≥ 2`, where
   `f(X) + ⟦0, d - 2⟧ < ⟦0, d - 2 + max f(X)⟧` holds strictly (`maxGap_sub_two_add_natIcc_lt`,
   `maxGap_sub_two_shift_counterexample`). The compiled `v2` `sect_2.tex` already uses `h = d - 1`
   throughout (`maxGap_sub_one_shift_repaired`).
3. **Historical `v1` draft note — max-shifted injective map (omitted in `v2` `sect_2.tex`)**:
   an earlier `v1` draft remark claimed that for an injective endomorphism `f` of `𝒫_{fin,0}(ℕ)`,
   the map `X ↦ {0, max f(X)} + f(X)` is an injective endomorphism. We prove that the map is
   indeed injective (`injective_pair_natMax_add`), and give an explicit counterexample (`f = id`,
   `X = {0, 1}`, `Y = {0, 3}`) showing it fails additivity
   (`pair_natMax_add_not_addMonoidHom_counterexample`).
   This remark is omitted in the compiled `v2` `sect_2.tex`.

## Main declarations

* `Papers.«arxiv-2312.04439».reversal_apply_self_counterexample`,
  `Papers.«arxiv-2312.04439».reversion_reversal_apply`
* `Papers.«arxiv-2312.04439».maxGap_sub_two_add_natIcc_lt`,
  `Papers.«arxiv-2312.04439».maxGap_sub_two_shift_counterexample`,
  `Papers.«arxiv-2312.04439».maxGap_sub_one_shift_repaired`
* `Papers.«arxiv-2312.04439».injective_pair_natMax_add`,
  `Papers.«arxiv-2312.04439».pair_natMax_add_not_addMonoidHom_counterexample`

## Source correspondence (`arXiv:2312.04439v2`)

* `sect_2.tex:193–195` (`\label{equ:involutive-behavior}`):
  `reversal_apply_self_counterexample`, `reversion_reversal_apply`.
* `v1` draft notes (already fixed/omitted in `v2` `sect_2.tex`):
  `maxGap_sub_two_add_natIcc_lt`, `maxGap_sub_two_shift_counterexample`,
  `maxGap_sub_one_shift_repaired`, `injective_pair_natMax_add`,
  `pair_natMax_add_not_addMonoidHom_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Eq. `equ:involutive-behavior` (`sect_2.tex:193–195`) -/

/-- Counterexample to Eq. `equ:involutive-behavior` (`sect_2.tex:193–195`): for `f = reversion`
and `X = {0, 1, 3}`, `f*(f*(X)) = {0, 1, 3} ≠ {0, 2, 3} = f(X)`. -/
theorem reversal_apply_self_counterexample :
    ∃ (f : AddAut (ReducedFinAddPowerMonoid ℕ)) (X : ReducedFinAddPowerMonoid ℕ),
      reversal f (reversal f X) ≠ f X := by
  refine ⟨reversion, zeroOneThree, ?_⟩
  have hrev : reversal reversion = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := by
    ext A x
    change x ∈ reversion (reversion A) ↔ x ∈ A
    rw [reversion_reversion]
  rw [hrev, AddEquiv.refl_apply, AddEquiv.refl_apply, reversion_zeroOneThree]
  exact zeroOneThree_ne_zeroTwoThree

/-- Sharp repaired identity for `sect_2.tex:194`: applying `reversion` to `reversal f X`
always recovers `f X`. -/
theorem reversion_reversal_apply (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) :
    reversion (reversal f X) = f X := by
  rw [reversal_apply, reversion_reversion]

/-! ### 2. Historical `v1` draft note: shift step in Lemma `lem:max-delta-preserving` -/

/-- Whenever `2 ≤ natMaxGap (f X)`, the shift `f X + ⟦0, d - 2⟧` is strictly smaller than
`⟦0, d - 2 + max f(X)⟧` (historical `v1` draft note; `v2` `sect_2.tex` already uses `d - 1`). -/
theorem maxGap_sub_two_add_natIcc_lt (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) (hd : 2 ≤ natMaxGap (f X)) :
    f X + natIcc (natMaxGap (f X) - 2) < natIcc (natMaxGap (f X) - 2 + natMax (f X)) := by
  rw [add_comm (natMaxGap (f X) - 2)]
  exact (add_natIcc_lt_natIcc_iff (f X) (natMaxGap (f X) - 2)).mpr (by omega)

/-- Concrete counterexample to the `d - 2` shift (historical `v1` draft note; `v2` `sect_2.tex`
already uses `d - 1`): taking `f = id` and `X = {0, 2}`, we have `d = maxGap(f(X)) = 2` and
`f(X) + ⟦0, 0⟧ = {0, 2} ≠ {0, 1, 2}`. -/
theorem maxGap_sub_two_shift_counterexample :
    ∃ (f : AddAut (ReducedFinAddPowerMonoid ℕ)) (X : ReducedFinAddPowerMonoid ℕ),
      2 ≤ natMaxGap (f X) ∧
        f X + natIcc (natMaxGap (f X) - 2) ≠ natIcc (natMaxGap (f X) - 2 + natMax (f X)) := by
  refine ⟨AddEquiv.refl (ReducedFinAddPowerMonoid ℕ), pair 2, ?_, ?_⟩
  · simp
  · have hlt := maxGap_sub_two_add_natIcc_lt (AddEquiv.refl _) (pair 2) (by simp)
    exact hlt.ne

/-- Shift identity used in `v2` `sect_2.tex` (`lem:max-delta-preserving`): shifting by `d - 1`
(where `d = maxGap(f(X)) ≥ 2`) yields the full interval `⟦0, d - 1 + max f(X)⟧`. -/
theorem maxGap_sub_one_shift_repaired (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) (hd : 2 ≤ natMaxGap (f X)) :
    f X + natIcc (natMaxGap (f X) - 1) = natIcc (natMaxGap (f X) - 1 + natMax (f X)) := by
  rw [add_comm (natMaxGap (f X) - 1)]
  by_contra hne
  have hlt := lt_of_le_of_ne (add_natIcc_le_natIcc (f X) (natMaxGap (f X) - 1)) hne
  have hle := (add_natIcc_lt_natIcc_iff (f X) (natMaxGap (f X) - 1)).mp hlt
  omega

/-! ### 3. Historical `v1` draft note: max-shifted map -/

private lemma mem_pair_natMax_add_iff_of_le {A : ReducedFinAddPowerMonoid ℕ} {z : ℕ}
    (hz : z ≤ natMax A) : z ∈ pair (natMax A) + A ↔ z ∈ A := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp h
    rcases mem_pair_iff.mp hu with rfl | rfl
    · simpa using hv
    · have hv0 : v = 0 := by omega
      subst hv0
      simpa using natMax_mem A
  · intro h
    exact mem_add.mpr ⟨0, (pair (natMax A)).zero_mem, z, h, zero_add z⟩

/-- Whenever `f` is an injective endomorphism of `𝒫_{fin,0}(ℕ)`, `X ↦ {0, max f(X)} + f(X)` is
injective (historical `v1` draft note; omitted in `v2` `sect_2.tex`). -/
theorem injective_pair_natMax_add (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ)
    (hf : Function.Injective f) :
    Function.Injective fun X : ReducedFinAddPowerMonoid ℕ ↦ pair (natMax (f X)) + f X := by
  intro X Y hXY
  dsimp only at hXY
  have hmax : natMax (f X) = natMax (f Y) := by
    have h := congrArg natMax hXY
    rw [natMax_add, natMax_add, natMax_pair, natMax_pair] at h
    omega
  have hAB : f X = f Y := by
    ext z
    constructor
    · intro hz
      have hz_le : z ≤ natMax (f Y) := hmax ▸ le_natMax hz
      have hz_sum : z ∈ pair (natMax (f Y)) + f Y := by
        rw [← hXY]
        exact (mem_pair_natMax_add_iff_of_le (le_natMax hz)).mpr hz
      exact (mem_pair_natMax_add_iff_of_le hz_le).mp hz_sum
    · intro hz
      have hz_le : z ≤ natMax (f X) := hmax.symm ▸ le_natMax hz
      have hz_sum : z ∈ pair (natMax (f X)) + f X := by
        rw [hXY]
        exact (mem_pair_natMax_add_iff_of_le (le_natMax hz)).mpr hz
      exact (mem_pair_natMax_add_iff_of_le hz_le).mp hz_sum
  exact hf hAB

/-- Counterexample to additivity of `Z ↦ {0, max f(Z)} + f(Z)` (historical `v1` draft note;
omitted in `v2` `sect_2.tex`): for `f = id`, `X = {0, 1}`, and `Y = {0, 3}`, `2` lies in the RHS
sumset but not in the LHS value at `X + Y`. -/
theorem pair_natMax_add_not_addMonoidHom_counterexample :
    ∃ (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ),
      Function.Injective f ∧
        ∃ X Y : ReducedFinAddPowerMonoid ℕ,
          pair (natMax (f (X + Y))) + f (X + Y) ≠
            (pair (natMax (f X)) + f X) + (pair (natMax (f Y)) + f Y) := by
  refine ⟨AddMonoidHom.id (ReducedFinAddPowerMonoid ℕ), Function.injective_id, pair 1, pair 3, ?_⟩
  intro hEq
  have h2_rhs : (2 : ℕ) ∈
      (pair (natMax (pair 1)) + pair 1) + (pair (natMax (pair 3)) + pair 3) := by
    refine mem_add.mpr ⟨2, ?_, 0, (pair (natMax (pair 3)) + pair 3).zero_mem, add_zero 2⟩
    rw [natMax_pair]
    exact mem_add.mpr
      ⟨1, mem_pair_iff.mpr (Or.inr rfl), 1, mem_pair_iff.mpr (Or.inr rfl), rfl⟩
  have h2_lhs : (2 : ℕ) ∈ pair (natMax (pair 1 + pair 3)) + (pair 1 + pair 3) := by
    simpa only [AddMonoidHom.id_apply] using hEq.symm ▸ h2_rhs
  obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h2_lhs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hv
  rw [natMax_add, natMax_pair, natMax_pair] at hu
  rw [mem_pair_iff] at hu ha hb
  omega

end Papers.arxiv_2312_04439
