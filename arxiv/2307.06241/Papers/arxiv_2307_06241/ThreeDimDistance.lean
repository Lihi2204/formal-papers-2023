module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06241.ThreeDimCode
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Distance Bounds for the Three-Dimensional Quotient Toric Code (`[[21, 3, 3]]`, $q = 7$)

This module proves the check-weight and minimum-distance theorems for the three-dimensional
quotient toric CSS quantum code `quotientToricCode3D` constructed in
`Papers.arxiv_2307_06241.ThreeDimCode` (Section 4 of `arXiv:2307.06241v1`), under standard Lean
axioms:

1. **Weight-`4` `X`-checks and stabilizer parity**:
   Each `X`-check row of `quotientToricCode3D` has support cardinality `4`
   (`card_support_quotientToricCode3D_hX_row`, `xCheckWeight_quotientToricCode3D`), so every
   vector in `quotientToricCode3D.xStabilizerCode` has even Hamming weight.
2. **Exact `X`-distance `3` and `Z`-distance bound `≥ 4`**:
   `xDistENat_quotientToricCode3D : quotientToricCode3D.xDistENat = 3` (via an explicit
   weight-`3` logical `X`-operator supported on `{(0, torusStep3 0), (1, torusStep3 2),
   (2, torusStep3 2)}` and elimination of weight-`1` and weight-`2` `X`-normalizers) and
   `four_le_zDistENat_quotientToricCode3D : 4 ≤ quotientToricCode3D.zDistENat` (by slice
   counting along the three coordinate directions of `QuotientTorus3`).
3. **CSS minimum distance `dist = 3` ($t = 1$)**:
   `distENat_quotientToricCode3D`, `xDist_quotientToricCode3D`,
   `four_le_zDist_quotientToricCode3D`, and `dist_quotientToricCode3D`.

## Main declarations

* `card_support_quotientToricCode3D_hX_row`, `xCheckWeight_quotientToricCode3D`: every `X`-check
  row of `quotientToricCode3D` has weight `4`.
* `xDistENat_quotientToricCode3D`: `quotientToricCode3D.xDistENat = 3`.
* `four_le_zDistENat_quotientToricCode3D`: `4 ≤ quotientToricCode3D.zDistENat`.
* `distENat_quotientToricCode3D`: `quotientToricCode3D.distENat = 3`.
* `xDist_quotientToricCode3D`, `four_le_zDist_quotientToricCode3D`,
  `dist_quotientToricCode3D`: natural-number distance values (`dist = 3`).

## Source correspondence

* `Artigo_Quantum_Preprint.tex` (`arXiv:2307.06241v1`):
  * Section 4, minimum distance `d = 3` (`t = 1`) of the `[[21, 3, 3]]`
    three-dimensional quotient toric CSS code: `xCheckWeight_quotientToricCode3D`,
    `xDistENat_quotientToricCode3D`, `four_le_zDistENat_quotientToricCode3D`,
    `distENat_quotientToricCode3D`, `xDist_quotientToricCode3D`,
    `four_le_zDist_quotientToricCode3D`, `dist_quotientToricCode3D`.
-/

public section

open Finset Matrix
open scoped Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

section QuotientToricDistance3D

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | exact absurd rfl h | rfl

private lemma qt3_add_eq_right_iff (z u : QuotientTorus3) : z + u = u ↔ z = 0 :=
  ⟨fun h ↦ by simpa using congrArg (· - u) h, fun h ↦ by simp [h]⟩

private lemma qt3_add_left_eq_self_iff (y u : QuotientTorus3) : y + u = y ↔ u = 0 :=
  ⟨fun h ↦ by simpa using congrArg (· - y) h, fun h ↦ by simp [h]⟩

private lemma qt3_sub_eq_self_iff (y u : QuotientTorus3) : y - u = y ↔ u = 0 :=
  ⟨fun h ↦ neg_eq_zero.mp (by simpa [sub_eq_add_neg] using congrArg (· - y) h),
    fun h ↦ by simp [h]⟩

private lemma fin3_exhaust (a i₁ i₂ : Fin 3) (h0 : i₁ ≠ a) (h1 : i₂ ≠ a) (h2 : i₁ ≠ i₂)
    (b : Fin 3) : b = a ∨ b = i₁ ∨ b = i₂ := by
  revert a i₁ i₂ h0 h1 h2 b
  decide

private lemma card_support_quotientToricCode3D_hX_row_aux (a i₁ i₂ : Fin 3)
    (x : QuotientTorus3) (h0 : i₁ ≠ a) (h1 : i₂ ≠ a) (h2 : i₁ ≠ i₂) :
    (QuantumCoding.CSSCode.support (quotientToricCode3D.hX.row (a, x))).card = 4 := by
  have hrow : ∀ i : Fin 3, ∀ y : QuotientTorus3,
      quotientToricCode3D.hX (a, x) (i, y) ≠ 0 ↔
        (i = i₁ ∧ (y = x ∨ y = x - torusStep3 i₂)) ∨
        (i = i₂ ∧ (y = x ∨ y = x - torusStep3 i₁)) := by
    intro i y
    rw [quotientToricCode3D_hX_apply]
    rcases fin3_exhaust a i₁ i₂ h0 h1 h2 i with hi | hi | hi <;> rw [hi]
    · simp [Finset.sum_const_zero, h0.symm, h1.symm]
    · have hsum : (∑ b : Fin 3, if i₁ ≠ a ∧ b ≠ a ∧ b ≠ i₁ then
          (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)
          else 0) =
          (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 i₂ then 1 else 0) := by
        rw [Finset.sum_eq_single i₂]
        · simp only [eq_true h0, eq_true h1, eq_true h2.symm, true_and, ↓reduceIte]
        · intro b _ hb
          rcases fin3_exhaust a i₁ i₂ h0 h1 h2 b with hb' | hb' | hb' <;> rw [hb']
          · simp
          · simp
          · exact absurd hb' hb
        · intro hm; exact absurd (Finset.mem_univ i₂) hm
      rw [hsum]
      have hne : x ≠ x - torusStep3 i₂ :=
        fun h ↦ torusStep3_ne_zero i₂ ((qt3_sub_eq_self_iff x (torusStep3 i₂)).mp h.symm)
      by_cases hy1 : y = x <;> by_cases hy2 : y = x - torusStep3 i₂
      · exact absurd (hy1.symm.trans hy2) hne
      · simp [hy1, h2, hne]
      · simp [hy2, h2, torusStep3_ne_zero i₂]
      · simp [hy1, hy2, h2]
    · have hsum : (∑ b : Fin 3, if i₂ ≠ a ∧ b ≠ a ∧ b ≠ i₂ then
          (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 b then 1 else 0)
          else 0) =
          (if y = x then (1 : ZMod 2) else 0) + (if y = x - torusStep3 i₁ then 1 else 0) := by
        rw [Finset.sum_eq_single i₁]
        · simp only [eq_true h1, eq_true h0, eq_true h2, true_and, ↓reduceIte]
        · intro b _ hb
          rcases fin3_exhaust a i₁ i₂ h0 h1 h2 b with hb' | hb' | hb' <;> rw [hb']
          · simp
          · exact absurd hb' hb
          · simp
        · intro hm; exact absurd (Finset.mem_univ i₁) hm
      rw [hsum]
      have hne : x ≠ x - torusStep3 i₁ :=
        fun h ↦ torusStep3_ne_zero i₁ ((qt3_sub_eq_self_iff x (torusStep3 i₁)).mp h.symm)
      by_cases hy1 : y = x <;> by_cases hy2 : y = x - torusStep3 i₁
      · exact absurd (hy1.symm.trans hy2) hne
      · simp [hy1, h2.symm, hne]
      · simp [hy2, h2.symm, torusStep3_ne_zero i₁]
      · simp [hy1, hy2, h2.symm]
  have hsupp : QuantumCoding.CSSCode.support (quotientToricCode3D.hX.row (a, x)) =
      {(i₁, x), (i₁, x - torusStep3 i₂), (i₂, x), (i₂, x - torusStep3 i₁)} := by
    ext ⟨i, y⟩
    rw [QuantumCoding.CSSCode.mem_support_iff, Matrix.row_apply, hrow i y]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  have hne1 : x ≠ x - torusStep3 i₁ :=
    fun h ↦ torusStep3_ne_zero i₁ ((qt3_sub_eq_self_iff x (torusStep3 i₁)).mp h.symm)
  have hne2 : x ≠ x - torusStep3 i₂ :=
    fun h ↦ torusStep3_ne_zero i₂ ((qt3_sub_eq_self_iff x (torusStep3 i₂)).mp h.symm)
  rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne1]
  · simp [h2]
  · simp [hne2, h2]

/-- Every `X`-check row of `quotientToricCode3D` has support cardinality `4`. -/
theorem card_support_quotientToricCode3D_hX_row (e : Fin 3 × QuotientTorus3) :
    (QuantumCoding.CSSCode.support (quotientToricCode3D.hX.row e)).card = 4 := by
  rcases e with ⟨a, x⟩
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
  rcases ha with rfl | rfl | rfl
  · exact card_support_quotientToricCode3D_hX_row_aux 0 1 2 x (by decide) (by decide) (by decide)
  · exact card_support_quotientToricCode3D_hX_row_aux 1 0 2 x (by decide) (by decide) (by decide)
  · exact card_support_quotientToricCode3D_hX_row_aux 2 0 1 x (by decide) (by decide) (by decide)

/-- Every `X`-check generator of `quotientToricCode3D` has weight `4`. -/
theorem xCheckWeight_quotientToricCode3D (e : Fin 3 × QuotientTorus3) :
    quotientToricCode3D.xCheckWeight e = 4 := by
  rw [QuantumCoding.CSSCode.xCheckWeight_def, QuantumCoding.CSSCode.xSupport_def]
  exact card_support_quotientToricCode3D_hX_row e

private lemma card_symmDiff_eq (s t : Finset (Fin 3 × QuotientTorus3)) :
    (symmDiff s t).card = s.card + t.card - 2 * (s ∩ t).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h2
  omega

private lemma even_hammingNorm_of_mem_quotientToric_xStabilizer
    {v : Fin 3 × QuotientTorus3 → ZMod 2} (hv : v ∈ quotientToricCode3D.xStabilizerCode) :
    Even (hammingNorm v) := by
  rw [QuantumCoding.CSSCode.mem_xStabilizerCode_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  have hsum : a ᵥ* quotientToricCode3D.hX =
      ∑ e : Fin 3 × QuotientTorus3, a e • quotientToricCode3D.hX.row e := by
    ext p
    simp [Matrix.vecMul, dotProduct]
  rw [hsum, ← QuantumCoding.CSSCode.card_support_eq_hammingNorm]
  have hev : ∀ s : Finset (Fin 3 × QuotientTorus3),
      Even (QuantumCoding.CSSCode.support
        (∑ e ∈ s, a e • quotientToricCode3D.hX.row e)).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [Finset.sum_insert he, QuantumCoding.CSSCode.support_add_eq_symmDiff]
      have hrow_even : Even (QuantumCoding.CSSCode.support
          (a e • quotientToricCode3D.hX.row e)).card := by
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hz2 (a e) with h0 | h1
        · simp [h0]
        · rw [h1, one_smul, card_support_quotientToricCode3D_hX_row]
          exact ⟨2, rfl⟩
      rw [card_symmDiff_eq]
      obtain ⟨k₁, hk₁⟩ := hrow_even
      obtain ⟨k₂, hk₂⟩ := ih
      have _hinter :
          (QuantumCoding.CSSCode.support (a e • quotientToricCode3D.hX.row e) ∩
            QuantumCoding.CSSCode.support
              (∑ e' ∈ s, a e' • quotientToricCode3D.hX.row e')).card ≤
          (QuantumCoding.CSSCode.support (a e • quotientToricCode3D.hX.row e)).card :=
        Finset.card_le_card Finset.inter_subset_left
      refine ⟨k₁ + k₂ -
        (QuantumCoding.CSSCode.support (a e • quotientToricCode3D.hX.row e) ∩
          QuantumCoding.CSSCode.support
            (∑ e' ∈ s, a e' • quotientToricCode3D.hX.row e')).card, ?_⟩
      omega
  exact hev Finset.univ

/-- `quotientToricCode3D` has extended `X`-distance `xDistENat = 3`. -/
theorem xDistENat_quotientToricCode3D : quotientToricCode3D.xDistENat = 3 := by
  refine le_antisymm ?_ ?_
  · let v : Fin 3 × QuotientTorus3 → ZMod 2 :=
      QuantumCoding.CSSCode.ofSupport {(0, torusStep3 0), (1, torusStep3 2), (2, torusStep3 2)}
    have hv_norm : v ∈ quotientToricCode3D.xNormalizerCode := by
      rw [QuantumCoding.CSSCode.mem_xNormalizerCode_iff]
      ext z
      rw [quotientToricCode3D_hZ_mulVec_apply, Fin.sum_univ_three]
      simp only [v, QuantumCoding.CSSCode.ofSupport_apply, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Pi.zero_apply]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      have h1 : (z + torusStep3 0 = torusStep3 0) ↔ (z = 0) :=
        qt3_add_eq_right_iff z (torusStep3 0)
      have h2 : (z + torusStep3 1 = torusStep3 2) ↔ (z = torusStep3 0) := by
        rw [← torusStep3_zero_add_one]
        exact add_right_cancel_iff
      have h3 : (z + torusStep3 2 = torusStep3 2) ↔ (z = 0) :=
        qt3_add_eq_right_iff z (torusStep3 2)
      simp only [h01, h02, h10, h12, h20, h21, false_and, true_and,
        or_false, false_or, h1, h2, h3]
      set a0 : ZMod 2 := if z = 0 then 1 else 0
      set a1 : ZMod 2 := if z = torusStep3 0 then 1 else 0
      set a2 : ZMod 2 := if z = torusStep3 2 then 1 else 0
      calc
        (a1 + a0) + (a2 + a1) + (a2 + a0) = (a0 + a0) + (a1 + a1) + (a2 + a2) := by abel
        _ = 0 + 0 + 0 := by rw [zmod2_add_self a0, zmod2_add_self a1, zmod2_add_self a2]
        _ = 0 := by decide
    have hv_wt : hammingNorm v = 3 := by
      rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm,
        QuantumCoding.CSSCode.support_ofSupport,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simp
    have hv_not_stab : v ∉ quotientToricCode3D.xStabilizerCode := by
      intro hstab
      have hev := even_hammingNorm_of_mem_quotientToric_xStabilizer hstab
      rw [hv_wt] at hev
      exact absurd hev (by decide)
    exact (QuantumCoding.CSSCode.xDistENat_le_hammingNorm hv_norm hv_not_stab).trans_eq
      (by rw [hv_wt]; rfl)
  · rw [QuantumCoding.CSSCode.le_xDistENat_iff]
    intro v hv_norm hv_not_stab
    rw [QuantumCoding.CSSCode.mem_xNormalizerCode_iff] at hv_norm
    have hv0 : v ≠ 0 := fun h0 ↦ hv_not_stab (h0 ▸ quotientToricCode3D.xStabilizerCode.zero_mem)
    have hpos : 0 < (QuantumCoding.CSSCode.support v).card := by
      rw [QuantumCoding.CSSCode.card_support_eq_hammingNorm]
      exact hammingNorm_pos_iff.mpr hv0
    suffices hthree : 3 ≤ (QuantumCoding.CSSCode.support v).card by
      rw [QuantumCoding.CSSCode.card_support_eq_hammingNorm] at hthree
      exact Nat.cast_le.mpr hthree
    by_contra hlt
    have hcases : (QuantumCoding.CSSCode.support v).card = 1 ∨
        (QuantumCoding.CSSCode.support v).card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨⟨i, y⟩, hsupp⟩ := Finset.card_eq_one.mp h1
      have hv_eq : v = Pi.single (i, y) 1 := by
        rw [← QuantumCoding.CSSCode.ofSupport_support v, hsupp]
        ext ⟨i', y'⟩
        simp [QuantumCoding.CSSCode.ofSupport_apply, Pi.single_apply, eq_comm]
      have hy := congrFun hv_norm y
      rw [hv_eq, quotientToricCode3D_hZ_mulVec_apply, Pi.zero_apply] at hy
      rw [Finset.sum_eq_single i] at hy
      · have hne : y ≠ y + torusStep3 i :=
          fun h ↦ torusStep3_ne_zero i ((qt3_add_left_eq_self_iff y (torusStep3 i)).mp h.symm)
        simp [hne] at hy
      · intro j _ hji
        simp [hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · obtain ⟨p₁, p₂, hp12, hsupp⟩ := Finset.card_eq_two.mp h2
      have hv_eq : v = Pi.single p₁ 1 + Pi.single p₂ 1 := by
        rw [← QuantumCoding.CSSCode.ofSupport_support v, hsupp]
        ext p
        simp only [QuantumCoding.CSSCode.ofSupport_apply, Finset.mem_insert,
          Finset.mem_singleton, Pi.add_apply, Pi.single_apply]
        by_cases hp1 : p = p₁
        · subst hp1
          simp [hp12]
        · by_cases hp2 : p = p₂ <;> simp [hp1, hp2, hp12.symm]
      rcases p₁ with ⟨i₁, y₁⟩
      rcases p₂ with ⟨i₂, y₂⟩
      have hcol_eq : ∀ z : QuotientTorus3,
          quotientToricCode3D.hZ z (i₁, y₁) = quotientToricCode3D.hZ z (i₂, y₂) := by
        intro z
        have hz := congrFun hv_norm z
        rw [hv_eq, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at hz
        have hmul1 : (quotientToricCode3D.hZ *ᵥ Pi.single (i₁, y₁) 1) z =
            quotientToricCode3D.hZ z (i₁, y₁) :=
          congrFun (Matrix.mulVec_single_one quotientToricCode3D.hZ (i₁, y₁)) z
        have hmul2 : (quotientToricCode3D.hZ *ᵥ Pi.single (i₂, y₂) 1) z =
            quotientToricCode3D.hZ z (i₂, y₂) :=
          congrFun (Matrix.mulVec_single_one quotientToricCode3D.hZ (i₂, y₂)) z
        rw [hmul1, hmul2] at hz
        exact zmod2_eq_of_add_eq_zero hz
      have hy1_nonzero : quotientToricCode3D.hZ y₁ (i₁, y₁) = 1 := by
        have hne : y₁ ≠ y₁ + torusStep3 i₁ :=
          fun h ↦ torusStep3_ne_zero i₁ ((qt3_add_left_eq_self_iff y₁ (torusStep3 i₁)).mp h.symm)
        simp [quotientToricCode3D_hZ_apply, hne]
      have hy1_match := hcol_eq y₁
      rw [hy1_nonzero, quotientToricCode3D_hZ_apply] at hy1_match
      by_cases hy12 : y₂ = y₁
      · have hy1_shift := hcol_eq (y₁ - torusStep3 i₁)
        have hne1 : y₁ ≠ y₁ - torusStep3 i₁ :=
          fun h ↦ torusStep3_ne_zero i₁ ((qt3_sub_eq_self_iff y₁ (torusStep3 i₁)).mp h.symm)
        rw [quotientToricCode3D_hZ_apply, quotientToricCode3D_hZ_apply, hy12,
          sub_add_cancel] at hy1_shift
        simp only [eq_false hne1, ↓reduceIte, zero_add] at hy1_shift
        by_cases hshift : y₁ = y₁ - torusStep3 i₁ + torusStep3 i₂
        · have hi_eq : i₁ = i₂ := torusStep3_injective (by
            calc
              torusStep3 i₁ = y₁ - (y₁ - torusStep3 i₁) := (sub_sub_cancel y₁ _).symm
              _ = y₁ - (y₁ - torusStep3 i₂) := by rw [← sub_eq_iff_eq_add.mpr hshift]
              _ = torusStep3 i₂ := sub_sub_cancel y₁ _)
          exact hp12 (by simp [hi_eq, hy12])
        · simp only [eq_false hshift, ↓reduceIte] at hy1_shift
          exact absurd hy1_shift (by decide)
      · simp only [hy12, ↓reduceIte, zero_add] at hy1_match
        have hy2_eq : y₂ = y₁ + torusStep3 i₂ := by
          by_contra hne
          simp [hne] at hy1_match
        have hy1_shift := hcol_eq (y₁ - torusStep3 i₁)
        have hne1 : y₁ ≠ y₁ - torusStep3 i₁ :=
          fun h ↦ torusStep3_ne_zero i₁ ((qt3_sub_eq_self_iff y₁ (torusStep3 i₁)).mp h.symm)
        rw [quotientToricCode3D_hZ_apply, quotientToricCode3D_hZ_apply, hy2_eq,
          sub_add_cancel] at hy1_shift
        simp only [eq_false hne1, ↓reduceIte, zero_add] at hy1_shift
        by_cases h1 : y₁ + torusStep3 i₂ = y₁ - torusStep3 i₁
        · have hsum0 : torusStep3 i₁ + torusStep3 i₂ = 0 := by
            calc
              torusStep3 i₁ + torusStep3 i₂ = (y₁ + torusStep3 i₂) - (y₁ - torusStep3 i₁) := by
                abel
              _ = 0 := sub_eq_zero.mpr h1
          exact torusStep3_add_ne_zero i₁ i₂ hsum0
        · by_cases h2' : y₁ + torusStep3 i₂ = (y₁ - torusStep3 i₁) + torusStep3 i₂
          · exact absurd (add_right_cancel h2') hne1
          · simp only [eq_false h1, eq_false h2', ↓reduceIte, add_zero] at hy1_shift
            exact absurd hy1_shift (by decide)

private lemma hX_mulVec_eq_pair {w : Fin 3 × QuotientTorus3 → ZMod 2}
    {a i b : Fin 3} (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) (x : QuotientTorus3) :
    (quotientToricCode3D.hX *ᵥ w) (a, x) =
      (w (i, x) + w (i, x - torusStep3 b)) + (w (b, x) + w (b, x - torusStep3 i)) := by
  rw [quotientToricCode3D_hX_mulVec_apply]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide
  rcases ha with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | exact absurd rfl hai
      | exact absurd rfl hbi
      | (simp only [Fin.sum_univ_three, ne_eq, Fin.reduceEq, not_true_eq_false,
           not_false_eq_true, and_self, and_true, and_false, ↓reduceIte,
           add_zero, zero_add]; done)
      | (simp only [Fin.sum_univ_three, ne_eq, Fin.reduceEq, not_true_eq_false,
           not_false_eq_true, and_self, and_true, and_false, ↓reduceIte,
           add_zero, zero_add]; abel)

private lemma zNormalizer_slice_card_eq_one_imp {w : Fin 3 × QuotientTorus3 → ZMod 2}
    (hw : quotientToricCode3D.hX *ᵥ w = 0) {i a b : Fin 3}
    (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (hcard : (Finset.univ.filter fun y : QuotientTorus3 ↦ w (i, y) ≠ 0).card = 1) :
    2 ≤ (Finset.univ.filter fun y : QuotientTorus3 ↦ w (b, y) ≠ 0).card := by
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard
  have hw_i : ∀ y : QuotientTorus3, w (i, y) = if y = y₀ then 1 else 0 := by
    intro y
    by_cases hy : y = y₀
    · have hmem : y ∈ Finset.univ.filter fun z : QuotientTorus3 ↦ w (i, z) ≠ 0 := by
        rw [hy₀, Finset.mem_singleton]
        exact hy
      rw [Finset.mem_filter] at hmem
      simp only [eq_true hy, ↓reduceIte]
      exact zmod2_eq_one_of_ne_zero hmem.2
    · have hnot : y ∉ Finset.univ.filter fun z : QuotientTorus3 ↦ w (i, z) ≠ 0 := by
        rw [hy₀, Finset.mem_singleton]
        exact hy
      rw [Finset.mem_filter, not_and, not_not] at hnot
      simp only [eq_false hy, ↓reduceIte]
      exact hnot (Finset.mem_univ y)
  have hedge : ∀ x : QuotientTorus3,
      (w (i, x) + w (i, x - torusStep3 b)) + (w (b, x) + w (b, x - torusStep3 i)) = 0 := by
    intro x
    have hx := congrFun hw (a, x)
    rw [hX_mulVec_eq_pair hab hai hbi x, Pi.zero_apply] at hx
    exact hx
  have he1 := hedge y₀
  have hne_sub : y₀ - torusStep3 b ≠ y₀ :=
    fun h ↦ torusStep3_ne_zero b ((qt3_sub_eq_self_iff y₀ (torusStep3 b)).mp h)
  rw [hw_i y₀, hw_i (y₀ - torusStep3 b)] at he1
  simp only [↓reduceIte, eq_false hne_sub, add_zero] at he1
  have he2 := hedge (y₀ + torusStep3 b)
  have hne_add : y₀ + torusStep3 b ≠ y₀ :=
    fun h ↦ torusStep3_ne_zero b ((qt3_add_left_eq_self_iff y₀ (torusStep3 b)).mp h)
  rw [hw_i (y₀ + torusStep3 b), hw_i (y₀ + torusStep3 b - torusStep3 b)] at he2
  simp only [eq_false hne_add, add_sub_cancel_right, ↓reduceIte, zero_add] at he2
  have hex1 : ∃ z₁ ∈ ({y₀, y₀ - torusStep3 i} : Finset QuotientTorus3), w (b, z₁) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hb1 : w (b, y₀) = 0 := hall y₀ (by simp)
    have hb2 : w (b, y₀ - torusStep3 i) = 0 := hall (y₀ - torusStep3 i) (by simp)
    rw [hb1, hb2] at he1
    exact absurd he1 (by decide)
  have hex2 : ∃ z₂ ∈ ({y₀ + torusStep3 b, y₀ + torusStep3 b - torusStep3 i} :
      Finset QuotientTorus3), w (b, z₂) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hb1 : w (b, y₀ + torusStep3 b) = 0 := hall (y₀ + torusStep3 b) (by simp)
    have hb2 : w (b, y₀ + torusStep3 b - torusStep3 i) = 0 :=
      hall (y₀ + torusStep3 b - torusStep3 i) (by simp)
    rw [hb1, hb2] at he2
    exact absurd he2 (by decide)
  obtain ⟨z₁, hz1_mem, hz1_ne⟩ := hex1
  obtain ⟨z₂, hz2_mem, hz2_ne⟩ := hex2
  have hz12 : z₁ ≠ z₂ := by
    intro heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_mem hz2_mem
    rcases hz1_mem with hz1 | hz1 <;> rcases hz2_mem with hz2 | hz2 <;>
      rw [heq, hz2] at hz1
    · exact torusStep3_ne_zero b ((qt3_add_left_eq_self_iff y₀ (torusStep3 b)).mp hz1)
    · have hdiff : torusStep3 b - torusStep3 i = 0 := by
        calc
          torusStep3 b - torusStep3 i = (y₀ + torusStep3 b - torusStep3 i) - y₀ := by abel
          _ = 0 := sub_eq_zero.mpr hz1
      exact hbi (torusStep3_injective (sub_eq_zero.mp hdiff))
    · have hsum0 : torusStep3 i + torusStep3 b = 0 := by
        calc
          torusStep3 i + torusStep3 b = (y₀ + torusStep3 b) - (y₀ - torusStep3 i) := by abel
          _ = 0 := sub_eq_zero.mpr hz1
      exact torusStep3_add_ne_zero i b hsum0
    · have hbe : torusStep3 b = 0 := by
        calc
          torusStep3 b = (y₀ + torusStep3 b - torusStep3 i) - (y₀ - torusStep3 i) := by abel
          _ = 0 := sub_eq_zero.mpr hz1
      exact torusStep3_ne_zero b hbe
  have hsub : ({z₁, z₂} : Finset QuotientTorus3) ⊆
      Finset.univ.filter fun y : QuotientTorus3 ↦ w (b, y) ≠ 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter]
    rcases hz with rfl | rfl
    · exact ⟨Finset.mem_univ _, hz1_ne⟩
    · exact ⟨Finset.mem_univ _, hz2_ne⟩
  calc
    2 = ({z₁, z₂} : Finset QuotientTorus3).card := (Finset.card_pair hz12).symm
    _ ≤ (Finset.univ.filter fun y : QuotientTorus3 ↦ w (b, y) ≠ 0).card :=
      Finset.card_le_card hsub

private lemma zNormalizer_slice_empty_imp {w : Fin 3 × QuotientTorus3 → ZMod 2}
    (hw : quotientToricCode3D.hX *ᵥ w = 0) {i a b : Fin 3}
    (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (hempty : (Finset.univ.filter fun y : QuotientTorus3 ↦ w (b, y) ≠ 0).card = 0) :
    (Finset.univ.filter fun y : QuotientTorus3 ↦ w (i, y) ≠ 0).card = 0 ∨
      (Finset.univ.filter fun y : QuotientTorus3 ↦ w (i, y) ≠ 0).card = 7 := by
  have hw_b : ∀ y : QuotientTorus3, w (b, y) = 0 := by
    intro y
    rw [Finset.card_eq_zero] at hempty
    have hnot : y ∉ Finset.univ.filter fun z : QuotientTorus3 ↦ w (b, z) ≠ 0 := by
      rw [hempty]
      exact Finset.notMem_empty y
    rw [Finset.mem_filter, not_and, not_not] at hnot
    exact hnot (Finset.mem_univ y)
  have hstep : ∀ x : QuotientTorus3, w (i, x) = w (i, x - torusStep3 b) := by
    intro x
    have hx := congrFun hw (a, x)
    rw [hX_mulVec_eq_pair hab hai hbi x, Pi.zero_apply, hw_b x, hw_b (x - torusStep3 i),
      add_zero, add_zero] at hx
    exact zmod2_eq_of_add_eq_zero hx
  have hconst : ∀ y : QuotientTorus3, w (i, y) = w (i, 0) :=
    forall_eq_of_eq_sub_torusStep3 b (fun y ↦ w (i, y)) hstep
  by_cases hw0 : w (i, 0) = 0
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    rw [not_not, hconst y, hw0]
  · right
    have hfilt : (Finset.univ.filter fun y : QuotientTorus3 ↦ w (i, y) ≠ 0) = Finset.univ := by
      ext y
      simp [hconst y, hw0]
    rw [hfilt, Finset.card_univ, card_quotientTorus3]

/-- `quotientToricCode3D` has extended `Z`-distance at least `4` (`4 ≤ zDistENat`). -/
theorem four_le_zDistENat_quotientToricCode3D : 4 ≤ quotientToricCode3D.zDistENat := by
  rw [QuantumCoding.CSSCode.le_zDistENat_iff]
  intro w hw_norm hw_not_stab
  rw [QuantumCoding.CSSCode.mem_zNormalizerCode_iff] at hw_norm
  have hw0 : w ≠ 0 := fun h0 ↦ hw_not_stab (h0 ▸ quotientToricCode3D.zStabilizerCode.zero_mem)
  have hpos : 0 < (QuantumCoding.CSSCode.support w).card := by
    rw [QuantumCoding.CSSCode.card_support_eq_hammingNorm]
    exact hammingNorm_pos_iff.mpr hw0
  suffices hfour : 4 ≤ (QuantumCoding.CSSCode.support w).card by
    rw [QuantumCoding.CSSCode.card_support_eq_hammingNorm] at hfour
    exact Nat.cast_le.mpr hfour
  set s0 := (Finset.univ.filter fun y : QuotientTorus3 ↦ w (0, y) ≠ 0).card
  set s1 := (Finset.univ.filter fun y : QuotientTorus3 ↦ w (1, y) ≠ 0).card
  set s2 := (Finset.univ.filter fun y : QuotientTorus3 ↦ w (2, y) ≠ 0).card
  have hsum : (QuantumCoding.CSSCode.support w).card = s0 + s1 + s2 := by
    rw [QuantumCoding.CSSCode.support_def, Finset.card_filter, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    simp [s0, s1, s2, Finset.card_filter, add_assoc]
  have h01 : s0 = 1 → 2 ≤ s2 :=
    zNormalizer_slice_card_eq_one_imp hw_norm (a := 1) (by decide) (by decide) (by decide)
  have h11 : s1 = 1 → 2 ≤ s0 :=
    zNormalizer_slice_card_eq_one_imp hw_norm (a := 2) (by decide) (by decide) (by decide)
  have h21 : s2 = 1 → 2 ≤ s1 :=
    zNormalizer_slice_card_eq_one_imp hw_norm (a := 0) (by decide) (by decide) (by decide)
  have h20 : s2 = 0 → s0 = 0 ∨ s0 = 7 :=
    zNormalizer_slice_empty_imp hw_norm (a := 1) (by decide) (by decide) (by decide)
  have h00 : s0 = 0 → s1 = 0 ∨ s1 = 7 :=
    zNormalizer_slice_empty_imp hw_norm (a := 2) (by decide) (by decide) (by decide)
  have h10 : s1 = 0 → s2 = 0 ∨ s2 = 7 :=
    zNormalizer_slice_empty_imp hw_norm (a := 0) (by decide) (by decide) (by decide)
  rw [hsum] at hpos ⊢
  omega

/-- `quotientToricCode3D` has extended CSS minimum distance `distENat = 3`. -/
theorem distENat_quotientToricCode3D : quotientToricCode3D.distENat = 3 := by
  rw [QuantumCoding.CSSCode.distENat_def, xDistENat_quotientToricCode3D]
  exact min_eq_left (le_trans (by decide) four_le_zDistENat_quotientToricCode3D)

/-- `quotientToricCode3D` has `X`-distance `xDist = 3`. -/
theorem xDist_quotientToricCode3D : quotientToricCode3D.xDist = 3 := by
  have hk_pos : 0 < quotientToricCode3D.logicalDim := by
    rw [logicalDim_quotientToricCode3D]
    decide
  have h := QuantumCoding.CSSCode.xDistENat_eq_coe_xDist
    (QuantumCoding.CSSCode.xDistENat_ne_top_of_logicalDim_pos hk_pos)
  rw [xDistENat_quotientToricCode3D] at h
  exact (Nat.cast_inj.mp h).symm

/-- `quotientToricCode3D` has `Z`-distance at least `4` (`4 ≤ zDist`). -/
theorem four_le_zDist_quotientToricCode3D : 4 ≤ quotientToricCode3D.zDist := by
  have hk_pos : 0 < quotientToricCode3D.logicalDim := by
    rw [logicalDim_quotientToricCode3D]
    decide
  have h := QuantumCoding.CSSCode.zDistENat_eq_coe_zDist
    (QuantumCoding.CSSCode.zDistENat_ne_top_of_logicalDim_pos hk_pos)
  have h4 := four_le_zDistENat_quotientToricCode3D
  rw [h] at h4
  exact Nat.cast_le.mp h4

/-- `quotientToricCode3D` has minimum distance `dist = 3` (error-correction radius `t = 1`). -/
theorem dist_quotientToricCode3D : quotientToricCode3D.dist = 3 := by
  rw [QuantumCoding.CSSCode.dist_def, xDist_quotientToricCode3D]
  have h4 := four_le_zDist_quotientToricCode3D
  omega

end QuotientToricDistance3D

end Papers.arxiv_2307_06241

end
