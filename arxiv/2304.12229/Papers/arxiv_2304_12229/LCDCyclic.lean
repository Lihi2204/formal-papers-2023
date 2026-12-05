module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Tekgül Kalaycı, "A note on
   the hull and linear complementary pair of cyclic codes", arXiv:2304.12229 (v1),
   https://arxiv.org/abs/2304.12229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12229.Preliminaries

import Mathlib.Tactic

/-!
# Section 3: Linear Complementary Dual Cyclic Codes

Formalizes Section 3 (`\label{LCD1}`, lines 151–215) of Zohreh Aliabadi and Tekgül Kalaycı,
*"A note on the hull and linear complementary pair of cyclic codes"* (`arXiv:2304.12229v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2304_12229.thm_lcd_transversal`,
  `Papers.arxiv_2304_12229.thm_lcd_transversal_basicDualZero`,
  `Papers.arxiv_2304_12229.thm_lcd`,
  `Papers.arxiv_2304_12229.thm_lcd_basicDualZero`,
  `Papers.arxiv_2304_12229.thm_lcd_of_neg_mem`:
  Theorem `\ref{LCD}` characterizing LCD cyclic codes in terms of basic dual zeros and
  $q$-cyclotomic cosets (general transversal form via `ZMod.oppositeLeader`, `q ^ m - 1`
  specializations, and literal `-l` form on symmetric transversals).
* `Papers.arxiv_2304_12229.remark_lcd_self_reciprocal_of_isPrimitiveRoot`,
  `Papers.arxiv_2304_12229.remark_lcd_self_reciprocal`:
  normalized self-reciprocity equivalences for `(parityCheckPoly n C).reciprocal`,
  `parityCheckPoly n C`, and `genPoly n C`.
* `Papers.arxiv_2304_12229.cor_sr_transversal`,
  `Papers.arxiv_2304_12229.cor_sr`:
  Corollary `\ref{cor:sr}` showing every cyclic code of length `n` over `F` is LCD whenever
  every $q$-cyclotomic coset modulo `n` satisfies `B_i = B_{-i}`.
* `Papers.arxiv_2304_12229.example_binary_length_nine_factorization`,
  `Papers.arxiv_2304_12229.example_binary_length_nine_all_lcd`,
  `Papers.arxiv_2304_12229.example_ternary_length_ten_factorization`,
  `Papers.arxiv_2304_12229.example_ternary_length_ten_all_lcd`:
  explicit irreducible self-reciprocal factorizations of $X^9 - 1$ over $\mathbb{F}_2$ and
  $X^{10} - 1$ over $\mathbb{F}_3$, and proofs that all cyclic codes of those lengths are LCD.

## Source correspondence

* `main.tex` (`\label{LCD1}`, lines 151–215):
  * Theorem `\ref{LCD}` (L154–194): `thm_lcd_transversal`, `thm_lcd_transversal_basicDualZero`,
    `thm_lcd`, `thm_lcd_basicDualZero`, `thm_lcd_of_neg_mem`. Note that the literal statement
    $\alpha^{-i_j} \in \mathrm{BZ}(C^\perp)$ assumes symmetric opposite coset leaders (`-l ∈ L`
    when `B_l ≠ B_{-l}`), as isolated in `thm_lcd_of_neg_mem`, while arbitrary transversals use
    `ZMod.oppositeLeader`.
  * Remark (L195–199): `remark_lcd_self_reciprocal_of_isPrimitiveRoot`,
    `remark_lcd_self_reciprocal`, `reciprocal_genPoly_eq_div_reciprocal_parityCheckPoly`.
  * Corollary `\ref{cor:sr}` (L201–206): `cor_sr_transversal`, `cor_sr`.
  * Example (L207–215): `example_binary_length_nine_factorization`,
    `example_binary_length_nine_all_lcd`, `example_ternary_length_ten_factorization`,
    `example_ternary_length_ten_all_lcd`.

## Formalization notes

* Theorem `\ref{LCD}` (`main.tex:154-156`) states $\alpha^{-i_j} \in \mathrm{BZ}(C^\perp)$ literally
  without restricting the coset transversal; `thm_lcd_transversal` / `thm_lcd` use
  `ZMod.oppositeLeader` and `thm_lcd_of_neg_mem` isolates symmetric opposite leaders, with the
  canonical minimal-leader counterexample proved in
  `Errata.erratum_thm_lcd_minimal_leaders_counterexample`.
-/

public section

namespace Papers.arxiv_2304_12229

open Finset Polynomial TauCeti InformationTheory PaperLib PaperLib.InformationTheory

section Helpers

private lemma coprime_card_of_isPrimitiveRoot {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) :
    (Fintype.card F).Coprime n := by
  obtain ⟨p, _, ⟨s, hspos⟩, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hcharE : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  have hndvd : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ NeZero.ne (p * k) (by simp [hk0])
    have hpow : (α ^ k - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm k p, hα.pow_eq_one, sub_self]
    have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
    have hsub0 : α ^ k - 1 = 0 := by_contra fun hne ↦ pow_ne_zero p hne hpow
    exact hα.pow_ne_one_of_pos_of_lt hk_pos.ne' hk_lt (sub_eq_zero.mp hsub0)
  rw [hcard]
  exact (Nat.coprime_pow_left_iff hspos p n).mpr (hp.coprime_iff_not_dvd.mpr hndvd)

private lemma neZero_card_pow_finrank_sub_one (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] :
    NeZero (Fintype.card F ^ Module.finrank F E - 1) := by
  have hm : 0 < Module.finrank F E := Module.finrank_pos
  have hlt : 1 < Fintype.card F ^ Module.finrank F E :=
    one_lt_pow₀ Fintype.one_lt_card hm.ne'
  exact ⟨(Nat.sub_pos_of_lt hlt).ne'⟩

end Helpers

section LCDCharacterization

section BasicDualZeroEquiv

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Membership of `α ^ l.val` in `basicDualZero n α L C` is equivalent to `l` lying in
`basicDualZeroLeaders n α L C` whenever `α` is a primitive `n`-th root of unity. -/
theorem pow_val_mem_basicDualZero_iff {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} {C : LinearCode F (Fin n)} {l : ZMod n} :
    α ^ l.val ∈ basicDualZero n α L C ↔ l ∈ basicDualZeroLeaders n α L C := by
  rw [mem_basicDualZero_iff]
  refine ⟨?_, fun hl ↦ ⟨l, hl, rfl⟩⟩
  rintro ⟨l', hl', heq⟩
  have hll' : l' = l := ZMod.pow_val_injective hα heq
  rwa [← hll']

end BasicDualZeroEquiv

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Theorem `\ref{LCD}` (general transversal leader form)**: for any primitive `n`-th root of
unity `α : E` and any complete transversal `L` of the `q`-cyclotomic cosets modulo `n`, a
cyclic code `C` of length `n` over `F` is LCD if and only if for every
`l ∈ basicDualZeroLeaders n α L C`, either `B_l = B_{-l}` or
`ZMod.oppositeLeader n q L l ∈ basicDualZeroLeaders n α L C`. -/
theorem thm_lcd_transversal {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ basicDualZeroLeaders n α L C,
        ZMod.cyclotomicCoset n (Fintype.card F) l =
            ZMod.cyclotomicCoset n (Fintype.card F) (-l) ∨
          ZMod.oppositeLeader n (Fintype.card F) L l ∈ basicDualZeroLeaders n α L C := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  rw [isLCD_iff_forall_oppositeLeader_mem hα hL hC]
  refine ⟨fun h l hl ↦ Or.inr (h l hl), fun h l hl ↦ ?_⟩
  rcases h l hl with hself | hopp
  · have hlL : l ∈ L := basicDualZeroLeaders_subset n α L C hl
    rwa [(ZMod.oppositeLeader_eq_self_iff hcop hL hlL).mpr hself]
  · exact hopp

/-- **Theorem `\ref{LCD}` (general transversal `basicDualZero` form)**: formulation in terms of
`α ^ l.val ∈ basicDualZero n α L C` and `α ^ (ZMod.oppositeLeader n q L l).val`. -/
theorem thm_lcd_transversal_basicDualZero {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ L, α ^ l.val ∈ basicDualZero n α L C →
        ZMod.cyclotomicCoset n (Fintype.card F) l =
            ZMod.cyclotomicCoset n (Fintype.card F) (-l) ∨
          α ^ (ZMod.oppositeLeader n (Fintype.card F) L l).val ∈ basicDualZero n α L C := by
  rw [thm_lcd_transversal hα hL hC]
  refine ⟨fun h l _ hlBZ ↦ ?_, fun h l hl ↦ ?_⟩
  · have hl' := (pow_val_mem_basicDualZero_iff hα).mp hlBZ
    exact (h l hl').imp_right (pow_val_mem_basicDualZero_iff hα).mpr
  · have hlL : l ∈ L := basicDualZeroLeaders_subset n α L C hl
    have hlBZ : α ^ l.val ∈ basicDualZero n α L C := (pow_val_mem_basicDualZero_iff hα).mpr hl
    exact (h l hlL hlBZ).imp_right (pow_val_mem_basicDualZero_iff hα).mp

/-- **Theorem `\ref{LCD}` (length `q ^ m - 1`, `oppositeLeader` form)**: specialization of
`thm_lcd_transversal` to a finite field extension `E / F` with `n = q ^ m - 1`. -/
theorem thm_lcd [Finite E] {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal (Fintype.card F ^ Module.finrank F E - 1)
      (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C,
        ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) l =
            ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (-l) ∨
          ZMod.oppositeLeader (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) L l ∈
            basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C := by
  have _ := neZero_card_pow_finrank_sub_one F E
  exact thm_lcd_transversal hα hL hC

/-- **Theorem `\ref{LCD}` (length `q ^ m - 1`, `basicDualZero` form)**: specialization of
`thm_lcd_transversal_basicDualZero` to `n = q ^ m - 1`. -/
theorem thm_lcd_basicDualZero [Finite E] {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal (Fintype.card F ^ Module.finrank F E - 1)
      (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ L, α ^ l.val ∈ basicDualZero (Fintype.card F ^ Module.finrank F E - 1) α L C →
        ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) l =
            ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (-l) ∨
          α ^ (ZMod.oppositeLeader (Fintype.card F ^ Module.finrank F E - 1)
            (Fintype.card F) L l).val ∈
            basicDualZero (Fintype.card F ^ Module.finrank F E - 1) α L C := by
  have _ := neZero_card_pow_finrank_sub_one F E
  exact thm_lcd_transversal_basicDualZero hα hL hC

/-- **Theorem `\ref{LCD}` (literal `-l` form under symmetric transversal)**: when `L` contains
`-l` for every non-self-opposite leader `l ∈ L`, `C.IsLCD` holds if and only if every
`l ∈ basicDualZeroLeaders n α L C` satisfies either `B_l = B_{-l}` or
`α ^ (-l).val ∈ basicDualZero n α L C`. -/
theorem thm_lcd_of_neg_mem {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    (hneg : ∀ l ∈ L,
      ZMod.cyclotomicCoset n (Fintype.card F) l ≠
        ZMod.cyclotomicCoset n (Fintype.card F) (-l) → -l ∈ L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ basicDualZeroLeaders n α L C,
        ZMod.cyclotomicCoset n (Fintype.card F) l =
            ZMod.cyclotomicCoset n (Fintype.card F) (-l) ∨
          α ^ (-l).val ∈ basicDualZero n α L C := by
  rw [thm_lcd_transversal hα hL hC]
  refine forall₂_congr fun l hl ↦ ?_
  have hlL : l ∈ L := basicDualZeroLeaders_subset n α L C hl
  by_cases hself :
      ZMod.cyclotomicCoset n (Fintype.card F) l = ZMod.cyclotomicCoset n (Fintype.card F) (-l)
  · simp [hself]
  · have hnegL : -l ∈ L := hneg l hlL hself
    obtain ⟨l₀, _, huniq⟩ := (ZMod.isCyclotomicTransversal_iff n (Fintype.card F) L).mp hL (-l)
    have hopp_eq : ZMod.oppositeLeader n (Fintype.card F) L l = -l := by
      have h1 : ZMod.oppositeLeader n (Fintype.card F) L l = l₀ :=
        huniq _ ⟨ZMod.oppositeLeader_mem hL l, ZMod.oppositeLeader_mem_neg hL l⟩
      have h2 : -l = l₀ :=
        huniq (-l) ⟨hnegL, ZMod.self_mem_cyclotomicCoset n (Fintype.card F) (-l)⟩
      exact h1.trans h2.symm
    simp only [hself, false_or]
    rw [hopp_eq, pow_val_mem_basicDualZero_iff hα]

end LCDCharacterization

section SelfReciprocalRemark

section FieldEquivs

variable {F : Type*} [Field F]

/-- Over any field `F`, `(parityCheckPoly n C).reciprocal` is normalized self-reciprocal if and
only if `parityCheckPoly n C` is normalized self-reciprocal. -/
theorem isNormSelfReciprocal_reciprocal_parityCheckPoly_iff {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (parityCheckPoly n C).reciprocal.IsNormSelfReciprocal ↔
      (parityCheckPoly n C).IsNormSelfReciprocal := by
  have hc0 : (parityCheckPoly n C).coeff 0 ≠ 0 := coeff_zero_parityCheckPoly_ne_zero hC
  have hrec0 : (parityCheckPoly n C).reciprocal.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reciprocal_of_monic (parityCheckPoly_monic hC)]
    exact inv_ne_zero hc0
  have hrec : (parityCheckPoly n C).reciprocal.reciprocal = parityCheckPoly n C :=
    Polynomial.reciprocal_reciprocal (parityCheckPoly_monic hC) hc0
  rw [Polynomial.isNormSelfReciprocal_iff, Polynomial.isNormSelfReciprocal_iff,
    and_iff_right hrec0, and_iff_right hc0, hrec, eq_comm]

/-- Over any field `F`, `parityCheckPoly n C` is normalized self-reciprocal if and only if
`genPoly n C` is normalized self-reciprocal. -/
theorem isNormSelfReciprocal_parityCheckPoly_iff_genPoly {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (parityCheckPoly n C).IsNormSelfReciprocal ↔ (genPoly n C).IsNormSelfReciprocal := by
  have hp0 : (parityCheckPoly n C).coeff 0 ≠ 0 := coeff_zero_parityCheckPoly_ne_zero hC
  have hg0 : (genPoly n C).coeff 0 ≠ 0 :=
    Polynomial.coeff_zero_ne_zero_of_dvd_X_pow_sub_one (genPoly_dvd_X_pow_sub_one hC)
  have hmul : genPoly n C * parityCheckPoly n C = X ^ n - 1 := genPoly_mul_parityCheckPoly hC
  have hmul_rec : (genPoly n C).reciprocal * (parityCheckPoly n C).reciprocal = X ^ n - 1 :=
    Polynomial.reciprocal_mul_reciprocal_of_mul_eq hmul
  rw [Polynomial.isNormSelfReciprocal_iff, Polynomial.isNormSelfReciprocal_iff,
    and_iff_right hp0, and_iff_right hg0]
  refine ⟨fun hp ↦ ?_, fun hg ↦ ?_⟩
  · have heq : (genPoly n C).reciprocal * parityCheckPoly n C =
        genPoly n C * parityCheckPoly n C := by
      calc (genPoly n C).reciprocal * parityCheckPoly n C
        _ = (genPoly n C).reciprocal * (parityCheckPoly n C).reciprocal := by rw [hp]
        _ = X ^ n - 1 := hmul_rec
        _ = genPoly n C * parityCheckPoly n C := hmul.symm
    exact mul_right_cancel₀ (parityCheckPoly_ne_zero hC) heq
  · have heq : genPoly n C * (parityCheckPoly n C).reciprocal =
        genPoly n C * parityCheckPoly n C := by
      calc genPoly n C * (parityCheckPoly n C).reciprocal
        _ = (genPoly n C).reciprocal * (parityCheckPoly n C).reciprocal := by rw [hg]
        _ = X ^ n - 1 := hmul_rec
        _ = genPoly n C * parityCheckPoly n C := hmul.symm
    exact mul_left_cancel₀ (genPoly_ne_zero hC) heq

/-- Identity `(genPoly n C).reciprocal = (X ^ n - 1) / (parityCheckPoly n C).reciprocal` from
Remark at `main.tex:197`. -/
theorem reciprocal_genPoly_eq_div_reciprocal_parityCheckPoly {n : ℕ} [NeZero n]
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (genPoly n C).reciprocal = (X ^ n - 1) / (parityCheckPoly n C).reciprocal := by
  have hmul_rec : (genPoly n C).reciprocal * (parityCheckPoly n C).reciprocal = X ^ n - 1 :=
    Polynomial.reciprocal_mul_reciprocal_of_mul_eq (genPoly_mul_parityCheckPoly hC)
  rw [← hmul_rec, mul_div_cancel_right₀ _
    (Polynomial.reciprocal_ne_zero (coeff_zero_parityCheckPoly_ne_zero hC))]

end FieldEquivs

variable {F : Type*} [Field F] [Fintype F]

/-- First equivalence in the Remark (`main.tex:195-196`): a cyclic code `C` is LCD if and only if
for every minimal polynomial divisor `minpoly F (α ^ l.val)` of `(parityCheckPoly n C).reciprocal`
with `l ∈ L`, its normalized reciprocal `(minpoly F (α ^ l.val)).reciprocal` also divides
`(parityCheckPoly n C).reciprocal`. -/
theorem isLCD_iff_forall_reciprocal_minpoly_dvd {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD ↔
      ∀ l ∈ basicDualZeroLeaders n α L C,
        (minpoly F (α ^ l.val)).reciprocal ∣ (parityCheckPoly n C).reciprocal := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  rw [isLCD_iff_forall_oppositeLeader_mem hα hL hC]
  refine forall₂_congr fun l hl ↦ ?_
  have hmin_opp :
      (minpoly F (α ^ l.val)).reciprocal =
        minpoly F (α ^ (ZMod.oppositeLeader n (Fintype.card F) L l).val) := by
    rw [FiniteField.reciprocal_minpoly_pow hα l]
    refine (FiniteField.minpoly_pow_val_eq_iff hα).mpr ?_
    rw [ZMod.cyclotomicCoset_oppositeLeader hcop hL l]
    exact ZMod.self_mem_cyclotomicCoset n (Fintype.card F) (-l)
  rw [hmin_opp, mem_basicDualZeroLeaders_iff, and_iff_right (ZMod.oppositeLeader_mem hL l)]

omit [Fintype F] in
/-- **Remark (`main.tex:195-199`, primitive-root form)**: for a cyclic code `C` of length `n` over
`F` admitting a primitive `n`-th root of unity `α : E`, LCD-ness is equivalent to normalized
self-reciprocity of `(parityCheckPoly n C).reciprocal`, of `parityCheckPoly n C`, and of
`genPoly n C`. -/
theorem remark_lcd_self_reciprocal_of_isPrimitiveRoot {E : Type*} [Finite F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (C.IsLCD ↔ (parityCheckPoly n C).reciprocal.IsNormSelfReciprocal) ∧
      (C.IsLCD ↔ (parityCheckPoly n C).IsNormSelfReciprocal) ∧
      (C.IsLCD ↔ (genPoly n C).IsNormSelfReciprocal) := by
  let _ := Fintype.ofFinite F
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hα
  set L := ZMod.cyclotomicCosetLeaders n (Fintype.card F)
  have hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L :=
    ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders n (Fintype.card F) hcop
  have hlcd_rec : C.IsLCD ↔ (parityCheckPoly n C).reciprocal.IsNormSelfReciprocal := by
    constructor
    · intro hLCD
      have hopp : ∀ l ∈ basicDualZeroLeaders n α L C,
          ZMod.oppositeLeader n (Fintype.card F) L l ∈ basicDualZeroLeaders n α L C :=
        (isLCD_iff_forall_oppositeLeader_mem hα hL hC).mp hLCD
      have hrec0 : (parityCheckPoly n C).reciprocal.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_reciprocal_of_monic (parityCheckPoly_monic hC)]
        exact inv_ne_zero (coeff_zero_parityCheckPoly_ne_zero hC)
      rw [Polynomial.isNormSelfReciprocal_iff, and_iff_right hrec0,
        reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hC, Polynomial.reciprocal_prod]
      refine Finset.prod_bij (fun l _ ↦ ZMod.oppositeLeader n (Fintype.card F) L l)
        ?_ ?_ ?_ ?_
      · exact fun l hl ↦ hopp l hl
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := ZMod.oppositeLeader_oppositeLeader hcop hL
          (basicDualZeroLeaders_subset n α L C hl₁)
        have h2 := ZMod.oppositeLeader_oppositeLeader hcop hL
          (basicDualZeroLeaders_subset n α L C hl₂)
        rw [← h1, heq, h2]
      · intro k hk
        refine ⟨ZMod.oppositeLeader n (Fintype.card F) L k, hopp k hk,
          ZMod.oppositeLeader_oppositeLeader hcop hL (basicDualZeroLeaders_subset n α L C hk)⟩
      · intro l _
        rw [FiniteField.reciprocal_minpoly_pow hα l]
        refine (FiniteField.minpoly_pow_val_eq_iff hα).mpr ?_
        rw [ZMod.cyclotomicCoset_oppositeLeader hcop hL l]
        exact ZMod.self_mem_cyclotomicCoset n (Fintype.card F) (-l)
    · intro hself
      rw [isLCD_iff_forall_reciprocal_minpoly_dvd hα hL hC]
      intro l hl
      obtain ⟨k, hk⟩ := (mem_basicDualZeroLeaders_iff.mp hl).2
      have hk_rec := congrArg Polynomial.reciprocal hk
      rw [hself.reciprocal_eq, Polynomial.reciprocal_mul] at hk_rec
      exact ⟨k.reciprocal, hk_rec⟩
  have hlcd_h : C.IsLCD ↔ (parityCheckPoly n C).IsNormSelfReciprocal :=
    hlcd_rec.trans (isNormSelfReciprocal_reciprocal_parityCheckPoly_iff hC)
  have hlcd_g : C.IsLCD ↔ (genPoly n C).IsNormSelfReciprocal :=
    hlcd_h.trans (isNormSelfReciprocal_parityCheckPoly_iff_genPoly hC)
  exact ⟨hlcd_rec, hlcd_h, hlcd_g⟩

/-- **Remark (`main.tex:195-199`, unconditional form)**: for any cyclic code `C` of length `n`
coprime to `Fintype.card F`, LCD-ness is equivalent to normalized self-reciprocity of
`(parityCheckPoly n C).reciprocal`, of `parityCheckPoly n C`, and of `genPoly n C`. -/
theorem remark_lcd_self_reciprocal {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n)
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    (C.IsLCD ↔ (parityCheckPoly n C).reciprocal.IsNormSelfReciprocal) ∧
      (C.IsLCD ↔ (parityCheckPoly n C).IsNormSelfReciprocal) ∧
      (C.IsLCD ↔ (genPoly n C).IsNormSelfReciprocal) := by
  obtain ⟨E, _, _, _, α, hα⟩ := exists_splittingField_isPrimitiveRoot F hcop
  exact remark_lcd_self_reciprocal_of_isPrimitiveRoot hα hC

/-- For any cyclic code `C` of length `n` coprime to `Fintype.card F`, `C.IsLCD` implies
`(parityCheckPoly n C).reciprocal = parityCheckPoly n C`. -/
theorem reciprocal_parityCheckPoly_eq_of_isLCD {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {C : LinearCode F (Fin n)} (hC : IsCyclicCode C)
    (hLCD : C.IsLCD) :
    (parityCheckPoly n C).reciprocal = parityCheckPoly n C :=
  ((remark_lcd_self_reciprocal hcop hC).2.1.mp hLCD).reciprocal_eq

/-- For any cyclic code `C` of length `n` coprime to `Fintype.card F`, `C.IsLCD` implies
`(genPoly n C).reciprocal = genPoly n C`. -/
theorem reciprocal_genPoly_eq_of_isLCD {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {C : LinearCode F (Fin n)} (hC : IsCyclicCode C)
    (hLCD : C.IsLCD) :
    (genPoly n C).reciprocal = genPoly n C :=
  ((remark_lcd_self_reciprocal hcop hC).2.2.mp hLCD).reciprocal_eq

end SelfReciprocalRemark

section SelfReciprocalCorollary

variable {F : Type*} [Field F] [Fintype F]

/-- **Corollary `\ref{cor:sr}` (transversal form)**: if every $q$-cyclotomic coset indexed by a
transversal `L` satisfies `B_l = B_{-l}`, then every cyclic code of length `n` over `F` is LCD. -/
theorem cor_sr_transversal {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    (hself : ∀ l ∈ L,
      ZMod.cyclotomicCoset n (Fintype.card F) l =
        ZMod.cyclotomicCoset n (Fintype.card F) (-l))
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD :=
  isLCD_of_forall_cyclotomicCoset_neg_eq hα hL hself hC

/-- **Corollary `\ref{cor:sr}` (unconditional form)**: if `n` is coprime to `Fintype.card F` and
`B_i = B_{-i}` for every `i : ZMod n`, then every cyclic code of length `n` over `F` is LCD. -/
theorem cor_sr {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n)
    (hself : ∀ i : ZMod n,
      ZMod.cyclotomicCoset n (Fintype.card F) i =
        ZMod.cyclotomicCoset n (Fintype.card F) (-i))
    {C : LinearCode F (Fin n)} (hC : IsCyclicCode C) :
    C.IsLCD := by
  obtain ⟨E, _, _, _, α, hα⟩ := exists_splittingField_isPrimitiveRoot F hcop
  exact cor_sr_transversal hα
    (ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders n (Fintype.card F) hcop)
    (fun l _ ↦ hself l) hC

end SelfReciprocalCorollary

section Examples

private lemma degree_add_lt {R : Type*} [Ring R] {a b : R[X]} {d : ℕ}
    (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  lt_of_le_of_lt (degree_add_le a b) (max_lt ha hb)

private lemma monic_X_pow_add_of_degree_lt {R : Type*} [Ring R] [Nontrivial R] {d : ℕ}
    {p : R[X]} (hp : p.degree < (d : WithBot ℕ)) :
    (X ^ d + p).Monic ∧ (X ^ d + p).natDegree = d := by
  have hlt : p.degree < (X ^ d : R[X]).degree := by rwa [degree_X_pow]
  exact ⟨(monic_X_pow d).add_of_left hlt, by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]⟩

private lemma card_cyclotomicCoset_eq_of_dvd {n q d : ℕ} [NeZero n] (hcop : q.Coprime n)
    {a : ZMod n} (hd : 0 < d) (hfix : a * (q : ZMod n) ^ d = a)
    (hnfix : ∀ k : Fin d, 0 < (k : ℕ) → (k : ℕ) ∣ d → a * (q : ZMod n) ^ (k : ℕ) ≠ a) :
    (ZMod.cyclotomicCoset n q a).card = d := by
  set c := (ZMod.cyclotomicCoset n q a).card
  have hpos : 0 < c := ZMod.card_cyclotomicCoset_pos n q a
  have hdvd : c ∣ d := (ZMod.mul_pow_eq_self_iff_card_cyclotomicCoset_dvd hcop a hd).mp hfix
  refine le_antisymm (Nat.le_of_dvd hd hdvd) (Nat.le_of_not_lt fun hlt ↦ ?_)
  exact hnfix ⟨c, hlt⟩ hpos hdvd
    ((ZMod.mul_pow_eq_self_iff_card_cyclotomicCoset_dvd hcop a hpos).mpr dvd_rfl)

private lemma factor_spec_of_minpoly_pow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (hself : ∀ i : ZMod n,
      ZMod.cyclotomicCoset n (Fintype.card F) i =
        ZMod.cyclotomicCoset n (Fintype.card F) (-i))
    (l : ZMod n) {f : F[X]} {d : ℕ} (hf_mon : f.Monic) (hf_deg : f.natDegree ≤ d)
    (hcard : (ZMod.cyclotomicCoset n (Fintype.card F) l).card = d)
    (hroot : Polynomial.aeval (α ^ l.val) f = 0) :
    f.Monic ∧ Irreducible f ∧ f.IsNormSelfReciprocal := by
  have hint : IsIntegral F (α ^ l.val) :=
    ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n),
      by rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
        one_pow, sub_self]⟩
  have hm_deg : (minpoly F (α ^ l.val)).natDegree = d := by
    rw [FiniteField.natDegree_minpoly_pow_val hα l, hcard]
  have hmin : minpoly F (α ^ l.val) = f :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hf_mon
      (minpoly.dvd F (α ^ l.val) hroot) (hm_deg ▸ hf_deg)).symm
  refine ⟨hf_mon, hmin ▸ minpoly.irreducible hint, ?_⟩
  rw [← hmin, FiniteField.isNormSelfReciprocal_minpoly_pow_iff hα l]
  exact hself l

private lemma cyclotomicCoset_neg_eq_zmod_nine_two (i : ZMod 9) :
    ZMod.cyclotomicCoset 9 2 i = ZMod.cyclotomicCoset 9 2 (-i) := by
  have h23 : ((2 : ℕ) : ZMod 9) ^ 3 = -1 := by decide
  have hmem : -i ∈ ZMod.cyclotomicCoset 9 2 i :=
    ZMod.mem_cyclotomicCoset.mpr ⟨3, by rw [h23, mul_neg_one]⟩
  exact (ZMod.cyclotomicCoset_eq_of_mem (by decide : (2 : ℕ).Coprime 9) hmem).symm

private lemma cyclotomicCoset_neg_eq_zmod_ten_three (i : ZMod 10) :
    ZMod.cyclotomicCoset 10 3 i = ZMod.cyclotomicCoset 10 3 (-i) := by
  have h32 : ((3 : ℕ) : ZMod 10) ^ 2 = -1 := by decide
  have hmem : -i ∈ ZMod.cyclotomicCoset 10 3 i :=
    ZMod.mem_cyclotomicCoset.mpr ⟨2, by rw [h32, mul_neg_one]⟩
  exact (ZMod.cyclotomicCoset_eq_of_mem (by decide : (3 : ℕ).Coprime 10) hmem).symm

/-- **Example (`main.tex:209-210`)**: factorization of `X ^ 9 - 1` over `ZMod 2` into monic,
irreducible, normalized self-reciprocal factors. -/
theorem example_binary_length_nine_factorization :
    let f₁ : (ZMod 2)[X] := X + 1
    let f₂ : (ZMod 2)[X] := X ^ 2 + X + 1
    let f₃ : (ZMod 2)[X] := X ^ 6 + X ^ 3 + 1
    (X ^ 9 - 1 : (ZMod 2)[X]) = f₁ * f₂ * f₃ ∧
      (f₁.Monic ∧ Irreducible f₁ ∧ f₁.IsNormSelfReciprocal) ∧
      (f₂.Monic ∧ Irreducible f₂ ∧ f₂.IsNormSelfReciprocal) ∧
      (f₃.Monic ∧ Irreducible f₃ ∧ f₃.IsNormSelfReciprocal) := by
  intro f₁ f₂ f₃
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have h12 : f₁ * f₂ = X ^ 3 + 1 := by
    calc f₁ * f₂ = X ^ 3 + 1 + 2 * (X ^ 2 + X) := by dsimp only [f₁, f₂]; ring
      _ = X ^ 3 + 1 := by rw [h2, zero_mul, add_zero]
  have hfac : (X ^ 9 - 1 : (ZMod 2)[X]) = f₁ * f₂ * f₃ := by
    rw [h12]
    calc (X ^ 9 - 1 : (ZMod 2)[X])
      _ = (X ^ 3 + 1) * f₃ - 2 * (X ^ 6 + X ^ 3 + 1) := by dsimp only [f₃]; ring
      _ = (X ^ 3 + 1) * f₃ := by rw [h2, zero_mul, sub_zero]
  have hcop9 : (2 : ℕ).Coprime 9 := by decide
  have hcop : (Fintype.card (ZMod 2)).Coprime 9 := by rw [ZMod.card 2]; exact hcop9
  obtain ⟨E, _, _, _, α, hα⟩ := exists_splittingField_isPrimitiveRoot (ZMod 2) hcop
  have h2E : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) E) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hself : ∀ i : ZMod 9,
      ZMod.cyclotomicCoset 9 (Fintype.card (ZMod 2)) i =
        ZMod.cyclotomicCoset 9 (Fintype.card (ZMod 2)) (-i) := fun i ↦ by
    rw [ZMod.card 2]; exact cyclotomicCoset_neg_eq_zmod_nine_two i
  have hf₁_spec : f₁.Monic ∧ Irreducible f₁ ∧ f₁.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 0
      (by simpa only [f₁, C_1] using monic_X_add_C (1 : ZMod 2))
      (by simpa only [f₁, C_1] using (natDegree_X_add_C (1 : ZMod 2)).le)
      (by
        rw [ZMod.card 2]
        exact card_cyclotomicCoset_eq_of_dvd hcop9 (by decide) (by decide) (by decide)) ?_
    rw [show (0 : ZMod 9).val = 0 by decide, pow_zero]
    dsimp only [f₁]; rw [map_add, aeval_X, map_one, one_add_one_eq_two, h2E]
  have hα3_ne : α ^ 3 ≠ 1 := hα.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hf₂_md : f₂.Monic ∧ f₂.natDegree = 2 := by
    simpa only [f₂, add_assoc] using monic_X_pow_add_of_degree_lt <|
      degree_add_lt (lt_of_le_of_lt degree_X_le (by decide))
        (lt_of_le_of_lt degree_one_le (by decide))
  have hf₂_spec : f₂.Monic ∧ Irreducible f₂ ∧ f₂.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 3 hf₂_md.1 hf₂_md.2.le
      (by
        rw [ZMod.card 2]
        exact card_cyclotomicCoset_eq_of_dvd hcop9 (by decide) (by decide) (by decide)) ?_
    rw [show (3 : ZMod 9).val = 3 by decide]
    have hmul0 : (α ^ 3 - 1) * ((α ^ 3) ^ 2 + α ^ 3 + 1) = 0 := by
      calc (α ^ 3 - 1) * ((α ^ 3) ^ 2 + α ^ 3 + 1) = α ^ 9 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα.pow_eq_one
    dsimp only [f₂]
    simpa only [map_add, map_pow, aeval_X, map_one] using
      (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hα3_ne)
  have hf₃_md : f₃.Monic ∧ f₃.natDegree = 6 := by
    simpa only [f₃, add_assoc] using monic_X_pow_add_of_degree_lt <|
      degree_add_lt (lt_of_le_of_lt (degree_X_pow_le 3) (by decide))
        (lt_of_le_of_lt degree_one_le (by decide))
  have hf₃_spec : f₃.Monic ∧ Irreducible f₃ ∧ f₃.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 1 hf₃_md.1 hf₃_md.2.le
      (by
        rw [ZMod.card 2]
        exact card_cyclotomicCoset_eq_of_dvd hcop9 (by decide) (by decide) (by decide)) ?_
    rw [show (1 : ZMod 9).val = 1 by decide, pow_one]
    have hmul0 : (α ^ 3 - 1) * (α ^ 6 + α ^ 3 + 1) = 0 := by
      calc (α ^ 3 - 1) * (α ^ 6 + α ^ 3 + 1) = α ^ 9 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα.pow_eq_one
    dsimp only [f₃]
    simpa only [map_add, map_pow, aeval_X, map_one] using
      (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hα3_ne)
  exact ⟨hfac, hf₁_spec, hf₂_spec, hf₃_spec⟩

/-- **Example (`main.tex:209-210`)**: every binary cyclic code of length `9` is LCD. -/
theorem example_binary_length_nine_all_lcd :
    ∀ C : LinearCode (ZMod 2) (Fin 9), IsCyclicCode C → C.IsLCD := fun C hC ↦
  cor_sr (by rw [ZMod.card 2]; decide) (fun i ↦ by
    rw [ZMod.card 2]; exact cyclotomicCoset_neg_eq_zmod_nine_two i) hC

/-- **Example (`main.tex:211-213`)**: factorization of `X ^ 10 - 1` over `ZMod 3` into monic,
irreducible, normalized self-reciprocal factors. -/
theorem example_ternary_length_ten_factorization :
    let f₁ : (ZMod 3)[X] := X + 1
    let f₂ : (ZMod 3)[X] := X + 2
    let f₃ : (ZMod 3)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    let f₄ : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1
    (X ^ 10 - 1 : (ZMod 3)[X]) = f₁ * f₂ * f₃ * f₄ ∧
      (f₁.Monic ∧ Irreducible f₁ ∧ f₁.IsNormSelfReciprocal) ∧
      (f₂.Monic ∧ Irreducible f₂ ∧ f₂.IsNormSelfReciprocal) ∧
      (f₃.Monic ∧ Irreducible f₃ ∧ f₃.IsNormSelfReciprocal) ∧
      (f₄.Monic ∧ Irreducible f₄ ∧ f₄.IsNormSelfReciprocal) := by
  intro f₁ f₂ f₃ f₄
  have h2 : (2 : (ZMod 3)[X]) = -1 := by
    rw [← map_ofNat C 2, ← C_1, ← C_neg, show (2 : ZMod 3) = -1 by decide]
  have h14 : f₁ * f₄ = X ^ 5 + 1 := by dsimp only [f₁, f₄]; rw [h2]; ring
  have h23 : f₂ * f₃ = X ^ 5 - 1 := by dsimp only [f₂, f₃]; rw [h2]; ring
  have hfac : (X ^ 10 - 1 : (ZMod 3)[X]) = f₁ * f₂ * f₃ * f₄ := by
    calc (X ^ 10 - 1 : (ZMod 3)[X]) = (X ^ 5 + 1) * (X ^ 5 - 1) := by ring
      _ = (f₁ * f₄) * (f₂ * f₃) := by rw [h14, h23]
      _ = f₁ * f₂ * f₃ * f₄ := by ring
  have hcop10 : (3 : ℕ).Coprime 10 := by decide
  have hcop : (Fintype.card (ZMod 3)).Coprime 10 := by rw [ZMod.card 3]; exact hcop10
  obtain ⟨E, _, _, _, α, hα⟩ := exists_splittingField_isPrimitiveRoot (ZMod 3) hcop
  have h2E : (2 : E) = -1 := by
    rw [← map_ofNat (algebraMap (ZMod 3) E) 2, show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  have hself : ∀ i : ZMod 10,
      ZMod.cyclotomicCoset 10 (Fintype.card (ZMod 3)) i =
        ZMod.cyclotomicCoset 10 (Fintype.card (ZMod 3)) (-i) := fun i ↦ by
    rw [ZMod.card 3]; exact cyclotomicCoset_neg_eq_zmod_ten_three i
  have hα5_ne : α ^ 5 ≠ 1 := hα.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hα5_add : α ^ 5 + 1 = 0 := by
    have hmul0 : (α ^ 5 - 1) * (α ^ 5 + 1) = 0 := by
      calc (α ^ 5 - 1) * (α ^ 5 + 1) = α ^ 10 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα.pow_eq_one
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hα5_ne)
  have hf₁_spec : f₁.Monic ∧ Irreducible f₁ ∧ f₁.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 5
      (by simpa only [f₁, C_1] using monic_X_add_C (1 : ZMod 3))
      (by simpa only [f₁, C_1] using (natDegree_X_add_C (1 : ZMod 3)).le)
      (by
        rw [ZMod.card 3]
        exact card_cyclotomicCoset_eq_of_dvd hcop10 (by decide) (by decide) (by decide)) ?_
    rw [show (5 : ZMod 10).val = 5 by decide]
    dsimp only [f₁]; simpa only [map_add, aeval_X, map_one] using hα5_add
  have hf₂_spec : f₂.Monic ∧ Irreducible f₂ ∧ f₂.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 0
      (by simpa only [f₂, map_ofNat C 2] using monic_X_add_C (2 : ZMod 3))
      (by simpa only [f₂, map_ofNat C 2] using (natDegree_X_add_C (2 : ZMod 3)).le)
      (by
        rw [ZMod.card 3]
        exact card_cyclotomicCoset_eq_of_dvd hcop10 (by decide) (by decide) (by decide)) ?_
    rw [show (0 : ZMod 10).val = 0 by decide, pow_zero]
    dsimp only [f₂]; rw [map_add, aeval_X, map_ofNat, h2E]; ring
  have hf₃_md : f₃.Monic ∧ f₃.natDegree = 4 := by
    simpa only [f₃, add_assoc] using monic_X_pow_add_of_degree_lt <|
      degree_add_lt (degree_add_lt (degree_add_lt
        (lt_of_le_of_lt (degree_X_pow_le 3) (by decide))
        (lt_of_le_of_lt (degree_X_pow_le 2) (by decide)))
        (lt_of_le_of_lt degree_X_le (by decide)))
        (lt_of_le_of_lt degree_one_le (by decide))
  have hf₃_spec : f₃.Monic ∧ Irreducible f₃ ∧ f₃.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 2 hf₃_md.1 hf₃_md.2.le
      (by
        rw [ZMod.card 3]
        exact card_cyclotomicCoset_eq_of_dvd hcop10 (by decide) (by decide) (by decide)) ?_
    rw [show (2 : ZMod 10).val = 2 by decide]
    have hα2_ne : α ^ 2 ≠ 1 := hα.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hmul0 : (α ^ 2 - 1) * ((α ^ 2) ^ 4 + (α ^ 2) ^ 3 + (α ^ 2) ^ 2 + α ^ 2 + 1) = 0 := by
      calc (α ^ 2 - 1) * ((α ^ 2) ^ 4 + (α ^ 2) ^ 3 + (α ^ 2) ^ 2 + α ^ 2 + 1)
        _ = α ^ 10 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα.pow_eq_one
    dsimp only [f₃]
    simpa only [map_add, map_pow, aeval_X, map_one] using
      (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hα2_ne)
  have hf₄_md : f₄.Monic ∧ f₄.natDegree = 4 := by
    have hdeg2 : ∀ k : ℕ, k < 4 →
        ((2 : (ZMod 3)[X]) * X ^ k).degree < ((4 : ℕ) : WithBot ℕ) := fun k hk ↦ by
      rw [← map_ofNat C 2]
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le k (2 : ZMod 3)) (by exact_mod_cast hk)
    simpa only [f₄, add_assoc] using monic_X_pow_add_of_degree_lt <|
      degree_add_lt (degree_add_lt (degree_add_lt
        (hdeg2 3 (by decide)) (lt_of_le_of_lt (degree_X_pow_le 2) (by decide)))
        (by simpa only [pow_one] using hdeg2 1 (by decide)))
        (lt_of_le_of_lt degree_one_le (by decide))
  have hf₄_spec : f₄.Monic ∧ Irreducible f₄ ∧ f₄.IsNormSelfReciprocal := by
    refine factor_spec_of_minpoly_pow hα hself 1 hf₄_md.1 hf₄_md.2.le
      (by
        rw [ZMod.card 3]
        exact card_cyclotomicCoset_eq_of_dvd hcop10 (by decide) (by decide) (by decide)) ?_
    rw [show (1 : ZMod 10).val = 1 by decide, pow_one]
    have hα_add_ne : α + 1 ≠ 0 := fun heq ↦ by
      have hα_neg : α = -1 := eq_neg_of_add_eq_zero_left heq
      exact hα.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide : 2 < 10)
        (by rw [hα_neg]; ring)
    have hmul0 : (α + 1) * (α ^ 4 + 2 * α ^ 3 + α ^ 2 + 2 * α + 1) = 0 := by
      calc (α + 1) * (α ^ 4 + 2 * α ^ 3 + α ^ 2 + 2 * α + 1)
        _ = (α + 1) * (α ^ 4 - α ^ 3 + α ^ 2 - α + 1) := by rw [h2E]; ring
        _ = α ^ 5 + 1 := by ring
        _ = 0 := hα5_add
    dsimp only [f₄]
    simpa only [map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one] using
      (mul_eq_zero.mp hmul0).resolve_left hα_add_ne
  exact ⟨hfac, hf₁_spec, hf₂_spec, hf₃_spec, hf₄_spec⟩

/-- **Example (`main.tex:211-213`)**: every ternary cyclic code of length `10` is LCD. -/
theorem example_ternary_length_ten_all_lcd :
    ∀ C : LinearCode (ZMod 3) (Fin 10), IsCyclicCode C → C.IsLCD := fun C hC ↦
  cor_sr (by rw [ZMod.card 3]; decide) (fun i ↦ by
    rw [ZMod.card 3]; exact cyclotomicCoset_neg_eq_zmod_ten_three i) hC

end Examples

end Papers.arxiv_2304_12229
