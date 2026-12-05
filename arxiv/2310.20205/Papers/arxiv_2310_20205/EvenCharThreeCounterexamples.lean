module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v1), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20205.EvenCharThreeOutside

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Counterexamples and Example 4.2 for the Char-$3$ Permutation Family

This module formalizes concrete counterexamples to the literal statement of Theorem 4.1(2) and
both the corrected and literal versions of Example 4.2 from Section 4 of
Kirpa Garg, Sartaj Ul Hasan, and Pantelimon Stănică, *The differential properties of certain
permutation polynomials over finite fields* (`arXiv:2310.20205`), verified under standard Lean
axioms:

1. **Counterexamples to literal Theorem 4.1(2)**:
   - `Papers.arxiv_2310_20205.counterexample_thm4_1_zero_trace_galoisField_three_four`: over
     `GaloisField 3 4` ($\mathbb{F}_{81}$, $m = 2$), there exist $\delta, c \notin \mathbb{F}_9$
     with $\delta \neq 0$, $\mathrm{Tr}_2^4(\delta) = 0$ (so
     $1 - \mathrm{Tr}_2^4(\delta)^4 = 1^2 \in (\mathbb{F}_9^\times)^2$), and
     ${}_c\Delta_F = 1 \neq 3$.
   - `Papers.arxiv_2310_20205.counterexample_thm4_1_odd_m_galoisField_three_six`: over
     `GaloisField 3 6` ($\mathbb{F}_{729}$, $m = 3$), there exist $\delta$ with
     $\mathrm{Tr}_3^6(\delta) \neq 0$ and
     $1 - \mathrm{Tr}_3^6(\delta)^4 \in (\mathbb{F}_{27}^\times)^2$, and
     $c \notin \mathbb{F}_{27}$, such that ${}_c\Delta_F = 27 = 3^3 \neq 3$.
   - `Papers.arxiv_2310_20205.not_theorem_4_1_two_literal`: direct negation of the literal
     universal statement of Theorem 4.1(2).
2. **Example 4.2 over $\mathbb{F}_{3^4}$ (`GaloisField 3 4`)**:
   - `Papers.arxiv_2310_20205.example_4_2_galoisField_three_four`: constructs a primitive
     element $g \in \mathrm{GaloisField}\,3\,4$ (root of the irreducible polynomial
     $X^4 + 2 X^3 + 2 \in (\mathrm{ZMod}\,3)[X]$) of multiplicative order $80$, verifies
     $(2 g^3 + 2 g^2 + 2) \in \mathbb{F}_9^\times$ and
     $(2 g^3 + 2 g^2 + 2)^2 = 1 - \mathrm{Tr}_2^4(g^{10})^4$, and proves `permPolyT6 2 (g ^ 10)`
     permutes $\mathbb{F}_{81}$, is P$c$N for $c \in \{0, g^{10}, \dots, g^{70}\}$, has
     ${}_c\Delta_F = 3$ for all $c \notin \mathbb{F}_9$, and satisfies $g^{80} = 1$ with
     ${}_1\Delta_F = 81$.
   - `Papers.arxiv_2310_20205.example_4_2_typo_not_isPermutation_galoisField_three_four`: proves
     that the literal polynomial $(X^9 - X + g^{10})^{13} + (X^9 - X + g^{33})^5 + X$ printed in
     Example 4.2 (`main.tex`, line 1134) maps the distinct elements $2g + 2g^2$ and $1 + 2g^3$ to
     $1 + g^3$ and hence is not a permutation polynomial on $\mathbb{F}_{81}$.

## Main declarations

* `Papers.arxiv_2310_20205.counterexample_thm4_1_zero_trace_galoisField_three_four`
* `Papers.arxiv_2310_20205.counterexample_thm4_1_odd_m_galoisField_three_six`
* `Papers.arxiv_2310_20205.not_theorem_4_1_two_literal`
* `Papers.arxiv_2310_20205.example_4_2_galoisField_three_four`
* `Papers.arxiv_2310_20205.example_4_2_typo_not_isPermutation_galoisField_three_four`

## Source correspondence

* Theorem 4.1(2) (`\label{T6}`, `main.tex`, lines 963–969):
  counterexamples `counterexample_thm4_1_zero_trace_galoisField_three_four`,
  `counterexample_thm4_1_odd_m_galoisField_three_six`, and refutation
  `not_theorem_4_1_two_literal`.
* Example 4.2 (`main.tex`, lines 1133–1136):
  `example_4_2_galoisField_three_four` (corrected polynomial and multiplier set) and
  `example_4_2_typo_not_isPermutation_galoisField_three_four` (literal $g^{33}$ typo).

## Formalization notes

1. Theorem 4.1(2) fails when $\mathrm{Tr}_m^{2m}(\delta) = 0$ (${}_c\Delta_F = 1$) and for odd $m$
   when $t^4 + \mu^2 (1 - t^4) = 0$ (${}_c\Delta_F = 3^m$), witnessed by the first three theorems.
2. Example 4.2 writes $(X^9 - X + g^{33})^5$ instead of $(X^9 - X + g^{10})^5$ in the second term
   of $F(X)$ (the literal polynomial is not a permutation polynomial, taking the value $1 + g^3$ at
   both $2g + 2g^2$ and $1 + 2g^3$ modulo $g^4 + 2g^3 + 2 = 0$), and lists $g^{80} = 1$ among the
   P$c$N multipliers even though ${}_1\Delta_F = 81$. See `Papers/arxiv_2310_20205/README.md`
   (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

section CharThreeCounterexamples

/-- **Counterexample 1 to the literal statement of Theorem 4.1(2)** on `GaloisField 3 4`
($\mathbb{F}_{81}$, $m = 2$): there exist $\delta \in \mathrm{GaloisField}\,3\,4 \setminus
\mathbb{F}_9$ and $c \in \mathrm{GaloisField}\,3\,4 \setminus \mathbb{F}_9$ such that
$1 - \mathrm{Tr}_2^4(\delta)^4 = 1^2 \in (\mathbb{F}_9^\times)^2$ (since
$\mathrm{Tr}_2^4(\delta) = 0$), yet the $c$-differential uniformity of `permPolyT6 2 δ` is
$1 \neq 3$. -/
theorem counterexample_thm4_1_zero_trace_galoisField_three_four :
    ∃ δ c : GaloisField 3 4,
      δ ≠ 0 ∧
      δ ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 ∧
      (∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2,
        r ≠ 0 ∧ r ^ 2 = 1 - (relTrace 3 2 (2 * 2) δ) ^ 4) ∧
      c ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 ∧
      cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 δ).eval x) c = 1 ∧
      cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 δ).eval x) c ≠ 3 := by
  classical
  have hcard : Nat.card (GaloisField 3 4) = 3 ^ (2 * 2) := GaloisField.card 3 4 (by decide)
  obtain ⟨hV_card, -⟩ := card_frob_neg_charThree (K := GaloisField 3 4) hcard
  have hgt1 : 1 < Nat.card {v : GaloisField 3 4 // v ^ (3 ^ 2) = -v} := by rw [hV_card]; decide
  let _ := Fintype.ofFinite {v : GaloisField 3 4 // v ^ (3 ^ 2) = -v}
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial] at hgt1
  have h0_V : (0 : GaloisField 3 4) ^ (3 ^ 2) = -(0 : GaloisField 3 4) := by norm_num
  obtain ⟨⟨δ, hδ_neg⟩, hδ_ne_sub⟩ :=
    exists_ne (⟨0, h0_V⟩ : {v : GaloisField 3 4 // v ^ (3 ^ 2) = -v})
  have hδ_ne : δ ≠ 0 := fun h0 ↦ hδ_ne_sub (Subtype.ext h0)
  have hδ_not_mem : δ ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 := by
    rw [mem_frobeniusPow_zmod_iff]
    intro hfix
    have h2δ : (2 : GaloisField 3 4) * δ = 0 := by
      calc
        (2 : GaloisField 3 4) * δ = δ - (-δ) := by ring
        _ = δ ^ (3 ^ 2) - δ ^ (3 ^ 2) := by nth_rw 1 [← hfix]; rw [← hδ_neg]
        _ = 0 := sub_self _
    exact hδ_ne ((mul_eq_zero.mp h2δ).resolve_left charThree_two_ne_zero)
  have htr0 : relTrace 3 2 (2 * 2) δ = 0 := by
    rw [relTrace_two_mul 3 (by decide : 1 ≤ 2) δ, hδ_neg, add_neg_cancel]
  have hsq : ∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2,
      r ≠ 0 ∧ r ^ 2 = 1 - (relTrace 3 2 (2 * 2) δ) ^ 4 :=
    ⟨1, one_mem _, one_ne_zero, by rw [htr0]; norm_num⟩
  have hcu : cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 δ).eval x) δ = 1 := by
    rw [cDifferentialUniformity_permPolyT6_outside_subfield (by decide : 1 ≤ 2) hcard hδ_not_mem,
      ite_eq_left_iff.mpr (fun h ↦ absurd htr0 h)]
  exact ⟨δ, δ, hδ_ne, hδ_not_mem, hsq, hδ_not_mem, hcu, by rw [hcu]; decide⟩

private lemma eq_X_add_C_of_monic_natDegree_one {R : Type*} [CommRing R] {q : R[X]}
    (hqm : q.Monic) (hqd : q.natDegree = 1) : q = X + C (q.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp
  · have h1 := hqm.leadingCoeff
    rw [leadingCoeff, hqd] at h1
    simp [h1]
  · have hq0 : q.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hq0, coeff_X]

private lemma eq_X_sq_add_C_mul_X_add_C_of_monic_natDegree_two {R : Type*} [CommRing R]
    {q : R[X]} (hqm : q.Monic) (hqd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp [coeff_X_pow]
  · have h2 := hqm.leadingCoeff
    rw [leadingCoeff, hqd] at h2
    simp [h2, coeff_X_pow]
  · have hq0 : q.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hq0, coeff_X_pow]

private lemma irred_f3_charThree :
    Irreducible (X ^ 3 + C (2 : ZMod 3) * X + 1 : (ZMod 3)[X]) := by
  let f3 : (ZMod 3)[X] := X ^ 3 + C 2 * X + 1
  have hf3_deg : f3.natDegree = 3 := by dsimp only [f3]; compute_degree!
  have hf3_monic : f3.Monic := by
    rw [Monic, leadingCoeff, hf3_deg]
    simp [f3, coeff_X_pow, coeff_one]
  have hf3_ne_one : f3 ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1
    rw [hf3_deg, natDegree_one] at hd
    omega
  rw [hf3_monic.irreducible_iff_lt_natDegree_lt hf3_ne_one, hf3_deg]
  intro q hqm hqd hdvd
  rw [Finset.mem_Ioc] at hqd
  have hq1 : q.natDegree = 1 := by omega
  have hq_eq := eq_X_add_C_of_monic_natDegree_one hqm hq1
  have hroot : f3.eval (-q.coeff 0) = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rw [hq_eq]; simp)
  have hno_root : ∀ x : ZMod 3, x ^ 3 + 2 * x + 1 ≠ 0 := by decide
  refine hno_root (-q.coeff 0) ?_
  simpa [f3] using hroot

/-- **Counterexample 2 to the literal statement of Theorem 4.1(2)** on `GaloisField 3 6`
($\mathbb{F}_{729}$, $m = 3$): there exist $\delta \in \mathrm{GaloisField}\,3\,6$ with
$\mathrm{Tr}_3^6(\delta) \neq 0$ and $1 - \mathrm{Tr}_3^6(\delta)^4 \in (\mathbb{F}_{27}^\times)^2$,
and $c \in \mathrm{GaloisField}\,3\,6 \setminus \mathbb{F}_{27}$, such that the $c$-differential
uniformity of `permPolyT6 3 δ` is $27 = 3^3 \neq 3$. -/
theorem counterexample_thm4_1_odd_m_galoisField_three_six :
    ∃ δ c : GaloisField 3 6,
      relTrace 3 3 (2 * 3) δ ≠ 0 ∧
      (∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 6) 3,
        r ≠ 0 ∧ r ^ 2 = 1 - (relTrace 3 3 (2 * 3) δ) ^ 4) ∧
      c ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 6) 3 ∧
      cDifferentialUniformity (fun x : GaloisField 3 6 ↦ (permPolyT6 3 δ).eval x) c = 27 ∧
      cDifferentialUniformity (fun x : GaloisField 3 6 ↦ (permPolyT6 3 δ).eval x) c ≠ 3 := by
  classical
  let K := GaloisField 3 6
  let E := IntermediateField.frobeniusPow (ZMod 3) K 3
  have hcard : Nat.card K = 3 ^ (2 * 3) := GaloisField.card 3 6 (by decide)
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  have h2_ne : (2 : K) ≠ 0 := charThree_two_ne_zero
  let f3 : (ZMod 3)[X] := X ^ 3 + C 2 * X + 1
  have hf3_deg : f3.natDegree = 3 := by dsimp only [f3]; compute_degree!
  have hf3_irred : Irreducible f3 := irred_f3_charThree
  let _ : Fact (Irreducible f3) := ⟨hf3_irred⟩
  let L := AdjoinRoot f3
  let pb := AdjoinRoot.powerBasis hf3_irred.ne_zero
  let _ : Fintype L := Module.fintypeOfFintype pb.basis
  have hfin_L : Module.finrank (ZMod 3) L = 3 := pb.finrank.trans hf3_deg
  have hfin_K : Module.finrank (ZMod 3) K = 6 := GaloisField.finrank 3 (by decide)
  have hdvd_LK : Module.finrank (ZMod 3) L ∣ Module.finrank (ZMod 3) K := by
    rw [hfin_L, hfin_K]; decide
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 3) (K := L) (L := K) hdvd_LK
  let α : K := ι (AdjoinRoot.root f3)
  have hα_root : α ^ 3 + 2 * α + 1 = 0 := by
    have hr0 := congrArg ι (AdjoinRoot.eval₂_root f3)
    simpa [f3, α, map_add, map_mul, map_pow, map_one, map_ofNat] using hr0
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0] at hα_root; norm_num at hα_root
  have hα_mem_E : α ∈ E := by
    rw [mem_frobeniusPow_zmod_iff]
    have hcard_L : Fintype.card L = 27 := by
      have hdim : pb.dim = 3 := pb.finrank.symm.trans hfin_L
      rw [Module.card_fintype pb.basis, hdim, ZMod.card]; decide
    have hpow_L : (AdjoinRoot.root f3) ^ 27 = AdjoinRoot.root f3 := by
      rw [← hcard_L]; exact FiniteField.pow_card _
    simpa [α, map_pow] using congrArg ι hpow_L
  let r : K := α ^ 2 + α
  have hr_mem_E : r ∈ E := add_mem (pow_mem hα_mem_E 2) hα_mem_E
  have hr_sq : r ^ 2 = 1 - α ^ 4 := by
    dsimp only [r]
    linear_combination (2 * α + 2) * hα_root - (α ^ 2 + 2 * α + 1) * h3
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hα_m1 : α + 1 = 0 :=
      (mul_eq_zero.mp (show α * (α + 1) = 0 by linear_combination hr0)).resolve_left hα_ne
    exact one_ne_zero (by linear_combination hα_root - (α ^ 2 - α + 3) * hα_m1 + h3)
  let δ : K := 2 * α
  have hα_pow : α ^ (3 ^ 3) = α := (mem_frobeniusPow_zmod_iff (x := α)).mp hα_mem_E
  have htr_δ : relTrace 3 3 (2 * 3) δ = α := by
    rw [relTrace_two_mul 3 (by decide : 1 ≤ 3) δ]
    dsimp only [δ]
    have h2_27 : (2 : K) ^ (3 ^ 3) = 2 := by
      have h2_m1 : (2 : K) = -1 := by linear_combination h3
      rw [h2_m1, show 3 ^ 3 = 27 by decide, show (-1 : K) ^ 27 = -1 by norm_num, ← h2_m1]
    rw [mul_pow, h2_27, hα_pow]
    linear_combination α * h3
  obtain ⟨hV_card, -⟩ := card_frob_neg_charThree (K := K) hcard
  have hgt1 : 1 < Nat.card {v : K // v ^ (3 ^ 3) = -v} := by rw [hV_card]; decide
  let _ := Fintype.ofFinite {v : K // v ^ (3 ^ 3) = -v}
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial] at hgt1
  have h0_V : (0 : K) ^ (3 ^ 3) = -(0 : K) := by norm_num
  obtain ⟨⟨v₀, hv₀_neg⟩, hv₀_ne_sub⟩ := exists_ne (⟨0, h0_V⟩ : {v : K // v ^ (3 ^ 3) = -v})
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀_ne_sub (Subtype.ext h0)
  have hv₀2_mem : v₀ ^ 2 ∈ E := by
    rw [mem_frobeniusPow_zmod_iff, ← pow_mul, mul_comm 2, pow_mul, hv₀_neg, neg_sq]
  let v₀2_E : E := ⟨v₀ ^ 2, hv₀2_mem⟩
  have hv₀2_E_ne : v₀2_E ≠ 0 := fun h0 ↦ pow_ne_zero 2 hv₀_ne (congrArg Subtype.val h0)
  let _ : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = 27 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_frobeniusPow_charThree (K := K) hcard
  have hchar_E : ringChar E ≠ 2 := by rw [ringChar.eq E 3]; decide
  have hv₀2_not_sq : ¬ IsSquare v₀2_E := by
    rintro ⟨uE, huE⟩
    refine not_exists_sq_eq_of_pow_eq_neg_charThree hv₀_neg hv₀_ne ⟨uE.1, ?_, ?_⟩
    · exact (mem_frobeniusPow_zmod_iff (x := uE.1)).mp uE.2
    · rw [sq]
      exact (congrArg Subtype.val huE).symm
  have hv₀2_pow13 : v₀2_E ^ 13 = -1 := by
    have hdich := FiniteField.pow_dichotomy hchar_E hv₀2_E_ne
    have hnot1 : v₀2_E ^ (Fintype.card E / 2) ≠ 1 :=
      mt (FiniteField.isSquare_iff hchar_E hv₀2_E_ne).mpr hv₀2_not_sq
    have h13 : Fintype.card E / 2 = 13 := by rw [hE_card]
    simpa [h13] using hdich.resolve_left hnot1
  have hneg_v₀2_sq : IsSquare (-v₀2_E) := by
    rw [FiniteField.isSquare_iff hchar_E (neg_ne_zero.mpr hv₀2_E_ne), hE_card,
      show 27 / 2 = 13 by decide, Odd.neg_pow (by decide : Odd 13), hv₀2_pow13, neg_neg]
  rcases hneg_v₀2_sq with ⟨sE, hsE⟩
  have hs_mem : (sE : K) ^ (3 ^ 3) = (sE : K) := (mem_frobeniusPow_zmod_iff (x := sE.1)).mp sE.2
  have hs_sq : (sE : K) ^ 2 = -v₀ ^ 2 := by
    rw [sq]
    exact (congrArg Subtype.val hsE).symm
  let i_skew : K := v₀ * (sE : K)⁻¹
  have hi_skew_neg : i_skew ^ (3 ^ 3) = -i_skew := by
    dsimp only [i_skew]; rw [mul_pow, inv_pow, hv₀_neg, hs_mem, neg_mul]
  have hi_skew_sq : i_skew ^ 2 = -1 := by
    dsimp only [i_skew]
    rw [mul_pow, inv_pow, hs_sq]
    have hv2_ne : v₀ ^ 2 ≠ 0 := pow_ne_zero 2 hv₀_ne
    field_simp [hv2_ne]
  let μ_target : K := i_skew * α ^ 2 * r⁻¹
  have hr_pow : r ^ (3 ^ 3) = r := (mem_frobeniusPow_zmod_iff (x := r)).mp hr_mem_E
  have hμ_target_neg : μ_target ^ (3 ^ 3) = -μ_target := by
    dsimp only [μ_target]
    rw [mul_pow, mul_pow, inv_pow, hi_skew_neg, ← pow_mul, mul_comm 2, pow_mul, hα_pow, hr_pow,
      neg_mul, neg_mul]
  have hμ_target_ne : μ_target ≠ 0 := by
    have hi_ne : i_skew ≠ 0 := fun hi0 ↦ by
      rw [hi0, zero_pow (by decide)] at hi_skew_sq
      exact one_ne_zero (neg_eq_zero.mp hi_skew_sq.symm)
    exact mul_ne_zero (mul_ne_zero hi_ne (pow_ne_zero 2 hα_ne)) (inv_ne_zero hr_ne)
  let d_target : K := μ_target + 1
  have hd_target_ne : d_target ≠ 0 := by
    intro hd0
    have hμ_m1 : μ_target = -1 := eq_neg_of_add_eq_zero_left hd0
    rw [hμ_m1] at hμ_target_neg
    have hcontra : (-1 : K) = 1 := by norm_num at hμ_target_neg; exact hμ_target_neg
    exact h2_ne (by linear_combination -hcontra)
  let c : K := 1 - d_target⁻¹
  have h1c_inv : (1 - c)⁻¹ = d_target := by dsimp only [c]; rw [sub_sub_cancel, inv_inv]
  have hμ_c : ((1 - c)⁻¹) ^ (3 ^ 3) - (1 - c)⁻¹ = μ_target := by
    rw [h1c_inv]
    dsimp only [d_target]
    let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
    rw [add_pow_expChar_pow, hμ_target_neg, one_pow]
    linear_combination -μ_target * h3
  have hc_not_mem : c ∉ E := by
    rw [mem_frobeniusPow_zmod_iff]
    intro hc_fix
    let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
    have hd_fix : d_target ^ (3 ^ 3) = d_target := by
      rw [← h1c_inv, inv_pow, sub_pow_expChar_pow, one_pow, hc_fix]
    rw [h1c_inv, hd_fix, sub_self] at hμ_c
    exact hμ_target_ne hμ_c.symm
  have hC0_zero : (relTrace 3 3 (2 * 3) δ) ^ 4 +
      (((1 - c)⁻¹) ^ (3 ^ 3) - (1 - c)⁻¹) ^ 2 *
        (1 - (relTrace 3 3 (2 * 3) δ) ^ 4) = 0 := by
    rw [htr_δ, hμ_c, ← hr_sq]
    dsimp only [μ_target]
    have hmul_sq : (i_skew * α ^ 2 * r⁻¹) ^ 2 = i_skew ^ 2 * α ^ 4 * (r ^ 2)⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, ← pow_mul]
    rw [hmul_sq, hi_skew_sq, inv_mul_cancel_right₀ (pow_ne_zero 2 hr_ne)]
    ring
  have hsq_δ : ∃ r' ∈ E, r' ≠ 0 ∧ r' ^ 2 = 1 - (relTrace 3 3 (2 * 3) δ) ^ 4 := by
    rw [htr_δ]; exact ⟨r, hr_mem_E, hr_ne, hr_sq⟩
  have htr_ne : relTrace 3 3 (2 * 3) δ ≠ 0 := htr_δ ▸ hα_ne
  have hcu : cDifferentialUniformity (fun x : K ↦ (permPolyT6 3 δ).eval x) c = 27 := by
    rw [cDifferentialUniformity_permPolyT6_outside_subfield (by decide : 1 ≤ 3) hcard hc_not_mem,
      ite_eq_right_iff.mpr (fun h ↦ absurd h htr_ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hC0_zero h)]
    decide
  exact ⟨δ, c, htr_ne, hsq_δ, hc_not_mem, hcu, by rw [hcu]; decide⟩

/-- Direct negation of the literal universal statement of Theorem 4.1(2) (`\label{T6}`,
`main.tex`, lines 963–969), witnessed by
`counterexample_thm4_1_zero_trace_galoisField_three_four`. -/
theorem not_theorem_4_1_two_literal :
    ¬ ∀ (K : Type) [Field K] [Finite K] [CharP K 3] [Algebra (ZMod 3) K]
      (m : ℕ), 1 ≤ m → Nat.card K = 3 ^ (2 * m) →
      ∀ δ : K,
        (∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) K m,
          r ≠ 0 ∧ r ^ 2 = 1 - (relTrace 3 m (2 * m) δ) ^ 4) →
        ∀ c : K, c ∉ IntermediateField.frobeniusPow (ZMod 3) K m →
          cDifferentialUniformity (fun x : K ↦ (permPolyT6 m δ).eval x) c = 3 := by
  intro h
  obtain ⟨δ, c, -, -, hsq, hc_not, -, hne⟩ :=
    counterexample_thm4_1_zero_trace_galoisField_three_four
  exact hne (h (GaloisField 3 4) 2 (by decide) (GaloisField.card 3 4 (by decide)) δ hsq c hc_not)

private lemma irred_f4_charThree :
    Irreducible (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2 : (ZMod 3)[X]) := by
  let f4 : (ZMod 3)[X] := X ^ 4 + C 2 * X ^ 3 + C 2
  have hf4_eq : (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2 : (ZMod 3)[X]) = f4 := by
    dsimp only [f4]
    rw [map_ofNat]
  rw [hf4_eq]
  have hf4_deg : f4.natDegree = 4 := by dsimp only [f4]; compute_degree!
  have hf4_monic : f4.Monic := by
    rw [Monic, leadingCoeff, hf4_deg]
    simp [f4, coeff_X_pow]
  have hf4_ne_one : f4 ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1
    rw [hf4_deg, natDegree_one] at hd
    omega
  rw [hf4_monic.irreducible_iff_lt_natDegree_lt hf4_ne_one, hf4_deg]
  intro q hqm hqd hdvd
  rw [Finset.mem_Ioc] at hqd
  have hq12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hq12 with hq1 | hq2
  · have hq_eq := eq_X_add_C_of_monic_natDegree_one hqm hq1
    have hroot : f4.eval (-q.coeff 0) = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rw [hq_eq]; simp)
    have hno_root : ∀ x : ZMod 3, x ^ 4 + 2 * x ^ 3 + 2 ≠ 0 := by decide
    exact hno_root (-q.coeff 0) (by simpa [f4] using hroot)
  · rcases hdvd with ⟨r, hr_eq⟩
    have hq_ne : q ≠ 0 := hqm.ne_zero
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      rw [hr0, mul_zero] at hr_eq
      exact hf4_monic.ne_zero hr_eq
    have hr_deg : r.natDegree = 2 := by
      have hdeg := congrArg Polynomial.natDegree hr_eq
      rw [hf4_deg, natDegree_mul hq_ne hr_ne, hq2] at hdeg
      omega
    have hr_monic : r.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hr_eq
      rw [hf4_monic.leadingCoeff, leadingCoeff_mul, hqm.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_form := eq_X_sq_add_C_mul_X_add_C_of_monic_natDegree_two hqm hq2
    have hr_form := eq_X_sq_add_C_mul_X_add_C_of_monic_natDegree_two hr_monic hr_deg
    let a := q.coeff 1
    let b := q.coeff 0
    let c := r.coeff 1
    let d := r.coeff 0
    have h_expand : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d) := by
      simp only [map_add, map_mul]
      ring
    have hmul_form :
        f4 = X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 +
          C (a * d + b * c) * X + C (b * d) := by
      rw [hr_eq]
      conv_lhs => rw [hq_form, hr_form]
      exact h_expand
    have hc3 : a + c = 2 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) hmul_form
      simp only [f4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      linear_combination -h
    have hc2 : b + d + a * c = 0 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) hmul_form
      simp only [f4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      linear_combination -h
    have hc1 : a * d + b * c = 0 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) hmul_form
      simp only [f4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      linear_combination -h
    have hc0 : b * d = 2 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) hmul_form
      simp only [f4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
      norm_num at h
      linear_combination -h
    have hno_quad : ∀ a b c d : ZMod 3,
        ¬ (a + c = 2 ∧ b + d + a * c = 0 ∧ a * d + b * c = 0 ∧ b * d = 2) := by decide
    exact hno_quad a b c d ⟨hc3, hc2, hc1, hc0⟩

private lemma aeval_ne_zero_of_natDegree_lt_four {g : GaloisField 3 4}
    (hg_root : g ^ 4 + 2 * g ^ 3 + 2 = 0) {q : (ZMod 3)[X]}
    (hq0 : q ≠ 0) (hq_deg : q.natDegree < 4) : Polynomial.aeval g q ≠ 0 := by
  intro hq_eval
  have hf4_deg : (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2).natDegree = 4 := by compute_degree!
  have hndvd : ¬ (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2) ∣ q := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq0
    omega
  have hcop : IsCoprime (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2) q :=
    irred_f4_charThree.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨u, v, huv⟩
  have hev := congrArg (Polynomial.aeval g) huv
  have hf4_ev : Polynomial.aeval g (X ^ 4 + C (2 : ZMod 3) * X ^ 3 + 2) = 0 := by
    simpa [map_add, map_mul, map_pow, map_ofNat] using hg_root
  rw [map_add, map_mul, map_mul, hf4_ev, hq_eval, mul_zero, mul_zero, add_zero, map_one] at hev
  exact zero_ne_one hev

private lemma exists_root_f4_galoisField_three_four :
    ∃ g : GaloisField 3 4, g ^ 4 + 2 * g ^ 3 + 2 = 0 := by
  let f4 : (ZMod 3)[X] := X ^ 4 + C 2 * X ^ 3 + 2
  have hf4_deg : f4.natDegree = 4 := by dsimp only [f4]; compute_degree!
  have hf4_irred : Irreducible f4 := irred_f4_charThree
  let _ : Fact (Irreducible f4) := ⟨hf4_irred⟩
  let L := AdjoinRoot f4
  let pb := AdjoinRoot.powerBasis hf4_irred.ne_zero
  have hfin_L : Module.finrank (ZMod 3) L = 4 := pb.finrank.trans hf4_deg
  have hfin_K : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 :=
    GaloisField.finrank 3 (by decide)
  have hdvd_LK : Module.finrank (ZMod 3) L ∣ Module.finrank (ZMod 3) (GaloisField 3 4) := by
    rw [hfin_L, hfin_K]
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 3) (K := L)
    (L := GaloisField 3 4) hdvd_LK
  refine ⟨ι (AdjoinRoot.root f4), ?_⟩
  have hr0 := congrArg ι (AdjoinRoot.eval₂_root f4)
  simpa [f4, map_add, map_mul, map_pow, map_ofNat] using hr0

private lemma f4_root_powers {g : GaloisField 3 4} (hg_root : g ^ 4 + 2 * g ^ 3 + 2 = 0) :
    g ≠ 0 ∧
    g ^ 4 = g ^ 3 + 1 ∧
    g ^ 5 = g ^ 3 + g + 1 ∧
    g ^ 6 = g ^ 3 + g ^ 2 + g + 1 ∧
    g ^ 9 = g ^ 3 + g ^ 2 + 2 * g ∧
    g ^ 10 = 2 * g ^ 3 + 2 * g ^ 2 + 1 ∧
    g ^ 16 = 2 * g ^ 2 + g + 2 ∧
    g ^ 20 = 2 * g ^ 3 + 2 * g ^ 2 + 2 ∧
    g ^ 30 = g ^ 3 + g ^ 2 ∧
    g ^ 33 = 2 * g ^ 3 + g ^ 2 + 2 * g + 2 ∧
    g ^ 39 = 2 * g ^ 3 + g ^ 2 ∧
    g ^ 40 = -1 ∧
    g ^ 80 = 1 := by
  have h3 : (3 : GaloisField 3 4) = 0 := charThree_three_eq_zero
  have hg_ne : g ≠ 0 := fun h0 ↦
    charThree_two_ne_zero (by rw [h0] at hg_root; simpa using hg_root)
  have hg4 : g ^ 4 = g ^ 3 + 1 := by linear_combination hg_root - (g ^ 3 + 1) * h3
  have hg5 : g ^ 5 = g ^ 3 + g + 1 := by
    calc
      g ^ 5 = g * g ^ 4 := by ring
      _ = g * (g ^ 3 + 1) := by rw [hg4]
      _ = g ^ 4 + g := by ring
      _ = g ^ 3 + g + 1 := by rw [hg4]; ring
  have hg6 : g ^ 6 = g ^ 3 + g ^ 2 + g + 1 := by
    calc
      g ^ 6 = g * g ^ 5 := by ring
      _ = g * (g ^ 3 + g + 1) := by rw [hg5]
      _ = g ^ 4 + g ^ 2 + g := by ring
      _ = g ^ 3 + g ^ 2 + g + 1 := by rw [hg4]; ring
  have hg8 : g ^ 8 = g ^ 2 + g + 2 := by
    calc
      g ^ 8 = g ^ 4 * g ^ 4 := by ring
      _ = g ^ 6 + 2 * g ^ 3 + 1 := by rw [hg4]; ring
      _ = (g ^ 3 + g ^ 2 + g + 1) + 2 * g ^ 3 + 1 := by rw [hg6]
      _ = g ^ 2 + g + 2 := by linear_combination g ^ 3 * h3
  have hg9 : g ^ 9 = g ^ 3 + g ^ 2 + 2 * g := by
    calc
      g ^ 9 = g * g ^ 8 := by ring
      _ = g ^ 3 + g ^ 2 + 2 * g := by rw [hg8]; ring
  have hg10 : g ^ 10 = 2 * g ^ 3 + 2 * g ^ 2 + 1 := by
    calc
      g ^ 10 = g * g ^ 9 := by ring
      _ = g ^ 4 + g ^ 3 + 2 * g ^ 2 := by rw [hg9]; ring
      _ = 2 * g ^ 3 + 2 * g ^ 2 + 1 := by rw [hg4]; ring
  have hg16 : g ^ 16 = 2 * g ^ 2 + g + 2 := by
    calc
      g ^ 16 = (g ^ 8) ^ 2 := by ring
      _ = g ^ 4 + 2 * g ^ 3 + 5 * g ^ 2 + 4 * g + 4 := by rw [hg8]; ring
      _ = (g ^ 3 + 1) + 2 * g ^ 3 + 5 * g ^ 2 + 4 * g + 4 := by rw [hg4]
      _ = 2 * g ^ 2 + g + 2 := by linear_combination (g ^ 3 + g ^ 2 + g + 1) * h3
  have hg20 : g ^ 20 = 2 * g ^ 3 + 2 * g ^ 2 + 2 := by
    calc
      g ^ 20 = (g ^ 10) ^ 2 := by ring
      _ = 4 * g ^ 6 + 8 * g ^ 5 + 4 * g ^ 4 + 4 * g ^ 3 + 4 * g ^ 2 + 1 := by rw [hg10]; ring
      _ = 4 * (g ^ 3 + g ^ 2 + g + 1) + 8 * (g ^ 3 + g + 1) + 4 * (g ^ 3 + 1) +
            4 * g ^ 3 + 4 * g ^ 2 + 1 := by rw [hg6, hg5, hg4]
      _ = 2 * g ^ 3 + 2 * g ^ 2 + 2 := by
        linear_combination (6 * g ^ 3 + 2 * g ^ 2 + 4 * g + 5) * h3
  have hg30 : g ^ 30 = g ^ 3 + g ^ 2 := by
    calc
      g ^ 30 = g ^ 10 * g ^ 20 := by ring
      _ = 4 * g ^ 6 + 8 * g ^ 5 + 4 * g ^ 4 + 6 * g ^ 3 + 6 * g ^ 2 + 2 := by
        rw [hg10, hg20]; ring
      _ = 4 * (g ^ 3 + g ^ 2 + g + 1) + 8 * (g ^ 3 + g + 1) + 4 * (g ^ 3 + 1) +
            6 * g ^ 3 + 6 * g ^ 2 + 2 := by rw [hg6, hg5, hg4]
      _ = g ^ 3 + g ^ 2 := by linear_combination (7 * g ^ 3 + 3 * g ^ 2 + 4 * g + 6) * h3
  have hg33 : g ^ 33 = 2 * g ^ 3 + g ^ 2 + 2 * g + 2 := by
    calc
      g ^ 33 = g ^ 30 * g ^ 3 := by ring
      _ = g ^ 6 + g ^ 5 := by rw [hg30]; ring
      _ = 2 * g ^ 3 + g ^ 2 + 2 * g + 2 := by rw [hg6, hg5]; ring
  have hg39 : g ^ 39 = 2 * g ^ 3 + g ^ 2 := by
    calc
      g ^ 39 = g ^ 30 * g ^ 9 := by ring
      _ = g ^ 6 + 2 * g ^ 5 + 3 * g ^ 4 + 2 * g ^ 3 := by rw [hg30, hg9]; ring
      _ = (g ^ 3 + g ^ 2 + g + 1) + 2 * (g ^ 3 + g + 1) + 3 * (g ^ 3 + 1) + 2 * g ^ 3 := by
        rw [hg6, hg5, hg4]
      _ = 2 * g ^ 3 + g ^ 2 := by linear_combination (2 * g ^ 3 + g + 2) * h3
  have hg40 : g ^ 40 = -1 := by
    calc
      g ^ 40 = (g ^ 20) ^ 2 := by ring
      _ = 4 * g ^ 6 + 8 * g ^ 5 + 4 * g ^ 4 + 8 * g ^ 3 + 8 * g ^ 2 + 4 := by rw [hg20]; ring
      _ = 4 * (g ^ 3 + g ^ 2 + g + 1) + 8 * (g ^ 3 + g + 1) + 4 * (g ^ 3 + 1) +
            8 * g ^ 3 + 8 * g ^ 2 + 4 := by rw [hg6, hg5, hg4]
      _ = -1 := by linear_combination (8 * g ^ 3 + 4 * g ^ 2 + 4 * g + 7) * h3
  have hg80 : g ^ 80 = 1 := by
    rw [show g ^ 80 = (g ^ 40) ^ 2 by ring, hg40, neg_one_sq]
  exact ⟨hg_ne, hg4, hg5, hg6, hg9, hg10, hg16, hg20, hg30, hg33, hg39, hg40, hg80⟩

private lemma f4_root_primitive {g : GaloisField 3 4} (hg_root : g ^ 4 + 2 * g ^ 3 + 2 = 0) :
    ∃ hg : g ≠ 0, orderOf (Units.mk0 g hg) = 80 ∧ Subgroup.zpowers (Units.mk0 g hg) = ⊤ := by
  obtain ⟨hg_ne, _, _, _, _, _, hg16, _, _, _, _, hg40, hg80⟩ := f4_root_powers hg_root
  let u : (GaloisField 3 4)ˣ := Units.mk0 g hg_ne
  have hu80 : u ^ 80 = 1 := Units.ext (by simpa [u] using hg80)
  have hord_dvd : orderOf u ∣ 80 := orderOf_dvd_of_pow_eq_one hu80
  have hg40_ne : g ^ 40 ≠ 1 := by
    rw [hg40]
    intro hneg1
    exact charThree_two_ne_zero (show (2 : GaloisField 3 4) = 0 by linear_combination -hneg1)
  have hg16_ne : g ^ 16 ≠ 1 := by
    intro h16
    have hq0 : (C (2 : ZMod 3) * X ^ 2 + X + 1 : (ZMod 3)[X]) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      norm_num at hev
    have hq_deg : (C (2 : ZMod 3) * X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree < 4 := by
      compute_degree!
    refine aeval_ne_zero_of_natDegree_lt_four hg_root hq0 hq_deg ?_
    have heq : 2 * g ^ 2 + g + 1 = 0 := by linear_combination -hg16 + h16
    simpa [map_add, map_mul, map_pow, map_ofNat] using heq
  have h16_dvd : 16 ∣ orderOf u := by
    by_contra h16_ndvd
    have hnot40 : ¬ orderOf u ∣ 40 := fun hd ↦
      hg40_ne (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd))
    have hdiv40 : ∀ n : Fin 81, n.1 ∣ 80 → ¬ 16 ∣ n.1 → n.1 ∣ 40 := by decide
    have hlt : orderOf u < 81 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hord_dvd)
    exact hnot40 (hdiv40 ⟨orderOf u, hlt⟩ hord_dvd h16_ndvd)
  have h5_dvd : 5 ∣ orderOf u := by
    by_contra h5_ndvd
    have hcop : Nat.Coprime 5 (orderOf u) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5_ndvd
    have hd16 : orderOf u ∣ 16 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hord_dvd)
    exact hg16_ne (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd16))
  have hord : orderOf u = 80 :=
    Nat.dvd_antisymm hord_dvd ((by decide : Nat.Coprime 16 5).mul_dvd_of_dvd_of_dvd h16_dvd h5_dvd)
  have hzpowers : Subgroup.zpowers u = ⊤ := by
    classical
    let _ := Fintype.ofFinite (GaloisField 3 4)
    have hcard_units : Nat.card (GaloisField 3 4)ˣ = 80 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        GaloisField.card 3 4 (by decide)]
      decide
    exact (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers u)).mp
      (by rw [Nat.card_zpowers, hord, hcard_units])
  exact ⟨hg_ne, hord, hzpowers⟩

/-- **Example 4.2** (`main.tex`, lines 1133–1136, corrected):
over `GaloisField 3 4` ($\mathbb{F}_{81}$), a root $g$ of $X^4 + 2X^3 + 2$ is a primitive element
of multiplicative order $80$ such that $2g^3 + 2g^2 + 2 \in \mathbb{F}_9^\times$ satisfies
$(2g^3 + 2g^2 + 2)^2 = 1 - (\mathrm{Tr}_2^4(g^{10}))^4$. The polynomial
`permPolyT6 2 (g ^ 10) = (X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 10)) ^ 5 + X`
permutes $\mathbb{F}_{81}$, is P$c$N for $c \in \{0, g^{10}, g^{20}, g^{30}, g^{40}, g^{50},
g^{60}, g^{70}\}$, has $c$-differential uniformity $3$ for all $c \notin \mathbb{F}_9$ (i.e. all
$c \notin \{0, 1, g^{10}, \dots, g^{80}\}$), and satisfies $g^{80} = 1$ with ${}_1\Delta_F = 81$. -/
theorem example_4_2_galoisField_three_four :
    ∃ (g : GaloisField 3 4) (hg : g ≠ 0),
      g ^ 4 + 2 * g ^ 3 + 2 = 0 ∧
      orderOf (Units.mk0 g hg) = 80 ∧
      Subgroup.zpowers (Units.mk0 g hg) = ⊤ ∧
      (2 * g ^ 3 + 2 * g ^ 2 + 2) ∈
        IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 ∧
      (2 * g ^ 3 + 2 * g ^ 2 + 2) ≠ 0 ∧
      (2 * g ^ 3 + 2 * g ^ 2 + 2) ^ 2 = 1 - (relTrace 3 2 (2 * 2) (g ^ 10)) ^ 4 ∧
      permPolyT6 2 (g ^ 10) =
        (X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 10)) ^ 5 + X ∧
      (permPolyT6 2 (g ^ 10)).IsPermutation ∧
      (∀ c ∈ ({0, g ^ 10, g ^ 20, g ^ 30, g ^ 40, g ^ 50, g ^ 60, g ^ 70} :
          Set (GaloisField 3 4)),
        IsPcN (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c) ∧
      (∀ c : GaloisField 3 4,
        c ∉ IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2 →
        cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c = 3) ∧
      (∀ c : GaloisField 3 4,
        c ∉ ({0, 1, g ^ 10, g ^ 20, g ^ 30, g ^ 40, g ^ 50, g ^ 60, g ^ 70, g ^ 80} :
          Set (GaloisField 3 4)) →
        cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c = 3) ∧
      g ^ 80 = 1 ∧
      cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x)
        (g ^ 80) = 81 ∧
      ¬ IsPcN (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) (g ^ 80) := by
  classical
  obtain ⟨g, hg_root⟩ := exists_root_f4_galoisField_three_four
  obtain ⟨hg_ne, hord, hzpowers⟩ := f4_root_primitive hg_root
  obtain ⟨_, _, _, _, _, hg10, _, hg20, _, _, _, hg40, hg80⟩ := f4_root_powers hg_root
  have hcard : Nat.card (GaloisField 3 4) = 3 ^ (2 * 2) := GaloisField.card 3 4 (by decide)
  let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
  let u : (GaloisField 3 4)ˣ := Units.mk0 g hg_ne
  have hg10k_mem : ∀ k : ℕ, g ^ (10 * k) ∈ E := by
    intro k
    rw [mem_frobeniusPow_zmod_iff]
    calc
      (g ^ (10 * k)) ^ (3 ^ 2) = (g ^ 80) ^ k * g ^ (10 * k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ = g ^ (10 * k) := by rw [hg80, one_pow, one_mul]
  let r : GaloisField 3 4 := 2 * g ^ 3 + 2 * g ^ 2 + 2
  have hr_eq : r = g ^ 20 := hg20.symm
  have hr_mem : r ∈ E := by simpa [hr_eq] using hg10k_mem 2
  have hr_ne : r ≠ 0 := by rw [hr_eq]; exact pow_ne_zero 20 hg_ne
  have htr : relTrace 3 2 (2 * 2) (g ^ 10) = 2 * g ^ 10 := by
    rw [relTrace_two_mul 3 (by decide : 1 ≤ 2), show (3 ^ 2 : ℕ) = 9 by decide]
    have hg10_9 : (g ^ 10) ^ 9 = g ^ 10 :=
      (mem_frobeniusPow_zmod_iff (x := g ^ 10)).mp (hg10k_mem 1)
    rw [hg10_9]; ring
  have hr_sq : r ^ 2 = 1 - (relTrace 3 2 (2 * 2) (g ^ 10)) ^ 4 := by
    have htr4 : (relTrace 3 2 (2 * 2) (g ^ 10)) ^ 4 = -1 := by
      rw [htr, mul_pow, show (2 : GaloisField 3 4) ^ 4 = 16 by norm_num,
        show (16 : GaloisField 3 4) = 1 + 5 * 3 by norm_num, charThree_three_eq_zero,
        mul_zero, add_zero, one_mul, ← pow_mul, hg40]
    rw [hr_eq, ← pow_mul, hg40, htr4]
    linear_combination -charThree_three_eq_zero (R := GaloisField 3 4)
  have htr_ne : relTrace 3 2 (2 * 2) (g ^ 10) ≠ 0 := by
    rw [htr]
    exact mul_ne_zero charThree_two_ne_zero (pow_ne_zero 10 hg_ne)
  have hpoly_eq : permPolyT6 2 (g ^ 10) =
      (X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 10)) ^ 5 + X := by
    rw [permPolyT6_def]; norm_num
  have hperm : (permPolyT6 2 (g ^ 10)).IsPermutation :=
    isPermutation_permPolyT6 (by decide : 1 ≤ 2) hcard ⟨r, hr_mem, hr_sq⟩
  have h10k_ne : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → g ^ (10 * k) ≠ 1 := by
    intro k hk1 hk7 heq
    have hdvd : 80 ∣ 10 * k := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa [u] using heq))
    omega
  have hpcn_pow : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      IsPcN (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) (g ^ (10 * k)) :=
    fun k hk1 hk7 ↦ isPcN_permPolyT6_subfield (by decide : 1 ≤ 2) hcard ⟨r, hr_mem, hr_sq⟩
      (hg10k_mem k) (h10k_ne k hk1 hk7)
  have hpcn : ∀ c ∈ ({0, g ^ 10, g ^ 20, g ^ 30, g ^ 40, g ^ 50, g ^ 60, g ^ 70} :
      Set (GaloisField 3 4)),
      IsPcN (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c := by
    intro c hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPcN_permPolyT6_subfield (by decide : 1 ≤ 2) hcard ⟨r, hr_mem, hr_sq⟩
        (zero_mem _) zero_ne_one
    · exact hpcn_pow 1 (by decide) (by decide)
    · exact hpcn_pow 2 (by decide) (by decide)
    · exact hpcn_pow 3 (by decide) (by decide)
    · exact hpcn_pow 4 (by decide) (by decide)
    · exact hpcn_pow 5 (by decide) (by decide)
    · exact hpcn_pow 6 (by decide) (by decide)
    · exact hpcn_pow 7 (by decide) (by decide)
  have hout : ∀ c : GaloisField 3 4, c ∉ E →
      cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c = 3 :=
    fun c hc ↦ cDifferentialUniformity_permPolyT6_outside_subfield_of_even (by decide : 1 ≤ 2)
      ⟨1, rfl⟩ hcard htr_ne ⟨r, hr_mem, hr_sq⟩ hc
  have hE_eq_set : ∀ c : GaloisField 3 4, c ∈ E →
      c ∈ ({0, 1, g ^ 10, g ^ 20, g ^ 30, g ^ 40, g ^ 50, g ^ 60, g ^ 70, g ^ 80} :
        Set (GaloisField 3 4)) := by
    intro c hcE
    let _ := Fintype.ofFinite (GaloisField 3 4)
    let _ := Fintype.ofFinite E
    have hE_card : Fintype.card E = 9 := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_frobeniusPow_charThree hcard
    have hpow_ne : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 8 → g ^ (10 * a) ≠ g ^ (10 * b) := by
      intro a b ha hab hb heq
      have hdvd : 80 ∣ 10 * (b - a) := by
        rw [← hord, orderOf_dvd_iff_pow_eq_one]
        refine Units.ext (mul_right_cancel₀ (pow_ne_zero (10 * a) hg_ne) ?_)
        calc
          (u ^ (10 * (b - a)) : GaloisField 3 4) * g ^ (10 * a)
            = g ^ (10 * (b - a) + 10 * a) := by simp [u, pow_add]
          _ = g ^ (10 * b) := by congr 1; omega
          _ = 1 * g ^ (10 * a) := by rw [one_mul, ← heq]
      omega
    let fE : Fin 9 → E := fun j ↦
      if j = 0 then 0 else ⟨g ^ (10 * j.1), hg10k_mem j.1⟩
    have hfE_inj : Function.Injective fE := by
      intro j k hEq
      have hval := congrArg Subtype.val hEq
      rcases eq_or_ne j 0 with rfl | hj0 <;> rcases eq_or_ne k 0 with rfl | hk0
      · rfl
      · have h0 : (0 : GaloisField 3 4) = g ^ (10 * k.1) := by simpa [fE, hk0] using hval
        exact False.elim (pow_ne_zero _ hg_ne h0.symm)
      · have h0 : g = 0 := by simpa [fE, hj0] using hval
        exact False.elim (hg_ne h0)
      · have hpow_eq : g ^ (10 * j.1) = g ^ (10 * k.1) := by
          simpa [fE, hj0, hk0] using hval
        have hjpos : 1 ≤ j.1 := Fin.pos_of_ne_zero hj0
        have hkpos : 1 ≤ k.1 := Fin.pos_of_ne_zero hk0
        rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · exact False.elim (hpow_ne j.1 k.1 hjpos hlt (by omega) hpow_eq)
        · exact Fin.ext heq
        · exact False.elim (hpow_ne k.1 j.1 hkpos hgt (by omega) hpow_eq.symm)
    have hfE_surj : Function.Surjective fE :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simp [hE_card])) |>.mp hfE_inj
    rcases hfE_surj ⟨c, hcE⟩ with ⟨j, hj⟩
    have hval := congrArg Subtype.val hj
    rcases j with ⟨j, hj9⟩
    interval_cases j <;> simp [fE] at hval <;> simp [← hval]
  have hout_set : ∀ c : GaloisField 3 4,
      c ∉ ({0, 1, g ^ 10, g ^ 20, g ^ 30, g ^ 40, g ^ 50, g ^ 60, g ^ 70, g ^ 80} :
        Set (GaloisField 3 4)) →
      cDifferentialUniformity (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) c = 3 :=
    fun c hc ↦ hout c (fun hcE ↦ hc (hE_eq_set c hcE))
  have hcdu_one : cDifferentialUniformity
      (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) (g ^ 80) = 81 := by
    rw [hg80, cDifferentialUniformity_eq_iff]
    refine ⟨?_, 1, 1, fun _ ↦ one_ne_zero, ?_⟩
    · intro a b _
      calc
        cDDTEntry (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) 1 a b
          = Nat.card {x : GaloisField 3 4 // _} := cDDTEntry_def _ _ _ _
        _ ≤ Nat.card (GaloisField 3 4) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = 81 := by rw [hcard]; decide
    · let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let _ : ExpChar (GaloisField 3 4) 3 := ExpChar.prime Nat.prime_three
      have hderiv_1 : ∀ x : GaloisField 3 4,
          cDerivative (fun z : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval z) 1 1 x = 1 := by
        intro x
        rw [cDerivative_apply, one_mul,
          eval_permPolyT6_eq_relTrace_mul_pow_four (by decide : 1 ≤ 2) hcard (g ^ 10) (x + 1),
          eval_permPolyT6_eq_relTrace_mul_pow_four (by decide : 1 ≤ 2) hcard (g ^ 10) x]
        have hx1 : (x + 1) ^ (3 ^ 2) - (x + 1) = x ^ (3 ^ 2) - x := by
          rw [add_pow_expChar_pow, one_pow]; ring
        rw [hx1]; ring
      rw [cDDTEntry_def]
      calc
        Nat.card {x : GaloisField 3 4 //
            cDerivative (fun z ↦ (permPolyT6 2 (g ^ 10)).eval z) 1 1 x = 1}
          = Nat.card (GaloisField 3 4) := Nat.card_congr
            { toFun := Subtype.val
              invFun := fun x ↦ ⟨x, hderiv_1 x⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        _ = 81 := by rw [hcard]; decide
  have hnot_pcn_one :
      ¬ IsPcN (fun x : GaloisField 3 4 ↦ (permPolyT6 2 (g ^ 10)).eval x) (g ^ 80) := by
    rw [isPcN_iff, hcdu_one]; decide
  exact ⟨g, hg_ne, hg_root, hord, hzpowers, hr_mem, hr_ne, hr_sq, hpoly_eq, hperm, hpcn, hout,
    hout_set, hg80, hcdu_one, hnot_pcn_one⟩

private lemma add_cube_charThree {K : Type*} [CommRing K] [CharP K 3] (a b : K) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * charThree_three_eq_zero (R := K)

private lemma eval_typo_poly {K : Type*} [CommRing K] (c₁ c₂ x : K) :
    ((X ^ 9 - X + C c₁) ^ 13 + (X ^ 9 - X + C c₂) ^ 5 + X).eval x =
      (x ^ 9 - x + c₁) ^ 13 + (x ^ 9 - x + c₂) ^ 5 + x := by
  simp

private lemma frob_poly_charThree {K : Type*} [CommRing K] [CharP K 3] {g : K}
    (hg6 : g ^ 6 = g ^ 3 + g ^ 2 + g + 1) (hg9 : g ^ 9 = g ^ 3 + g ^ 2 + 2 * g)
    {a b c d : K} (ha : a ^ 3 = a) (hb : b ^ 3 = b) (hc : c ^ 3 = c) (hd : d ^ 3 = d) :
    (a * g ^ 3 + b * g ^ 2 + c * g + d) ^ 3 =
      (a + b + c) * g ^ 3 + (a + b) * g ^ 2 + (2 * a + b) * g + (b + d) := by
  have h1 : (a * g ^ 3 + b * g ^ 2 + c * g + d) ^ 3 =
      a * g ^ 9 + b * g ^ 6 + c * g ^ 3 + d := by
    rw [add_cube_charThree, add_cube_charThree, add_cube_charThree,
      mul_pow, mul_pow, mul_pow, ha, hb, hc, hd, ← pow_mul, ← pow_mul]
  rw [h1, hg9, hg6]
  ring

private lemma typo_eval_pt1 {K : Type*} [CommRing K] [CharP K 3] {g : K}
    (hg4 : g ^ 4 = g ^ 3 + 1) (hg5 : g ^ 5 = g ^ 3 + g + 1)
    (hg6 : g ^ 6 = g ^ 3 + g ^ 2 + g + 1) (hg9 : g ^ 9 = g ^ 3 + g ^ 2 + 2 * g)
    (hg10 : g ^ 10 = 2 * g ^ 3 + 2 * g ^ 2 + 1)
    (hg33 : g ^ 33 = 2 * g ^ 3 + g ^ 2 + 2 * g + 2) :
    ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).eval
      (2 * g + 2 * g ^ 2) = 1 + g ^ 3 := by
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  have h03 : (0 : K) ^ 3 = 0 := zero_pow (by decide)
  have h13 : (1 : K) ^ 3 = 1 := one_pow 3
  have h23 : (2 : K) ^ 3 = 2 := by linear_combination 2 * h3
  have hx₁3 : (2 * g + 2 * g ^ 2) ^ 3 = g ^ 3 + 2 * g ^ 2 + 2 * g + 2 := by
    rw [show (2 * g + 2 * g ^ 2 : K) = 0 * g ^ 3 + 2 * g ^ 2 + 2 * g + 0 by ring,
      frob_poly_charThree hg6 hg9 h03 h23 h23 h03]
    linear_combination g ^ 3 * h3
  have hx₁9 : (2 * g + 2 * g ^ 2) ^ 9 = 2 * g ^ 3 + g + 1 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hx₁3,
      show (g ^ 3 + 2 * g ^ 2 + 2 * g + 2 : K) = 1 * g ^ 3 + 2 * g ^ 2 + 2 * g + 2 by ring,
      frob_poly_charThree hg6 hg9 h13 h23 h23 h23]
    linear_combination (g ^ 3 + g ^ 2 + g + 1) * h3
  have hy₁ : (2 * g + 2 * g ^ 2) ^ 9 - (2 * g + 2 * g ^ 2) + g ^ 10 = g ^ 3 + 2 * g + 2 := by
    rw [hx₁9, hg10]
    linear_combination (g ^ 3 - g) * h3
  have hy₁9 : (g ^ 3 + 2 * g + 2) ^ 9 = g ^ 2 + g := by
    have hy₁3 : (g ^ 3 + 2 * g + 2) ^ 3 = g ^ 2 + 2 * g + 2 := by
      rw [show (g ^ 3 + 2 * g + 2 : K) = 1 * g ^ 3 + 0 * g ^ 2 + 2 * g + 2 by ring,
        frob_poly_charThree hg6 hg9 h13 h03 h23 h23]
      linear_combination g ^ 3 * h3
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hy₁3,
      show (g ^ 2 + 2 * g + 2 : K) = 0 * g ^ 3 + 1 * g ^ 2 + 2 * g + 2 by ring,
      frob_poly_charThree hg6 hg9 h03 h13 h23 h23]
    linear_combination (g ^ 3 + 1) * h3
  have hy₁4 : (g ^ 3 + 2 * g + 2) ^ 4 = g ^ 3 + 1 := by
    have hy₁2 : (g ^ 3 + 2 * g + 2) ^ 2 = 2 * g ^ 2 := by
      calc
        (g ^ 3 + 2 * g + 2) ^ 2
          = g ^ 6 + 4 * g ^ 4 + 4 * g ^ 3 + 4 * g ^ 2 + 8 * g + 4 := by ring
        _ = (g ^ 3 + g ^ 2 + g + 1) + 4 * (g ^ 3 + 1) + 4 * g ^ 3 +
              4 * g ^ 2 + 8 * g + 4 := by rw [hg6, hg4]
        _ = 2 * g ^ 2 := by linear_combination (3 * g ^ 3 + g ^ 2 + 3 * g + 3) * h3
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hy₁2]
    calc
      (2 * g ^ 2) ^ 2 = 4 * g ^ 4 := by ring
      _ = 4 * (g ^ 3 + 1) := by rw [hg4]
      _ = g ^ 3 + 1 := by linear_combination (g ^ 3 + 1) * h3
  have hy₁13 : (g ^ 3 + 2 * g + 2) ^ 13 = 2 * g ^ 3 + g ^ 2 + 2 * g + 2 := by
    rw [show (13 : ℕ) = 9 + 4 by rfl, pow_add, hy₁9, hy₁4]
    calc
      (g ^ 2 + g) * (g ^ 3 + 1) = g ^ 5 + g ^ 4 + g ^ 2 + g := by ring
      _ = 2 * g ^ 3 + g ^ 2 + 2 * g + 2 := by rw [hg5, hg4]; ring
  have hz₁ :
      (2 * g + 2 * g ^ 2) ^ 9 - (2 * g + 2 * g ^ 2) + g ^ 33 = g ^ 3 + 2 * g ^ 2 + g := by
    rw [hx₁9, hg33]
    linear_combination (g ^ 3 - g ^ 2 + 1) * h3
  have hz₁3 : (g ^ 3 + 2 * g ^ 2 + g) ^ 3 = g ^ 3 + g + 2 := by
    rw [show (g ^ 3 + 2 * g ^ 2 + g : K) = 1 * g ^ 3 + 2 * g ^ 2 + 1 * g + 0 by ring,
      frob_poly_charThree hg6 hg9 h13 h23 h13 h03]
    linear_combination (g ^ 3 + g ^ 2 + g) * h3
  have hz₁2 : (g ^ 3 + 2 * g ^ 2 + g) ^ 2 = 2 * g ^ 2 + 2 * g + 2 := by
    calc
      (g ^ 3 + 2 * g ^ 2 + g) ^ 2
        = g ^ 6 + 4 * g ^ 5 + 6 * g ^ 4 + 4 * g ^ 3 + g ^ 2 := by ring
      _ = (g ^ 3 + g ^ 2 + g + 1) + 4 * (g ^ 3 + g + 1) + 6 * (g ^ 3 + 1) +
            4 * g ^ 3 + g ^ 2 := by rw [hg6, hg5, hg4]
      _ = 2 * g ^ 2 + 2 * g + 2 := by linear_combination (5 * g ^ 3 + g + 3) * h3
  have hz₁5 : (g ^ 3 + 2 * g ^ 2 + g) ^ 5 = 2 * g ^ 3 + 2 * g + 2 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hz₁3, hz₁2]
    calc
      (g ^ 3 + g + 2) * (2 * g ^ 2 + 2 * g + 2)
        = 2 * g ^ 5 + 2 * g ^ 4 + 4 * g ^ 3 + 6 * g ^ 2 + 6 * g + 4 := by ring
      _ = 2 * (g ^ 3 + g + 1) + 2 * (g ^ 3 + 1) + 4 * g ^ 3 +
            6 * g ^ 2 + 6 * g + 4 := by rw [hg5, hg4]
      _ = 2 * g ^ 3 + 2 * g + 2 := by
        linear_combination (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 2) * h3
  rw [eval_typo_poly, hy₁, hz₁, hy₁13, hz₁5]
  linear_combination (g ^ 3 + g ^ 2 + 2 * g + 1) * h3

private lemma typo_eval_pt2 {K : Type*} [CommRing K] [CharP K 3] {g : K}
    (hg4 : g ^ 4 = g ^ 3 + 1) (hg5 : g ^ 5 = g ^ 3 + g + 1)
    (hg6 : g ^ 6 = g ^ 3 + g ^ 2 + g + 1) (hg9 : g ^ 9 = g ^ 3 + g ^ 2 + 2 * g)
    (hg10 : g ^ 10 = 2 * g ^ 3 + 2 * g ^ 2 + 1)
    (hg33 : g ^ 33 = 2 * g ^ 3 + g ^ 2 + 2 * g + 2)
    (hg39 : g ^ 39 = 2 * g ^ 3 + g ^ 2) :
    ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).eval
      (1 + 2 * g ^ 3) = 1 + g ^ 3 := by
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  have h03 : (0 : K) ^ 3 = 0 := zero_pow (by decide)
  have h13 : (1 : K) ^ 3 = 1 := one_pow 3
  have h23 : (2 : K) ^ 3 = 2 := by linear_combination 2 * h3
  have hx₂3 : (1 + 2 * g ^ 3) ^ 3 = 2 * g ^ 3 + 2 * g ^ 2 + g + 1 := by
    rw [show (1 + 2 * g ^ 3 : K) = 2 * g ^ 3 + 0 * g ^ 2 + 0 * g + 1 by ring,
      frob_poly_charThree hg6 hg9 h23 h03 h03 h13]
    linear_combination g * h3
  have hx₂9 : (1 + 2 * g ^ 3) ^ 9 = 2 * g ^ 3 + g ^ 2 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hx₂3,
      show (2 * g ^ 3 + 2 * g ^ 2 + g + 1 : K) = 2 * g ^ 3 + 2 * g ^ 2 + 1 * g + 1 by ring,
      frob_poly_charThree hg6 hg9 h23 h23 h13 h13]
    linear_combination (g ^ 3 + g ^ 2 + 2 * g + 1) * h3
  have hy₂ : (1 + 2 * g ^ 3) ^ 9 - (1 + 2 * g ^ 3) + g ^ 10 = 2 * g ^ 3 := by
    rw [hx₂9, hg10]
    linear_combination g ^ 2 * h3
  have hy₂13 : (2 * g ^ 3) ^ 13 = g ^ 3 + 2 * g ^ 2 := by
    rw [mul_pow, ← pow_mul, hg39,
      show (2 : K) ^ 13 = 2 by linear_combination 2730 * h3]
    linear_combination g ^ 3 * h3
  have hz₂ :
      (1 + 2 * g ^ 3) ^ 9 - (1 + 2 * g ^ 3) + g ^ 33 = 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 := by
    rw [hx₂9, hg33]; ring
  have hz₂3 : (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) ^ 3 = g ^ 2 := by
    rw [frob_poly_charThree hg6 hg9 h23 h23 h23 h13]
    linear_combination (2 * g ^ 3 + g ^ 2 + 2 * g + 1) * h3
  have hz₂2 : (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) ^ 2 = g + 1 := by
    calc
      (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) ^ 2
        = 4 * g ^ 6 + 8 * g ^ 5 + 12 * g ^ 4 + 12 * g ^ 3 + 8 * g ^ 2 + 4 * g + 1 := by ring
      _ = 4 * (g ^ 3 + g ^ 2 + g + 1) + 8 * (g ^ 3 + g + 1) + 12 * (g ^ 3 + 1) +
            12 * g ^ 3 + 8 * g ^ 2 + 4 * g + 1 := by rw [hg6, hg5, hg4]
      _ = g + 1 := by linear_combination (12 * g ^ 3 + 4 * g ^ 2 + 5 * g + 8) * h3
  have hz₂5 : (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) ^ 5 = g ^ 3 + g ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hz₂3, hz₂2]
    ring
  rw [eval_typo_poly, hy₂, hz₂, hy₂13, hz₂5]
  linear_combination (g ^ 3 + g ^ 2) * h3

/-- **Literal typo in Example 4.2** (`main.tex`, line 1134):
the printed polynomial $F_{\mathrm{typo}}(X) = (X^9 - X + g^{10})^{13} + (X^9 - X + g^{33})^5 + X$
over $\mathbb{F}_{81}$ (where $g^4 + 2g^3 + 2 = 0$) maps the distinct elements $2g + 2g^2$ and
$1 + 2g^3$ to $1 + g^3$ and hence is not a permutation polynomial. -/
theorem example_4_2_typo_not_isPermutation_galoisField_three_four :
    (∃ (g : GaloisField 3 4) (hg : g ≠ 0),
      g ^ 4 + 2 * g ^ 3 + 2 = 0 ∧ orderOf (Units.mk0 g hg) = 80) ∧
    ∀ g : GaloisField 3 4, g ^ 4 + 2 * g ^ 3 + 2 = 0 →
      2 * g + 2 * g ^ 2 ≠ 1 + 2 * g ^ 3 ∧
      ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).eval
          (2 * g + 2 * g ^ 2) =
        ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).eval
          (1 + 2 * g ^ 3) ∧
      ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).eval
          (2 * g + 2 * g ^ 2) = 1 + g ^ 3 ∧
      ¬ ((X ^ 9 - X + C (g ^ 10)) ^ 13 + (X ^ 9 - X + C (g ^ 33)) ^ 5 + X).IsPermutation := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg_root⟩ := exists_root_f4_galoisField_three_four
    obtain ⟨hg_ne, hord, -⟩ := f4_root_primitive hg_root
    exact ⟨g, hg_ne, hg_root, hord⟩
  · intro g hg_root
    have h3 : (3 : GaloisField 3 4) = 0 := charThree_three_eq_zero
    obtain ⟨_, hg4, hg5, hg6, hg9, hg10, _, _, _, hg33, hg39, _, _⟩ := f4_root_powers hg_root
    have hne : 2 * g + 2 * g ^ 2 ≠ 1 + 2 * g ^ 3 := by
      intro heq
      have hq0 : (C (2 : ZMod 3) * X ^ 3 + X ^ 2 + X + 1 : (ZMod 3)[X]) ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) h0
        norm_num at hev
      have hq_deg : (C (2 : ZMod 3) * X ^ 3 + X ^ 2 + X + 1 : (ZMod 3)[X]).natDegree < 4 := by
        compute_degree!
      refine aeval_ne_zero_of_natDegree_lt_four hg_root hq0 hq_deg ?_
      have hpoly : 2 * g ^ 3 + g ^ 2 + g + 1 = 0 := by
        linear_combination (g ^ 2 + g) * h3 - heq
      simpa [map_add, map_mul, map_pow, map_ofNat] using hpoly
    have h_ev1 := typo_eval_pt1 hg4 hg5 hg6 hg9 hg10 hg33
    have h_ev2 := typo_eval_pt2 hg4 hg5 hg6 hg9 hg10 hg33 hg39
    refine ⟨hne, h_ev1.trans h_ev2.symm, h_ev1, fun hperm ↦ ?_⟩
    exact hne (hperm.1 (h_ev1.trans h_ev2.symm))

end CharThreeCounterexamples

end Papers.arxiv_2310_20205
