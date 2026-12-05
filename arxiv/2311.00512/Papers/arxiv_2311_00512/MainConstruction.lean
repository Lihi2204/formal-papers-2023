module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00512.SingerCyclotomy

import PaperLib.Combinatorics.Additive.Bohr
import PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Main Construction of Odd-Prime Denniston Partial Difference Sets

This module formalizes Section 5 (`main.tex:308-413`) and the Denniston Negative Latin Square
remark of Section 1 (`main.tex:65, 72, 74`) of Davis, Huczynska, Johnson, and Polhill
(`arXiv:2311.00512v1`), proved entirely under standard Lean axioms:

1. **Denniston set `dennistonSet` (`main.tex:310`)**:
   definition as the union of cyclotomic products
   `(ω^i ⟨ω^e⟩) × (C_i^{e, 2m} ∪ {0})`, identification with `Finset.oddDennistonFinset`
   (`dennistonSet_eq_oddDennistonFinset`), cardinality, zero-avoidance, and negation closure.
2. **Main theorem `mainresultsmallcase` (`\label{mainresultsmallcase}`, `main.tex:315-406`)**:
   faithful three-case character-sum proof (`charSum_prod_dennistonSet_case1`, `_case2`, `_case3`,
   `charSum_dennistonSet_mem`) and Ma's characterization (`mainresultsmallcase`,
   `mainresultsmallcase_isTypeIIPDS`).
3. **Dual PDS theorems (`main.tex:298-301, 410-413`)**:
   `dualDennistonNeg_isTypeIIPDS` and `finalTheorem_dualPDSNeg_in_prod` (the `r = m - 1`
   Denniston dual PDS in `F × E` via `Finset.dualPDSNeg` and `prodFieldTraceAddCharEquiv`),
   alongside the true parameters `dualDennistonPos_isTypeIIPDS` and size discrepancy
   `card_dualDennistonPos_ne_denniston_r_sub_one` of the positive branch `Finset.dualPDSPos`.
4. **Existence in elementary abelian groups and NLS classification (`main.tex:65, 72, 74`)**:
   `IsDennistonParams`, `exists_dennistonPDS_in_module` (`r ∈ {1, m - 1}` in any `(ZMod p)`-vector
   space of order `p^(3m)`), `not_isNegativeLatinSquareParams_of_denniston_odd`,
   `isNegativeLatinSquareParams_of_denniston_even_half`, and
   `eq_half_of_isNegativeLatinSquareParams_denniston`.
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. The Construction `dennistonSet` (`main.tex:310`) -/

section DennistonSetDef

/-- The paper's odd-prime Denniston partial difference set
`𝒟 = ⋃_{i=0}^{e-1} (ω^i ⟨ω^e⟩) × (C_i^{e, 2m} ∪ {0})` in `F × E`, where
`ω = Algebra.norm F α` and `e = (|F| - 1) / (p - 1)` (`main.tex:310`). -/
noncomputable def dennistonSet (p : ℕ) (F E : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (α : E) : Finset (F × E) :=
  let e := (Fintype.card F - 1) / (p - 1)
  (Finset.range e).biUnion fun i ↦
    cyclotomicClass (Algebra.norm F α) e i ×ˢ insert (0 : E) (cyclotomicClass α e i)

lemma dennistonSet_def (p : ℕ) (F E : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (α : E) :
    dennistonSet p F E α =
      (Finset.range ((Fintype.card F - 1) / (p - 1))).biUnion fun i ↦
        cyclotomicClass (Algebra.norm F α) ((Fintype.card F - 1) / (p - 1)) i ×ˢ
          insert (0 : E) (cyclotomicClass α ((Fintype.card F - 1) / (p - 1)) i) := by
  rfl

@[simp]
lemma mem_dennistonSet_iff {p : ℕ} {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {α : E} {q : F × E} :
    q ∈ dennistonSet p F E α ↔
      ∃ i < (Fintype.card F - 1) / (p - 1),
        q.1 ∈ cyclotomicClass (Algebra.norm F α) ((Fintype.card F - 1) / (p - 1)) i ∧
          (q.2 = 0 ∨ q.2 ∈ cyclotomicClass α ((Fintype.card F - 1) / (p - 1)) i) := by
  simp [dennistonSet_def, Finset.mem_biUnion, Finset.mem_product, Finset.mem_insert]

/-- `dennistonSet p F E α` coincides with `Finset.oddDennistonFinset p F E`. -/
theorem dennistonSet_eq_oddDennistonFinset (p : ℕ) [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    dennistonSet p F E α = Finset.oddDennistonFinset p F E := by
  ext q
  rw [mem_dennistonSet_iff,
    Finset.mem_oddDennistonFinset_iff_cyclotomic p hE (fun y hy ↦ hα.exists_pow_eq hy)]
  simp only [mem_cyclotomicClass_iff]

/-- `(0, 0) ∉ dennistonSet p F E α` whenever `α ≠ 0` (`main.tex:310`). -/
theorem zero_notMem_dennistonSet (p : ℕ) {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : α ≠ 0) :
    (0 : F × E) ∉ dennistonSet p F E α := by
  rw [mem_dennistonSet_iff]
  rintro ⟨i, _, h0, _⟩
  have hω0 : Algebra.norm F α ≠ 0 := (Finset.norm_eq_zero_iff hE α).not.mpr hα
  exact zero_notMem_cyclotomicClass hω0 _ i h0

/-- `dennistonSet p F E α` is negation-closed (`-𝒟 = 𝒟`). -/
theorem isNegClosed_dennistonSet (p : ℕ) [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    (dennistonSet p F E α).IsNegClosed := by
  rw [dennistonSet_eq_oddDennistonFinset p hE hα]
  exact Finset.isNegClosed_oddDennistonFinset p hE

private lemma pairwiseDisjoint_dennistonBlocks {p : ℕ} [hp : Fact p.Prime] {F E : Type*}
    [Field F] [Fintype F] [CharP F p] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    let e := (Fintype.card F - 1) / (p - 1)
    (Finset.range e : Set ℕ).PairwiseDisjoint fun i ↦
      cyclotomicClass (Algebra.norm F α) e i ×ˢ insert (0 : E) (cyclotomicClass α e i) := by
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have hdvd_F : (Fintype.card F - 1) / (p - 1) ∣ Fintype.card F - 1 :=
    ⟨p - 1, by rw [hF, mul_comm, Nat.mul_div_cancel' hdvd_pm]⟩
  dsimp only
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ hxi hxj
  rw [Finset.mem_product] at hxi hxj
  have hdisj := pairwiseDisjoint_cyclotomicClass hω hdvd_F hi hj hij
  exact Finset.disjoint_left.mp hdisj hxi.1 hxj.1

/-- Cardinality `#(dennistonSet p F E α) = (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1)`
(`main.tex:317`). -/
theorem card_dennistonSet {p m : ℕ} [hp : Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    #(dennistonSet p F E α) = (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) := by
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exfalso
      have h1 : Fintype.card F = 1 := by simpa using hF
      exact Fintype.one_lt_card.ne h1.symm
    · exact hpos
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  set e := (Fintype.card F - 1) / (p - 1)
  have he_def : e = (p ^ m - 1) / (p - 1) := by dsimp only [e]; rw [hF]
  have he_pos : 0 < e := by rw [he_def]; exact primeSubfieldIndex_pos hm_pos
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : e * (p - 1) = p ^ m - 1 := by
    rw [he_def, mul_comm]; exact Nat.mul_div_cancel' hdvd_pm
  have hq : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
  have he_Z : (e : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ m - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) he_mul
    rwa [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_sub hq, Nat.cast_one] at this
  have hcard_mulZ : ((p : ℤ) ^ m) ^ 2 - 1 = (e : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) ^ m + 1)) := by
    calc
      ((p : ℤ) ^ m) ^ 2 - 1 = ((p : ℤ) ^ m - 1) * ((p : ℤ) ^ m + 1) := by ring
      _ = ((e : ℤ) * ((p : ℤ) - 1)) * ((p : ℤ) ^ m + 1) := by rw [he_Z]
      _ = (e : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) ^ m + 1)) := by ring
  have hdvd_E : e ∣ Fintype.card E - 1 := by
    refine ⟨(p - 1) * (p ^ m + 1), ?_⟩
    rw [hE, hF]
    have hq2 : 1 ≤ (p ^ m) ^ 2 := one_le_pow₀ hq
    zify [hq, hq2, hp.out.one_lt.le]
    exact hcard_mulZ
  have hcard_E : (Fintype.card E - 1) / e = (p - 1) * (p ^ m + 1) := by
    apply Nat.div_eq_of_eq_mul_left he_pos
    rw [hE, hF]
    have hq2 : 1 ≤ (p ^ m) ^ 2 := one_le_pow₀ hq
    zify [hq, hq2, hp.out.one_lt.le]
    rw [hcard_mulZ]; ring
  rw [dennistonSet_def, Finset.card_biUnion (pairwiseDisjoint_dennistonBlocks hE hα)]
  have hcongr :
      ∑ i ∈ Finset.range e,
        #(cyclotomicClass (Algebra.norm F α) e i ×ˢ insert (0 : E) (cyclotomicClass α e i)) =
        ∑ _i ∈ Finset.range e, (p - 1) * ((p - 1) * (p ^ m + 1) + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_product, card_cyclotomicClass_prime_sub p hω hF he_def i,
      Finset.card_insert_of_notMem (zero_notMem_cyclotomicClass hα.ne_zero e i),
      card_cyclotomicClass hα hdvd_E he_pos i, hcard_E]
  rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc, he_mul]

/-- Alternative parameter form `#(dennistonSet p F E α) = (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1)`
(`main.tex:296`). -/
theorem card_dennistonSet_alt {p m : ℕ} [hp : Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    #(dennistonSet p F E α) = (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1) := by
  rw [card_dennistonSet hF hE hα, mul_comm]
  congr 1
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpm_le : p ^ m ≤ p ^ (m + 1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hp.out.pos
  zify [hp1, hpm_le]
  rw [pow_succ']
  ring

end DennistonSetDef

/-! ### 2. Faithful Cases 1–3 Proof and Theorem `mainresultsmallcase` (`main.tex:315-406`) -/

section MainTheoremProof

/-- Block character-sum decomposition of `dennistonSet p F E α` (`main.tex:327, 336, 391`). -/
theorem charSum_prod_dennistonSet (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α)
    (χ : AddChar F ℂ) (ψ : AddChar E ℂ) :
    (prodAddCharEquiv F E (χ, ψ)).charSum (dennistonSet p F E α) =
      ∑ i ∈ Finset.range ((Fintype.card F - 1) / (p - 1)),
        χ.charSum (cyclotomicClass (Algebra.norm F α) ((Fintype.card F - 1) / (p - 1)) i) *
          (1 + ψ.charSum (cyclotomicClass α ((Fintype.card F - 1) / (p - 1)) i)) := by
  set e := (Fintype.card F - 1) / (p - 1)
  rw [dennistonSet_def, AddChar.charSum_def,
    Finset.sum_biUnion (pairwiseDisjoint_dennistonBlocks hE hα)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (prodAddCharEquiv F E (χ, ψ)).charSum
      (cyclotomicClass (Algebra.norm F α) e i ×ˢ insert (0 : E) (cyclotomicClass α e i)) = _
  rw [prodAddCharEquiv_charSum_product]
  congr 1
  rw [AddChar.charSum_def,
    Finset.sum_insert (zero_notMem_cyclotomicClass hα.ne_zero e i),
    ψ.map_zero_eq_one, ← AddChar.charSum_def]

private lemma index_dvd_card_E {p m : ℕ} [hp : Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Fintype E] (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    let e := (Fintype.card F - 1) / (p - 1)
    e = (p ^ m - 1) / (p - 1) ∧ (p - 1) * e = p ^ m - 1 ∧ e ∣ Fintype.card E - 1 ∧
      (Fintype.card E - 1) / e = (p - 1) * (p ^ m + 1) := by
  have he_def : (Fintype.card F - 1) / (p - 1) = (p ^ m - 1) / (p - 1) := by rw [hF]
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul' : (p - 1) * ((p ^ m - 1) / (p - 1)) = p ^ m - 1 := Nat.mul_div_cancel' hdvd_pm
  have he_mul : (p - 1) * ((Fintype.card F - 1) / (p - 1)) = p ^ m - 1 := by
    rw [he_def]; exact he_mul'
  have hmulE : Fintype.card E - 1 =
      ((p - 1) * (p ^ m + 1)) * ((Fintype.card F - 1) / (p - 1)) := by
    have hq : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    have hq2 : 1 ≤ (p ^ m) ^ 2 := one_le_pow₀ hq
    have he_Z : ((p : ℤ) - 1) * ((p ^ m - 1) / (p - 1) : ℕ) = (p : ℤ) ^ m - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) he_mul'
      rwa [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_sub hq, Nat.cast_one] at this
    apply Int.natCast_inj.mp
    rw [hE, hF, Nat.cast_sub hq2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    calc
      ((p : ℤ) ^ m) ^ 2 - 1 = ((p : ℤ) ^ m - 1) * ((p : ℤ) ^ m + 1) := by ring
      _ = (((p : ℤ) - 1) * ((p ^ m - 1) / (p - 1) : ℕ)) * ((p : ℤ) ^ m + 1) := by rw [he_Z]
      _ = (((p : ℤ) - 1) * ((p : ℤ) ^ m + 1)) * ((p ^ m - 1) / (p - 1) : ℕ) := by ring
  have hpos : 0 < (Fintype.card F - 1) / (p - 1) := by
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exfalso; exact Fintype.one_lt_card.ne (by simpa using hF : Fintype.card F = 1).symm
      · exact hpos
    rw [he_def]
    have hlt : 1 < p ^ m := one_lt_pow₀ hp.out.one_lt (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd_pm)
      (Nat.sub_pos_of_lt hp.out.one_lt)
  refine ⟨he_def, he_mul, ⟨(p - 1) * (p ^ m + 1), by rw [hmulE, mul_comm]⟩,
    Nat.div_eq_of_eq_mul_left hpos hmulE⟩

/-- **Case 1 (`main.tex:325-331`)**: when `χ = 0` and `ψ ≠ 0`,
`(χ × ψ)(𝒟) = p ^ m - p`. -/
theorem charSum_prod_dennistonSet_case1 {p m : ℕ} [hp : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    (prodAddCharEquiv F E (0, ψ)).charSum (dennistonSet p F E α) = (p : ℂ) ^ m - p := by
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  set e := (Fintype.card F - 1) / (p - 1)
  have he_pos : 0 < e := primeSubfieldIndex_pos_of_charP p (F := F)
  obtain ⟨he_def, he_mul, hdvd_E, _⟩ := index_dvd_card_E (p := p) hF hE
  rw [charSum_prod_dennistonSet p hE hα]
  have hterm :
      ∑ i ∈ Finset.range e,
        (0 : AddChar F ℂ).charSum (cyclotomicClass (Algebra.norm F α) e i) *
          (1 + ψ.charSum (cyclotomicClass α e i)) =
        ((p : ℂ) - 1) * ((∑ i ∈ Finset.range e, ψ.charSum (cyclotomicClass α e i)) + e) := by
    have hcongr :
        ∑ i ∈ Finset.range e,
          (0 : AddChar F ℂ).charSum (cyclotomicClass (Algebra.norm F α) e i) *
            (1 + ψ.charSum (cyclotomicClass α e i)) =
          ∑ i ∈ Finset.range e, ((p : ℂ) - 1) * (1 + ψ.charSum (cyclotomicClass α e i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_addChar_cyclotomicClass_principal p hω hF he_def i rfl]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, add_comm (e : ℂ)]
  have hsum_E : ∑ i ∈ Finset.range e, ψ.charSum (cyclotomicClass α e i) = -1 := by
    have hunion := biUnion_cyclotomicClass_eq_erase_zero hα hdvd_E he_pos
    have hdisj := pairwiseDisjoint_cyclotomicClass hα hdvd_E
    simp only [AddChar.charSum_def]
    rw [← Finset.sum_biUnion hdisj, hunion, ← AddChar.charSum_def]
    exact sum_addChar_erase_zero_eq_neg_one hψ
  rw [hterm, hsum_E]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
  have he_C : ((p : ℂ) - 1) * (e : ℂ) = (p : ℂ) ^ m - 1 := by
    have := congrArg (Nat.cast (R := ℂ)) he_mul
    push_cast [hp1, hpm1] at this
    exact this
  calc
    ((p : ℂ) - 1) * (-1 + (e : ℂ))
        = -((p : ℂ) - 1) + ((p : ℂ) - 1) * (e : ℂ) := by ring
    _ = -((p : ℂ) - 1) + ((p : ℂ) ^ m - 1) := by rw [he_C]
    _ = (p : ℂ) ^ m - p := by ring

/-- **Case 2 (`main.tex:333-338`)**: when `χ ≠ 0` and `ψ = 0`,
`(χ × ψ)(𝒟) = -((p - 1) * (p ^ m + 1) + 1)`. -/
theorem charSum_prod_dennistonSet_case2 {p m : ℕ} [hp : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) {χ : AddChar F ℂ} (hχ : χ ≠ 0) :
    (prodAddCharEquiv F E (χ, 0)).charSum (dennistonSet p F E α) =
      -(((p : ℂ) - 1) * ((p : ℂ) ^ m + 1) + 1) := by
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  set e := (Fintype.card F - 1) / (p - 1)
  have he_pos : 0 < e := primeSubfieldIndex_pos_of_charP p (F := F)
  obtain ⟨_he_def, he_mul, hdvd_E, hcard_E⟩ := index_dvd_card_E (p := p) hF hE
  have hdvd_F : e ∣ Fintype.card F - 1 := by
    refine ⟨p - 1, ?_⟩
    rw [hF, ← he_mul, mul_comm]
  rw [charSum_prod_dennistonSet p hE hα]
  have hcongr :
      ∑ i ∈ Finset.range e,
        χ.charSum (cyclotomicClass (Algebra.norm F α) e i) *
          (1 + (0 : AddChar E ℂ).charSum (cyclotomicClass α e i)) =
        ∑ i ∈ Finset.range e,
          χ.charSum (cyclotomicClass (Algebra.norm F α) e i) *
            (1 + ((p : ℂ) - 1) * ((p : ℂ) ^ m + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [AddChar.zero_charSum, card_cyclotomicClass hα hdvd_E he_pos i, hcard_E]
    push_cast [hp.out.one_lt.le]
    rfl
  rw [hcongr, ← Finset.sum_mul]
  have hsum_F : ∑ i ∈ Finset.range e, χ.charSum (cyclotomicClass (Algebra.norm F α) e i) = -1 := by
    have hunion := biUnion_cyclotomicClass_eq_erase_zero hω hdvd_F he_pos
    have hdisj := pairwiseDisjoint_cyclotomicClass hω hdvd_F
    simp only [AddChar.charSum_def]
    rw [← Finset.sum_biUnion hdisj, hunion, ← AddChar.charSum_def]
    exact sum_addChar_erase_zero_eq_neg_one hχ
  rw [hsum_F]
  ring

/-- **Case 3 (`main.tex:340-404`)**: when `χ ≠ 0` and `ψ ≠ 0`, `(χ × ψ)(𝒟)` equals either
`p ^ m - p` or `-((p - 1) * (p ^ m + 1) + 1)`. -/
theorem charSum_prod_dennistonSet_case3 {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hp : Odd p) (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α)
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    (prodAddCharEquiv F E (χ, ψ)).charSum (dennistonSet p F E α) = (p : ℂ) ^ m - p ∨
      (prodAddCharEquiv F E (χ, ψ)).charSum (dennistonSet p F E α) =
        -(((p : ℂ) - 1) * ((p : ℂ) ^ m + 1) + 1) := by
  classical
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  obtain ⟨k, _, rfl⟩ := exists_pow_eq_of_ne_zero_addChar p hω hχ
  set e := (Fintype.card F - 1) / (p - 1)
  have he_pos : 0 < e := primeSubfieldIndex_pos_of_charP p (F := F)
  have : NeZero e := ⟨he_pos.ne'⟩
  obtain ⟨he_def, he_mul, hdvd_E, _⟩ := index_dvd_card_E (p := p) hF hE
  let P : ℕ → Prop := fun j ↦ Algebra.trace (ZMod p) F (Algebra.norm F α ^ (k + j)) = 0
  let K : Finset ℕ := (Finset.range e).filter P
  let K' : Finset ℕ := (Finset.range e).filter fun j ↦ ¬ P j
  rw [charSum_prod_dennistonSet p hE hα]
  have hcongr_main :
      ∑ j ∈ Finset.range e,
        (fieldTraceAddChar p F (Algebra.norm F α ^ k)).charSum
            (cyclotomicClass (Algebra.norm F α) e j) *
          (1 + ψ.charSum (cyclotomicClass α e j)) =
        ∑ j ∈ Finset.range e,
          (if P j then (p : ℂ) - 1 else -1) * (1 + ψ.charSum (cyclotomicClass α e j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fieldTraceAddChar_cyclotomicClass p hω rfl k j]
  rw [hcongr_main, ← Finset.sum_filter_add_sum_filter_not (Finset.range e) P]
  have hsum_K :
      ∑ j ∈ K, (if P j then (p : ℂ) - 1 else -1) * (1 + ψ.charSum (cyclotomicClass α e j)) =
        ((p : ℂ) - 1) * (ψ.charSum (shiftedQuadricPDS p F E α k) + #K) := by
    have h1 :
        ∑ j ∈ K, (if P j then (p : ℂ) - 1 else -1) * (1 + ψ.charSum (cyclotomicClass α e j)) =
          ((p : ℂ) - 1) * ∑ j ∈ K, (1 + ψ.charSum (cyclotomicClass α e j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hPj
      · rfl
      · exact absurd (Finset.mem_filter.mp hj).2 hPj
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      add_comm (#K : ℂ)]
    congr 2
    have hX_eq : shiftedQuadricPDS p F E α k = K.biUnion (cyclotomicClass α e) := by
      rw [shiftedQuadricPDS_def]
    have hdisjK : (K : Set ℕ).PairwiseDisjoint (cyclotomicClass α e) :=
      (pairwiseDisjoint_cyclotomicClass hα hdvd_E).subset
        (Finset.filter_subset _ _ : K ⊆ Finset.range e)
    simp only [AddChar.charSum_def]
    rw [hX_eq, Finset.sum_biUnion hdisjK]
  have hsum_K' :
      ∑ j ∈ K', (if P j then (p : ℂ) - 1 else -1) * (1 + ψ.charSum (cyclotomicClass α e j)) =
        -(ψ.charSum ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k) + #K') := by
    have h1 :
        ∑ j ∈ K', (if P j then (p : ℂ) - 1 else -1) * (1 + ψ.charSum (cyclotomicClass α e j)) =
          (-1 : ℂ) * ∑ j ∈ K', (1 + ψ.charSum (cyclotomicClass α e j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hPj
      · exact absurd hPj (Finset.mem_filter.mp hj).2
      · rfl
    rw [h1, neg_one_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      add_comm (#K' : ℂ)]
    congr 2
    have hcompl_eq :
        (Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k =
          K'.biUnion (cyclotomicClass α e) := by
      have hunion := biUnion_cyclotomicClass_eq_erase_zero hα hdvd_E he_pos
      have hdisj := pairwiseDisjoint_cyclotomicClass hα hdvd_E
      ext x
      rw [Finset.mem_sdiff, ← hunion, shiftedQuadricPDS_def]
      dsimp only [K']
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, not_exists, not_and]
      constructor
      · rintro ⟨⟨j, hj, hxj⟩, hnot⟩
        exact ⟨j, ⟨hj, fun hPj ↦ hnot j ⟨hj, hPj⟩ hxj⟩, hxj⟩
      · rintro ⟨j, ⟨hj, hnPj⟩, hxj⟩
        refine ⟨⟨j, hj, hxj⟩, fun j' ⟨hj', hPj'⟩ hxj' ↦ ?_⟩
        by_cases heq : j = j'
        · exact hnPj (heq ▸ hPj')
        · exact Finset.disjoint_left.mp
            (hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hj')) heq) hxj hxj'
    have hdisjK' : (K' : Set ℕ).PairwiseDisjoint (cyclotomicClass α e) :=
      (pairwiseDisjoint_cyclotomicClass hα hdvd_E).subset
        (Finset.filter_subset _ _ : K' ⊆ Finset.range e)
    simp only [AddChar.charSum_def]
    rw [hcompl_eq, Finset.sum_biUnion hdisjK']
  have hK_card : #K = (p ^ (m - 1) - 1) / (p - 1) := by
    have hbij : #K = #(traceHyperplaneSingerDiffSet p e F (Algebra.norm F α)) := by
      refine Finset.card_bij (fun j _ ↦ ((k : ZMod e) + (j : ZMod e))) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [mem_traceHyperplaneSingerDiffSet_iff, ← Nat.cast_add, ZMod.val_natCast,
          ← trace_pow_mod_eq_zero_iff p hω rfl (k + j)]
        exact hj.2
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        have hmod : (j₁ : ZMod e) = (j₂ : ZMod e) := add_left_cancel heq
        have hval := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj₁.1,
          Nat.mod_eq_of_lt hj₂.1] at hval
      · intro i hi
        rw [mem_traceHyperplaneSingerDiffSet_iff] at hi
        let j : ZMod e := i - (k : ZMod e)
        refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt j), ?_⟩, ?_⟩
        · have hij : ((k + j.val) % e) = i.val := by
            have h1 : ((k + j.val : ℕ) : ZMod e) = i := by push_cast; simp [j]
            have hmod : ((k + j.val : ℕ) : ZMod e).val = (k + j.val) % e :=
              ZMod.val_natCast e (k + j.val)
            rw [← hmod, h1]
          dsimp only [P]
          rw [trace_pow_mod_eq_zero_iff p hω rfl (k + j.val), hij]
          exact hi
        · simp [j]
    rw [hbij, card_traceHyperplaneSingerDiffSet p hω hF he_def]
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpFact.out.one_lt
  have hdvd_pm1 : p - 1 ∣ p ^ (m - 1) - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 (m - 1)
  have hK_mul : (p - 1) * #K = p ^ (m - 1) - 1 := by
    rw [hK_card]; exact Nat.mul_div_cancel' hdvd_pm1
  have hK_sum : #K + #K' = e := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range e) P
    simpa only [Finset.card_range] using h
  have hK'_card : #K' = p ^ (m - 1) := by
    have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hpFact.out.pos
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hpFact.out.pos
    have hpm_pow : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have hmul_eq : (p - 1) * #K' = (p - 1) * p ^ (m - 1) := by
      have hK_Z : ((p : ℤ) - 1) * #K = (p : ℤ) ^ (m - 1) - 1 := by
        have := congrArg (Nat.cast (R := ℤ)) hK_mul
        rwa [Nat.cast_mul, Nat.cast_sub hpFact.out.one_lt.le, Nat.cast_sub hpm1, Nat.cast_one,
          Nat.cast_pow] at this
      have he_Z : ((p : ℤ) - 1) * e = (p : ℤ) ^ m - 1 := by
        have := congrArg (Nat.cast (R := ℤ)) he_mul
        rwa [Nat.cast_mul, Nat.cast_sub hpFact.out.one_lt.le, Nat.cast_sub hpm, Nat.cast_one,
          Nat.cast_pow] at this
      have hsum_Z : (#K : ℤ) + #K' = e := by exact_mod_cast hK_sum
      have hpm_Z : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by exact_mod_cast hpm_pow
      zify [hpFact.out.one_lt.le]
      calc
        ((p : ℤ) - 1) * #K' = ((p : ℤ) - 1) * (e - #K) := by rw [← hsum_Z]; ring
        _ = ((p : ℤ) - 1) * e - ((p : ℤ) - 1) * #K := by ring
        _ = (p : ℤ) ^ m - (p : ℤ) ^ (m - 1) := by rw [he_Z, hK_Z]; ring
        _ = ((p : ℤ) - 1) * (p : ℤ) ^ (m - 1) := by rw [hpm_Z]; ring
    exact Nat.eq_of_mul_eq_mul_left hp_sub_pos hmul_eq
  have hK_C : (#K : ℂ) = ((p : ℂ) ^ (m - 1) - 1) / ((p : ℂ) - 1) := by
    have h1 : ((p : ℂ) - 1) * (#K : ℂ) = (p : ℂ) ^ (m - 1) - 1 := by
      have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hpFact.out.pos
      have := congrArg (Nat.cast (R := ℂ)) hK_mul
      push_cast [hpFact.out.one_lt.le, hpm1] at this
      exact this
    have hp_ne : (p : ℂ) - 1 ≠ 0 := by
      intro h0
      have : (p : ℝ) = 1 := by
        have := congrArg Complex.re h0
        simpa [sub_eq_zero] using this
      linarith [show (2 : ℝ) ≤ p from by exact_mod_cast hpFact.out.two_le]
    exact eq_div_of_mul_eq hp_ne (by rw [mul_comm]; exact h1)
  have hp_ne : (p : ℂ) - 1 ≠ 0 := by
    intro h0
    have : (p : ℝ) = 1 := by
      have := congrArg Complex.re h0
      simpa [sub_eq_zero] using this
    linarith [show (2 : ℝ) ≤ p from by exact_mod_cast hpFact.out.two_le]
  have hpm_C : (p : ℂ) ^ m = (p : ℂ) * (p : ℂ) ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hsum_K, hsum_K', hK'_card, hK_C]
  push_cast
  rcases charSum_shiftedQuadricPDS_and_compl_mem hp hm hF hE hα k hψ with
    ⟨hX, hXc⟩ | ⟨hX, hXc⟩
  · right
    rw [hX, hXc, hpm_C]
    field_simp [hp_ne]
    ring
  · left
    rw [hX, hXc, hpm_C]
    field_simp [hp_ne]
    ring

/-- Every nonprincipal character `Φ ≠ 0` of `F × E` has character sum over `dennistonSet p F E α`
equal to `p ^ m - p` or `-((p - 1) * (p ^ m + 1) + 1)` (`main.tex:303, 406`). -/
theorem charSum_dennistonSet_mem {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) {Φ : AddChar (F × E) ℂ} (hΦ : Φ ≠ 0) :
    Φ.charSum (dennistonSet p F E α) = (p : ℂ) ^ m - p ∨
      Φ.charSum (dennistonSet p F E α) = -(((p : ℂ) - 1) * ((p : ℂ) ^ m + 1) + 1) := by
  obtain ⟨χ, ψ, rfl⟩ := exists_prodAddCharEquiv Φ
  rw [prodAddCharEquiv_ne_zero_iff] at hΦ
  by_cases hχ : χ = 0
  · subst hχ
    have hψ : ψ ≠ 0 := hΦ.resolve_left (not_not.mpr rfl)
    exact Or.inl (charSum_prod_dennistonSet_case1 hF hE hα hψ)
  · by_cases hψ : ψ = 0
    · subst hψ
      exact Or.inr (charSum_prod_dennistonSet_case2 hF hE hα hχ)
    · exact charSum_prod_dennistonSet_case3 hp hm hF hE hα hχ hψ

private lemma denniston_r_one_counting {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    let v := p ^ (3 * m)
    let k := (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1)
    let l := p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2)
    let μ := (p ^ (m + 1) - p ^ m + p) * (p - 1)
    k * k = k + l * k + μ * (v - k - 1) ∧
      Finset.pdsDiscriminant k l μ = ((p : ℤ) ^ (m + 1)) ^ 2 ∧
      ((l : ℂ) - μ + ((p : ℂ) ^ (m + 1))) / 2 = (p : ℂ) ^ m - p ∧
      ((l : ℂ) - μ - ((p : ℂ) ^ (m + 1))) / 2 = -(((p : ℂ) - 1) * ((p : ℂ) ^ m + 1) + 1) := by
  have hp1 : 1 ≤ p := by omega
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hpm_ge_p : p ≤ p ^ m := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 hm)
  have hpm_le_succ : p ^ m ≤ p ^ (m + 1) := by rw [pow_succ]; nlinarith
  have hk_eq : (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) =
      (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1) := by
    zify [hp1, hpm1, hpm_le_succ]; rw [pow_succ']; ring
  have hk_lt_v : (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) + 1 ≤ p ^ (3 * m) := by
    have hpow2 : p ^ (m + 1) ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp1 (by omega)
    have h1 : p ^ (m + 1) - p ^ m + p ≤ p ^ (2 * m) := by omega
    calc
      (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) + 1
          = (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1) + 1 := by rw [hk_eq]
      _ ≤ p ^ (2 * m) * (p ^ m - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1
      _ ≤ p ^ (2 * m) * (p ^ m - 1) + p ^ (2 * m) :=
          Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      _ = p ^ (2 * m) * p ^ m := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpm1]
      _ = p ^ (3 * m) := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.sub_sub]
    zify [hp1, hpm1, hpm_ge_p, hpm_le_succ, hk_lt_v, show 2 ≤ p from hp]
    rw [show (p : ℤ) ^ (3 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m * (p : ℤ) ^ m by
      rw [← pow_add, ← pow_add]; congr 1; omega, pow_succ']
    ring
  · rw [Finset.pdsDiscriminant_def]
    zify [hp1, hpm1, hpm_ge_p, hpm_le_succ, show 2 ≤ p from hp]
    rw [pow_succ']
    ring
  · have hlZ : ((p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2) : ℕ) : ℂ) =
        (p : ℂ) ^ m - p + ((p : ℂ) ^ (m + 1) - (p : ℂ) ^ m + p) * ((p : ℂ) - 2) := by
      push_cast [hp1, hpm_ge_p, hpm_le_succ, show 2 ≤ p from hp]
      rfl
    have hμZ : (((p ^ (m + 1) - p ^ m + p) * (p - 1) : ℕ) : ℂ) =
        ((p : ℂ) ^ (m + 1) - (p : ℂ) ^ m + p) * ((p : ℂ) - 1) := by
      push_cast [hp1, hpm_le_succ]
      rfl
    rw [hlZ, hμZ]
    ring
  · have hlZ : ((p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2) : ℕ) : ℂ) =
        (p : ℂ) ^ m - p + ((p : ℂ) ^ (m + 1) - (p : ℂ) ^ m + p) * ((p : ℂ) - 2) := by
      push_cast [hp1, hpm_ge_p, hpm_le_succ, show 2 ≤ p from hp]
      rfl
    have hμZ : (((p ^ (m + 1) - p ^ m + p) * (p - 1) : ℕ) : ℂ) =
        ((p : ℂ) ^ (m + 1) - (p : ℂ) ^ m + p) * ((p : ℂ) - 1) := by
      push_cast [hp1, hpm_le_succ]
      rfl
    rw [hlZ, hμZ]
    ring

/-- **Main Theorem `mainresultsmallcase`** (`\label{mainresultsmallcase}`, `main.tex:315-406`):
for an odd prime `p` and `m ≥ 2`, `dennistonSet p F E α` is a Type II regular PDS in `F × E`
with the Denniston `r = 1` parameters
`(p^(3m), (p^m - 1) * ((p - 1)(p^m + 1) + 1),`
`p^m - p + (p^(m+1) - p^m + p)(p - 2), (p^(m+1) - p^m + p)(p - 1))`,
proved faithfully via Ma's characterization (`characterTHPDSs`). -/
theorem mainresultsmallcase_isTypeIIPDS {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p)
    (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : IsPrimitiveElement α) :
    (dennistonSet p F E α).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1))
      (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
      ((p ^ (m + 1) - p ^ m + p) * (p - 1)) := by
  obtain ⟨hcount, hdisc, hpos_eig, hneg_eig⟩ :=
    denniston_r_one_counting (p := p) (m := m) hpFact.out.two_le (by omega)
  have hv : Fintype.card (F × E) = p ^ (3 * m) := by
    rw [Fintype.card_prod, hE, hF, ← pow_mul, ← pow_add, show m + m * 2 = 3 * m by omega]
  have hk_pos : 0 < (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) := by
    have hpm1 : 1 < p ^ m := one_lt_pow₀ hpFact.out.one_lt (by omega)
    exact Nat.mul_pos (Nat.sub_pos_of_lt hpm1) (Nat.succ_pos _)
  have hreg : (dennistonSet p F E α).IsRegularPDS
      (p ^ (3 * m))
      ((p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1))
      (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
      ((p ^ (m + 1) - p ^ m + p) * (p - 1)) := by
    refine (characterTHPDSs hv (card_dennistonSet hF hE hα) hk_pos
      (zero_notMem_dennistonSet p hE hα.ne_zero)
      (isNegClosed_dennistonSet p hE hα) hcount).mpr fun Φ hΦ ↦ ?_
    have hsqrt : Real.sqrt (Finset.pdsDiscriminant
        ((p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1)) : ℝ) = (p : ℝ) ^ (m + 1) := by
      rw [hdisc]
      push_cast
      exact Real.sqrt_sq (by positivity)
    have hpc : (((p : ℝ) ^ (m + 1) : ℝ) : ℂ) = (p : ℂ) ^ (m + 1) := by push_cast; rfl
    rw [hsqrt, hpc, hpos_eig, hneg_eig]
    exact charSum_dennistonSet_mem hp hm hF hE hα hΦ
  exact ⟨hreg, (p : ℤ) ^ (m + 1), by rw [hdisc]; ring⟩

/-- Theorem `mainresultsmallcase` (`\label{mainresultsmallcase}`, `main.tex:315-318`), with the
parameter expression `(p^(m+1) - p^m + p) * (p^m - 1)` matching `main.tex:296`. -/
theorem mainresultsmallcase {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p)
    (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : IsPrimitiveElement α) :
    (dennistonSet p F E α).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
      (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
      ((p ^ (m + 1) - p ^ m + p) * (p - 1)) := by
  have hp1 : 1 ≤ p := hpFact.out.one_lt.le
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hpFact.out.pos
  have hpm_le_succ : p ^ m ≤ p ^ (m + 1) := by rw [pow_succ]; nlinarith
  have hk_eq : (p ^ m - 1) * ((p - 1) * (p ^ m + 1) + 1) =
      (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1) := by
    zify [hp1, hpm1, hpm_le_succ]; rw [pow_succ']; ring
  simpa only [hk_eq] using mainresultsmallcase_isTypeIIPDS hp hm hF hE hα

end MainTheoremProof

/-! ### 3. Dual PDS Constructions (`main.tex:298-301, 410-413`) -/

section DualConstructions

/-- Canonical group isomorphism `F × E ≃+ AddChar (F × E) ℂ` obtained by composing
`fieldTraceAddCharEquiv` and `prodAddCharEquiv`. -/
noncomputable def prodFieldTraceAddCharEquiv (p : ℕ) [Fact p.Prime] (F E : Type*) [Field F]
    [Fintype F] [CharP F p] [Field E] [Fintype E] [CharP E p] :
    F × E ≃+ AddChar (F × E) ℂ :=
  ((fieldTraceAddCharEquiv p F).prodCongr (fieldTraceAddCharEquiv p E)).trans
    (prodAddCharEquiv F E)

/-- **Dual PDS Theorem for `r = m - 1` (`main.tex:298-301, 411-413`, negative-eigenvalue
Delsarte dual branch)**: `Finset.dualPDSNeg (dennistonSet p F E α) k l μ` is a Type II regular
PDS in `AddChar (F × E) ℂ` with the Denniston `r = m - 1` parameters. -/
theorem dualDennistonNeg_isTypeIIPDS {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p)
    (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : IsPrimitiveElement α) :
    (Finset.dualPDSNeg (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1))
      (p ^ m - p ^ (m - 1) + (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 2))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 1)) := by
  have hmain := (mainresultsmallcase hp hm hF hE hα).1
  set k := (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1)
  set l := p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2)
  set μ := (p ^ (m + 1) - p ^ m + p) * (p - 1)
  have hp2 : 2 ≤ p := hpFact.out.two_le
  have hp3 : 3 ≤ p := by
    have : p ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hp
    omega
  have hp1 : 1 ≤ p := by omega
  have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hpFact.out.pos
  have hpm1_ge : p ≤ p ^ (m - 1) :=
    (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
  have hpm_ge : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp1 (by omega)
  have hpm_le_succ : p ^ m ≤ p ^ (m + 1) := by rw [pow_succ]; nlinarith
  have hpm_le_2m1 : p ^ m ≤ p ^ (2 * m - 1) := Nat.pow_le_pow_right hp1 (by omega)
  have hk_pos : 0 < k := by
    have h1 : 1 < p ^ m := one_lt_pow₀ hpFact.out.one_lt (by omega)
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt h1)
  have hk_lt : k < p ^ (3 * m) - 1 := by
    have hpm1_le : 1 ≤ p ^ m := Nat.one_le_pow m p hpFact.out.pos
    have hpow2 : p ^ (m + 1) ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp1 (by omega)
    have hpm_ge_p : p ≤ p ^ m := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
    have h2m_gt1 : 1 < p ^ (2 * m) := one_lt_pow₀ hpFact.out.one_lt (by omega)
    have h1 : p ^ (m + 1) - p ^ m + p ≤ p ^ (2 * m) := by omega
    have hle : k + 1 < p ^ (3 * m) := by
      calc
        k + 1 ≤ p ^ (2 * m) * (p ^ m - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1
        _ < p ^ (2 * m) * (p ^ m - 1) + p ^ (2 * m) := Nat.add_lt_add_left h2m_gt1 _
        _ = p ^ (2 * m) * p ^ m := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpm1_le]
        _ = p ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    omega
  have hdisc := (denniston_r_one_counting (p := p) (m := m) hp2 (by omega)).2.1
  have hkZ : (k : ℤ) = ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) ^ m - 1) := by
    dsimp only [k]
    push_cast [show 1 ≤ p ^ m from Nat.one_le_pow m p hpFact.out.pos, hpm_le_succ]; rfl
  have hlZ : (l : ℤ) =
      (p : ℤ) ^ m - p + ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) - 2) := by
    dsimp only [l]; push_cast [hp2, hpm_ge.trans' hpm1_ge, hpm_le_succ]; rfl
  have hμZ : (μ : ℤ) = ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) - 1) := by
    dsimp only [μ]; push_cast [hp1, hpm_le_succ]; rfl
  have hdisc' : ((p : ℤ) ^ (m + 1)) ^ 2 = Finset.pdsDiscriminant k l μ := by
    rw [Finset.pdsDiscriminant_def, hkZ, hlZ, hμZ, pow_succ']; ring
  set k' := (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1)
  set l' := p ^ m - p ^ (m - 1) + (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 2)
  set m' := (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 1)
  have hk'Z : (k' : ℤ) =
      ((p : ℤ) ^ (2 * m - 1) - (p : ℤ) ^ m + (p : ℤ) ^ (m - 1)) * ((p : ℤ) ^ m - 1) := by
    dsimp only [k']
    push_cast [show 1 ≤ p ^ m from Nat.one_le_pow m p hpFact.out.pos, hpm_le_2m1]; rfl
  have hl'Z : (l' : ℤ) =
      (p : ℤ) ^ m - (p : ℤ) ^ (m - 1) +
        ((p : ℤ) ^ (2 * m - 1) - (p : ℤ) ^ m + (p : ℤ) ^ (m - 1)) *
          ((p : ℤ) ^ (m - 1) - 2) := by
    dsimp only [l']
    push_cast [hpm_ge, hpm_le_2m1, show 2 ≤ p ^ (m - 1) from by omega]; rfl
  have hm'Z : (m' : ℤ) =
      ((p : ℤ) ^ (2 * m - 1) - (p : ℤ) ^ m + (p : ℤ) ^ (m - 1)) * ((p : ℤ) ^ (m - 1) - 1) := by
    dsimp only [m']; push_cast [hpm1, hpm_le_2m1]; rfl
  have hP1 : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hP2 : (p : ℤ) ^ (m + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hP3 : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) * ((p : ℤ) ^ (m - 1)) ^ 2 := by
    rw [show 2 * m - 1 = (m - 1) + m by omega, pow_add, hP1]; ring
  have hP4 : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ 3 * ((p : ℤ) ^ (m - 1)) ^ 3 := by
    rw [show 3 * m = m + m + m by omega, pow_add, pow_add, hP1]; ring
  refine dualPDS_neg_repaired_isTypeIIPDS hmain hk_pos hk_lt (Nat.pow_pos hpFact.out.pos) hdisc'
    ?_ ?_ ?_
  · push_cast; rw [hkZ, hlZ, hμZ, hk'Z, hP1, hP2, hP3, hP4]; ring
  · push_cast; rw [hkZ, hlZ, hμZ, hl'Z, hm'Z, hP1, hP2, hP3, hP4]; ring
  · push_cast; rw [hkZ, hlZ, hμZ, hk'Z, hm'Z, hP1, hP2, hP3, hP4]; ring

/-- Transport of `dualDennistonNeg_isTypeIIPDS` back to the additive group `F × E`
(`GF(p^m)^+ × GF(p^(2m))^+`, repairing `main.tex:411-413` by selecting the `-√Δ` Delsarte
dual branch). -/
theorem finalTheorem_dualPDSNeg_in_prod {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [CharP E p] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    ((Finset.dualPDSNeg (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))).map
          (prodFieldTraceAddCharEquiv p F E).symm.toEmbedding).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1))
      (p ^ m - p ^ (m - 1) + (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 2))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 1)) := by
  rw [AddEquiv.isTypeIIPDS_map_iff]
  exact dualDennistonNeg_isTypeIIPDS hp hm hF hE hα

/-- True parameters of the positive-eigenvalue Delsarte dual `Finset.dualPDSPos` (`+√Δ`, the
literal `D*` of `main.tex:283`): `(p^(3m), (p^m - p^(m-1) + 1)(p^(2m) - 1), ...)`. -/
theorem dualDennistonPos_isTypeIIPDS {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p)
    (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : IsPrimitiveElement α) :
    let mStar := (p ^ m - p ^ (m - 1) + 1) * (p ^ m - p ^ (m - 1)) * (p ^ m + 1)
    let lStar := mStar + p ^ (2 * m - 1) - 2 * p ^ m + 2 * p ^ (m - 1) - 2
    (Finset.dualPDSPos (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ m - p ^ (m - 1) + 1) * (p ^ (2 * m) - 1))
      lStar
      mStar := by
  have hmain := (mainresultsmallcase hp hm hF hE hα).1
  set k := (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1)
  set l := p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2)
  set μ := (p ^ (m + 1) - p ^ m + p) * (p - 1)
  have hp2 : 2 ≤ p := hpFact.out.two_le
  have hp1 : 1 ≤ p := by omega
  have hp3 : 3 ≤ p := by
    have : p ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hp
    omega
  have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hpFact.out.pos
  have hpm1_ge : p ≤ p ^ (m - 1) :=
    (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
  have hpm_ge : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp1 (by omega)
  have hpm_le_succ : p ^ m ≤ p ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h2m_ge : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ hpFact.out.pos
  have hk_pos : 0 < k := by
    have h1 : 1 < p ^ m := one_lt_pow₀ hpFact.out.one_lt (by omega)
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt h1)
  have hk_lt : k < p ^ (3 * m) - 1 := by
    have hpm1_le : 1 ≤ p ^ m := Nat.one_le_pow m p hpFact.out.pos
    have hpow2 : p ^ (m + 1) ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp1 (by omega)
    have hpm_ge_p : p ≤ p ^ m := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
    have h2m_gt1 : 1 < p ^ (2 * m) := one_lt_pow₀ hpFact.out.one_lt (by omega)
    have h1 : p ^ (m + 1) - p ^ m + p ≤ p ^ (2 * m) := by omega
    have hle : k + 1 < p ^ (3 * m) := by
      calc
        k + 1 ≤ p ^ (2 * m) * (p ^ m - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1
        _ < p ^ (2 * m) * (p ^ m - 1) + p ^ (2 * m) := Nat.add_lt_add_left h2m_gt1 _
        _ = p ^ (2 * m) * p ^ m := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpm1_le]
        _ = p ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    omega
  have hkZ : (k : ℤ) = ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) ^ m - 1) := by
    dsimp only [k]
    push_cast [show 1 ≤ p ^ m from Nat.one_le_pow m p hpFact.out.pos, hpm_le_succ]; rfl
  have hlZ : (l : ℤ) =
      (p : ℤ) ^ m - p + ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) - 2) := by
    dsimp only [l]; push_cast [hp2, hpm_ge.trans' hpm1_ge, hpm_le_succ]; rfl
  have hμZ : (μ : ℤ) = ((p : ℤ) ^ (m + 1) - (p : ℤ) ^ m + p) * ((p : ℤ) - 1) := by
    dsimp only [μ]; push_cast [hp1, hpm_le_succ]; rfl
  have hdisc' : ((p : ℤ) ^ (m + 1)) ^ 2 = Finset.pdsDiscriminant k l μ := by
    rw [Finset.pdsDiscriminant_def, hkZ, hlZ, hμZ, pow_succ']; ring
  set kStar := (p ^ m - p ^ (m - 1) + 1) * (p ^ (2 * m) - 1)
  set mStar := (p ^ m - p ^ (m - 1) + 1) * (p ^ m - p ^ (m - 1)) * (p ^ m + 1)
  set lStar := mStar + p ^ (2 * m - 1) - 2 * p ^ m + 2 * p ^ (m - 1) - 2
  have hkStarZ : (kStar : ℤ) = ((p : ℤ) ^ m - (p : ℤ) ^ (m - 1) + 1) * ((p : ℤ) ^ (2 * m) - 1) := by
    dsimp only [kStar]; push_cast [hpm_ge, h2m_ge]; rfl
  have hmStarZ : (mStar : ℤ) =
      ((p : ℤ) ^ m - (p : ℤ) ^ (m - 1) + 1) * ((p : ℤ) ^ m - (p : ℤ) ^ (m - 1)) *
        ((p : ℤ) ^ m + 1) := by
    dsimp only [mStar]; push_cast [hpm_ge]; rfl
  have hlStar_sub : 2 * p ^ m ≤ mStar + p ^ (2 * m - 1) := by
    have hpow2m1 : p ^ (2 * m - 1) = p ^ m * p ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 3 * p ^ m ≤ p ^ (2 * m - 1) := by
      rw [hpow2m1, mul_comm 3]; exact Nat.mul_le_mul_left _ (hp3.trans hpm1_ge)
    omega
  have hlStar_sub2 : 2 ≤ mStar + p ^ (2 * m - 1) - 2 * p ^ m + 2 * p ^ (m - 1) := by omega
  have hlStarZ : (lStar : ℤ) =
      (mStar : ℤ) + (p : ℤ) ^ (2 * m - 1) - 2 * (p : ℤ) ^ m + 2 * (p : ℤ) ^ (m - 1) - 2 := by
    dsimp only [lStar]; zify [hlStar_sub2, hlStar_sub]
  have hP1 : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hP2 : (p : ℤ) ^ (m + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hP3 : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) * ((p : ℤ) ^ (m - 1)) ^ 2 := by
    rw [show 2 * m - 1 = (m - 1) + m by omega, pow_add, hP1]; ring
  have hP4 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ 2 * ((p : ℤ) ^ (m - 1)) ^ 2 := by
    rw [show 2 * m = m + m by omega, pow_add, hP1]; ring
  have hP5 : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ 3 * ((p : ℤ) ^ (m - 1)) ^ 3 := by
    rw [show 3 * m = m + m + m by omega, pow_add, pow_add, hP1]; ring
  dsimp only
  refine dualPDS_pos_repaired_isTypeIIPDS hmain hk_pos hk_lt (Nat.pow_pos hpFact.out.pos) hdisc'
    ?_ ?_ ?_
  · push_cast; rw [hkZ, hlZ, hμZ, hkStarZ, hP1, hP2, hP4, hP5]; ring
  · push_cast; rw [hkZ, hlZ, hμZ, hlStarZ, hmStarZ, hP1, hP2, hP3, hP5]; ring
  · push_cast; rw [hkZ, hlZ, hμZ, hkStarZ, hmStarZ, hP1, hP2, hP4, hP5]; ring

/-- Size discrepancy (`main.tex:298-301, 411-413`): for all odd primes `p` and `m ≥ 2`, the
literal positive dual `Finset.dualPDSPos` NEVER has the Denniston `r = m - 1` cardinality. -/
theorem card_dualDennistonPos_ne_denniston_r_sub_one {p m : ℕ} [hpFact : Fact p.Prime]
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    #(Finset.dualPDSPos (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))) ≠
      (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1) := by
  rw [(dualDennistonPos_isTypeIIPDS hp hm hF hE hα).1.1.card]
  have hp1 : 1 ≤ p := hpFact.out.one_lt.le
  have hpm1_ge : p ≤ p ^ (m - 1) :=
    (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
  have hpm_ge : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp1 (by omega)
  have hpm_le_2m1 : p ^ m ≤ p ^ (2 * m - 1) := Nat.pow_le_pow_right hp1 (by omega)
  have h2m_ge : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ hpFact.out.pos
  have hpm_ge1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hpFact.out.pos
  have hp2 : 2 ≤ p := hpFact.out.two_le
  have hp3 : 3 ≤ p := by
    have : p ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hp
    omega
  intro heq
  have heqZ := congrArg (Nat.cast (R := ℤ)) heq
  push_cast [hpm_ge, h2m_ge, hpm_le_2m1, hpm_ge1] at heqZ
  have hP1 : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hP3 : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) * ((p : ℤ) ^ (m - 1)) ^ 2 := by
    rw [show 2 * m - 1 = (m - 1) + m by omega, pow_add, hP1]; ring
  have hP4 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ 2 * ((p : ℤ) ^ (m - 1)) ^ 2 := by
    rw [show 2 * m = m + m by omega, pow_add, hP1]; ring
  rw [hP1, hP3, hP4] at heqZ
  set P : ℤ := (p : ℤ) ^ (m - 1)
  have hPZ : 3 ≤ P := show (3 : ℤ) ≤ (p : ℤ) ^ (m - 1) from by exact_mod_cast hp3.trans hpm1_ge
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hdiff : ((p : ℤ) * P - P + 1) * ((p : ℤ) ^ 2 * P ^ 2 - 1) -
      ((p : ℤ) * P ^ 2 - (p : ℤ) * P + P) * ((p : ℤ) * P - 1) =
      ((p : ℤ) - 2) * (p : ℤ) ^ 2 * P ^ 3 + 2 * (p : ℤ) * P * ((p : ℤ) * P - 1) +
        (2 * P - 1) := by ring
  have hp2Z : (0 : ℤ) < (p : ℤ) - 2 := by omega
  have hpos1 : 0 < ((p : ℤ) - 2) * (p : ℤ) ^ 2 * P ^ 3 := by positivity
  have hP1Z : (0 : ℤ) ≤ (p : ℤ) * P - 1 := by nlinarith only [hpZ, hPZ]
  have hpos2 : 0 ≤ 2 * (p : ℤ) * P * ((p : ℤ) * P - 1) := by positivity
  have hpos3 : 0 < 2 * P - 1 := by omega
  linarith only [heqZ, hdiff, hpos1, hpos2, hpos3]

end DualConstructions

/-! ### 4. Elementary Abelian Group Existence & Negative Latin Square Classification -/

section ExistenceAndNLS

/-- The Denniston PDS parameter family
`(p^(3m), (p^(m+r) - p^m + p^r)(p^m - 1), p^m - p^r + (p^(m+r) - p^m + p^r)(p^r - 2),`
`(p^(m+r) - p^m + p^r)(p^r - 1))` (`main.tex:65, 74`). -/
def IsDennistonParams (p m r v k l μ : ℕ) : Prop :=
  v = p ^ (3 * m) ∧
    k = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ m - 1) ∧
    l = p ^ m - p ^ r + (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 2) ∧
    μ = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 1)

lemma isDennistonParams_def (p m r v k l μ : ℕ) :
    IsDennistonParams p m r v k l μ =
      (v = p ^ (3 * m) ∧
        k = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ m - 1) ∧
        l = p ^ m - p ^ r + (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 2) ∧
        μ = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 1)) := by
  rfl

@[simp]
lemma isDennistonParams_iff (p m r v k l μ : ℕ) :
    IsDennistonParams p m r v k l μ ↔
      v = p ^ (3 * m) ∧
        k = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ m - 1) ∧
        l = p ^ m - p ^ r + (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 2) ∧
        μ = (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 1) := by
  rw [isDennistonParams_def]

/-- `dennistonSet` realizes `IsDennistonParams` for `r = 1`, and `dualPDSNeg` realizes it for
`r = m - 1`. -/
theorem dennistonParams_r_one (p m : ℕ) :
    IsDennistonParams p m 1 (p ^ (3 * m))
      ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
      (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
      ((p ^ (m + 1) - p ^ m + p) * (p - 1)) := by
  simp [pow_one]

/-- `dualPDSNeg` parameters match `IsDennistonParams p m (m - 1)` when `2 ≤ m`. -/
theorem dennistonParams_r_sub_one (p m : ℕ) (hm : 2 ≤ m) :
    IsDennistonParams p m (m - 1) (p ^ (3 * m))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1))
      (p ^ m - p ^ (m - 1) + (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 2))
      ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 1)) := by
  have hm_eq : m + (m - 1) = 2 * m - 1 := by omega
  simp [hm_eq]

/-- **Abstract / Section 1 Existence (`main.tex:65, 74`)**:
for every odd prime `p`, every `m ≥ 2`, and every `r ∈ ({1, m - 1} : Set ℕ)`, there exists a
Type II regular PDS in any elementary abelian `p`-group `V` of order `p ^ (3 * m)` (in particular
`Fin (3 * m) → ZMod p`) with Denniston parameters `(p, m, r)`. -/
theorem exists_dennistonPDS_in_module {p m r : ℕ} [hpFact : Fact p.Prime] (hp : Odd p)
    (hm : 2 ≤ m) (hr : r = 1 ∨ r = m - 1) (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] [DecidableEq V] (hV : Fintype.card V = p ^ (3 * m)) :
    ∃ v k l μ : ℕ, IsDennistonParams p m r v k l μ ∧
      ∃ D : Finset V, D.IsTypeIIPDS v k l μ := by
  classical
  let E := GaloisField p (2 * m)
  let _ : Fintype E := Fintype.ofFinite E
  have hE_card : Fintype.card E = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * m) (by omega)]
  have hfin_E : Module.finrank (ZMod p) E = 2 * m := GaloisField.finrank p (by omega)
  let F := IntermediateField.frobeniusPow (ZMod p) E m
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = p ^ m := by
    have hdvd : m ∣ Module.finrank (ZMod p) E := by rw [hfin_E]; exact dvd_mul_left m 2
    have hnat := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := E) hdvd
    rw [← Nat.card_eq_fintype_card, hnat, Nat.card_zmod]
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hE_sq : Fintype.card E = Fintype.card F ^ 2 := by
    rw [hE_card, hF_card, ← pow_mul, mul_comm m 2]
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement E
  have hfin_V : Module.finrank (ZMod p) V = 3 * m := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [Nat.card_eq_fintype_card, hV, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hpFact.out.one_lt h).symm
  have hfin_prod : Module.finrank (ZMod p) (F × E) = 3 * m := by
    have hfin_F : Module.finrank (ZMod p) F = m := by
      have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
      rw [Nat.card_eq_fintype_card, hF_card, Nat.card_zmod] at h
      exact (Nat.pow_right_injective hpFact.out.one_lt h).symm
    rw [Module.finrank_prod, hfin_F, hfin_E, show m + 2 * m = 3 * m by omega]
  let eAdd : (F × E) ≃+ V :=
    (LinearEquiv.ofFinrankEq (F × E) V (by rw [hfin_prod, hfin_V])).toAddEquiv
  rcases hr with rfl | rfl
  · refine ⟨p ^ (3 * m),
      (p ^ (m + 1) - p ^ m + p) * (p ^ m - 1),
      p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2),
      (p ^ (m + 1) - p ^ m + p) * (p - 1),
      dennistonParams_r_one p m,
      (dennistonSet p F E α).map eAdd.toEmbedding, ?_⟩
    rw [AddEquiv.isTypeIIPDS_map_iff]
    exact mainresultsmallcase hp hm hF_card hE_sq hα
  · refine ⟨p ^ (3 * m),
      (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1),
      p ^ m - p ^ (m - 1) + (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 2),
      (p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ (m - 1) - 1),
      dennistonParams_r_sub_one p m hm,
      ((Finset.dualPDSNeg (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))).map
          (prodFieldTraceAddCharEquiv p F E).symm.toEmbedding).map eAdd.toEmbedding, ?_⟩
    rw [AddEquiv.isTypeIIPDS_map_iff]
    exact finalTheorem_dualPDSNeg_in_prod hp hm hF_card hE_sq hα

/-- Concrete corollary in `Fin (3 * m) → ZMod p` (`main.tex:65, 74`). -/
theorem exists_dennistonPDS_zmod {p m r : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 2 ≤ m)
    (hr : r = 1 ∨ r = m - 1) :
    ∃ v k l μ : ℕ, IsDennistonParams p m r v k l μ ∧
      ∃ D : Finset (Fin (3 * m) → ZMod p), D.IsTypeIIPDS v k l μ :=
  exists_dennistonPDS_in_module hp hm hr (Fin (3 * m) → ZMod p) (by simp [ZMod.card p])

/-- **Section 1 NLS Remark (`main.tex:72`), odd `m`**: PDSs with Denniston parameters are never
of Negative Latin Square type when `m` is odd (since `v = p ^ (3 * m)` cannot be a square). -/
theorem not_isNegativeLatinSquareParams_of_denniston_odd {p m r v k l μ n R : ℕ}
    (hp : Nat.Prime p) (hm : ¬ Even m) (hD : IsDennistonParams p m r v k l μ) :
    ¬ IsNegativeLatinSquareParams n R v k l μ := by
  rw [isDennistonParams_iff] at hD
  rw [isNegativeLatinSquareParams_iff]
  intro hNLS
  have hv : p ^ (3 * m) = n ^ 2 := hD.1.symm.trans hNLS.1
  have hfac := congrArg (fun x : ℕ ↦ x.factorization p) hv
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have heven : Even (3 * m) := ⟨n.factorization p, by omega⟩
  rcases Nat.even_mul.mp heven with h3 | hm_even
  · exact (by decide : ¬ Even 3) h3
  · exact hm hm_even

/-- **Section 1 NLS Remark (`main.tex:72`), even `m = 2 * t`, `r = t`**:
for `m = 2 * t` (`1 ≤ t`), `r = t` realizes Negative Latin Square parameters with
`n = p ^ (3 * t)` and `R = p ^ (2 * t) - p ^ t`. -/
theorem isNegativeLatinSquareParams_of_denniston_even_half {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    let m := 2 * t
    let r := t
    let v := p ^ (3 * m)
    let k := (p ^ (m + r) - p ^ m + p ^ r) * (p ^ m - 1)
    let l := p ^ m - p ^ r + (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 2)
    let μ := (p ^ (m + r) - p ^ m + p ^ r) * (p ^ r - 1)
    IsDennistonParams p m r v k l μ ∧
      IsNegativeLatinSquareParams (p ^ (3 * t)) (p ^ (2 * t) - p ^ t) v k l μ := by
  have hp1 : 1 ≤ p := by omega
  have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
  have hpt2 : 2 ≤ p ^ t := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 ht) |>.trans' hp
  have hp2t1 : 1 ≤ p ^ (2 * t) := Nat.one_le_pow (2 * t) p (by omega)
  have hpt_le : p ^ t ≤ p ^ (2 * t) := Nat.pow_le_pow_right hp1 (by omega)
  have hp2t_le : p ^ (2 * t) ≤ p ^ (2 * t + t) := Nat.pow_le_pow_right hp1 (by omega)
  have h1 : (p : ℤ) ^ (2 * t) = ((p : ℤ) ^ t) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have h2 : (p : ℤ) ^ (2 * t + t) = ((p : ℤ) ^ t) ^ 3 := by rw [← pow_mul]; congr 1; omega
  have h3 : (p : ℤ) ^ (3 * t) = ((p : ℤ) ^ t) ^ 3 := by rw [← pow_mul]; congr 1; omega
  refine ⟨by simp, ?_⟩
  simp only [isNegativeLatinSquareParams_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pow_mul]; congr 1; omega
  · zify [hp1, hp2t1, hpt_le, hp2t_le]; rw [h1, h2, h3]; ring
  · zify [hp1, hpt2, hpt_le, hp2t_le]; rw [h1, h2, h3]; ring
  · zify [hp1, hpt1, hpt_le, hp2t_le]; rw [h1, h2]; ring

/-- **Section 1 NLS Remark (`main.tex:72`), uniqueness of `r = m / 2`**:
when `m = 2 * t` and `1 ≤ r < m`, the only value of `r` whose Denniston parameters are of
Negative Latin Square type is `r = t = m / 2`. -/
theorem eq_half_of_isNegativeLatinSquareParams_denniston {p t r v k l μ n R : ℕ} (hp : 2 ≤ p)
    (ht : 1 ≤ t) (hr1 : 1 ≤ r) (hr2 : r < 2 * t) (hD : IsDennistonParams p (2 * t) r v k l μ)
    (hNLS : IsNegativeLatinSquareParams n R v k l μ) :
    r = t := by
  rw [isDennistonParams_iff] at hD
  rw [isNegativeLatinSquareParams_iff] at hNLS
  have hp1 : 1 ≤ p := by omega
  have hpr2 : 2 ≤ p ^ r := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 hr1) |>.trans' hp
  have hp2t1 : 1 ≤ p ^ (2 * t) := Nat.one_le_pow _ p (by omega)
  have hp2t_le : p ^ (2 * t) ≤ p ^ (2 * t + r) := Nat.pow_le_pow_right hp1 (by omega)
  have hpr_le : p ^ r ≤ p ^ (2 * t) := Nat.pow_le_pow_right hp1 (by omega)
  have hn : n = p ^ (3 * t) := by
    have hv : (p ^ (3 * t)) ^ 2 = n ^ 2 := by
      rw [← pow_mul, show 3 * t * 2 = 3 * (2 * t) by omega, ← hD.1, hNLS.1]
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hv.symm
  subst hn
  have hR2 : (2 : ℤ) * R = (p : ℤ) ^ (3 * t) + (l : ℤ) - μ := by
    have hl := hNLS.2.2.1
    have hμ := congrArg (Nat.cast (R := ℤ)) hNLS.2.2.2
    push_cast at hl hμ
    linarith only [hl, hμ]
  have hk_eq : (k : ℤ) = (R : ℤ) * ((p : ℤ) ^ (3 * t) + 1) := by
    exact_mod_cast hNLS.2.1
  have hl_Z : (l : ℤ) = (p : ℤ) ^ (2 * t) - (p : ℤ) ^ r +
      ((p : ℤ) ^ (2 * t + r) - (p : ℤ) ^ (2 * t) + (p : ℤ) ^ r) * ((p : ℤ) ^ r - 2) := by
    rw [hD.2.2.1]; push_cast [hpr2, hpr_le, hp2t_le]; rfl
  have hμ_Z : (μ : ℤ) = ((p : ℤ) ^ (2 * t + r) - (p : ℤ) ^ (2 * t) + (p : ℤ) ^ r) *
      ((p : ℤ) ^ r - 1) := by
    rw [hD.2.2.2]; push_cast [show 1 ≤ p ^ r by omega, hp2t_le]; rfl
  have hR_expr : (2 : ℤ) * R =
      (p : ℤ) ^ (3 * t) + 2 * (p : ℤ) ^ (2 * t) - 2 * (p : ℤ) ^ r - (p : ℤ) ^ (2 * t + r) := by
    rw [hR2, hl_Z, hμ_Z]; ring
  rcases lt_trichotomy r t with hlt | heq | hgt
  · have ht2 : 2 ≤ t := by omega
    have hpt4 : 4 ≤ p ^ t := by
      have hsq : 4 ≤ p ^ 2 := by nlinarith only [hp]
      exact hsq.trans (Nat.pow_le_pow_right hp1 ht2)
    have hp2tr_mul : p * p ^ (2 * t + r) ≤ p ^ (3 * t) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp1 (by omega)
    have hp2tr_2 : 2 * p ^ (2 * t + r) ≤ p ^ (3 * t) :=
      le_trans (Nat.mul_le_mul_right _ hp) hp2tr_mul
    have h4R : (p : ℤ) ^ (3 * t) < 4 * (R : ℤ) := by
      have hpr_lt : (p : ℤ) ^ r < (p : ℤ) ^ (2 * t) := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < p) (by omega)
      have h2le : (2 : ℤ) * (p : ℤ) ^ (2 * t + r) ≤ (p : ℤ) ^ (3 * t) := by
        exact_mod_cast hp2tr_2
      linarith only [hR_expr, hpr_lt, h2le]
    have hk_ub : 2 * k ≤ p ^ (5 * t) := by
      have h1 : k ≤ p ^ (2 * t + r) * p ^ (2 * t) := by
        rw [hD.2.1]
        have ha : p ^ (2 * t + r) - p ^ (2 * t) + p ^ r ≤ p ^ (2 * t + r) := by
          have : p ^ r ≤ p ^ (2 * t) := hpr_le
          omega
        exact Nat.mul_le_mul ha (Nat.sub_le _ _)
      have h2 : 2 * (p ^ (2 * t + r) * p ^ (2 * t)) ≤ p ^ (5 * t) := by
        have hmul : 2 * (p ^ (2 * t + r) * p ^ (2 * t)) ≤ p * p ^ (2 * t + r) * p ^ (2 * t) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp) |> fun h ↦ by
            simpa [mul_assoc] using h
        have hmul2 : p * p ^ (2 * t + r) * p ^ (2 * t) ≤ p ^ (3 * t) * p ^ (2 * t) :=
          Nat.mul_le_mul_right _ hp2tr_mul
        have hpow5eq : p ^ (3 * t) * p ^ (2 * t) = p ^ (5 * t) := by
          rw [← pow_add]; congr 1; omega
        exact hmul.trans (hmul2.trans_eq hpow5eq)
      omega
    have hk_4ub : 4 * (k : ℤ) < (p : ℤ) ^ (6 * t) := by
      have h1 : 4 * (k : ℤ) ≤ 2 * (p : ℤ) ^ (5 * t) := by
        exact_mod_cast (by omega : 4 * k ≤ 2 * p ^ (5 * t))
      have h2 : (4 : ℤ) ≤ (p : ℤ) ^ t := by exact_mod_cast hpt4
      have hpow6 : (p : ℤ) ^ (6 * t) = (p : ℤ) ^ t * (p : ℤ) ^ (5 * t) := by
        rw [← pow_add]; congr 1; omega
      have hpos5 : (0 : ℤ) < (p : ℤ) ^ (5 * t) := by positivity
      have hmul4 : 4 * (p : ℤ) ^ (5 * t) ≤ (p : ℤ) ^ (6 * t) := by
        rw [hpow6]
        exact mul_le_mul_of_nonneg_right h2 hpos5.le
      linarith only [h1, hpos5, hmul4]
    have h4k_lb : (p : ℤ) ^ (6 * t) < 4 * (k : ℤ) := by
      have hpow6 : (p : ℤ) ^ (6 * t) = (p : ℤ) ^ (3 * t) * (p : ℤ) ^ (3 * t) := by
        rw [← pow_add]; congr 1; omega
      have hpos3 : (0 : ℤ) < (p : ℤ) ^ (3 * t) := by positivity
      nlinarith only [hk_eq, h4R, hpos3, hpow6]
    exact absurd (h4k_lb.trans hk_4ub) (lt_irrefl _)
  · exact heq
  · have h1 : 2 * p ^ (3 * t) ≤ p ^ (2 * t + r) := by
      have hle1 : p ^ (3 * t + 1) ≤ p ^ (2 * t + r) := Nat.pow_le_pow_right hp1 (by omega)
      have hle2 : 2 * p ^ (3 * t) ≤ p * p ^ (3 * t) := Nat.mul_le_mul_right _ hp
      rw [← pow_succ'] at hle2
      exact hle2.trans hle1
    have h2 : 2 * p ^ (2 * t) ≤ p ^ (3 * t) := by
      have hle1 : p ^ (2 * t + 1) ≤ p ^ (3 * t) := Nat.pow_le_pow_right hp1 (by omega)
      have hle2 : 2 * p ^ (2 * t) ≤ p * p ^ (2 * t) := Nat.mul_le_mul_right _ hp
      rw [← pow_succ'] at hle2
      exact hle2.trans hle1
    have hpr_pos : (0 : ℤ) < (p : ℤ) ^ r := by positivity
    have hnegR : (2 : ℤ) * R < 0 := by
      have h1Z : 2 * (p : ℤ) ^ (3 * t) ≤ (p : ℤ) ^ (2 * t + r) := by exact_mod_cast h1
      have h2Z : 2 * (p : ℤ) ^ (2 * t) ≤ (p : ℤ) ^ (3 * t) := by exact_mod_cast h2
      linarith only [hR_expr, h1Z, h2Z, hpr_pos]
    have hnnR : (0 : ℤ) ≤ 2 * (R : ℤ) := by positivity
    linarith only [hnegR, hnnR]

end ExistenceAndNLS

end Papers.arxiv_2311_00512

end
