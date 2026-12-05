module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.BCHQuantumFamily
public import Papers.arxiv_2312_06504.LengthTwentyOneCode
public import Papers.arxiv_2312_06504.ProductQuantumCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Explicit Codes in `Example \ref{EX:2}` and Section 4.3 (`n = 39`)

This module formalizes the concrete codes and constructions in `Example \ref{EX:2}` (Section 4.2)
and the length-`39` example in Section 4.3 of `arXiv:2312.06504v1`:

* **Length-`5` non-degenerate `[[5, 1, 3]]₂` code** (`example_five_omega_code`): the splitting
  `(Z(10), Z(1), Z(7))` of `Ω_ω` modulo `15` yields a non-degenerate `[[5, 1, 3]]₂` code with
  `d(C) = d_o(C) = 3`.
* **`Example \ref{EX:2}` Parts (1)–(3)** (`example_EX2_part1`, `example_EX2_part2`,
  `example_EX2_part3`): extending the length-`21` (`LengthTwentyOneCode`) and length-`5` splittings
  produces a degenerate `[[105, 3, 18]]₂` code; extending length-`105` and length-`5` produces a
  degenerate `[[525, 3, 54]]₂` code; and preimage lifting by `m = 3 ^ j` (`j : ℕ`, generalizing
  `j ≥ 1`) produces a non-degenerate `[[21 * 3 ^ j, 3 ^ (j + 1), 6]]₂` code.
* **Section 4.3 length-`39` codes** (`example_length_39_codes`): the splitting of `Ω_ω` modulo
  `117` gives a `[[39, 3, d_o(C)]]₂` code with `5 ≤ d(C) ≤ d_o(C)` (`13 ≤ d_o(C)^2`) and a
  lengthened `[[42, 0, d]]₂` code with `Even d` and `6 ≤ d`.

## Main declarations

* `Papers.arxiv_2312_06504.example_five_omega_code`
* `Papers.arxiv_2312_06504.example_EX2_part1`
* `Papers.arxiv_2312_06504.example_EX2_part2`
* `Papers.arxiv_2312_06504.example_EX2_part3`
* `Papers.arxiv_2312_06504.example_length_39_codes`

## Source correspondence

* Section 4.2: `Example \ref{EX:2}` Parts (1), (2), (3) (the source prints `(2)` on both the first
  and second items of `Example \ref{EX:2}`).
* Section 4.3: `n = 39` `ω`-constacyclic quantum codes `[[39, 3, d_o(C)]]₂` and `[[42, 0, d]]₂`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Length-`5` Non-Degenerate `[[5, 1, 3]]₂` Code -/

section LengthFiveCode

/-- The `μ_{-2}`-splitting `(Z(10), Z(1), Z(7))` of `Ω_ω` modulo `15` yields a non-degenerate
`[[5, 1, 3]]₂` binary quantum stabilizer code (`d(C) = d_o(C) = 3`). -/
theorem example_five_omega_code
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {α : K} (hα : IsConstacyclicRoot 5 omegaUnit α) :
    let X : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 10
    let S₁ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 1
    let S₂ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 7
    ∃ (hsp : IsSplitting 5 omegaUnit X S₁ S₂ (-2)),
      X.card = 1 ∧
      let C := cyclicCodeOfGenPoly 5 (genPolyOfSet (by decide : 0 < 5) omegaUnit hα hsp.isUnion_S₁)
      let hC : IsHermitianDualContaining C :=
        duadicCode_hermitianDualContaining ⟨2, rfl⟩ omegaUnit hsp hα
      let Q := crssStabilizerCode hC
      TauCeti.IsConstacyclicCode omegaUnit C ∧
      Q.logicalDim = 1 ∧
      Q.minDist = 3 ∧
      (let _ := Classical.decEq GF4; (C : Set (Fin 5 → GF4)).hammingMinDist) = 3 ∧
      ¬ Q.IsDegenerate := by
  classical
  have hn5 : Odd 5 := ⟨2, rfl⟩
  have : NeZero (orderOf omegaUnit * 5) := neZero_orderOf_mul hn5.pos omegaUnit
  let X : Finset (ZMod (orderOf omegaUnit * 5)) := cyclotomicCoset4 (orderOf omegaUnit * 5) 10
  let S₁ : Finset (ZMod (orderOf omegaUnit * 5)) := cyclotomicCoset4 (orderOf omegaUnit * 5) 1
  let S₂ : Finset (ZMod (orderOf omegaUnit * 5)) := cyclotomicCoset4 (orderOf omegaUnit * 5) 7
  have hsp : IsSplitting 5 omegaUnit X S₁ S₂ (-2) :=
    not_isPermutationEquivalent_duadic_omega_five.{0}.choose
  have hX_eq : X = {(10 : ZMod (orderOf omegaUnit * 5))} := by
    have h10 : (10 : ZMod (orderOf omegaUnit * 5)) * 4 = 10 := by
      have haux : ∀ t : ℕ, t = 3 → (10 : ZMod (t * 5)) * 4 = 10 := fun t ht ↦ by subst ht; decide
      exact haux (orderOf omegaUnit) orderOf_omegaUnit
    have hpow : ∀ k : ℕ, (10 : ZMod (orderOf omegaUnit * 5)) * 4 ^ k = 10 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, h10]
    have hX_def : X = cyclotomicCoset4 (orderOf omegaUnit * 5) 10 := rfl
    rw [hX_def, cyclotomicCoset4_def]
    ext y
    rw [ZMod.mem_cyclotomicCoset, Finset.mem_singleton]
    exact ⟨by rintro ⟨k, rfl⟩; exact hpow k, by rintro rfl; exact ⟨0, by simp⟩⟩
  have hX_card : X.card = 1 := by rw [hX_eq, Finset.card_singleton]
  have hS₁_card : S₁.card = 2 := by
    have hS₂_card : S₂.card = S₁.card := by
      rw [← hsp.map_S₁,
        Finset.card_image_of_injective _ (multiplier_negTwo_injective hn5 omegaUnit)]
    have hsum : X.card + S₁.card + S₂.card = 5 := by
      rw [← Finset.card_union_of_disjoint hsp.disjoint_XS₁,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hsp.disjoint_XS₂, hsp.disjoint_S₁S₂⟩),
        hsp.union_eq, card_omegaSet hn5.pos omegaUnit]
    omega
  let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
  let g₁ := genPolyOfSet hn5.pos omegaUnit hα hsp.isUnion_S₁
  let C := cyclicCodeOfGenPoly 5 g₁
  let D := cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hα hS₁X)
  have hC : IsHermitianDualContaining C :=
    duadicCode_hermitianDualContaining hn5 omegaUnit hsp hα
  have hS₁_sub : S₁ ⊆ omegaSet 5 (orderOf omegaUnit) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_consta : TauCeti.IsConstacyclicCode omegaUnit C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn5.pos omegaUnit hα hS₁_sub hsp.isUnion_S₁)
  have hT2 := duadicCode_properties hn5 omegaUnit hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, _, _⟩, _⟩
  obtain ⟨hD_dual, _, _⟩ := hdual rfl
  change hermitianDual D = C at hD_dual
  have hC_dual_eq : hermitianDual C = D := by rw [← hD_dual, hermitianDual_hermitianDual]
  have hD_le_C : D ≤ C := hC_dual_eq ▸ hC
  have hD_ne_C : D ≠ C := fun heq ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 5) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim, hX_card] at hdim
    omega
  have hQ_dim : (crssStabilizerCode hC).logicalDim = 1 := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hX_card]
  have h3_le_dC : 3 ≤ (C : Set (Fin 5 → GF4)).hammingMinDist := by
    refine duadic_bch_lower hn5 omegaUnit hα hS₁_sub hsp.isUnion_S₁ (by omega) (by decide) ⟨1, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    have haux : ∀ t : ℕ, t = 3 →
        ((1 + (j : ℤ) * (t : ℤ) : ℤ) : ZMod (t * 5)) ∈ cyclotomicCoset4 (t * 5) 1 := by
      intro t ht; subst ht
      rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
      interval_cases j
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have hg₁_deg : g₁.natDegree = 2 := by rw [natDegree_genPolyOfSet, hS₁_card]
  have hg₁_mon : g₁.Monic := monic_genPolyOfSet hn5.pos omegaUnit hα hsp.isUnion_S₁
  let w : Fin 5 → GF4 := polyToCodeword 5 g₁
  have hw_poly : codewordToPoly w = g₁ :=
    codewordToPoly_polyToCodeword_of_degree_lt (by
      rw [Polynomial.degree_eq_natDegree hg₁_mon.ne_zero, hg₁_deg]; decide)
  have hw_mem : w ∈ C := by
    change w ∈ cyclicCodeOfGenPoly 5 g₁
    rw [mem_cyclicCodeOfGenPoly, hw_poly]
  have hw_not_D : w ∉ D := by
    intro hwD
    have hwD' : w ∈ cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hα hS₁X) := hwD
    rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn5 omegaUnit hα, hw_poly] at hwD'
    have h10_X : (10 : ZMod (orderOf omegaUnit * 5)) ∈ X := by
      rw [hX_eq]; exact Finset.mem_singleton_self _
    have h10_in : (10 : ZMod (orderOf omegaUnit * 5)) ∈ S₁ ∪ X := Finset.mem_union_right _ h10_X
    have h10_def : (10 : ZMod (orderOf omegaUnit * 5)) ∈ definingSet 5 omegaUnit α g₁ := by
      rw [mem_definingSet_iff]
      refine ⟨?_, hwD' 10 h10_in⟩
      rw [← hsp.union_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ h10_X)
    rw [definingSet_genPolyOfSet hn5.pos omegaUnit hα hS₁_sub hsp.isUnion_S₁] at h10_def
    exact Finset.disjoint_left.mp hsp.disjoint_XS₁ h10_X h10_def
  have hw_wt : hammingNorm w ≤ 3 := by
    change (Finset.univ.filter fun i : Fin 5 ↦ w i ≠ 0).card ≤ 3
    have hsub : Finset.univ.filter (fun i : Fin 5 ↦ w i ≠ 0) ⊆ ({0, 1, 2} : Finset (Fin 5)) := by
      intro i hi
      have hne : g₁.coeff i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hle : i.1 ≤ 2 := hg₁_deg ▸ Polynomial.le_natDegree_of_ne_zero hne
      fin_cases i <;> simp at hle ⊢
    exact (Finset.card_le_card hsub).trans (by decide)
  have hdo_le : oddLikeMinWeight C D ≤ 3 := by
    rw [oddLikeMinWeight_def]
    exact (Nat.sInf_le (s := {d : ℕ | ∃ c ∈ C, c ∉ D ∧ hammingNorm c = d})
      ⟨w, hw_mem, hw_not_D, rfl⟩).trans hw_wt
  have hdC_le_do := hammingMinDist_le_oddLikeMinWeight hD_le_C hD_ne_C
  dsimp only at hdC_le_do
  have hdC_eq : (C : Set (Fin 5 → GF4)).hammingMinDist = 3 := by omega
  have hdo_eq : oddLikeMinWeight C D = 3 := by omega
  have hQ_dist : (crssStabilizerCode hC).minDist = 3 := by
    rw [minDist_crssStabilizerCode_of_ne hC (hC_dual_eq ▸ hD_ne_C),
      hC_dual_eq, ← oddLikeMinWeight_def]
    exact hdo_eq
  have hndeg : ¬ (crssStabilizerCode hC).IsDegenerate :=
    (hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate hC hC_dual_eq hD_ne_C).mp
      (hdC_eq.trans hdo_eq.symm)
  exact ⟨hsp, hX_card, hC_consta, hQ_dim, hQ_dist, hdC_eq, hndeg⟩

end LengthFiveCode

/-! ### `Example \ref{EX:2}` Parts (1), (2), and (3) -/

section ExampleEX2

private lemma duadic_minDist_eq_oddLike {m : ℕ} (hm : Odd m) (a : GF4ˣ)
    {A₀ A₁ A₂ : Finset (ZMod (orderOf a * m))} (hA : IsSplitting m a A₀ A₁ A₂ (-2))
    (hA₀_le : A₀.card ≤ m)
    (hA₀_ne : A₀.card ≠ 0)
    {L : Type*} [Field L] [Algebra GF4 L] [Algebra.IsAlgebraic GF4 L]
    {γ : L} (hγ : IsConstacyclicRoot m a γ) :
    let hA₁₀ := isCyclotomicUnion_union hA.isUnion_S₁ hA.isUnion_X
    let CA := cyclicCodeOfGenPoly m (genPolyOfSet hm.pos a hγ hA.isUnion_S₁)
    let DA := cyclicCodeOfGenPoly m (genPolyOfSet hm.pos a hγ hA₁₀)
    let hCA : IsHermitianDualContaining CA := duadicCode_hermitianDualContaining hm a hA hγ
    hermitianDual CA = DA ∧ DA ≠ CA ∧
    (crssStabilizerCode hCA).minDist = oddLikeMinWeight CA DA := by
  intro hA₁₀ CA DA hCA
  have hT2 := duadicCode_properties hm a hA hγ
  rcases hT2 with ⟨_, ⟨hCA_dim, _, hDA_dim, _⟩, _, ⟨hdual, _, _⟩, _⟩
  obtain ⟨hDA_dual, _, _⟩ := hdual rfl
  change hermitianDual DA = CA at hDA_dual
  have hCA_dual : hermitianDual CA = DA := by rw [← hDA_dual, hermitianDual_hermitianDual]
  have hDA_ne : DA ≠ CA := fun heq ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin m) ↦ Module.finrank GF4 M) heq
    rw [hDA_dim, hCA_dim] at hdim
    omega
  have hdist : (crssStabilizerCode hCA).minDist = oddLikeMinWeight CA DA := by
    rw [minDist_crssStabilizerCode_of_ne hCA (hCA_dual ▸ hDA_ne), hCA_dual, oddLikeMinWeight_def]
  exact ⟨hCA_dual, hDA_ne, hdist⟩

private lemma extSplit_with_five_omega_degenerate {n₁ d₁ : ℕ}
    (hn₁ : Odd n₁) (hd₁ : 2 ≤ d₁)
    {T₀ T₁ T₂ : Finset (ZMod (orderOf omegaUnit * n₁))}
    (hT : IsSplitting n₁ omegaUnit T₀ T₁ T₂ (-2)) (hT₀_card : T₀.card = 3)
    (hQ₁_props : ∀ {K₁ : Type} [Field K₁] [Algebra GF4 K₁] [Algebra.IsAlgebraic GF4 K₁]
      {α₁ : K₁} (hα₁ : IsConstacyclicRoot n₁ omegaUnit α₁),
      let C₁ := cyclicCodeOfGenPoly n₁ (genPolyOfSet hn₁.pos omegaUnit hα₁ hT.isUnion_S₁)
      let hC₁ : IsHermitianDualContaining C₁ :=
        duadicCode_hermitianDualContaining hn₁ omegaUnit hT hα₁
      (crssStabilizerCode hC₁).minDist = d₁) :
    let U₁ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 1
    let U₂ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 7
    let S₀ := extSplitX n₁ 5 omegaUnit T₀
    let S₁ := extSplitSet n₁ 5 omegaUnit T₁ U₁
    let S₂ := extSplitSet n₁ 5 omegaUnit T₂ U₂
    ∃ (hS : IsSplitting (n₁ * 5) omegaUnit S₀ S₁ S₂ (-2)),
      S₀.card = 3 ∧
      ∀ {K : Type} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
        {α : K} (hα : IsConstacyclicRoot (n₁ * 5) omegaUnit α),
        let C := cyclicCodeOfGenPoly (n₁ * 5)
          (genPolyOfSet (Nat.mul_pos hn₁.pos (by decide)) omegaUnit hα hS.isUnion_S₁)
        let hC : IsHermitianDualContaining C :=
          duadicCode_hermitianDualContaining (hn₁.mul ⟨2, rfl⟩) omegaUnit hS hα
        let Q := crssStabilizerCode hC
        TauCeti.IsConstacyclicCode omegaUnit C ∧
        Q.HasParameters (n₁ * 5) 3 (d₁ * 3) ∧
        Q.IsDegenerate := by
  classical
  have hn5 : Odd 5 := ⟨2, rfl⟩
  have hn_odd : Odd (n₁ * 5) := hn₁.mul hn5
  obtain ⟨K₅, _, _, _, α₅, hα₅⟩ := isPrimitiveRoot_constacyclic_exists 5 hn5 omegaUnit
  obtain ⟨hU, hU₀_card, _⟩ := example_five_omega_code hα₅
  obtain ⟨hS, hS₀_card, _, _⟩ :=
    extSplit_isSplitting_of_card_eq_one hn₁ hn5 omegaUnit (Or.inl hT) hU hU₀_card
  refine ⟨hS, hS₀_card.trans hT₀_card, fun {K} _ _ _ {α} hα ↦ ?_⟩
  let hS₁₀ := isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X
  let C := cyclicCodeOfGenPoly (n₁ * 5) (genPolyOfSet hn_odd.pos omegaUnit hα hS.isUnion_S₁)
  let D := cyclicCodeOfGenPoly (n₁ * 5) (genPolyOfSet hn_odd.pos omegaUnit hα hS₁₀)
  have hC : IsHermitianDualContaining C :=
    duadicCode_hermitianDualContaining hn_odd omegaUnit hS hα
  have hS₁_sub : extSplitSet n₁ 5 omegaUnit T₁ (cyclotomicCoset4 (orderOf omegaUnit * 5) 1) ⊆
      omegaSet (n₁ * 5) (orderOf omegaUnit) := by
    rw [← hS.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have : NeZero (n₁ * 5) := ⟨hn_odd.pos.ne'⟩
  have hC_consta : TauCeti.IsConstacyclicCode omegaUnit C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn_odd.pos omegaUnit hα hS₁_sub hS.isUnion_S₁)
  have hS₀_3 : (extSplitX n₁ 5 omegaUnit T₀).card = 3 := hS₀_card.trans hT₀_card
  have h3_le : 3 ≤ n₁ * 5 := by
    calc 3 = (extSplitX n₁ 5 omegaUnit T₀).card := hS₀_3.symm
      _ ≤ (omegaSet (n₁ * 5) (orderOf omegaUnit)).card := Finset.card_le_card (by
          rw [← hS.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      _ = n₁ * 5 := card_omegaSet hn_odd.pos omegaUnit
  have hS₀_le : (extSplitX n₁ 5 omegaUnit T₀).card ≤ n₁ * 5 := hS₀_3 ▸ h3_le
  have hS₀_ne : (extSplitX n₁ 5 omegaUnit T₀).card ≠ 0 := by omega
  obtain ⟨hC_dual_eq, _, hQ_dist'⟩ :=
    duadic_minDist_eq_oddLike hn_odd omegaUnit hS hS₀_le hS₀_ne hα
  have hC_dim := (duadicCode_properties hn_odd omegaUnit hS hα).2.1.1
  have hQ_dim : (crssStabilizerCode hC).logicalDim = 3 := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hS₀_3]
    obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (hn_odd.add_odd (by decide : Odd 3))
    omega
  let hβ₁ := isConstacyclicRoot_pow_right hn5.pos hα
  let hβ₅ := isConstacyclicRoot_pow_left hn₁.pos hα
  obtain ⟨_, _, _, _, hQ₅_dist, _, hndeg₅⟩ := example_five_omega_code hβ₅
  have hU₀_le : (cyclotomicCoset4 (orderOf omegaUnit * 5) 10).card ≤ 5 := by omega
  have hU₀_ne : (cyclotomicCoset4 (orderOf omegaUnit * 5) 10).card ≠ 0 := by omega
  obtain ⟨hC₅_dual, hD₅_ne, hQ₅_eq_do⟩ :=
    duadic_minDist_eq_oddLike hn5 omegaUnit hU hU₀_le hU₀_ne hβ₅
  have hndeg₅' :
      (cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hβ₅ hU.isUnion_S₁) :
          Set (Fin 5 → GF4)).hammingMinDist =
        oddLikeMinWeight
          (cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hβ₅ hU.isUnion_S₁))
          (cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hβ₅
            (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X))) :=
    (hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate _ hC₅_dual hD₅_ne).mpr hndeg₅
  have hT31 := oddLikeMinDist_extSplit_eq hn₁ hn5 omegaUnit hT hU hU₀_card hα hndeg₅'
  have hT₀_le : T₀.card ≤ n₁ := by
    calc T₀.card ≤ (omegaSet n₁ (orderOf omegaUnit)).card := Finset.card_le_card (by
          rw [← hT.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
      _ = n₁ := card_omegaSet hn₁.pos omegaUnit
  have hT₀_ne : T₀.card ≠ 0 := by omega
  obtain ⟨_, _, hQ₁_eq_do⟩ := duadic_minDist_eq_oddLike hn₁ omegaUnit hT hT₀_le hT₀_ne hβ₁
  have hQ_dist : (crssStabilizerCode hC).minDist = d₁ * 3 := by
    rw [hQ_dist', hT31, ← hQ₁_eq_do, hQ₁_props hβ₁, ← hQ₅_eq_do, hQ₅_dist]
  have hQ_deg : (crssStabilizerCode hC).IsDegenerate := by
    have hT5 := extSplit_evenLike_weight_preserve_negTwo hn₁ hn5 omegaUnit hT.union_eq hU hS hα
    let hS₀₁ := isCyclotomicUnion_union hS.isUnion_X hS.isUnion_S₁
    let hU₀₁ := isCyclotomicUnion_union hU.isUnion_X hU.isUnion_S₁
    let D' := cyclicCodeOfGenPoly (n₁ * 5) (genPolyOfSet hn_odd.pos omegaUnit hα hS₀₁)
    let D₅ := cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hβ₅ hU₀₁)
    have hDD' : D = D' := by
      dsimp only [D, D']; congr 1
      apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
      rw [map_genPolyOfSet, map_genPolyOfSet, Finset.union_comm]
    have hD₅_ne' : D₅ ≠ ⊥ := fun hbot ↦ by
      have hD₅_dim := (duadicCode_properties hn5 omegaUnit hU hβ₅).2.1.2.2.1
      have hdim := congrArg (fun M : LinearCode GF4 (Fin 5) ↦ Module.finrank GF4 M) hbot
      have hD₅_eq : D₅ = cyclicCodeOfGenPoly 5 (genPolyOfSet hn5.pos omegaUnit hβ₅
          (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X)) := by
        dsimp only [D₅]; congr 1
        apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
        rw [map_genPolyOfSet, map_genPolyOfSet, Finset.union_comm]
      rw [hD₅_eq, hD₅_dim, hU₀_card, finrank_bot] at hdim
      omega
    have hD₅_add : D₅.toAddSubgroup ≠ ⊥ := fun h ↦ hD₅_ne' (Submodule.toAddSubgroup_injective h)
    obtain ⟨w₅, hw₅_mem, hw₅_ne, hw₅_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hD₅_add
    obtain ⟨hw_exp_mem, hw_exp_wt⟩ := hT5.1 w₅ hw₅_mem
    have hw_exp_ne : expandCodeword n₁ 5 w₅ ≠ 0 := by
      intro h0
      have hw0 : hammingNorm (expandCodeword n₁ 5 w₅) = hammingNorm w₅ := hw_exp_wt
      rw [h0, hammingNorm_zero] at hw0
      exact hw₅_ne (hammingNorm_eq_zero.mp hw0.symm)
    have hw_lt : hammingNorm (expandCodeword n₁ 5 w₅) < (crssStabilizerCode hC).minDist := by
      have h5_lt : (D₅ : Set (Fin 5 → GF4)).hammingMinDist < 5 := hT5.2.2
      have h5_le : 5 < d₁ * 3 := by omega
      have hwt_eq : hammingNorm (expandCodeword n₁ 5 w₅) =
          (D₅ : Set (Fin 5 → GF4)).hammingMinDist := hw_exp_wt.trans hw₅_wt
      rw [hQ_dist]
      omega
    rw [isDegenerate_crssStabilizerCode_iff hC, hC_dual_eq.trans hDD']
    exact ⟨expandCodeword n₁ 5 w₅, hw_exp_mem, hw_exp_ne, hw_lt⟩
  exact ⟨hC_consta, ⟨rfl, hQ_dim, hQ_dist⟩, hQ_deg⟩

/-- **`Example \ref{EX:2}` Part (1)**: Extending the non-degenerate `[[21, 3, 6]]₂` splitting and
the non-degenerate `[[5, 1, 3]]₂` splitting yields a degenerate `[[105, 3, 18]]₂` binary quantum
code derived from an `ω`-constacyclic duadic code. -/
theorem example_EX2_part1 :
    ∃ (C : LinearCode GF4 (Fin 105)) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode omegaUnit C ∧
      (crssStabilizerCode hC).HasParameters 105 3 18 ∧
      (crssStabilizerCode hC).IsDegenerate := by
  classical
  have h21_sp := example_twentyone_omega_splitting.1
  have h21_card := example_twentyone_omega_splitting.2
  have h5_odd : Odd (21 * 5) := ⟨52, rfl⟩
  obtain ⟨_, _, hres⟩ := extSplit_with_five_omega_degenerate ⟨10, rfl⟩ (by decide : 2 ≤ 6)
    h21_sp h21_card (fun hα₁ ↦ (example_twentyone_omega_code hα₁).2.2.1)
  obtain ⟨K, _, _, _, α, hα⟩ := isPrimitiveRoot_constacyclic_exists (21 * 5) h5_odd omegaUnit
  obtain ⟨hconst, hparams, hdeg⟩ := hres hα
  exact ⟨_, _, hconst, hparams, hdeg⟩

/-- **`Example \ref{EX:2}` Part (2)**: Extending the length-`105` splitting from Part (1) with
the length-`5` splitting yields a degenerate `[[525, 3, 54]]₂` binary quantum code derived from an
`ω`-constacyclic duadic code. -/
theorem example_EX2_part2 :
    ∃ (C : LinearCode GF4 (Fin 525)) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode omegaUnit C ∧
      (crssStabilizerCode hC).HasParameters 525 3 54 ∧
      (crssStabilizerCode hC).IsDegenerate := by
  classical
  have h21_sp := example_twentyone_omega_splitting.1
  have h21_card := example_twentyone_omega_splitting.2
  obtain ⟨hS105, hcard105, hres105⟩ := extSplit_with_five_omega_degenerate ⟨10, rfl⟩
    (by decide : 2 ≤ 6) h21_sp h21_card (fun hα₁ ↦ (example_twentyone_omega_code hα₁).2.2.1)
  obtain ⟨_, _, hres525⟩ := extSplit_with_five_omega_degenerate ⟨52, rfl⟩
    (by decide : 2 ≤ 18) hS105 hcard105 (fun hα₁ ↦ (hres105 hα₁).2.1.2.2)
  obtain ⟨K, _, _, _, α, hα⟩ := isPrimitiveRoot_constacyclic_exists (105 * 5) ⟨262, rfl⟩ omegaUnit
  obtain ⟨hconst, hparams, hdeg⟩ := hres525 hα
  exact ⟨_, _, hconst, hparams, hdeg⟩

private lemma transport_quantum_code {m n : ℕ} (hmn : m = n) (a : GF4ˣ)
    {C : LinearCode GF4 (Fin m)} (hC : IsHermitianDualContaining C)
    (hconst : TauCeti.IsConstacyclicCode a C)
    {k d dc : ℕ} (hdim : (crssStabilizerCode hC).logicalDim = k)
    (hdist : (crssStabilizerCode hC).minDist = d)
    (hdc : (let _ := Classical.decEq GF4; (C : Set (Fin m → GF4)).hammingMinDist) = dc)
    (hndeg : ¬ (crssStabilizerCode hC).IsDegenerate) :
    ∃ (C' : LinearCode GF4 (Fin n)) (hC' : IsHermitianDualContaining C'),
      TauCeti.IsConstacyclicCode a C' ∧
      (crssStabilizerCode hC').HasParameters n k d ∧
      (let _ := Classical.decEq GF4; (C' : Set (Fin n → GF4)).hammingMinDist) = dc ∧
      ¬ (crssStabilizerCode hC').IsDegenerate := by
  subst hmn
  exact ⟨C, hC, hconst, ⟨rfl, hdim, hdist⟩, hdc, hndeg⟩

/-- **`Example \ref{EX:2}` Part (3)** (generalized to all `j : ℕ`): Applying the preimage lift with
`m = 3 ^ j` to the non-degenerate `[[21, 3, 6]]₂` splitting yields a non-degenerate
`[[21 * 3 ^ j, 3 ^ (j + 1), 6]]₂` binary quantum code derived from an `ω`-constacyclic duadic
code (`j = 0` recovers `[[21, 3, 6]]₂`, and `j ≥ 1` produces the higher-dimension family). -/
theorem example_EX2_part3 (j : ℕ) :
    ∃ (C : LinearCode GF4 (Fin (21 * 3 ^ j))) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode omegaUnit C ∧
      (crssStabilizerCode hC).HasParameters (21 * 3 ^ j) (3 ^ (j + 1)) 6 ∧
      (let _ := Classical.decEq GF4;
        (C : Set (Fin (21 * 3 ^ j) → GF4)).hammingMinDist) = 6 ∧
      ¬ (crssStabilizerCode hC).IsDegenerate := by
  classical
  have hm_odd : Odd (3 ^ j) := (by decide : Odd 3).pow
  have hn21 : Odd 21 := ⟨10, rfl⟩
  have hsp21 := example_twentyone_omega_splitting.1
  have hcard21 := example_twentyone_omega_splitting.2
  have hjm := exists_dvd_two_pow_odd_add_one_of_three_pow omegaUnit j
  obtain ⟨K₂, _, _, _, α₂, hα₂⟩ := isPrimitiveRoot_constacyclic_exists 21 hn21 omegaUnit
  obtain ⟨_, _, h21_dist, h21_dc, h21_ndeg⟩ := example_twentyone_omega_code hα₂
  obtain ⟨C, hC, hconst, hdim, hdist, hdc, hdeg_iff⟩ :=
    preimageLift_quantumCode_params hm_odd hn21 omegaUnit hsp21 hjm hα₂
  have hdim' : (crssStabilizerCode hC).logicalDim = 3 ^ (j + 1) := by
    rw [hdim, hcard21, ← pow_succ]
  have hdist' : (crssStabilizerCode hC).minDist = 6 := hdist.trans h21_dist
  have hndeg' : ¬ (crssStabilizerCode hC).IsDegenerate := by rwa [hdeg_iff]
  exact transport_quantum_code (Nat.mul_comm (3 ^ j) 21) omegaUnit hC hconst hdim' hdist'
    (hdc.trans h21_dc) hndeg'

end ExampleEX2

/-! ### Section 4.3: Length-`39` `ω`-Constacyclic Quantum Codes -/

section LengthThirtyNine

/-- **Section 4.3 (`n = 39`, `a = ω`)**: From `example_length_39_splitting`, Theorem `\ref{T:3}`
yields:
1. An `ω`-constacyclic duadic code `C` of length `39` (`E = C ∩ C'` with `13 ≤ d(E)`) whose
   binary quantum stabilizer code `Q₁` has parameters `[[39, 3, d_o(C)]]₂` with
   `5 ≤ d(C) ≤ d_o(C)` and `13 ≤ d_o(C) ^ 2`.
2. A lengthened binary stabilizer code `Q₂` with parameters `[[42, 0, d]]₂` where `Even d` and
   `6 ≤ d`. -/
theorem example_length_39_codes :
    ∃ (C D E : LinearCode GF4 (Fin 39)) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode omegaUnit C ∧
      let Q₁ := crssStabilizerCode hC
      Q₁.logicalDim = 3 ∧
      Q₁.minDist = oddLikeMinWeight C D ∧
      5 ≤ (let _ := Classical.decEq GF4; (C : Set (Fin 39 → GF4)).hammingMinDist) ∧
      (let _ := Classical.decEq GF4; (C : Set (Fin 39 → GF4)).hammingMinDist) ≤ Q₁.minDist ∧
      13 ≤ (let _ := Classical.decEq GF4; (E : Set (Fin 39 → GF4)).hammingMinDist) ∧
      13 ≤ Q₁.minDist ^ 2 ∧
      ∃ Q₂ : BinaryStabilizerCode 42,
        Q₂.logicalDim = 0 ∧ Even Q₂.minDist ∧ 6 ≤ Q₂.minDist := by
  classical
  have hn39 : Odd 39 := ⟨19, rfl⟩
  let X₃₉ : Finset (ZMod (orderOf omegaUnit * 39)) :=
    cyclotomicCoset4 (orderOf omegaUnit * 39) 13
  let S₁₃₉ : Finset (ZMod (orderOf omegaUnit * 39)) :=
    cyclotomicCoset4 (orderOf omegaUnit * 39) 1 ∪
      cyclotomicCoset4 (orderOf omegaUnit * 39) 7 ∪
      cyclotomicCoset4 (orderOf omegaUnit * 39) 19
  let S₂₃₉ : Finset (ZMod (orderOf omegaUnit * 39)) :=
    cyclotomicCoset4 (orderOf omegaUnit * 39) 10 ∪
      cyclotomicCoset4 (orderOf omegaUnit * 39) 25 ∪
      cyclotomicCoset4 (orderOf omegaUnit * 39) 58
  have hsp : IsSplitting 39 omegaUnit X₃₉ S₁₃₉ S₂₃₉ (-2) :=
    example_length_39_splitting.1
  have hX_card : X₃₉.card = 3 := example_length_39_splitting.2
  obtain ⟨K, _, _, _, α, hα⟩ := isPrimitiveRoot_constacyclic_exists 39 hn39 omegaUnit
  let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
  let hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
  let C := cyclicCodeOfGenPoly 39 (genPolyOfSet hn39.pos omegaUnit hα hsp.isUnion_S₁)
  let D := cyclicCodeOfGenPoly 39 (genPolyOfSet hn39.pos omegaUnit hα hS₁X)
  let E := cyclicCodeOfGenPoly 39 (genPolyOfSet hn39.pos omegaUnit hα hS₁₂)
  have hC : IsHermitianDualContaining C :=
    duadicCode_hermitianDualContaining hn39 omegaUnit hsp hα
  have hS₁_sub : S₁₃₉ ⊆ omegaSet 39 (orderOf omegaUnit) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hS₁X_sub : S₁₃₉ ∪ X₃₉ ⊆ omegaSet 39 (orderOf omegaUnit) := by
    rw [← hsp.union_eq]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hS₁₂_sub : S₁₃₉ ∪ S₂₃₉ ⊆ omegaSet 39 (orderOf omegaUnit) := by
    rw [union_sdiff_eq_sdiff_of_splitting hsp]; exact Finset.sdiff_subset
  have hC_consta : TauCeti.IsConstacyclicCode omegaUnit C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn39.pos omegaUnit hα hS₁_sub hsp.isUnion_S₁)
  have hT2 := duadicCode_properties hn39 omegaUnit hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, hCE, _⟩, ⟨hsq, _⟩⟩
  obtain ⟨hD_dual, _, _⟩ := hdual rfl
  change hermitianDual D = C at hD_dual
  change C ⊓ _ = E at hCE
  change (↑(C ⊓ _) : Set (Fin 39 → GF4)).hammingMinDist ≤ oddLikeMinWeight C D ^ 2 at hsq
  have hC_dual_eq : hermitianDual C = D := by rw [← hD_dual, hermitianDual_hermitianDual]
  have hD_le_C : D ≤ C := hC_dual_eq ▸ hC
  have hD_ne_C : D ≠ C := fun heq ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin 39) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim, hX_card] at hdim
    omega
  have hQ₁_dim : (crssStabilizerCode hC).logicalDim = 3 := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hX_card]
  have hQ₁_dist : (crssStabilizerCode hC).minDist = oddLikeMinWeight C D := by
    rw [minDist_crssStabilizerCode_of_ne hC (hC_dual_eq ▸ hD_ne_C),
      hC_dual_eq, oddLikeMinWeight_def]
  have hcard_sum : X₃₉.card + S₁₃₉.card + S₂₃₉.card = 39 := by
    rw [← Finset.card_union_of_disjoint hsp.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hsp.disjoint_XS₂, hsp.disjoint_S₁S₂⟩),
      hsp.union_eq, card_omegaSet hn39.pos omegaUnit]
  have hS₁_lt : S₁₃₉.card < 39 := by have := hsp.nonempty_X.card_pos; omega
  have hS₁X_lt : (S₁₃₉ ∪ X₃₉).card < 39 := by
    rw [Finset.card_union_of_disjoint hsp.disjoint_XS₁.symm]
    have hS₂_pos := hsp.nonempty_S₂.card_pos
    omega
  have hS₁₂_lt : (S₁₃₉ ∪ S₂₃₉).card < 39 := by
    rw [Finset.card_union_of_disjoint hsp.disjoint_S₁S₂]
    have hX_pos := hsp.nonempty_X.card_pos
    omega
  have h5_le_dC : 5 ≤ (C : Set (Fin 39 → GF4)).hammingMinDist := by
    refine duadic_bch_lower hn39 omegaUnit hα hS₁_sub hsp.isUnion_S₁ hS₁_lt (by decide) ⟨28, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    have haux : ∀ t : ℕ, t = 3 →
        ((28 + (j : ℤ) * (t : ℤ) : ℤ) : ZMod (t * 39)) ∈
          cyclotomicCoset4 (t * 39) 1 ∪ cyclotomicCoset4 (t * 39) 7 ∪
            cyclotomicCoset4 (t * 39) 19 := by
      intro t ht; subst ht
      have h7_sub : cyclotomicCoset4 (3 * 39) 7 ⊆
          cyclotomicCoset4 (3 * 39) 1 ∪ cyclotomicCoset4 (3 * 39) 7 ∪
            cyclotomicCoset4 (3 * 39) 19 :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have h19_sub : cyclotomicCoset4 (3 * 39) 19 ⊆
          cyclotomicCoset4 (3 * 39) 1 ∪ cyclotomicCoset4 (3 * 39) 7 ∪
            cyclotomicCoset4 (3 * 39) 19 := Finset.subset_union_right
      interval_cases j
      · exact h7_sub (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨1, by decide⟩)
      · exact h7_sub (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨5, by decide⟩)
      · exact h19_sub (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨5, by decide⟩)
      · exact h7_sub (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨4, by decide⟩)
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have h5_le_dD : 5 ≤ (D : Set (Fin 39 → GF4)).hammingMinDist := by
    refine duadic_bch_lower hn39 omegaUnit hα hS₁X_sub hS₁X hS₁X_lt (by decide) ⟨13, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    have haux : ∀ t : ℕ, t = 3 →
        ((13 + (j : ℤ) * (t : ℤ) : ℤ) : ZMod (t * 39)) ∈
          (cyclotomicCoset4 (t * 39) 1 ∪ cyclotomicCoset4 (t * 39) 7 ∪
            cyclotomicCoset4 (t * 39) 19) ∪ cyclotomicCoset4 (t * 39) 13 := by
      intro t ht; subst ht
      interval_cases j
      · exact Finset.mem_union_right _
          (by rw [cyclotomicCoset4_def]; exact ZMod.self_mem_cyclotomicCoset _ _ _)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨2, by decide⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [cyclotomicCoset4_def]; exact ZMod.self_mem_cyclotomicCoset _ _ _))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]; exact ⟨4, by decide⟩)))
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have h13_le_dE : 13 ≤ (E : Set (Fin 39 → GF4)).hammingMinDist := by
    refine duadic_bch_lower hn39 omegaUnit hα hS₁₂_sub hS₁₂ hS₁₂_lt (by decide) ⟨16, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    have h16_mem : ∀ s : ZMod (orderOf omegaUnit * 39),
        s ∈ omegaSet 39 (orderOf omegaUnit) → s ∉ X₃₉ → s ∈ S₁₃₉ ∪ S₂₃₉ := by
      intro s hsO hsX
      rw [← hsp.union_eq, Finset.mem_union, Finset.mem_union] at hsO
      rcases hsO with (h | h) | h
      · exact False.elim (hsX h)
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have haux : ∀ t : ℕ, t = 3 →
        ((16 + (j : ℤ) * (t : ℤ) : ℤ) : ZMod (t * 39)) ∈ omegaSet 39 t ∧
        ((16 + (j : ℤ) * (t : ℤ) : ℤ) : ZMod (t * 39)) ∉ cyclotomicCoset4 (t * 39) 13 := by
      intro t ht; subst ht
      have hX13 : cyclotomicCoset4 (3 * 39) 13 = {13, 52, 91} := by
        refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card fun x hx ↦ ?_)
        · rw [cyclotomicCoset4_def, ZMod.cyclotomicCoset_def, Finset.image_subset_iff]
          intro k _
          have hpow : ∀ n : ℕ, (13 : ZMod (3 * 39)) * 4 ^ n ∈ ({13, 52, 91} : Finset _) :=
            fun n ↦ by
              induction n with
              | zero => decide
              | succ n ih =>
                rw [pow_succ, ← mul_assoc]
                rcases Finset.mem_insert.mp ih with h | h
                · rw [h]; decide
                · rcases Finset.mem_insert.mp h with h | h
                  · rw [h]; decide
                  · rw [Finset.mem_singleton.mp h]; decide
          exact hpow k
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨2, by decide⟩
      have hom : ((16 + (j : ℤ) * (3 : ℤ) : ℤ) : ZMod (3 * 39)) ∈ omegaSet 39 3 := by
        rw [omegaSet_def, Finset.mem_image]
        have hlt : 16 + j * 3 < 3 * 39 := by omega
        refine ⟨5 + j, Finset.mem_range.mpr (by omega), ?_⟩
        apply ZMod.val_injective
        have hcast : ((16 + (j : ℤ) * (3 : ℤ) : ℤ) : ZMod (3 * 39)) =
            (((5 + j) * 3 + 1 : ℕ) : ZMod (3 * 39)) := by push_cast; ring
        rw [hcast]
      refine ⟨hom, ?_⟩
      rw [hX13]
      interval_cases j <;> decide
    obtain ⟨h1, h2⟩ := haux (orderOf omegaUnit) orderOf_omegaUnit
    exact h16_mem _ h1 h2
  have hdC_le_Q₁ : (C : Set (Fin 39 → GF4)).hammingMinDist ≤ (crssStabilizerCode hC).minDist := by
    rw [hQ₁_dist]
    exact hammingMinDist_le_oddLikeMinWeight hD_le_C hD_ne_C
  have h13_le_Q₁_sq : 13 ≤ (crssStabilizerCode hC).minDist ^ 2 := by
    rw [hQ₁_dist]
    exact le_trans h13_le_dE (hCE ▸ hsq)
  obtain ⟨_, Q₂, hQ₂_dim, hQ₂_even, hQ₂_dist⟩ :=
    quantumDuadicCode_of_splitting hn39 omegaUnit hsp hα
  have hQ₂_ge5 : 5 ≤ Q₂.minDist := by
    change min ((D : Set (Fin 39 → GF4)).hammingMinDist)
      ((C : Set (Fin 39 → GF4)).hammingMinDist + 1) ≤ Q₂.minDist at hQ₂_dist
    exact le_trans (le_min h5_le_dD (by omega)) hQ₂_dist
  have hQ₂_ge6 : 6 ≤ Q₂.minDist := by
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hQ₂_even
    omega
  have h39_3 : 39 + X₃₉.card = 42 := by rw [hX_card]
  have ⟨Q₂', hQ₂'_dim, hQ₂'_even, hQ₂'_ge6⟩ :
      ∃ Q₂' : BinaryStabilizerCode 42, Q₂'.logicalDim = 0 ∧ Even Q₂'.minDist ∧ 6 ≤ Q₂'.minDist := by
    have hcast : ∀ n (hn : n = 42) (Q₀ : BinaryStabilizerCode n),
        Q₀.logicalDim = 0 → Even Q₀.minDist → 6 ≤ Q₀.minDist →
        ∃ Q' : BinaryStabilizerCode 42, Q'.logicalDim = 0 ∧ Even Q'.minDist ∧ 6 ≤ Q'.minDist := by
      intro n hn Q₀ hd hev h6; subst hn; exact ⟨Q₀, hd, hev, h6⟩
    exact hcast (39 + X₃₉.card) h39_3 Q₂ hQ₂_dim hQ₂_even hQ₂_ge6
  exact ⟨C, D, E, hC, hC_consta, hQ₁_dim, hQ₁_dist, h5_le_dC, hdC_le_Q₁, h13_le_dE, h13_le_Q₁_sq,
    Q₂', hQ₂'_dim, hQ₂'_even, hQ₂'_ge6⟩

end LengthThirtyNine

end Papers.arxiv_2312_06504
