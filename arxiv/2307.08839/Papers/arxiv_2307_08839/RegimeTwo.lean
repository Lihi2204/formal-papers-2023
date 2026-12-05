module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08839.OneShotBaselines

import Mathlib.Data.Fintype.Pi

/-!
# Multishot Regime II Capacities of the Diamond Network and Families `C_t`, `D_t`

This module formalizes Section 4 of *Multishot Adversarial Network Decoding* (`arXiv:2307.08839v1`),
determining the exact `i`-shot capacities in **Regime II** (Scenario A.2, round-by-round network
coding `F : Fin i → N.NetworkCode A` against an adversary able to choose a fresh set of up to `t`
vulnerable edges in each transmission round):

## Main declarations

* `diamondNet_regimeII_upper_bound`: cardinality upper bound `|C| ≤ (|A| - 1)^i` for every finite
  unambiguous `i`-round outer code `C` on `diamondNet` when `|A| ≥ 2`.
* `maxRoundCodeCard_diamondNet`, `multishotCapacityRegimeII_diamondNet`: exact `i`-round maximum
  code cardinality `(|A| - 1)^i` and Regime II capacity `log_{|A|}(|A| - 1)` of the Diamond
  Network `D = ([1, 2], [1, 1])` for `|A| ≥ 2` and `i ≥ 1` (showing no multishot capacity gain).
* `familyD_regimeII_upper_bound`, `maxRoundCodeCard_familyD`, `multishotCapacityRegimeII_familyD`:
  exact `i`-round maximum code cardinality `|A|^i` and Regime II capacity `1` for family
  `D_t = ([2t, 2t], [1, 1])` (`t ≥ 1`).
* `maxRoundCodeCard_mirroredNet`, `multishotCapacityRegimeII_mirroredNet`: exact `i`-round
  maximum code cardinality `|A|^i` and Regime II capacity `1` for the Mirrored Diamond Network
  `S = ([2, 2], [1, 1])` (`S = D_1`).
* `familyC_regimeII_upper_bound`, `maxRoundCodeCard_familyC`, `multishotCapacityRegimeII_familyC`:
  exact `i`-round maximum code cardinality `|A|^i` and Regime II capacity `1` for family
  `C_t = ([t, t + 1], [t, t])` (`t ≥ 2`).

## Source correspondence

* `main.tex` (`\label{sec:regII}`, Section 4):
  * `main.tex:507-509, 533-550` (Section 4.1): `diamondNet_regimeII_upper_bound`,
    `maxRoundCodeCard_diamondNet`, `multishotCapacityRegimeII_diamondNet`.
  * `main.tex:555, 557-561` (Section 4.2): `familyD_regimeII_upper_bound`,
    `maxRoundCodeCard_familyD`, `multishotCapacityRegimeII_familyD`,
    `maxRoundCodeCard_mirroredNet`, `multishotCapacityRegimeII_mirroredNet`,
    `familyC_regimeII_upper_bound`, `maxRoundCodeCard_familyC`, `multishotCapacityRegimeII_familyC`.

## Formalization Notes

* `\label{contE}` (`main.tex:512-519`) asserts that no code `C ⊆ (A^3)^i` of cardinality
  `(|A| - 1)^i + 1` is unambiguous for `H_D^i` (the input-edge adversary channel prior to
  intermediate-node encoding); however, the `i`-fold repetition code on `(A^3)^i` has cardinality
  `|A|^i > (|A| - 1)^i` and is unambiguous for `H_D^i` (formalized in
  `Papers.arxiv_2307_08839.Errata`). The Regime II capacity theorem itself (`main.tex:533-550`)
  concerns the round-by-round network transfer channels `Ω_i` (`main.tex:524-528`), and is proved
  directly here via roundwise `(|A| - 1)`-colorings (`exists_diamondColoring` and
  `diamond_disjoint_rows_cols`).
* `main.tex:538` omits the budget numeral (`"corrupt at most of the edges"` for
  `"corrupt at most 1 of the edges"`).
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section RegimeIIHelpers

private lemma maxRoundCodeCard_le_iff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (i M : ℕ) :
    maxRoundCodeCard N adv A hacyc i ≤ M ↔
      ∀ (F : Fin i → N.NetworkCode A)
        (C : Finset (Fin i → N.graph.outEdges N.source → A)),
        C.Nonempty → IsUnambiguousRoundCode N adv A hacyc F (C : Set _) → C.card ≤ M := by
  refine ⟨fun h F C hne hC ↦ (card_le_maxRoundCodeCard N adv A hacyc F hne hC).trans h, fun h ↦ ?_⟩
  obtain ⟨F, C, hne, hcard, hC⟩ := exists_isUnambiguousRoundCode_card_eq N adv A hacyc i
  exact hcard ▸ h F C hne hC

end RegimeIIHelpers

section RegimeIIDiamond

private lemma exists_disjoint_round_of_disjoint_pi {A : Type*} [Nonempty A] {i : ℕ}
    (F : Fin i → diamondNet.NetworkCode A)
    {x y : Fin i → diamondNet.graph.outEdges diamondNet.source → A}
    (hdisj : Disjoint
      ((AdversarialChannel.pi fun r : Fin i ↦
        diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal)) x)
      ((AdversarialChannel.pi fun r : Fin i ↦
        diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
          (diamondNet.graph.outEdges diamondNet.source)
          (diamondNet.graph.inEdges .terminal)) y)) :
    ∃ r : Fin i, Disjoint
      (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) (x r))
      (diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal) (y r)) := by
  classical
  by_contra hall
  push Not at hall
  choose z hzx hzy using fun r : Fin i ↦ Set.not_disjoint_iff.mp (hall r)
  have hzx' : z ∈ (AdversarialChannel.pi fun r : Fin i ↦
      diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal)) x :=
    (AdversarialChannel.mem_pi_apply _ _ _).mpr hzx
  have hzy' : z ∈ (AdversarialChannel.pi fun r : Fin i ↦
      diamondNet.transferChannel diamondAdv A (twoLevelGraph_isAcyclic _ _) (F r)
        (diamondNet.graph.outEdges diamondNet.source)
        (diamondNet.graph.inEdges .terminal)) y :=
    (AdversarialChannel.mem_pi_apply _ _ _).mpr hzy
  exact Set.disjoint_left.mp hdisj hzx' hzy'

/-- Cardinality upper bound `|C| ≤ (|A| - 1)^i` for every finite unambiguous `i`-round outer code
`C` on the Diamond Network `D = ([1, 2], [1, 1])` in Regime II when `|A| ≥ 2`. -/
theorem diamondNet_regimeII_upper_bound (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (F : Fin i → diamondNet.NetworkCode A)
    {C : Finset (Fin i → diamondNet.graph.outEdges diamondNet.source → A)}
    (hC : IsUnambiguousRoundCode diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ≤ (Fintype.card A - 1) ^ i := by
  classical
  choose a₀ col hcol using fun r : Fin i ↦ exists_diamondColoring A hA (diamondMap₂ (F r))
  let Φ : (Fin i → diamondNet.graph.outEdges diamondNet.source → A) →
      (∀ r : Fin i, {a : A // a ≠ a₀ r}) :=
    fun x r ↦ col r (diamondInEquiv A (x r)).2
  have hinj : Set.InjOn Φ (C : Set _) := by
    rw [isUnambiguousRoundCode_iff] at hC
    intro x hx y hy heq
    by_contra hxy
    have hdisj := (AdversarialChannel.isUnambiguous_iff _ _).mp
      (hC .terminal (Finset.mem_singleton_self _)) (x := x) hx (y := y) hy hxy
    obtain ⟨r, hr_disj⟩ := exists_disjoint_round_of_disjoint_pi F hdisj
    obtain ⟨h1, h2⟩ := diamond_disjoint_rows_cols A (F r) hr_disj
    exact hcol r (diamondInEquiv A (x r)).2 (diamondInEquiv A (y r)).2 h1 h2 (congrFun heq r)
  have hcard_sub : ∀ r : Fin i, Fintype.card {a : A // a ≠ a₀ r} = Fintype.card A - 1 := by
    intro r
    have hfilt : (Finset.univ.filter fun a : A ↦ a ≠ a₀ r) = Finset.univ.erase (a₀ r) := by
      ext a; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ (a₀ r)),
      Finset.card_univ]
  have hcard_le : C.card ≤ Fintype.card (∀ r : Fin i, {a : A // a ≠ a₀ r}) := by
    rw [← Finset.card_univ (α := ∀ r : Fin i, {a : A // a ≠ a₀ r})]
    exact Finset.card_le_card_of_injOn Φ (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Fintype.card_pi] at hcard_le
  simpa [hcard_sub] using hcard_le

/-- Exact `i`-round maximum unambiguous code cardinality
`maxRoundCodeCard D A_D A i = (|A| - 1)^i` on the Diamond Network `D = ([1, 2], [1, 1])` in
Regime II when `|A| ≥ 2`. -/
theorem maxRoundCodeCard_diamondNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) (i : ℕ) :
    maxRoundCodeCard diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) i =
      (Fintype.card A - 1) ^ i := by
  apply le_antisymm
  · exact (maxRoundCodeCard_le_iff _ _ _ _ _ _).mpr fun F _ _ hC ↦
      diamondNet_regimeII_upper_bound A hA F hC
  · calc (Fintype.card A - 1) ^ i
        = (diamondNet.maxCodeCard diamondAdv A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_diamondNet A hA]
      _ ≤ maxRoundCodeCard diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) i :=
          maxRoundCodeCard_pow_ge diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) i

/-- Exact `i`-shot capacity `C_i^round(D, A_D) = log_{|A|}(|A| - 1)` of the Diamond Network
`D = ([1, 2], [1, 1])` in Regime II (Scenario A.2) for any finite alphabet `A` with `|A| ≥ 2` and
any `i ≥ 1`. -/
theorem multishotCapacityRegimeII_diamondNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeII diamondNet diamondAdv A (twoLevelGraph_isAcyclic _ _) i =
      Real.logb (Fintype.card A) ((Fintype.card A : ℝ) - 1) := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multishotCapacityRegimeII_def, maxRoundCodeCard_diamondNet A hA i, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card A), Nat.cast_one, Real.logb_pow,
    mul_div_cancel_left₀ _ hi_ne]

end RegimeIIDiamond

section RegimeIIFamilies

/-- Cardinality upper bound `|C| ≤ |A|^i` for every finite unambiguous `i`-round outer code `C`
on `familyD t = ([2t, 2t], [1, 1])` in Regime II, via the `{.source, .mid 0}` forward cut. -/
theorem familyD_regimeII_upper_bound (A : Type*) [Fintype A] [Nonempty A] (t : ℕ) {i : ℕ}
    (F : Fin i → (familyD t).NetworkCode A)
    {C : Finset (Fin i → (familyD t).graph.outEdges (familyD t).source → A)}
    (hC : IsUnambiguousRoundCode (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ≤ Fintype.card A ^ i := by
  rw [isUnambiguousRoundCode_iff] at hC
  have hcut := (familyD t).card_le_pow_forwardCut_pi (familyDAdv t) A
    (twoLevelGraph_isAcyclic _ _) (isForwardCut_source_midZero _ _) F
    (hC .terminal (Finset.mem_singleton_self _))
  rwa [familyD_cut_exponent t, pow_one] at hcut

/-- Exact `i`-round maximum unambiguous code cardinality
`maxRoundCodeCard D_t A_{D_t} A i = |A|^i` on family `D_t = ([2t, 2t], [1, 1])` in Regime II for
any `t ≥ 1` and finite nonempty alphabet `A`. -/
theorem maxRoundCodeCard_familyD (A : Type*) [Fintype A] [Nonempty A]
    {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    maxRoundCodeCard (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) i =
      Fintype.card A ^ i := by
  apply le_antisymm
  · exact (maxRoundCodeCard_le_iff _ _ _ _ _ _).mpr fun F _ _ hC ↦
      familyD_regimeII_upper_bound A t F hC
  · calc Fintype.card A ^ i
        = ((familyD t).maxCodeCard (familyDAdv t) A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_familyD A ht]
      _ ≤ maxRoundCodeCard (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) i :=
          maxRoundCodeCard_pow_ge (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) i

/-- Exact `i`-shot capacity `C_i^round(D_t, A_{D_t}) = 1` of family `D_t = ([2t, 2t], [1, 1])` in
Regime II (Scenario A.2) for `t ≥ 1`, `|A| ≥ 2`, and `i ≥ 1`. -/
theorem multishotCapacityRegimeII_familyD (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeII (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) i = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multishotCapacityRegimeII_def, maxRoundCodeCard_familyD A ht i, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one h1q, mul_one, div_self hi_ne]

/-- Exact `i`-round maximum unambiguous code cardinality `maxRoundCodeCard S A_S A i = |A|^i` on
the Mirrored Diamond Network `S = ([2, 2], [1, 1])` (`S = D_1`) in Regime II. -/
theorem maxRoundCodeCard_mirroredNet (A : Type*) [Fintype A] [Nonempty A] (i : ℕ) :
    maxRoundCodeCard mirroredNet mirroredAdv A (twoLevelGraph_isAcyclic _ _) i =
      Fintype.card A ^ i :=
  maxRoundCodeCard_familyD A (le_refl 1) i

/-- Exact `i`-shot capacity `C_i^round(S, A_S) = 1` of the Mirrored Diamond Network
`S = ([2, 2], [1, 1])` (`S = D_1`) in Regime II (Scenario A.2) for `|A| ≥ 2` and `i ≥ 1`. -/
theorem multishotCapacityRegimeII_mirroredNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeII mirroredNet mirroredAdv A (twoLevelGraph_isAcyclic _ _) i = 1 :=
  multishotCapacityRegimeII_familyD A hA (le_refl 1) hi

/-- Cardinality upper bound `|C| ≤ |A|^i` for every finite unambiguous `i`-round outer code `C`
on `familyC t = ([t, t + 1], [t, t])` in Regime II, via the `{.source}` forward cut. -/
theorem familyC_regimeII_upper_bound (A : Type*) [Fintype A] [Nonempty A] (t : ℕ) {i : ℕ}
    (F : Fin i → (familyC t).NetworkCode A)
    {C : Finset (Fin i → (familyC t).graph.outEdges (familyC t).source → A)}
    (hC : IsUnambiguousRoundCode (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ≤ Fintype.card A ^ i := by
  rw [isUnambiguousRoundCode_iff] at hC
  have hcut := (familyC t).card_le_pow_forwardCut_pi (familyCAdv t) A
    (twoLevelGraph_isAcyclic _ _) (isForwardCut_source _ _) F
    (hC .terminal (Finset.mem_singleton_self _))
  rwa [familyC_cut_exponent t, pow_one] at hcut

/-- Exact `i`-round maximum unambiguous code cardinality
`maxRoundCodeCard C_t A_{C_t} A i = |A|^i` on family `C_t = ([t, t + 1], [t, t])` in Regime II
for any `t ≥ 2` and finite nonempty alphabet `A`. -/
theorem maxRoundCodeCard_familyC (A : Type*) [Fintype A] [Nonempty A]
    {t : ℕ} (ht : 2 ≤ t) (i : ℕ) :
    maxRoundCodeCard (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) i =
      Fintype.card A ^ i := by
  apply le_antisymm
  · exact (maxRoundCodeCard_le_iff _ _ _ _ _ _).mpr fun F _ _ hC ↦
      familyC_regimeII_upper_bound A t F hC
  · calc Fintype.card A ^ i
        = ((familyC t).maxCodeCard (familyCAdv t) A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_familyC A ht]
      _ ≤ maxRoundCodeCard (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) i :=
          maxRoundCodeCard_pow_ge (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) i

/-- Exact `i`-shot capacity `C_i^round(C_t, A_{C_t}) = 1` of family `C_t = ([t, t + 1], [t, t])`
in Regime II (Scenario A.2) for `t ≥ 2`, `|A| ≥ 2`, and `i ≥ 1`. -/
theorem multishotCapacityRegimeII_familyC (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 2 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeII (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) i = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multishotCapacityRegimeII_def, maxRoundCodeCard_familyC A ht i, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one h1q, mul_one, div_self hi_ne]

end RegimeIIFamilies

end Papers.arxiv_2307_08839
