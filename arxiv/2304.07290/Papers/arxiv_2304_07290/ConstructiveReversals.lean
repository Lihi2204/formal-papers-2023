module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience
public import Papers.arxiv_2304_07290.ApartnessSets

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Brouwerian Reversals and Bishop Real Apartness

This module formalizes the Brouwerian reversals of Section 3 (Theorem 12 `senegcom`, the
Section 3.1.1 strong extensionality prose remark, and the irreflexivity vs. strong irreflexivity
discussion) and the constructive Bishop real-line (`BishopReal`, from
`PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience`) apartness counterparts from
Mitrović, Hounkonnou, and Catarino, *Constructive semigroups with apartness -- a state of the art*
(`arXiv:2304.07290`).

Every single declaration in this module -- including all `BishopReal` definitions, tight apartness
instances, equivalences, and real-line Brouwerian reversals -- is tagged `@[constructive_zf]` and
verified constructively under `{propext, Quot.sound}` alone (zero `Classical.choice`).

## Main declarations

* `LPO`, `lpo_def`, `lpo_iff`, `lpo_iff_fin2`: the Limited Principle of Omniscience (`Bool` and
  `Fin 2` formulations).
* `MarkovPrinciple`, `markovPrinciple_def`, `markovPrinciple_iff`, `markovPrinciple_iff_fin2`,
  `lpo_imp_mp`: Markov's principle and its derivation from `LPO`.
* `cantorApart`, `uCantorApart`, `uZeroSeq`, `instIsTightApartnessCantor`,
  `instIsTightApartnessUCantor`, `restrictApart`, `instIsApartnessRestrictEq`,
  `instIsTightApartnessRestrictEq`, `instIsApartnessRestrict`, `instIsTightApartnessRestrict`:
  constructive tight apartness on Cantor space `ℕ → Bool`, its universe-lifted copy
  `ULift.{u} (ℕ → Bool)`, and subtype restrictions for both `eqSetoid` and general `subtypeSetoid`.
* `singletonApartCompl_isQDSubset`, `mem_apartCompl_singletonApartCompl_imp_equiv`: constructive
  properties of singleton apartness complements.
* `senegcom_i_conv_lpo`, `senegcom_iii_lpo`, `senegcom_iv_mp`, `senegcom_v_conv_mp`,
  `senegcom_vi_lpo`, `thm_senegcom_reversals`, `senegcom_i_conv_lpo_of_apartness`,
  `senegcom_iii_lpo_of_apartness`, `thm_senegcom_reversals_of_apartness`: universe-polymorphic
  constructive Brouwerian reversals of `senegcom` for Bishop extensional subsets (`IsExtSubset`).
* `irrefl_imp_stronglyIrrefl_imp_mp`, `bishopReal_irrefl_imp_stronglyIrrefl_iff_mp`,
  `bishopReal_irrefl_imp_stronglyIrrefl_imp_mp`: constructive Brouwerian reversals and `BishopReal`
  equivalence showing that equivalence of irreflexivity and strong irreflexivity for extensional
  relations characterizes Markov's principle.
* `LEM`, `DeMorganLaw`, `lem_iff_dne`, `deMorganLaw_iff_weakLEM`, `lem_imp_deMorganLaw`,
  `equiv_eq_neg_apartness_iff_lem`, `equiv_eq_neg_apartness_discrete_iff_lem`,
  `equiv_eq_neg_apartness_bishop_iff_lem`, `neg_equiv_isApartness_iff_dml`,
  `neg_equiv_isApartness_discrete_iff_dml`, `neg_equiv_isApartness_bishop_iff_dml`,
  `compl_subset_apartCompl_imp_mp`, `apartCompl_eq_compl_imp_mp`,
  `lem_imp_tight_extSubset_qdSubset`, `lem_imp_ext_irrefl_stronglyIrrefl`,
  `IsWeakCoquasiorder`, `weakCoquasiorder_imp_coquasiorder_imp_mp`: Section 4 comparative
  reversals (`LEM`, nonconstructive De Morgan law, complement equality, `LEM` non-vacuity
  witnesses, and weak co-quasiorders).
* `lpo_iff_bishopReal_lpo`, `mp_iff_bishopReal_mp`, `lpo_iff_nat_binary`,
  `markovPrinciple_iff_nat_binary`, `bishopRealApart`, `instIsTightApartnessBishopReal`,
  `bishopZeroClass`, `bishopZeroClass_def`, `mem_bishopZeroClass_iff`,
  `bishopZeroClass_isExtSubset`, `bishopReal_singletonApartCompl_zero_isQDSubset`,
  `bishopReal_apart_zero_decidable_iff_lpo`, `bishopReal_not_equiv_zero_imp_apart_iff_mp`,
  `bishopSigmaSetoid`, `bishopSigmaApart`, `bishopReal_subset_seMap_iff_mp`,
  `bishopReal_singletonApartCompl_zero_sd_iff_lpo`,
  `bishopReal_singletonApartCompl_zero_sd_imp_lpo`,
  `bishopReal_singletonApartCompl_zero_d_iff_lpo`,
  `bishopReal_singletonApartCompl_zero_d_imp_lpo`,
  `bishopReal_pair_dSubset_imp_qdSubset_iff_mp`,
  `bishopReal_pair_dSubset_imp_qdSubset_imp_mp`,
  `bishopReal_singleton_zero_qd_iff_lpo`, `bishopReal_singleton_zero_qd_imp_lpo`,
  `bishopReal_compl_subset_apartCompl_iff_mp`,
  `bishopReal_compl_subset_apartCompl_imp_mp`,
  `bishopReal_apartCompl_eq_compl_iff_mp`, `bishopReal_apartCompl_eq_compl_imp_mp`:
  bridges to `PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience`, canonical tight
  apartness on `BishopReal`, and choice-free real-line equivalences and Brouwerian reversals.

## Source correspondence

* Section 3 (`ch-msa-3`, lines 1086–1100, 1218–1220): `LPO`, `MarkovPrinciple`, `lpo_imp_mp`,
  `lpo_iff_fin2`, `markovPrinciple_iff_fin2`, `lpo_iff_nat_binary`,
  `markovPrinciple_iff_nat_binary`, `bishopReal_apart_zero_decidable_iff_lpo`,
  `bishopReal_not_equiv_zero_imp_apart_iff_mp`, `bishopReal_subset_seMap_iff_mp`.
* Section 3.1.2 (Theorem 12 `senegcom`, lines 1313–1327) and Appendix (lines 2957–3012):
  `senegcom_i_conv_lpo`, `senegcom_iii_lpo`, `senegcom_iv_mp`, `senegcom_v_conv_mp`,
  `senegcom_vi_lpo`, `thm_senegcom_reversals`, `thm_senegcom_reversals_of_apartness`, and the
  `BishopReal` equivalences and reversals `bishopReal_singletonApartCompl_zero_sd_iff_lpo`,
  `bishopReal_singletonApartCompl_zero_d_iff_lpo`, `bishopReal_pair_dSubset_imp_qdSubset_iff_mp`,
  `bishopReal_singleton_zero_qd_iff_lpo`.
* Section 3.1.3 (lines 1405–1409): `irrefl_imp_stronglyIrrefl_imp_mp`,
  `bishopReal_irrefl_imp_stronglyIrrefl_iff_mp`, `bishopReal_irrefl_imp_stronglyIrrefl_imp_mp`.
* Section 4 (`ch-msa-4`, lines 2189–2225): `LEM`, `DeMorganLaw`,
  `equiv_eq_neg_apartness_iff_lem`, `equiv_eq_neg_apartness_bishop_iff_lem`,
  `neg_equiv_isApartness_iff_dml`, `neg_equiv_isApartness_bishop_iff_dml`,
  `compl_subset_apartCompl_imp_mp`, `apartCompl_eq_compl_imp_mp`,
  `lem_imp_tight_extSubset_qdSubset`, `lem_imp_ext_irrefl_stronglyIrrefl`,
  `bishopReal_compl_subset_apartCompl_iff_mp`, `bishopReal_apartCompl_eq_compl_iff_mp`,
  `IsWeakCoquasiorder`, `weakCoquasiorder_imp_coquasiorder_imp_mp`.

## Formalization Notes

* Section 3.1.1 prose remark (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1218-1220`):
  claims strong extensionality of all total maps `ℝ → ℝ` implies `MP`, which is unprovable in BISH;
  `bishopReal_subset_seMap_iff_mp` proves the constructive equivalence with `MarkovPrinciple` for
  extensional maps from Bishop subsets `Σ y : BishopReal, P y` into `BishopReal`.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

universe u

/-! ### Nonconstructive Principles: `LPO` and `MarkovPrinciple` -/

/-- The Limited Principle of Omniscience (`LPO`): for every binary sequence `a : ℕ → Bool`, either
`a n = false` for all `n`, or there exists `n` with `a n = true`. -/
@[expose, constructive_zf]
def LPO : Prop :=
  ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ (∃ n : ℕ, a n = true)

/-- Unfolding lemma for `LPO`. -/
@[constructive_zf]
theorem lpo_def :
    LPO = ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ (∃ n : ℕ, a n = true) :=
  rfl

/-- Equivalence characterization of `LPO`. -/
@[constructive_zf, simp, grind =]
theorem lpo_iff :
    LPO ↔ ∀ a : ℕ → Bool, (∀ n : ℕ, a n = false) ∨ (∃ n : ℕ, a n = true) :=
  Iff.rfl

/-- Markov's principle (`MP`): for every binary sequence `a : ℕ → Bool`, if it is impossible that
`a n = false` for all `n`, then there exists `n` with `a n = true`. -/
@[expose, constructive_zf]
def MarkovPrinciple : Prop :=
  ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true

/-- Unfolding lemma for `MarkovPrinciple`. -/
@[constructive_zf]
theorem markovPrinciple_def :
    MarkovPrinciple = ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true :=
  rfl

/-- Equivalence characterization of `MarkovPrinciple`. -/
@[constructive_zf, simp, grind =]
theorem markovPrinciple_iff :
    MarkovPrinciple ↔ ∀ a : ℕ → Bool, ¬ (∀ n : ℕ, a n = false) → ∃ n : ℕ, a n = true :=
  Iff.rfl

/-- The Limited Principle of Omniscience constructively implies Markov's principle. -/
@[constructive_zf]
theorem lpo_imp_mp (h : LPO) : MarkovPrinciple := by
  intro a hna
  rcases h a with ha | hex
  · exact False.elim (hna ha)
  · exact hex

@[constructive_zf]
private def boolToFin2 (b : Bool) : Fin 2 :=
  Bool.rec 0 1 b

@[constructive_zf]
private def fin2ToBool (x : Fin 2) : Bool :=
  match x.1 with
  | 0 => false
  | _ => true

@[constructive_zf]
private theorem boolToFin2_eq_zero_iff {b : Bool} : boolToFin2 b = 0 ↔ b = false := by
  cases b <;> simp [boolToFin2]

@[constructive_zf]
private theorem boolToFin2_eq_one_iff {b : Bool} : boolToFin2 b = 1 ↔ b = true := by
  cases b <;> simp [boolToFin2]

@[constructive_zf]
private theorem fin2ToBool_eq_false_iff {x : Fin 2} : fin2ToBool x = false ↔ x = 0 := by
  rcases x with ⟨_ | _ | k, hk⟩ <;> simp [fin2ToBool]

@[constructive_zf]
private theorem fin2ToBool_eq_true_iff {x : Fin 2} : fin2ToBool x = true ↔ x = 1 := by
  rcases x with ⟨_ | _ | k, hk⟩ <;> simp [fin2ToBool]; omega

/-- Equivalence between `LPO` on `ℕ → Bool` and the `{0, 1}`-valued formulation on `ℕ → Fin 2`. -/
@[constructive_zf]
theorem lpo_iff_fin2 :
    LPO ↔ ∀ a : ℕ → Fin 2, (∀ n : ℕ, a n = 0) ∨ (∃ n : ℕ, a n = 1) := by
  constructor
  · intro h a
    rcases h (fun n ↦ fin2ToBool (a n)) with h0 | ⟨n, hn⟩
    · exact Or.inl fun n ↦ fin2ToBool_eq_false_iff.mp (h0 n)
    · exact Or.inr ⟨n, fin2ToBool_eq_true_iff.mp hn⟩
  · intro h a
    rcases h (fun n ↦ boolToFin2 (a n)) with h0 | ⟨n, hn⟩
    · exact Or.inl fun n ↦ boolToFin2_eq_zero_iff.mp (h0 n)
    · exact Or.inr ⟨n, boolToFin2_eq_one_iff.mp hn⟩

/-- Equivalence between `MarkovPrinciple` on `ℕ → Bool` and the `{0, 1}`-valued formulation on
`ℕ → Fin 2`. -/
@[constructive_zf]
theorem markovPrinciple_iff_fin2 :
    MarkovPrinciple ↔ ∀ a : ℕ → Fin 2, ¬ (∀ n : ℕ, a n = 0) → ∃ n : ℕ, a n = 1 := by
  constructor
  · intro h a hna
    have hna' : ¬ ∀ n : ℕ, fin2ToBool (a n) = false := by
      intro ha
      exact hna fun n ↦ fin2ToBool_eq_false_iff.mp (ha n)
    rcases h (fun n ↦ fin2ToBool (a n)) hna' with ⟨n, hn⟩
    exact ⟨n, fin2ToBool_eq_true_iff.mp hn⟩
  · intro h a hna
    have hna' : ¬ ∀ n : ℕ, boolToFin2 (a n) = 0 := by
      intro ha
      exact hna fun n ↦ boolToFin2_eq_zero_iff.mp (ha n)
    rcases h (fun n ↦ boolToFin2 (a n)) hna' with ⟨n, hn⟩
    exact ⟨n, boolToFin2_eq_one_iff.mp hn⟩

/-! ### Constructive Cantor Space Apartness and Subtype Restrictions -/

/-- Standard apartness relation on Cantor space `ℕ → Bool`: two sequences are apart if they differ
at some index `n : ℕ`. -/
@[expose, constructive_zf]
def cantorApart : SetRel (ℕ → Bool) (ℕ → Bool) :=
  {p | ∃ n : ℕ, p.1 n ≠ p.2 n}

/-- Unfolding lemma for `cantorApart`. -/
@[constructive_zf]
theorem cantorApart_def : cantorApart = {p | ∃ n : ℕ, p.1 n ≠ p.2 n} :=
  rfl

/-- Membership characterization for `cantorApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_cantorApart_iff {x y : ℕ → Bool} :
    (x, y) ∈ cantorApart ↔ ∃ n : ℕ, x n ≠ y n :=
  Iff.rfl

/-- Universe-lifted Cantor space apartness on `ULift.{u} (ℕ → Bool)`. -/
@[expose, constructive_zf]
def uCantorApart : SetRel (ULift.{u} (ℕ → Bool)) (ULift.{u} (ℕ → Bool)) :=
  {p | ∃ n : ℕ, p.1.down n ≠ p.2.down n}

/-- Unfolding lemma for `uCantorApart`. -/
@[constructive_zf]
theorem uCantorApart_def :
    uCantorApart.{u} = {p | ∃ n : ℕ, p.1.down n ≠ p.2.down n} :=
  rfl

/-- Membership characterization for `uCantorApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_uCantorApart_iff {x y : ULift.{u} (ℕ → Bool)} :
    (x, y) ∈ uCantorApart ↔ ∃ n : ℕ, x.down n ≠ y.down n :=
  Iff.rfl

/-- The identically-`false` sequence in `ULift.{u} (ℕ → Bool)`. -/
@[expose, constructive_zf]
def uZeroSeq : ULift.{u} (ℕ → Bool) :=
  ⟨fun _ ↦ false⟩

/-- Unfolding lemma for `uZeroSeq`. -/
@[constructive_zf]
theorem uZeroSeq_def : uZeroSeq.{u} = ⟨fun _ ↦ false⟩ :=
  rfl

/-- Evaluation of `uZeroSeq` at any index `n : ℕ`. -/
@[constructive_zf, simp]
theorem uZeroSeq_down_apply (n : ℕ) : (uZeroSeq.{u}).down n = false :=
  rfl

@[constructive_zf]
private theorem bool_ne_cotrans {a b c : Bool} (hac : a ≠ c) : a ≠ b ∨ b ≠ c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Constructive proof that `(ℕ → Bool, eqSetoid _, cantorApart)` is a set with tight
apartness. -/
@[constructive_zf]
theorem instIsTightApartnessCantor :
    @IsTightApartness (ℕ → Bool) (eqSetoid _) cantorApart := by
  let _ : Setoid (ℕ → Bool) := eqSetoid _
  refine @IsTightApartness.mk (ℕ → Bool) (eqSetoid _) cantorApart
    ⟨fun x ⟨_, hn⟩ ↦ hn rfl, fun _ _ ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩,
     fun _ y _ ⟨n, hxz⟩ ↦ (bool_ne_cotrans (b := y n) hxz).imp (⟨n, ·⟩) (⟨n, ·⟩),
     fun _ _ _ ⟨n, hxy⟩ hyz ↦ ⟨n, (eqSetoid_iff.mp hyz) ▸ hxy⟩⟩ ?_
  intro x y h
  refine eqSetoid_iff.mpr (funext fun n ↦ ?_)
  cases hx : x n <;> cases hy : y n <;> first | rfl | exact False.elim (h ⟨n, by simp [hx, hy]⟩)

/-- Constructive proof that `(ULift.{u} (ℕ → Bool), eqSetoid _, uCantorApart)` is a set with
tight apartness. -/
@[constructive_zf]
theorem instIsTightApartnessUCantor :
    @IsTightApartness (ULift.{u} (ℕ → Bool)) (eqSetoid _) uCantorApart := by
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  refine @IsTightApartness.mk (ULift.{u} (ℕ → Bool)) (eqSetoid _) uCantorApart
    ⟨fun x ⟨_, hn⟩ ↦ hn rfl, fun _ _ ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩,
     fun _ y _ ⟨n, hxz⟩ ↦ (bool_ne_cotrans (b := y.down n) hxz).imp (⟨n, ·⟩) (⟨n, ·⟩),
     fun _ _ _ ⟨n, hxy⟩ hyz ↦ ⟨n, (eqSetoid_iff.mp hyz) ▸ hxy⟩⟩ ?_
  rintro ⟨fx⟩ ⟨fy⟩ h
  refine eqSetoid_iff.mpr (congrArg ULift.up (funext fun n ↦ ?_))
  cases hfx : fx n <;> cases hfy : fy n <;>
    first | rfl | exact False.elim (h ⟨n, by simp [hfx, hfy]⟩)

@[constructive_zf]
private theorem uCantorApart_uZeroSeq_iff {a : ℕ → Bool} :
    (⟨a⟩, uZeroSeq.{u}) ∈ uCantorApart.{u} ↔ ∃ n : ℕ, a n = true := by
  rw [mem_uCantorApart_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases han : a n
    · exact False.elim (hn (by simp [han]))
    · exact ⟨n, han⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩

@[constructive_zf]
private theorem uSeq_eq_uZeroSeq_iff {a : ℕ → Bool} :
    (⟨a⟩ : ULift.{u} (ℕ → Bool)) = uZeroSeq ↔ ∀ n : ℕ, a n = false := by
  constructor
  · intro h n
    exact congrArg (fun s : ULift.{u} (ℕ → Bool) ↦ s.down n) h
  · intro h
    congr 1
    funext n
    exact h n

/-- Restriction of an apartness relation `ap` on `S` to a subtype `{x : S // P x}`. -/
@[expose, constructive_zf]
def restrictApart {S : Type*} (ap : SetRel S S) (P : S → Prop) :
    SetRel {x : S // P x} {x : S // P x} :=
  {p | (p.1.1, p.2.1) ∈ ap}

/-- Unfolding lemma for `restrictApart`. -/
@[constructive_zf]
theorem restrictApart_def {S : Type*} (ap : SetRel S S) (P : S → Prop) :
    restrictApart ap P = {p | (p.1.1, p.2.1) ∈ ap} :=
  rfl

/-- Membership characterization for `restrictApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_restrictApart_iff {S : Type*} {ap : SetRel S S} {P : S → Prop}
    {x y : {z : S // P z}} :
    (x, y) ∈ restrictApart ap P ↔ (x.1, y.1) ∈ ap :=
  Iff.rfl

/-- Restricting an apartness relation on `(S, eqSetoid S)` to a subtype yields an apartness on
`(Subtype P, eqSetoid _)`. -/
@[constructive_zf]
theorem instIsApartnessRestrictEq {S : Type*} {ap : SetRel S S}
    (hAp : @IsApartness S (eqSetoid S) ap) (P : S → Prop) :
    @IsApartness {x : S // P x} (eqSetoid _) (restrictApart ap P) := by
  let _ : Setoid S := eqSetoid S
  let _ : Setoid {x : S // P x} := eqSetoid _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hAp.irrefl x.1 hx
  · intro x y hxy
    exact hAp.symm hxy
  · intro x y z hxz
    exact hAp.cotrans (y := y.1) hxz
  · intro x y z hxy hyz
    have hyz' : y = z := eqSetoid_iff.mp hyz
    exact hyz' ▸ hxy

/-- Restricting a tight apartness relation on `(S, eqSetoid S)` to a subtype yields a tight
apartness on `(Subtype P, eqSetoid _)`. -/
@[constructive_zf]
theorem instIsTightApartnessRestrictEq {S : Type*} {ap : SetRel S S}
    (ht : @IsTightApartness S (eqSetoid S) ap) (P : S → Prop) :
    @IsTightApartness {x : S // P x} (eqSetoid _) (restrictApart ap P) := by
  let _ : Setoid S := eqSetoid S
  let _ : Setoid {x : S // P x} := eqSetoid _
  refine @IsTightApartness.mk {x : S // P x} (eqSetoid _) (restrictApart ap P)
    (instIsApartnessRestrictEq ht.toIsApartness P) ?_
  intro x y hxy
  refine eqSetoid_iff.mpr (Subtype.ext ?_)
  exact eqSetoid_iff.mp (ht.tight hxy)

/-- Restricting an apartness relation on `(S, sS)` to a subtype `{x : S // P x}` yields an
apartness relation under `subtypeSetoid P`. -/
@[constructive_zf]
theorem instIsApartnessRestrict {S : Type*} [sS : Setoid S] {ap : SetRel S S}
    (hAp : @IsApartness S sS ap) (P : S → Prop) :
    @IsApartness {x : S // P x} (subtypeSetoid P) (restrictApart ap P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hAp.irrefl x.1 hx
  · intro x y hxy
    exact hAp.symm hxy
  · intro x y z hxz
    exact hAp.cotrans (y := y.1) hxz
  · intro x y z hxy hyz
    exact hAp.ext_right hxy (subtypeSetoid_iff.mp hyz)

/-- Restricting a tight apartness relation on `(S, sS)` to a subtype `{x : S // P x}` yields a
tight apartness relation under `subtypeSetoid P`. -/
@[constructive_zf]
theorem instIsTightApartnessRestrict {S : Type*} [sS : Setoid S] {ap : SetRel S S}
    (ht : @IsTightApartness S sS ap) (P : S → Prop) :
    @IsTightApartness {x : S // P x} (subtypeSetoid P) (restrictApart ap P) := by
  refine @IsTightApartness.mk {x : S // P x} (subtypeSetoid P) (restrictApart ap P)
    (instIsApartnessRestrict ht.toIsApartness P) ?_
  intro x y hxy
  exact subtypeSetoid_iff.mpr (ht.tight hxy)

/-- In any set with apartness, the apartness complement `singletonApartCompl ap x₀` of a
singleton is a quasi-detachable subset. -/
@[constructive_zf]
theorem singletonApartCompl_isQDSubset {S : Type*} [Setoid S] {ap : SetRel S S}
    (x₀ : S) [IsApartness ap] :
    IsQDSubset ap (singletonApartCompl ap x₀) := by
  intro x y hy
  rw [mem_singletonApartCompl_iff] at hy ⊢
  rcases IsApartness.cotrans (y := x) hy with hyx | hxx₀
  · exact Or.inr (IsApartness.symm hyx)
  · exact Or.inl hxx₀

/-- In a set with tight apartness, any element in `apartCompl ap (singletonApartCompl ap x₀)` is
`Setoid`-equivalent to `x₀`. -/
@[constructive_zf]
theorem mem_apartCompl_singletonApartCompl_imp_equiv {S : Type*} [Setoid S] {ap : SetRel S S}
    {x x₀ : S} (hx : x ∈ apartCompl ap (singletonApartCompl ap x₀)) [IsTightApartness ap] :
    x ≈ x₀ := by
  refine IsTightApartness.tight (ap := ap) fun hap ↦ ?_
  exact IsApartness.irrefl x (hx x (mem_singletonApartCompl_iff.mpr hap))

/-! ### Constructive Brouwerian Reversals (`senegcom` and Irreflexivity vs. Strong Irreflexivity) -/

/-- Constructive Brouwerian reversal for `senegcom` (i): if every quasi-detachable Bishop
extensional subset of every set with tight apartness is strongly detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_i_conv_lpo :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y → IsSDSubset ap Y) → LPO := by
  intro h a
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  let _ : IsTightApartness (uCantorApart.{u}) := instIsTightApartnessUCantor
  let Y : Set (ULift.{u} (ℕ → Bool)) := singletonApartCompl uCantorApart.{u} uZeroSeq.{u}
  have hqd : IsQDSubset uCantorApart.{u} Y := singletonApartCompl_isQDSubset uZeroSeq.{u}
  have hsd : IsSDSubset uCantorApart.{u} Y := h (isExtSubset_eqSetoid _) hqd
  rcases hsd ⟨a⟩ with hin | hcompl
  · rw [mem_singletonApartCompl_iff] at hin
    exact Or.inr (uCantorApart_uZeroSeq_iff.{u}.mp hin)
  · have heq : (⟨a⟩ : ULift.{u} (ℕ → Bool)) = uZeroSeq.{u} :=
      eqSetoid_iff.mp (mem_apartCompl_singletonApartCompl_imp_equiv hcompl)
    exact Or.inl (uSeq_eq_uZeroSeq_iff.mp heq)

/-- Corollary of `senegcom_i_conv_lpo` quantified over general `[IsApartness ap]`. -/
@[constructive_zf]
theorem senegcom_i_conv_lpo_of_apartness :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y → IsSDSubset ap Y) → LPO :=
  fun h ↦ senegcom_i_conv_lpo fun {_ _ _ _ _} hext hY ↦ h hext hY

/-- Constructive Brouwerian reversal for `senegcom` (iii): if every quasi-detachable Bishop
extensional subset of every set with tight apartness is detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_iii_lpo :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y → IsDSubset Y) → LPO := by
  intro h a
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  let _ : IsTightApartness (uCantorApart.{u}) := instIsTightApartnessUCantor
  let Y : Set (ULift.{u} (ℕ → Bool)) := singletonApartCompl uCantorApart.{u} uZeroSeq.{u}
  have hqd : IsQDSubset uCantorApart.{u} Y := singletonApartCompl_isQDSubset uZeroSeq.{u}
  have hd : IsDSubset Y := h (isExtSubset_eqSetoid _) hqd
  rcases hd ⟨a⟩ with hin | hnot
  · rw [mem_singletonApartCompl_iff] at hin
    exact Or.inr (uCantorApart_uZeroSeq_iff.{u}.mp hin)
  · have heq : (⟨a⟩ : ULift.{u} (ℕ → Bool)) = uZeroSeq.{u} := by
      refine eqSetoid_iff.mp (IsTightApartness.tight (ap := uCantorApart.{u}) fun hap ↦ ?_)
      exact hnot (mem_singletonApartCompl_iff.mpr hap)
    exact Or.inl (uSeq_eq_uZeroSeq_iff.mp heq)

/-- Corollary of `senegcom_iii_lpo` quantified over general `[IsApartness ap]`. -/
@[constructive_zf]
theorem senegcom_iii_lpo_of_apartness :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y → IsDSubset Y) → LPO :=
  fun h ↦ senegcom_iii_lpo fun {_ _ _ _ _} hext hY ↦ h hext hY

/-- Constructive Brouwerian reversal for `senegcom` (iv): if every detachable Bishop
extensional subset of every set with tight apartness is quasi-detachable, then `MarkovPrinciple`
holds. -/
@[constructive_zf]
theorem senegcom_iv_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsDSubset Y → IsQDSubset ap Y) → MarkovPrinciple := by
  intro h a hna
  let P : ULift.{u} (ℕ → Bool) → Prop := fun x ↦ x = uZeroSeq.{u} ∨ x = ⟨a⟩
  let S := {x : ULift.{u} (ℕ → Bool) // P x}
  let _ : Setoid S := eqSetoid S
  let apS : SetRel S S := restrictApart uCantorApart.{u} P
  let _ : IsTightApartness apS := instIsTightApartnessRestrictEq instIsTightApartnessUCantor P
  let z0 : S := ⟨uZeroSeq.{u}, Or.inl rfl⟩
  let za : S := ⟨⟨a⟩, Or.inr rfl⟩
  let Y : Set S := {z0}
  have hd : IsDSubset Y := by
    rintro ⟨x, hx0 | hxa⟩
    · exact Or.inl (Subtype.ext hx0)
    · refine Or.inr fun hmem ↦ ?_
      have hxEq : x = uZeroSeq.{u} := congrArg Subtype.val hmem
      exact hna (uSeq_eq_uZeroSeq_iff.mp (hxa.symm.trans hxEq))
  have hqd : IsQDSubset apS Y := h (isExtSubset_eqSetoid _) hd
  rcases hqd za z0 rfl with hmem | hap
  · have haEq : (⟨a⟩ : ULift.{u} (ℕ → Bool)) = uZeroSeq.{u} := congrArg Subtype.val hmem
    exact False.elim (hna (uSeq_eq_uZeroSeq_iff.mp haEq))
  · exact uCantorApart_uZeroSeq_iff.{u}.mp (mem_restrictApart_iff.mp hap)

/-- Constructive Brouwerian reversal for `senegcom` (v): if every detachable Bishop extensional
subset of every set with tight apartness is strongly detachable, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem senegcom_v_conv_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsDSubset Y → IsSDSubset ap Y) → MarkovPrinciple :=
  fun h ↦ senegcom_iv_mp fun {_ _ _ _ _} hext hY ↦ senegcom_i_forward (h hext hY)

/-- Constructive Brouwerian reversal for `senegcom` (vi): if every Bishop extensional subset of
every set with tight apartness is quasi-detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_vi_lpo :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y) → LPO := by
  intro h a
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  let _ : IsTightApartness (uCantorApart.{u}) := instIsTightApartnessUCantor
  have hqd : IsQDSubset uCantorApart.{u} ({uZeroSeq.{u}} : Set (ULift.{u} (ℕ → Bool))) :=
    h (isExtSubset_eqSetoid _)
  rcases hqd ⟨a⟩ uZeroSeq.{u} rfl with hmem | hap
  · exact Or.inl (uSeq_eq_uZeroSeq_iff.mp hmem)
  · exact Or.inr (uCantorApart_uZeroSeq_iff.{u}.mp hap)

/-- Combined constructive Brouwerian reversals of `Theorem senegcom` for sets with tight
apartness. -/
@[constructive_zf]
theorem thm_senegcom_reversals :
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
        IsExtSubset Y → IsQDSubset ap Y → IsSDSubset ap Y) → LPO) ∧
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
        IsExtSubset Y → IsQDSubset ap Y → IsDSubset Y) → LPO) ∧
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
        IsExtSubset Y → IsDSubset Y → IsQDSubset ap Y) → MarkovPrinciple) ∧
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
        IsExtSubset Y → IsDSubset Y → IsSDSubset ap Y) → MarkovPrinciple) ∧
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
        IsExtSubset Y → IsQDSubset ap Y) → LPO) :=
  ⟨senegcom_i_conv_lpo, senegcom_iii_lpo, senegcom_iv_mp, senegcom_v_conv_mp, senegcom_vi_lpo⟩

/-- Combined constructive Brouwerian reversals of `Theorem senegcom` for general sets with
apartness. -/
@[constructive_zf]
theorem thm_senegcom_reversals_of_apartness :
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsApartness ap] {Y : Set S},
        IsExtSubset Y → IsQDSubset ap Y → IsSDSubset ap Y) → LPO) ∧
    ((∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsApartness ap] {Y : Set S},
        IsExtSubset Y → IsQDSubset ap Y → IsDSubset Y) → LPO) :=
  ⟨senegcom_i_conv_lpo_of_apartness, senegcom_iii_lpo_of_apartness⟩

/-- Constructive Brouwerian reversal showing that if every extensional irreflexive relation on
every set with tight apartness is strongly irreflexive, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem irrefl_imp_stronglyIrrefl_imp_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] (α : SetRel S S),
      IsRelExtensional α → α.IsIrrefl → IsStronglyIrrefl ap α) → MarkovPrinciple := by
  intro h a hna
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  let _ : IsTightApartness (uCantorApart.{u}) := instIsTightApartnessUCantor
  let α : SetRel (ULift.{u} (ℕ → Bool)) (ULift.{u} (ℕ → Bool)) :=
    {p | p.1 = ⟨a⟩ ∧ p.2 = uZeroSeq.{u}}
  have hext : IsRelExtensional α :=
    fun _ _ _ _ hx hy hxy ↦ (eqSetoid_iff.mp hy) ▸ (eqSetoid_iff.mp hx) ▸ hxy
  have hirr : α.IsIrrefl := by
    refine ⟨fun x hxx ↦ ?_⟩
    exact hna (uSeq_eq_uZeroSeq_iff.mp (hxx.1.symm.trans hxx.2))
  have hstr : IsStronglyIrrefl uCantorApart.{u} α := h α hext hirr
  exact uCantorApart_uZeroSeq_iff.{u}.mp (hstr (⟨rfl, rfl⟩ : (⟨a⟩, uZeroSeq.{u}) ∈ α))

/-! ### Section 4 Comparative Analysis (`LEM`, `DeMorganLaw`, Complements, Weak Co-Quasiorders) -/

section ComparativeReversals

/-- The Law of Excluded Middle (`LEM`): every proposition holds or its negation holds. -/
@[expose, constructive_zf]
def LEM : Prop :=
  ∀ P : Prop, P ∨ ¬ P

/-- Unfolding lemma for `LEM`. -/
@[constructive_zf]
theorem lem_def : LEM = ∀ P : Prop, P ∨ ¬ P :=
  rfl

/-- Equivalence characterization of `LEM`. -/
@[constructive_zf, simp, grind =]
theorem lem_iff : LEM ↔ ∀ P : Prop, P ∨ ¬ P :=
  Iff.rfl

/-- Constructive equivalence between `LEM` and double-negation elimination. -/
@[constructive_zf]
theorem lem_iff_dne : LEM ↔ ∀ P : Prop, ¬¬ P → P := by
  constructor
  · intro h P hnnp
    rcases h P with hp | hnp
    · exact hp
    · exact False.elim (hnnp hnp)
  · intro hdne P
    refine hdne (P ∨ ¬ P) fun h ↦ ?_
    exact h (Or.inr fun hp ↦ h (Or.inl hp))

/-- The nonconstructive De Morgan law (Jankov's axiom / weak excluded middle):
`¬ (P ∧ Q) → ¬ P ∨ ¬ Q` for all propositions `P, Q : Prop`. -/
@[expose, constructive_zf]
def DeMorganLaw : Prop :=
  ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q

/-- Unfolding lemma for `DeMorganLaw`. -/
@[constructive_zf]
theorem deMorganLaw_def : DeMorganLaw = ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q :=
  rfl

/-- Equivalence characterization of `DeMorganLaw`. -/
@[constructive_zf, simp, grind =]
theorem deMorganLaw_iff : DeMorganLaw ↔ ∀ P Q : Prop, ¬ (P ∧ Q) → ¬ P ∨ ¬ Q :=
  Iff.rfl

/-- Constructive equivalence between `DeMorganLaw` and the weak law of excluded middle
`∀ P : Prop, ¬ P ∨ ¬¬ P`. -/
@[constructive_zf]
theorem deMorganLaw_iff_weakLEM : DeMorganLaw ↔ ∀ P : Prop, ¬ P ∨ ¬¬ P := by
  constructor
  · intro h P
    exact h P (¬ P) fun ⟨hp, hnp⟩ ↦ hnp hp
  · intro h P Q hpq
    rcases h P with hnp | hnnp
    · exact Or.inl hnp
    · exact Or.inr fun hq ↦ hnnp fun hp ↦ hpq ⟨hp, hq⟩

/-- `LEM` constructively implies `DeMorganLaw`. -/
@[constructive_zf]
theorem lem_imp_deMorganLaw (h : LEM) : DeMorganLaw :=
  fun P _ hpq ↦ (h P).elim (fun hp ↦ Or.inr fun hq ↦ hpq ⟨hp, hq⟩) Or.inl

@[constructive_zf]
private def boolOrSetoid (P : Prop) : Setoid (ULift.{u} Bool) where
  r x y := x = y ∨ P
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun hxy ↦ hxy.imp Eq.symm id
      trans := fun hxy hyz ↦
        hxy.elim (fun h1 ↦ hyz.imp (fun h2 ↦ h1.trans h2) id) Or.inr }

@[constructive_zf]
private theorem boolOrSetoid_imp_lem
    (h : ∀ P : Prop, ∃ ap : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      ∀ x y, (boolOrSetoid.{u} P).r x y ↔ (x, y) ∉ ap) : LEM := by
  refine lem_iff_dne.mpr fun P hnnp ↦ ?_
  obtain ⟨ap, he⟩ := h P
  have hp : P ↔ ((⟨false⟩ : ULift.{u} Bool), (⟨true⟩ : ULift.{u} Bool)) ∉ ap := by
    refine Iff.trans ⟨Or.inr, fun h1 ↦ h1.elim (fun hft ↦ ?_) id⟩ (he ⟨false⟩ ⟨true⟩)
    exact False.elim (Bool.false_ne_true (congrArg ULift.down hft))
  exact hp.mpr fun hap ↦ hnnp fun hp0 ↦ (hp.mp hp0) hap

/-- Section 4: every equivalence relation is the negation of some apartness relation if and only if
the Law of Excluded Middle (`LEM`) holds. -/
@[constructive_zf]
theorem equiv_eq_neg_apartness_iff_lem :
    (∀ {S : Type u} (e : Setoid S),
      ∃ ap : SetRel S S, @IsApartness S e ap ∧ ∀ x y : S, e.r x y ↔ (x, y) ∉ ap) ↔ LEM := by
  constructor
  · exact fun h ↦ boolOrSetoid_imp_lem fun P ↦
      let ⟨ap, _, he⟩ := h (boolOrSetoid.{u} P); ⟨ap, he⟩
  · intro hLEM S e
    refine ⟨{p | ¬ e.r p.1 p.2}, ⟨fun x hxx ↦ hxx (e.refl x), fun _ _ hxy hyx ↦ hxy (e.symm hyx),
      ?_, ?_⟩, fun x y ↦ ?_⟩
    · intro x y z hxz
      rcases hLEM (e.r x y) with hxy | hxy
      · exact Or.inr fun hyz ↦ hxz (e.trans hxy hyz)
      · exact Or.inl hxy
    · intro _ _ _ hxy hyz hxz
      exact hxy (e.trans hxz (e.symm hyz))
    · exact ⟨fun hxy hnot ↦ hnot hxy, fun hnot ↦ (lem_iff_dne.mp hLEM) (e.r x y) hnot⟩

/-- Discrete-setoid variant of `equiv_eq_neg_apartness_iff_lem` where apartness extensionality is
checked against `eqSetoid S`. -/
@[constructive_zf]
theorem equiv_eq_neg_apartness_discrete_iff_lem :
    (∀ {S : Type u} (e : Setoid S),
      ∃ ap : SetRel S S,
        @IsApartness S (eqSetoid S) ap ∧ ∀ x y : S, e.r x y ↔ (x, y) ∉ ap) ↔ LEM := by
  constructor
  · exact fun h ↦ boolOrSetoid_imp_lem fun P ↦
      let ⟨ap, _, he⟩ := h (boolOrSetoid.{u} P); ⟨ap, he⟩
  · intro hLEM S e
    let _ : Setoid S := eqSetoid S
    refine ⟨{p | ¬ e.r p.1 p.2}, ⟨fun x hxx ↦ hxx (e.refl x), fun _ _ hxy hyx ↦ hxy (e.symm hyx),
      ?_, ?_⟩, fun x y ↦ ?_⟩
    · intro x y z hxz
      rcases hLEM (e.r x y) with hxy | hxy
      · exact Or.inr fun hyz ↦ hxz (e.trans hxy hyz)
      · exact Or.inl hxy
    · intro _ _ _ hxy hyz
      exact (eqSetoid_iff.mp hyz) ▸ hxy
    · exact ⟨fun hxy hnot ↦ hnot hxy, fun hnot ↦ (lem_iff_dne.mp hLEM) (e.r x y) hnot⟩

/-- Bishop-set variant of `equiv_eq_neg_apartness_iff_lem`: every extensional equivalence
relation `e` on a Bishop set `(S, sS)` is the negation of some apartness relation on `(S, sS)`
if and only if `LEM` holds. -/
@[constructive_zf]
theorem equiv_eq_neg_apartness_bishop_iff_lem :
    (∀ {S : Type u} [sS : Setoid S] (e : Setoid S),
      (∀ ⦃x y : S⦄, sS.r x y → e.r x y) →
        ∃ ap : SetRel S S, @IsApartness S sS ap ∧ ∀ x y : S, e.r x y ↔ (x, y) ∉ ap) ↔
      LEM := by
  constructor
  · intro h
    refine equiv_eq_neg_apartness_discrete_iff_lem.mp fun e ↦ ?_
    exact @h _ (eqSetoid _) e fun _ _ hxy ↦ (eqSetoid_iff.mp hxy) ▸ e.refl _
  · intro hLEM S sS e hsub
    refine ⟨{p | ¬ e.r p.1 p.2}, @IsApartness.mk S sS {p | ¬ e.r p.1 p.2}
      (fun x hxx ↦ hxx (e.refl x)) (fun _ _ hxy hyx ↦ hxy (e.symm hyx)) ?_ ?_, fun x y ↦ ?_⟩
    · intro x y z hxz
      rcases hLEM (e.r x y) with hxy | hxy
      · exact Or.inr fun hyz ↦ hxz (e.trans hxy hyz)
      · exact Or.inl hxy
    · intro _ _ _ hxy hyz hxz
      exact hxy (e.trans hxz (e.symm (hsub hyz)))
    · exact ⟨fun hxy hnot ↦ hnot hxy, fun hnot ↦ (lem_iff_dne.mp hLEM) (e.r x y) hnot⟩

@[constructive_zf]
private def fin3TripleRel (P Q : Prop) (x y : ULift.{u} (Fin 3)) : Prop :=
  x = y ∨
    ((x.down = 0 ∧ y.down = 1 ∨ x.down = 1 ∧ y.down = 0) ∧ P) ∨
    ((x.down = 1 ∧ y.down = 2 ∨ x.down = 2 ∧ y.down = 1) ∧ Q)

@[constructive_zf]
private def fin3TripleSetoid {P Q : Prop} (hpq : ¬ (P ∧ Q)) : Setoid (ULift.{u} (Fin 3)) where
  r := fin3TripleRel P Q
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {x y} h ↦ by
        rcases h with rfl | ⟨h01 | h10, hp⟩ | ⟨h12 | h21, hq⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨Or.inr h01.symm, hp⟩)
        · exact Or.inr (Or.inl ⟨Or.inl h10.symm, hp⟩)
        · exact Or.inr (Or.inr ⟨Or.inr h12.symm, hq⟩)
        · exact Or.inr (Or.inr ⟨Or.inl h21.symm, hq⟩)
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hp⟩ | ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hq⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨⟨hy', hz⟩ | ⟨hy', hz⟩, _⟩ | ⟨⟨hy', hz⟩ | ⟨hy', hz⟩, hq⟩
          · exact Or.inr (Or.inl ⟨Or.inl ⟨hx, hy⟩, hp⟩)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact Or.inl (congrArg ULift.up (hx.trans hz.symm))
          · exact False.elim (hpq ⟨hp, hq⟩)
          · exact absurd (hy.symm.trans hy') (by decide)
        · rcases h₂ with rfl | ⟨⟨hy', hz⟩ | ⟨hy', hz⟩, _⟩ | ⟨⟨hy', _⟩ | ⟨hy', _⟩, _⟩
          · exact Or.inr (Or.inl ⟨Or.inr ⟨hx, hy⟩, hp⟩)
          · exact Or.inl (congrArg ULift.up (hx.trans hz.symm))
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact absurd (hy.symm.trans hy') (by decide)
        · rcases h₂ with rfl | ⟨⟨hy', _⟩ | ⟨hy', _⟩, _⟩ | ⟨⟨hy', hz⟩ | ⟨hy', hz⟩, _⟩
          · exact Or.inr (Or.inr ⟨Or.inl ⟨hx, hy⟩, hq⟩)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact Or.inl (congrArg ULift.up (hx.trans hz.symm))
        · rcases h₂ with rfl | ⟨⟨hy', _⟩ | ⟨hy', hz⟩, hp⟩ | ⟨⟨hy', hz⟩ | ⟨hy', hz⟩, _⟩
          · exact Or.inr (Or.inr ⟨Or.inr ⟨hx, hy⟩, hq⟩)
          · exact absurd (hy.symm.trans hy') (by decide)
          · exact False.elim (hpq ⟨hp, hq⟩)
          · exact Or.inl (congrArg ULift.up (hx.trans hz.symm))
          · exact absurd (hy.symm.trans hy') (by decide) }

@[constructive_zf]
private theorem fin3Triple_not_02 {P Q : Prop} (hpq : ¬ (P ∧ Q)) :
    ¬ (fin3TripleSetoid.{u} hpq).r ⟨0⟩ ⟨2⟩ := by
  rintro (hEq | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
  · exact absurd (congrArg ULift.down hEq) (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

@[constructive_zf]
private theorem fin3Triple_cotrans_imp_dml
    (h : ∀ {P Q : Prop} (hpq : ¬ (P ∧ Q)),
      let e := fin3TripleSetoid.{u} hpq
      ¬ e.r ⟨0⟩ ⟨2⟩ → ¬ e.r ⟨0⟩ ⟨1⟩ ∨ ¬ e.r ⟨1⟩ ⟨2⟩) : DeMorganLaw := by
  intro P Q hpq
  rcases h hpq (fin3Triple_not_02 hpq) with h01 | h12
  · exact Or.inl fun hp ↦ h01 (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hp⟩))
  · exact Or.inr fun hq ↦ h12 (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hq⟩))

/-- Section 4: the negation of every equivalence relation is an apartness relation if and only if
the nonconstructive De Morgan law (`DeMorganLaw`) holds. -/
@[constructive_zf]
theorem neg_equiv_isApartness_iff_dml :
    (∀ {S : Type u} (e : Setoid S), @IsApartness S e {p | ¬ e.r p.1 p.2}) ↔ DeMorganLaw := by
  constructor
  · exact fun h ↦ fin3Triple_cotrans_imp_dml fun hpq ↦
      (h (fin3TripleSetoid.{u} hpq)).cotrans (x := ⟨0⟩) (y := ⟨1⟩) (z := ⟨2⟩)
  · intro hdml S e
    refine ⟨fun x hxx ↦ hxx (e.refl x), fun _ _ hxy hyx ↦ hxy (e.symm hyx), ?_, ?_⟩
    · intro x y z hxz
      exact hdml (e.r x y) (e.r y z) fun ⟨hxy, hyz⟩ ↦ hxz (e.trans hxy hyz)
    · intro _ _ _ hxy hyz hxz
      exact hxy (e.trans hxz (e.symm hyz))

/-- Discrete-setoid variant of `neg_equiv_isApartness_iff_dml` where apartness extensionality is
checked against `eqSetoid S`. -/
@[constructive_zf]
theorem neg_equiv_isApartness_discrete_iff_dml :
    (∀ {S : Type u} (e : Setoid S), @IsApartness S (eqSetoid S) {p | ¬ e.r p.1 p.2}) ↔
      DeMorganLaw := by
  constructor
  · exact fun h ↦ fin3Triple_cotrans_imp_dml fun hpq ↦
      (h (fin3TripleSetoid.{u} hpq)).cotrans (x := ⟨0⟩) (y := ⟨1⟩) (z := ⟨2⟩)
  · intro hdml S e
    let _ : Setoid S := eqSetoid S
    refine ⟨fun x hxx ↦ hxx (e.refl x), fun _ _ hxy hyx ↦ hxy (e.symm hyx), ?_, ?_⟩
    · intro x y z hxz
      exact hdml (e.r x y) (e.r y z) fun ⟨hxy, hyz⟩ ↦ hxz (e.trans hxy hyz)
    · intro _ _ _ hxy hyz
      exact (eqSetoid_iff.mp hyz) ▸ hxy

/-- Bishop-set variant of `neg_equiv_isApartness_iff_dml`: the negation of every extensional
equivalence relation `e` on a Bishop set `(S, sS)` is an apartness relation on `(S, sS)` if and
only if `DeMorganLaw` holds. -/
@[constructive_zf]
theorem neg_equiv_isApartness_bishop_iff_dml :
    (∀ {S : Type u} [sS : Setoid S] (e : Setoid S),
      (∀ ⦃x y : S⦄, sS.r x y → e.r x y) →
        @IsApartness S sS {p | ¬ e.r p.1 p.2}) ↔ DeMorganLaw := by
  constructor
  · intro h
    refine neg_equiv_isApartness_discrete_iff_dml.mp fun e ↦ ?_
    exact @h _ (eqSetoid _) e fun _ _ hxy ↦ (eqSetoid_iff.mp hxy) ▸ e.refl _
  · intro hdml S sS e hsub
    refine @IsApartness.mk S sS {p | ¬ e.r p.1 p.2}
      (fun x hxx ↦ hxx (e.refl x)) (fun _ _ hxy hyx ↦ hxy (e.symm hyx)) ?_ ?_
    · intro x y z hxz
      exact hdml (e.r x y) (e.r y z) fun ⟨hxy, hyz⟩ ↦ hxz (e.trans hxy hyz)
    · intro _ _ _ hxy hyz hxz
      exact hxy (e.trans hxz (e.symm (hsub hyz)))

/-- Section 4: if the logical complement `Yᶜ` of every Bishop extensional subset `Y` is
contained in the apartness complement `apartCompl ap Y` (even for tight apartness), then
`MarkovPrinciple` holds. -/
@[constructive_zf]
theorem compl_subset_apartCompl_imp_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → Yᶜ ⊆ apartCompl ap Y) → MarkovPrinciple := by
  intro h a hna
  let _ : Setoid (ULift.{u} (ℕ → Bool)) := eqSetoid _
  let _ : IsTightApartness uCantorApart.{u} := instIsTightApartnessUCantor
  let Y : Set (ULift.{u} (ℕ → Bool)) := {uZeroSeq.{u}}
  have hnc : (⟨a⟩ : ULift.{u} (ℕ → Bool)) ∈ Yᶜ := by
    intro hmem
    exact hna (uSeq_eq_uZeroSeq_iff.mp hmem)
  have hap : (⟨a⟩, uZeroSeq.{u}) ∈ uCantorApart.{u} :=
    h (isExtSubset_eqSetoid _) hnc uZeroSeq.{u} rfl
  exact uCantorApart_uZeroSeq_iff.{u}.mp hap

/-- Section 4: if `apartCompl ap Y = Yᶜ` for every Bishop extensional subset `Y` of every set
with tight apartness, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem apartCompl_eq_compl_imp_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → apartCompl ap Y = Yᶜ) → MarkovPrinciple :=
  fun h ↦ compl_subset_apartCompl_imp_mp fun {_ _ ap _ _} hext _ hx ↦
    (h (ap := ap) hext).symm ▸ hx

/-- Constructive witness of non-vacuity for subset reversals: under `LEM`, every Bishop
extensional subset `Y` of a set with tight apartness is quasi-detachable. -/
@[constructive_zf]
theorem lem_imp_tight_extSubset_qdSubset (hLEM : LEM) :
    ∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] {Y : Set S},
      IsExtSubset Y → IsQDSubset ap Y := by
  intro S _ ap _ Y hext x y hy
  rcases hLEM ((x, y) ∈ ap) with hap | hnap
  · exact Or.inr hap
  · exact Or.inl (hext (Setoid.symm (IsTightApartness.tight hnap)) hy)

/-- Constructive witness of non-vacuity for relation reversals: under `LEM`, every extensional
irreflexive binary relation `α` on a set with tight apartness is strongly irreflexive. -/
@[constructive_zf]
theorem lem_imp_ext_irrefl_stronglyIrrefl (hLEM : LEM) :
    ∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] (α : SetRel S S),
      IsRelExtensional α → α.IsIrrefl → IsStronglyIrrefl ap α := by
  intro S _ ap _ α hext hirr ⟨x, y⟩ hxy
  rcases hLEM ((x, y) ∈ ap) with hap | hnap
  · exact hap
  · have hxx : (x, x) ∈ α :=
      hext (Setoid.refl x) (Setoid.symm (IsTightApartness.tight hnap)) hxy
    exact False.elim (hirr.irrefl x hxx)

/-- Section 4: a relation `α` on `(S, ≈)` is a weak co-quasiorder if it is irreflexive
(`α ⊆ coDiag S`) and co-transitive (`IsCotrans α`). -/
@[expose, constructive_zf]
def IsWeakCoquasiorder {S : Type*} [Setoid S] (α : SetRel S S) : Prop :=
  α ⊆ coDiag S ∧ IsCotrans α

@[constructive_zf]
theorem isWeakCoquasiorder_def {S : Type*} [Setoid S] (α : SetRel S S) :
    IsWeakCoquasiorder α = (α ⊆ coDiag S ∧ IsCotrans α) := rfl

@[constructive_zf, simp, grind =]
theorem isWeakCoquasiorder_iff {S : Type*} [Setoid S] {α : SetRel S S} :
    IsWeakCoquasiorder α ↔ α ⊆ coDiag S ∧ IsCotrans α := Iff.rfl

/-- Every co-quasiorder on a set with apartness is a weak co-quasiorder. -/
@[constructive_zf]
theorem IsCoquasiorder.isWeakCoquasiorder {S : Type*} [Setoid S] {ap α : SetRel S S}
    (hα : IsCoquasiorder ap α) [IsApartness ap] : IsWeakCoquasiorder α :=
  ⟨isStronglyIrrefl_imp_subset_coDiag hα.1, hα.2⟩

/-- Section 4: if every weak co-quasiorder on every set with tight apartness is a co-quasiorder,
then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem weakCoquasiorder_imp_coquasiorder_imp_mp :
    (∀ {S : Type u} [Setoid S] {ap : SetRel S S} [IsTightApartness ap] (α : SetRel S S),
      IsWeakCoquasiorder α → IsCoquasiorder ap α) → MarkovPrinciple := by
  intro h a hna
  let P : ULift.{u} (ℕ → Bool) → Prop := fun x ↦ x = uZeroSeq.{u} ∨ x = ⟨a⟩
  let S := {x : ULift.{u} (ℕ → Bool) // P x}
  let _ : Setoid S := eqSetoid S
  let apS : SetRel S S := restrictApart uCantorApart.{u} P
  let _ : IsTightApartness apS := instIsTightApartnessRestrictEq instIsTightApartnessUCantor P
  let z0 : S := ⟨uZeroSeq.{u}, Or.inl rfl⟩
  let za : S := ⟨⟨a⟩, Or.inr rfl⟩
  let α : SetRel S S := {p | p.1.1 = ⟨a⟩ ∧ p.2.1 = uZeroSeq.{u}}
  have hw : IsWeakCoquasiorder α := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩ heq
      have hval : x.1 = y.1 := congrArg Subtype.val (eqSetoid_iff.mp heq)
      exact hna (uSeq_eq_uZeroSeq_iff.mp (hx.symm.trans (hval.trans hy)))
    · intro x y z ⟨hx, hy⟩
      rcases z.2 with hz0 | hza
      · exact Or.inl ⟨hx, hz0⟩
      · exact Or.inr ⟨hza, hy⟩
  have hco : IsCoquasiorder apS α := h α hw
  exact uCantorApart_uZeroSeq_iff.{u}.mp
    (mem_restrictApart_iff.mp (hco.1 (⟨rfl, rfl⟩ : (za, z0) ∈ α)))

end ComparativeReversals

/-! ### Constructive Bishop Real Apartness and Real-Line Brouwerian Reversals -/

section BishopRealApartness

open PaperLib
open scoped PaperLib.BishopReal

/-- Equivalence between `LPO` and `BishopReal.LimitedPrincipleOfOmniscience`. -/
@[constructive_zf]
theorem lpo_iff_bishopReal_lpo : LPO ↔ BishopReal.LimitedPrincipleOfOmniscience := by
  rw [lpo_def, BishopReal.limitedPrincipleOfOmniscience_def]

/-- Equivalence between `MarkovPrinciple` and `BishopReal.MarkovPrinciple`. -/
@[constructive_zf]
theorem mp_iff_bishopReal_mp : MarkovPrinciple ↔ BishopReal.MarkovPrinciple := by
  rw [markovPrinciple_def, BishopReal.markovPrinciple_def]

/-- Equivalence between `LPO` on `ℕ → Bool` and the `{0, 1}`-valued formulation on `ℕ → ℕ`. -/
@[constructive_zf]
theorem lpo_iff_nat_binary :
    LPO ↔ ∀ a : ℕ → ℕ, (∀ n : ℕ, a n = 0 ∨ a n = 1) →
      (∀ n : ℕ, a n = 0) ∨ (∃ n : ℕ, a n = 1) :=
  lpo_iff_bishopReal_lpo.trans BishopReal.limitedPrincipleOfOmniscience_iff_nat_binary

/-- Equivalence between `MarkovPrinciple` on `ℕ → Bool` and the `{0, 1}`-valued formulation on
`ℕ → ℕ`. -/
@[constructive_zf]
theorem markovPrinciple_iff_nat_binary :
    MarkovPrinciple ↔ ∀ a : ℕ → ℕ, (∀ n : ℕ, a n = 0 ∨ a n = 1) →
      ¬ (∀ n : ℕ, a n = 0) → ∃ n : ℕ, a n = 1 :=
  mp_iff_bishopReal_mp.trans BishopReal.markovPrinciple_iff_nat_binary

/-- Canonical tight apartness relation on `BishopReal`: `(x, y) ∈ bishopRealApart` iff
`BishopReal.Apart x y` (`x < y ∨ y < x`). -/
@[expose, constructive_zf]
def bishopRealApart : SetRel BishopReal BishopReal :=
  {p | BishopReal.Apart p.1 p.2}

/-- Unfolding lemma for `bishopRealApart`. -/
@[constructive_zf]
theorem bishopRealApart_def : bishopRealApart = {p | BishopReal.Apart p.1 p.2} :=
  rfl

/-- Membership characterization for `bishopRealApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_bishopRealApart_iff {x y : BishopReal} :
    (x, y) ∈ bishopRealApart ↔ BishopReal.Apart x y :=
  Iff.rfl

/-- Constructive proof that `(BishopReal, BishopReal.instSetoidBishopReal, bishopRealApart)` is a
set with tight apartness. -/
@[constructive_zf]
theorem instIsTightApartnessBishopReal :
    @IsTightApartness BishopReal BishopReal.instSetoidBishopReal bishopRealApart := by
  refine @IsTightApartness.mk BishopReal BishopReal.instSetoidBishopReal bishopRealApart ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact BishopReal.apart_irrefl x hx
    · intro x y h
      exact BishopReal.apart_symm h
    · intro x y z hxz
      exact BishopReal.apart_cotrans y hxz
    · intro x y z hxy hyz
      exact (BishopReal.apart_equiv_congr (BishopReal.equiv_refl x) hyz).mp hxy
  · intro x y hnot
    exact BishopReal.equiv_of_not_apart hnot

/-- On `BishopReal`, the singleton apartness complement `singletonApartCompl bishopRealApart 0`
is a quasi-detachable subset. -/
@[constructive_zf]
theorem bishopReal_singletonApartCompl_zero_isQDSubset :
    IsQDSubset bishopRealApart (singletonApartCompl bishopRealApart (0 : BishopReal)) := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  exact singletonApartCompl_isQDSubset (0 : BishopReal)

/-- Constructive equivalence on `BishopReal`: deciding `x ≈ 0 ∨ (x, 0) ∈ bishopRealApart` for all
`x : BishopReal` is equivalent to `LPO`. -/
@[constructive_zf]
theorem bishopReal_apart_zero_decidable_iff_lpo :
    (∀ x : BishopReal, x ≈ 0 ∨ (x, 0) ∈ bishopRealApart) ↔ LPO := by
  constructor
  · intro h a
    rcases h (BishopReal.binarySeries a) with heq | hap
    · refine Or.inl fun n ↦ ?_
      cases hn : a n
      · rfl
      · have hle : BishopReal.ofRat (BishopReal.BishopRat.halfPow (n + 1)) ≤ 0 :=
          (BishopReal.le_equiv_congr (BishopReal.equiv_refl _) heq).mp
            (BishopReal.halfPow_succ_le_binarySeries_of_true a hn)
        have hpos : (0 : BishopReal) < BishopReal.ofRat (BishopReal.BishopRat.halfPow (n + 1)) :=
          (BishopReal.ofRat_lt_ofRat_iff 0 _).mpr (BishopReal.BishopRat.halfPow_pos (n + 1))
        exact False.elim (hle hpos)
    · rw [mem_bishopRealApart_iff, BishopReal.apart_iff] at hap
      rcases hap with hlt | hgt
      · exact False.elim (BishopReal.binarySeries_nonneg a hlt)
      · exact Or.inr (BishopReal.exists_true_of_binarySeries_pos a hgt)
  · intro hLPO x
    let a : ℕ → Bool := fun n ↦
      @decide (BishopReal.BishopRat.twoMulHalfPow n < (x.seq n - (0 : BishopReal).seq n).abs)
        (BishopReal.BishopRat.decidableLT _ _)
    rcases hLPO a with hfalse | ⟨n, htrue⟩
    · refine Or.inl ((BishopReal.equiv_iff x 0).mpr fun n ↦ ?_)
      exact BishopReal.BishopRat.not_lt.mp
        (@of_decide_eq_false _ (BishopReal.BishopRat.decidableLT _ _) (hfalse n))
    · refine Or.inr (mem_bishopRealApart_iff.mpr ?_)
      let d : BishopReal.BishopRat := x.seq n - (0 : BishopReal).seq n
      have hgt : BishopReal.BishopRat.twoMulHalfPow n < d.abs :=
        @of_decide_eq_true _ (BishopReal.BishopRat.decidableLT _ _) htrue
      have hd_abs_pos : (0 : BishopReal.BishopRat) < d.abs :=
        BishopReal.BishopRat.lt_trans (BishopReal.BishopRat.twoMulHalfPow_pos n) hgt
      rcases BishopReal.BishopRat.lt_trichotomy d 0 with hd_lt | hd_eq | hd_gt
      · have habs_neg : d.abs = -d :=
          BishopReal.BishopRat.abs_of_nonpos (BishopReal.BishopRat.le_of_lt hd_lt)
        have hlt0 : BishopReal.BishopRat.twoMulHalfPow n < (0 : BishopReal).seq n - x.seq n := by
          rw [habs_neg, BishopReal.BishopRat.neg_sub] at hgt
          exact hgt
        exact Or.inl ⟨n, hlt0⟩
      · have habs_zero : d.abs ≈ᵣ 0 := (BishopReal.BishopRat.abs_eq_zero_iff d).mpr hd_eq
        exact False.elim (BishopReal.BishopRat.lt_irrefl 0
          (BishopReal.BishopRat.lt_equiv_congr_right habs_zero hd_abs_pos))
      · have habs_pos : d.abs = d :=
          BishopReal.BishopRat.abs_of_nonneg (BishopReal.BishopRat.le_of_lt hd_gt)
        have hgt0 : BishopReal.BishopRat.twoMulHalfPow n < x.seq n - (0 : BishopReal).seq n := by
          rw [habs_pos] at hgt
          exact hgt
        exact Or.inr ⟨n, hgt0⟩

/-- Constructive equivalence on `BishopReal`: `¬ (x ≈ 0) → (x, 0) ∈ bishopRealApart` for all
`x : BishopReal` is equivalent to `MarkovPrinciple`. -/
@[constructive_zf]
theorem bishopReal_not_equiv_zero_imp_apart_iff_mp :
    (∀ x : BishopReal, ¬ (x ≈ 0) → (x, 0) ∈ bishopRealApart) ↔ MarkovPrinciple :=
  BishopReal.markovPrinciple_iff_apart_zero_of_not_equiv.symm.trans mp_iff_bishopReal_mp.symm

/-- Induced `Setoid` on a dependent sum `Σ y : BishopReal, P y` comparing first projections via
`BishopReal.Equiv`. -/
@[expose, constructive_zf]
def bishopSigmaSetoid (P : BishopReal → Type) : Setoid (Σ y : BishopReal, P y) where
  r a b := a.1 ≈ b.1
  iseqv :=
    ⟨fun a ↦ BishopReal.equiv_refl a.1,
     fun h ↦ BishopReal.equiv_symm h,
     fun h₁ h₂ ↦ BishopReal.equiv_trans h₁ h₂⟩

/-- Unfolding lemma for `bishopSigmaSetoid`. -/
@[constructive_zf]
theorem bishopSigmaSetoid_def (P : BishopReal → Type) (a b : Σ y : BishopReal, P y) :
    (bishopSigmaSetoid P).r a b = (a.1 ≈ b.1) :=
  rfl

/-- Equivalence characterization of `bishopSigmaSetoid`. -/
@[constructive_zf, simp, grind =]
theorem bishopSigmaSetoid_iff {P : BishopReal → Type} {a b : Σ y : BishopReal, P y} :
    (bishopSigmaSetoid P).r a b ↔ a.1 ≈ b.1 :=
  Iff.rfl

/-- Induced apartness relation on `Σ y : BishopReal, P y` pulling back `bishopRealApart` along
the first projection. -/
@[expose, constructive_zf]
def bishopSigmaApart (P : BishopReal → Type) :
    SetRel (Σ y : BishopReal, P y) (Σ y : BishopReal, P y) :=
  {p | (p.1.1, p.2.1) ∈ bishopRealApart}

/-- Unfolding lemma for `bishopSigmaApart`. -/
@[constructive_zf]
theorem bishopSigmaApart_def (P : BishopReal → Type) :
    bishopSigmaApart P = {p | (p.1.1, p.2.1) ∈ bishopRealApart} :=
  rfl

/-- Membership characterization for `bishopSigmaApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_bishopSigmaApart_iff {P : BishopReal → Type} {a b : Σ y : BishopReal, P y} :
    (a, b) ∈ bishopSigmaApart P ↔ (a.1, b.1) ∈ bishopRealApart :=
  Iff.rfl

@[constructive_zf]
private def twoPointFamily (x : BishopReal) (y : BishopReal) : Type :=
  PLift (y ≈ 0) ⊕ PLift (y ≈ x)

@[constructive_zf]
private def twoPointIndicator (x : BishopReal) : (Σ y : BishopReal, twoPointFamily x y) → BishopReal
  | ⟨_, Sum.inl _⟩ => 0
  | ⟨_, Sum.inr _⟩ => 1

@[constructive_zf]
private theorem twoPointIndicator_isExtMap {x : BishopReal} (hx : ¬ (x ≈ 0)) :
    @IsExtMap (Σ y : BishopReal, twoPointFamily x y) BishopReal
      (bishopSigmaSetoid (twoPointFamily x))
      BishopReal.instSetoidBishopReal (twoPointIndicator x) := by
  rintro ⟨ya, ha⟩ ⟨yb, hb⟩ hyab
  rcases ha with ⟨ha0⟩ | ⟨hax⟩ <;> rcases hb with ⟨hb0⟩ | ⟨hbx⟩
  · exact BishopReal.equiv_refl 0
  · have hx0 : x ≈ 0 :=
      BishopReal.equiv_trans (BishopReal.equiv_symm hbx.down)
        (BishopReal.equiv_trans (BishopReal.equiv_symm hyab) ha0.down)
    exact False.elim (hx hx0)
  · have hx0 : x ≈ 0 :=
      BishopReal.equiv_trans (BishopReal.equiv_symm hax.down)
        (BishopReal.equiv_trans hyab hb0.down)
    exact False.elim (hx hx0)
  · exact BishopReal.equiv_refl 1

@[constructive_zf]
private def twoPointSelf (x : BishopReal) : Σ y : BishopReal, twoPointFamily x y :=
  ⟨x, Sum.inr ⟨BishopReal.equiv_refl x⟩⟩

@[constructive_zf]
private def twoPointZero (x : BishopReal) : Σ y : BishopReal, twoPointFamily x y :=
  ⟨0, Sum.inl ⟨BishopReal.equiv_refl 0⟩⟩

@[constructive_zf]
private theorem one_zero_mem_bishopRealApart :
    ((1 : BishopReal), (0 : BishopReal)) ∈ bishopRealApart :=
  mem_bishopRealApart_iff.mpr (Or.inr BishopReal.zero_lt_one)

@[constructive_zf]
private theorem bishopReal_subset_seMap_mp :
    (∀ (P : BishopReal → Type)
      (f : (Σ y : BishopReal, P y) → BishopReal),
      @IsExtMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal f →
      @IsSEMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal
        (bishopSigmaApart P)
        bishopRealApart f) →
      MarkovPrinciple := by
  intro h
  refine bishopReal_not_equiv_zero_imp_apart_iff_mp.mp fun x hx ↦ ?_
  have hse := h (twoPointFamily x) (twoPointIndicator x) (twoPointIndicator_isExtMap hx)
  have h1 : (twoPointIndicator x (twoPointSelf x),
      twoPointIndicator x (twoPointZero x)) ∈ bishopRealApart :=
    one_zero_mem_bishopRealApart
  have h2 := hse.2 h1
  exact h2

@[constructive_zf]
private theorem bishopReal_not_equiv_imp_apart (hMP : MarkovPrinciple)
    {x y : BishopReal} (hne : ¬ (x ≈ y)) : (x, y) ∈ bishopRealApart := by
  have hsub_ne : ¬ (x - y ≈ 0) := by
    intro hsub0
    have heq : x ≈ y :=
      calc x ≈ x + 0 := BishopReal.equiv_symm (BishopReal.add_zero_equiv x)
        _ ≈ x + (-y + y) :=
            BishopReal.add_equiv_congr_right
              (BishopReal.equiv_symm (BishopReal.neg_add_cancel_equiv y))
        _ ≈ (x - y) + y :=
            BishopReal.equiv_symm (BishopReal.add_assoc_equiv x (-y) y)
        _ ≈ 0 + y := BishopReal.add_equiv_congr_left hsub0
        _ ≈ y := BishopReal.zero_add_equiv y
    exact hne heq
  have hap_sub : BishopReal.Apart (x - y) 0 :=
    bishopReal_not_equiv_zero_imp_apart_iff_mp.mpr hMP (x - y) hsub_ne
  refine mem_bishopRealApart_iff.mpr ?_
  rcases hap_sub with hlt | hgt
  · have hpos : (0 : BishopReal) < y - x := by
      rw [← BishopReal.neg_sub]
      exact BishopReal.neg_pos_iff.mpr hlt
    exact Or.inl (BishopReal.sub_pos_iff_lt.mp hpos)
  · exact Or.inr (BishopReal.sub_pos_iff_lt.mp hgt)

@[constructive_zf]
private theorem bishopReal_subset_seMap_mpr (hMP : MarkovPrinciple) :
    ∀ (P : BishopReal → Type)
      (f : (Σ y : BishopReal, P y) → BishopReal),
      @IsExtMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal f →
      @IsSEMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal
        (bishopSigmaApart P)
        bishopRealApart f := by
  intro P f hext
  refine ⟨hext, fun {a b} hf ↦ ?_⟩
  have hne : ¬ (a.1 ≈ b.1) := fun hab ↦
    BishopReal.not_equiv_of_apart hf (hext hab)
  exact mem_bishopSigmaApart_iff.mpr (bishopReal_not_equiv_imp_apart hMP hne)

/-- Constructive equivalence on `BishopReal` (repairing the Section 3.1.1 prose remark at
`lines 1218–1220` that strong extensionality of all total maps `ℝ → ℝ` implies `MP`): every
extensional map from every Bishop subset `Σ y : BishopReal, P y` (`P : BishopReal → Type`) into
`BishopReal` is strongly extensional if and only if `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_subset_seMap_iff_mp :
    (∀ (P : BishopReal → Type)
      (f : (Σ y : BishopReal, P y) → BishopReal),
      @IsExtMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal f →
      @IsSEMap (Σ y : BishopReal, P y) BishopReal
        (bishopSigmaSetoid P)
        BishopReal.instSetoidBishopReal
        (bishopSigmaApart P)
        bishopRealApart f) ↔
      MarkovPrinciple :=
  ⟨bishopReal_subset_seMap_mp, bishopReal_subset_seMap_mpr⟩

/-- The Bishop equivalence class of `0` in `BishopReal`: `{y : BishopReal | y ≈ 0}`. -/
@[expose, constructive_zf]
def bishopZeroClass : Set BishopReal :=
  {y : BishopReal | y ≈ 0}

/-- Unfolding lemma for `bishopZeroClass`. -/
@[constructive_zf]
theorem bishopZeroClass_def : bishopZeroClass = {y : BishopReal | y ≈ 0} :=
  rfl

/-- Membership characterization for `bishopZeroClass`. -/
@[constructive_zf, simp, grind =]
theorem mem_bishopZeroClass_iff {y : BishopReal} : y ∈ bishopZeroClass ↔ y ≈ 0 :=
  Iff.rfl

/-- `bishopZeroClass` is a Bishop extensional subset of `BishopReal`. -/
@[constructive_zf]
theorem bishopZeroClass_isExtSubset : IsExtSubset bishopZeroClass :=
  equivClass_isExtSubset (0 : BishopReal)

/-- Constructive equivalence on `BishopReal` (`senegcom` (i)):
`singletonApartCompl bishopRealApart (0 : BishopReal)` is strongly detachable in `BishopReal` if
and only if `LPO` holds. -/
@[constructive_zf]
theorem bishopReal_singletonApartCompl_zero_sd_iff_lpo :
    IsSDSubset bishopRealApart (singletonApartCompl bishopRealApart (0 : BishopReal)) ↔ LPO := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  constructor
  · intro hsd
    refine bishopReal_apart_zero_decidable_iff_lpo.mp fun x ↦ ?_
    rcases hsd x with hin | hcompl
    · exact Or.inr (mem_singletonApartCompl_iff.mp hin)
    · exact Or.inl (mem_apartCompl_singletonApartCompl_imp_equiv hcompl)
  · intro hLPO x
    rcases bishopReal_apart_zero_decidable_iff_lpo.mpr hLPO x with hx0 | hap
    · refine Or.inr fun y hy ↦ ?_
      exact IsApartness.symm
        (IsApartness.ext_right (mem_singletonApartCompl_iff.mp hy) (BishopReal.equiv_symm hx0))
    · exact Or.inl (mem_singletonApartCompl_iff.mpr hap)

/-- `BishopReal`-based Brouwerian reversal for `senegcom` (i): if
`singletonApartCompl bishopRealApart (0 : BishopReal)` is strongly detachable in `BishopReal`,
then `LPO` holds. -/
@[constructive_zf]
theorem bishopReal_singletonApartCompl_zero_sd_imp_lpo :
    IsSDSubset bishopRealApart (singletonApartCompl bishopRealApart (0 : BishopReal)) → LPO :=
  bishopReal_singletonApartCompl_zero_sd_iff_lpo.mp

/-- Constructive equivalence on `BishopReal` (`senegcom` (iii)):
`singletonApartCompl bishopRealApart (0 : BishopReal)` is detachable in `BishopReal` if and
only if `LPO` holds. -/
@[constructive_zf]
theorem bishopReal_singletonApartCompl_zero_d_iff_lpo :
    IsDSubset (singletonApartCompl bishopRealApart (0 : BishopReal)) ↔ LPO := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  constructor
  · intro hd
    refine bishopReal_apart_zero_decidable_iff_lpo.mp fun x ↦ ?_
    rcases hd x with hin | hnot
    · exact Or.inr (mem_singletonApartCompl_iff.mp hin)
    · refine Or.inl (IsTightApartness.tight (ap := bishopRealApart) fun hap ↦ ?_)
      exact hnot (mem_singletonApartCompl_iff.mpr hap)
  · intro hLPO
    exact senegcom_v_forward (bishopReal_singletonApartCompl_zero_sd_iff_lpo.mpr hLPO)

/-- `BishopReal`-based Brouwerian reversal for `senegcom` (iii): if
`singletonApartCompl bishopRealApart (0 : BishopReal)` is detachable in `BishopReal`, then `LPO`
holds. -/
@[constructive_zf]
theorem bishopReal_singletonApartCompl_zero_d_imp_lpo :
    IsDSubset (singletonApartCompl bishopRealApart (0 : BishopReal)) → LPO :=
  bishopReal_singletonApartCompl_zero_d_iff_lpo.mp

/-- Constructive equivalence on `BishopReal` (`senegcom` (iv)): for every `x : BishopReal` with
`¬ (x ≈ 0)`, every extensional detachable subset of `{y : BishopReal // y ≈ 0 ∨ y ≈ x}` is
quasi-detachable if and only if `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_pair_dSubset_imp_qdSubset_iff_mp :
    (∀ x : BishopReal, ¬ (x ≈ 0) →
      ∀ Y : Set {y : BishopReal // y ≈ 0 ∨ y ≈ x},
        @IsExtSubset _ (subtypeSetoid _) Y →
          IsDSubset Y →
            @IsQDSubset {y : BishopReal // y ≈ 0 ∨ y ≈ x}
              (restrictApart bishopRealApart (fun y : BishopReal ↦ y ≈ 0 ∨ y ≈ x)) Y) ↔
      MarkovPrinciple := by
  constructor
  · intro h
    refine bishopReal_not_equiv_zero_imp_apart_iff_mp.mp fun x hx ↦ ?_
    let P : BishopReal → Prop := fun y ↦ y ≈ 0 ∨ y ≈ x
    let z0 : {y : BishopReal // P y} := ⟨0, Or.inl (BishopReal.equiv_refl 0)⟩
    let zx : {y : BishopReal // P y} := ⟨x, Or.inr (BishopReal.equiv_refl x)⟩
    let Y : Set {y : BishopReal // P y} := {z | z.1 ≈ 0}
    have hext : @IsExtSubset _ (subtypeSetoid P) Y := by
      intro a b hab ha
      exact BishopReal.equiv_trans (BishopReal.equiv_symm (subtypeSetoid_iff.mp hab)) ha
    have hd : IsDSubset Y := by
      rintro ⟨y, hy0 | hyx⟩
      · exact Or.inl hy0
      · refine Or.inr fun (hy0 : y ≈ 0) ↦ ?_
        exact hx (BishopReal.equiv_trans (BishopReal.equiv_symm hyx) hy0)
    have hqd := h x hx Y hext hd
    rcases hqd zx z0 (BishopReal.equiv_refl 0) with hmem | hap
    · exact False.elim (hx hmem)
    · exact mem_restrictApart_iff.mp hap
  · intro hMP x _ Y hext hd a b hb
    rcases hd a with ha | hna
    · exact Or.inl ha
    · have hne : ¬ (a.1 ≈ b.1) := fun hab ↦
        hna (hext (subtypeSetoid_iff.mpr (BishopReal.equiv_symm hab)) hb)
      exact Or.inr (mem_restrictApart_iff.mpr (bishopReal_not_equiv_imp_apart hMP hne))

/-- `BishopReal`-based Brouwerian reversal for `senegcom` (iv) using `{y : BishopReal | y ≈ 0 ∨
y ≈ x}`: if for every `x : BishopReal` with `¬ (x ≈ 0)` every extensional detachable subset of
`{y : BishopReal // y ≈ 0 ∨ y ≈ x}` is quasi-detachable, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_pair_dSubset_imp_qdSubset_imp_mp :
    (∀ x : BishopReal, ¬ (x ≈ 0) →
      ∀ Y : Set {y : BishopReal // y ≈ 0 ∨ y ≈ x},
        @IsExtSubset _ (subtypeSetoid _) Y →
          IsDSubset Y →
            @IsQDSubset {y : BishopReal // y ≈ 0 ∨ y ≈ x}
              (restrictApart bishopRealApart (fun y : BishopReal ↦ y ≈ 0 ∨ y ≈ x)) Y) →
      MarkovPrinciple :=
  bishopReal_pair_dSubset_imp_qdSubset_iff_mp.mp

/-- Constructive equivalence on `BishopReal` (`senegcom` (vi)): `bishopZeroClass` is
quasi-detachable in `BishopReal` if and only if `LPO` holds. -/
@[constructive_zf]
theorem bishopReal_singleton_zero_qd_iff_lpo :
    IsQDSubset bishopRealApart bishopZeroClass ↔ LPO := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  constructor
  · intro hqd
    refine bishopReal_apart_zero_decidable_iff_lpo.mp fun x ↦ ?_
    rcases hqd x (0 : BishopReal) (mem_bishopZeroClass_iff.mpr (BishopReal.equiv_refl 0)) with
        hmem | hap
    · exact Or.inl (mem_bishopZeroClass_iff.mp hmem)
    · exact Or.inr hap
  · intro hLPO x y hy
    rcases bishopReal_apart_zero_decidable_iff_lpo.mpr hLPO x with hx0 | hap
    · exact Or.inl (mem_bishopZeroClass_iff.mpr hx0)
    · exact Or.inr
        (IsApartness.ext_right hap (BishopReal.equiv_symm (mem_bishopZeroClass_iff.mp hy)))

/-- `BishopReal`-based Brouwerian reversal for `senegcom` (vi): if `bishopZeroClass` is
quasi-detachable in `BishopReal`, then `LPO` holds. -/
@[constructive_zf]
theorem bishopReal_singleton_zero_qd_imp_lpo :
    IsQDSubset bishopRealApart bishopZeroClass → LPO :=
  bishopReal_singleton_zero_qd_iff_lpo.mp

/-- Constructive equivalence on `BishopReal` (Section 4):
`bishopZeroClassᶜ ⊆ apartCompl bishopRealApart bishopZeroClass` if and only if
`MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_compl_subset_apartCompl_iff_mp :
    (bishopZeroClassᶜ ⊆ apartCompl bishopRealApart bishopZeroClass) ↔ MarkovPrinciple := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  constructor
  · intro hsub
    refine bishopReal_not_equiv_zero_imp_apart_iff_mp.mp fun x hx ↦ ?_
    have hne : x ∈ bishopZeroClassᶜ := fun heq ↦ hx (mem_bishopZeroClass_iff.mp heq)
    exact hsub hne (0 : BishopReal) (mem_bishopZeroClass_iff.mpr (BishopReal.equiv_refl 0))
  · intro hMP x hx y hy
    have hap0 : (x, (0 : BishopReal)) ∈ bishopRealApart :=
      bishopReal_not_equiv_zero_imp_apart_iff_mp.mpr hMP x
        (fun h ↦ hx (mem_bishopZeroClass_iff.mpr h))
    exact IsApartness.ext_right hap0 (BishopReal.equiv_symm (mem_bishopZeroClass_iff.mp hy))

/-- `BishopReal`-based Brouwerian reversal (Section 4): if
`bishopZeroClassᶜ ⊆ apartCompl bishopRealApart bishopZeroClass`, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_compl_subset_apartCompl_imp_mp :
    (bishopZeroClassᶜ ⊆ apartCompl bishopRealApart bishopZeroClass) → MarkovPrinciple :=
  bishopReal_compl_subset_apartCompl_iff_mp.mp

/-- Constructive equivalence on `BishopReal` (Section 4):
`apartCompl bishopRealApart bishopZeroClass = bishopZeroClassᶜ` if and only if
`MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_apartCompl_eq_compl_iff_mp :
    (apartCompl bishopRealApart bishopZeroClass = bishopZeroClassᶜ) ↔ MarkovPrinciple := by
  let _ : IsTightApartness bishopRealApart := instIsTightApartnessBishopReal
  constructor
  · intro heq
    exact bishopReal_compl_subset_apartCompl_iff_mp.mp (fun _ hx ↦ heq ▸ hx)
  · intro hMP
    exact Set.Subset.antisymm (apartCompl_subset_compl bishopRealApart)
      (bishopReal_compl_subset_apartCompl_iff_mp.mpr hMP)

/-- `BishopReal`-based Brouwerian reversal (Section 4): if
`apartCompl bishopRealApart bishopZeroClass = bishopZeroClassᶜ`, then `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_apartCompl_eq_compl_imp_mp :
    (apartCompl bishopRealApart bishopZeroClass = bishopZeroClassᶜ) → MarkovPrinciple :=
  bishopReal_apartCompl_eq_compl_iff_mp.mp

/-- Constructive equivalence on `BishopReal` (Section 3.1.3): every extensional irreflexive
binary relation on `BishopReal` is strongly irreflexive with respect to `bishopRealApart` if and
only if `MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_irrefl_imp_stronglyIrrefl_iff_mp :
    (∀ α : SetRel BishopReal BishopReal,
      IsRelExtensional α → α.IsIrrefl → IsStronglyIrrefl bishopRealApart α) ↔
      MarkovPrinciple := by
  constructor
  · intro h
    refine bishopReal_not_equiv_zero_imp_apart_iff_mp.mp fun x hx ↦ ?_
    let α : SetRel BishopReal BishopReal := {p | p.1 ≈ x ∧ p.2 ≈ 0}
    have hext : IsRelExtensional α := by
      intro a a' b b' ha hb ⟨ha1, hb2⟩
      exact ⟨BishopReal.equiv_trans (BishopReal.equiv_symm ha) ha1,
        BishopReal.equiv_trans (BishopReal.equiv_symm hb) hb2⟩
    have hirr : α.IsIrrefl := by
      refine ⟨fun y hyy ↦ ?_⟩
      exact hx (BishopReal.equiv_trans (BishopReal.equiv_symm hyy.1) hyy.2)
    have hstr : IsStronglyIrrefl bishopRealApart α := h α hext hirr
    exact hstr (⟨BishopReal.equiv_refl x, BishopReal.equiv_refl 0⟩ : (x, (0 : BishopReal)) ∈ α)
  · intro hMP α hext hirr ⟨x, y⟩ hxy
    have hne : ¬ (x ≈ y) := fun heq ↦
      hirr.irrefl x (hext (BishopReal.equiv_refl x) (BishopReal.equiv_symm heq) hxy)
    exact bishopReal_not_equiv_imp_apart hMP hne

/-- `BishopReal`-based Brouwerian reversal (Section 3.1.3): if every extensional irreflexive
binary relation on `BishopReal` is strongly irreflexive with respect to `bishopRealApart`, then
`MarkovPrinciple` holds. -/
@[constructive_zf]
theorem bishopReal_irrefl_imp_stronglyIrrefl_imp_mp :
    (∀ α : SetRel BishopReal BishopReal,
      IsRelExtensional α → α.IsIrrefl → IsStronglyIrrefl bishopRealApart α) →
      MarkovPrinciple :=
  bishopReal_irrefl_imp_stronglyIrrefl_iff_mp.mp

end BishopRealApartness

end Papers.arxiv_2304_07290
