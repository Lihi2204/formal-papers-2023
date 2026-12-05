module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Papers.arxiv_2303_05765.MainResults

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Nontrivial Intended-Domain Witnesses and VP Cover Verification

This module verifies under standard Lean axioms that the class-3 exponent-3 Burnside–Levi group
`WitnessCoverGroup` of order $3^{17}$ and its central order-$3$ subgroup `witnessKernel`
constructed in `BurnsideLeviGroup.lean` form a genuine nontrivial VP cover for the $2$-nilpotent
variety $\mathcal{N}_2 = \{[[x_0, x_1], x_2]\}$ (`V2 := {centerByCenterWord 1 (FreeGroup.of 0)}`),
and crosses this cover with `Multiplicative (ZMod 2)` to jointly inhabit all main theorems of
`arXiv:2303.05765` on a concrete finite non-abelian nilpotent group with nontrivial
$\mathcal{V}\tilde{B_0}$-invariant of order $3$:

1. **VP cover of `WitnessQuotient := WitnessCoverGroup ⧸ witnessKernel`**:
   We show that `Group.verbalSubgroup WitnessCoverGroup V2 = witnessGamma3Subgroup`, that
   `witnessKernel` is a marginal VP subgroup of `WitnessCoverGroup`, that
   `FreeGroup.lift witnessGen : FreeGroup (Fin 5) →* WitnessCoverGroup` is surjective, and that
   in the 5-generator Bogomolov quotient `M = FreeGroup (Fin 5) ⧸ bogomolovRelatorSubgroup V2 F₅ R`
   the triple commutator `[[a, b], c]` is central, trilinear, completely alternating, of order
   dividing $3$, and kills the six triples from `killed_witnessGen_triples`, yielding
   `Nat.card (Group.verbalSubgroup M V2) ≤ 81`, hence `Nat.card (bogomolovInvariant V2
   WitnessQuotient) = 3` and `IsVPCover V2 (quotientExtension witnessKernel)`.
2. **Product VP cover and joint non-vacuity witnesses**:
   Crossing with `Multiplicative (ZMod 2)` gives a finite non-abelian nilpotent group
   `WitnessProdGroup := WitnessQuotient × Multiplicative (ZMod 2)` of order $2 \cdot 3^{16}$ with
   nontrivial VP cover `witnessProdExtension` (`bogomolovInvariant V2 WitnessProdGroup ≃*
   Multiplicative (ZMod 3)`), proper Sylow $3$-subgroup `witnessProdSylowSubgroup` of index $2$,
   and joint intended-domain witnesses instantiating
   `exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf`,
   `exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index`,
   `exists_subgroup_bogomolovInvariant_sylow_mulEquiv_commutator_sylow`,
   `exists_subgroup_bogomolovInvariant_mulEquiv_commutator_coprimeOrder`,
   `exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant`,
   `exponent_commutator_dvd_index_of_isCyclic`, `sylow_bogomolovInvariant_prod_mulEquiv`, and
   `sylow_bogomolovInvariant_mulEquiv_of_isNilpotent`.

## Main declarations

* `Papers.«arxiv-2303.05765».witnessWordSet`, `Papers.«arxiv-2303.05765».WitnessQuotient`
* `Papers.«arxiv-2303.05765».isMarginalVPSubgroup_witnessKernel`,
  `Papers.«arxiv-2303.05765».card_bogomolovInvariant_witnessQuotient`,
  `Papers.«arxiv-2303.05765».isVPCover_witnessKernel`
* `Papers.«arxiv-2303.05765».WitnessProdGroup`, `Papers.«arxiv-2303.05765».witnessProdExtension`,
  `Papers.«arxiv-2303.05765».isVPCover_witnessProdExtension`,
  `Papers.«arxiv-2303.05765».witness_main_theorems_joint`,
  `Papers.«arxiv-2303.05765».witness_corollaries_joint`,
  `Papers.«arxiv-2303.05765».powSubgroup_ne_sylow_witness`

## Source correspondence

Provides concrete intended-domain non-vacuity verification for all main definitions and theorems
of `main.tex` (`\label{c3.2}`, `\label{t3.4}`, `\label{c3.5}`,
`\label{c3.6}`, `\label{c3.7}`, `\label{l3.8}`, `\label{l3.9}`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

/-! ### 1. The 2-Nilpotent Variety `witnessWordSet` and `WitnessQuotient` -/

section WitnessSetup

/-- The $2$-nilpotent outer commutator word set `{centerByCenterWord 1 (FreeGroup.of 0)}`
(`= {nilpotentWordNat 2} = {[[x₀, x₁], x₂]}`). -/
abbrev witnessWordSet : Set (FreeGroup ℕ) :=
  {centerByCenterWord 1 (FreeGroup.of 0)}

/-- `FreeGroup.of 0` is an outer commutator word supported in `< 1`. -/
theorem isOuterCommWordIn_one_of_zero : IsOuterCommWordIn 1 (FreeGroup.of 0) :=
  (isOuterCommWordIn_def 1 (FreeGroup.of 0)).mpr ⟨{0}, by simp, .of 0⟩

/-- `witnessWordSet` equals `{nilpotentWordNat 2}`. -/
theorem witnessWordSet_eq_nilpotentWordNat_two :
    witnessWordSet = {nilpotentWordNat 2} := by
  rw [witnessWordSet, centerByCenterWord_def]
  change {commElem (commElem (FreeGroup.of 0) (FreeGroup.of 1)) (FreeGroup.of 2)} =
    {nilpotentWordNat 2}
  rw [nilpotentWordNat_succ, nilpotentWordNat_succ, nilpotentWordNat_zero]

/-- `witnessWordSet` is a set of outer commutator words. -/
theorem isOuterCommWordSet_witnessWordSet : IsOuterCommWordSet witnessWordSet := by
  rw [isOuterCommWordSet_def]
  intro v hv
  rw [Set.mem_singleton_iff.mp hv]
  obtain ⟨T, _, _, hT⟩ := isOuterCommWordIn_one_of_zero.card_ge_two_centerByCenterWord
  exact (isOuterCommWord_def _).mpr ⟨T, hT⟩

/-- The finite non-abelian $3$-group `WitnessQuotient := WitnessCoverGroup ⧸ witnessKernel` of
order $3^{16}$. -/
abbrev WitnessQuotient : Type := WitnessCoverGroup ⧸ witnessKernel

/-- `WitnessQuotient` is a finite $3$-group. -/
theorem isPGroup_witnessQuotient : IsPGroup 3 WitnessQuotient :=
  isPGroup_witnessCoverGroup.to_quotient witnessKernel

/-- `WitnessQuotient` is nilpotent. -/
instance instIsNilpotentWitnessQuotient : Group.IsNilpotent WitnessQuotient :=
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  isPGroup_witnessQuotient.isNilpotent

/-- In any group `G`, `Group.verbalSubgroup G witnessWordSet` equals
`(⊤ : Subgroup G).lowerCentralSeries 2`. -/
theorem verbalSubgroup_witnessWordSet_eq_lowerCentralSeries_two (G : Type*) [Group G] :
    Group.verbalSubgroup G witnessWordSet = (⊤ : Subgroup G).lowerCentralSeries 2 := by
  have hd01 : Disjoint ({0} : Finset ℕ) {1} := by decide
  have hd012 : Disjoint ({0} ∪ {1} : Finset ℕ) {2} := by decide
  have h01 : IsOuterCommWordOn ({0} ∪ {1}) (commElem (FreeGroup.of 0) (FreeGroup.of 1)) :=
    .comm hd01 (.of 0) (.of 1)
  have hv0 : Group.verbalSubgroup G {FreeGroup.of 0} = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.of 0)) fun _ ↦ x
  have hv1 : Group.verbalSubgroup G {FreeGroup.of 1} = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.of 1)) fun _ ↦ x
  have hv2 : Group.verbalSubgroup G {FreeGroup.of 2} = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.of 2)) fun _ ↦ x
  rw [witnessWordSet, centerByCenterWord_def,
    IsOuterCommWordOn.verbalSubgroup_commElem hd012 h01 (.of 2),
    IsOuterCommWordOn.verbalSubgroup_commElem hd01 (.of 0) (.of 1), hv0, hv1, hv2]
  rfl

/-- In `WitnessCoverGroup`, `Group.verbalSubgroup WitnessCoverGroup witnessWordSet` coincides with
`witnessGamma3Subgroup`. -/
theorem verbalSubgroup_witnessCoverGroup_eq :
    Group.verbalSubgroup WitnessCoverGroup witnessWordSet = witnessGamma3Subgroup := by
  rw [verbalSubgroup_witnessWordSet_eq_lowerCentralSeries_two,
    witnessGamma3Subgroup_eq_lowerCentralSeries_two]

private theorem commElem_mul_right_center {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) : commElem x (y * z) = commElem x y := by
  have hzinv : z⁻¹ ∈ Subgroup.center G := (Subgroup.center G).inv_mem hz
  have hcz : (y⁻¹ * x * y) * z⁻¹ = z⁻¹ * (y⁻¹ * x * y) := Subgroup.mem_center_iff.mp hzinv _
  calc
    commElem x (y * z) = x⁻¹ * (z⁻¹ * (y⁻¹ * x * y)) * z := by rw [commElem_def]; group
    _ = x⁻¹ * ((y⁻¹ * x * y) * z⁻¹) * z := by rw [hcz]
    _ = commElem x y := by rw [commElem_def]; group

private theorem commElem_mul_left_center {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) : commElem (x * z) y = commElem x y := by
  rw [← inv_inv (commElem (x * z) y), inv_commElem, commElem_mul_right_center hz, ← inv_commElem,
    inv_inv]

private theorem commElem_eq_pcomm {G : Type*} [Group G] (a b : G) :
    commElem a b = pcomm a b := by
  rw [commElem_def, pcomm_def]

/-- In any group `G`, `Subgroup.center G ≤ marginalSubgroup G witnessWordSet`. -/
theorem center_le_marginalSubgroup_witnessWordSet (G : Type*) [Group G] :
    Subgroup.center G ≤ marginalSubgroup G witnessWordSet := by
  intro z hz
  rw [mem_marginalSubgroup_iff]
  intro v hv i g
  rw [Set.mem_singleton_iff.mp hv]
  simp only [evalWord_centerByCenterWord, FreeGroup.evalWord_of]
  by_cases h0 : i = 0
  · subst h0; simp [commElem_mul_left_center hz]
  · by_cases h1 : i = 1
    · subst h1; simp [commElem_mul_right_center hz]
    · by_cases h2 : i = 2
      · subst h2; simp [commElem_mul_right_center hz]
      · simp [Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- `witnessKernel` is a marginal VP subgroup of `WitnessCoverGroup` for `witnessWordSet`. -/
theorem isMarginalVPSubgroup_witnessKernel :
    IsMarginalVPSubgroup witnessWordSet witnessKernel := by
  rw [isMarginalVPSubgroup_iff]
  refine ⟨witnessKernel_le_center.trans
      (center_le_marginalSubgroup_witnessWordSet WitnessCoverGroup), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxK, hxW⟩
    rcases mem_wordValueSet_iff.mp hxW with rfl | ⟨v, hv, g, rfl⟩
    · rfl
    · rw [Set.mem_singleton_iff.mp hv, evalWord_centerByCenterWord,
        FreeGroup.evalWord_of, commElem_eq_pcomm, commElem_eq_pcomm] at hxK ⊢
      exact pcomm_triple_mem_witnessKernel_eq_one (g 0) (g 1) (g 2) hxK
  · rintro rfl
    exact ⟨witnessKernel.one_mem, one_mem_wordValueSet WitnessCoverGroup witnessWordSet⟩

/-- `quotientExtension witnessKernel` is a $\mathcal{V}$-stem marginal VP extension for
`witnessWordSet`. -/
theorem isVStemExtension_witnessKernel :
    IsVStemExtension witnessWordSet (quotientExtension witnessKernel) := by
  obtain ⟨hM, hInter⟩ := (isMarginalVPSubgroup_iff witnessKernel).mp
    isMarginalVPSubgroup_witnessKernel
  have hM' : IsMarginalExtension witnessWordSet (quotientExtension witnessKernel) :=
    isMarginalExtension_iff.mpr (by simpa using hM)
  have hVP' : IsVPExtension witnessWordSet (quotientExtension witnessKernel) :=
    (isVPExtension_iff_range_inter_wordValueSet_eq_singleton hM').mpr (by simpa using hInter)
  rw [isVStemExtension_iff]
  refine ⟨isMarginalVPExtension_iff.mpr ⟨hM', hVP'⟩, ?_⟩
  rw [quotientExtension_range_inl, verbalSubgroup_witnessCoverGroup_eq]
  exact witnessKernel_le_witnessGamma3Subgroup

end WitnessSetup

/-! ### 2. Five-Generator Presentation and Exact Order `3` of `bogomolovInvariant` -/

section ExactOrderThree

private theorem witness_inv_eq_mul_self (a : WitnessCoverGroup) : a⁻¹ = a * a :=
  (eq_inv_of_mul_eq_one_left (mul_self_mul_self_eq_one a)).symm

private theorem witness_mul_x0 (a b : WitnessCoverGroup) : (a * b).x0 = a.x0 + b.x0 :=
  congr_arg WitnessCoverGroup.x0 (mul_def a b)
private theorem witness_mul_x1 (a b : WitnessCoverGroup) : (a * b).x1 = a.x1 + b.x1 :=
  congr_arg WitnessCoverGroup.x1 (mul_def a b)
private theorem witness_mul_x2 (a b : WitnessCoverGroup) : (a * b).x2 = a.x2 + b.x2 :=
  congr_arg WitnessCoverGroup.x2 (mul_def a b)
private theorem witness_mul_x3 (a b : WitnessCoverGroup) : (a * b).x3 = a.x3 + b.x3 :=
  congr_arg WitnessCoverGroup.x3 (mul_def a b)
private theorem witness_mul_x4 (a b : WitnessCoverGroup) : (a * b).x4 = a.x4 + b.x4 :=
  congr_arg WitnessCoverGroup.x4 (mul_def a b)

private theorem witness_mul_y_of_x_zero {a b : WitnessCoverGroup}
    (ha : a.x0 = 0 ∧ a.x1 = 0 ∧ a.x2 = 0 ∧ a.x3 = 0 ∧ a.x4 = 0) :
    (a * b).y01 = a.y01 + b.y01 ∧ (a * b).y04 = a.y04 + b.y04 ∧
    (a * b).y12 = a.y12 + b.y12 ∧ (a * b).y13 = a.y13 + b.y13 ∧
    (a * b).y14 = a.y14 + b.y14 ∧ (a * b).y23 = a.y23 + b.y23 ∧
    (a * b).y24 = a.y24 + b.y24 ∧ (a * b).y34 = a.y34 + b.y34 := by
  rcases ha with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h0] using congr_arg WitnessCoverGroup.y01 (mul_def a b)
  · simpa [h0] using congr_arg WitnessCoverGroup.y04 (mul_def a b)
  · simpa [h1] using congr_arg WitnessCoverGroup.y12 (mul_def a b)
  · simpa [h1] using congr_arg WitnessCoverGroup.y13 (mul_def a b)
  · simpa [h1] using congr_arg WitnessCoverGroup.y14 (mul_def a b)
  · simpa [h2] using congr_arg WitnessCoverGroup.y23 (mul_def a b)
  · simpa [h2] using congr_arg WitnessCoverGroup.y24 (mul_def a b)
  · simpa [h3] using congr_arg WitnessCoverGroup.y34 (mul_def a b)

private theorem zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem zmod3_val_two : (2 : ZMod 3).val = 2 := by decide

private theorem zmod3_add_self_add_self (z : ZMod 3) : z + z + z = 0 := by
  rcases zmod3_cases z with rfl | rfl | rfl <;> rfl

private theorem witness_pow_x_zero {u : WitnessCoverGroup}
    (hu : u.x0 = 0 ∧ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0) (c : ZMod 3) :
    (u ^ c.val).x0 = 0 ∧ (u ^ c.val).x1 = 0 ∧ (u ^ c.val).x2 = 0 ∧
    (u ^ c.val).x3 = 0 ∧ (u ^ c.val).x4 = 0 ∧
    (u ^ c.val).y01 = c * u.y01 ∧ (u ^ c.val).y04 = c * u.y04 ∧
    (u ^ c.val).y12 = c * u.y12 ∧ (u ^ c.val).y13 = c * u.y13 ∧
    (u ^ c.val).y14 = c * u.y14 ∧ (u ^ c.val).y23 = c * u.y23 ∧
    (u ^ c.val).y24 = c * u.y24 ∧ (u ^ c.val).y34 = c * u.y34 := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, zero_mul]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ZMod.val_one, pow_one, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul,
      one_mul]
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hmul := witness_mul_y_of_x_zero (b := u) hu
    rw [zmod3_val_two, sq]
    refine ⟨by rw [witness_mul_x0, hu.1, add_zero],
      by rw [witness_mul_x1, hu.2.1, add_zero],
      by rw [witness_mul_x2, hu.2.2.1, add_zero],
      by rw [witness_mul_x3, hu.2.2.2.1, add_zero],
      by rw [witness_mul_x4, hu.2.2.2.2, add_zero],
      by rw [hmul.1, two_mul], by rw [hmul.2.1, two_mul],
      by rw [hmul.2.2.1, two_mul], by rw [hmul.2.2.2.1, two_mul],
      by rw [hmul.2.2.2.2.1, two_mul], by rw [hmul.2.2.2.2.2.1, two_mul],
      by rw [hmul.2.2.2.2.2.2.1, two_mul], by rw [hmul.2.2.2.2.2.2.2, two_mul]⟩

private theorem witness_gen_pow_x (m : Fin 5) (c : ZMod 3) :
    ((witnessGen m) ^ c.val).x0 = (if m = 0 then c else 0) ∧
    ((witnessGen m) ^ c.val).x1 = (if m = 1 then c else 0) ∧
    ((witnessGen m) ^ c.val).x2 = (if m = 2 then c else 0) ∧
    ((witnessGen m) ^ c.val).x3 = (if m = 3 then c else 0) ∧
    ((witnessGen m) ^ c.val).x4 = (if m = 4 then c else 0) := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, ite_self]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [ZMod.val_one, pow_one]; fin_cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [zmod3_val_two, sq]
    fin_cases m <;>
      refine ⟨by rw [witness_mul_x0]; rfl, by rw [witness_mul_x1]; rfl,
        by rw [witness_mul_x2]; rfl, by rw [witness_mul_x3]; rfl,
        by rw [witness_mul_x4]; rfl⟩

private theorem witness_comm_gen_coords :
    let u01 := pcomm (witnessGen 0) (witnessGen 1)
    let u04 := pcomm (witnessGen 0) (witnessGen 4)
    let u12 := pcomm (witnessGen 1) (witnessGen 2)
    let u13 := pcomm (witnessGen 1) (witnessGen 3)
    let u14 := pcomm (witnessGen 1) (witnessGen 4)
    let u23 := pcomm (witnessGen 2) (witnessGen 3)
    let u24 := pcomm (witnessGen 2) (witnessGen 4)
    let u34 := pcomm (witnessGen 3) (witnessGen 4)
    (u01.x0 = 0 ∧ u01.x1 = 0 ∧ u01.x2 = 0 ∧ u01.x3 = 0 ∧ u01.x4 = 0 ∧
      u01.y01 = 1 ∧ u01.y04 = 0 ∧ u01.y12 = 0 ∧ u01.y13 = 0 ∧
      u01.y14 = 0 ∧ u01.y23 = 0 ∧ u01.y24 = 0 ∧ u01.y34 = 0) ∧
    (u04.x0 = 0 ∧ u04.x1 = 0 ∧ u04.x2 = 0 ∧ u04.x3 = 0 ∧ u04.x4 = 0 ∧
      u04.y01 = 0 ∧ u04.y04 = 1 ∧ u04.y12 = 0 ∧ u04.y13 = 0 ∧
      u04.y14 = 0 ∧ u04.y23 = 0 ∧ u04.y24 = 0 ∧ u04.y34 = 0) ∧
    (u12.x0 = 0 ∧ u12.x1 = 0 ∧ u12.x2 = 0 ∧ u12.x3 = 0 ∧ u12.x4 = 0 ∧
      u12.y01 = 0 ∧ u12.y04 = 0 ∧ u12.y12 = 1 ∧ u12.y13 = 0 ∧
      u12.y14 = 0 ∧ u12.y23 = 0 ∧ u12.y24 = 0 ∧ u12.y34 = 0) ∧
    (u13.x0 = 0 ∧ u13.x1 = 0 ∧ u13.x2 = 0 ∧ u13.x3 = 0 ∧ u13.x4 = 0 ∧
      u13.y01 = 0 ∧ u13.y04 = 0 ∧ u13.y12 = 0 ∧ u13.y13 = 1 ∧
      u13.y14 = 0 ∧ u13.y23 = 0 ∧ u13.y24 = 0 ∧ u13.y34 = 0) ∧
    (u14.x0 = 0 ∧ u14.x1 = 0 ∧ u14.x2 = 0 ∧ u14.x3 = 0 ∧ u14.x4 = 0 ∧
      u14.y01 = 0 ∧ u14.y04 = 0 ∧ u14.y12 = 0 ∧ u14.y13 = 0 ∧
      u14.y14 = 1 ∧ u14.y23 = 0 ∧ u14.y24 = 0 ∧ u14.y34 = 0) ∧
    (u23.x0 = 0 ∧ u23.x1 = 0 ∧ u23.x2 = 0 ∧ u23.x3 = 0 ∧ u23.x4 = 0 ∧
      u23.y01 = 0 ∧ u23.y04 = 0 ∧ u23.y12 = 0 ∧ u23.y13 = 0 ∧
      u23.y14 = 0 ∧ u23.y23 = 1 ∧ u23.y24 = 0 ∧ u23.y34 = 0) ∧
    (u24.x0 = 0 ∧ u24.x1 = 0 ∧ u24.x2 = 0 ∧ u24.x3 = 0 ∧ u24.x4 = 0 ∧
      u24.y01 = 0 ∧ u24.y04 = 0 ∧ u24.y12 = 0 ∧ u24.y13 = 0 ∧
      u24.y14 = 0 ∧ u24.y23 = 0 ∧ u24.y24 = 1 ∧ u24.y34 = 0) ∧
    (u34.x0 = 0 ∧ u34.x1 = 0 ∧ u34.x2 = 0 ∧ u34.x3 = 0 ∧ u34.x4 = 0 ∧
      u34.y01 = 0 ∧ u34.y04 = 0 ∧ u34.y12 = 0 ∧ u34.y13 = 0 ∧
      u34.y14 = 0 ∧ u34.y23 = 0 ∧ u34.y24 = 0 ∧ u34.y34 = 1) := by
  simp only [pcomm_def, witness_inv_eq_mul_self, mul_def]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem mkCentral_mul_eq (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 3) :
    mkCentral a0 a1 a2 a3 * mkCentral b0 b1 b2 b3 =
      mkCentral (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  rw [mul_def]
  ext <;> first
    | rfl
    | (change _ + _ + 0 * 0 + 0 * 0 - 0 * 0 + 0 * 0 * 0 = _ + _
       simp only [mul_zero, add_zero, sub_zero]; rfl)

private theorem witness_mkCentral_pow_val (a0 a1 a2 a3 c : ZMod 3) :
    (mkCentral a0 a1 a2 a3) ^ c.val = mkCentral (c * a0) (c * a1) (c * a2) (c * a3) := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [ZMod.val_zero, pow_zero, zero_mul, zero_mul, zero_mul, zero_mul]; rfl
  · rw [ZMod.val_one, pow_one, one_mul, one_mul, one_mul, one_mul]
  · rw [zmod3_val_two, sq, mkCentral_mul_eq, two_mul, two_mul, two_mul, two_mul]

/-- The five canonical generators `witnessGen 0, …, witnessGen 4` generate `WitnessCoverGroup`. -/
theorem surjective_lift_witnessGen :
    Function.Surjective (FreeGroup.lift witnessGen) := by
  let φ := FreeGroup.lift witnessGen
  let S := φ.range
  have hgen (m : Fin 5) : witnessGen m ∈ S := ⟨FreeGroup.of m, by simp [φ]⟩
  have hpcommS {u v : WitnessCoverGroup} (hu : u ∈ S) (hv : v ∈ S) : pcomm u v ∈ S :=
    S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hu) (S.inv_mem hv)) hu) hv
  have hgamma3_le : witnessGamma3Subgroup ≤ S := by
    intro g hg
    have hu014 : pcomm (pcomm (witnessGen 0) (witnessGen 1)) (witnessGen 4) =
        mkCentral 1 0 0 0 := by rw [pcomm_triple_eq_mkCentral]; rfl
    have hu124 : pcomm (pcomm (witnessGen 1) (witnessGen 2)) (witnessGen 4) =
        mkCentral 0 1 0 0 := by rw [pcomm_triple_eq_mkCentral]; rfl
    have hu134 : pcomm (pcomm (witnessGen 1) (witnessGen 3)) (witnessGen 4) =
        mkCentral 0 0 1 0 := by rw [pcomm_triple_eq_mkCentral]; rfl
    have hu234 : pcomm (pcomm (witnessGen 2) (witnessGen 3)) (witnessGen 4) =
        mkCentral 0 0 0 1 := by rw [pcomm_triple_eq_mkCentral]; rfl
    have hc0 : mkCentral g.c014 0 0 0 ∈ S := by
      have h := S.pow_mem (hpcommS (hpcommS (hgen 0) (hgen 1)) (hgen 4)) g.c014.val
      rwa [hu014, witness_mkCentral_pow_val, mul_one, mul_zero] at h
    have hc1 : mkCentral 0 g.c124 0 0 ∈ S := by
      have h := S.pow_mem (hpcommS (hpcommS (hgen 1) (hgen 2)) (hgen 4)) g.c124.val
      rwa [hu124, witness_mkCentral_pow_val, mul_one, mul_zero] at h
    have hc2 : mkCentral 0 0 g.c134 0 ∈ S := by
      have h := S.pow_mem (hpcommS (hpcommS (hgen 1) (hgen 3)) (hgen 4)) g.c134.val
      rwa [hu134, witness_mkCentral_pow_val, mul_one, mul_zero] at h
    have hc3 : mkCentral 0 0 0 g.c234 ∈ S := by
      have h := S.pow_mem (hpcommS (hpcommS (hgen 2) (hgen 3)) (hgen 4)) g.c234.val
      rwa [hu234, witness_mkCentral_pow_val, mul_one, mul_zero] at h
    have hprod := S.mul_mem (S.mul_mem (S.mul_mem hc0 hc1) hc2) hc3
    have hgeq : mkCentral g.c014 0 0 0 * mkCentral 0 g.c124 0 0 *
        mkCentral 0 0 g.c134 0 * mkCentral 0 0 0 g.c234 = g := by
      rw [mem_witnessGamma3Subgroup_iff] at hg
      rcases hg with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rw [mkCentral_mul_eq, mkCentral_mul_eq, mkCentral_mul_eq]
      simp only [add_zero, zero_add]
      ext
      · exact h0.symm
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
      · exact h4.symm
      · exact h5.symm
      · exact h6.symm
      · exact h7.symm
      · exact h8.symm
      · exact h9.symm
      · exact h10.symm
      · exact h11.symm
      · exact h12.symm
      · rfl
      · rfl
      · rfl
      · rfl
    rwa [hgeq] at hprod
  intro g
  suffices hgS : g ∈ S from hgS
  let a : WitnessCoverGroup :=
    (witnessGen 0) ^ g.x0.val * (witnessGen 1) ^ g.x1.val * (witnessGen 2) ^ g.x2.val *
    (witnessGen 3) ^ g.x3.val * (witnessGen 4) ^ g.x4.val
  have haS : a ∈ S :=
    S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem (hgen 0) _) (S.pow_mem (hgen 1) _))
      (S.pow_mem (hgen 2) _)) (S.pow_mem (hgen 3) _)) (S.pow_mem (hgen 4) _)
  have ha_x : a.x0 = g.x0 ∧ a.x1 = g.x1 ∧ a.x2 = g.x2 ∧ a.x3 = g.x3 ∧ a.x4 = g.x4 := by
    have h0 := witness_gen_pow_x 0 g.x0
    have h1 := witness_gen_pow_x 1 g.x1
    have h2 := witness_gen_pow_x 2 g.x2
    have h3 := witness_gen_pow_x 3 g.x3
    have h4 := witness_gen_pow_x 4 g.x4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [a, witness_mul_x0, witness_mul_x1, witness_mul_x2, witness_mul_x3, witness_mul_x4,
        h0, h1, h2, h3, h4]
  let g₁ := a⁻¹ * g
  have hg₁_x : g₁.x0 = 0 ∧ g₁.x1 = 0 ∧ g₁.x2 = 0 ∧ g₁.x3 = 0 ∧ g₁.x4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [g₁, witness_inv_eq_mul_self, witness_mul_x0, witness_mul_x1, witness_mul_x2,
        witness_mul_x3, witness_mul_x4, ha_x, zmod3_add_self_add_self]
  obtain ⟨hc01, hc04, hc12, hc13, hc14, hc23, hc24, hc34⟩ := witness_comm_gen_coords
  let p01 := (pcomm (witnessGen 0) (witnessGen 1)) ^ g₁.y01.val
  let p04 := (pcomm (witnessGen 0) (witnessGen 4)) ^ g₁.y04.val
  let p12 := (pcomm (witnessGen 1) (witnessGen 2)) ^ g₁.y12.val
  let p13 := (pcomm (witnessGen 1) (witnessGen 3)) ^ g₁.y13.val
  let p14 := (pcomm (witnessGen 1) (witnessGen 4)) ^ g₁.y14.val
  let p23 := (pcomm (witnessGen 2) (witnessGen 3)) ^ g₁.y23.val
  let p24 := (pcomm (witnessGen 2) (witnessGen 4)) ^ g₁.y24.val
  let p34 := (pcomm (witnessGen 3) (witnessGen 4)) ^ g₁.y34.val
  have hp01 := witness_pow_x_zero
    ⟨hc01.1, hc01.2.1, hc01.2.2.1, hc01.2.2.2.1, hc01.2.2.2.2.1⟩ g₁.y01
  have hp04 := witness_pow_x_zero
    ⟨hc04.1, hc04.2.1, hc04.2.2.1, hc04.2.2.2.1, hc04.2.2.2.2.1⟩ g₁.y04
  have hp12 := witness_pow_x_zero
    ⟨hc12.1, hc12.2.1, hc12.2.2.1, hc12.2.2.2.1, hc12.2.2.2.2.1⟩ g₁.y12
  have hp13 := witness_pow_x_zero
    ⟨hc13.1, hc13.2.1, hc13.2.2.1, hc13.2.2.2.1, hc13.2.2.2.2.1⟩ g₁.y13
  have hp14 := witness_pow_x_zero
    ⟨hc14.1, hc14.2.1, hc14.2.2.1, hc14.2.2.2.1, hc14.2.2.2.2.1⟩ g₁.y14
  have hp23 := witness_pow_x_zero
    ⟨hc23.1, hc23.2.1, hc23.2.2.1, hc23.2.2.2.1, hc23.2.2.2.2.1⟩ g₁.y23
  have hp24 := witness_pow_x_zero
    ⟨hc24.1, hc24.2.1, hc24.2.2.1, hc24.2.2.2.1, hc24.2.2.2.2.1⟩ g₁.y24
  have hp34 := witness_pow_x_zero
    ⟨hc34.1, hc34.2.1, hc34.2.2.1, hc34.2.2.2.1, hc34.2.2.2.2.1⟩ g₁.y34
  let b := p01 * p04 * p12 * p13 * p14 * p23 * p24 * p34
  have hbS : b ∈ S :=
    S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem
      (S.pow_mem (hpcommS (hgen 0) (hgen 1)) _) (S.pow_mem (hpcommS (hgen 0) (hgen 4)) _))
      (S.pow_mem (hpcommS (hgen 1) (hgen 2)) _)) (S.pow_mem (hpcommS (hgen 1) (hgen 3)) _))
      (S.pow_mem (hpcommS (hgen 1) (hgen 4)) _)) (S.pow_mem (hpcommS (hgen 2) (hgen 3)) _))
      (S.pow_mem (hpcommS (hgen 2) (hgen 4)) _)) (S.pow_mem (hpcommS (hgen 3) (hgen 4)) _)
  have hmul_zero_y {u v : WitnessCoverGroup}
      (hu : u.x0 = 0 ∧ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0)
      (hv : v.x0 = 0 ∧ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0 ∧ v.x4 = 0) :
      ((u * v).x0 = 0 ∧ (u * v).x1 = 0 ∧ (u * v).x2 = 0 ∧ (u * v).x3 = 0 ∧ (u * v).x4 = 0) ∧
      ((u * v).y01 = u.y01 + v.y01 ∧ (u * v).y04 = u.y04 + v.y04 ∧
       (u * v).y12 = u.y12 + v.y12 ∧ (u * v).y13 = u.y13 + v.y13 ∧
       (u * v).y14 = u.y14 + v.y14 ∧ (u * v).y23 = u.y23 + v.y23 ∧
       (u * v).y24 = u.y24 + v.y24 ∧ (u * v).y34 = u.y34 + v.y34) :=
    ⟨⟨by rw [witness_mul_x0, hu.1, hv.1, add_zero],
      by rw [witness_mul_x1, hu.2.1, hv.2.1, add_zero],
      by rw [witness_mul_x2, hu.2.2.1, hv.2.2.1, add_zero],
      by rw [witness_mul_x3, hu.2.2.2.1, hv.2.2.2.1, add_zero],
      by rw [witness_mul_x4, hu.2.2.2.2, hv.2.2.2.2, add_zero]⟩,
      witness_mul_y_of_x_zero hu⟩
  have h2 := hmul_zero_y ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1⟩
    ⟨hp04.1, hp04.2.1, hp04.2.2.1, hp04.2.2.2.1, hp04.2.2.2.2.1⟩
  have h3 := hmul_zero_y h2.1 ⟨hp12.1, hp12.2.1, hp12.2.2.1, hp12.2.2.2.1, hp12.2.2.2.2.1⟩
  have h4 := hmul_zero_y h3.1 ⟨hp13.1, hp13.2.1, hp13.2.2.1, hp13.2.2.2.1, hp13.2.2.2.2.1⟩
  have h5 := hmul_zero_y h4.1 ⟨hp14.1, hp14.2.1, hp14.2.2.1, hp14.2.2.2.1, hp14.2.2.2.2.1⟩
  have h6 := hmul_zero_y h5.1 ⟨hp23.1, hp23.2.1, hp23.2.2.1, hp23.2.2.2.1, hp23.2.2.2.2.1⟩
  have h7 := hmul_zero_y h6.1 ⟨hp24.1, hp24.2.1, hp24.2.2.1, hp24.2.2.2.1, hp24.2.2.2.2.1⟩
  have h8 := hmul_zero_y h7.1 ⟨hp34.1, hp34.2.1, hp34.2.2.1, hp34.2.2.2.1, hp34.2.2.2.2.1⟩
  have hb_coords : b.x0 = 0 ∧ b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0 ∧ b.x4 = 0 ∧
      b.y01 = g₁.y01 ∧ b.y04 = g₁.y04 ∧ b.y12 = g₁.y12 ∧ b.y13 = g₁.y13 ∧
      b.y14 = g₁.y14 ∧ b.y23 = g₁.y23 ∧ b.y24 = g₁.y24 ∧ b.y34 = g₁.y34 := by
    refine ⟨h8.1.1, h8.1.2.1, h8.1.2.2.1, h8.1.2.2.2.1, h8.1.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;>
      simp [b, p01, p04, p12, p13, p14, p23, p24, p34, h8.2, h7.2, h6.2, h5.2, h4.2, h3.2, h2.2,
        hp01, hp04, hp12, hp13, hp14, hp23, hp24, hp34, hc01, hc04, hc12, hc13, hc14, hc23, hc24,
        hc34]
  have hbb := hmul_zero_y ⟨hb_coords.1, hb_coords.2.1, hb_coords.2.2.1, hb_coords.2.2.2.1,
    hb_coords.2.2.2.2.1⟩ ⟨hb_coords.1, hb_coords.2.1, hb_coords.2.2.1, hb_coords.2.2.2.1,
    hb_coords.2.2.2.2.1⟩
  have hbbg := hmul_zero_y hbb.1 hg₁_x
  have hg₂_mem : b⁻¹ * g₁ ∈ witnessGamma3Subgroup := by
    rw [mem_witnessGamma3Subgroup_iff, witness_inv_eq_mul_self]
    refine ⟨hbbg.1.1, hbbg.1.2.1, hbbg.1.2.2.1, hbbg.1.2.2.2.1, hbbg.1.2.2.2.2, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩ <;>
      simp [hbbg.2, hbb.2, hb_coords, zmod3_add_self_add_self]
  have hg₂S : b⁻¹ * g₁ ∈ S := hgamma3_le hg₂_mem
  have hgeq : a * (b * (b⁻¹ * g₁)) = g := by simp [g₁]
  rw [← hgeq]
  exact S.mul_mem haS (S.mul_mem hbS hg₂S)

private theorem card_verbalSubgroup_le_81_of_relations {M : Type*} [Group M]
    (e : Fin 5 → M) (hgen : Subgroup.closure (Set.range e) = ⊤)
    (h4 : ∀ a b c d : M, commElem (commElem (commElem a b) c) d = 1)
    (h2E : ∀ a b : M, commElem (commElem a b) b = 1)
    (hpow3 : ∀ a b c : M, commElem (commElem (a ^ 3) b) c = 1)
    (hkilled :
      commElem (commElem (e 0) (e 1)) (e 2) = 1 ∧
      commElem (commElem (e 0) (e 1)) (e 3) = 1 ∧
      commElem (commElem (e 0) (e 2)) (e 3) = 1 ∧
      commElem (commElem (e 0) (e 2)) (e 4) = 1 ∧
      commElem (commElem (e 0) (e 3)) (e 4) = 1 ∧
      commElem (commElem (e 1) (e 2)) (e 3) = 1) :
    Finite (Group.verbalSubgroup M witnessWordSet) ∧
      Nat.card (Group.verbalSubgroup M witnessWordSet) ≤ 81 := by
  have hcent (a b c : M) : commElem (commElem a b) c ∈ Subgroup.center M :=
    Subgroup.mem_center_iff.mpr fun d ↦ (commElem_eq_one_iff_mul_comm.mp (h4 a b c d)).symm
  have hconj_center {x : M} (hx : x ∈ Subgroup.center M) (y : M) : conjElem x y = x := by
    rw [conjElem_def, mul_assoc, (Subgroup.mem_center_iff.mp hx y).symm, inv_mul_cancel_left]
  have hmul_r (a b c₁ c₂ : M) :
      commElem (commElem a b) (c₁ * c₂) =
        commElem (commElem a b) c₁ * commElem (commElem a b) c₂ := by
    rw [commElem_mul_right, hconj_center (hcent a b c₁) c₂,
      (Subgroup.mem_center_iff.mp (hcent a b c₂) _).symm]
  have hmul_u {u₁ u₂ : M} (hu₁ : ∃ a b, u₁ = commElem a b) (c : M) :
      commElem (u₁ * u₂) c = commElem u₁ c * commElem u₂ c := by
    rcases hu₁ with ⟨a, b, rfl⟩
    rw [commElem_mul_left, hconj_center (hcent a b c) u₂]
  have hmul_m (a b₁ b₂ c : M) :
      commElem (commElem a (b₁ * b₂)) c =
        commElem (commElem a b₁) c * commElem (commElem a b₂) c := by
    have hconj_eq : conjElem (commElem a b₁) b₂ =
        commElem a b₁ * commElem (commElem a b₁) b₂ := by
      simp [conjElem_def, commElem_def]; group
    rw [commElem_mul_right, hconj_eq, hmul_u ⟨a, b₂, rfl⟩,
      commElem_mul_left_center (hcent a b₁ b₂),
      (Subgroup.mem_center_iff.mp (hcent a b₂ c) _).symm]
  have hmul_l (a₁ a₂ b c : M) :
      commElem (commElem (a₁ * a₂) b) c =
        commElem (commElem a₁ b) c * commElem (commElem a₂ b) c := by
    have hconj_eq : conjElem (commElem a₁ b) a₂ =
        commElem a₁ b * commElem (commElem a₁ b) a₂ := by
      simp [conjElem_def, commElem_def]; group
    rw [commElem_mul_left, hconj_eq, mul_assoc,
      (Subgroup.mem_center_iff.mp (hcent a₁ b a₂) (commElem a₂ b)).symm, ← mul_assoc,
      commElem_mul_left_center (hcent a₁ b a₂), hmul_u ⟨a₁, b, rfl⟩]
  have hinv_r (a b c : M) : commElem (commElem a b) c⁻¹ = (commElem (commElem a b) c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul_r, inv_mul_cancel, commElem_one_right]
  have hinv_m (a b c : M) : commElem (commElem a b⁻¹) c = (commElem (commElem a b) c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul_m, inv_mul_cancel, commElem_one_right, commElem_one_left]
  have hinv_l (a b c : M) : commElem (commElem a⁻¹ b) c = (commElem (commElem a b) c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul_l, inv_mul_cancel, commElem_one_left, commElem_one_left]
  have hcube (a b c : M) : commElem (commElem a b) c ^ 3 = 1 := by
    have h3 : commElem (commElem (a ^ 3) b) c = commElem (commElem a b) c ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, hmul_l, hmul_l, pow_succ, pow_succ, pow_one]
    rw [← h3, hpow3]
  have hswap12 (a b c : M) : commElem (commElem b a) c = (commElem (commElem a b) c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← inv_commElem a b]
    have h1 : commElem (commElem a b * (commElem a b)⁻¹) c = 1 := by
      rw [mul_inv_cancel, commElem_one_left]
    rw [hmul_u ⟨a, b, rfl⟩] at h1
    rw [Subgroup.mem_center_iff.mp (hcent a b c) _]
    exact h1
  have hswap23 (a b c : M) : commElem (commElem a c) b = (commElem (commElem a b) c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h := h2E a (b * c)
    rw [hmul_m, hmul_r, hmul_r, h2E a b, h2E a c, one_mul, mul_one,
      (Subgroup.mem_center_iff.mp (hcent a b c) _).symm] at h
    exact h
  let g0 := commElem (commElem (e 0) (e 1)) (e 4)
  let g1 := commElem (commElem (e 1) (e 2)) (e 4)
  let g2 := commElem (commElem (e 1) (e 3)) (e 4)
  let g3 := commElem (commElem (e 2) (e 3)) (e 4)
  let S : Subgroup M := Subgroup.closure ({g0, g1, g2, g3} : Set M)
  have hlt_mem (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      commElem (commElem (e i) (e j)) (e k) ∈ S := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | (exfalso; exact not_lt.mpr (by decide) hij)
      | (exfalso; exact not_lt.mpr (by decide) hjk)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hkilled, S.one_mem]; done)
      | (apply Subgroup.subset_closure; simp [g0, g1, g2, g3])
  have hgen_mem (i j k : Fin 5) : commElem (commElem (e i) (e j)) (e k) ∈ S := by
    by_cases hij : i = j
    · subst hij; simp [S.one_mem]
    · by_cases hjk : j = k
      · subst hjk; rw [h2E]; exact S.one_mem
      · by_cases hik : i = k
        · subst hik; rw [hswap12, h2E, inv_one]; exact S.one_mem
        · rcases lt_or_gt_of_ne hij with h1 | h1
          · rcases lt_or_gt_of_ne hjk with h2 | h2
            · exact hlt_mem i j k h1 h2
            · rw [hswap23]; refine S.inv_mem ?_
              rcases lt_or_gt_of_ne hik with h3 | h3
              · exact hlt_mem i k j h3 h2
              · rw [hswap12]; exact S.inv_mem (hlt_mem k i j h3 h1)
          · rw [hswap12]; refine S.inv_mem ?_
            rcases lt_or_gt_of_ne hik with h2 | h2
            · exact hlt_mem j i k h1 h2
            · rw [hswap23]; refine S.inv_mem ?_
              rcases lt_or_gt_of_ne hjk with h3 | h3
              · exact hlt_mem j k i h3 h2
              · rw [hswap12]; exact S.inv_mem (hlt_mem k j i h3 h1)
  have hall_mem : ∀ a b c : M, commElem (commElem a b) c ∈ S := by
    have hstep1 : ∀ i j : Fin 5, ∀ c : M, commElem (commElem (e i) (e j)) c ∈ S := by
      intro i j c
      have hc : c ∈ Subgroup.closure (Set.range e) := hgen ▸ Subgroup.mem_top c
      refine Subgroup.closure_induction (p := fun x _ ↦ commElem (commElem (e i) (e j)) x ∈ S)
        ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨k, rfl⟩; exact hgen_mem i j k
      · rw [commElem_one_right]; exact S.one_mem
      · intro x y _ _ hx hy; rw [hmul_r]; exact S.mul_mem hx hy
      · intro x _ hx; rw [hinv_r]; exact S.inv_mem hx
    have hstep2 : ∀ i : Fin 5, ∀ b c : M, commElem (commElem (e i) b) c ∈ S := by
      intro i b c
      have hb : b ∈ Subgroup.closure (Set.range e) := hgen ▸ Subgroup.mem_top b
      refine Subgroup.closure_induction (p := fun x _ ↦ commElem (commElem (e i) x) c ∈ S)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j, rfl⟩; exact hstep1 i j c
      · rw [commElem_one_right, commElem_one_left]; exact S.one_mem
      · intro x y _ _ hx hy; rw [hmul_m]; exact S.mul_mem hx hy
      · intro x _ hx; rw [hinv_m]; exact S.inv_mem hx
    intro a b c
    have ha : a ∈ Subgroup.closure (Set.range e) := hgen ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction (p := fun x _ ↦ commElem (commElem x b) c ∈ S)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact hstep2 i b c
    · rw [commElem_one_left, commElem_one_left]; exact S.one_mem
    · intro x y _ _ hx hy; rw [hmul_l]; exact S.mul_mem hx hy
    · intro x _ hx; rw [hinv_l]; exact S.inv_mem hx
  have hV_le_S : Group.verbalSubgroup M witnessWordSet ≤ S := by
    rw [witnessWordSet, Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    simp only [evalWord_centerByCenterWord, FreeGroup.evalWord_of]
    exact hall_mem (g 0) (g 1) (g 2)
  have hpow_zmod3 {z : M} (hz3 : z ^ 3 = 1) (x y : ZMod 3) :
      z ^ (x + y).val = z ^ x.val * z ^ y.val := by
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl
    · simp [ZMod.val_zero]
    · simp [ZMod.val_zero, ZMod.val_one]
    · simp [ZMod.val_zero, zmod3_val_two]
    · simp [ZMod.val_zero, ZMod.val_one]
    · rw [show (1 + 1 : ZMod 3) = 2 by decide, ZMod.val_one, zmod3_val_two, pow_one, sq]
    · rw [show (1 + 2 : ZMod 3) = 0 by decide, ZMod.val_zero, ZMod.val_one, zmod3_val_two,
        pow_zero, ← pow_add, show 1 + 2 = 3 from rfl, hz3]
    · simp [ZMod.val_zero, zmod3_val_two]
    · rw [show (2 + 1 : ZMod 3) = 0 by decide, ZMod.val_zero, ZMod.val_one, zmod3_val_two,
        pow_zero, ← pow_add, show 2 + 1 = 3 from rfl, hz3]
    · rw [show (2 + 2 : ZMod 3) = 1 by decide, ZMod.val_one, zmod3_val_two, ← pow_add,
        show 2 + 2 = 3 + 1 from rfl, pow_add, hz3, one_mul]
  have hc0 : g0 ∈ Subgroup.center M := hcent _ _ _
  have hc1 : g1 ∈ Subgroup.center M := hcent _ _ _
  have hc2 : g2 ∈ Subgroup.center M := hcent _ _ _
  have hc3 : g3 ∈ Subgroup.center M := hcent _ _ _
  let Φ : Multiplicative (Fin 4 → ZMod 3) →* M := {
    toFun := fun v ↦
      g0 ^ (Multiplicative.toAdd v 0).val * g1 ^ (Multiplicative.toAdd v 1).val *
      g2 ^ (Multiplicative.toAdd v 2).val * g3 ^ (Multiplicative.toAdd v 3).val
    map_one' := by simp [ZMod.val_zero]
    map_mul' := fun u v ↦ by
      simp only [toAdd_mul, Pi.add_apply]
      rw [hpow_zmod3 (hcube (e 0) (e 1) (e 4)), hpow_zmod3 (hcube (e 1) (e 2) (e 4)),
        hpow_zmod3 (hcube (e 1) (e 3) (e 4)), hpow_zmod3 (hcube (e 2) (e 3) (e 4))]
      have hm (z w : M) (hz : z ∈ Subgroup.center M) : z * w = w * z :=
        (Subgroup.mem_center_iff.mp hz w).symm
      have hp0 := (Subgroup.center M).pow_mem hc0
      have hp1 := (Subgroup.center M).pow_mem hc1
      have hp2 := (Subgroup.center M).pow_mem hc2
      have hp3 := (Subgroup.center M).pow_mem hc3
      set a0 := g0 ^ (Multiplicative.toAdd u 0).val
      set b0 := g0 ^ (Multiplicative.toAdd v 0).val
      set a1 := g1 ^ (Multiplicative.toAdd u 1).val
      set b1 := g1 ^ (Multiplicative.toAdd v 1).val
      set a2 := g2 ^ (Multiplicative.toAdd u 2).val
      set b2 := g2 ^ (Multiplicative.toAdd v 2).val
      set a3 := g3 ^ (Multiplicative.toAdd u 3).val
      set b3 := g3 ^ (Multiplicative.toAdd v 3).val
      have hb0 : b0 ∈ Subgroup.center M := hp0 _
      have hb1 : b1 ∈ Subgroup.center M := hp1 _
      have hb2 : b2 ∈ Subgroup.center M := hp2 _
      calc
        a0 * b0 * (a1 * b1) * (a2 * b2) * (a3 * b3)
            = a0 * (b0 * a1) * b1 * a2 * b2 * a3 * b3 := by group
        _ = a0 * (a1 * b0) * b1 * a2 * b2 * a3 * b3 := by rw [hm b0 a1 hb0]
        _ = a0 * a1 * ((b0 * b1) * a2) * (b2 * a3) * b3 := by group
        _ = a0 * a1 * (a2 * (b0 * b1)) * (a3 * b2) * b3 := by
            rw [hm (b0 * b1) a2 ((Subgroup.center M).mul_mem hb0 hb1), hm b2 a3 hb2]
        _ = a0 * a1 * a2 * ((b0 * b1) * a3) * b2 * b3 := by group
        _ = a0 * a1 * a2 * (a3 * (b0 * b1)) * b2 * b3 := by
            rw [hm (b0 * b1) a3 ((Subgroup.center M).mul_mem hb0 hb1)]
        _ = a0 * a1 * a2 * a3 * (b0 * b1 * b2 * b3) := by group }
  have hS_le_range : S ≤ Φ.range := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd ![1, 0, 0, 0], by simp [Φ, ZMod.val_zero, ZMod.val_one]⟩
    · exact ⟨Multiplicative.ofAdd ![0, 1, 0, 0], by simp [Φ, ZMod.val_zero, ZMod.val_one]⟩
    · exact ⟨Multiplicative.ofAdd ![0, 0, 1, 0], by simp [Φ, ZMod.val_zero, ZMod.val_one]⟩
    · exact ⟨Multiplicative.ofAdd ![0, 0, 0, 1], by simp [Φ, ZMod.val_zero, ZMod.val_one]⟩
  have hV_le_range : Group.verbalSubgroup M witnessWordSet ≤ Φ.range :=
    hV_le_S.trans hS_le_range
  have _ : Finite Φ.range := Finite.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  have hV_fin : Finite (Group.verbalSubgroup M witnessWordSet) :=
    Finite.of_injective (Subgroup.inclusion hV_le_range) (Subgroup.inclusion_injective hV_le_range)
  refine ⟨hV_fin, ?_⟩
  have hdvd1 : Nat.card (Group.verbalSubgroup M witnessWordSet) ∣ Nat.card Φ.range :=
    Subgroup.card_dvd_of_le hV_le_range
  have hdvd2 : Nat.card Φ.range ∣ Nat.card (Multiplicative (Fin 4 → ZMod 3)) :=
    Subgroup.card_dvd_of_surjective Φ.rangeRestrict_surjective
  have hcard81 : Nat.card (Multiplicative (Fin 4 → ZMod 3)) = 81 := by simp
  exact Nat.le_of_dvd (by omega) (hcard81 ▸ hdvd1.trans hdvd2)

/-- The $2$-nilpotent $\tilde{B_0}$-invariant of `WitnessQuotient` has exact cardinality `3`. -/
theorem card_bogomolovInvariant_witnessQuotient :
    Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) = 3 := by
  have hSB : IsSchurBaerVariety.{0} witnessWordSet :=
    isSchurBaerVariety_of_isOuterCommWordSet.{0} isOuterCommWordSet_witnessWordSet
  have _ : Finite (bogomolovInvariant witnessWordSet WitnessQuotient) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB WitnessQuotient
  -- Lower bound `3 ∣ Nat.card`: Corollary 2.2 on `witnessKernel`
  obtain ⟨K_emb, ⟨eEmb⟩⟩ := exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf hSB
    isMarginalVPSubgroup_witnessKernel (MulEquiv.refl WitnessQuotient)
  have hinf_eq : Group.verbalSubgroup WitnessCoverGroup witnessWordSet ⊓ witnessKernel =
      witnessKernel := by
    rw [verbalSubgroup_witnessCoverGroup_eq, inf_eq_right]
    exact witnessKernel_le_witnessGamma3Subgroup
  have h3_dvd : 3 ∣ Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) := by
    have hK_card : Nat.card K_emb = 3 := by
      rw [← Nat.card_congr eEmb.toEquiv, Nat.card_congr (MulEquiv.subgroupCongr hinf_eq).toEquiv,
        card_witnessKernel]
    exact hK_card ▸ Subgroup.card_subgroup_dvd_card K_emb
  -- Upper bound `Nat.card ≤ 3`: 5-generator Bogomolov quotient `M = F₅ / K`
  let π_cov : FreeGroup (Fin 5) →* WitnessCoverGroup := FreeGroup.lift witnessGen
  let π : FreeGroup (Fin 5) →* WitnessQuotient := (QuotientGroup.mk' witnessKernel).comp π_cov
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective witnessKernel).comp surjective_lift_witnessGen
  let R := π.ker
  let K := bogomolovRelatorSubgroup witnessWordSet (FreeGroup (Fin 5)) R
  let M := FreeGroup (Fin 5) ⧸ K
  let q := QuotientGroup.mk' K
  have hKR : K ≤ R :=
    (bogomolovRelatorSubgroup_le_inf_verbalSubgroup witnessWordSet R).trans inf_le_left
  have hmemK_of_word {a b c : FreeGroup (Fin 5)}
      (h : π_cov (commElem (commElem a b) c) = 1) :
      commElem (commElem a b) c ∈ K := by
    change commElem (commElem a b) c ∈ bogomolovRelatorSubgroup witnessWordSet (FreeGroup (Fin 5)) R
    rw [bogomolovRelatorSubgroup_def]
    refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨?_, ?_⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, h, map_one]
    · refine mem_wordValueSet_iff.mpr (Or.inr ⟨centerByCenterWord 1 (FreeGroup.of 0),
        Set.mem_singleton _, fun n ↦ match n with | 0 => a | 1 => b | _ => c, by simp⟩)
  have h4 : ∀ a b c d : M, commElem (commElem (commElem a b) c) d = 1 := by
    intro a b c d
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K c
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K d
    rw [← map_commElem, ← map_commElem, ← map_commElem]
    exact (QuotientGroup.eq_one_iff _).mpr (hmemK_of_word (by
      simp only [map_commElem]
      simp only [commElem_eq_pcomm]
      exact pcomm_quadruple_eq_one _ _ _ _))
  have h2E : ∀ a b : M, commElem (commElem a b) b = 1 := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
    rw [← map_commElem, ← map_commElem]
    exact (QuotientGroup.eq_one_iff _).mpr (hmemK_of_word (by
      simp only [map_commElem]
      simp only [commElem_eq_pcomm]
      exact pcomm_pcomm_self_right _ _))
  have hpow3 : ∀ a b c : M, commElem (commElem (a ^ 3) b) c = 1 := by
    intro a b c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K c
    rw [← map_pow, ← map_commElem, ← map_commElem]
    exact (QuotientGroup.eq_one_iff _).mpr (hmemK_of_word (by
      simp only [map_commElem, map_pow, pow_three_eq_one, commElem_one_left]))
  have he_gen : Subgroup.closure (Set.range fun i : Fin 5 ↦ q (FreeGroup.of i)) = ⊤ := by
    rw [eq_top_iff]
    intro y hy
    clear hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    induction x using FreeGroup.induction_on with
    | one => exact (Subgroup.closure _).one_mem
    | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i =>
        rw [map_inv]
        exact (Subgroup.closure _).inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul u v hu hv => rw [map_mul]; exact (Subgroup.closure _).mul_mem hu hv
  have hkilled_M :
      commElem (commElem (q (FreeGroup.of 0)) (q (FreeGroup.of 1))) (q (FreeGroup.of 2)) = 1 ∧
      commElem (commElem (q (FreeGroup.of 0)) (q (FreeGroup.of 1))) (q (FreeGroup.of 3)) = 1 ∧
      commElem (commElem (q (FreeGroup.of 0)) (q (FreeGroup.of 2))) (q (FreeGroup.of 3)) = 1 ∧
      commElem (commElem (q (FreeGroup.of 0)) (q (FreeGroup.of 2))) (q (FreeGroup.of 4)) = 1 ∧
      commElem (commElem (q (FreeGroup.of 0)) (q (FreeGroup.of 3))) (q (FreeGroup.of 4)) = 1 ∧
      commElem (commElem (q (FreeGroup.of 1)) (q (FreeGroup.of 2))) (q (FreeGroup.of 3)) = 1 := by
    obtain ⟨k1, k2, k3, k4, k5, k6, _⟩ := killed_witnessGen_triples
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← map_commElem, ← map_commElem]
        exact (QuotientGroup.eq_one_iff _).mpr (hmemK_of_word (by
          simp only [map_commElem, π_cov, FreeGroup.lift_apply_of]
          simp only [commElem_eq_pcomm]
          assumption))
  obtain ⟨hVM_fin, hVM_le81⟩ :=
    card_verbalSubgroup_le_81_of_relations (fun i ↦ q (FreeGroup.of i)) he_gen h4 h2E hpow3
      hkilled_M
  let φ : M →* WitnessQuotient := QuotientGroup.lift K π hKR
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj y
    exact ⟨q x, rfl⟩
  let VM := Group.verbalSubgroup M witnessWordSet
  let VQ := Group.verbalSubgroup WitnessQuotient witnessWordSet
  let ψ : VM →* VQ := MonoidHom.codRestrict (φ.comp VM.subtype) VQ
    (fun m ↦ Group.map_verbalSubgroup_le φ witnessWordSet (Subgroup.mem_map_of_mem φ m.2))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    have hmap : y ∈ VM.map φ := by
      rwa [Group.map_verbalSubgroup_of_surjective φ hφ_surj witnessWordSet]
    rcases hmap with ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  have hVQ_card : Nat.card VQ = 27 := by
    let pQ : witnessGamma3Subgroup →* VQ :=
      MonoidHom.codRestrict ((QuotientGroup.mk' witnessKernel).comp witnessGamma3Subgroup.subtype)
        VQ (fun g ↦ Group.map_verbalSubgroup_le (QuotientGroup.mk' witnessKernel) witnessWordSet
          (Subgroup.mem_map_of_mem _ (verbalSubgroup_witnessCoverGroup_eq.symm ▸ g.2)))
    have hpQ_surj : Function.Surjective pQ := by
      rintro ⟨y, hy⟩
      have hmap : y ∈ (Group.verbalSubgroup WitnessCoverGroup witnessWordSet).map
          (QuotientGroup.mk' witnessKernel) := by
        rwa [Group.map_verbalSubgroup_of_surjective _ (QuotientGroup.mk'_surjective _)]
      rcases hmap with ⟨g, hg, rfl⟩
      exact ⟨⟨g, verbalSubgroup_witnessCoverGroup_eq ▸ hg⟩, rfl⟩
    have hpQ_ker : pQ.ker = witnessKernel.subgroupOf witnessGamma3Subgroup := by
      ext g
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff g.1
    let eKer : pQ.ker ≃* witnessKernel :=
      (MulEquiv.subgroupCongr hpQ_ker).trans
        ((Subgroup.equivMapOfInjective _ witnessGamma3Subgroup.subtype
            witnessGamma3Subgroup.subtype_injective).trans
          (MulEquiv.subgroupCongr
            (Subgroup.map_subgroupOf_eq_of_le witnessKernel_le_witnessGamma3Subgroup)))
    have hmul : Nat.card witnessKernel * Nat.card VQ = Nat.card witnessGamma3Subgroup := by
      rw [← Nat.card_congr eKer.toEquiv,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective pQ hpQ_surj).toEquiv,
        ← Subgroup.index_eq_card, pQ.ker.card_mul_index]
    rw [card_witnessKernel, card_witnessGamma3Subgroup] at hmul
    omega
  let ι : bogomolovInvariantPres witnessWordSet (FreeGroup (Fin 5)) R →* ψ.ker :=
    QuotientGroup.lift (K.subgroupOf (R ⊓ Group.verbalSubgroup (FreeGroup (Fin 5)) witnessWordSet))
      (MonoidHom.codRestrict
        (MonoidHom.codRestrict
          (q.comp (R ⊓ Group.verbalSubgroup (FreeGroup (Fin 5)) witnessWordSet).subtype) VM
          (fun x ↦ Group.map_verbalSubgroup_le q witnessWordSet (Subgroup.mem_map_of_mem q x.2.2)))
        ψ.ker
        (fun x ↦ Subtype.ext (MonoidHom.mem_ker.mp x.2.1)))
      (fun x hx ↦ by
        rw [MonoidHom.mem_ker]
        exact Subtype.ext (Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr hx)))
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hqx : q x.1 = 1 := congr_arg (fun z : ψ.ker ↦ (z.1 : M)) hy
    exact (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_subgroupOf.mpr
      ((QuotientGroup.eq_one_iff x.1).mp hqx))
  have hker_ge : Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) ≤ Nat.card ψ.ker := by
    let ePres := bogomolovInvariantPresEquiv witnessWordSet π hπ_surj
    rw [Nat.card_congr ePres.toEquiv]
    exact Nat.card_le_card_of_injective ι hι_inj
  have hmulM : Nat.card ψ.ker * Nat.card VQ = Nat.card VM := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      ← Subgroup.index_eq_card, ψ.ker.card_mul_index]
  have hle3 : Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) ≤ 3 := by
    have h27 : Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) * 27 ≤ 81 := by
      calc
        Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) * 27
            ≤ Nat.card ψ.ker * 27 := Nat.mul_le_mul_right 27 hker_ge
        _ = Nat.card VM := hVQ_card ▸ hmulM
        _ ≤ 81 := hVM_le81
    omega
  have hpos : 0 < Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) := Nat.card_pos
  have hge3 : 3 ≤ Nat.card (bogomolovInvariant witnessWordSet WitnessQuotient) :=
    Nat.le_of_dvd hpos h3_dvd
  omega

/-- `witnessKernel` is multiplicatively isomorphic to
`bogomolovInvariant witnessWordSet WitnessQuotient`. -/
theorem witnessKernel_mulEquiv_bogomolovInvariant :
    Nonempty (witnessKernel ≃* bogomolovInvariant witnessWordSet WitnessQuotient) := by
  have hSB : IsSchurBaerVariety.{0} witnessWordSet :=
    isSchurBaerVariety_of_isOuterCommWordSet.{0} isOuterCommWordSet_witnessWordSet
  have _ : Finite (bogomolovInvariant witnessWordSet WitnessQuotient) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB WitnessQuotient
  obtain ⟨K_emb, ⟨eEmb⟩⟩ := exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf hSB
    isMarginalVPSubgroup_witnessKernel (MulEquiv.refl WitnessQuotient)
  have hinf_eq : Group.verbalSubgroup WitnessCoverGroup witnessWordSet ⊓ witnessKernel =
      witnessKernel := by
    rw [verbalSubgroup_witnessCoverGroup_eq, inf_eq_right]
    exact witnessKernel_le_witnessGamma3Subgroup
  let eK : witnessKernel ≃* K_emb := (MulEquiv.subgroupCongr hinf_eq.symm).trans eEmb
  have hK_top : K_emb = ⊤ := by
    have hidx : K_emb.index = 1 := by
      have hmul := K_emb.card_mul_index
      rw [← Nat.card_congr eK.toEquiv, card_witnessKernel,
        card_bogomolovInvariant_witnessQuotient] at hmul
      omega
    exact Subgroup.index_eq_one.mp hidx
  exact ⟨eK.trans ((MulEquiv.subgroupCongr hK_top).trans Subgroup.topEquiv)⟩

/-- `1 → witnessKernel → WitnessCoverGroup → WitnessQuotient → 1` is a genuine nontrivial VP cover
for the $2$-nilpotent variety `witnessWordSet = {[[x₀, x₁], x₂]}`. -/
theorem isVPCover_witnessKernel :
    IsVPCover witnessWordSet (quotientExtension witnessKernel) :=
  (isVPCover_iff.mpr ⟨isVStemExtension_witnessKernel, witnessKernel_mulEquiv_bogomolovInvariant⟩)

/-- `bogomolovInvariant witnessWordSet WitnessQuotient` is multiplicatively isomorphic to
`Multiplicative (ZMod 3)`. -/
theorem bogomolovInvariant_witnessQuotient_mulEquiv_zmod3 :
    Nonempty (bogomolovInvariant witnessWordSet WitnessQuotient ≃* Multiplicative (ZMod 3)) := by
  obtain ⟨e⟩ := witnessKernel_mulEquiv_bogomolovInvariant
  exact ⟨e.symm.trans witnessKernelEquivZMod3⟩

/-- `bogomolovInvariant witnessWordSet WitnessQuotient` is nontrivial. -/
theorem nontrivial_bogomolovInvariant_witnessQuotient :
    Nontrivial (bogomolovInvariant witnessWordSet WitnessQuotient) := by
  obtain ⟨e⟩ := witnessKernel_mulEquiv_bogomolovInvariant
  exact e.injective.nontrivial

end ExactOrderThree

/-! ### 3. Product VP Cover and Joint Intended-Domain Witnesses for All Main Theorems -/

section ProductCoverAndJointWitnesses

/-- The finite non-abelian nilpotent product group `WitnessQuotient × Multiplicative (ZMod 2)`
of order $2 \cdot 3^{16}$. -/
abbrev WitnessProdGroup : Type := WitnessQuotient × Multiplicative (ZMod 2)

/-- The finite covering group `WitnessCoverGroup × Multiplicative (ZMod 2)` of order
$2 \cdot 3^{17}$. -/
abbrev WitnessProdCover : Type := WitnessCoverGroup × Multiplicative (ZMod 2)

/-- The short exact sequence
`1 → witnessKernel → WitnessProdCover → WitnessProdGroup → 1`. -/
def witnessProdExtension : GroupExtension witnessKernel WitnessProdCover WitnessProdGroup where
  inl := MonoidHom.prod witnessKernel.subtype 1
  rightHom := MonoidHom.prodMap (QuotientGroup.mk' witnessKernel) (MonoidHom.id _)
  inl_injective := fun a b hab ↦
    witnessKernel.subtype_injective (congr_arg Prod.fst hab)
  range_inl_eq_ker_rightHom := by
    ext ⟨g, t⟩
    change (∃ k : witnessKernel, (k.1, (1 : Multiplicative (ZMod 2))) = (g, t)) ↔
      (QuotientGroup.mk' witnessKernel g, t) = (1, 1)
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨(QuotientGroup.eq_one_iff k.1).mpr k.2, rfl⟩
    · rintro ⟨hg, rfl⟩
      exact ⟨⟨g, (QuotientGroup.eq_one_iff g).mp hg⟩, rfl, rfl⟩
  rightHom_surjective := fun ⟨q, t⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective witnessKernel q
    exact ⟨(g, t), rfl⟩

/-- `WitnessProdGroup` is non-abelian. -/
theorem not_isMulCommutative_witnessProdGroup : ¬ IsMulCommutative WitnessProdGroup := by
  intro hcomm
  apply not_isMulCommutative_quotient_witnessKernel
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  exact congr_arg Prod.fst (hcomm.is_comm.comm (a, 1) (b, 1))

/-- `bogomolovInvariant witnessWordSet WitnessProdGroup` is isomorphic to `witnessKernel`. -/
theorem witnessKernel_mulEquiv_bogomolovInvariant_prod :
    Nonempty (witnessKernel ≃* bogomolovInvariant witnessWordSet WitnessProdGroup) := by
  have hV2bot : Group.verbalSubgroup (Multiplicative (ZMod 2)) witnessWordSet = ⊥ := by
    rw [Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet]
    intro v hv g
    rw [Set.mem_singleton_iff.mp hv, evalWord_centerByCenterWord]
    exact commElem_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have _ : Subsingleton (bogomolovInvariant witnessWordSet (Multiplicative (ZMod 2))) :=
    subsingleton_bogomolovInvariant_of_verbalSubgroup_eq_bot witnessWordSet _ hV2bot
  let eProd := bogomolovInvariantProdEquiv isOuterCommWordSet_witnessWordSet
    WitnessQuotient (Multiplicative (ZMod 2))
  let eFst : bogomolovInvariant witnessWordSet WitnessQuotient ×
      bogomolovInvariant witnessWordSet (Multiplicative (ZMod 2)) ≃*
      bogomolovInvariant witnessWordSet WitnessQuotient := {
    toFun := Prod.fst
    invFun := fun x ↦ (x, 1)
    left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 y)
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }
  obtain ⟨eQ⟩ := witnessKernel_mulEquiv_bogomolovInvariant
  exact ⟨eQ.trans (eFst.symm.trans eProd.symm)⟩

/-- `witnessProdExtension` is a genuine nontrivial VP cover of `WitnessProdGroup` for
`witnessWordSet = {centerByCenterWord 1 (FreeGroup.of 0)}`. -/
theorem isVPCover_witnessProdExtension :
    IsVPCover witnessWordSet witnessProdExtension := by
  rw [isVPCover_iff]
  refine ⟨?_, witnessKernel_mulEquiv_bogomolovInvariant_prod⟩
  rw [isVStemExtension_iff]
  have hM : IsMarginalExtension witnessWordSet witnessProdExtension := by
    rw [isMarginalExtension_iff]
    refine le_trans ?_ (center_le_marginalSubgroup_witnessWordSet WitnessProdCover)
    rintro _ ⟨k, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro ⟨g, t⟩
    exact Prod.ext (Subgroup.mem_center_iff.mp (witnessKernel_le_center k.2) g)
      (by change t * 1 = 1 * t; rw [mul_one, one_mul])
  refine ⟨isMarginalVPExtension_iff.mpr ⟨hM, ?_⟩, ?_⟩
  · rw [isVPExtension_iff_forall_mem_wordValueSet_eq_one hM]
    rintro _ ⟨k, rfl⟩ hxW
    rcases mem_wordValueSet_iff.mp hxW with heq | ⟨v, hv, g, hgv⟩
    · exact heq
    · rw [Set.mem_singleton_iff.mp hv, evalWord_centerByCenterWord,
        FreeGroup.evalWord_of, commElem_eq_pcomm, commElem_eq_pcomm] at hgv
      have hfst : pcomm (pcomm (g 0).1 (g 1).1) (g 2).1 = k.1 := congr_arg Prod.fst hgv
      have hk1 : k.1 = 1 := hfst ▸ pcomm_triple_mem_witnessKernel_eq_one (g 0).1 (g 1).1 (g 2).1
        (hfst.symm ▸ k.2)
      exact Prod.ext hk1 rfl
  · rintro _ ⟨k, rfl⟩
    have hk_mem : k.1 ∈ Group.verbalSubgroup WitnessCoverGroup witnessWordSet :=
      verbalSubgroup_witnessCoverGroup_eq.symm ▸ witnessKernel_le_witnessGamma3Subgroup k.2
    let ι₁ : WitnessCoverGroup →* WitnessProdCover := MonoidHom.inl _ _
    exact Group.map_verbalSubgroup_le ι₁ witnessWordSet ⟨k.1, hk_mem, rfl⟩

/-- The canonical index-$2$ Sylow $3$-subgroup `WitnessQuotient × {1}` of `WitnessProdGroup`. -/
def witnessProdSylowSubgroup : Subgroup WitnessProdGroup :=
  (⊤ : Subgroup WitnessQuotient).prod (⊥ : Subgroup (Multiplicative (ZMod 2)))

/-- `witnessProdSylowSubgroup` has index `2` in `WitnessProdGroup`. -/
theorem index_witnessProdSylowSubgroup : witnessProdSylowSubgroup.index = 2 := by
  let e : witnessProdSylowSubgroup ≃* WitnessQuotient := {
    toFun := fun x ↦ x.1.1
    invFun := fun q ↦ ⟨(q, 1), ⟨Subgroup.mem_top q, Subgroup.mem_bot.mpr rfl⟩⟩
    left_inv := fun ⟨⟨q, t⟩, ht⟩ ↦ by
      have ht1 : t = 1 := Subgroup.mem_bot.mp ht.2
      subst ht1; rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }
  have hmul : witnessProdSylowSubgroup.index * Nat.card witnessProdSylowSubgroup =
      2 * Nat.card WitnessQuotient := by
    rw [Subgroup.index_mul_card, Nat.card_prod, mul_comm]
    simp
  rw [Nat.card_congr e.toEquiv] at hmul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul

/-- Joint intended-domain witness inhabiting the subgroup, Sylow, and direct-product theorems on
the concrete non-abelian finite nilpotent group
`G = WitnessProdGroup = WitnessQuotient × Multiplicative (ZMod 2)` with nontrivial
`bogomolovInvariant witnessWordSet G ≃* Multiplicative (ZMod 3)`, proper subgroup `H` of index `2`,
and genuine VP cover `witnessProdExtension`. -/
theorem witness_main_theorems_joint :
    ¬ IsMulCommutative WitnessProdGroup ∧
    Group.IsNilpotent WitnessProdGroup ∧
    Nat.card (bogomolovInvariant witnessWordSet WitnessProdGroup) = 3 ∧
    IsVPCover witnessWordSet witnessProdExtension ∧
    witnessProdSylowSubgroup.index = 2 ∧
    (let B := witnessProdSylowSubgroup.comap witnessProdExtension.rightHom
     ∃ K : Subgroup (bogomolovInvariant witnessWordSet witnessProdSylowSubgroup),
       Nonempty (↥⁅(Group.verbalSubgroup B {FreeGroup.of 0}).map B.subtype,
         subgroupPow witnessProdExtension.inl.range witnessProdSylowSubgroup.index⁆ ≃* K)) ∧
    (have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     ∀ (P : Sylow 3 (bogomolovInvariant witnessWordSet WitnessProdGroup))
       (Gp : Sylow 3 WitnessProdGroup),
       Nonempty (P ≃* bogomolovInvariant witnessWordSet Gp)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcard3 : Nat.card (bogomolovInvariant witnessWordSet WitnessProdGroup) = 3 := by
    obtain ⟨e⟩ := witnessKernel_mulEquiv_bogomolovInvariant_prod
    rw [← Nat.card_congr e.toEquiv, card_witnessKernel]
  have hH1_p : IsPGroup 3 WitnessQuotient := isPGroup_witnessQuotient
  have hH2_q : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (show Nat.card (Multiplicative (ZMod 2)) = 2 ^ 1 by simp)
  refine ⟨not_isMulCommutative_witnessProdGroup, inferInstance, hcard3,
    isVPCover_witnessProdExtension, index_witnessProdSylowSubgroup, ?_, ?_⟩
  · exact exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index
      isOuterCommWordIn_one_of_zero isVPCover_witnessProdExtension
      (range_inl_le_comap witnessProdExtension witnessProdSylowSubgroup)
      (comapQuotientMulEquiv witnessProdExtension witnessProdSylowSubgroup)
  · intro P Gp
    exact sylow_bogomolovInvariant_prod_mulEquiv isOuterCommWordSet_witnessWordSet
      hH1_p hH2_q P Gp

/-- The cyclic order-$2$ subgroup `{1} × Multiplicative (ZMod 2)` of `WitnessProdGroup`. -/
def witnessProdCyclicSubgroup : Subgroup WitnessProdGroup :=
  (⊥ : Subgroup WitnessQuotient).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))

private theorem isCyclic_witnessProdCyclicSubgroup : IsCyclic witnessProdCyclicSubgroup := by
  let e : witnessProdCyclicSubgroup ≃* Multiplicative (ZMod 2) := {
    toFun := fun x ↦ x.1.2
    invFun := fun t ↦ ⟨(1, t), ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top t⟩⟩
    left_inv := fun ⟨⟨q, t⟩, hqt⟩ ↦ by
      have hq1 : q = 1 := Subgroup.mem_bot.mp hqt.1
      subst hq1; rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Joint intended-domain witness inhabiting the marginal-VP embedding, Sylow, coprime-order,
exponent-bound (general and cyclic), and nilpotent Sylow decomposition results on
`WitnessProdGroup` and `WitnessCoverGroup`. -/
theorem witness_corollaries_joint :
    (∃ K : Subgroup (bogomolovInvariant witnessWordSet WitnessQuotient),
      Nonempty (↥(Group.verbalSubgroup WitnessCoverGroup witnessWordSet ⊓ witnessKernel) ≃* K)) ∧
    (have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     ∀ (Gp : Sylow 3 WitnessProdGroup) (P : Sylow 3 witnessKernel),
       let B := (Gp : Subgroup WitnessProdGroup).comap witnessProdExtension.rightHom
       ∃ K : Subgroup (bogomolovInvariant witnessWordSet Gp),
         Nonempty (↥⁅(Group.verbalSubgroup B {FreeGroup.of 0}).map B.subtype,
           (P : Subgroup witnessKernel).map witnessProdExtension.inl⁆ ≃* K)) ∧
    (let B := witnessProdSylowSubgroup.comap witnessProdExtension.rightHom
     ∃ K : Subgroup (bogomolovInvariant witnessWordSet witnessProdSylowSubgroup),
       Nonempty (↥⁅(Group.verbalSubgroup B {FreeGroup.of 0}).map B.subtype,
         subgroupCoprimeOrder witnessProdExtension.inl.range
           witnessProdSylowSubgroup.index⁆ ≃* K)) ∧
    (let B := witnessProdSylowSubgroup.comap witnessProdExtension.rightHom
     0 < Monoid.exponent ↥⁅(Group.verbalSubgroup B {FreeGroup.of 0}).map B.subtype,
       witnessProdExtension.inl.range⁆ ∧
     0 < Monoid.exponent (bogomolovInvariant witnessWordSet witnessProdSylowSubgroup) ∧
     Monoid.exponent ↥⁅(Group.verbalSubgroup B {FreeGroup.of 0}).map B.subtype,
       witnessProdExtension.inl.range⁆ ∣
       witnessProdSylowSubgroup.index *
         Monoid.exponent (bogomolovInvariant witnessWordSet witnessProdSylowSubgroup)) ∧
    (let Bc := witnessProdCyclicSubgroup.comap witnessProdExtension.rightHom
     Monoid.exponent ↥⁅(Group.verbalSubgroup Bc {FreeGroup.of 0}).map Bc.subtype,
       witnessProdExtension.inl.range⁆ ∣ witnessProdCyclicSubgroup.index) ∧
    (have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     ∀ (P : Sylow 3 (bogomolovInvariant witnessWordSet WitnessProdGroup))
       (Gp : Sylow 3 WitnessProdGroup),
       Nonempty (P ≃* bogomolovInvariant witnessWordSet Gp)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : IsCyclic witnessProdCyclicSubgroup := isCyclic_witnessProdCyclicSubgroup
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf
      (isSchurBaerVariety_of_isOuterCommWordSet.{0} isOuterCommWordSet_witnessWordSet)
      isMarginalVPSubgroup_witnessKernel (MulEquiv.refl _)
  · intro Gp P
    exact exists_subgroup_bogomolovInvariant_sylow_mulEquiv_commutator_sylow
      isOuterCommWordIn_one_of_zero isVPCover_witnessProdExtension Gp
      (range_inl_le_comap witnessProdExtension Gp.toSubgroup)
      (comapQuotientMulEquiv witnessProdExtension Gp.toSubgroup) P
  · exact exists_subgroup_bogomolovInvariant_mulEquiv_commutator_coprimeOrder
      isOuterCommWordIn_one_of_zero isVPCover_witnessProdExtension
      (range_inl_le_comap witnessProdExtension witnessProdSylowSubgroup)
      (comapQuotientMulEquiv witnessProdExtension witnessProdSylowSubgroup)
  · exact exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant
      isOuterCommWordIn_one_of_zero isVPCover_witnessProdExtension
      (range_inl_le_comap witnessProdExtension witnessProdSylowSubgroup)
      (comapQuotientMulEquiv witnessProdExtension witnessProdSylowSubgroup)
  · exact exponent_commutator_dvd_index_of_isCyclic
      isOuterCommWordIn_one_of_zero isVPCover_witnessProdExtension
      (range_inl_le_comap witnessProdExtension witnessProdCyclicSubgroup)
      (comapQuotientMulEquiv witnessProdExtension witnessProdCyclicSubgroup)
  · intro P Gp
    exact sylow_bogomolovInvariant_mulEquiv_of_isNilpotent isOuterCommWordSet_witnessWordSet P Gp

/-- Concrete finite abelian witness showing that for a finite abelian group `A` whose cardinality
divides a power of `p ^ α * n` with `Nat.Coprime p n`, the `n`-th power subgroup
`subgroupPow ⊤ n` need not equal a Sylow `p`-subgroup `P` of `A` (though `P ≤ subgroupPow ⊤ n`
holds unconditionally). Here `A = Multiplicative (ZMod 3) × Multiplicative (ZMod 4)`, `p = 3`,
and `n = 2`. -/
theorem powSubgroup_ne_sylow_witness :
    let A := Multiplicative (ZMod 3) × Multiplicative (ZMod 4)
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Nat.Coprime 3 2 ∧ Nat.card A ∣ (3 * 2) ^ 2 ∧
      ∀ P : Sylow 3 A, subgroupPow (⊤ : Subgroup A) 2 ≠ P.toSubgroup := by
  let A := Multiplicative (ZMod 3) × Multiplicative (ZMod 4)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by decide, ?_, ?_⟩
  · have hcard : Nat.card A = 12 := by simp [A]
    rw [hcard]; decide
  · intro P heq
    let g : A := (1, Multiplicative.ofAdd (1 : ZMod 4))
    have hg2_mem : g ^ 2 ∈ subgroupPow (⊤ : Subgroup A) 2 :=
      pow_mem_subgroupPow (Subgroup.mem_top g) 2
    rw [heq] at hg2_mem
    obtain ⟨k, hk⟩ := P.isPGroup ⟨g ^ 2, hg2_mem⟩
    have hk_val : (g ^ 2) ^ (3 ^ k) = 1 := congr_arg Subtype.val hk
    have hpow2 : (g ^ 2) ^ 2 = 1 := by
      apply Prod.ext
      · rfl
      · change Multiplicative.ofAdd ((4 : ℕ) • (1 : ZMod 4)) = Multiplicative.ofAdd 0
        rfl
    have hpow_odd : ∀ m : ℕ, (g ^ 2) ^ (2 * m + 1) = g ^ 2 := fun m ↦ by
      rw [pow_add, pow_mul, hpow2, one_pow, one_mul, pow_one]
    have h3_odd : ∃ m : ℕ, 3 ^ k = 2 * m + 1 := by
      have hmod : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t ↦ by
        induction t with
        | zero => rfl
        | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
      exact ⟨3 ^ k / 2, by have := hmod k; omega⟩
    rcases h3_odd with ⟨m, hm⟩
    rw [hm, hpow_odd m] at hk_val
    have hne : (g ^ 2).2 ≠ (1 : Multiplicative (ZMod 4)) := by
      intro h
      have h20 : (2 : ZMod 4) = 0 := by
        change Multiplicative.toAdd (g ^ 2).2 = Multiplicative.toAdd (1 : Multiplicative (ZMod 4))
        rw [h]
      exact absurd (congr_arg ZMod.val h20) (by decide)
    exact hne (congr_arg Prod.snd hk_val)

end ProductCoverAndJointWitnesses

end Papers.arxiv_2303_05765
