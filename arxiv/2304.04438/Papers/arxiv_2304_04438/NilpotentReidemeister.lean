module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04438.NilpotentSubfactors
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 4.2: Reidemeister Product Formula and Determinant Formula for Nilpotent Groups

This module formalizes Section 4.2 (`main.tex`, lines 649–990: Proposition 4.12, Theorem 4.13,
and Theorem 4.14) of Charlotte Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued
maps on nilmanifolds* (`arXiv:2304.04438v1`), proved under standard Lean axioms.

## Main results

- `reidemeisterNumber_eq_top_iff_exists_hasEigenvalueOne` and
  `reidemeisterNumber_eq_top_iff_exists_reidemeisterNumber_eq_top`: **Proposition 4.12**
  ($R(\phi) = \infty \iff \exists i \in \{1, \dots, c\},\; \phi_i$ has eigenvalue $1$).
- `reidemeisterNumber_eq_prod_lcsInducedHom`: **Theorem 4.13**
  ($R(\phi) = \prod_{i=1}^c R(\phi_i)$).
- `index_eq_prod_lcsSubfactor_index`: subgroup index tower formula
  ($[N : H] = \prod_{i=1}^c [N_i / N_{i+1} : H_i N_{i+1} / N_{i+1}]$).
- `reidemeisterNumber_eq_index_mul_ennrealAbsInf_det` and
  `reidemeisterNumber_eq_index_mul_ennrealAbsInf_det_blockDiagonal`: **Theorem 4.14**
  ($R(\phi) = [N : H] \cdot |\det(I_{\sum k_i} - M)|_\infty$ for the block-diagonal rational matrix
  $M = \mathrm{diag}(M_1, \dots, M_c)$).
- `heisenberg_reidemeisterNumber_product_witness`: concrete non-abelian `[Nontrivial]` witness on
  `TauCeti.HeisenbergGroup ℤ` verifying Theorems 4.13 and 4.14.
-/

@[expose] public section

namespace Papers.arxiv_2304_04438

open Subgroup ENNReal
open scoped commutatorElement Matrix

/-! ### 1. Reduction Bridges to `kerRestrictedHom` and `quotientInducedHom` -/

section TopLayerBridges

variable {N : Type*} [Group N] [Group.IsNilpotent N]

private lemma reidemeisterNumber_lcsInducedHom_top_eq_ker [IsMulTorsionFree N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) :
    let hφc : ∀ a : H, (a : N) ∈ lcsIsolator N c → φ a ∈ lcsIsolator N c :=
      fun _ ha ↦ map_mem_lcsIsolator φ ((lcsIsolator_subgroup_eq_subgroupOf H c).symm ▸ ha)
    Group.reidemeisterNumber (lcsInducedHom φ c) =
      Group.reidemeisterNumber (Group.kerRestrictedHom φ hφc) := by
  intro hφc
  have hbot : (lcsIsolator N (c + 1)).subgroupOf (lcsIsolator N c) = ⊥ := by
    rw [lcsIsolator_eq_bot_of_nilpotencyClass_le hc, Subgroup.bot_subgroupOf]
  let e : lcsFactor N c ≃* ↥(lcsIsolator N c) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  have he_mk : ∀ x : ↥(lcsIsolator N c),
      e (QuotientGroup.mk' ((lcsIsolator N (c + 1)).subgroupOf (lcsIsolator N c)) x) = x :=
    fun _ ↦ rfl
  have hmap : (lcsSubfactor H c).map e.toMonoidHom = H.subgroupOf (lcsIsolator N c) := by
    rw [lcsSubfactor_eq_map_subgroupOf H c, Subgroup.map_map]
    have hcomp : e.toMonoidHom.comp
        (QuotientGroup.mk' ((lcsIsolator N (c + 1)).subgroupOf (lcsIsolator N c))) =
        MonoidHom.id _ := MonoidHom.ext he_mk
    rw [hcomp, Subgroup.map_id]
  let eH : lcsSubfactor H c ≃* H.subgroupOf (lcsIsolator N c) :=
    (Subgroup.equivMapOfInjective (lcsSubfactor H c) e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hmap)
  refine Group.reidemeisterNumber_congr_mulEquiv e eH (fun _ ↦ rfl) fun u ↦ ?_
  let π := QuotientGroup.mk' ((lcsIsolator N (c + 1)).subgroupOf (lcsIsolator N c))
  have hu : u.1 ∈ (H.subgroupOf (lcsIsolator N c)).map π :=
    lcsSubfactor_eq_map_subgroupOf H c ▸ u.2
  obtain ⟨⟨h, hhNc⟩, hhH, hhu⟩ := Subgroup.mem_map.mp hu
  have hhHc : (⟨h, hhH⟩ : H) ∈ lcsIsolator H c :=
    (lcsIsolator_subgroup_eq_subgroupOf H c).symm ▸ hhNc
  have hu_eq : u = ⟨π ⟨h, (map_lcsIsolator_subtype_le H c ⟨⟨h, hhH⟩, hhHc, rfl⟩).2⟩,
      Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨⟨h, hhH⟩, hhHc, rfl⟩)⟩ :=
    Subtype.ext hhu.symm
  have heHu : eH u = ⟨⟨h, hhNc⟩, hhH⟩ :=
    Subtype.ext (Subtype.ext (by
      change (e u.1 : N) = h; rw [← hhu, he_mk]))
  rw [heHu, hu_eq, lcsInducedHom_mk φ c ⟨h, hhH⟩ hhHc, he_mk]
  rfl

private lemma reidemeisterNumber_lcsQuotientHom_eq {H : Subgroup N} [H.FiniteIndex]
    (φ : H →* N) (c : ℕ) :
    let hφc : ∀ a : H, (a : N) ∈ lcsIsolator N c → φ a ∈ lcsIsolator N c :=
      fun _ ha ↦ map_mem_lcsIsolator φ ((lcsIsolator_subgroup_eq_subgroupOf H c).symm ▸ ha)
    Group.reidemeisterNumber (lcsQuotientHom φ c) =
      Group.reidemeisterNumber (Group.quotientInducedHom φ hφc) := by
  intro hφc
  exact Group.reidemeisterNumber_congr_mulEquiv (MulEquiv.refl _)
    (MulEquiv.subgroupCongr (lcsQuotientSubgroup_eq_sup_map c H)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma reidemeisterNumber_eq_one_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    {H : Subgroup G} (φ : H →* G) : Group.reidemeisterNumber φ = 1 := by
  have : Unique (Group.TwistedConj.Quotient φ) :=
    { default := Quotient.mk _ 1
      uniq := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg (Quotient.mk _) (Subsingleton.elim x 1) }
  rw [Group.reidemeisterNumber_def, ENat.card_eq_coe_fintype_card, Fintype.card_unique]
  rfl

private lemma reidemeisterNumber_lcsInducedHom_one_eq [IsMulTorsionFree N] {H : Subgroup N}
    [H.FiniteIndex] (φ : H →* N) (hc : Group.nilpotencyClass N ≤ 1) :
    Group.reidemeisterNumber (lcsInducedHom φ 1) = Group.reidemeisterNumber φ := by
  have h1 := reidemeisterNumber_lcsInducedHom_top_eq_ker φ hc
  let e : ↥(lcsIsolator N 1) ≃* N :=
    (MulEquiv.subgroupCongr lcsIsolator_one).trans Subgroup.topEquiv
  have hmap : (H.subgroupOf (lcsIsolator N 1)).map e.toMonoidHom = H := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨⟨x, by rw [lcsIsolator_one]; trivial⟩, hx, rfl⟩⟩
    have hyval : (y : N) = x := hyx
    rwa [← hyval]
  let eH : H.subgroupOf (lcsIsolator N 1) ≃* H :=
    (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr hmap)
  rw [h1]
  exact Group.reidemeisterNumber_congr_mulEquiv e eH (fun _ ↦ rfl) (fun _ ↦ rfl)

end TopLayerBridges

/-! ### 2. Proposition 4.12 (`R(φ) = ⊤ ↔ ∃ i ∈ {1, ..., c}, HasEigenvalueOne φ_i`) -/

section Prop412

/-- **Proposition 4.12, Reidemeister form** (`arXiv:2304.04438v1`, `\label{4.3.3 MM}`, p. 11):
for a finitely generated torsion-free nilpotent group `N` of class `≤ c`, `H ≤_f N`, and
`φ : H →* N`, $R(\phi) = \infty \iff \exists i \in \{1, \dots, c\},\; R(\phi_i) = \infty$. -/
theorem reidemeisterNumber_eq_top_iff_exists_reidemeisterNumber_eq_top
    (c : ℕ) {N : Type*} [Group N] [Group.FG N] [Group.IsNilpotent N] [IsMulTorsionFree N]
    {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    (hc : Group.nilpotencyClass N ≤ c) :
    Group.reidemeisterNumber φ = ⊤ ↔
      ∃ i ∈ Finset.Icc 1 c, Group.reidemeisterNumber (lcsInducedHom φ i) = ⊤ := by
  induction c generalizing N with
  | zero =>
    have hbot : (⊤ : Subgroup N) = ⊥ := by
      simpa using Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
    have : Subsingleton N := ⟨fun x y ↦
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top y)).symm⟩
    rw [reidemeisterNumber_eq_one_of_subsingleton φ]
    simp
  | succ c' ih =>
    rcases c' with _ | c
    · rw [← reidemeisterNumber_lcsInducedHom_one_eq φ hc]
      simp
    · let Q := lcsTopQuotient N (c + 2)
      have : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
      have hQ_cl : Group.nilpotencyClass Q ≤ c + 1 := nilpotencyClass_lcsTopQuotient_le (c + 1)
      let φbar := lcsQuotientHom φ (c + 2)
      have hIH := ih φbar hQ_cl
      let hφc : ∀ a : H, (a : N) ∈ lcsIsolator N (c + 2) → φ a ∈ lcsIsolator N (c + 2) :=
        fun _ ha ↦ map_mem_lcsIsolator φ ((lcsIsolator_subgroup_eq_subgroupOf H (c + 2)).symm ▸ ha)
      have hRbar_eq : Group.reidemeisterNumber φbar =
          Group.reidemeisterNumber (Group.quotientInducedHom φ hφc) :=
        reidemeisterNumber_lcsQuotientHom_eq φ (c + 2)
      have hRker_eq : Group.reidemeisterNumber (lcsInducedHom φ (c + 2)) =
          Group.reidemeisterNumber (Group.kerRestrictedHom φ hφc) :=
        reidemeisterNumber_lcsInducedHom_top_eq_ker φ hc
      constructor
      · intro htop
        by_cases hbar : Group.reidemeisterNumber φbar = ⊤
        · obtain ⟨i, hi, hi_top⟩ := hIH.mp hbar
          have hi_lt : i < c + 2 := by have := (Finset.mem_Icc.mp hi).2; omega
          rw [reidemeisterNumber_lcsInducedHom_lcsQuotientHom φ hc hi_lt] at hi_top
          exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hi_lt.le⟩, hi_top⟩
        · refine ⟨c + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
          by_contra hker_ne
          have hle := reidemeisterNumber_shortExact_le_mul_of_le_center φ hφc
            (lcsIsolator_le_center_of_nilpotencyClass_le hc)
          rw [← hRbar_eq, ← hRker_eq, htop] at hle
          exact (WithTop.mul_lt_top (lt_top_iff_ne_top.mpr hker_ne)
            (lt_top_iff_ne_top.mpr hbar)).not_ge hle
      · rintro ⟨i, hi, hi_top⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hilt
        · by_cases hbar : Group.reidemeisterNumber φbar = ⊤
          · exact reidemeisterNumber_shortExact_eq_top_of_quotient φ hφc (hRbar_eq ▸ hbar)
          · have hno_eig : ∀ k ∈ Finset.Icc 1 (c + 1),
                ¬ HasEigenvalueOne (lcsInducedHom φbar k) := by
              intro k hk heig
              have hktop := (hasEigenvalueOne_lcsInducedHom_iff_reidemeisterNumber_eq_top φbar
                (Finset.mem_Icc.mp hk).1).mp heig
              exact hbar (hIH.mpr ⟨k, hk, hktop⟩)
            have hfin_φbar : Finite {x : lcsQuotientSubgroup (c + 2) H // φbar x = x} := by
              by_contra hnot
              obtain ⟨k, hk, heig⟩ :=
                exists_hasEigenvalueOne_lcsInducedHom_of_infinite_fixedPoints φbar hQ_cl
                  (not_finite_iff_infinite.mp hnot)
              exact hno_eig k hk heig
            let eqSub := MulEquiv.subgroupCongr (lcsQuotientSubgroup_eq_sup_map (c + 2) H)
            have _ := hfin_φbar
            have hfin_q : Finite {x : ↥((H ⊔ lcsIsolator N (c + 2)).map
                  (QuotientGroup.mk' (lcsIsolator N (c + 2)))) //
                Group.quotientInducedHom φ hφc x = x} :=
              Finite.of_equiv {x : lcsQuotientSubgroup (c + 2) H // φbar x = x}
                { toFun := fun x ↦ ⟨eqSub x.1, x.2⟩
                  invFun := fun y ↦ ⟨eqSub.symm y.1, by
                    change Group.quotientInducedHom φ hφc (eqSub (eqSub.symm y.1)) =
                      (eqSub.symm y.1).1
                    rw [MulEquiv.apply_symm_apply]; exact y.2⟩
                  left_inv := fun _ ↦ Subtype.ext (MulEquiv.symm_apply_apply _ _)
                  right_inv := fun _ ↦ Subtype.ext (MulEquiv.apply_symm_apply _ _) }
            exact reidemeisterNumber_shortExact_eq_top_of_ker φ hφc hfin_q (hRker_eq ▸ hi_top)
        · have hi_mem : i ∈ Finset.Icc 1 (c + 1) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_of_lt_succ hilt⟩
          have hbar : Group.reidemeisterNumber φbar = ⊤ := hIH.mpr ⟨i, hi_mem, by
            rwa [reidemeisterNumber_lcsInducedHom_lcsQuotientHom φ hc hilt]⟩
          exact reidemeisterNumber_shortExact_eq_top_of_quotient φ hφc (hRbar_eq ▸ hbar)

/-- **Proposition 4.12** (`arXiv:2304.04438v1`, `\label{4.3.3 MM}`, p. 11):
$R(\phi) = \infty \iff \exists i \in \{1, \dots, c\},\; \phi_i$ has eigenvalue $1$. -/
theorem reidemeisterNumber_eq_top_iff_exists_hasEigenvalueOne {N : Type*} [Group N] [Group.FG N]
    [Group.IsNilpotent N] [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) :
    Group.reidemeisterNumber φ = ⊤ ↔
      ∃ i ∈ Finset.Icc 1 c, HasEigenvalueOne (lcsInducedHom φ i) := by
  rw [reidemeisterNumber_eq_top_iff_exists_reidemeisterNumber_eq_top c φ hc]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦
    (hasEigenvalueOne_lcsInducedHom_iff_reidemeisterNumber_eq_top φ (Finset.mem_Icc.mp hi).1).symm

end Prop412

/-! ### 3. Theorem 4.13 (`R(φ) = ∏ i ∈ Icc 1 c, R(φ_i)`) -/

section Thm413

private lemma enat_prod_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (h0 : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i) = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := by
      intro hzero
      rw [Finset.prod_eq_zero_iff] at hzero
      obtain ⟨i, hi, hi0⟩ := hzero
      exact hs0 i hi hi0
    constructor
    · intro htop
      by_cases hfa : f a = ⊤
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · by_cases hps : (∏ i ∈ s, f i) = ⊤
        · obtain ⟨i, hi, hit⟩ := (ih hs0).mp hps
          exact ⟨i, Finset.mem_insert_of_mem hi, hit⟩
        · exact absurd htop
            (WithTop.mul_lt_top (lt_top_iff_ne_top.mpr hfa) (lt_top_iff_ne_top.mpr hps)).ne
    · rintro ⟨i, hi, hit⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hit]; exact WithTop.top_mul hprod0
      · rw [(ih hs0).mpr ⟨i, his, hit⟩]; exact WithTop.mul_top ha0

/-- **Theorem 4.13** (`arXiv:2304.04438v1`, `\label{R(f) product}`, p. 13): for a finitely
generated torsion-free nilpotent group `N` of nilpotency class `≤ c`, `H ≤_f N`, and `φ : H →* N`,
$R(\phi) = \prod_{i=1}^c R(\phi_i)$. -/
theorem reidemeisterNumber_eq_prod_lcsInducedHom
    (c : ℕ) {N : Type*} [Group N] [Group.FG N] [Group.IsNilpotent N] [IsMulTorsionFree N]
    {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    (hc : Group.nilpotencyClass N ≤ c) :
    Group.reidemeisterNumber φ =
      ∏ i ∈ Finset.Icc 1 c, Group.reidemeisterNumber (lcsInducedHom φ i) := by
  induction c generalizing N with
  | zero =>
    have hbot : (⊤ : Subgroup N) = ⊥ := by
      simpa using Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
    have : Subsingleton N := ⟨fun x y ↦
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top y)).symm⟩
    rw [reidemeisterNumber_eq_one_of_subsingleton φ]; simp
  | succ c' ih =>
    rcases c' with _ | c
    · rw [Finset.Icc_self, Finset.prod_singleton, reidemeisterNumber_lcsInducedHom_one_eq φ hc]
    · classical
      by_cases htop : Group.reidemeisterNumber φ = ⊤
      · have hex :=
          (reidemeisterNumber_eq_top_iff_exists_reidemeisterNumber_eq_top (c + 2) φ hc).mp htop
        rw [htop, (enat_prod_eq_top_iff (Finset.Icc 1 (c + 2))
          (fun i ↦ Group.reidemeisterNumber (lcsInducedHom φ i))
          (fun _ _ ↦ Group.reidemeisterNumber_ne_zero _)).mpr hex]
      · have hno_eig : ∀ i ∈ Finset.Icc 1 (c + 2), ¬ HasEigenvalueOne (lcsInducedHom φ i) := by
          intro i hi heig
          exact htop
            ((reidemeisterNumber_eq_top_iff_exists_hasEigenvalueOne φ hc).mpr ⟨i, hi, heig⟩)
        let hφc : ∀ a : H, (a : N) ∈ lcsIsolator N (c + 2) → φ a ∈ lcsIsolator N (c + 2) :=
          fun _ ha ↦ map_mem_lcsIsolator φ <|
            (lcsIsolator_subgroup_eq_subgroupOf H (c + 2)).symm ▸ ha
        have hstab : ∀ (y : N) (γ : H),
            QuotientGroup.mk' (lcsIsolator N (c + 2)) y =
              QuotientGroup.mk' (lcsIsolator N (c + 2)) γ.1 *
                QuotientGroup.mk' (lcsIsolator N (c + 2)) y *
                (QuotientGroup.mk' (lcsIsolator N (c + 2)) (φ γ))⁻¹ →
            (γ : N) ∈ lcsIsolator N (c + 2) := by
          intro y γ hy
          by_contra hnot
          have hγ_not_Hc : γ ∉ lcsIsolator H (c + 2) := by
            rwa [lcsIsolator_subgroup_eq_subgroupOf]
          let S := (Finset.Icc 1 (c + 1)).filter (fun k ↦ γ ∈ lcsIsolator H k)
          have h1S : 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
          let k := S.max' ⟨1, h1S⟩
          have hk_mem : k ∈ Finset.Icc 1 (c + 1) := (Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)).1
          have hγ_Hk : γ ∈ lcsIsolator H k := (Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)).2
          have hγ_not_next : γ ∉ lcsIsolator H (k + 1) := by
            rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk_mem).2 with hkc | hklt
            · rwa [hkc]
            · intro hmem
              have hle := S.le_max' (k + 1) (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, hklt⟩, hmem⟩)
              exact absurd hle (not_le.mpr (Nat.lt_succ_self k))
          have hrel_Nc : y⁻¹ * (γ.1 * y * (φ γ)⁻¹) ∈ lcsIsolator N (c + 2) := by
            refine QuotientGroup.eq.mp ?_
            change QuotientGroup.mk' (lcsIsolator N (c + 2)) y =
              QuotientGroup.mk' (lcsIsolator N (c + 2)) (γ.1 * y * (φ γ)⁻¹)
            rwa [map_mul, map_mul, map_inv]
          have hcomm_mem : ⁅y⁻¹, γ.1⁆ ∈ lcsIsolator N (k + 1) :=
            commutator_top_lcsIsolator_le k
              (Subgroup.commutator_mem_commutator (mem_top y⁻¹)
                ((map_lcsIsolator_subtype_le H k ⟨γ, hγ_Hk, rfl⟩).2))
          have hrel_next : y⁻¹ * γ.1 * y * (φ γ)⁻¹ ∈ lcsIsolator N (k + 1) := by
            have hk1_le : k + 1 ≤ c + 2 := by have := (Finset.mem_Icc.mp hk_mem).2; omega
            have h1 := antitone_lcsIsolator hk1_le hrel_Nc
            simpa [mul_assoc] using h1
          have hγφ_mem : γ.1 * (φ γ)⁻¹ ∈ lcsIsolator N (k + 1) := by
            have hdecomp : γ.1 * (φ γ)⁻¹ = ⁅y⁻¹, γ.1⁆⁻¹ * (y⁻¹ * γ.1 * y * (φ γ)⁻¹) := by
              simp only [commutatorElement_def]; group
            rw [hdecomp]
            exact mul_mem (inv_mem hcomm_mem) hrel_next
          have hφγ_mem : (φ γ)⁻¹ * γ.1 ∈ lcsIsolator N (k + 1) := by
            have hconj := (instNormalLcsIsolator (k + 1)).conj_mem _ hγφ_mem (φ γ)⁻¹
            simpa [mul_assoc] using hconj
          let π := QuotientGroup.mk' ((lcsIsolator N (k + 1)).subgroupOf (lcsIsolator N k))
          let x : lcsSubfactor H k :=
            ⟨π ⟨γ.1, (map_lcsIsolator_subtype_le H k ⟨γ, hγ_Hk, rfl⟩).2⟩,
              Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ⟨γ, hγ_Hk, rfl⟩)⟩
          have hx_ne : x ≠ 1 := fun hx1 ↦ by
            have hx1' : π ⟨γ.1, (map_lcsIsolator_subtype_le H k ⟨γ, hγ_Hk, rfl⟩).2⟩ = 1 :=
              congrArg Subtype.val hx1
            have hmem : γ.1 ∈ lcsIsolator N (k + 1) := by
              have hk_ker : (⟨γ.1, (map_lcsIsolator_subtype_le H k ⟨γ, hγ_Hk, rfl⟩).2⟩ :
                  ↥(lcsIsolator N k)) ∈ π.ker := MonoidHom.mem_ker.mpr hx1'
              rw [QuotientGroup.ker_mk'] at hk_ker
              exact Subgroup.mem_subgroupOf.mp hk_ker
            exact hγ_not_next ((lcsIsolator_subgroup_eq_subgroupOf H (k + 1)).symm ▸ hmem)
          have hx_fix : lcsInducedHom φ k x = x := by
            rw [lcsInducedHom_mk φ k γ hγ_Hk]
            exact QuotientGroup.eq.mpr hφγ_mem
          exact hno_eig k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_mem).1,
            by have := (Finset.mem_Icc.mp hk_mem).2; omega⟩)
            ((hasEigenvalueOne_iff _).mpr ⟨x, hx_ne, hx_fix⟩)
        have hmul := Group.reidemeisterNumber_eq_mul_of_le_center_of_trivial_stab φ hφc
          (lcsIsolator_le_center_of_nilpotencyClass_le hc) hstab
        let Q := lcsTopQuotient N (c + 2)
        have : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
        have hQ_cl : Group.nilpotencyClass Q ≤ c + 1 := nilpotencyClass_lcsTopQuotient_le (c + 1)
        let φbar := lcsQuotientHom φ (c + 2)
        have hIH := ih φbar hQ_cl
        have hprod_eq :
            ∏ i ∈ Finset.Icc 1 (c + 1), Group.reidemeisterNumber (lcsInducedHom φbar i) =
              ∏ i ∈ Finset.Icc 1 (c + 1), Group.reidemeisterNumber (lcsInducedHom φ i) :=
          Finset.prod_congr rfl fun i hi ↦
            reidemeisterNumber_lcsInducedHom_lcsQuotientHom φ hc (by
              have := (Finset.mem_Icc.mp hi).2; omega)
        have hIcc : Finset.Icc 1 (c + 1 + 1) = insert (c + 1 + 1) (Finset.Icc 1 (c + 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [← reidemeisterNumber_lcsInducedHom_top_eq_ker φ hc,
          ← reidemeisterNumber_lcsQuotientHom_eq φ (c + 2), hIH, hprod_eq] at hmul
        rw [hmul, hIcc, Finset.prod_insert (by simp), mul_comm]

end Thm413

/-! ### 4. Subgroup Index Tower Formula and Theorem 4.14 -/

section IndexTowerAndThm414

private lemma index_eq_quotient_mul_inf {G : Type*} [Group G] (S K : Subgroup G) [K.Normal] :
    S.index = (S.map (QuotientGroup.mk' K)).index * (S.subgroupOf K).index := by
  let π := QuotientGroup.mk' K
  have h1 : (S.map π).index = (S ⊔ K).index := by
    rw [← Subgroup.index_comap_of_surjective (S.map π) (QuotientGroup.mk'_surjective K),
      Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have h2 : (S.subgroupOf (S ⊔ K)).index = (S.subgroupOf K).index := by
    have hcard : Nat.card (↥(S ⊔ K) ⧸ S.subgroupOf (S ⊔ K)) =
        Nat.card (↥K ⧸ S.subgroupOf K) := by
      let φ : ↥K → ↥(S ⊔ K) ⧸ S.subgroupOf (S ⊔ K) :=
        fun k ↦ QuotientGroup.mk ⟨k.1, Subgroup.mem_sup_right k.2⟩
      have hsurj : Function.Surjective φ := fun q ↦ by
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
        have hq : π x ∈ S.map π := by
          have hx' : π x ∈ (S ⊔ K).map π := Subgroup.mem_map_of_mem π hx
          rwa [Subgroup.map_sup,
            show K.map π = ⊥ by rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'],
            sup_bot_eq] at hx'
        obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.mp hq
        have hk_inv : s⁻¹ * x ∈ K := QuotientGroup.eq.mp hsx
        have hk : s * (s⁻¹ * x) * s⁻¹ ∈ K := (inferInstance : K.Normal).conj_mem _ hk_inv s
        have hk_eq : s * (s⁻¹ * x) * s⁻¹ = x * s⁻¹ := by group
        rw [hk_eq] at hk
        refine ⟨⟨x * s⁻¹, hk⟩, ?_⟩
        change QuotientGroup.mk (s := S.subgroupOf (S ⊔ K)) ⟨x * s⁻¹, _⟩ =
          QuotientGroup.mk ⟨x, hx⟩
        rw [QuotientGroup.eq]
        change (x * s⁻¹)⁻¹ * x ∈ S
        have hxs : (x * s⁻¹)⁻¹ * x = s := by group
        rwa [hxs]
      have hrel : ∀ k₁ k₂ : ↥K, φ k₁ = φ k₂ ↔
          (QuotientGroup.mk k₁ : ↥K ⧸ S.subgroupOf K) = QuotientGroup.mk k₂ := fun k₁ k₂ ↦ by
        change QuotientGroup.mk (s := S.subgroupOf (S ⊔ K)) _ = _ ↔ _
        rw [QuotientGroup.eq, QuotientGroup.eq]
        rfl
      let f : ↥K ⧸ S.subgroupOf K → ↥(S ⊔ K) ⧸ S.subgroupOf (S ⊔ K) :=
        Quotient.lift φ fun k₁ k₂ h ↦ (hrel k₁ k₂).mpr (Quotient.sound h)
      have hbij : Function.Bijective f :=
        ⟨fun q₁ q₂ h ↦ QuotientGroup.induction_on q₁ (fun k₁ ↦ QuotientGroup.induction_on q₂
            (fun k₂ h ↦ (hrel k₁ k₂).mp h)) h,
          fun q ↦ let ⟨k, hk⟩ := hsurj q; ⟨QuotientGroup.mk k, hk⟩⟩
      exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, hcard]
  rw [h1, ← h2, mul_comm]
  exact (Subgroup.relIndex_mul_index (le_sup_left : S ≤ S ⊔ K)).symm

/-- **Subgroup index tower formula** (`arXiv:2304.04438v1`, eq. `\eqref{nogTB}`, p. 14):
$[N : H] = \prod_{i=1}^c [N_i / N_{i+1} : H_i N_{i+1} / N_{i+1}]$. -/
theorem index_eq_prod_lcsSubfactor_index {N : Type*} [Group N] [Group.IsNilpotent N]
    [IsMulTorsionFree N] (H : Subgroup N) [H.FiniteIndex] {c : ℕ}
    (hc : Group.nilpotencyClass N ≤ c) :
    H.index = ∏ i ∈ Finset.Icc 1 c, (lcsSubfactor H i).index := by
  have hstep : ∀ k : ℕ, k ≤ c →
      H.index = (∏ i ∈ Finset.Icc 1 k, (lcsSubfactor H i).index) *
        (H.subgroupOf (lcsIsolator N (k + 1))).index := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, one_mul, zero_add]
      let e : ↥(lcsIsolator N 1) ≃* N :=
        (MulEquiv.subgroupCongr lcsIsolator_one).trans Subgroup.topEquiv
      have hmap : (H.subgroupOf (lcsIsolator N 1)).map e.toMonoidHom = H := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨⟨x, by rw [lcsIsolator_one]; trivial⟩, hx, rfl⟩⟩
        have hyval : (y : N) = x := hyx
        rwa [← hyval]
      conv_lhs => rw [← hmap]
      exact Subgroup.index_map_equiv _ e
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk),
        show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), mul_comm ((lcsSubfactor H (k + 1)).index), mul_assoc]
      congr 1
      have hsplit := index_eq_quotient_mul_inf
        (H.subgroupOf (lcsIsolator N (k + 1)))
        ((lcsIsolator N (k + 2)).subgroupOf (lcsIsolator N (k + 1)))
      rw [← lcsSubfactor_eq_map_subgroupOf H (k + 1)] at hsplit
      rw [hsplit]; congr 1
      let e : ↥((lcsIsolator N (k + 2)).subgroupOf (lcsIsolator N (k + 1))) ≃*
          ↥(lcsIsolator N (k + 2)) :=
        Subgroup.subgroupOfEquivOfLe (antitone_lcsIsolator (by omega))
      have hmap : ((H.subgroupOf (lcsIsolator N (k + 1))).subgroupOf
            ((lcsIsolator N (k + 2)).subgroupOf (lcsIsolator N (k + 1)))).map e.toMonoidHom =
          H.subgroupOf (lcsIsolator N (k + 2)) := by
        ext ⟨x, hx⟩
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
        refine ⟨fun ⟨⟨⟨y, _⟩, hy⟩, hyH, hyeq⟩ ↦ ?_, fun hxH ↦
          ⟨⟨⟨x, antitone_lcsIsolator (by omega) hx⟩, hx⟩, hxH, rfl⟩⟩
        have : y = x := congrArg Subtype.val hyeq
        rwa [← this]
      conv_rhs => rw [← hmap]
      exact (Subgroup.index_map_equiv _ e).symm
  have hfinal := hstep c le_rfl
  have hbot : lcsIsolator N (c + 1) = ⊥ := lcsIsolator_eq_bot_of_nilpotencyClass_le hc
  have : Subsingleton ↥(lcsIsolator N (c + 1)) :=
    (MulEquiv.subgroupCongr hbot).toEquiv.subsingleton
  have : Unique (↥(lcsIsolator N (c + 1)) ⧸ H.subgroupOf (lcsIsolator N (c + 1))) :=
    { default := 1
      uniq := fun q ↦ Quotient.inductionOn q fun x ↦
        congrArg QuotientGroup.mk (Subsingleton.elim x 1) }
  have hlast : (H.subgroupOf (lcsIsolator N (c + 1))).index = 1 := by
    rw [Subgroup.index_eq_card, Nat.card_unique]
  rwa [hlast, mul_one] at hfinal

/-- **Theorem 4.14, product-of-determinants form** (`arXiv:2304.04438v1`, `\label{R(f)}`, p. 14):
for any family of factor isomorphisms `e_i : lcsFactor N i ≃* Multiplicative (Fin (k i) → ℤ)` and
associated rational matrices `M_i` (`1 ≤ i ≤ c`),
$R(\phi) = [N : H] \cdot |\prod_{i=1}^c \det(I_{k_i} - M_i)|_\infty$. -/
theorem reidemeisterNumber_eq_index_mul_ennrealAbsInf_det {N : Type*} [Group N] [Group.FG N]
    [Group.IsNilpotent N] [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex] (φ : H →* N)
    {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) (k : Fin c → ℕ)
    (e : ∀ s : Fin c, lcsFactor N (s.val + 1) ≃* Multiplicative (Fin (k s) → ℤ))
    (M : ∀ s : Fin c, Matrix (Fin (k s)) (Fin (k s)) ℚ)
    (hM : ∀ (s : Fin c) (x : lcsSubfactor H (s.val + 1)),
      (fun j ↦ ((e s (lcsInducedHom φ (s.val + 1) x)).toAdd j : ℚ)) =
        M s *ᵥ (fun j ↦ ((e s x.1).toAdd j : ℚ))) :
    (Group.reidemeisterNumber φ).toENNReal =
      (H.index : ℝ≥0∞) *
        Group.ennrealAbsInf (∏ s : Fin c, Matrix.det (1 - (M s).map (algebraMap ℚ ℝ))) := by
  have hprod_R := reidemeisterNumber_eq_prod_lcsInducedHom c φ hc
  have hidx := index_eq_prod_lcsSubfactor_index H hc
  have hIcc_fin : ∀ f : ℕ → ℝ≥0∞,
      ∏ i ∈ Finset.Icc 1 c, f i = ∏ s : Fin c, f (s.val + 1) := fun f ↦
    Finset.prod_bij (fun (i : ℕ) (hi : i ∈ Finset.Icc 1 c) ↦
        (⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩ : Fin c))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hi₁; have h2 := Finset.mem_Icc.mp hi₂
        have hv := congrArg Fin.val h; dsimp at hv; omega)
      (fun s _ ↦ ⟨s.val + 1, Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩, by ext; simp⟩)
      (fun i hi ↦ by
        have h1 := Finset.mem_Icc.mp hi; dsimp only; congr 1; omega)
  have hIcc_nat : ∀ f : ℕ → ℕ,
      ∏ i ∈ Finset.Icc 1 c, f i = ∏ s : Fin c, f (s.val + 1) := fun f ↦
    Finset.prod_bij (fun (i : ℕ) (hi : i ∈ Finset.Icc 1 c) ↦
        (⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩ : Fin c))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hi₁; have h2 := Finset.mem_Icc.mp hi₂
        have hv := congrArg Fin.val h; dsimp at hv; omega)
      (fun s _ ↦ ⟨s.val + 1, Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩, by ext; simp⟩)
      (fun i hi ↦ by
        have h1 := Finset.mem_Icc.mp hi; dsimp only; congr 1; omega)
  have htoENN : ∀ s : Finset ℕ,
      (∏ i ∈ s, Group.reidemeisterNumber (lcsInducedHom φ i)).toENNReal =
        ∏ i ∈ s, (Group.reidemeisterNumber (lcsInducedHom φ i)).toENNReal := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => exact ENat.toENNReal_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENat.toENNReal_mul, ih]
  rw [hprod_R, htoENN, hIcc_fin, hidx, hIcc_nat, Nat.cast_prod,
    Group.ennrealAbsInf_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  obtain ⟨M', ⟨_, hAb⟩, huniq⟩ := existsUnique_lcsMatrix_and_reidemeisterNumber φ (e s)
  have hMs : M s = M' := by
    let : CommGroup (lcsFactor N (s.val + 1)) :=
      { (inferInstance : Group (lcsFactor N (s.val + 1))) with
        mul_comm := fun a b ↦ (e s).injective (by rw [map_mul, map_mul, mul_comm]) }
    let eAdd : Additive (lcsFactor N (s.val + 1)) ≃+ (Fin (k s) → ℤ) :=
      { toFun := fun x ↦ (e s (Additive.toMul x)).toAdd
        invFun := fun v ↦ Additive.ofMul ((e s).symm (Multiplicative.ofAdd v))
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
        map_add' := fun x y ↦ by change (e s (x.toMul * y.toMul)).toAdd = _; rw [map_mul]; rfl }
    let L : AddSubgroup (Additive (lcsFactor N (s.val + 1))) :=
      Subgroup.toAddSubgroup (lcsSubfactor H (s.val + 1))
    have : L.FiniteIndex :=
      ⟨(Subgroup.FiniteIndex.index_ne_zero : (lcsSubfactor H (s.val + 1)).index ≠ 0)⟩
    let ψ : L →+ Additive (lcsFactor N (s.val + 1)) :=
      { toFun := fun x ↦ Additive.ofMul (lcsInducedHom φ (s.val + 1) ⟨x.1.toMul, x.2⟩)
        map_zero' := by
          change Additive.ofMul (lcsInducedHom φ (s.val + 1) 1) = Additive.ofMul 1; rw [map_one]
        map_add' := fun x y ↦
          (lcsInducedHom φ (s.val + 1)).map_mul ⟨x.1.toMul, x.2⟩ ⟨y.1.toMul, y.2⟩ }
    have hR_eq : Group.reidemeisterNumber (lcsInducedHom φ (s.val + 1)) =
        AddGroup.reidemeisterNumber ψ :=
      Group.reidemeisterNumber_congr_multiplicative
        (MulEquiv.refl _) (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hAbM := (Group.reidemeisterNumber_addSubgroupHom_eq eAdd L ψ (M s) (hM s)).1
    rw [← hR_eq] at hAbM
    exact huniq (M s) ⟨hM s, hAbM⟩
  rw [hMs]; exact hAb

/-- Determinant of `1 - Matrix.blockDiagonal' M` equals `∏ s : Fin c, (1 - M s).det`. -/
theorem det_one_sub_blockDiagonal' {c : ℕ} (k : Fin c → ℕ)
    (M : ∀ s : Fin c, Matrix (Fin (k s)) (Fin (k s)) ℝ) :
    Matrix.det (1 - Matrix.blockDiagonal' M) = ∏ s : Fin c, Matrix.det (1 - M s) := by
  have hsub : (1 : Matrix (Σ s : Fin c, Fin (k s)) (Σ s : Fin c, Fin (k s)) ℝ) -
      Matrix.blockDiagonal' M = Matrix.blockDiagonal' (fun s ↦ 1 - M s) := by
    rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_sub]; rfl
  rw [hsub]
  have hbt : (Matrix.blockDiagonal' (fun s ↦ 1 - M s)).BlockTriangular Sigma.fst := by
    rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ hpq
    exact Matrix.blockDiagonal'_apply_ne (fun s ↦ 1 - M s) i₁ i₂ hpq.ne'
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  let e : {p : Σ t : Fin c, Fin (k t) // p.1 = s} ≃ Fin (k s) :=
    { toFun := fun p ↦ cast (congrArg Fin (congrArg k p.2)) p.1.2
      invFun := fun j ↦ ⟨⟨s, j⟩, rfl⟩
      left_inv := fun ⟨⟨t, j⟩, ht⟩ ↦ by subst ht; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1; ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def, e]

/-- **Theorem 4.14** (`arXiv:2304.04438v1`, `\label{R(f)}`, p. 14):
for the block-diagonal rational matrix $M = \mathrm{diag}(M_1, \dots, M_c)$ over
`Σ s : Fin c, Fin (k s)`, $R(\phi) = [N : H] \cdot |\det(I - M)|_\infty$. -/
theorem reidemeisterNumber_eq_index_mul_ennrealAbsInf_det_blockDiagonal {N : Type*} [Group N]
    [Group.FG N] [Group.IsNilpotent N] [IsMulTorsionFree N] {H : Subgroup N} [H.FiniteIndex]
    (φ : H →* N) {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) (k : Fin c → ℕ)
    (e : ∀ s : Fin c, lcsFactor N (s.val + 1) ≃* Multiplicative (Fin (k s) → ℤ))
    (M : ∀ s : Fin c, Matrix (Fin (k s)) (Fin (k s)) ℚ)
    (hM : ∀ (s : Fin c) (x : lcsSubfactor H (s.val + 1)),
      (fun j ↦ ((e s (lcsInducedHom φ (s.val + 1) x)).toAdd j : ℚ)) =
        M s *ᵥ (fun j ↦ ((e s x.1).toAdd j : ℚ))) :
    (Group.reidemeisterNumber φ).toENNReal =
      (H.index : ℝ≥0∞) *
        Group.ennrealAbsInf
          (Matrix.det (1 - (Matrix.blockDiagonal' M).map (algebraMap ℚ ℝ))) := by
  rw [Matrix.blockDiagonal'_map M (algebraMap ℚ ℝ) (map_zero _), det_one_sub_blockDiagonal']
  exact reidemeisterNumber_eq_index_mul_ennrealAbsInf_det φ hc k e M hM

end IndexTowerAndThm414

/-! ### 5. Non-Abelian `[Nontrivial]` Witness on `TauCeti.HeisenbergGroup ℤ` -/

section HeisenbergWitness

/-- Concrete non-abelian `[Nontrivial]` witness verifying Theorems 4.13 and 4.14 on the discrete
Heisenberg group `N = TauCeti.HeisenbergGroup ℤ` (nilpotency class `2`): for the index-`4`
subgroup `H = {(2x, y, 2z)}` and the homomorphism `φ(2x, y, 2z) = (-x, -y, z)` (with rational
factor matrices `M_1 = diag(-1/2, -1)` and `M_2 = diag(1/2)`), Theorem 4.14 yields
`R(φ) = 4 * |(3/2) * 2 * (1/2)| = 6`. -/
theorem heisenberg_reidemeisterNumber_product_witness :
    let N := TauCeti.HeisenbergGroup ℤ
    let H : Subgroup N :=
      { carrier := {g | 2 ∣ g.x ∧ 2 ∣ g.z}
        one_mem' := ⟨dvd_zero 2, dvd_zero 2⟩
        mul_mem' := fun {a b} ⟨hax, haz⟩ ⟨hbx, hbz⟩ ↦
          ⟨dvd_add hax hbx, dvd_add (dvd_add haz hbz) (dvd_mul_of_dvd_left hax b.y)⟩
        inv_mem' := fun {a} ⟨hax, haz⟩ ↦
          ⟨hax.neg_right, dvd_add haz.neg_right (dvd_mul_of_dvd_left hax a.y)⟩ }
    let φ : H →* N :=
      { toFun := fun g ↦ ⟨-(g.1.x / 2), -g.1.y, g.1.z / 2⟩
        map_one' := by ext <;> simp
        map_mul' := fun a b ↦ by
          obtain ⟨ax, hax⟩ := a.2.1; obtain ⟨az, haz⟩ := a.2.2
          obtain ⟨bx, hbx⟩ := b.2.1; obtain ⟨bz, hbz⟩ := b.2.2
          have h2 : (2 : ℤ) ≠ 0 := by decide
          ext
          · change -((a.1.x + b.1.x) / 2) = -(a.1.x / 2) + -(b.1.x / 2)
            rw [hax, hbx, show 2 * ax + 2 * bx = 2 * (ax + bx) by ring,
              Int.mul_ediv_cancel_left _ h2, Int.mul_ediv_cancel_left _ h2,
              Int.mul_ediv_cancel_left _ h2]; ring
          · change -(a.1.y + b.1.y) = -a.1.y + -b.1.y; ring
          · change (a.1.z + b.1.z + a.1.x * b.1.y) / 2 =
              a.1.z / 2 + b.1.z / 2 + -(a.1.x / 2) * -b.1.y
            rw [hax, haz, hbz,
              show 2 * az + 2 * bz + 2 * ax * b.1.y = 2 * (az + bz + ax * b.1.y) by ring,
              Int.mul_ediv_cancel_left _ h2, Int.mul_ediv_cancel_left _ h2,
              Int.mul_ediv_cancel_left _ h2, Int.mul_ediv_cancel_left _ h2]; ring }
    Nontrivial N ∧ ¬ IsMulCommutative N ∧ Group.reidemeisterNumber φ = 6 := by
  intro N H φ
  have hnt : Nontrivial N := ⟨⟨1, ⟨1, 0, 0⟩, fun h ↦ by
    have := congrArg TauCeti.HeisenbergGroup.x h; norm_num at this⟩⟩
  have hnoncomm : ¬ IsMulCommutative N := fun hc ↦ by
    have h1 := isMulCommutative_iff.mp hc ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    have hz := congrArg TauCeti.HeisenbergGroup.z h1
    rw [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_z] at hz
    norm_num at hz
  refine ⟨hnt, hnoncomm, ?_⟩
  have ha := TauCeti.HeisenbergGroup.isMalcevBasis_int
  have : Group.FG N := ha.fg
  have : Group.IsNilpotent N := ha.isNilpotent
  have : IsMulTorsionFree N := ha.isMulTorsionFree
  have hclass : Group.nilpotencyClass N ≤ 2 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
      TauCeti.HeisenbergGroup.lowerCentralSeries_two_eq_bot
  have hN2 : lcsIsolator N 2 = TauCeti.HeisenbergGroup.zAxis := by
    have hγ2 : Group.lowerCentralFiltration N 2 = TauCeti.HeisenbergGroup.zAxis := by
      rw [Group.lowerCentralFiltration_two]; exact TauCeti.HeisenbergGroup.commutator_eq_zAxis
    refine le_antisymm ?_ (hγ2 ▸ lowerCentralFiltration_le_lcsIsolator 2)
    intro g hg
    obtain ⟨m, hm, hgm⟩ := mem_lcsIsolator_iff.mp hg
    rw [hγ2, TauCeti.HeisenbergGroup.mem_zAxis_iff, TauCeti.HeisenbergGroup.pow_eq] at hgm
    exact TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr
      ⟨(mul_eq_zero.mp (by simpa [nsmul_eq_mul] using hgm.1)).resolve_left
          (Int.natCast_ne_zero.mpr hm.ne'),
        (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using hgm.2)).resolve_left
          (Int.natCast_ne_zero.mpr hm.ne')⟩
  have hN3 : lcsIsolator N 3 = ⊥ := lcsIsolator_eq_bot_of_nilpotencyClass_le hclass
  let qCoset : N → ZMod 2 × ZMod 2 := fun g ↦ ((g.x : ZMod 2), ((g.z - g.x * g.y : ℤ) : ZMod 2))
  have hq_iff : ∀ a b : N, QuotientGroup.leftRel H a b ↔ qCoset a = qCoset b := fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, Prod.ext_iff]
    change (2 ∣ (a⁻¹ * b).x ∧ 2 ∣ (a⁻¹ * b).z) ↔
      (a.x : ZMod 2) = (b.x : ZMod 2) ∧
        ((a.z - a.x * a.y : ℤ) : ZMod 2) = ((b.z - b.x * b.y : ℤ) : ZMod 2)
    rw [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_z,
      TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_z]
    have hzx : (b.z - b.x * b.y) - (a.z - a.x * a.y) =
        (-a.z + a.x * a.y + b.z + -a.x * b.y) - (-a.x + b.x) * b.y := by ring
    constructor
    · rintro ⟨hx, hz⟩
      refine ⟨?_, ?_⟩
      · have h0 : ((b.x - a.x : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
            (by obtain ⟨q, hq⟩ := hx; exact ⟨q, by omega⟩)
        rw [Int.cast_sub] at h0; exact (sub_eq_zero.mp h0).symm
      · have hdvd : 2 ∣ (b.z - b.x * b.y) - (a.z - a.x * a.y) :=
          hzx ▸ dvd_sub hz (dvd_mul_of_dvd_left hx b.y)
        have h0 : (((b.z - b.x * b.y) - (a.z - a.x * a.y) : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
        rw [Int.cast_sub] at h0; exact (sub_eq_zero.mp h0).symm
    · rintro ⟨hx, hz⟩
      have hx' : 2 ∣ (-a.x + b.x) := by
        have h0 : ((b.x - a.x : ℤ) : ZMod 2) = 0 := by
          rw [Int.cast_sub, hx]; exact sub_self _
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
        exact ⟨q, by omega⟩
      have hz0 : 2 ∣ (b.z - b.x * b.y) - (a.z - a.x * a.y) := by
        have h0 : (((b.z - b.x * b.y) - (a.z - a.x * a.y) : ℤ) : ZMod 2) = 0 := by
          rw [Int.cast_sub, hz]; exact sub_self _
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      obtain ⟨q₁, hq₁⟩ := hx'
      obtain ⟨q₂, hq₂⟩ := hz0
      refine ⟨⟨q₁, hq₁⟩, ⟨q₂ + q₁ * b.y, ?_⟩⟩
      calc -a.z + a.x * a.y + b.z + -a.x * b.y
          = ((b.z - b.x * b.y) - (a.z - a.x * a.y)) + (-a.x + b.x) * b.y := by ring
        _ = 2 * q₂ + (2 * q₁) * b.y := by rw [hq₂, hq₁]
        _ = 2 * (q₂ + q₁ * b.y) := by ring
  let eqH : N ⧸ H ≃ ZMod 2 × ZMod 2 := Equiv.ofBijective
    (Quotient.lift qCoset fun a b h ↦ (hq_iff a b).mp h)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | h a => ?_
      induction q₂ using Quotient.inductionOn with | h b => ?_
      exact Quotient.sound ((hq_iff a b).mpr h),
    fun ⟨u, v⟩ ↦ ⟨QuotientGroup.mk (⟨(u.val : ℤ), 0, (v.val : ℤ)⟩ : N), by
      ext <;> simp [qCoset]⟩⟩
  have hH_idx : H.index = 4 := by
    rw [Subgroup.index_eq_card, Nat.card_congr eqH, Nat.card_prod, Nat.card_zmod]
  have : H.FiniteIndex := ⟨by rw [hH_idx]; decide⟩
  let f0 : ↥(lcsIsolator N 1) →* Multiplicative (Fin 2 → ℤ) :=
    { toFun := fun a ↦ Multiplicative.ofAdd ![a.1.x, a.1.y]
      map_one' := Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (by
        have hx : (a.1 * b.1).x = a.1.x + b.1.x := TauCeti.HeisenbergGroup.mul_x a.1 b.1
        have hy : (a.1 * b.1).y = a.1.y + b.1.y := TauCeti.HeisenbergGroup.mul_y a.1 b.1
        ext i; fin_cases i
        · exact hx
        · exact hy) }
  have hf0_ker : f0.ker = (lcsIsolator N 2).subgroupOf (lcsIsolator N 1) := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hN2, TauCeti.HeisenbergGroup.mem_zAxis_iff]
    constructor
    · intro h
      have h' := Multiplicative.ofAdd.injective h
      exact ⟨by simpa [f0] using congrFun h' 0, by simpa [f0] using congrFun h' 1⟩
    · rintro ⟨hx, hy⟩
      apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [f0, hx, hy]
  have hf0_surj : Function.Surjective f0 := fun v ↦
    ⟨⟨⟨v.toAdd 0, v.toAdd 1, 0⟩, by rw [lcsIsolator_one]; trivial⟩,
      Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)⟩
  let e0 : lcsFactor N 1 ≃* Multiplicative (Fin 2 → ℤ) :=
    (QuotientGroup.quotientMulEquivOfEq hf0_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f0 hf0_surj)
  let f1 : ↥(lcsIsolator N 2) →* Multiplicative (Fin 1 → ℤ) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (fun _ ↦ a.1.z)
      map_one' := rfl
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (funext fun _ ↦ by
        have hax : a.1.x = 0 := (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (hN2 ▸ a.2)).1
        change (a.1 * b.1).z = a.1.z + b.1.z
        rw [TauCeti.HeisenbergGroup.mul_z, hax]; ring) }
  have hf1_ker : f1.ker = (lcsIsolator N 3).subgroupOf (lcsIsolator N 2) := by
    ext a
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hN3, Subgroup.mem_bot, f1,
      MonoidHom.coe_mk, OneHom.coe_mk]
    have ha2 : a.1.x = 0 ∧ a.1.y = 0 := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (hN2 ▸ a.2)
    constructor
    · intro h
      have hz : a.1.z = 0 := congrFun (Multiplicative.ofAdd.injective h) 0
      ext <;> simp [ha2.1, ha2.2, hz]
    · intro h; apply Multiplicative.toAdd.injective; ext _; simp [h]
  have hf1_surj : Function.Surjective f1 := fun v ↦
    ⟨⟨⟨0, 0, v.toAdd 0⟩, hN2.symm ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩,
      Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i; rfl)⟩
  let e1 : lcsFactor N 2 ≃* Multiplicative (Fin 1 → ℤ) :=
    (QuotientGroup.quotientMulEquivOfEq hf1_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f1 hf1_surj)
  let k : Fin 2 → ℕ := ![2, 1]
  let e : ∀ s : Fin 2, lcsFactor N (s.val + 1) ≃* Multiplicative (Fin (k s) → ℤ) :=
    fun s ↦ match s with
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => e1
  let M0 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![(-1 / 2 : ℚ), -1]
  let M1 : Matrix (Fin 1) (Fin 1) ℚ := Matrix.diagonal ![(1 / 2 : ℚ)]
  let M : ∀ s : Fin 2, Matrix (Fin (k s)) (Fin (k s)) ℚ := fun s ↦ match s with
    | ⟨0, _⟩ => M0
    | ⟨1, _⟩ => M1
  have he0_mk : ∀ a : ↥(lcsIsolator N 1),
      e0 (QuotientGroup.mk' ((lcsIsolator N 2).subgroupOf (lcsIsolator N 1)) a) = f0 a :=
    fun _ ↦ rfl
  have he1_mk : ∀ a : ↥(lcsIsolator N 2),
      e1 (QuotientGroup.mk' ((lcsIsolator N 3).subgroupOf (lcsIsolator N 2)) a) = f1 a :=
    fun _ ↦ rfl
  have hM : ∀ (s : Fin 2) (x : lcsSubfactor H (s.val + 1)),
      (fun j ↦ ((e s (lcsInducedHom φ (s.val + 1) x)).toAdd j : ℚ)) =
        M s *ᵥ (fun j ↦ ((e s x.1).toAdd j : ℚ)) := fun s x ↦ by
    fin_cases s
    · obtain ⟨γ, hγ, hγ_eq⟩ := exists_rep_mem_lcsSubfactor x
      have hx_eq : x =
          ⟨QuotientGroup.mk' ((lcsIsolator N 2).subgroupOf (lcsIsolator N 1))
              ⟨γ.1, (map_lcsIsolator_subtype_le H 1 ⟨γ, hγ, rfl⟩).2⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩)⟩ := Subtype.ext hγ_eq
      change (fun j ↦ ((e0 (lcsInducedHom φ 1 x)).toAdd j : ℚ)) =
        M0 *ᵥ (fun j ↦ ((e0 x.1).toAdd j : ℚ))
      rw [hx_eq, lcsInducedHom_mk φ 1 γ hγ, he0_mk]
      change (fun j ↦ ((f0 ⟨φ γ, _⟩).toAdd j : ℚ)) =
        M0 *ᵥ (fun j ↦ ((e0 (QuotientGroup.mk' _ ⟨γ.1, _⟩)).toAdd j : ℚ))
      rw [he0_mk]
      obtain ⟨hx2, _⟩ := γ.2
      obtain ⟨qx, hqx⟩ := hx2
      have hdiv : ((γ.1.x / 2 : ℤ) : ℚ) = (1 / 2 : ℚ) * (γ.1.x : ℚ) := by
        rw [hqx, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; push_cast; ring
      ext j; rw [Matrix.mulVec_diagonal]; fin_cases j
      · change ((-(γ.1.x / 2) : ℤ) : ℚ) = (-1 / 2 : ℚ) * (γ.1.x : ℚ)
        rw [Int.cast_neg, hdiv]; ring
      · change ((-γ.1.y : ℤ) : ℚ) = (-1 : ℚ) * (γ.1.y : ℚ)
        rw [Int.cast_neg]; ring
    · obtain ⟨γ, hγ, hγ_eq⟩ := exists_rep_mem_lcsSubfactor x
      have hx_eq : x =
          ⟨QuotientGroup.mk' ((lcsIsolator N 3).subgroupOf (lcsIsolator N 2))
              ⟨γ.1, (map_lcsIsolator_subtype_le H 2 ⟨γ, hγ, rfl⟩).2⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩)⟩ := Subtype.ext hγ_eq
      change (fun j ↦ ((e1 (lcsInducedHom φ 2 x)).toAdd j : ℚ)) =
        M1 *ᵥ (fun j ↦ ((e1 x.1).toAdd j : ℚ))
      rw [hx_eq, lcsInducedHom_mk φ 2 γ hγ, he1_mk]
      change (fun j ↦ ((f1 ⟨φ γ, _⟩).toAdd j : ℚ)) =
        M1 *ᵥ (fun j ↦ ((e1 (QuotientGroup.mk' _ ⟨γ.1, _⟩)).toAdd j : ℚ))
      rw [he1_mk]
      obtain ⟨_, hz2⟩ := γ.2
      obtain ⟨qz, hqz⟩ := hz2
      have hdiv : ((γ.1.z / 2 : ℤ) : ℚ) = (1 / 2 : ℚ) * (γ.1.z : ℚ) := by
        rw [hqz, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; push_cast; ring
      ext j; rw [Matrix.mulVec_diagonal]; fin_cases j
      change ((γ.1.z / 2 : ℤ) : ℚ) = (1 / 2 : ℚ) * (γ.1.z : ℚ)
      exact hdiv
  have hR := reidemeisterNumber_eq_index_mul_ennrealAbsInf_det φ hclass k e M hM
  have hdet : ∏ s : Fin 2, Matrix.det (1 - (M s).map (algebraMap ℚ ℝ)) = (3 / 2 : ℝ) := by
    let e0_fin : Fin (k 0) ≃ Fin 2 := Equiv.refl _
    let e1_fin : Fin (k 1) ≃ Fin 1 := Equiv.refl _
    have h0_eq : Matrix.reindex e0_fin e0_fin (1 - (M 0).map (algebraMap ℚ ℝ)) =
        Matrix.diagonal ![(3 / 2 : ℝ), 2] := by
      ext i j
      change (1 - M0.map (algebraMap ℚ ℝ)) i j = Matrix.diagonal ![(3 / 2 : ℝ), 2] i j
      fin_cases i <;> fin_cases j <;> norm_num [M0]
    have h0 : Matrix.det (1 - (M 0).map (algebraMap ℚ ℝ)) = (3 : ℝ) := by
      rw [← Matrix.det_reindex_self e0_fin, h0_eq, Matrix.det_diagonal, Fin.prod_univ_two]
      norm_num
    have h1_eq : Matrix.reindex e1_fin e1_fin (1 - (M 1).map (algebraMap ℚ ℝ)) =
        Matrix.diagonal ![(1 / 2 : ℝ)] := by
      ext i j
      change (1 - M1.map (algebraMap ℚ ℝ)) i j = Matrix.diagonal ![(1 / 2 : ℝ)] i j
      fin_cases i; fin_cases j; norm_num [M1]
    have h1 : Matrix.det (1 - (M 1).map (algebraMap ℚ ℝ)) = (1 / 2 : ℝ) := by
      rw [← Matrix.det_reindex_self e1_fin, h1_eq, Matrix.det_diagonal, Fin.prod_univ_one]; rfl
    rw [Fin.prod_univ_two, h0, h1]; norm_num
  rw [hH_idx, hdet] at hR
  have h6 : (Group.reidemeisterNumber φ).toENNReal = (6 : ℝ≥0∞) := by
    rw [hR, Group.ennrealAbsInf_of_ne_zero (by norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      show ((4 : ℕ) : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) by norm_cast,
      show (3 / 2 : ℝ) = ((3 / 2 : NNReal) : ℝ) by norm_num,
      ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul,
      show (4 : NNReal) * (3 / 2 : NNReal) = (6 : NNReal) by norm_num,
      ENNReal.coe_ofNat]
  exact ENat.toENNReal_inj.mp (by simpa using h6)

end HeisenbergWitness

end Papers.arxiv_2304_04438
