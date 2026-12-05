module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Periodicity, Quotient Reduction, and Coset Fiber Decomposition in `Z_5^n`

This module formalizes the foundational definitions, quotient reductions, and coset fiber
decomposition from Vsevolod F. Lev, *Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`):

1. **Periodicity and quotient reduction**: The period subgroup `AddAction.stabilizer G A`,
   `H`-periodicity (`IsSubgroupPeriodic`), characterization as inverse images under the canonical
   quotient map `QuotientAddGroup.mk' H`, and invariance of `Set.IsSumFree` and
   `Set.IsMaximalSumFree` under quotient pullbacks when `G ⧸ H` is nontrivial.
2. **Maximal proper subgroups and coset fibers in `Fin n → ZMod 5`**: Cardinality classification
   `natCard_addSubgroup_eq_five_pow`, characterization of maximal proper subgroups `IsCoatom H`
   (`Nat.card H = 5 ^ (n - 1)`, `H.index = 5`, `AddEquiv` to `Fin (n - 1) → ZMod 5`), coset
   fiber decomposition `cosetFiber A H e i`, cardinality partition, sum-free disjointness across
   coset fibers, and scaling action by `(ZMod 5)ˣ`.

## Main declarations

- `IsSubgroupPeriodic`, `isSubgroupPeriodic_iff_exists_preimage`,
  `isSumFree_preimage_quotient_iff`, `isMaximalSumFree_preimage_quotient_iff`,
  `stabilizer_preimage_quotient_eq`: `H`-periodicity and quotient reduction.
- `natCard_addSubgroup_eq_five_pow`, `isCoatom_iff_natCard_eq_five_pow`,
  `isCoatom_iff_index_eq_five`, `nonempty_addEquiv_fin_sub_one_of_isCoatom`,
  `exists_isCoatom_zmod_five`: structure of maximal proper subgroups of `Fin n → ZMod 5`.
- `cosetFiber`, `mem_cosetFiber_iff`, `cosetFiber_subset_subgroup`,
  `existsUnique_coset_decomp`, `sum_card_cosetFiber`, `card_cosetFiber_le`,
  `disjoint_add_cosetFiber_of_isSumFree`, `cosetFiber_smul_unit`: coset fiber decomposition of
  subsets of `Fin n → ZMod 5` relative to a maximal proper subgroup.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`):
- Section 1, lines 110–116: `IsSubgroupPeriodic`, `isSubgroupPeriodic_iff_exists_preimage`.
- Section 2, lines 202–364: coset fiber decomposition along maximal proper subgroups
  `H < Fin n → ZMod 5`.
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Periodicity and quotient reduction -/

section Periodicity

variable {G : Type*} [AddCommGroup G]

/-- A subset `A` of an additive commutative group `G` is *`H`-periodic* (`IsSubgroupPeriodic H A`)
if `H ≤ AddAction.stabilizer G A`, i.e., `A` is invariant under translation by every `h ∈ H`. -/
@[expose]
def IsSubgroupPeriodic (H : AddSubgroup G) (A : Set G) : Prop :=
  H ≤ AddAction.stabilizer G A

/-- Definitional unfolding of `IsSubgroupPeriodic`. -/
theorem isSubgroupPeriodic_def (H : AddSubgroup G) (A : Set G) :
    IsSubgroupPeriodic H A = (H ≤ AddAction.stabilizer G A) :=
  rfl

/-- Logical characterization of `IsSubgroupPeriodic`. -/
@[grind =]
theorem isSubgroupPeriodic_iff {H : AddSubgroup G} {A : Set G} :
    IsSubgroupPeriodic H A ↔ ∀ h ∈ H, h +ᵥ A = A :=
  ⟨fun hH _ hh ↦ AddAction.mem_stabilizer_iff.mp (hH hh),
    fun hper _ hh ↦ AddAction.mem_stabilizer_iff.mpr (hper _ hh)⟩

/-- A subset `A ⊆ G` is `H`-periodic if and only if `A` is the preimage of some subset
`𝒜 ⊆ G ⧸ H` under the canonical quotient homomorphism `QuotientAddGroup.mk' H`. -/
theorem isSubgroupPeriodic_iff_exists_preimage (H : AddSubgroup G) (A : Set G) :
    IsSubgroupPeriodic H A ↔ ∃ 𝒜 : Set (G ⧸ H), A = QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
  rw [isSubgroupPeriodic_iff]
  constructor
  · intro hper
    refine ⟨QuotientAddGroup.mk' H '' A, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨a, ha, hxa⟩
    have hdiff : x - a ∈ H := (QuotientAddGroup.eq_iff_sub_mem).mp hxa.symm
    have htrans := hper (x - a) hdiff
    have hx_mem : (x - a) +ᵥ a ∈ (x - a) +ᵥ A := Set.vadd_mem_vadd_set ha
    rw [htrans, vadd_eq_add, sub_add_cancel] at hx_mem
    exact hx_mem
  · rintro ⟨𝒜, rfl⟩ h hh
    have hq : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_preimage, vadd_eq_add, map_add, map_neg]
    rw [hq, neg_zero, zero_add]

/-- The inverse image `QuotientAddGroup.mk' H ⁻¹' 𝒜` is sum-free in `G` if and only if `𝒜` is
sum-free in `G ⧸ H`. -/
theorem isSumFree_preimage_quotient_iff (H : AddSubgroup G) (𝒜 : Set (G ⧸ H)) :
    Set.IsSumFree (QuotientAddGroup.mk' H ⁻¹' 𝒜) ↔ Set.IsSumFree 𝒜 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (QuotientAddGroup.mk' H)⟩
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective H y
  have hab : QuotientAddGroup.mk' H (a + b) ∈ 𝒜 := by simpa only [map_add] using hxy
  exact h hx hy hab

/-- For a proper subgroup `H < G` (so `Nontrivial (G ⧸ H)`), the inverse image
`QuotientAddGroup.mk' H ⁻¹' 𝒜` is maximal sum-free in `G` if and only if `𝒜` is maximal sum-free
in `G ⧸ H`. -/
theorem isMaximalSumFree_preimage_quotient_iff (H : AddSubgroup G) [Nontrivial (G ⧸ H)]
    (𝒜 : Set (G ⧸ H)) :
    Set.IsMaximalSumFree (QuotientAddGroup.mk' H ⁻¹' 𝒜) ↔ Set.IsMaximalSumFree 𝒜 := by
  simp only [Set.isMaximalSumFree_iff_maximal, Maximal, isSumFree_preimage_quotient_iff]
  refine and_congr_right fun h𝒜 ↦ ⟨fun hmax ℬ hℬ h𝒜ℬ q hq ↦ ?_, fun hmax B hB hpreB x hxB ↦ ?_⟩
  · have hpre_sub : QuotientAddGroup.mk' H ⁻¹' 𝒜 ⊆ QuotientAddGroup.mk' H ⁻¹' ℬ :=
      Set.preimage_mono h𝒜ℬ
    have hpre_eq : QuotientAddGroup.mk' H ⁻¹' ℬ ⊆ QuotientAddGroup.mk' H ⁻¹' 𝒜 :=
      hmax ((isSumFree_preimage_quotient_iff H ℬ).mpr hℬ) hpre_sub
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    exact hpre_eq hq
  · have h𝒜_max : Set.IsMaximalSumFree 𝒜 := Set.isMaximalSumFree_iff_maximal.mpr ⟨h𝒜, hmax⟩
    change QuotientAddGroup.mk' H x ∈ 𝒜
    by_contra hqx
    by_cases hq0 : QuotientAddGroup.mk' H x = 0
    · obtain ⟨q₀, hq₀⟩ := h𝒜_max.nonempty
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H q₀
      have haB : a ∈ B := hpreB hq₀
      have hxa_pre : x + a ∈ QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
        change QuotientAddGroup.mk' H (x + a) ∈ 𝒜
        rw [map_add, hq0, zero_add]
        exact hq₀
      exact hB hxB haB (hpreB hxa_pre)
    · have hmax_ins := (Set.isMaximalSumFree_iff_forall_insert.mp h𝒜_max).2
        (QuotientAddGroup.mk' H x) hqx
      rw [Set.not_isSumFree_iff] at hmax_ins
      obtain ⟨u, hu, v, hv, huv⟩ := hmax_ins
      have hlift : ∀ q ∈ insert (QuotientAddGroup.mk' H x) 𝒜,
          ∃ y ∈ B, QuotientAddGroup.mk' H y = q := by
        rintro q (rfl | hq𝒜)
        · exact ⟨x, hxB, rfl⟩
        · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H q
          exact ⟨y, hpreB hq𝒜, rfl⟩
      obtain ⟨a, haB, rfl⟩ := hlift u hu
      obtain ⟨b, hbB, rfl⟩ := hlift v hv
      rcases Set.mem_insert_iff.mp huv with hwq | hw𝒜
      · have hsubH : x - (a + b) ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change QuotientAddGroup.mk' H (x - (a + b)) = 0
          rw [map_sub, map_add, hwq, sub_self]
        rcases Set.mem_insert_iff.mp hu with huq | hu𝒜
        · rcases Set.mem_insert_iff.mp hv with hvq | hv𝒜
          · have h2q : QuotientAddGroup.mk' H x + QuotientAddGroup.mk' H x =
                QuotientAddGroup.mk' H x := by
              rw [huq, hvq] at hwq
              exact hwq
            exact hq0 (add_eq_left.mp h2q)
          · have hbv : b + (x - (a + b)) ∈ QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
              change QuotientAddGroup.mk' H (b + (x - (a + b))) ∈ 𝒜
              have h0 : QuotientAddGroup.mk' H (x - (a + b)) = 0 :=
                (QuotientAddGroup.eq_zero_iff (x - (a + b))).mpr hsubH
              rw [map_add, h0, add_zero]
              exact hv𝒜
            have hsum : a + (b + (x - (a + b))) = x := by abel
            have hx_in : a + (b + (x - (a + b))) ∈ B := by rw [hsum]; exact hxB
            exact hB haB (hpreB hbv) hx_in
        · have hau : a + (x - (a + b)) ∈ QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
            change QuotientAddGroup.mk' H (a + (x - (a + b))) ∈ 𝒜
            have h0 : QuotientAddGroup.mk' H (x - (a + b)) = 0 :=
              (QuotientAddGroup.eq_zero_iff (x - (a + b))).mpr hsubH
            rw [map_add, h0, add_zero]
            exact hu𝒜
          have hsum : (a + (x - (a + b))) + b = x := by abel
          have hx_in : (a + (x - (a + b))) + b ∈ B := by rw [hsum]; exact hxB
          exact hB (hpreB hau) hbB hx_in
      · have hab_pre : a + b ∈ QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
          change QuotientAddGroup.mk' H (a + b) ∈ 𝒜
          rw [map_add]
          exact hw𝒜
        exact hB haB hbB (hpreB hab_pre)

/-- For a subgroup `H ≤ G` and an additively aperiodic subset `𝒜 ⊆ G ⧸ H`, the period subgroup of
`QuotientAddGroup.mk' H ⁻¹' 𝒜` is equal to `H`. -/
theorem stabilizer_preimage_quotient_eq (H : AddSubgroup G) {𝒜 : Set (G ⧸ H)}
    (haper : Set.IsAddAperiodic 𝒜) :
    AddAction.stabilizer G (QuotientAddGroup.mk' H ⁻¹' 𝒜) = H := by
  apply le_antisymm
  · intro g hg
    rw [AddAction.mem_stabilizer_iff] at hg
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H g = 0
    refine haper.eq_zero_of_vadd_eq ?_
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    have hneg_stab : -g ∈ AddAction.stabilizer G (QuotientAddGroup.mk' H ⁻¹' 𝒜) :=
      (AddAction.stabilizer G (QuotientAddGroup.mk' H ⁻¹' 𝒜)).neg_mem
        (AddAction.mem_stabilizer_iff.mpr hg)
    have hmem : -g + x ∈ (-g +ᵥ (QuotientAddGroup.mk' H ⁻¹' 𝒜)) ↔
        -g + x ∈ QuotientAddGroup.mk' H ⁻¹' 𝒜 := by
      rw [AddAction.mem_stabilizer_iff.mp hneg_stab]
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
      add_neg_cancel_left, Set.mem_preimage] at hmem
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [← map_neg, ← map_add]
    exact hmem.symm
  · exact (isSubgroupPeriodic_iff_exists_preimage H _).mpr ⟨𝒜, rfl⟩

end Periodicity

/-! ### 2. Maximal proper subgroups and coset fibers in `Fin n → ZMod 5` -/

section MaximalSubgroups

/-- Every additive subgroup `H` of `Fin n → ZMod 5` has cardinality `5 ^ k` for some `k ≤ n`. -/
theorem natCard_addSubgroup_eq_five_pow {n : ℕ} (H : AddSubgroup (Fin n → ZMod 5)) :
    ∃ k ≤ n, Nat.card H = 5 ^ k := by
  have hdvd : Nat.card H ∣ Nat.card (⊤ : AddSubgroup (Fin n → ZMod 5)) :=
    AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
  have hV : Nat.card (Fin n → ZMod 5) = 5 ^ n := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have htop : Nat.card (⊤ : AddSubgroup (Fin n → ZMod 5)) = 5 ^ n :=
    (Nat.card_congr (Equiv.Set.univ _)).trans hV
  rw [htop] at hdvd
  obtain ⟨k, hkn, hcard⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvd
  exact ⟨k, hkn, hcard⟩

private lemma exists_sup_card_five_mul {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    (hH_top : H ≠ ⊤) :
    ∃ K : AddSubgroup (Fin n → ZMod 5), H < K ∧ Nat.card K = 5 * Nat.card H := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hex : ∃ x : Fin n → ZMod 5, x ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨x, hxH⟩ := hex
  let K : AddSubgroup (Fin n → ZMod 5) :=
    { carrier := {y | ∃ (i : ZMod 5) (h : Fin n → ZMod 5), h ∈ H ∧ y = i • x + h}
      zero_mem' := ⟨0, 0, H.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨i₁, h₁, hh₁, rfl⟩ ⟨i₂, h₂, hh₂, rfl⟩
        refine ⟨i₁ + i₂, h₁ + h₂, H.add_mem hh₁ hh₂, ?_⟩
        rw [add_smul]
        abel
      neg_mem' := by
        rintro _ ⟨i, h, hh, rfl⟩
        refine ⟨-i, -h, H.neg_mem hh, ?_⟩
        rw [neg_smul]
        abel }
  have hdecomp_uniq : ∀ (i₁ i₂ : ZMod 5) (h₁ h₂ : Fin n → ZMod 5),
      h₁ ∈ H → h₂ ∈ H → i₁ • x + h₁ = i₂ • x + h₂ → i₁ = i₂ ∧ h₁ = h₂ := by
    intro i₁ i₂ h₁ h₂ hh₁ hh₂ heq
    have hdiff : (i₁ - i₂) • x = h₂ - h₁ := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      calc i₁ • x + h₁ = i₂ • x + h₂ := heq
        _ = h₂ + i₂ • x := add_comm _ _
    have hdiff_H : (i₁ - i₂) • x ∈ H := hdiff ▸ H.sub_mem hh₂ hh₁
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hsub_ne : i₁ - i₂ ≠ 0 := sub_ne_zero.mpr hne
      let u : (ZMod 5)ˣ := Units.mk0 (i₁ - i₂) hsub_ne
      have hx_in : x ∈ H := by
        have h1 : (u⁻¹.1 * (i₁ - i₂)) • x = x := by
          have : u⁻¹.1 * u.1 = 1 := u.inv_mul
          change (u⁻¹.1 * u.1) • x = x
          rw [this, one_smul]
        rw [← h1, mul_smul]
        exact (AddSubgroup.toZModSubmodule 5 H).smul_mem u⁻¹.1 hdiff_H
      exact hxH hx_in
    subst hi_eq
    simp only [true_and]
    exact add_left_cancel heq
  have hHK : H < K := by
    refine lt_of_le_of_ne (fun h hh ↦ ⟨0, h, hh, by simp⟩) fun heq ↦ hxH ?_
    have hxK : x ∈ K := ⟨1, 0, H.zero_mem, by simp⟩
    rwa [← heq] at hxK
  let e : (ZMod 5 × H) ≃ K :=
    { toFun := fun ⟨i, h⟩ ↦ ⟨i • x + h.1, ⟨i, h.1, h.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨Classical.choose y.2,
          ⟨Classical.choose (Classical.choose_spec y.2),
            (Classical.choose_spec (Classical.choose_spec y.2)).1⟩⟩
      left_inv := fun ⟨i, ⟨h, hh⟩⟩ ↦ by
        have hspec := Classical.choose_spec
          (Classical.choose_spec (⟨i, h, hh, rfl⟩ : i • x + h ∈ K))
        obtain ⟨hi, hh'⟩ := hdecomp_uniq _ i _ h hspec.1 hh hspec.2.symm
        ext1
        · exact hi
        · exact Subtype.ext hh'
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext1
        exact (Classical.choose_spec (Classical.choose_spec hy)).2.symm }
  refine ⟨K, hHK, ?_⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

/-- A subgroup `H` of `Fin n → ZMod 5` (`1 ≤ n`) is a maximal proper subgroup (`IsCoatom H`) if
and only if `Nat.card H = 5 ^ (n - 1)`. -/
theorem isCoatom_iff_natCard_eq_five_pow {n : ℕ} (hn : 1 ≤ n)
    (H : AddSubgroup (Fin n → ZMod 5)) :
    IsCoatom H ↔ Nat.card H = 5 ^ (n - 1) := by
  have hV_card : Nat.card (Fin n → ZMod 5) = 5 ^ n := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨k, hkn, hcardH⟩ := natCard_addSubgroup_eq_five_pow H
  constructor
  · intro hH
    have hkne : k ≠ n := by
      intro heq
      subst heq
      apply hH.1
      let _ : Fintype H := Fintype.ofFinite H
      have hcard_eq : Fintype.card H = Fintype.card (Fin k → ZMod 5) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardH, hV_card]
      rw [eq_top_iff]
      intro x _
      have hsurj : Function.Surjective (Subtype.val : H → (Fin k → ZMod 5)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
      obtain ⟨y, rfl⟩ := hsurj x
      exact y.2
    by_contra hne_sub
    rw [hcardH] at hne_sub
    have hk_le2 : k ≤ n - 2 := by
      have : k ≠ n - 1 := fun h ↦ hne_sub (by rw [h])
      omega
    obtain ⟨K, hHK, hcardK⟩ := exists_sup_card_five_mul hH.1
    have hK_top : K = ⊤ := hH.2 K hHK
    have hK_card_top : Nat.card K = 5 ^ n := by
      rw [hK_top]
      exact (Nat.card_congr (Equiv.Set.univ _)).trans hV_card
    rw [hcardH, ← pow_succ'] at hcardK
    rw [hcardK] at hK_card_top
    have hk1_eq : k + 1 = n := Nat.pow_right_injective (by norm_num : 1 < 5) hK_card_top
    exact hne_sub (congrArg (5 ^ ·) (by omega))
  · intro hpow
    have hne_top : H ≠ ⊤ := by
      intro htop
      have hcard_top : Nat.card H = 5 ^ n := by
        rw [htop]
        exact (Nat.card_congr (Equiv.Set.univ _)).trans hV_card
      rw [hpow] at hcard_top
      have heq : n - 1 = n := Nat.pow_right_injective (by norm_num : 1 < 5) hcard_top
      omega
    refine ⟨hne_top, fun K hHK ↦ ?_⟩
    obtain ⟨m, hmn, hcardK⟩ := natCard_addSubgroup_eq_five_pow K
    have hcard_lt : Nat.card H < Nat.card K := by
      let _ : Fintype H := Fintype.ofFinite H
      let _ : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hHK)
    rw [hpow, hcardK] at hcard_lt
    have hlt_exp : n - 1 < m := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).mp hcard_lt
    have hmeq : m = n := by omega
    subst hmeq
    let _ : Fintype K := Fintype.ofFinite K
    have hcard_eq : Fintype.card K = Fintype.card (Fin m → ZMod 5) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardK, hV_card]
    rw [eq_top_iff]
    intro x _
    have hsurj : Function.Surjective (Subtype.val : K → (Fin m → ZMod 5)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    obtain ⟨y, rfl⟩ := hsurj x
    exact y.2

/-- A subgroup `H` of `Fin n → ZMod 5` (`1 ≤ n`) is a maximal proper subgroup (`IsCoatom H`) if
and only if `H.index = 5`. -/
theorem isCoatom_iff_index_eq_five {n : ℕ} (hn : 1 ≤ n)
    (H : AddSubgroup (Fin n → ZMod 5)) :
    IsCoatom H ↔ H.index = 5 := by
  rw [isCoatom_iff_natCard_eq_five_pow hn]
  have hlag : Nat.card H * H.index = Nat.card (Fin n → ZMod 5) := H.card_mul_index
  have hV : Nat.card (Fin n → ZMod 5) = 5 ^ n := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hpow : 5 ^ n = 5 ^ (n - 1) * 5 := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]
  rw [hV, hpow] at hlag
  have hpos : 0 < 5 ^ (n - 1) := Nat.pow_pos (by norm_num)
  constructor
  · intro hcard
    rw [hcard] at hlag
    exact Nat.mul_left_cancel hpos hlag
  · intro hidx
    rw [hidx] at hlag
    exact Nat.mul_right_cancel (by norm_num : 0 < 5) hlag

/-- Every maximal proper subgroup `H` of `Fin n → ZMod 5` (`1 ≤ n`) is additively isomorphic to
`Fin (n - 1) → ZMod 5`. -/
theorem nonempty_addEquiv_fin_sub_one_of_isCoatom {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H) :
    Nonempty (H ≃+ (Fin (n - 1) → ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : Submodule (ZMod 5) (Fin n → ZMod 5) := AddSubgroup.toZModSubmodule 5 H
  have hfinV : FiniteDimensional (ZMod 5) (Fin n → ZMod 5) := inferInstance
  have hfinW_fd : FiniteDimensional (ZMod 5) W := inferInstance
  let b := Module.finBasis (ZMod 5) W
  have hcardW : Nat.card W = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow hn H).mp hH
  have hcardW_basis : Nat.card W = 5 ^ Module.finrank (ZMod 5) W := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hfinW : Module.finrank (ZMod 5) W = n - 1 :=
    Nat.pow_right_injective (by norm_num : 1 < 5) (hcardW_basis.symm.trans hcardW)
  let e_fin : (Fin (Module.finrank (ZMod 5) W) → ZMod 5) ≃+ (Fin (n - 1) → ZMod 5) :=
    { toFun := fun f i ↦ f (i.cast hfinW.symm)
      invFun := fun g j ↦ g (j.cast hfinW)
      left_inv := fun f ↦ by funext j; simp
      right_inv := fun g ↦ by funext i; simp
      map_add' := fun _ _ ↦ rfl }
  exact ⟨b.equivFun.toAddEquiv.trans e_fin⟩

/-- For every `1 ≤ n`, `Fin n → ZMod 5` admits a maximal proper subgroup. -/
theorem exists_isCoatom_zmod_five {n : ℕ} (hn : 1 ≤ n) :
    ∃ H : AddSubgroup (Fin n → ZMod 5), IsCoatom H := by
  let i₀ : Fin n := ⟨0, hn⟩
  let H : AddSubgroup (Fin n → ZMod 5) :=
    { carrier := {x | x i₀ = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_zero] at ha ⊢
        exact ha }
  refine ⟨H, (isCoatom_iff_natCard_eq_five_pow hn H).mpr ?_⟩
  let rest := {j : Fin n // j ≠ i₀}
  let e : H ≃ (rest → ZMod 5) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦ ⟨fun j ↦ if hj : j = i₀ then 0 else y ⟨j, hj⟩, by simp [H]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj; simpa [H] using hx.symm
        · simp [hj]
      right_inv := fun y ↦ by
        funext ⟨j, hj⟩
        simp [hj] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_fin]
  have h1 : Fintype.card {j : Fin n // j = i₀} = 1 := Fintype.card_unique
  rw [h1]

end MaximalSubgroups

/-! ### 3. Coset fiber decomposition along a maximal proper subgroup -/

section CosetFibers

/-- The `i`-th coset fiber `(A - i • e) ∩ H` of a finite subset `A ⊆ Fin n → ZMod 5` along a
subgroup `H` with coset step `e`. -/
noncomputable def cosetFiber {n : ℕ} (A : Finset (Fin n → ZMod 5))
    (H : AddSubgroup (Fin n → ZMod 5)) (e : Fin n → ZMod 5) (i : ZMod 5) :
    Finset (Fin n → ZMod 5) := by
  classical
  exact (A.image fun x ↦ x - i • e).filter fun h ↦ h ∈ H

/-- Membership characterization for `cosetFiber`. -/
@[simp, grind =]
theorem mem_cosetFiber_iff {n : ℕ} {A : Finset (Fin n → ZMod 5)}
    {H : AddSubgroup (Fin n → ZMod 5)} {e : Fin n → ZMod 5} {i : ZMod 5}
    {h : Fin n → ZMod 5} :
    h ∈ cosetFiber A H e i ↔ h ∈ H ∧ i • e + h ∈ A := by
  classical
  simp only [cosetFiber, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, hhH⟩
    refine ⟨hhH, ?_⟩
    have heq : i • e + (x - i • e) = x := add_sub_cancel _ _
    rwa [heq]
  · rintro ⟨hhH, hmem⟩
    exact ⟨⟨i • e + h, hmem, add_sub_cancel_left _ _⟩, hhH⟩

/-- Every element of `cosetFiber A H e i` belongs to `H`. -/
theorem cosetFiber_subset_subgroup {n : ℕ} (A : Finset (Fin n → ZMod 5))
    (H : AddSubgroup (Fin n → ZMod 5)) (e : Fin n → ZMod 5) (i : ZMod 5) :
    (cosetFiber A H e i : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)) :=
  fun _ hh ↦ (mem_cosetFiber_iff.mp hh).1

/-- If `H` is a maximal proper subgroup of `Fin n → ZMod 5` (`1 ≤ n`) and `e ∉ H`, then every
element `x : Fin n → ZMod 5` decomposes uniquely as `x = i • e + h` with `i : ZMod 5` and `h ∈ H`.
-/
theorem existsUnique_coset_decomp {n : ℕ} (hn : 1 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H) {e : Fin n → ZMod 5} (he : e ∉ H)
    (x : Fin n → ZMod 5) :
    ∃! p : ZMod 5 × (Fin n → ZMod 5), p.2 ∈ H ∧ p.1 • e + p.2 = x := by
  classical
  let _ : Fintype ((Fin n → ZMod 5) ⧸ H) := Fintype.ofFinite _
  have hidx : H.index = 5 := (isCoatom_iff_index_eq_five hn H).mp hH
  have hcardQ : Nat.card ((Fin n → ZMod 5) ⧸ H) = 5 := by
    rw [← AddSubgroup.index_eq_card]
    exact hidx
  have hcardF : Fintype.card ((Fin n → ZMod 5) ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardQ
  let q₀ : (Fin n → ZMod 5) ⧸ H := QuotientAddGroup.mk' H e
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ he ((QuotientAddGroup.eq_zero_iff e).mp h0)
  have hord5 : addOrderOf q₀ = 5 := by
    have hdvd : addOrderOf q₀ ∣ Nat.card ((Fin n → ZMod 5) ⧸ H) := addOrderOf_dvd_natCard q₀
    rw [hcardQ] at hdvd
    have hne1 : addOrderOf q₀ ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero q₀
      rw [h1, one_nsmul] at h0
      exact hq₀ h0
    have hp5 : Nat.Prime 5 := by decide
    exact (Nat.Prime.eq_one_or_self_of_dvd hp5 _ hdvd).resolve_left hne1
  have hnsmul_cast : ∀ (m : ℕ) (v : Fin n → ZMod 5), m • v = (m : ZMod 5) • v := by
    intro m v
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]
  have hmk_smul : ∀ (i : ZMod 5) (v : Fin n → ZMod 5),
      QuotientAddGroup.mk' H (i • v) = i.val • QuotientAddGroup.mk' H v := by
    intro i v
    have hi : i.val • v = i • v := by
      rw [hnsmul_cast, ZMod.natCast_zmod_val]
    rw [← hi, map_nsmul]
  have hgen : ∀ q : (Fin n → ZMod 5) ⧸ H, ∃ i : ZMod 5, i.val • q₀ = q := by
    have hinj : Function.Injective (fun i : ZMod 5 ↦ i.val • q₀) := by
      intro i j hij
      have h_eq : (i.val : ℤ) • q₀ = (j.val : ℤ) • q₀ := by
        simpa only [natCast_zsmul] using hij
      have hsub : ((i.val : ℤ) - (j.val : ℤ)) • q₀ = 0 := by
        rw [sub_zsmul, h_eq, add_neg_cancel]
      have hdvd : (addOrderOf q₀ : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ) :=
        addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
      rw [hord5] at hdvd
      have hi_lt : (i.val : ℤ) < 5 := Int.ofNat_lt.mpr i.val_lt
      have hj_lt : (j.val : ℤ) < 5 := Int.ofNat_lt.mpr j.val_lt
      exact ZMod.val_injective 5 (by omega)
    have hcard_eq : Fintype.card (ZMod 5) = Fintype.card ((Fin n → ZMod 5) ⧸ H) := by
      rw [ZMod.card, hcardF]
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩).2
  obtain ⟨i, hi⟩ := hgen (QuotientAddGroup.mk' H x)
  have hx_sub : x - i • e ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H (x - i • e) = 0
    rw [map_sub, hmk_smul]
    change QuotientAddGroup.mk' H x - i.val • q₀ = 0
    rw [hi, sub_self]
  refine ⟨(i, x - i • e), ⟨hx_sub, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨j, h⟩ ⟨hhH, rfl⟩
  have hmk' : j.val • q₀ = i.val • q₀ := by
    have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
    simpa only [map_add, hmk_smul, h0, add_zero] using hi.symm
  have h_eq : (j.val : ℤ) • q₀ = (i.val : ℤ) • q₀ := by
    simpa only [natCast_zsmul] using hmk'
  have hsub : ((j.val : ℤ) - (i.val : ℤ)) • q₀ = 0 := by
    rw [sub_zsmul, h_eq, add_neg_cancel]
  have hdvd : (addOrderOf q₀ : ℤ) ∣ (j.val : ℤ) - (i.val : ℤ) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
  rw [hord5] at hdvd
  have hj_lt : (j.val : ℤ) < 5 := Int.ofNat_lt.mpr j.val_lt
  have hi_lt : (i.val : ℤ) < 5 := Int.ofNat_lt.mpr i.val_lt
  have hjeq : j = i := ZMod.val_injective 5 (by omega)
  subst hjeq
  simp

/-- The sizes of the five coset fibers partition `#A`. -/
theorem sum_card_cosetFiber {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 5))
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H) {e : Fin n → ZMod 5} (he : e ∉ H) :
    ∑ i : ZMod 5, #(cosetFiber A H e i) = #A := by
  classical
  have hpart : A = Finset.univ.biUnion
      (fun i : ZMod 5 ↦ (cosetFiber A H e i).image (fun h ↦ i • e + h)) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_cosetFiber_iff]
    constructor
    · intro hxA
      obtain ⟨⟨i, h⟩, ⟨hhH, rfl⟩, -⟩ := existsUnique_coset_decomp hn hH he x
      exact ⟨i, h, ⟨hhH, hxA⟩, rfl⟩
    · rintro ⟨i, h, ⟨_, hxA⟩, rfl⟩
      exact hxA
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5))
      (fun i : ZMod 5 ↦ (cosetFiber A H e i).image (fun h ↦ i • e + h)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hxi hxj
    obtain ⟨h₁, hh₁, rfl⟩ := mem_image.mp hxi
    obtain ⟨h₂, hh₂, heq⟩ := mem_image.mp hxj
    have hu := (existsUnique_coset_decomp hn hH he (i • e + h₁)).unique
      ⟨(mem_cosetFiber_iff.mp hh₁).1, show (i, h₁).1 • e + (i, h₁).2 = i • e + h₁ from rfl⟩
      ⟨(mem_cosetFiber_iff.mp hh₂).1, show (j, h₂).1 • e + (j, h₂).2 = i • e + h₁ from heq⟩
    exact hij (congrArg Prod.fst hu)
  conv_rhs => rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_image_of_injective _ (add_right_injective (i • e))]

/-- Every coset fiber of `A` along `H` has cardinality at most `Nat.card H = 5 ^ (n - 1)`. -/
theorem card_cosetFiber_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 5))
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H) (e : Fin n → ZMod 5) (i : ZMod 5) :
    #(cosetFiber A H e i) ≤ 5 ^ (n - 1) := by
  classical
  let Hfin : Finset (Fin n → ZMod 5) := Finset.univ.filter (fun x ↦ x ∈ H)
  have hsub : cosetFiber A H e i ⊆ Hfin := fun h hh ↦
    mem_filter.mpr ⟨mem_univ _, (mem_cosetFiber_iff.mp hh).1⟩
  have hcard_Hfin : #Hfin = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(cosetFiber A H e i) ≤ #Hfin := card_le_card hsub
    _ = Nat.card H := hcard_Hfin
    _ = 5 ^ (n - 1) := (isCoatom_iff_natCard_eq_five_pow hn H).mp hH

/-- If `A` is sum-free in `Fin n → ZMod 5`, then for any `i, j : ZMod 5`, the sumset
`cosetFiber A H e i + cosetFiber A H e j` is disjoint from `cosetFiber A H e (i + j)`. -/
theorem disjoint_add_cosetFiber_of_isSumFree {n : ℕ} {A : Finset (Fin n → ZMod 5)}
    (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (H : AddSubgroup (Fin n → ZMod 5)) (e : Fin n → ZMod 5) (i j : ZMod 5) :
    Disjoint (cosetFiber A H e i + cosetFiber A H e j) (cosetFiber A H e (i + j)) := by
  rw [Finset.disjoint_left]
  intro z hz_sum hz_ij
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_add.mp hz_sum
  have ha₁ : i • e + h₁ ∈ A := (mem_cosetFiber_iff.mp hh₁).2
  have ha₂ : j • e + h₂ ∈ A := (mem_cosetFiber_iff.mp hh₂).2
  have ha₁₂ : (i + j) • e + (h₁ + h₂) ∈ A := (mem_cosetFiber_iff.mp hz_ij).2
  have hsum : (i • e + h₁) + (j • e + h₂) = (i + j) • e + (h₁ + h₂) := by
    rw [add_smul]
    abel
  exact hA ha₁ ha₂ (hsum ▸ ha₁₂)

/-- Scaling the coset step `e` by a unit `c : (ZMod 5)ˣ` permutes the coset fibers by
`cosetFiber A H (c.1 • e) i = cosetFiber A H e (c.1 * i)`. -/
theorem cosetFiber_smul_unit {n : ℕ} (A : Finset (Fin n → ZMod 5))
    (H : AddSubgroup (Fin n → ZMod 5)) (e : Fin n → ZMod 5) (c : (ZMod 5)ˣ) (i : ZMod 5) :
    cosetFiber A H (c.1 • e) i = cosetFiber A H e (c.1 * i) := by
  ext h
  simp only [mem_cosetFiber_iff, mul_smul, smul_comm i c.1 e]

end CosetFibers

end Papers.arxiv_2301_06750
