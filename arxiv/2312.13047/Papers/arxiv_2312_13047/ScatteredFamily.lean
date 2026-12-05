module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.SetTheory.Ordinal.Compactification
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Continuum-Many Non-Homeomorphic Countable Scattered Metric Subspaces of $\omega^{\omega}$

This module constructs an explicit continuum-sized family of countable, scattered, metrizable
subspaces `distinctScatteredSpace S` (`S : Set ℕ`) inside
`Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})` that are pairwise non-homeomorphic,
proved completely under standard Lean axioms:

- `card_omega0_opow_omega0_le_aleph0`, `isScatteredSpace_ordinal`,
  `metrizableSpace_Iio_of_card_le_aleph0`: countability of $\omega^\omega$, scatteredness of every
  ordinal space, and metrizability of every countable ordinal initial segment `Set.Iio α`.
- `nonLocallyCompactLocus`, `nonLocallyCompactCBRanks`,
  `nonLocallyCompactCBRanks_eq_of_homeomorph`: homeomorphism-invariant set of natural
  Cantor–Bendixson isolation ranks of points lacking a compact neighborhood.
- `distinctScatteredSpace`: for each `S : Set ℕ`, the union over `n ∈ S` of clopen ordinal blocks
  in `(ω ^ (n + 2), ω ^ (n + 2) * 2]` with the cofinal sequence
  `ω ^ (n + 2) + ω ^ (n + 1) * (k + 1)` deleted, isolating a unique non-locally-compact point of
  Cantor–Bendixson rank `n + 1` in block `n`.
- `nonLocallyCompactCBRanks_distinctScatteredSpace`,
  `eq_of_nonempty_homeomorph_distinctScatteredSpace`,
  `exists_continuum_countable_scattered_nonHomeomorphic`: exact recovery of `S` from the topology
  of `distinctScatteredSpace S` and existence of continuum many pairwise non-homeomorphic
  countable scattered metric subspaces of
  `Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})`.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 4, proof of Theorem 17 (lines 497--505): explicit realization of continuum many
  pairwise non-homeomorphic countable scattered metric spaces already embedded as subsets of the
  countable ordinal $\omega^\omega$ (combining the Mazurkiewicz–Sierpiński and Knaster–Urbanik /
  Telgársky ingredients under standard Lean axioms).
-/

public section

open Cardinal CantorBendixson Filter Function Order Ordinal Set TopologicalSpace Topology
open scoped CantorBendixson

namespace Papers.arxiv_2312_13047

universe u

/-! ### Ordinal scatteredness, countability of $\omega^\omega$, and metrizability of segments -/

/-- The cardinality of $\omega^\omega$ is at most $\aleph_0$. -/
theorem card_omega0_opow_omega0_le_aleph0 :
    (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}).card ≤ Cardinal.aleph0 := by
  rw [Ordinal.card_omega0_opow Ordinal.omega0_ne_zero, Ordinal.card_omega0, max_self]

/-- Every ordinal space `Ordinal.{u}` with the order topology is scattered. -/
theorem isScatteredSpace_ordinal : TopologicalSpace.IsScatteredSpace Ordinal.{u} := by
  rw [TopologicalSpace.isScatteredSpace_iff]
  intro s hs
  refine ⟨sInf s, csInf_mem hs, Set.Iic (sInf s), Ordinal.isOpen_Iic_ordinal (sInf s), ?_⟩
  ext y
  simp only [mem_inter_iff, mem_Iic, mem_singleton_iff]
  exact ⟨fun ⟨hy, hys⟩ ↦ le_antisymm hy (csInf_le (OrderBot.bddBelow s) hys),
    fun hy ↦ hy.symm ▸ ⟨le_rfl, csInf_mem hs⟩⟩

private theorem countable_Iio_of_card_le_aleph0 {α : Ordinal.{u}}
    (hα : α.card ≤ Cardinal.aleph0) : Countable ↥(Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff, Ordinal.cardinalMk_Iio,
    ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le]
  exact hα

/-- Compact-complement helper: for any open set `V` in `Ordinal.{u}` containing `x`, either
`Set.Iic x ⊆ V` or there exists `b < x` with `Set.Ioc b x ⊆ V`. -/
private theorem subset_Iic_or_exists_Ioc_subset_of_isOpen {x : Ordinal.{u}} {V : Set Ordinal.{u}}
    (hV : IsOpen V) (hx : x ∈ V) :
    Set.Iic x ⊆ V ∨ ∃ b < x, Set.Ioc b x ⊆ V := by
  classical
  let C : Set Ordinal.{u} := Set.Iic x ∩ Vᶜ
  by_cases hC : C.Nonempty
  · have hC_comp : IsCompact C :=
      (Ordinal.isCompact_Iic_ordinal x).inter_right hV.isClosed_compl
    have hb_mem : sSup C ∈ C := hC_comp.sSup_mem hC
    have hb_lt : sSup C < x := lt_of_le_of_ne hb_mem.1 (fun hEq ↦ hb_mem.2 (hEq ▸ hx))
    refine Or.inr ⟨sSup C, hb_lt, fun y hy ↦ ?_⟩
    by_contra hyV
    have hyC : y ∈ C := ⟨hy.2, hyV⟩
    exact hy.1.not_ge (le_csSup hC_comp.bddAbove hyC)
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    refine Or.inl fun y hy ↦ ?_
    by_contra hyV
    have hyC : y ∈ C := ⟨hy, hyV⟩
    rw [hC] at hyC
    exact hyC

/-- Every countable initial segment `Set.Iio α` of `Ordinal.{u}` is second countable. -/
private theorem secondCountableTopology_Iio_of_card_le_aleph0 {α : Ordinal.{u}}
    (hα : α.card ≤ Cardinal.aleph0) : SecondCountableTopology ↥(Set.Iio α) := by
  let X := ↥(Set.Iio α)
  have hCount : Countable X := countable_Iio_of_card_le_aleph0 hα
  let B : Set (Set X) :=
    Set.range (Set.Iic : X → Set X) ∪ Set.range (fun p : X × X ↦ Set.Ioc p.1 p.2)
  have hB_count : B.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hB_basis : IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (⟨b, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · exact Ordinal.isOpen_Iic_Iio b
      · change IsOpen (Set.Ioi a ∩ Set.Iic b)
        exact isOpen_Ioi.inter (Ordinal.isOpen_Iic_Iio b)
    · intro x U hxU hU
      rw [isOpen_induced_iff] at hU
      rcases hU with ⟨V, hV, rfl⟩
      rcases subset_Iic_or_exists_Ioc_subset_of_isOpen hV hxU with hIic | ⟨b₀, hb₀x, hIoc⟩
      · refine ⟨Set.Iic x, Or.inl ⟨x, rfl⟩, self_mem_Iic, fun y hy ↦ hIic hy⟩
      · let b : X := ⟨b₀, hb₀x.trans x.2⟩
        refine ⟨Set.Ioc b x, Or.inr ⟨(b, x), rfl⟩, ⟨hb₀x, le_rfl⟩, fun y hy ↦ hIoc hy⟩
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

/-- Every countable ordinal initial segment `Set.Iio α` is metrizable in the subspace topology. -/
theorem metrizableSpace_Iio_of_card_le_aleph0 {α : Ordinal.{u}}
    (hα : α.card ≤ Cardinal.aleph0) : TopologicalSpace.MetrizableSpace ↥(Set.Iio α) := by
  have : SecondCountableTopology ↥(Set.Iio α) :=
    secondCountableTopology_Iio_of_card_le_aleph0 hα
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable ↥(Set.Iio α)

/-! ### Topological invariant: Cantor–Bendixson ranks of non-locally-compact points -/

/-- The locus of points in a topological space `Z` having no compact neighborhood. -/
def nonLocallyCompactLocus (Z : Type*) [TopologicalSpace Z] : Set Z :=
  {z : Z | ¬ ∃ K : Set Z, K ∈ 𝓝 z ∧ IsCompact K}

/-- Definitional unfolding of `nonLocallyCompactLocus`. -/
theorem nonLocallyCompactLocus_def (Z : Type*) [TopologicalSpace Z] :
    nonLocallyCompactLocus Z = {z : Z | ¬ ∃ K : Set Z, K ∈ 𝓝 z ∧ IsCompact K} := by
  rfl

/-- Membership characterization for `nonLocallyCompactLocus`. -/
@[simp, grind =]
theorem mem_nonLocallyCompactLocus_iff {Z : Type*} [TopologicalSpace Z] {z : Z} :
    z ∈ nonLocallyCompactLocus Z ↔ ¬ ∃ K : Set Z, K ∈ 𝓝 z ∧ IsCompact K := by
  rfl

/-- Set of natural indices `n` for which some point lacking a compact neighborhood in `Z` lies in
`(Set.univ : Set Z)ᵈ[n + 1] \ (Set.univ : Set Z)ᵈ[n + 2]`. -/
def nonLocallyCompactCBRanks (Z : Type*) [TopologicalSpace Z] : Set ℕ :=
  {n : ℕ | ∃ z ∈ nonLocallyCompactLocus Z,
    z ∈ (Set.univ : Set Z)ᵈ[((n + 1 : ℕ) : Ordinal)] ∧
      z ∉ (Set.univ : Set Z)ᵈ[((n + 2 : ℕ) : Ordinal)]}

/-- Definitional unfolding of `nonLocallyCompactCBRanks`. -/
theorem nonLocallyCompactCBRanks_def (Z : Type*) [TopologicalSpace Z] :
    nonLocallyCompactCBRanks Z =
      {n : ℕ | ∃ z ∈ nonLocallyCompactLocus Z,
        z ∈ (Set.univ : Set Z)ᵈ[((n + 1 : ℕ) : Ordinal)] ∧
          z ∉ (Set.univ : Set Z)ᵈ[((n + 2 : ℕ) : Ordinal)]} := by
  rfl

/-- Membership characterization for `nonLocallyCompactCBRanks`. -/
@[simp, grind =]
theorem mem_nonLocallyCompactCBRanks_iff {Z : Type*} [TopologicalSpace Z] {n : ℕ} :
    n ∈ nonLocallyCompactCBRanks Z ↔
      ∃ z ∈ nonLocallyCompactLocus Z,
        z ∈ (Set.univ : Set Z)ᵈ[((n + 1 : ℕ) : Ordinal)] ∧
          z ∉ (Set.univ : Set Z)ᵈ[((n + 2 : ℕ) : Ordinal)] := by
  rfl

private theorem mem_nonLocallyCompactLocus_homeomorph_iff {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (f : Z₁ ≃ₜ Z₂) (z : Z₁) :
    f z ∈ nonLocallyCompactLocus Z₂ ↔ z ∈ nonLocallyCompactLocus Z₁ := by
  simp only [mem_nonLocallyCompactLocus_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨K, hK_nhds, hK_comp⟩
    refine ⟨f ⁻¹' K, f.continuous.continuousAt hK_nhds, ?_⟩
    have hpre : f ⁻¹' K = f.symm '' K := by
      ext x
      exact ⟨fun hx ↦ ⟨f x, hx, f.symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
    rw [hpre]
    exact hK_comp.image f.symm.continuous
  · rintro ⟨K, hK_nhds, hK_comp⟩
    exact ⟨f '' K, f.isOpenEmbedding.image_mem_nhds.mpr hK_nhds, hK_comp.image f.continuous⟩

private theorem image_relDerivedSet_homeomorph {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (f : Z₁ ≃ₜ Z₂) (A : Set Z₁) :
    f '' relDerivedSet A = relDerivedSet (f '' A) := by
  have hder : f '' derivedSet A = derivedSet (f '' A) := by
    refine Subset.antisymm (f.continuous.image_derivedSet f.injective) ?_
    intro y hy
    have hpre : f.symm y ∈ derivedSet A := by
      have himg : f.symm '' (f '' A) = A := by ext x; simp
      rw [← himg]
      exact f.symm.continuous.image_derivedSet f.symm.injective ⟨y, hy, rfl⟩
    exact ⟨f.symm y, hpre, f.apply_symm_apply y⟩
  rw [relDerivedSet_apply, relDerivedSet_apply, Set.image_inter f.injective, hder]

private theorem image_iteratedDerivedSet_nat_homeomorph {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (f : Z₁ ≃ₜ Z₂) :
    ∀ j : ℕ, f '' ((Set.univ : Set Z₁)ᵈ[(j : Ordinal)]) = (Set.univ : Set Z₂)ᵈ[(j : Ordinal)]
  | 0 => by simp [f.surjective.range_eq]
  | j + 1 => by
      push_cast
      rw [_root_.iteratedDerivedSet_succ, _root_.iteratedDerivedSet_succ,
        image_relDerivedSet_homeomorph, image_iteratedDerivedSet_nat_homeomorph f j]

private theorem mem_iteratedDerivedSet_nat_homeomorph_iff {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (f : Z₁ ≃ₜ Z₂) (z : Z₁) (j : ℕ) :
    f z ∈ (Set.univ : Set Z₂)ᵈ[(j : Ordinal)] ↔ z ∈ (Set.univ : Set Z₁)ᵈ[(j : Ordinal)] := by
  rw [← image_iteratedDerivedSet_nat_homeomorph f j, f.injective.mem_set_image]

/-- Homeomorphic spaces have identical sets of non-locally-compact Cantor–Bendixson isolation
ranks. -/
theorem nonLocallyCompactCBRanks_eq_of_homeomorph {Z₁ Z₂ : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (f : Z₁ ≃ₜ Z₂) :
    nonLocallyCompactCBRanks Z₁ = nonLocallyCompactCBRanks Z₂ := by
  ext n
  simp only [mem_nonLocallyCompactCBRanks_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_nlc, hz1, hz2⟩
    exact ⟨f z, (mem_nonLocallyCompactLocus_homeomorph_iff f z).mpr hz_nlc,
      (mem_iteratedDerivedSet_nat_homeomorph_iff f z (n + 1)).mpr hz1,
      mt (mem_iteratedDerivedSet_nat_homeomorph_iff f z (n + 2)).mp hz2⟩
  · rintro ⟨w, hw_nlc, hw1, hw2⟩
    refine ⟨f.symm w, (mem_nonLocallyCompactLocus_homeomorph_iff f.symm w).mpr hw_nlc,
      (mem_iteratedDerivedSet_nat_homeomorph_iff f.symm w (n + 1)).mpr hw1,
      mt (mem_iteratedDerivedSet_nat_homeomorph_iff f.symm w (n + 2)).mp hw2⟩

/-! ### Clopen localization of `nonLocallyCompactLocus` and `iteratedDerivedSet` -/

private theorem mem_nonLocallyCompactLocus_clopen_subtype_iff {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hU : IsClopen U) (u : ↥U) :
    (u : Z) ∈ nonLocallyCompactLocus Z ↔ u ∈ nonLocallyCompactLocus ↥U := by
  simp only [mem_nonLocallyCompactLocus_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨K, hK_nhds, hK_comp⟩
    refine ⟨Subtype.val ⁻¹' K, continuous_subtype_val.continuousAt hK_nhds, ?_⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact hK_comp.inter_left hU.isClosed
  · rintro ⟨K, hK_nhds, hK_comp⟩
    exact ⟨Subtype.val '' K, hU.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hK_nhds,
      hK_comp.image continuous_subtype_val⟩

private theorem preimage_relDerivedSet_of_isOpen {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hU : IsOpen U) (A : Set Z) :
    (Subtype.val : ↥U → Z) ⁻¹' relDerivedSet A =
      relDerivedSet ((Subtype.val : ↥U → Z) ⁻¹' A) := by
  ext u
  simp only [mem_preimage, relDerivedSet_apply, mem_inter_iff, mem_derivedSet, accPt_iff_nhds]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · intro h W hW
    have hW' : Subtype.val '' W ∈ 𝓝 (u : Z) :=
      hU.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hW
    rcases h (Subtype.val '' W) hW' with ⟨z, ⟨⟨y, hyW, rfl⟩, hyA⟩, hy_ne⟩
    exact ⟨y, ⟨hyW, hyA⟩, fun hEq ↦ hy_ne (congrArg Subtype.val hEq)⟩
  · intro h W hW
    rcases h (Subtype.val ⁻¹' W) (continuous_subtype_val.continuousAt hW) with
      ⟨y, ⟨hyW, hyA⟩, hy_ne⟩
    exact ⟨(y : Z), ⟨hyW, hyA⟩, Subtype.coe_ne_coe.mpr hy_ne⟩

private theorem preimage_iteratedDerivedSet_nat_of_isOpen {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hU : IsOpen U) :
    ∀ j : ℕ,
      (Subtype.val : ↥U → Z) ⁻¹' ((Set.univ : Set Z)ᵈ[(j : Ordinal)]) =
        (Set.univ : Set ↥U)ᵈ[(j : Ordinal)]
  | 0 => by simp
  | j + 1 => by
      push_cast
      rw [_root_.iteratedDerivedSet_succ, _root_.iteratedDerivedSet_succ,
        preimage_relDerivedSet_of_isOpen hU, preimage_iteratedDerivedSet_nat_of_isOpen hU j]

private theorem mem_iteratedDerivedSet_nat_of_isOpen_iff {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hU : IsOpen U) (u : ↥U) (j : ℕ) :
    (u : Z) ∈ (Set.univ : Set Z)ᵈ[(j : Ordinal)] ↔
      u ∈ (Set.univ : Set ↥U)ᵈ[(j : Ordinal)] := by
  rw [← preimage_iteratedDerivedSet_nat_of_isOpen hU j]
  rfl

/-! ### General Cantor–Bendixson upper bound on ordinal subspaces -/

private theorem val_dvd_of_mem_iteratedDerivedSet_nat (s : Set Ordinal.{0}) :
    ∀ (j : ℕ) (x : ↥s),
      x ∈ (Set.univ : Set ↥s)ᵈ[(j : Ordinal)] →
        (Ordinal.omega0 ^ (j : Ordinal.{0})) ∣ (x : Ordinal.{0})
  | 0, _, _ => by simp
  | j + 1, x, hx => by
      rw [Nat.cast_add, Nat.cast_one, _root_.iteratedDerivedSet_succ, relDerivedSet_apply] at hx
      have hacc : AccPt x (𝓟 ((Set.univ : Set ↥s)ᵈ[(j : Ordinal)])) :=
        mem_derivedSet.mp hx.1
      let ξ : Ordinal.{0} := x.1
      let pj : Ordinal.{0} := Ordinal.omega0 ^ (j : Ordinal.{0})
      let pj1 : Ordinal.{0} := Ordinal.omega0 ^ ((j + 1 : ℕ) : Ordinal.{0})
      have hpj_pos : 0 < pj := Ordinal.opow_pos _ Ordinal.omega0_pos
      have hpj_ne : pj ≠ 0 := hpj_pos.ne'
      have hpj1_eq : pj1 = pj * Ordinal.omega0 := by
        simp [pj1, pj, pow_succ]
      have hpj1_ne : pj1 ≠ 0 := (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'
      rw [Ordinal.dvd_iff_mod_eq_zero]
      by_contra hr_ne
      let q : Ordinal.{0} := ξ / pj1
      let r : Ordinal.{0} := ξ % pj1
      have hξ_eq : pj1 * q + r = ξ := Ordinal.div_add_mod ξ pj1
      have hr_lt : r < pj * Ordinal.omega0 := hpj1_eq ▸ Ordinal.mod_lt ξ hpj1_ne
      let m : Ordinal.{0} := r / pj
      let r' : Ordinal.{0} := r % pj
      have hr_eq : pj * m + r' = r := Ordinal.div_add_mod r pj
      have hr'_lt : r' < pj := Ordinal.mod_lt r hpj_ne
      have hm_lt : m < Ordinal.omega0 := (Ordinal.lt_mul_iff_div_lt hpj_ne).mp hr_lt
      have hexists_β : ∃ (c t : Ordinal.{0}), 0 < t ∧ t ≤ pj ∧ ξ = pj * c + t := by
        by_cases hr'_zero : r' = 0
        · have hm_ne : m ≠ 0 := by
            intro hm0
            apply hr_ne
            change r = 0
            rw [← hr_eq, hm0, hr'_zero, mul_zero, add_zero]
          rcases Ordinal.lt_omega0.mp hm_lt with ⟨mNat, hmNat⟩
          cases mNat with
          | zero => exact absurd (by simpa using hmNat) hm_ne
          | succ k =>
              refine ⟨Ordinal.omega0 * q + (k : Ordinal.{0}), pj, hpj_pos, le_rfl, ?_⟩
              calc
                ξ = pj1 * q + r := hξ_eq.symm
                _ = (pj * Ordinal.omega0) * q + (pj * ((k + 1 : ℕ) : Ordinal.{0}) + 0) := by
                  rw [hpj1_eq, ← hr_eq, hmNat, hr'_zero]
                _ = pj * (Ordinal.omega0 * q + (k : Ordinal.{0})) + pj := by
                  rw [Nat.cast_add, Nat.cast_one, mul_add_one, add_zero, mul_assoc, mul_add,
                    add_assoc]
        · refine ⟨Ordinal.omega0 * q + m, r', pos_iff_ne_zero.mpr hr'_zero, hr'_lt.le, ?_⟩
          calc
            ξ = pj1 * q + (pj * m + r') := by rw [← hξ_eq, hr_eq]
            _ = pj * (Ordinal.omega0 * q + m) + r' := by
              rw [hpj1_eq, mul_assoc, mul_add, add_assoc]
      rcases hexists_β with ⟨c, t, ht_pos, ht_le, hξ_ct⟩
      let β : Ordinal.{0} := pj * c
      have hβ_lt : β < ξ := by
        rw [hξ_ct]
        exact lt_add_of_pos_right β ht_pos
      have hU_open : IsOpen (Set.Ioi β ∩ Set.Iic ξ) :=
        isOpen_Ioi.inter (Ordinal.isOpen_Iic_ordinal ξ)
      have hx_mem : x ∈ Subtype.val ⁻¹' (Set.Ioi β ∩ Set.Iic ξ) := ⟨hβ_lt, self_mem_Iic⟩
      have hnhds : Subtype.val ⁻¹' (Set.Ioi β ∩ Set.Iic ξ) ∈ 𝓝 x :=
        (hU_open.preimage continuous_subtype_val).mem_nhds hx_mem
      rcases (accPt_iff_nhds.mp hacc) _ hnhds with ⟨y, ⟨⟨hy_gt, hy_le⟩, hy_der⟩, hy_ne⟩
      have hy_lt : (y : Ordinal.{0}) < ξ :=
        lt_of_le_of_ne hy_le (fun hEq ↦ hy_ne (Subtype.ext hEq))
      have hy_dvd : pj ∣ (y : Ordinal.{0}) :=
        val_dvd_of_mem_iteratedDerivedSet_nat s j y hy_der
      let u : Ordinal.{0} := (y : Ordinal.{0}) - β
      have hy_eq : β + u = (y : Ordinal.{0}) := Ordinal.add_sub_cancel_of_le hy_gt.le
      have hu_pos : 0 < u := by
        rw [pos_iff_ne_zero, Ordinal.sub_ne_zero_iff_lt]
        exact hy_gt
      have hu_lt : u < pj := by
        have hlt_t : u < t := by
          rw [← add_lt_add_iff_left β, hy_eq, ← hξ_ct]
          exact hy_lt
        exact hlt_t.trans_le ht_le
      have hu_dvd : pj ∣ u :=
        (Ordinal.dvd_add_iff (dvd_mul_right pj c)).mp (hy_eq.symm ▸ hy_dvd)
      exact hu_lt.not_ge (Ordinal.le_of_dvd hu_pos.ne' hu_dvd)

/-! ### Deleted-sequence ordinal blocks inside $\omega^\omega$ -/

private noncomputable def blockBase (n : ℕ) : Ordinal.{0} :=
  Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0})

private noncomputable def blockStep (n : ℕ) : Ordinal.{0} :=
  Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0})

private noncomputable def blockTop (n : ℕ) : Ordinal.{0} :=
  blockBase n + blockBase n

private noncomputable def blockInterval (n : ℕ) : Set Ordinal.{0} :=
  Set.Ioc (blockBase n) (blockTop n)

private noncomputable def deletedPt (n k : ℕ) : Ordinal.{0} :=
  blockBase n + blockStep n * ((k + 1 : ℕ) : Ordinal.{0})

private noncomputable def blockSet (n : ℕ) : Set Ordinal.{0} :=
  blockInterval n \ Set.range (deletedPt n)

private theorem blockStep_pos (n : ℕ) : 0 < blockStep n :=
  Ordinal.opow_pos _ Ordinal.omega0_pos

private theorem blockBase_pos (n : ℕ) : 0 < blockBase n :=
  Ordinal.opow_pos _ Ordinal.omega0_pos

private theorem blockBase_eq_blockStep_mul_omega0 (n : ℕ) :
    blockBase n = blockStep n * Ordinal.omega0 := by
  have h : ((n + 2 : ℕ) : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) + 1 := by norm_cast
  rw [blockBase, blockStep, h, Ordinal.opow_add_one]

private theorem blockStep_dvd_blockBase (n : ℕ) : blockStep n ∣ blockBase n :=
  ⟨Ordinal.omega0, blockBase_eq_blockStep_mul_omega0 n⟩

private theorem blockStep_mul_nat_lt_blockBase (n m : ℕ) :
    blockStep n * (m : Ordinal.{0}) < blockBase n := by
  have hlt : ((n + 1 : ℕ) : Ordinal.{0}) < ((n + 2 : ℕ) : Ordinal.{0}) :=
    Nat.cast_lt.mpr (by omega)
  exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 m) hlt

private theorem deletedPt_lt_blockTop (n k : ℕ) : deletedPt n k < blockTop n :=
  (add_lt_add_iff_left (blockBase n)).mpr (blockStep_mul_nat_lt_blockBase n (k + 1))

private theorem blockTop_lt_next (n : ℕ) :
    blockTop n < Ordinal.omega0 ^ ((n + 3 : ℕ) : Ordinal.{0}) := by
  have htwo : blockTop n = blockBase n * ((2 : ℕ) : Ordinal.{0}) := by
    change blockBase n + blockBase n = blockBase n * ((1 + 1 : ℕ) : Ordinal.{0})
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [htwo]
  have hlt : ((n + 2 : ℕ) : Ordinal.{0}) < ((n + 3 : ℕ) : Ordinal.{0}) :=
    Nat.cast_lt.mpr (by omega)
  exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 2) hlt

private theorem blockTop_lt_omega0_opow_omega0 (n : ℕ) :
    blockTop n < (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}) := by
  refine (blockTop_lt_next n).trans ?_
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
    (Ordinal.natCast_lt_omega0 (n + 3))

private theorem blockInterval_subset_Iio (n : ℕ) :
    blockInterval n ⊆ Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}) :=
  fun _ hx ↦ hx.2.trans_lt (blockTop_lt_omega0_opow_omega0 n)

private theorem blockSet_subset_Iio (n : ℕ) :
    blockSet n ⊆ Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}) :=
  fun _ hx ↦ blockInterval_subset_Iio n hx.1

private theorem isClopen_Iic_ordinal (b : Ordinal.{0}) : IsClopen (Set.Iic b) :=
  ⟨isClosed_Iic, Ordinal.isOpen_Iic_ordinal b⟩

private theorem isClopen_blockInterval (n : ℕ) : IsClopen (blockInterval n) := by
  have hEq : blockInterval n = Set.Iic (blockTop n) ∩ (Set.Iic (blockBase n))ᶜ := by
    ext x
    simp [blockInterval, mem_Ioc, and_comm]
  rw [hEq]
  exact (isClopen_Iic_ordinal _).inter (isClopen_Iic_ordinal _).compl

private theorem disjoint_blockInterval {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (blockInterval m) (blockInterval n) := by
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (by omega)).symm
  refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
  have hle : ((m + 3 : ℕ) : Ordinal.{0}) ≤ ((n + 2 : ℕ) : Ordinal.{0}) :=
    Nat.cast_le.mpr (by omega)
  have hpow : Ordinal.omega0 ^ ((m + 3 : ℕ) : Ordinal.{0}) ≤ blockBase n :=
    Ordinal.opow_le_opow_right Ordinal.omega0_pos hle
  have h1 : x < blockBase n := (hxm.2.trans_lt (blockTop_lt_next m)).trans_le hpow
  exact h1.not_ge hxn.1.le

private theorem blockTop_mem_blockSet (n : ℕ) : blockTop n ∈ blockSet n := by
  refine ⟨⟨lt_add_of_pos_right (blockBase n) (blockBase_pos n), le_rfl⟩, ?_⟩
  rintro ⟨k, hk⟩
  exact (deletedPt_lt_blockTop n k).ne hk

private noncomputable def blockTopPt (n : ℕ) : ↥(blockSet n) :=
  ⟨blockTop n, blockTop_mem_blockSet n⟩

private theorem isSuccLimit_deletedPt (n k : ℕ) : IsSuccLimit (deletedPt n k) := by
  have hne : ((n + 1 : ℕ) : Ordinal.{0}) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_lim : IsSuccLimit (blockStep n) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hne
  have hmul : blockStep n * ((k + 1 : ℕ) : Ordinal.{0}) =
      blockStep n * (k : Ordinal.{0}) + blockStep n := by
    rw [Nat.cast_add, Nat.cast_one, mul_add_one]
  rw [deletedPt, hmul, ← add_assoc]
  exact Ordinal.isSuccLimit_add_iff.mpr (Or.inl hstep_lim)

/-! ### Local compactness and Cantor–Bendixson rank inside a single block -/

private theorem not_mem_nonLocallyCompactLocus_of_lt_blockTop {n : ℕ} (x : ↥(blockSet n))
    (hx : (x : Ordinal.{0}) < blockTop n) :
    x ∉ nonLocallyCompactLocus ↥(blockSet n) := by
  rw [mem_nonLocallyCompactLocus_iff, not_not]
  let η : Ordinal.{0} := x.1 - blockBase n
  have hx_eq : blockBase n + η = x.1 := Ordinal.add_sub_cancel_of_le x.2.1.1.le
  have hη_pos : 0 < η := by
    rw [pos_iff_ne_zero, Ordinal.sub_ne_zero_iff_lt]
    exact x.2.1.1
  have hη_lt : η < blockStep n * Ordinal.omega0 := by
    rw [← blockBase_eq_blockStep_mul_omega0]
    exact (add_lt_add_iff_left (blockBase n)).mp (hx_eq.symm ▸ hx)
  have hstep_ne : blockStep n ≠ 0 := (blockStep_pos n).ne'
  let q : Ordinal.{0} := η / blockStep n
  have hq_lt_ω : q < Ordinal.omega0 := (Ordinal.lt_mul_iff_div_lt hstep_ne).mp hη_lt
  have hmul_le : blockStep n * q ≤ η := Ordinal.mul_div_le η (blockStep n)
  have hmul_lt_η : blockStep n * q < η := by
    refine lt_of_le_of_ne hmul_le fun hEq ↦ ?_
    rcases Ordinal.lt_omega0.mp hq_lt_ω with ⟨qNat, hqNat⟩
    cases qNat with
    | zero =>
        have : η = 0 := by simpa [hqNat] using hEq.symm
        exact hη_pos.ne' this
    | succ k =>
        apply x.2.2
        refine ⟨k, ?_⟩
        rw [deletedPt, ← hqNat, hEq, hx_eq]
  have hη_lt_succ : η < blockStep n * (q + 1) := by
    simpa [Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div η hstep_ne
  let a : Ordinal.{0} := blockBase n + blockStep n * q
  have ha_lt_x : a < x.1 := by
    rw [← hx_eq]
    exact (add_lt_add_iff_left (blockBase n)).mpr hmul_lt_η
  have hx_lt_succ : x.1 < blockBase n + blockStep n * (q + 1) := by
    rw [← hx_eq]
    exact (add_lt_add_iff_left (blockBase n)).mpr hη_lt_succ
  let J : Set Ordinal.{0} := Set.Ioc a x.1
  have hJ_open : IsOpen J := isOpen_Ioi.inter (Ordinal.isOpen_Iic_ordinal x.1)
  have hJ_comp : IsCompact J := by
    have hJ_eq : J = Set.Iic x.1 ∩ (Set.Iic a)ᶜ := by
      ext y; simp [J, mem_Ioc, and_comm]
    rw [hJ_eq]
    exact (Ordinal.isCompact_Iic_ordinal x.1).inter_right
      (Ordinal.isOpen_Iic_ordinal a).isClosed_compl
  have hJ_sub : J ⊆ blockSet n := by
    intro y hy
    have hbase_le_a : blockBase n ≤ a := le_self_add
    refine ⟨⟨lt_of_le_of_lt hbase_le_a hy.1, hy.2.trans hx.le⟩, ?_⟩
    rintro ⟨k, rfl⟩
    have hk_gt : q < ((k + 1 : ℕ) : Ordinal.{0}) := by
      have h1 : blockStep n * q < blockStep n * ((k + 1 : ℕ) : Ordinal.{0}) :=
        (add_lt_add_iff_left (blockBase n)).mp hy.1
      exact (mul_lt_mul_iff_right₀ (blockStep_pos n)).mp h1
    have hk_lt : ((k + 1 : ℕ) : Ordinal.{0}) < q + 1 := by
      have h2 : blockStep n * ((k + 1 : ℕ) : Ordinal.{0}) < blockStep n * (q + 1) :=
        (add_lt_add_iff_left (blockBase n)).mp (hy.2.trans_lt hx_lt_succ)
      exact (mul_lt_mul_iff_right₀ (blockStep_pos n)).mp h2
    have hk_le : q + 1 ≤ ((k + 1 : ℕ) : Ordinal.{0}) := by
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hk_gt
    exact hk_lt.not_ge hk_le
  refine ⟨Subtype.val ⁻¹' J, (hJ_open.preimage continuous_subtype_val).mem_nhds ⟨ha_lt_x, le_rfl⟩,
    ?_⟩
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr hJ_sub]
  exact hJ_comp

private theorem mem_closure_Ioo_of_isSuccLimit {a d : Ordinal.{0}} (had : a < d)
    (hd : IsSuccLimit d) : d ∈ closure (Set.Ioo a d) := by
  rw [mem_closure_iff]
  intro W hW hdW
  rcases subset_Iic_or_exists_Ioc_subset_of_isOpen hW hdW with hIic | ⟨b, hbd, hIoc⟩
  · refine ⟨Order.succ a, hIic (hd.succ_lt had).le, lt_succ a, hd.succ_lt had⟩
  · let c : Ordinal.{0} := max a b
    have hcd : c < d := max_lt had hbd
    have hsucc_lt : Order.succ c < d := hd.succ_lt hcd
    refine ⟨Order.succ c, hIoc ⟨(le_max_right a b).trans_lt (lt_succ c), hsucc_lt.le⟩,
      (le_max_left a b).trans_lt (lt_succ c), hsucc_lt⟩

private theorem blockTopPt_mem_nonLocallyCompactLocus (n : ℕ) :
    blockTopPt n ∈ nonLocallyCompactLocus ↥(blockSet n) := by
  rw [mem_nonLocallyCompactLocus_iff]
  rintro ⟨K, hK_nhds, hK_comp⟩
  rw [mem_nhds_iff] at hK_nhds
  rcases hK_nhds with ⟨U, hUK, hU_open, htU⟩
  rw [isOpen_induced_iff] at hU_open
  rcases hU_open with ⟨V, hV_open, rfl⟩
  have hβ_exists : ∃ β : Ordinal.{0}, blockBase n ≤ β ∧ β < blockTop n ∧
      Set.Ioc β (blockTop n) ⊆ V := by
    rcases subset_Iic_or_exists_Ioc_subset_of_isOpen hV_open htU with hIic | ⟨b, hbt, hIoc⟩
    · exact ⟨blockBase n, le_rfl, lt_add_of_pos_right _ (blockBase_pos n),
        fun y hy ↦ hIic hy.2⟩
    · refine ⟨max (blockBase n) b, le_max_left _ _,
        max_lt (lt_add_of_pos_right _ (blockBase_pos n)) hbt,
        fun y hy ↦ hIoc ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩⟩
  rcases hβ_exists with ⟨β, hbase_le, hβ_lt, hIoc_sub⟩
  let η : Ordinal.{0} := β - blockBase n
  have hβ_eq : blockBase n + η = β := Ordinal.add_sub_cancel_of_le hbase_le
  have hη_lt : η < blockStep n * Ordinal.omega0 := by
    rw [← blockBase_eq_blockStep_mul_omega0]
    exact (add_lt_add_iff_left (blockBase n)).mp (hβ_eq.symm ▸ hβ_lt)
  have hstep_ne : blockStep n ≠ 0 := (blockStep_pos n).ne'
  have hq_lt : η / blockStep n < Ordinal.omega0 :=
    (Ordinal.lt_mul_iff_div_lt hstep_ne).mp hη_lt
  rcases Ordinal.lt_omega0.mp hq_lt with ⟨k, hk⟩
  have hη_lt_del : η < blockStep n * ((k + 1 : ℕ) : Ordinal.{0}) := by
    have h1 := Ordinal.lt_mul_succ_div η hstep_ne
    rwa [hk, Order.succ_eq_add_one, ← Nat.cast_one, ← Nat.cast_add] at h1
  have hβ_lt_d : β < deletedPt n k := by
    rw [← hβ_eq, deletedPt]
    exact (add_lt_add_iff_left (blockBase n)).mpr hη_lt_del
  let a : Ordinal.{0} := max β (blockBase n + blockStep n * (k : Ordinal.{0}))
  have ha_lt_d : a < deletedPt n k := by
    refine max_lt hβ_lt_d ?_
    rw [deletedPt]
    refine (add_lt_add_iff_left (blockBase n)).mpr ?_
    exact (mul_lt_mul_iff_right₀ (blockStep_pos n)).mpr (Nat.cast_lt.mpr (by omega))
  have hIoo_sub : Set.Ioo a (deletedPt n k) ⊆ Subtype.val '' K := by
    intro y hy
    have hbase_lt_y : blockBase n < y :=
      lt_of_le_of_lt hbase_le ((le_max_left _ _).trans_lt hy.1)
    have hy_lt_top : y < blockTop n := hy.2.trans (deletedPt_lt_blockTop n k)
    have hy_block : y ∈ blockSet n := by
      refine ⟨⟨hbase_lt_y, hy_lt_top.le⟩, ?_⟩
      rintro ⟨m, rfl⟩
      have hm_gt : (k : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) := by
        have h1 : blockBase n + blockStep n * (k : Ordinal.{0}) < deletedPt n m :=
          (le_max_right _ _).trans_lt hy.1
        exact (mul_lt_mul_iff_right₀ (blockStep_pos n)).mp
          ((add_lt_add_iff_left (blockBase n)).mp h1)
      have hm_lt : ((m + 1 : ℕ) : Ordinal.{0}) < ((k + 1 : ℕ) : Ordinal.{0}) := by
        exact (mul_lt_mul_iff_right₀ (blockStep_pos n)).mp
          ((add_lt_add_iff_left (blockBase n)).mp hy.2)
      have h1' : k < m + 1 := Nat.cast_lt.mp hm_gt
      have h2' : m + 1 < k + 1 := Nat.cast_lt.mp hm_lt
      omega
    have hy_V : y ∈ V :=
      hIoc_sub ⟨(le_max_left _ _).trans_lt hy.1, hy_lt_top.le⟩
    exact ⟨⟨y, hy_block⟩, hUK hy_V, rfl⟩
  have hK_closed : IsClosed (Subtype.val '' K) :=
    (hK_comp.image continuous_subtype_val).isClosed
  have hd_mem : deletedPt n k ∈ Subtype.val '' K :=
    closure_minimal hIoo_sub hK_closed
      (mem_closure_Ioo_of_isSuccLimit ha_lt_d (isSuccLimit_deletedPt n k))
  rcases hd_mem with ⟨⟨z, hz_block⟩, _, hz_eq⟩
  exact hz_block.2 ⟨k, hz_eq.symm⟩

private theorem eq_blockTopPt_of_mem_nonLocallyCompactLocus {n : ℕ} {x : ↥(blockSet n)}
    (hx : x ∈ nonLocallyCompactLocus ↥(blockSet n)) : x = blockTopPt n := by
  by_contra hne
  have hlt : (x : Ordinal.{0}) < blockTop n :=
    lt_of_le_of_ne x.2.1.2 (fun hEq ↦ hne (Subtype.ext hEq))
  exact not_mem_nonLocallyCompactLocus_of_lt_blockTop x hlt hx

private theorem mem_iteratedDerivedSet_blockSet_of_dvd (n : ℕ) :
    ∀ (j : ℕ), j ≤ n + 1 → ∀ x : ↥(blockSet n),
      (Ordinal.omega0 ^ (j : Ordinal.{0})) ∣ (x : Ordinal.{0}) →
        x ∈ (Set.univ : Set ↥(blockSet n))ᵈ[(j : Ordinal)]
  | 0, _, _, _ => by simp
  | j + 1, hj, x, hxdvd => by
      have hIH := mem_iteratedDerivedSet_blockSet_of_dvd n j (by omega)
      rw [Nat.cast_add, Nat.cast_one, _root_.iteratedDerivedSet_succ, relDerivedSet_apply]
      refine ⟨mem_derivedSet.mpr (accPt_iff_nhds.mpr fun U hU ↦ ?_), hIH x ?_⟩
      · rw [mem_nhds_iff] at hU
        rcases hU with ⟨W, hWU, hW_open, hxW⟩
        rw [isOpen_induced_iff] at hW_open
        rcases hW_open with ⟨V, hV_open, rfl⟩
        have hβ_exists : ∃ β : Ordinal.{0}, blockBase n ≤ β ∧ β < x.1 ∧ Set.Ioc β x.1 ⊆ V := by
          rcases subset_Iic_or_exists_Ioc_subset_of_isOpen hV_open hxW with hIic | ⟨b, hbx, hIoc⟩
          · exact ⟨blockBase n, le_rfl, x.2.1.1, fun y hy ↦ hIic hy.2⟩
          · exact ⟨max (blockBase n) b, le_max_left _ _, max_lt x.2.1.1 hbx,
              fun y hy ↦ hIoc ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩⟩
        rcases hβ_exists with ⟨β, hbase_le, hβ_lt, hIoc_sub⟩
        let pj : Ordinal.{0} := Ordinal.omega0 ^ (j : Ordinal.{0})
        have hpj_pos : 0 < pj := Ordinal.opow_pos _ Ordinal.omega0_pos
        have hpj_ne : pj ≠ 0 := hpj_pos.ne'
        rcases hxdvd with ⟨c, hxc⟩
        have hxc' : x.1 = pj * (Ordinal.omega0 * c) := by
          have hpj1 : Ordinal.omega0 ^ ((j + 1 : ℕ) : Ordinal.{0}) = pj * Ordinal.omega0 := by
            simp [pj, Nat.cast_add, Ordinal.opow_add_one]
          rw [hxc, hpj1, mul_assoc]
        let q : Ordinal.{0} := β / pj
        have hq_lt : q < Ordinal.omega0 * c := by
          rw [← Ordinal.lt_mul_iff_div_lt hpj_ne, ← hxc']
          exact hβ_lt
        have hq2_lt : q + 1 + 1 < Ordinal.omega0 * c := by
          have hq0_lt : q / Ordinal.omega0 < c :=
            (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hq_lt
          have hrem_lt : q % Ordinal.omega0 < Ordinal.omega0 :=
            Ordinal.mod_lt q Ordinal.omega0_ne_zero
          have hrem2_lt : q % Ordinal.omega0 + 1 + 1 < Ordinal.omega0 :=
            Ordinal.isSuccLimit_omega0.add_one_lt
              (Ordinal.isSuccLimit_omega0.add_one_lt hrem_lt)
          calc
            q + 1 + 1 = Ordinal.omega0 * (q / Ordinal.omega0) + (q % Ordinal.omega0 + 1 + 1) := by
              rw [← add_assoc, ← add_assoc, Ordinal.div_add_mod]
            _ < Ordinal.omega0 * (q / Ordinal.omega0) + Ordinal.omega0 :=
              (add_lt_add_iff_left _).mpr hrem2_lt
            _ = Ordinal.omega0 * (q / Ordinal.omega0 + 1) := (mul_add_one _ _).symm
            _ ≤ Ordinal.omega0 * c := by
              refine mul_le_mul_right ?_ _
              simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hq0_lt
        let γ₁ : Ordinal.{0} := pj * (q + 1)
        let γ₂ : Ordinal.{0} := pj * (q + 1 + 1)
        have hβ_lt_γ₁ : β < γ₁ := by
          simpa [γ₁, Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div β hpj_ne
        have hγ₁_lt_γ₂ : γ₁ < γ₂ :=
          (mul_lt_mul_iff_right₀ hpj_pos).mpr (lt_add_one (q + 1))
        have hγ₂_lt_x : γ₂ < x.1 := by
          rw [hxc']
          exact (mul_lt_mul_iff_right₀ hpj_pos).mpr hq2_lt
        have hnot_both : ¬ (γ₁ ∈ Set.range (deletedPt n) ∧ γ₂ ∈ Set.range (deletedPt n)) := by
          rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          have hdvd_del : ∀ k : ℕ, blockStep n ∣ deletedPt n k := fun k ↦
            (Ordinal.dvd_add_iff (blockStep_dvd_blockBase n)).mpr
              ⟨((k + 1 : ℕ) : Ordinal.{0}), rfl⟩
          have hdvd₁ : blockStep n ∣ γ₁ := hk₁ ▸ hdvd_del k₁
          have hdvd₂ : blockStep n ∣ γ₁ + pj := by
            have hEq : γ₂ = γ₁ + pj := by simp [γ₁, γ₂, mul_add_one]
            exact hEq ▸ hk₂ ▸ hdvd_del k₂
          have hdvd_pj : blockStep n ∣ pj := (Ordinal.dvd_add_iff hdvd₁).mp hdvd₂
          have hle : ((n + 1 : ℕ) : Ordinal.{0}) ≤ (j : Ordinal.{0}) :=
            (Ordinal.opow_dvd_opow_iff Ordinal.one_lt_omega0).mp hdvd_pj
          have hle' : n + 1 ≤ j := Nat.cast_le.mp hle
          omega
        have hexists_ζ : ∃ ζ : Ordinal.{0}, β < ζ ∧ ζ < x.1 ∧ ζ ∈ blockSet n ∧ pj ∣ ζ := by
          by_cases h₁ : γ₁ ∈ Set.range (deletedPt n)
          · have h₂ : γ₂ ∉ Set.range (deletedPt n) := fun h ↦ hnot_both ⟨h₁, h⟩
            refine ⟨γ₂, hβ_lt_γ₁.trans hγ₁_lt_γ₂, hγ₂_lt_x,
              ⟨⟨lt_of_le_of_lt hbase_le (hβ_lt_γ₁.trans hγ₁_lt_γ₂),
                hγ₂_lt_x.le.trans x.2.1.2⟩, h₂⟩, dvd_mul_right pj _⟩
          · refine ⟨γ₁, hβ_lt_γ₁, hγ₁_lt_γ₂.trans hγ₂_lt_x,
              ⟨⟨lt_of_le_of_lt hbase_le hβ_lt_γ₁,
                (hγ₁_lt_γ₂.trans hγ₂_lt_x).le.trans x.2.1.2⟩, h₁⟩, dvd_mul_right pj _⟩
        rcases hexists_ζ with ⟨ζ, hβζ, hζx, hζ_mem, hζ_dvd⟩
        exact ⟨⟨ζ, hζ_mem⟩, ⟨hWU (hIoc_sub ⟨hβζ, hζx.le⟩), hIH ⟨ζ, hζ_mem⟩ hζ_dvd⟩,
          fun hEq ↦ hζx.ne (congrArg Subtype.val hEq)⟩
      · refine dvd_trans ?_ hxdvd
        exact Ordinal.opow_dvd_opow Ordinal.omega0 (Nat.cast_le.mpr (by omega))

private theorem blockTopPt_mem_iteratedDerivedSet_succ (n : ℕ) :
    blockTopPt n ∈ (Set.univ : Set ↥(blockSet n))ᵈ[((n + 1 : ℕ) : Ordinal)] := by
  refine mem_iteratedDerivedSet_blockSet_of_dvd n (n + 1) le_rfl (blockTopPt n) ?_
  change blockStep n ∣ blockBase n + blockBase n
  exact (Ordinal.dvd_add_iff (blockStep_dvd_blockBase n)).mpr (blockStep_dvd_blockBase n)

private theorem eq_blockTopPt_of_mem_iteratedDerivedSet_succ {n : ℕ} {x : ↥(blockSet n)}
    (hx : x ∈ (Set.univ : Set ↥(blockSet n))ᵈ[((n + 1 : ℕ) : Ordinal)]) :
    x = blockTopPt n := by
  have hdvd : blockStep n ∣ x.1 := val_dvd_of_mem_iteratedDerivedSet_nat (blockSet n) (n + 1) x hx
  let η : Ordinal.{0} := x.1 - blockBase n
  have hx_eq : blockBase n + η = x.1 := Ordinal.add_sub_cancel_of_le x.2.1.1.le
  have hη_pos : 0 < η := by
    rw [pos_iff_ne_zero, Ordinal.sub_ne_zero_iff_lt]
    exact x.2.1.1
  have hη_dvd : blockStep n ∣ η :=
    (Ordinal.dvd_add_iff (blockStep_dvd_blockBase n)).mp (hx_eq.symm ▸ hdvd)
  rcases hη_dvd with ⟨c, hc⟩
  have hc_pos : 0 < c := by
    rcases eq_zero_or_pos c with rfl | hpos
    · rw [mul_zero] at hc
      exact absurd hc hη_pos.ne'
    · exact hpos
  have hc_le : c ≤ Ordinal.omega0 := by
    have h1 : blockStep n * c ≤ blockStep n * Ordinal.omega0 := by
      rw [← hc, ← blockBase_eq_blockStep_mul_omega0]
      exact (add_le_add_iff_left (blockBase n)).mp (hx_eq.symm ▸ x.2.1.2)
    exact (mul_le_mul_iff_right₀ (blockStep_pos n)).mp h1
  have hc_eq : c = Ordinal.omega0 := by
    refine le_antisymm hc_le ?_
    by_contra hlt
    rw [not_le] at hlt
    rcases Ordinal.lt_omega0.mp hlt with ⟨cNat, hcNat⟩
    cases cNat with
    | zero => exact hc_pos.ne' (by simpa using hcNat)
    | succ k =>
        apply x.2.2
        refine ⟨k, ?_⟩
        rw [deletedPt, ← hcNat, ← hc, hx_eq]
  apply Subtype.ext
  change x.1 = blockBase n + blockBase n
  rw [← hx_eq, hc, hc_eq, ← blockBase_eq_blockStep_mul_omega0]

private theorem blockTopPt_not_mem_iteratedDerivedSet_add_two (n : ℕ) :
    blockTopPt n ∉ (Set.univ : Set ↥(blockSet n))ᵈ[((n + 2 : ℕ) : Ordinal)] := by
  have hcast : ((n + 2 : ℕ) : Ordinal.{1}) = ((n + 1 : ℕ) : Ordinal.{1}) + 1 := by norm_cast
  rw [hcast, _root_.iteratedDerivedSet_succ, relDerivedSet_apply]
  rintro ⟨hder, _⟩
  rw [mem_derivedSet, accPt_iff_nhds] at hder
  rcases hder Set.univ Filter.univ_mem with ⟨y, ⟨-, hy_mem⟩, hy_ne⟩
  exact hy_ne (eq_blockTopPt_of_mem_iteratedDerivedSet_succ hy_mem)

/-! ### Explicit continuum family `distinctScatteredSpace S` -/

/-- Explicit countable scattered subspace of `Set.Iio (Ordinal.omega0 ^ Ordinal.omega0)` indexed
by `S : Set ℕ`, formed as the union over `n ∈ S` of the deleted-sequence ordinal blocks
`blockSet n`. -/
noncomputable def distinctScatteredSpace (S : Set ℕ) :
    Set ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})) :=
  {x | ∃ n ∈ S, (x : Ordinal.{0}) ∈ blockSet n}

/-- Definitional unfolding of `distinctScatteredSpace`. -/
theorem distinctScatteredSpace_def (S : Set ℕ) :
    distinctScatteredSpace S =
      {x : ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})) |
        ∃ n : ℕ, n ∈ S ∧ ((x : Ordinal.{0}) ∈ Set.Ioc
          (Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}))
          (Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}) +
            Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0})) \
          Set.range (fun k : ℕ ↦
            Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}) +
              Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0}) * ((k + 1 : ℕ) : Ordinal.{0})))} := by
  rfl

/-- Membership characterization for `distinctScatteredSpace`. -/
@[simp, grind =]
theorem mem_distinctScatteredSpace_iff {S : Set ℕ}
    {x : ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}))} :
    x ∈ distinctScatteredSpace S ↔
      ∃ n ∈ S, (x : Ordinal.{0}) ∈
        Set.Ioc
          (Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}))
          (Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}) +
            Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0})) \
        Set.range (fun k : ℕ ↦
          Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{0}) +
            Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0}) * ((k + 1 : ℕ) : Ordinal.{0})) := by
  rfl

/-- Every subspace `distinctScatteredSpace S` is countable. -/
theorem countable_distinctScatteredSpace (S : Set ℕ) :
    Countable ↥(distinctScatteredSpace S) := by
  have : Countable ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})) :=
    countable_Iio_of_card_le_aleph0 card_omega0_opow_omega0_le_aleph0
  infer_instance

/-- Every subspace `distinctScatteredSpace S` is scattered. -/
theorem isScatteredSpace_distinctScatteredSpace (S : Set ℕ) :
    TopologicalSpace.IsScatteredSpace ↥(distinctScatteredSpace S) := by
  have hIio : TopologicalSpace.IsScatteredSpace
      ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})) :=
    Topology.IsEmbedding.subtypeVal.isScatteredSpace isScatteredSpace_ordinal
  exact Topology.IsEmbedding.subtypeVal.isScatteredSpace hIio

/-- Every subspace `distinctScatteredSpace S` is metrizable. -/
theorem metrizableSpace_distinctScatteredSpace (S : Set ℕ) :
    TopologicalSpace.MetrizableSpace ↥(distinctScatteredSpace S) := by
  have : TopologicalSpace.MetrizableSpace
      ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})) :=
    metrizableSpace_Iio_of_card_le_aleph0 card_omega0_opow_omega0_le_aleph0
  infer_instance

/-- Every nonempty index set `S : Set ℕ` yields a nonempty `distinctScatteredSpace S`. -/
theorem nonempty_distinctScatteredSpace_of_nonempty {S : Set ℕ} (hS : S.Nonempty) :
    (distinctScatteredSpace S).Nonempty := by
  rcases hS with ⟨n, hn⟩
  exact ⟨⟨blockTop n, blockSet_subset_Iio n (blockTop_mem_blockSet n)⟩,
    ⟨n, hn, blockTop_mem_blockSet n⟩⟩

private noncomputable def blockSlice (S : Set ℕ) (n : ℕ) :
    Set ↥(distinctScatteredSpace S) :=
  {z | ((z : ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}))) : Ordinal.{0}) ∈
    blockInterval n}

private theorem isClopen_blockSlice (S : Set ℕ) (n : ℕ) :
    IsClopen (blockSlice S n) := by
  have hcont : Continuous
      (fun z : ↥(distinctScatteredSpace S) ↦
        ((z : ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}))) : Ordinal.{0})) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (isClopen_blockInterval n).preimage hcont

private theorem val_mem_blockSet_of_mem_blockSlice {S : Set ℕ} {n : ℕ}
    {z : ↥(distinctScatteredSpace S)} (hz : z ∈ blockSlice S n) :
    ((z : ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}))) : Ordinal.{0}) ∈
      blockSet n := by
  rcases z.2 with ⟨m, _, hzm⟩
  have hmn : m = n := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_blockInterval hne) hzm.1 hz
  exact hmn ▸ hzm

private noncomputable def blockSliceHomeomorph {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    ↥(blockSlice S n) ≃ₜ ↥(blockSet n) := by
  let f : ↥(blockSlice S n) ≃ ↥(blockSet n) :=
    { toFun := fun w ↦ ⟨w.1.1.1, val_mem_blockSet_of_mem_blockSlice w.2⟩
      invFun := fun x ↦ ⟨⟨⟨x.1, blockSet_subset_Iio n x.2⟩, ⟨n, hn, x.2⟩⟩, x.2.1⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hind₁ : Topology.IsInducing (fun w : ↥(blockSlice S n) ↦ (w.1.1.1 : Ordinal.{0})) :=
    Topology.IsInducing.subtypeVal.comp
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  have hind₂ : Topology.IsInducing (Subtype.val : ↥(blockSet n) → Ordinal.{0}) :=
    Topology.IsInducing.subtypeVal
  exact
    { toEquiv := f
      continuous_toFun := hind₂.continuous_iff.mpr hind₁.continuous
      continuous_invFun := hind₁.continuous_iff.mpr hind₂.continuous }

/-- The topological invariant `nonLocallyCompactCBRanks` of `distinctScatteredSpace S` recovers
`S` on the nose. -/
theorem nonLocallyCompactCBRanks_distinctScatteredSpace (S : Set ℕ) :
    nonLocallyCompactCBRanks ↥(distinctScatteredSpace S) = S := by
  ext m
  simp only [mem_nonLocallyCompactCBRanks_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz_nlc, hz1, hz2⟩
    rcases z.2 with ⟨n, hnS, hzn⟩
    have hz_slice : z ∈ blockSlice S n := hzn.1
    let w : ↥(blockSlice S n) := ⟨z, hz_slice⟩
    have hclopen : IsClopen (blockSlice S n) := isClopen_blockSlice S n
    have hw_nlc : w ∈ nonLocallyCompactLocus ↥(blockSlice S n) :=
      (mem_nonLocallyCompactLocus_clopen_subtype_iff hclopen w).mp hz_nlc
    have hw1 : w ∈ (Set.univ : Set ↥(blockSlice S n))ᵈ[((m + 1 : ℕ) : Ordinal)] :=
      (mem_iteratedDerivedSet_nat_of_isOpen_iff hclopen.isOpen w (m + 1)).mp hz1
    have hw2 : w ∉ (Set.univ : Set ↥(blockSlice S n))ᵈ[((m + 2 : ℕ) : Ordinal)] :=
      mt (mem_iteratedDerivedSet_nat_of_isOpen_iff hclopen.isOpen w (m + 2)).mpr hz2
    let e := blockSliceHomeomorph hnS
    have hew_nlc : e w ∈ nonLocallyCompactLocus ↥(blockSet n) :=
      (mem_nonLocallyCompactLocus_homeomorph_iff e w).mpr hw_nlc
    have hew_eq : e w = blockTopPt n := eq_blockTopPt_of_mem_nonLocallyCompactLocus hew_nlc
    have ht1 : blockTopPt n ∈ (Set.univ : Set ↥(blockSet n))ᵈ[((m + 1 : ℕ) : Ordinal)] :=
      hew_eq ▸ (mem_iteratedDerivedSet_nat_homeomorph_iff e w (m + 1)).mpr hw1
    have ht2 : blockTopPt n ∉ (Set.univ : Set ↥(blockSet n))ᵈ[((m + 2 : ℕ) : Ordinal)] :=
      hew_eq ▸ mt (mem_iteratedDerivedSet_nat_homeomorph_iff e w (m + 2)).mp hw2
    have hmn : m = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m + 2 : ℕ) : Ordinal.{1}) ≤ ((n + 1 : ℕ) : Ordinal.{1}) :=
          Nat.cast_le.mpr (by omega)
        exact ht2 (_root_.iteratedDerivedSet_antitone _ hle
          (blockTopPt_mem_iteratedDerivedSet_succ n))
      · have hle : ((n + 2 : ℕ) : Ordinal.{1}) ≤ ((m + 1 : ℕ) : Ordinal.{1}) :=
          Nat.cast_le.mpr (by omega)
        exact blockTopPt_not_mem_iteratedDerivedSet_add_two n
          (_root_.iteratedDerivedSet_antitone _ hle ht1)
    exact hmn ▸ hnS
  · intro hmS
    let e := blockSliceHomeomorph hmS
    let w : ↥(blockSlice S m) := e.symm (blockTopPt m)
    have hclopen : IsClopen (blockSlice S m) := isClopen_blockSlice S m
    have hw_nlc : w ∈ nonLocallyCompactLocus ↥(blockSlice S m) :=
      (mem_nonLocallyCompactLocus_homeomorph_iff e.symm (blockTopPt m)).mpr
        (blockTopPt_mem_nonLocallyCompactLocus m)
    have hw1 : w ∈ (Set.univ : Set ↥(blockSlice S m))ᵈ[((m + 1 : ℕ) : Ordinal)] :=
      (mem_iteratedDerivedSet_nat_homeomorph_iff e.symm (blockTopPt m) (m + 1)).mpr
        (blockTopPt_mem_iteratedDerivedSet_succ m)
    have hw2 : w ∉ (Set.univ : Set ↥(blockSlice S m))ᵈ[((m + 2 : ℕ) : Ordinal)] :=
      mt (mem_iteratedDerivedSet_nat_homeomorph_iff e.symm (blockTopPt m) (m + 2)).mp
        (blockTopPt_not_mem_iteratedDerivedSet_add_two m)
    exact ⟨(w : ↥(distinctScatteredSpace S)),
      (mem_nonLocallyCompactLocus_clopen_subtype_iff hclopen w).mpr hw_nlc,
      (mem_iteratedDerivedSet_nat_of_isOpen_iff hclopen.isOpen w (m + 1)).mpr hw1,
      mt (mem_iteratedDerivedSet_nat_of_isOpen_iff hclopen.isOpen w (m + 2)).mp hw2⟩

/-- Distinct subsets `S, T : Set ℕ` give non-homeomorphic subspaces `distinctScatteredSpace S` and
`distinctScatteredSpace T`. -/
theorem eq_of_nonempty_homeomorph_distinctScatteredSpace {S T : Set ℕ}
    (h : Nonempty (↥(distinctScatteredSpace S) ≃ₜ ↥(distinctScatteredSpace T))) : S = T := by
  rcases h with ⟨f⟩
  rw [← nonLocallyCompactCBRanks_distinctScatteredSpace S,
    ← nonLocallyCompactCBRanks_distinctScatteredSpace T]
  exact nonLocallyCompactCBRanks_eq_of_homeomorph f

/-- There exist continuum many countable, scattered, metrizable subspaces of
`Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0})` that are pairwise non-homeomorphic. -/
theorem exists_continuum_countable_scattered_nonHomeomorphic :
    ∃ (ι : Type) (X : ι → Set ↥(Set.Iio (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal.{0}))),
      #ι = Cardinal.continuum ∧
      (∀ i, Countable ↥(X i) ∧ TopologicalSpace.IsScatteredSpace ↥(X i) ∧
        TopologicalSpace.MetrizableSpace ↥(X i)) ∧
      ∀ i j, i ≠ j → IsEmpty (↥(X i) ≃ₜ ↥(X j)) := by
  refine ⟨Set ℕ, distinctScatteredSpace, ?_, fun S ↦
    ⟨countable_distinctScatteredSpace S, isScatteredSpace_distinctScatteredSpace S,
      metrizableSpace_distinctScatteredSpace S⟩, fun S T hST ↦ ⟨fun f ↦ hST ?_⟩⟩
  · rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  · exact eq_of_nonempty_homeomorph_distinctScatteredSpace ⟨f⟩

end Papers.arxiv_2312_13047
