module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron J. Gutknecht, Abdullah Makkeh,
   Michael Wibral, "From Babel to Boole: The Logical Organization of Information
   Decompositions", arXiv:2306.00734 (v2), https://arxiv.org/abs/2306.00734v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00734.LatticesAndProperties
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Semi-Lattices, Domain-Restricted Partner Measures, and Base-Concept Inversion

This module completes the formalization of Sections 4 and 5 of Gutknecht, Makkeh, and Wibral
(`arXiv:2306.00734v2`) under standard Lean axioms, building on `LatticesAndProperties` (and
re-exporting `measureOfCondition_suffSupersetTrue_eq_redundancy` from `LogicalScheme`):

1. **Section 4 / 5 bridges and domain-restricted partner theorems**:
   - `measureOfCondition_suffSubsetFalse_eq_weakSynergy` (weak synergy bridge on `𝒮`);
   - `underlineUniqueInfoMeasure_eq_atom_synergy` (`I̲_unq(α) = Π(f̃_α)`, Equation 39, line 366);
   - exact domain-restricted `IsPartnerMeasure` theorems on `𝒜, 𝒮, 𝒜̄, 𝒮̲`.
2. **All four base-concept semi-lattices** (Section 5, lines 395–431):
   - `UnionSemiLattice` `(𝒜, ⪰')` and `OverlineUnionSemiLattice` `(𝒜̄, ⪯)` with
     `SemilatticeSup`, `OrderTop`, `unionOverlineOrderIso`, and nesting monotonicity;
   - `VulnerableSemiLattice` `(𝒮, ⪰)` and `UnderlineVulnerableSemiLattice` `(𝒮̲, ⪯')` with
     `SemilatticeSup`, `OrderTop`, `vulnerableUnderlineOrderIso`, and nesting monotonicity;
   - `Fin 2` minimal-element and no-common-lower-bound witnesses proving that neither
     `UnionSemiLattice (Fin 2)` nor `VulnerableSemiLattice (Fin 2)` is a lattice.
3. **Existence and uniqueness of atom reconstruction for all six remaining base-concepts**
   (Section 5, Equations 40, 42, 44, 47): `atomsOfUnderlineRedundancy`,
   `atomsOfOverlineWeakSynergy`, `atomsOfUnion`, `atomsOfOverlineUnion`, `atomsOfVulnerable`,
   and `atomsOfUnderlineVulnerable`.

## Source correspondence

- `main.tex`, Section 4 (lines 360–367, Equation 39) and
  Section 5 (lines 373–439, Equations 40–50).
-/

namespace Papers.arxiv_2306_00734

open Finset

public section

/-! ### Section 4 / 5 Bridges and Domain-Restricted Partner Theorems -/

section BridgesAndPartners

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak synergy `measureOfCondition .suffSubsetFalse` coincides with `weakSynergyOfAntichain`
on `SynergyAntichain ι`. -/
theorem measureOfCondition_suffSubsetFalse_eq_weakSynergy [Nonempty ι]
    (atom : ParthoodDist ι → ℝ) (α : SynergyAntichain ι) :
    measureOfCondition .suffSubsetFalse atom α.toAntichain = weakSynergyOfAntichain atom α := by
  classical
  rw [measureOfCondition_eq, weakSynergyOfAntichain_eq_sum_mem]
  congr 1; ext f; simp only [mem_filter, mem_univ, true_and]
  change (∀ b, (∃ a ∈ α.toAntichain, b ⊆ a) → f b = false) ↔ ∀ a ∈ α.toAntichain, f a = false
  refine ⟨fun h a ha ↦ h a ⟨a, ha, Finset.Subset.refl a⟩, ?_⟩
  rintro h b ⟨a, ha, hba⟩; exact f.of_subset_false hba (h a ha)

/-- Equation (39) (Section 4, lines 362–366): for `α : SynergyAntichain ι`,
`I̲_unq(α : T) = Π(f̃_α)`. -/
theorem underlineUniqueInfoMeasure_eq_atom_synergy (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) :
    underlineUniqueInfoMeasure atom α.toAntichain = atom (parthoodOfWeakSynergy α) := by
  let β : RedundancyAntichain ι := (underlineRedundancyDomainEquiv ι).symm α
  have hβ : underlineAntichain β.toAntichain = α.toAntichain := by
    simp [β, underline_overlineAntichain]
  rw [← hβ, underlineUniqueInfoMeasure_underline_eq_atom]
  congr 1; ext b
  rw [Bool.eq_iff_iff, parthoodOfRedundancy_apply, parthoodOfWeakSynergy_apply]
  simp only [β, underlineRedundancyDomainEquiv_symm_apply]
  simpa using (mem_nonSupersetsLowerSet_overlineAntichain α.toAntichain b).not

/-- `I_∩` on `RedundancyAntichain ι` (`𝒜`) and `I̲_∩` on `SynergyAntichain ι` (`𝒮`) are partner
measures via `underlineRedundancyDomainEquiv ι` (Section 5, line 376). -/
theorem isPartnerMeasure_redundancy_domain (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure
      (fun α : RedundancyAntichain ι ↦ measureOfCondition .suffSupersetTrue atom α.toAntichain)
      (fun β : SynergyAntichain ι ↦ measureOfCondition .necSubsetFalse atom β.toAntichain) :=
  IsPartnerMeasure.of_equiv (underlineRedundancyDomainEquiv ι) fun α ↦ by
    rw [underlineRedundancyDomainEquiv_apply]
    exact (measureOfCondition_necSubsetFalse_underline atom α.toAntichain).symm

/-- `I_ws` on `SynergyAntichain ι` (`𝒮`) and `Ī_ws` on `RedundancyAntichain ι` (`𝒜`) are partner
measures via `overlineSynergyDomainEquiv ι` (Section 5, line 386). -/
theorem isPartnerMeasure_weakSynergy_domain (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure
      (fun β : SynergyAntichain ι ↦ measureOfCondition .suffSubsetFalse atom β.toAntichain)
      (fun α : RedundancyAntichain ι ↦ measureOfCondition .necSupersetTrue atom α.toAntichain) :=
  IsPartnerMeasure.of_equiv (overlineSynergyDomainEquiv ι) fun β ↦ by
    rw [overlineSynergyDomainEquiv_apply]
    exact (measureOfCondition_necSupersetTrue_overline atom β.toAntichain).symm

/-- `I_∪` on `RedundancyAntichain ι` (`𝒜`) and `Ī_∪` on `OverlineRedundancyAntichain ι` (`𝒜̄`)
are partner measures via `overlineRedundancyDomainEquiv ι` (Section 5, line 403). -/
theorem isPartnerMeasure_union_domain (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure
      (fun α : RedundancyAntichain ι ↦ measureOfCondition .insuffSubsetFalse atom α.toAntichain)
      (fun β : OverlineRedundancyAntichain ι ↦
        measureOfCondition .unnecSupersetTrue atom β.toAntichain) :=
  IsPartnerMeasure.of_equiv (overlineRedundancyDomainEquiv ι) fun α ↦ by
    rw [overlineRedundancyDomainEquiv_apply]
    exact (measureOfCondition_unnecSupersetTrue_overline atom α.toAntichain).symm

/-- `I_vul` on `SynergyAntichain ι` (`𝒮`) and `I̲_vul` on `UnderlineSynergyAntichain ι` (`𝒮̲`)
are partner measures via `underlineSynergyDomainEquiv ι` (Section 5, line 426). -/
theorem isPartnerMeasure_vulnerable_domain (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure
      (fun β : SynergyAntichain ι ↦ measureOfCondition .insuffSupersetTrue atom β.toAntichain)
      (fun α : UnderlineSynergyAntichain ι ↦
        measureOfCondition .unnecSubsetFalse atom α.toAntichain) :=
  IsPartnerMeasure.of_equiv (underlineSynergyDomainEquiv ι) fun β ↦ by
    rw [underlineSynergyDomainEquiv_apply]
    exact (measureOfCondition_unnecSubsetFalse_underline atom β.toAntichain).symm

end BridgesAndPartners

/-! ### The Four Base-Concept Semi-Lattices (Section 5, lines 395–431) -/

section SemiLattices

/-- Top redundancy antichain `{[n]}` in `𝒜`. -/
def topRedundancyAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    RedundancyAntichain ι where
  toAntichain := Order.Antichain.singleton Finset.univ
  ne_bot := Order.Antichain.singleton_ne_bot _
  ne_singleton_empty h :=
    Finset.univ_nonempty.ne_empty (Order.Antichain.singleton_injective h)

/-- Evaluation of `(topRedundancyAntichain ι).toAntichain`. -/
@[simp] lemma topRedundancyAntichain_toAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    (topRedundancyAntichain ι).toAntichain = Order.Antichain.singleton Finset.univ := by rfl

/-- Top synergy antichain `{∅}` in `𝒮`. -/
def topSynergyAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    SynergyAntichain ι where
  toAntichain := Order.Antichain.singleton ∅
  ne_bot := Order.Antichain.singleton_ne_bot _
  ne_singleton_univ h :=
    Finset.univ_nonempty.ne_empty (Order.Antichain.singleton_injective h).symm

/-- Evaluation of `(topSynergyAntichain ι).toAntichain`. -/
@[simp] lemma topSynergyAntichain_toAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    (topSynergyAntichain ι).toAntichain = Order.Antichain.singleton ∅ := by rfl

/-- Thin wrapper equipping `RedundancyAntichain ι` with the union-information semi-lattice order
`(𝒜, ⪰')` (Section 5, line 395). -/
@[ext]
structure UnionSemiLattice (ι : Type*) where
  /-- Underlying redundancy antichain in `𝒜`. -/
  val : RedundancyAntichain ι

instance instPartialOrderUnionSemiLattice (ι : Type*) : PartialOrder (UnionSemiLattice ι) where
  le α β := α.val.toAntichain ≤ β.val.toAntichain
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := UnionSemiLattice.ext (RedundancyAntichain.ext (le_antisymm h₁ h₂))

/-- Order characterization on `UnionSemiLattice ι`: `α ≤ β ↔ ∀ a ∈ α, ∃ b ∈ β, a ⊆ b`. -/
lemma unionSemiLattice_le_iff {ι : Type*} {α β : UnionSemiLattice ι} :
    α ≤ β ↔ ∀ a ∈ α.val.toAntichain, ∃ b ∈ β.val.toAntichain, a ⊆ b := by
  exact Order.Antichain.le_iff

instance instSemilatticeSupUnionSemiLattice (ι : Type*) :
    SemilatticeSup (UnionSemiLattice ι) where
  sup α β :=
    ⟨{ toAntichain := α.val.toAntichain ⊔ β.val.toAntichain
       ne_bot := fun hbot ↦ α.val.ne_bot (le_bot_iff.mp (hbot ▸ le_sup_left))
       ne_singleton_empty := fun hemp ↦ by
         have h0 : (∅ : Finset ι) ∈ α.val.toAntichain ⊔ β.val.toAntichain := by
           rw [hemp, Order.Antichain.mem_singleton_iff]
         rcases h0.1 with hα | hβ
         · exact (nonempty_of_mem_redundancyAntichain α.val hα).ne_empty rfl
         · exact (nonempty_of_mem_redundancyAntichain β.val hβ).ne_empty rfl }⟩
  le_sup_left α β := by
    change α.val.toAntichain ≤ α.val.toAntichain ⊔ β.val.toAntichain
    exact le_sup_left
  le_sup_right α β := by
    change β.val.toAntichain ≤ α.val.toAntichain ⊔ β.val.toAntichain
    exact le_sup_right
  sup_le α β γ h₁ h₂ := by
    change α.val.toAntichain ⊔ β.val.toAntichain ≤ γ.val.toAntichain
    exact sup_le h₁ h₂

instance instOrderTopUnionSemiLattice (ι : Type*) [Fintype ι] [Nonempty ι] :
    OrderTop (UnionSemiLattice ι) where
  top := ⟨topRedundancyAntichain ι⟩
  le_top α := unionSemiLattice_le_iff.mpr fun a _ ↦
    ⟨Finset.univ, by simp, Finset.subset_univ a⟩

/-- Evaluation of `(⊤ : UnionSemiLattice ι).val.toAntichain`. -/
@[simp] lemma unionSemiLattice_top_toAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    (⊤ : UnionSemiLattice ι).val.toAntichain = Order.Antichain.singleton Finset.univ := by
  exact topRedundancyAntichain_toAntichain ι

/-- Nesting monotonicity of the union-information condition along `(𝒜, ⪰')`. -/
theorem satisfiesCondition_insuffSubsetFalse_mono {ι : Type*} [Fintype ι]
    {α β : UnionSemiLattice ι} (hαβ : α ≤ β) {f : ParthoodDist ι}
    (hf : satisfiesCondition .insuffSubsetFalse α.val.toAntichain f) :
    satisfiesCondition .insuffSubsetFalse β.val.toAntichain f := by
  rw [satisfiesCondition_insuffSubsetFalse_iff_exists] at hf ⊢
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hab⟩ := unionSemiLattice_le_iff.mp hαβ a ha
  exact ⟨b, hb, f.of_subset hab hfa⟩

/-- Nesting monotonicity of union information `I_∪` for nonnegative atom weights along `(𝒜, ⪰')`
(Section 5, line 395). -/
theorem measureOfCondition_insuffSubsetFalse_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {atom : ParthoodDist ι → ℝ} (hatom : ∀ f : ParthoodDist ι, 0 ≤ atom f)
    {α β : UnionSemiLattice ι} (hαβ : α ≤ β) :
    measureOfCondition .insuffSubsetFalse atom α.val.toAntichain ≤
      measureOfCondition .insuffSubsetFalse atom β.val.toAntichain := by
  classical
  rw [measureOfCondition_eq, measureOfCondition_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_) (fun f _ _ ↦ hatom f)
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact satisfiesCondition_insuffSubsetFalse_mono hαβ hf

/-- Thin wrapper equipping `OverlineRedundancyAntichain ι` with the partner union semi-lattice
order `(𝒜̄, ⪯)` (Section 5, line 403). -/
@[ext]
structure OverlineUnionSemiLattice (ι : Type*) where
  /-- Underlying antichain in `𝒜̄`. -/
  val : OverlineRedundancyAntichain ι

instance instPartialOrderOverlineUnionSemiLattice (ι : Type*) :
    PartialOrder (OverlineUnionSemiLattice ι) where
  le α β := Order.Antichain.dual β.val.toAntichain ≤ Order.Antichain.dual α.val.toAntichain
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := OverlineUnionSemiLattice.ext <|
    OverlineRedundancyAntichain.ext <| Order.Antichain.dual.injective (le_antisymm h₂ h₁)

/-- Order characterization on `OverlineUnionSemiLattice ι`:
`α ≤ β ↔ ∀ b ∈ β, ∃ a ∈ α, a ⊆ b`. -/
lemma overlineUnionSemiLattice_le_iff {ι : Type*} {α β : OverlineUnionSemiLattice ι} :
    α ≤ β ↔ ∀ b ∈ β.val.toAntichain, ∃ a ∈ α.val.toAntichain, a ⊆ b := by
  change Order.Antichain.dual β.val.toAntichain ≤ Order.Antichain.dual α.val.toAntichain ↔ _
  rw [Order.Antichain.le_iff]
  refine ⟨fun h b hb ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, hby⟩ := h (OrderDual.toDual b) hb
    exact ⟨OrderDual.ofDual y, hy, hby⟩
  · obtain ⟨a, ha, hax⟩ := h (OrderDual.ofDual x) hx
    exact ⟨OrderDual.toDual a, ha, hax⟩

/-- Order isomorphism `(𝒜, ⪰') ≃o (𝒜̄, ⪯)` induced by `overlineRedundancyDomainEquiv ι`
(Section 5, line 403). -/
def unionOverlineOrderIso (ι : Type*) [Fintype ι] :
    UnionSemiLattice ι ≃o OverlineUnionSemiLattice ι where
  toFun α := ⟨overlineRedundancyDomainEquiv ι α.val⟩
  invFun β := ⟨(overlineRedundancyDomainEquiv ι).symm β.val⟩
  left_inv α := UnionSemiLattice.ext ((overlineRedundancyDomainEquiv ι).left_inv α.val)
  right_inv β := OverlineUnionSemiLattice.ext ((overlineRedundancyDomainEquiv ι).right_inv β.val)
  map_rel_iff' {α β} := by
    rw [overlineUnionSemiLattice_le_iff, unionSemiLattice_le_iff]
    simp only [Equiv.coe_fn_mk, overlineRedundancyDomainEquiv_apply]
    refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
    · by_contra hna
      have hyex : ∃ y ∈ overlineAntichain β.val.toAntichain, y ⊆ a :=
        not_not.mp ((mem_nonSupersetsLowerSet_overlineAntichain β.val.toAntichain a).not.mpr hna)
      obtain ⟨y, hy, hya⟩ := hyex
      obtain ⟨x, hx, hxy⟩ := h y hy
      exact ((mem_nonSupersetsLowerSet_overlineAntichain α.val.toAntichain a).mpr
        ⟨a, ha, Finset.Subset.refl a⟩) ⟨x, hx, hxy.trans hya⟩
    · have hnb : ¬ ∃ b ∈ β.val.toAntichain, y ⊆ b := hy.1
      have hna : ¬ ∃ a ∈ α.val.toAntichain, y ⊆ a := fun ⟨a, ha, hya⟩ ↦ by
        obtain ⟨b, hb, hab⟩ := h a ha; exact hnb ⟨b, hb, hya.trans hab⟩
      exact not_not.mp
        ((mem_nonSupersetsLowerSet_overlineAntichain α.val.toAntichain y).not.mpr hna)

instance instSemilatticeSupOverlineUnionSemiLattice (ι : Type*) [Fintype ι] :
    SemilatticeSup (OverlineUnionSemiLattice ι) where
  sup α β := unionOverlineOrderIso ι
    ((unionOverlineOrderIso ι).symm α ⊔ (unionOverlineOrderIso ι).symm β)
  le_sup_left α β := by
    rw [← (unionOverlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]; exact le_sup_left
  le_sup_right α β := by
    rw [← (unionOverlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]; exact le_sup_right
  sup_le α β γ h₁ h₂ := by
    rw [← (unionOverlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact sup_le ((unionOverlineOrderIso ι).symm.monotone h₁)
      ((unionOverlineOrderIso ι).symm.monotone h₂)

instance instOrderTopOverlineUnionSemiLattice (ι : Type*) [Nonempty ι] :
    OrderTop (OverlineUnionSemiLattice ι) where
  top :=
    ⟨{ toAntichain := ⊥
       ne_singleton_empty := (Order.Antichain.singleton_ne_bot _).symm
       ne_singletons := fun h ↦ by
         obtain ⟨i⟩ := ‹Nonempty ι›
         have hm : ({i} : Finset ι) ∈ (⊥ : Order.Antichain (Finset ι)) :=
           h ▸ (mem_singletonsAntichain_iff.mpr ⟨i, rfl⟩)
         exact hm }⟩
  le_top _ := overlineUnionSemiLattice_le_iff.mpr fun _ hb ↦ False.elim hb

/-- Evaluation of `(⊤ : OverlineUnionSemiLattice ι).val.toAntichain`. -/
@[simp] lemma overlineUnionSemiLattice_top_toAntichain (ι : Type*) [Nonempty ι] :
    (⊤ : OverlineUnionSemiLattice ι).val.toAntichain = ⊥ := by rfl

/-- Thin wrapper equipping `SynergyAntichain ι` with the vulnerable-information semi-lattice order
`(𝒮, ⪰)` (Section 5, line 416). -/
@[ext]
structure VulnerableSemiLattice (ι : Type*) [Fintype ι] where
  /-- Underlying synergy antichain in `𝒮`. -/
  val : SynergyAntichain ι

instance instPartialOrderVulnerableSemiLattice (ι : Type*) [Fintype ι] :
    PartialOrder (VulnerableSemiLattice ι) where
  le α β := Order.Antichain.dual α.val.toAntichain ≤ Order.Antichain.dual β.val.toAntichain
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := VulnerableSemiLattice.ext <|
    SynergyAntichain.ext <| Order.Antichain.dual.injective (le_antisymm h₁ h₂)

/-- Order characterization on `VulnerableSemiLattice ι`: `α ≤ β ↔ ∀ a ∈ α, ∃ b ∈ β, b ⊆ a`. -/
lemma vulnerableSemiLattice_le_iff {ι : Type*} [Fintype ι] {α β : VulnerableSemiLattice ι} :
    α ≤ β ↔ ∀ a ∈ α.val.toAntichain, ∃ b ∈ β.val.toAntichain, b ⊆ a := by
  change Order.Antichain.dual α.val.toAntichain ≤ Order.Antichain.dual β.val.toAntichain ↔ _
  rw [Order.Antichain.le_iff]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, hay⟩ := h (OrderDual.toDual a) ha
    exact ⟨OrderDual.ofDual y, hy, hay⟩
  · obtain ⟨b, hb, hbx⟩ := h (OrderDual.ofDual x) hx
    exact ⟨OrderDual.toDual b, hb, hbx⟩

instance instSemilatticeSupVulnerableSemiLattice (ι : Type*) [Fintype ι] :
    SemilatticeSup (VulnerableSemiLattice ι) where
  sup α β :=
    ⟨{ toAntichain := Order.Antichain.dual.symm
         (Order.Antichain.dual α.val.toAntichain ⊔ Order.Antichain.dual β.val.toAntichain)
       ne_bot := fun hbot ↦ α.val.ne_bot <| Order.Antichain.dual.injective <| by
         have hd : Order.Antichain.dual α.val.toAntichain ⊔
             Order.Antichain.dual β.val.toAntichain = ⊥ := by
           simpa using congrArg Order.Antichain.dual hbot
         simpa [Order.Antichain.dual_bot] using le_bot_iff.mp (hd ▸ le_sup_left)
       ne_singleton_univ := fun huniv ↦ by
         have hu : OrderDual.toDual (Finset.univ : Finset ι) ∈
             Order.Antichain.dual α.val.toAntichain ⊔ Order.Antichain.dual β.val.toAntichain := by
           have h' := congrArg Order.Antichain.dual huniv
           simp only [Equiv.apply_symm_apply, Order.Antichain.dual_singleton] at h'
           rw [h', Order.Antichain.mem_singleton_iff]
         rcases hu.1 with hα | hβ
         · exact ne_univ_of_mem_synergyAntichain α.val hα rfl
         · exact ne_univ_of_mem_synergyAntichain β.val hβ rfl }⟩
  le_sup_left α β := by
    change Order.Antichain.dual α.val.toAntichain ≤ Order.Antichain.dual (Order.Antichain.dual.symm
      (Order.Antichain.dual α.val.toAntichain ⊔ Order.Antichain.dual β.val.toAntichain))
    rw [Equiv.apply_symm_apply]; exact le_sup_left
  le_sup_right α β := by
    change Order.Antichain.dual β.val.toAntichain ≤ Order.Antichain.dual (Order.Antichain.dual.symm
      (Order.Antichain.dual α.val.toAntichain ⊔ Order.Antichain.dual β.val.toAntichain))
    rw [Equiv.apply_symm_apply]; exact le_sup_right
  sup_le α β γ h₁ h₂ := by
    change Order.Antichain.dual (Order.Antichain.dual.symm
      (Order.Antichain.dual α.val.toAntichain ⊔ Order.Antichain.dual β.val.toAntichain)) ≤ _
    rw [Equiv.apply_symm_apply]; exact sup_le h₁ h₂

instance instOrderTopVulnerableSemiLattice (ι : Type*) [Fintype ι] [Nonempty ι] :
    OrderTop (VulnerableSemiLattice ι) where
  top := ⟨topSynergyAntichain ι⟩
  le_top α := vulnerableSemiLattice_le_iff.mpr fun a _ ↦
    ⟨∅, by simp, Finset.empty_subset a⟩

/-- Evaluation of `(⊤ : VulnerableSemiLattice ι).val.toAntichain`. -/
@[simp] lemma vulnerableSemiLattice_top_toAntichain (ι : Type*) [Fintype ι] [Nonempty ι] :
    (⊤ : VulnerableSemiLattice ι).val.toAntichain = Order.Antichain.singleton ∅ := by
  exact topSynergyAntichain_toAntichain ι

/-- Nesting monotonicity of the vulnerable-information condition along `(𝒮, ⪰)`. -/
theorem satisfiesCondition_insuffSupersetTrue_mono {ι : Type*} [Fintype ι]
    {α β : VulnerableSemiLattice ι} (hαβ : α ≤ β) {f : ParthoodDist ι}
    (hf : satisfiesCondition .insuffSupersetTrue α.val.toAntichain f) :
    satisfiesCondition .insuffSupersetTrue β.val.toAntichain f := by
  rw [satisfiesCondition_insuffSupersetTrue_iff_exists] at hf ⊢
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hba⟩ := vulnerableSemiLattice_le_iff.mp hαβ a ha
  exact ⟨b, hb, f.of_subset_false hba hfa⟩

/-- Nesting monotonicity of vulnerable information `I_vul` for nonnegative atom weights along
`(𝒮, ⪰)` (Section 5, line 416). -/
theorem measureOfCondition_insuffSupersetTrue_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {atom : ParthoodDist ι → ℝ} (hatom : ∀ f : ParthoodDist ι, 0 ≤ atom f)
    {α β : VulnerableSemiLattice ι} (hαβ : α ≤ β) :
    measureOfCondition .insuffSupersetTrue atom α.val.toAntichain ≤
      measureOfCondition .insuffSupersetTrue atom β.val.toAntichain := by
  classical
  rw [measureOfCondition_eq, measureOfCondition_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_) (fun f _ _ ↦ hatom f)
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact satisfiesCondition_insuffSupersetTrue_mono hαβ hf

/-- Thin wrapper equipping `UnderlineSynergyAntichain ι` with the partner vulnerable semi-lattice
order `(𝒮̲, ⪯')` (Section 5, line 428). -/
@[ext]
structure UnderlineVulnerableSemiLattice (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying antichain in `𝒮̲`. -/
  val : UnderlineSynergyAntichain ι

instance instPartialOrderUnderlineVulnerableSemiLattice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PartialOrder (UnderlineVulnerableSemiLattice ι) where
  le α β := β.val.toAntichain ≤ α.val.toAntichain
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := UnderlineVulnerableSemiLattice.ext <|
    UnderlineSynergyAntichain.ext (le_antisymm h₂ h₁)

/-- Order characterization on `UnderlineVulnerableSemiLattice ι`:
`α ≤ β ↔ ∀ b ∈ β, ∃ a ∈ α, b ⊆ a`. -/
lemma underlineVulnerableSemiLattice_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : UnderlineVulnerableSemiLattice ι} :
    α ≤ β ↔ ∀ b ∈ β.val.toAntichain, ∃ a ∈ α.val.toAntichain, b ⊆ a := by
  exact Order.Antichain.le_iff

/-- Order isomorphism `(𝒮, ⪰) ≃o (𝒮̲, ⪯')` induced by `underlineSynergyDomainEquiv ι`
(Section 5, line 428). -/
def vulnerableUnderlineOrderIso (ι : Type*) [Fintype ι] [DecidableEq ι] :
    VulnerableSemiLattice ι ≃o UnderlineVulnerableSemiLattice ι where
  toFun α := ⟨underlineSynergyDomainEquiv ι α.val⟩
  invFun β := ⟨(underlineSynergyDomainEquiv ι).symm β.val⟩
  left_inv α := VulnerableSemiLattice.ext ((underlineSynergyDomainEquiv ι).left_inv α.val)
  right_inv β :=
    UnderlineVulnerableSemiLattice.ext ((underlineSynergyDomainEquiv ι).right_inv β.val)
  map_rel_iff' {α β} := by
    rw [underlineVulnerableSemiLattice_le_iff, vulnerableSemiLattice_le_iff]
    simp only [Equiv.coe_fn_mk, underlineSynergyDomainEquiv_apply]
    refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
    · by_contra hnb
      have hyex : ∃ y ∈ underlineAntichain β.val.toAntichain, a ⊆ y :=
        not_not.mp ((mem_nonSubsetsUpperSet_underlineAntichain β.val.toAntichain a).not.mpr hnb)
      obtain ⟨y, hy, hay⟩ := hyex
      obtain ⟨x, hx, hyx⟩ := h y hy
      exact ((mem_nonSubsetsUpperSet_underlineAntichain α.val.toAntichain a).mpr
        ⟨a, ha, Finset.Subset.refl a⟩) ⟨x, hx, hay.trans hyx⟩
    · have hnb : ¬ ∃ b ∈ β.val.toAntichain, b ⊆ y := hy.1
      have hna : ¬ ∃ a ∈ α.val.toAntichain, a ⊆ y := fun ⟨a, ha, hay⟩ ↦ by
        obtain ⟨b, hb, hba⟩ := h a ha; exact hnb ⟨b, hb, hba.trans hay⟩
      exact not_not.mp ((mem_nonSubsetsUpperSet_underlineAntichain α.val.toAntichain y).not.mpr hna)

instance instSemilatticeSupUnderlineVulnerableSemiLattice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SemilatticeSup (UnderlineVulnerableSemiLattice ι) where
  sup α β := vulnerableUnderlineOrderIso ι
    ((vulnerableUnderlineOrderIso ι).symm α ⊔ (vulnerableUnderlineOrderIso ι).symm β)
  le_sup_left α β := by
    rw [← (vulnerableUnderlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_left
  le_sup_right α β := by
    rw [← (vulnerableUnderlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_right
  sup_le α β γ h₁ h₂ := by
    rw [← (vulnerableUnderlineOrderIso ι).symm.le_iff_le, OrderIso.symm_apply_apply]
    exact sup_le ((vulnerableUnderlineOrderIso ι).symm.monotone h₁)
      ((vulnerableUnderlineOrderIso ι).symm.monotone h₂)

instance instOrderTopUnderlineVulnerableSemiLattice (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : OrderTop (UnderlineVulnerableSemiLattice ι) where
  top :=
    ⟨{ toAntichain := ⊥
       ne_complement_singletons := fun h ↦ by
         obtain ⟨i⟩ := ‹Nonempty ι›
         have hm : (Finset.univ \ {i} : Finset ι) ∈ (⊥ : Order.Antichain (Finset ι)) :=
           h ▸ (mem_complementSingletonsAntichain_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩)
         exact hm
       ne_singleton_univ := (Order.Antichain.singleton_ne_bot _).symm }⟩
  le_top _ := underlineVulnerableSemiLattice_le_iff.mpr fun _ hb ↦ False.elim hb

/-- Evaluation of `(⊤ : UnderlineVulnerableSemiLattice ι).val.toAntichain`. -/
@[simp] lemma underlineVulnerableSemiLattice_top_toAntichain (ι : Type*) [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    (⊤ : UnderlineVulnerableSemiLattice ι).val.toAntichain = ⊥ := by rfl

end SemiLattices

/-! ### Non-Lattice Witnesses on `Fin 2` (Section 5, lines 395 & 416) -/

section SemiLatticeWitnesses

/-- The weak-synergy order `α ⪯' β` restricted to `RedundancyAntichain ι`. -/
def redundancyWeakSynergyLe {ι : Type*} (α β : RedundancyAntichain ι) : Prop :=
  ∀ b ∈ β.toAntichain, ∃ a ∈ α.toAntichain, b ⊆ a

/-- The union-information semi-lattice order `α ≤_{∪} β` (`α ⪰' β`, Section 5, line 395). -/
def redundancyUnionOrderLe {ι : Type*} (α β : RedundancyAntichain ι) : Prop :=
  redundancyWeakSynergyLe β α

/-- The redundancy order `α ⪯ β` restricted to `SynergyAntichain ι`. -/
def synergyRedundancyLe {ι : Type*} [Fintype ι] (α β : SynergyAntichain ι) : Prop :=
  ∀ b ∈ β.toAntichain, ∃ a ∈ α.toAntichain, a ⊆ b

/-- The vulnerable-information semi-lattice order `α ≤_{vul} β` (`α ⪰ β`, line 416). -/
def synergyVulnerableOrderLe {ι : Type*} [Fintype ι] (α β : SynergyAntichain ι) : Prop :=
  synergyRedundancyLe β α

/-- Singleton redundancy antichain `{{i}}` on `Fin 2`. -/
def singletonRedundancyFin2 (i : Fin 2) : RedundancyAntichain (Fin 2) :=
  ⟨Order.Antichain.singleton {i}, by simp, fun h ↦ by
    have := congrArg (fun x : Order.Antichain (Finset (Fin 2)) ↦ ({i} : Finset (Fin 2)) ∈ x) h
    simp at this⟩

private lemma singleton_ne_univ_fin2 (i : Fin 2) : ({i} : Finset (Fin 2)) ≠ Finset.univ := by
  revert i; decide

private lemma singleton_subset_fin2_eq (i : Fin 2) (b : Finset (Fin 2)) (h : {i} ⊆ b) :
    b = {i} ∨ b = Finset.univ := by
  revert i b h; decide

/-- Singleton synergy antichain `{{i}}` on `Fin 2`. -/
def singletonSynergyFin2 (i : Fin 2) : SynergyAntichain (Fin 2) :=
  ⟨Order.Antichain.singleton {i}, by simp, fun h ↦
    singleton_ne_univ_fin2 i (Order.Antichain.singleton_injective h)⟩

/-- `singletonRedundancyFin2 i` has underlying antichain `Order.Antichain.singleton {i}`. -/
@[simp] lemma singletonRedundancyFin2_toAntichain (i : Fin 2) :
    (singletonRedundancyFin2 i).toAntichain = Order.Antichain.singleton {i} := by rfl

/-- `singletonSynergyFin2 i` has underlying antichain `Order.Antichain.singleton {i}`. -/
@[simp] lemma singletonSynergyFin2_toAntichain (i : Fin 2) :
    (singletonSynergyFin2 i).toAntichain = Order.Antichain.singleton {i} := by rfl

/-- For `n = 2`, both `{{0}}` and `{{1}}` are minimal in `(RedundancyAntichain (Fin 2), ⪰')`. -/
theorem minimal_singletons_redundancyUnionOrder_fin2 (i : Fin 2) :
    ∀ α : RedundancyAntichain (Fin 2),
      redundancyUnionOrderLe α (singletonRedundancyFin2 i) →
        α = singletonRedundancyFin2 i := by
  intro α hα
  apply RedundancyAntichain.ext; ext b
  simp only [singletonRedundancyFin2_toAntichain, Order.Antichain.mem_singleton_iff]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨_, hmem, hsub⟩ := hα b hb
    simp only [singletonRedundancyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at hmem
    subst hmem
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact False.elim ((nonempty_of_mem_redundancyAntichain α hb).ne_empty rfl)
    · rfl
  · subst hb
    obtain ⟨c, hc⟩ := set_nonempty_of_redundancyAntichain α
    obtain ⟨_, hmem, hsub⟩ := hα c hc
    simp only [singletonRedundancyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at hmem
    subst hmem
    rcases Finset.subset_singleton_iff.mp hsub with rfl | hce
    · exact False.elim ((nonempty_of_mem_redundancyAntichain α hc).ne_empty rfl)
    · exact hce ▸ hc

/-- In `UnionSemiLattice (Fin 2)`, `{{0}}` and `{{1}}` have no common lower bound (hence
`UnionSemiLattice (Fin 2)` is a join-semilattice that fails to be a lattice). -/
theorem not_exists_lower_bound_unionSemiLattice_fin2 :
    ¬ ∃ lb : UnionSemiLattice (Fin 2),
      lb ≤ ⟨singletonRedundancyFin2 0⟩ ∧ lb ≤ ⟨singletonRedundancyFin2 1⟩ := by
  rintro ⟨lb, h0, h1⟩
  obtain ⟨c, hc⟩ := set_nonempty_of_redundancyAntichain lb.val
  obtain ⟨_, h0mem, hc0⟩ := unionSemiLattice_le_iff.mp h0 c hc
  obtain ⟨_, h1mem, hc1⟩ := unionSemiLattice_le_iff.mp h1 c hc
  simp only [singletonRedundancyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at h0mem h1mem
  subst h0mem h1mem
  have hce : c = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hxc
    have hx0 := Finset.mem_singleton.mp (hc0 hxc)
    have hx1 := Finset.mem_singleton.mp (hc1 hxc)
    rw [hx0] at hx1; cases hx1
  exact (nonempty_of_mem_redundancyAntichain lb.val (hce ▸ hc)).ne_empty rfl

/-- `(RedundancyAntichain (Fin 2), ⪰')` has no `OrderBot`: `{{0}}` and `{{1}}` have no common
lower bound in `RedundancyAntichain (Fin 2)` (because `{∅} ∉ 𝒜`). -/
theorem not_exists_bot_redundancyUnionOrder_fin2 :
    ¬ ∃ bot : RedundancyAntichain (Fin 2),
      ∀ α : RedundancyAntichain (Fin 2), redundancyUnionOrderLe bot α := fun ⟨bot, hbot⟩ ↦
  not_exists_lower_bound_unionSemiLattice_fin2
    ⟨⟨bot⟩, unionSemiLattice_le_iff.mpr (hbot _), unionSemiLattice_le_iff.mpr (hbot _)⟩

/-- For `n = 2`, both `{{0}}` and `{{1}}` are minimal in `(SynergyAntichain (Fin 2), ⪰)`. -/
theorem minimal_singletons_synergyVulnerableOrder_fin2 (i : Fin 2) :
    ∀ α : SynergyAntichain (Fin 2),
      synergyVulnerableOrderLe α (singletonSynergyFin2 i) →
        α = singletonSynergyFin2 i := by
  intro α hα
  apply SynergyAntichain.ext; ext b
  simp only [singletonSynergyFin2_toAntichain, Order.Antichain.mem_singleton_iff]
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨_, hmem, hsub⟩ := hα b hb
    simp only [singletonSynergyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at hmem
    subst hmem
    rcases singleton_subset_fin2_eq i b hsub with rfl | rfl
    · rfl
    · exact False.elim (ne_univ_of_mem_synergyAntichain α hb rfl)
  · subst hb
    obtain ⟨c, hc⟩ := set_nonempty_of_synergyAntichain α
    obtain ⟨_, hmem, hsub⟩ := hα c hc
    simp only [singletonSynergyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at hmem
    subst hmem
    rcases singleton_subset_fin2_eq i c hsub with rfl | rfl
    · exact hc
    · exact False.elim (ne_univ_of_mem_synergyAntichain α hc rfl)

/-- In `VulnerableSemiLattice (Fin 2)`, `{{0}}` and `{{1}}` have no common lower bound (hence
`VulnerableSemiLattice (Fin 2)` is a join-semilattice that fails to be a lattice). -/
theorem not_exists_lower_bound_vulnerableSemiLattice_fin2 :
    ¬ ∃ lb : VulnerableSemiLattice (Fin 2),
      lb ≤ ⟨singletonSynergyFin2 0⟩ ∧ lb ≤ ⟨singletonSynergyFin2 1⟩ := by
  rintro ⟨lb, h0, h1⟩
  obtain ⟨c, hc⟩ := set_nonempty_of_synergyAntichain lb.val
  obtain ⟨_, h0mem, h0c⟩ := vulnerableSemiLattice_le_iff.mp h0 c hc
  obtain ⟨_, h1mem, h1c⟩ := vulnerableSemiLattice_le_iff.mp h1 c hc
  simp only [singletonSynergyFin2_toAntichain, Order.Antichain.mem_singleton_iff] at h0mem h1mem
  subst h0mem h1mem
  have hcu : c = Finset.univ := by
    ext x; match x with
    | 0 => simpa using h0c (Finset.mem_singleton_self 0)
    | 1 => simpa using h1c (Finset.mem_singleton_self 1)
  exact ne_univ_of_mem_synergyAntichain lb.val hc hcu

/-- `(SynergyAntichain (Fin 2), ⪰)` has no `OrderBot`: `{{0}}` and `{{1}}` have no common lower
bound in `SynergyAntichain (Fin 2)` (because `{{0, 1}} ∉ 𝒮`). -/
theorem not_exists_bot_synergyVulnerableOrder_fin2 :
    ¬ ∃ bot : SynergyAntichain (Fin 2),
      ∀ α : SynergyAntichain (Fin 2), synergyVulnerableOrderLe bot α := fun ⟨bot, hbot⟩ ↦
  not_exists_lower_bound_vulnerableSemiLattice_fin2
    ⟨⟨bot⟩, vulnerableSemiLattice_le_iff.mpr (hbot _), vulnerableSemiLattice_le_iff.mpr (hbot _)⟩

end SemiLatticeWitnesses

/-! ### Existence and Uniqueness of Atom Reconstruction for All 6 Remaining Base-Concepts -/

section BaseConceptInversions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma sum_eq_weakSynergy_top (atom : ParthoodDist ι → ℝ) :
    ∑ f : ParthoodDist ι, atom f = weakSynergyOfAntichain atom (topSynergyAntichain ι) := by
  classical
  rw [weakSynergyOfAntichain_eq_sum_mem]; congr 1; ext f
  simp [topSynergyAntichain]

private lemma sum_eq_redundancy_top (atom : ParthoodDist ι → ℝ) :
    ∑ f : ParthoodDist ι, atom f = redundancyOfAntichain atom (topRedundancyAntichain ι) := by
  classical
  rw [redundancyOfAntichain_eq_sum_mem]; congr 1; ext f
  simp [topRedundancyAntichain]

private lemma measureOfCondition_insuffSubsetFalse_top (atom : ParthoodDist ι → ℝ) :
    measureOfCondition .insuffSubsetFalse atom (topRedundancyAntichain ι).toAntichain =
      ∑ f : ParthoodDist ι, atom f := by
  classical
  rw [measureOfCondition_eq]; congr 1; ext f
  simp [satisfiesCondition_insuffSubsetFalse_iff_exists, topRedundancyAntichain]

private lemma measureOfCondition_insuffSupersetTrue_top (atom : ParthoodDist ι → ℝ) :
    measureOfCondition .insuffSupersetTrue atom (topSynergyAntichain ι).toAntichain =
      ∑ f : ParthoodDist ι, atom f := by
  classical
  rw [measureOfCondition_eq]; congr 1; ext f
  simp [satisfiesCondition_insuffSupersetTrue_iff_exists, topSynergyAntichain]

/-- Atom reconstruction from the redundancy partner `I̲_∩ : 𝒮 → ℝ` (Section 5, Equation 40). -/
noncomputable def atomsOfUnderlineRedundancy (I_ur : SynergyAntichain ι → ℝ) :
    ParthoodDist ι → ℝ :=
  atomsOfRedundancy fun α : RedundancyAntichain ι ↦ I_ur (underlineRedundancyDomainEquiv ι α)

/-- Existence: `atomsOfUnderlineRedundancy I_ur` recovers `I_ur` at every `β ∈ 𝒮`. -/
theorem measureOfCondition_necSubsetFalse_atomsOfUnderlineRedundancy
    (I_ur : SynergyAntichain ι → ℝ) (β : SynergyAntichain ι) :
    measureOfCondition .necSubsetFalse (atomsOfUnderlineRedundancy I_ur) β.toAntichain =
      I_ur β := by
  let α : RedundancyAntichain ι := (underlineRedundancyDomainEquiv ι).symm β
  have hβ : β.toAntichain = underlineAntichain α.toAntichain := by simp [α]
  rw [hβ, measureOfCondition_necSubsetFalse_underline,
    measureOfCondition_suffSupersetTrue_eq_redundancy, atomsOfUnderlineRedundancy,
    redundancyOfAntichain_atomsOfRedundancy, (underlineRedundancyDomainEquiv ι).apply_symm_apply]

/-- Uniqueness: any atom weights inducing `I_ur` on `𝒮` equal `atomsOfUnderlineRedundancy I_ur`. -/
theorem atomsOfUnderlineRedundancy_unique {I_ur : SynergyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ β : SynergyAntichain ι,
      measureOfCondition .necSubsetFalse atom β.toAntichain = I_ur β) :
    atom = atomsOfUnderlineRedundancy I_ur := by
  refine atomsOfRedundancy_unique fun α ↦ ?_
  rw [← measureOfCondition_suffSupersetTrue_eq_redundancy,
    ← measureOfCondition_necSubsetFalse_underline]
  simpa using h (underlineRedundancyDomainEquiv ι α)

/-- Atom reconstruction from the weak synergy partner `Ī_ws : 𝒜 → ℝ` (Section 5, Equation 42). -/
noncomputable def atomsOfOverlineWeakSynergy (I_ows : RedundancyAntichain ι → ℝ) :
    ParthoodDist ι → ℝ :=
  atomsOfWeakSynergy fun β : SynergyAntichain ι ↦ I_ows (overlineSynergyDomainEquiv ι β)

/-- Existence: `atomsOfOverlineWeakSynergy I_ows` recovers `I_ows` at every `α ∈ 𝒜`. -/
theorem measureOfCondition_necSupersetTrue_atomsOfOverlineWeakSynergy
    (I_ows : RedundancyAntichain ι → ℝ) (α : RedundancyAntichain ι) :
    measureOfCondition .necSupersetTrue (atomsOfOverlineWeakSynergy I_ows) α.toAntichain =
      I_ows α := by
  let β : SynergyAntichain ι := (overlineSynergyDomainEquiv ι).symm α
  have hα : α.toAntichain = overlineAntichain β.toAntichain := by simp [β]
  rw [hα, measureOfCondition_necSupersetTrue_overline,
    measureOfCondition_suffSubsetFalse_eq_weakSynergy, atomsOfOverlineWeakSynergy,
    weakSynergyOfAntichain_atomsOfWeakSynergy, (overlineSynergyDomainEquiv ι).apply_symm_apply]

/-- Uniqueness: any atom weights inducing `I_ows` on `𝒜` equal
`atomsOfOverlineWeakSynergy I_ows`. -/
theorem atomsOfOverlineWeakSynergy_unique {I_ows : RedundancyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ α : RedundancyAntichain ι,
      measureOfCondition .necSupersetTrue atom α.toAntichain = I_ows α) :
    atom = atomsOfOverlineWeakSynergy I_ows := by
  refine atomsOfWeakSynergy_unique fun β ↦ ?_
  rw [← measureOfCondition_suffSubsetFalse_eq_weakSynergy,
    ← measureOfCondition_necSupersetTrue_overline]
  simpa using h (overlineSynergyDomainEquiv ι β)

private noncomputable def weakSynergyOfUnion (I_u : RedundancyAntichain ι → ℝ)
    (β : SynergyAntichain ι) : ℝ := by
  classical
  exact if h : β.toAntichain = Order.Antichain.singleton ∅ then
    I_u (topRedundancyAntichain ι)
  else
    I_u (topRedundancyAntichain ι) - I_u ⟨β.toAntichain, β.ne_bot, h⟩

/-- Atom reconstruction from union information `I_∪ : 𝒜 → ℝ` via the equivalence transformation
`I_ws*(β) := I([n]) - I_∪(β)` (Section 5, Equation 44). -/
noncomputable def atomsOfUnion (I_u : RedundancyAntichain ι → ℝ) : ParthoodDist ι → ℝ :=
  atomsOfWeakSynergy (weakSynergyOfUnion I_u)

/-- Existence: `atomsOfUnion I_u` recovers `I_u` at every `α ∈ 𝒜` (Equation 44). -/
theorem measureOfCondition_insuffSubsetFalse_atomsOfUnion (I_u : RedundancyAntichain ι → ℝ)
    (α : RedundancyAntichain ι) :
    measureOfCondition .insuffSubsetFalse (atomsOfUnion I_u) α.toAntichain = I_u α := by
  classical
  have hsum : ∑ f : ParthoodDist ι, atomsOfUnion I_u f = I_u (topRedundancyAntichain ι) := by
    rw [sum_eq_weakSynergy_top, atomsOfUnion, weakSynergyOfAntichain_atomsOfWeakSynergy,
      weakSynergyOfUnion]
    simp [topSynergyAntichain]
  by_cases htop : α.toAntichain = Order.Antichain.singleton Finset.univ
  · have hα : α = topRedundancyAntichain ι := RedundancyAntichain.ext htop
    rw [hα, measureOfCondition_insuffSubsetFalse_top, hsum]
  · rw [measureOfCondition_insuffSubsetFalse_eq_sub_weakSynergyOfAntichain _ α htop, hsum,
      atomsOfUnion, weakSynergyOfAntichain_atomsOfWeakSynergy, weakSynergyOfUnion]
    simp [α.ne_singleton_empty]

/-- Uniqueness: any atom weights inducing `I_u` on `𝒜` equal `atomsOfUnion I_u`. -/
theorem atomsOfUnion_unique {I_u : RedundancyAntichain ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : ∀ α : RedundancyAntichain ι,
      measureOfCondition .insuffSubsetFalse atom α.toAntichain = I_u α) :
    atom = atomsOfUnion I_u := by
  classical
  refine atomsOfWeakSynergy_unique fun β ↦ ?_
  have hsum : ∑ f : ParthoodDist ι, atom f = I_u (topRedundancyAntichain ι) := by
    rw [← measureOfCondition_insuffSubsetFalse_top, h]
  rw [weakSynergyOfUnion]
  split_ifs with h0
  · have hβ : β = topSynergyAntichain ι := SynergyAntichain.ext h0
    rw [hβ, ← sum_eq_weakSynergy_top, hsum]
  · let α : RedundancyAntichain ι := ⟨β.toAntichain, β.ne_bot, h0⟩
    have hcomp := measureOfCondition_insuffSubsetFalse_add_suffSubsetFalse atom β.toAntichain
    rw [measureOfCondition_suffSubsetFalse_eq_weakSynergy, hsum] at hcomp
    have hα : measureOfCondition .insuffSubsetFalse atom β.toAntichain = I_u α := h α
    linarith

/-- Atom reconstruction from the union partner `Ī_∪ : 𝒜̄ → ℝ` (Section 5, line 403). -/
noncomputable def atomsOfOverlineUnion (I_ou : OverlineRedundancyAntichain ι → ℝ) :
    ParthoodDist ι → ℝ :=
  atomsOfUnion fun α : RedundancyAntichain ι ↦ I_ou (overlineRedundancyDomainEquiv ι α)

/-- Existence: `atomsOfOverlineUnion I_ou` recovers `I_ou` at every `β ∈ 𝒜̄`. -/
theorem measureOfCondition_unnecSupersetTrue_atomsOfOverlineUnion
    (I_ou : OverlineRedundancyAntichain ι → ℝ) (β : OverlineRedundancyAntichain ι) :
    measureOfCondition .unnecSupersetTrue (atomsOfOverlineUnion I_ou) β.toAntichain =
      I_ou β := by
  let α : RedundancyAntichain ι := (overlineRedundancyDomainEquiv ι).symm β
  have hβ : β.toAntichain = overlineAntichain α.toAntichain := by simp [α]
  rw [hβ, measureOfCondition_unnecSupersetTrue_overline, atomsOfOverlineUnion,
    measureOfCondition_insuffSubsetFalse_atomsOfUnion,
    (overlineRedundancyDomainEquiv ι).apply_symm_apply]

/-- Uniqueness: any atom weights inducing `I_ou` on `𝒜̄` equal `atomsOfOverlineUnion I_ou`. -/
theorem atomsOfOverlineUnion_unique {I_ou : OverlineRedundancyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ β : OverlineRedundancyAntichain ι,
      measureOfCondition .unnecSupersetTrue atom β.toAntichain = I_ou β) :
    atom = atomsOfOverlineUnion I_ou := by
  refine atomsOfUnion_unique fun α ↦ ?_
  rw [← measureOfCondition_unnecSupersetTrue_overline]
  simpa using h (overlineRedundancyDomainEquiv ι α)

private noncomputable def redundancyOfVulnerable (I_v : SynergyAntichain ι → ℝ)
    (α : RedundancyAntichain ι) : ℝ := by
  classical
  exact if h : α.toAntichain = Order.Antichain.singleton Finset.univ then
    I_v (topSynergyAntichain ι)
  else
    I_v (topSynergyAntichain ι) - I_v ⟨α.toAntichain, α.ne_bot, h⟩

/-- Atom reconstruction from vulnerable information `I_vul : 𝒮 → ℝ` via the equivalence
transformation `I_∩*(α) := I([n]) - I_vul(α)` (Section 5, Equation 47). -/
noncomputable def atomsOfVulnerable (I_v : SynergyAntichain ι → ℝ) : ParthoodDist ι → ℝ :=
  atomsOfRedundancy (redundancyOfVulnerable I_v)

/-- Existence: `atomsOfVulnerable I_v` recovers `I_v` at every `β ∈ 𝒮` (Equation 47). -/
theorem measureOfCondition_insuffSupersetTrue_atomsOfVulnerable (I_v : SynergyAntichain ι → ℝ)
    (β : SynergyAntichain ι) :
    measureOfCondition .insuffSupersetTrue (atomsOfVulnerable I_v) β.toAntichain = I_v β := by
  classical
  have hsum : ∑ f : ParthoodDist ι, atomsOfVulnerable I_v f = I_v (topSynergyAntichain ι) := by
    rw [sum_eq_redundancy_top, atomsOfVulnerable, redundancyOfAntichain_atomsOfRedundancy,
      redundancyOfVulnerable]
    simp [topRedundancyAntichain]
  by_cases htop : β.toAntichain = Order.Antichain.singleton ∅
  · have hβ : β = topSynergyAntichain ι := SynergyAntichain.ext htop
    rw [hβ, measureOfCondition_insuffSupersetTrue_top, hsum]
  · rw [measureOfCondition_insuffSupersetTrue_eq_sub_redundancyOfAntichain _ β htop, hsum,
      atomsOfVulnerable, redundancyOfAntichain_atomsOfRedundancy, redundancyOfVulnerable]
    simp [β.ne_singleton_univ]

/-- Uniqueness: any atom weights inducing `I_v` on `𝒮` equal `atomsOfVulnerable I_v`. -/
theorem atomsOfVulnerable_unique {I_v : SynergyAntichain ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : ∀ β : SynergyAntichain ι,
      measureOfCondition .insuffSupersetTrue atom β.toAntichain = I_v β) :
    atom = atomsOfVulnerable I_v := by
  classical
  refine atomsOfRedundancy_unique fun α ↦ ?_
  have hsum : ∑ f : ParthoodDist ι, atom f = I_v (topSynergyAntichain ι) := by
    rw [← measureOfCondition_insuffSupersetTrue_top, h]
  rw [redundancyOfVulnerable]
  split_ifs with hu
  · have hα : α = topRedundancyAntichain ι := RedundancyAntichain.ext hu
    rw [hα, ← sum_eq_redundancy_top, hsum]
  · let β : SynergyAntichain ι := ⟨α.toAntichain, α.ne_bot, hu⟩
    have hcomp := measureOfCondition_insuffSupersetTrue_add_suffSupersetTrue atom α.toAntichain
    rw [measureOfCondition_suffSupersetTrue_eq_redundancy, hsum] at hcomp
    have hβ : measureOfCondition .insuffSupersetTrue atom α.toAntichain = I_v β := h β
    linarith

/-- Atom reconstruction from the vulnerable partner `I̲_vul : 𝒮̲ → ℝ` (Section 5, line 428). -/
noncomputable def atomsOfUnderlineVulnerable (I_uv : UnderlineSynergyAntichain ι → ℝ) :
    ParthoodDist ι → ℝ :=
  atomsOfVulnerable fun β : SynergyAntichain ι ↦ I_uv (underlineSynergyDomainEquiv ι β)

/-- Existence: `atomsOfUnderlineVulnerable I_uv` recovers `I_uv` at every `α ∈ 𝒮̲`. -/
theorem measureOfCondition_unnecSubsetFalse_atomsOfUnderlineVulnerable
    (I_uv : UnderlineSynergyAntichain ι → ℝ) (α : UnderlineSynergyAntichain ι) :
    measureOfCondition .unnecSubsetFalse (atomsOfUnderlineVulnerable I_uv) α.toAntichain =
      I_uv α := by
  let β : SynergyAntichain ι := (underlineSynergyDomainEquiv ι).symm α
  have hα : α.toAntichain = underlineAntichain β.toAntichain := by simp [β]
  rw [hα, measureOfCondition_unnecSubsetFalse_underline, atomsOfUnderlineVulnerable,
    measureOfCondition_insuffSupersetTrue_atomsOfVulnerable,
    (underlineSynergyDomainEquiv ι).apply_symm_apply]

/-- Uniqueness: any atom weights inducing `I_uv` on `𝒮̲` equal
`atomsOfUnderlineVulnerable I_uv`. -/
theorem atomsOfUnderlineVulnerable_unique {I_uv : UnderlineSynergyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ α : UnderlineSynergyAntichain ι,
      measureOfCondition .unnecSubsetFalse atom α.toAntichain = I_uv α) :
    atom = atomsOfUnderlineVulnerable I_uv := by
  refine atomsOfVulnerable_unique fun β ↦ ?_
  rw [← measureOfCondition_unnecSubsetFalse_underline]
  simpa using h (underlineSynergyDomainEquiv ι β)

end BaseConceptInversions

end

end Papers.arxiv_2306_00734
