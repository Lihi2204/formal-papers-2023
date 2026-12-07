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

public import Papers.arxiv_2306_00734.Parthood

/-!
# Logical Organization of PID Base-Concepts and Partner Measures

This module formalizes Section 4 (`sec:babel_to_boole:logical_organization`) and Appendix
Section 7.1 (`sec:babel_to_boole:proof_partner_inverses`) of Gutknecht, Makkeh, and Wibral
(`arXiv:2306.00734v2`).

## Main declarations

- `IsPartnerMeasure`, `IsPartnerMeasure.refl`, `IsPartnerMeasure.symm`, `IsPartnerMeasure.trans`:
  partner measures related by a bijection between antichain domains (Definition 2).
- `nonSubsetsUpperSet`, `overlineAntichain`, `nonSupersetsLowerSet`, `underlineAntichain`:
  partner antichain mappings `α ↦ ᾱ` and `α ↦ α̲` (Equations 28–29).
- `mem_nonSubsetsUpperSet_underlineAntichain`, `mem_nonSupersetsLowerSet_overlineAntichain`,
  `overline_underlineAntichain`, `underline_overlineAntichain`, `partnerAntichainEquiv`:
  mutual inverse theorem for `α ↦ ᾱ` and `α ↦ α̲` (Appendix Section 7.1, Equations 53–54) and
  explicit `n = 2` (`Fin 2`) verification of all 6 rows of Figure 5.
- `ParthoodCondition`, `satisfiesCondition`, `measureOfCondition`: the 16 logical conditions
  (Equations 30–37), exact characterizations of all 8 trivial conditions (including boundary
  cases `∅`, `{∅}`, `{[n]}`), the 4 partner identities, and the 4 complementarity identities.
- `uniqueInfoCondition`, `uniqueInfoMeasure`, `underlineUniqueInfoCondition`,
  `underlineUniqueInfoMeasure`: unique information and its partner measure (Equations 38–39).

## Source correspondence

- `main.tex`, Section 4 (`sec:babel_to_boole:logical_organization`,
  lines 263–369, Definition 2, Figures 5–6, Equations 26–39) and Appendix Section 7.1
  (`sec:babel_to_boole:proof_partner_inverses`, lines 498–513, Equations 53–54).

## Formalization Notes

None in Section 4 or Appendix Section 7.1.
-/

namespace Papers.arxiv_2306_00734

open Finset

@[expose] public section

/-! ### Partner Measures (Definition 2) -/

section PartnerMeasure

/-- Two information measures `I₁ : D₁ → ℝ` and `I₂ : D₂ → ℝ` on antichain domains `D₁, D₂` are
partner measures if there exists `ϕ : D₁ ≃ D₂` with `I₁ α = I₂ (ϕ α)` for all `α` (Definition 2). -/
def IsPartnerMeasure {D₁ D₂ : Type*} (I₁ : D₁ → ℝ) (I₂ : D₂ → ℝ) : Prop :=
  ∃ ϕ : D₁ ≃ D₂, ∀ α : D₁, I₁ α = I₂ (ϕ α)

/-- Constructor for `IsPartnerMeasure` from an explicit equivalence `ϕ : D₁ ≃ D₂`. -/
theorem IsPartnerMeasure.of_equiv {D₁ D₂ : Type*} {I₁ : D₁ → ℝ} {I₂ : D₂ → ℝ}
    (ϕ : D₁ ≃ D₂) (h : ∀ α : D₁, I₁ α = I₂ (ϕ α)) : IsPartnerMeasure I₁ I₂ :=
  ⟨ϕ, h⟩

/-- Every information measure is a partner measure of itself. -/
theorem IsPartnerMeasure.refl {D : Type*} (I : D → ℝ) : IsPartnerMeasure I I :=
  ⟨Equiv.refl D, fun _ ↦ rfl⟩

/-- The partner-measure relation is symmetric. -/
theorem IsPartnerMeasure.symm {D₁ D₂ : Type*} {I₁ : D₁ → ℝ} {I₂ : D₂ → ℝ}
    (h : IsPartnerMeasure I₁ I₂) : IsPartnerMeasure I₂ I₁ := by
  obtain ⟨ϕ, hϕ⟩ := h
  exact ⟨ϕ.symm, fun β ↦ by rw [hϕ, ϕ.apply_symm_apply]⟩

/-- The partner-measure relation is transitive. -/
theorem IsPartnerMeasure.trans {D₁ D₂ D₃ : Type*} {I₁ : D₁ → ℝ} {I₂ : D₂ → ℝ} {I₃ : D₃ → ℝ}
    (h₁₂ : IsPartnerMeasure I₁ I₂) (h₂₃ : IsPartnerMeasure I₂ I₃) :
    IsPartnerMeasure I₁ I₃ := by
  obtain ⟨ϕ, hϕ⟩ := h₁₂
  obtain ⟨ψ, hψ⟩ := h₂₃
  exact ⟨ϕ.trans ψ, fun α ↦ by simp [hϕ, hψ]⟩

end PartnerMeasure

/-! ### Partner Antichain Mappings `α ↦ ᾱ` and `α ↦ α̲` (Equations 28–29 & Section 7.1) -/

section PartnerAntichain

/-- Upper set `{ b : Finset ι | ¬ ∃ a ∈ α, b ⊆ a }` of non-subsets of elements of `α`. -/
def nonSubsetsUpperSet {ι : Type*} (α : Order.Antichain (Finset ι)) : UpperSet (Finset ι) where
  carrier := { b : Finset ι | ¬ ∃ a ∈ α, b ⊆ a }
  upper' _ _ hbb hb := fun ⟨a, ha, h₂⟩ ↦ hb ⟨a, ha, hbb.trans h₂⟩

/-- Membership criterion for `nonSubsetsUpperSet α`. -/
@[simp] lemma mem_nonSubsetsUpperSet_iff {ι : Type*} {α : Order.Antichain (Finset ι)}
    {b : Finset ι} : b ∈ nonSubsetsUpperSet α ↔ ¬ ∃ a ∈ α, b ⊆ a := Iff.rfl

/-- Upper partner antichain `ᾱ` (Equation 28): `⊆`-minimal non-subsets of elements of `α`. -/
def overlineAntichain {ι : Type*} (α : Order.Antichain (Finset ι)) :
    Order.Antichain (Finset ι) :=
  (nonSubsetsUpperSet α).minimalAntichain

/-- Membership criterion for `overlineAntichain α`. -/
@[simp] lemma mem_overlineAntichain_iff {ι : Type*} {α : Order.Antichain (Finset ι)}
    {b : Finset ι} :
    b ∈ overlineAntichain α ↔ Minimal (fun x : Finset ι ↦ ¬ ∃ a ∈ α, x ⊆ a) b := Iff.rfl

/-- Lower set `{ b : Finset ι | ¬ ∃ a ∈ α, a ⊆ b }` of non-supersets of elements of `α`. -/
def nonSupersetsLowerSet {ι : Type*} (α : Order.Antichain (Finset ι)) : LowerSet (Finset ι) where
  carrier := { b : Finset ι | ¬ ∃ a ∈ α, a ⊆ b }
  lower' _ _ hbb hb := fun ⟨a, ha, h₁⟩ ↦ hb ⟨a, ha, h₁.trans hbb⟩

/-- Membership criterion for `nonSupersetsLowerSet α`. -/
@[simp] lemma mem_nonSupersetsLowerSet_iff {ι : Type*} {α : Order.Antichain (Finset ι)}
    {b : Finset ι} : b ∈ nonSupersetsLowerSet α ↔ ¬ ∃ a ∈ α, a ⊆ b := Iff.rfl

/-- Lower partner antichain `α̲` (Equation 29): `⊆`-maximal non-supersets of elements of `α`. -/
def underlineAntichain {ι : Type*} (α : Order.Antichain (Finset ι)) :
    Order.Antichain (Finset ι) :=
  (nonSupersetsLowerSet α).maximalAntichain

/-- Membership criterion for `underlineAntichain α`. -/
@[simp] lemma mem_underlineAntichain_iff {ι : Type*} {α : Order.Antichain (Finset ι)}
    {b : Finset ι} :
    b ∈ underlineAntichain α ↔ Maximal (fun x : Finset ι ↦ ¬ ∃ a ∈ α, a ⊆ x) b := Iff.rfl

/-- Equation 53 (Appendix Section 7.1): non-subsets of `α̲` are supersets of `α`. -/
theorem mem_nonSubsetsUpperSet_underlineAntichain {ι : Type*} [Finite ι]
    (α : Order.Antichain (Finset ι)) (b : Finset ι) :
    (¬ ∃ u ∈ underlineAntichain α, b ⊆ u) ↔ (∃ a ∈ α, a ⊆ b) := by
  refine ⟨fun hnu ↦ ?_, fun ⟨a, ha, hab⟩ ⟨u, hu, hbu⟩ ↦ hu.1 ⟨a, ha, hab.trans hbu⟩⟩
  by_contra hna
  let _ := Fintype.ofFinite ι
  classical
  let S : Finset (Finset ι) :=
    Finset.univ.filter fun u : Finset ι ↦ b ⊆ u ∧ ¬ ∃ a ∈ α, a ⊆ u
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.Subset.refl b, hna⟩
  obtain ⟨u, huS, huMax⟩ := Finset.exists_max_image S Finset.card ⟨b, hbS⟩
  obtain ⟨_, hbu, huNot⟩ := Finset.mem_filter.mp huS
  refine hnu ⟨u, ?_, hbu⟩
  rw [mem_underlineAntichain_iff, Maximal]
  refine ⟨huNot, fun v hv huv ↦ ?_⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbu.trans huv, hv⟩
  exact (Finset.eq_of_subset_of_card_le huv (huMax v hvS)).symm.subset

/-- Dual of Equation 53: non-supersets of `ᾱ` are subsets of `α`. -/
theorem mem_nonSupersetsLowerSet_overlineAntichain {ι : Type*}
    (α : Order.Antichain (Finset ι)) (b : Finset ι) :
    (¬ ∃ o ∈ overlineAntichain α, o ⊆ b) ↔ (∃ a ∈ α, b ⊆ a) := by
  have huc : b ∈ upperClosure ((nonSubsetsUpperSet α).minimalAntichain : Set (Finset ι)) ↔
      b ∈ nonSubsetsUpperSet α := by
    rw [(nonSubsetsUpperSet α).upperClosure_minimalAntichain]
  rw [mem_upperClosure] at huc
  exact huc.not.trans not_not

/-- Equation 54 (Appendix Section 7.1): `overlineAntichain (underlineAntichain α) = α`. -/
@[simp] theorem overline_underlineAntichain {ι : Type*} [Finite ι]
    (α : Order.Antichain (Finset ι)) :
    overlineAntichain (underlineAntichain α) = α := by
  have hup : nonSubsetsUpperSet (underlineAntichain α) = upperClosure (α : Set (Finset ι)) := by
    ext b
    simp only [SetLike.mem_coe, mem_nonSubsetsUpperSet_iff, mem_upperClosure]
    exact mem_nonSubsetsUpperSet_underlineAntichain α b
  rw [overlineAntichain, hup, UpperSet.minimalAntichain_upperClosure]

/-- Dual of Equation 54: `underlineAntichain (overlineAntichain α) = α`. -/
@[simp] theorem underline_overlineAntichain {ι : Type*}
    (α : Order.Antichain (Finset ι)) :
    underlineAntichain (overlineAntichain α) = α := by
  have hlow : nonSupersetsLowerSet (overlineAntichain α) = lowerClosure (α : Set (Finset ι)) := by
    ext b
    simp only [SetLike.mem_coe, mem_nonSupersetsLowerSet_iff, mem_lowerClosure]
    exact mem_nonSupersetsLowerSet_overlineAntichain α b
  rw [underlineAntichain, hlow, LowerSet.maximalAntichain_lowerClosure]

/-- Bijection on `Order.Antichain (Finset ι)` witnessed by mutual inverses `α ↦ ᾱ` and `α ↦ α̲`. -/
def partnerAntichainEquiv (ι : Type*) [Finite ι] :
    Order.Antichain (Finset ι) ≃ Order.Antichain (Finset ι) where
  toFun := overlineAntichain
  invFun := underlineAntichain
  left_inv := underline_overlineAntichain
  right_inv := overline_underlineAntichain

/-- Evaluation of `partnerAntichainEquiv` at `α`. -/
@[simp] lemma partnerAntichainEquiv_apply {ι : Type*} [Finite ι]
    (α : Order.Antichain (Finset ι)) : partnerAntichainEquiv ι α = overlineAntichain α := rfl

/-- Evaluation of `(partnerAntichainEquiv ι).symm` at `α`. -/
@[simp] lemma partnerAntichainEquiv_symm_apply {ι : Type*} [Finite ι]
    (α : Order.Antichain (Finset ι)) :
    (partnerAntichainEquiv ι).symm α = underlineAntichain α := rfl

/-! #### Boundary Images and Explicit `n = 2` Verification (Figure 5) -/

/-- `overlineAntichain ⊥ = {∅}`. -/
@[simp] theorem overlineAntichain_bot {ι : Type*} :
    overlineAntichain (⊥ : Order.Antichain (Finset ι)) = Order.Antichain.singleton ∅ := by
  ext b
  rw [mem_overlineAntichain_iff, Minimal, Order.Antichain.mem_singleton_iff]
  simp only [Order.Antichain.notMem_bot, false_and, exists_false, not_false_eq_true, true_and]
  exact ⟨fun h ↦ Finset.subset_empty.mp (h (y := ∅) trivial (Finset.empty_subset b)),
    fun h {c} _ _ ↦ h ▸ Finset.empty_subset c⟩

/-- `overlineAntichain {univ} = ⊥`. -/
@[simp] theorem overlineAntichain_singleton_univ {ι : Type*} [Fintype ι] :
    overlineAntichain (Order.Antichain.singleton (Finset.univ : Finset ι)) = ⊥ := by
  ext b; simp [mem_overlineAntichain_iff, Minimal, Finset.subset_univ]

/-- `underlineAntichain ⊥ = {univ}`. -/
@[simp] theorem underlineAntichain_bot {ι : Type*} [Fintype ι] :
    underlineAntichain (⊥ : Order.Antichain (Finset ι)) =
      Order.Antichain.singleton Finset.univ := by
  ext b
  rw [mem_underlineAntichain_iff, Maximal, Order.Antichain.mem_singleton_iff]
  simp only [Order.Antichain.notMem_bot, false_and, exists_false, not_false_eq_true, true_and]
  exact ⟨fun h ↦ Finset.Subset.antisymm (Finset.subset_univ b)
      (h (y := Finset.univ) trivial (Finset.subset_univ b)),
    fun h {c} _ _ ↦ h ▸ Finset.subset_univ c⟩

/-- `underlineAntichain {∅} = ⊥`. -/
@[simp] theorem underlineAntichain_singleton_empty {ι : Type*} :
    underlineAntichain (Order.Antichain.singleton (∅ : Finset ι)) = ⊥ := by
  ext b; simp [mem_underlineAntichain_iff, Maximal, Finset.empty_subset]

/-- The antichain `{{0}, {1}}` on `Fin 2`. -/
def twoSingletonsFin2 : Order.Antichain (Finset (Fin 2)) :=
  ⟨{({0} : Finset (Fin 2)), {1}}, by
    rintro x (rfl | rfl) y (rfl | rfl) hne hsub <;> simp at hne hsub⟩

/-- Figure 5, Row 1 (`α = ∅`): `underlineAntichain ⊥ = {{0, 1}}`. -/
theorem underlineAntichain_fin2_row1 :
    underlineAntichain (⊥ : Order.Antichain (Finset (Fin 2))) =
      Order.Antichain.singleton Finset.univ := underlineAntichain_bot

/-- Figure 5, Row 1 (`α = ∅`): `overlineAntichain ⊥ = {∅}`. -/
theorem overlineAntichain_fin2_row1 :
    overlineAntichain (⊥ : Order.Antichain (Finset (Fin 2))) = Order.Antichain.singleton ∅ :=
  overlineAntichain_bot

/-- Figure 5, Row 2 (`α = {∅}`): `underlineAntichain {∅} = ∅`. -/
theorem underlineAntichain_fin2_row2 :
    underlineAntichain (Order.Antichain.singleton (∅ : Finset (Fin 2))) = ⊥ :=
  underlineAntichain_singleton_empty

/-- Figure 5, Row 2 (`α = {∅}`): `overlineAntichain {∅} = {{0}, {1}}`. -/
theorem overlineAntichain_fin2_row2 :
    overlineAntichain (Order.Antichain.singleton (∅ : Finset (Fin 2))) = twoSingletonsFin2 := by
  ext b; rw [mem_overlineAntichain_iff, Minimal]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left, twoSingletonsFin2,
    Order.Antichain.mem_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert b; decide

/-- Figure 5, Row 3 (`α = {{0}}`): `underlineAntichain {{0}} = {{1}}`. -/
theorem underlineAntichain_fin2_row3 :
    underlineAntichain (Order.Antichain.singleton ({0} : Finset (Fin 2))) =
      Order.Antichain.singleton {1} := by
  ext b; rw [mem_underlineAntichain_iff, Maximal]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left]; revert b; decide

/-- Figure 5, Row 3 (`α = {{0}}`): `overlineAntichain {{0}} = {{1}}`. -/
theorem overlineAntichain_fin2_row3 :
    overlineAntichain (Order.Antichain.singleton ({0} : Finset (Fin 2))) =
      Order.Antichain.singleton {1} := by
  ext b; rw [mem_overlineAntichain_iff, Minimal]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left]; revert b; decide

/-- Figure 5, Row 4 (`α = {{1}}`): `underlineAntichain {{1}} = {{0}}`. -/
theorem underlineAntichain_fin2_row4 :
    underlineAntichain (Order.Antichain.singleton ({1} : Finset (Fin 2))) =
      Order.Antichain.singleton {0} := by
  ext b; rw [mem_underlineAntichain_iff, Maximal]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left]; revert b; decide

/-- Figure 5, Row 4 (`α = {{1}}`): `overlineAntichain {{1}} = {{0}}`. -/
theorem overlineAntichain_fin2_row4 :
    overlineAntichain (Order.Antichain.singleton ({1} : Finset (Fin 2))) =
      Order.Antichain.singleton {0} := by
  ext b; rw [mem_overlineAntichain_iff, Minimal]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left]; revert b; decide

/-- Figure 5, Row 5 (`α = {{0}, {1}}`): `underlineAntichain {{0}, {1}} = {∅}`. -/
theorem underlineAntichain_fin2_row5 :
    underlineAntichain twoSingletonsFin2 = Order.Antichain.singleton ∅ := by
  rw [← overlineAntichain_fin2_row2, underline_overlineAntichain]

/-- Figure 5, Row 5 (`α = {{0}, {1}}`): `overlineAntichain {{0}, {1}} = {{0, 1}}`. -/
theorem overlineAntichain_fin2_row5 :
    overlineAntichain twoSingletonsFin2 = Order.Antichain.singleton Finset.univ := by
  ext b; rw [mem_overlineAntichain_iff, Minimal]
  simp only [twoSingletonsFin2, Order.Antichain.mem_mk, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, Order.Antichain.mem_singleton_iff]
  revert b; decide

/-- Figure 5, Row 6 (`α = {{0, 1}}`): `underlineAntichain {{0, 1}} = {{0}, {1}}`. -/
theorem underlineAntichain_fin2_row6 :
    underlineAntichain (Order.Antichain.singleton (Finset.univ : Finset (Fin 2))) =
      twoSingletonsFin2 := by
  rw [← overlineAntichain_fin2_row5, underline_overlineAntichain]

/-- Figure 5, Row 6 (`α = {{0, 1}}`): `overlineAntichain {{0, 1}} = ∅`. -/
theorem overlineAntichain_fin2_row6 :
    overlineAntichain (Order.Antichain.singleton (Finset.univ : Finset (Fin 2))) = ⊥ :=
  overlineAntichain_singleton_univ

end PartnerAntichain

/-! ### The 16 Logical Parthood Conditions (Equations 30–37) -/

section SixteenConditions

/-- The 16 logical conditions on parthood distributions `f : ParthoodDist ι` with respect to an
antichain `α : Order.Antichain (Finset ι)` (Equations 30–37). -/
inductive ParthoodCondition : Type
  | /-- Redundancy `I_∩` (Eq. 30, left): `∀ b, (∃ a ∈ α, a ⊆ b) → f b = true`. -/
    suffSupersetTrue
  | /-- Weak synergy `I_ws` (Eq. 30, right): `∀ b, (∃ a ∈ α, b ⊆ a) → f b = false`. -/
    suffSubsetFalse
  | /-- Trivial empty (Eq. 31, left): `∀ b, (∃ a ∈ α, b ⊆ a) → f b = true`. -/
    suffSubsetTrue
  | /-- Trivial empty (Eq. 31, right): `∀ b, (∃ a ∈ α, a ⊆ b) → f b = false`. -/
    suffSupersetFalse
  | /-- Trivial empty except `α = {∅}` (Eq. 32, left): `∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = true`. -/
    necSupersetFalse
  | /-- Redundancy partner `I̲_∩` (Eq. 32, right): `∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = true`. -/
    necSubsetFalse
  | /-- Weak synergy partner `Ī_ws = I_res` (Eq. 33, left). -/
    necSupersetTrue
  | /-- Trivial empty except `α = {[n]}` (Eq. 33, right): `∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = false`. -/
    necSubsetTrue
  | /-- Vulnerable information `I_vul` (Eq. 34, left): `¬(∀ b, (∃ a ∈ α, a ⊆ b) → f b = true)`. -/
    insuffSupersetTrue
  | /-- Trivial all atoms for `α ≠ ∅` (Eq. 34, right): `¬(∀ b, (∃ a ∈ α, b ⊆ a) → f b = true)`. -/
    insuffSubsetTrue
  | /-- Trivial all atoms for `α ≠ ∅` (Eq. 35, left): `¬(∀ b, (∃ a ∈ α, a ⊆ b) → f b = false)`. -/
    insuffSupersetFalse
  | /-- Union information `I_∪` (Eq. 35, right): `¬(∀ b, (∃ a ∈ α, b ⊆ a) → f b = false)`. -/
    insuffSubsetFalse
  | /-- Trivial all atoms except `α = {∅}` (Eq. 36, left). -/
    unnecSupersetFalse
  | /-- Vulnerable partner `I̲_vul` (Eq. 36, right): `¬(∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = true)`. -/
    unnecSubsetFalse
  | /-- Union partner `Ī_∪` (Eq. 37, left): `¬(∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = false)`. -/
    unnecSupersetTrue
  | /-- Trivial all atoms except `α = {[n]}` (Eq. 37, right). -/
    unnecSubsetTrue
  deriving DecidableEq

/-- Enumeration of all 16 logical conditions as a `Finset`. -/
def parthoodConditionUniverse : Finset ParthoodCondition :=
  {.suffSupersetTrue, .suffSubsetFalse, .suffSubsetTrue, .suffSupersetFalse,
   .necSupersetFalse, .necSubsetFalse, .necSupersetTrue, .necSubsetTrue,
   .insuffSupersetTrue, .insuffSubsetTrue, .insuffSupersetFalse, .insuffSubsetFalse,
   .unnecSupersetFalse, .unnecSubsetFalse, .unnecSupersetTrue, .unnecSubsetTrue}

instance : Fintype ParthoodCondition where
  elems := parthoodConditionUniverse
  complete c := by cases c <;> decide

/-- There are 16 logical conditions in `ParthoodCondition`. -/
theorem card_parthoodCondition : Fintype.card ParthoodCondition = 16 := by decide

/-- Truth predicate stating that parthood distribution `f` satisfies condition `c` at `α`. -/
def satisfiesCondition {ι : Type*} [Fintype ι] (c : ParthoodCondition)
    (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) : Prop :=
  match c with
  | .suffSupersetTrue => ∀ b, (∃ a ∈ α, a ⊆ b) → f b = true
  | .suffSubsetFalse => ∀ b, (∃ a ∈ α, b ⊆ a) → f b = false
  | .suffSubsetTrue => ∀ b, (∃ a ∈ α, b ⊆ a) → f b = true
  | .suffSupersetFalse => ∀ b, (∃ a ∈ α, a ⊆ b) → f b = false
  | .necSupersetFalse => ∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = true
  | .necSubsetFalse => ∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = true
  | .necSupersetTrue => ∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = false
  | .necSubsetTrue => ∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = false
  | .insuffSupersetTrue => ¬(∀ b, (∃ a ∈ α, a ⊆ b) → f b = true)
  | .insuffSubsetTrue => ¬(∀ b, (∃ a ∈ α, b ⊆ a) → f b = true)
  | .insuffSupersetFalse => ¬(∀ b, (∃ a ∈ α, a ⊆ b) → f b = false)
  | .insuffSubsetFalse => ¬(∀ b, (∃ a ∈ α, b ⊆ a) → f b = false)
  | .unnecSupersetFalse => ¬(∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = true)
  | .unnecSubsetFalse => ¬(∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = true)
  | .unnecSupersetTrue => ¬(∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = false)
  | .unnecSubsetTrue => ¬(∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = false)

/-- Composite information measure induced by `c : ParthoodCondition` and `atom` at `α`. -/
noncomputable def measureOfCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ParthoodCondition) (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) : ℝ := by
  classical
  exact ∑ f : ParthoodDist ι with satisfiesCondition c α f, atom f

/-- Evaluation of `measureOfCondition` with an explicit `DecidablePred`. -/
theorem measureOfCondition_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ParthoodCondition) (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) [DecidablePred (satisfiesCondition c α)] :
    measureOfCondition c atom α =
      ∑ f : ParthoodDist ι with satisfiesCondition c α f, atom f := by
  classical
  rw [measureOfCondition]; congr 1; ext f; simp

/-- Redundancy `measureOfCondition .suffSupersetTrue` coincides with `redundancyOfAntichain`. -/
theorem measureOfCondition_suffSupersetTrue_eq_redundancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (atom : ParthoodDist ι → ℝ) (α : RedundancyAntichain ι) :
    measureOfCondition .suffSupersetTrue atom α.toAntichain = redundancyOfAntichain atom α := by
  classical
  rw [measureOfCondition_eq, redundancyOfAntichain_eq_sum_mem]
  congr 1; ext f; simp only [mem_filter, mem_univ, true_and]
  change (∀ b, (∃ a ∈ α.toAntichain, a ⊆ b) → f b = true) ↔ ∀ a ∈ α.toAntichain, f a = true
  refine ⟨fun h a ha ↦ h a ⟨a, ha, Finset.Subset.refl a⟩, ?_⟩
  rintro h b ⟨a, ha, hab⟩; exact f.of_subset hab (h a ha)

/-! #### Exact Characterizations of All 8 Trivial Conditions -/

variable {ι : Type*} [Fintype ι]

/-- Trivial condition 1 (`suffSubsetTrue`): holds iff `α = ⊥`. -/
theorem satisfiesCondition_suffSubsetTrue_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) : satisfiesCondition .suffSubsetTrue α f ↔ α = ⊥ := by
  refine ⟨fun h ↦ ?_, by rintro rfl b ⟨_, ha, _⟩; exact False.elim ha⟩
  by_contra hbot
  obtain ⟨a, ha⟩ := Order.Antichain.coe_nonempty.mpr hbot
  have h0 : f ∅ = true := h ∅ ⟨a, ha, Finset.empty_subset a⟩
  simp at h0

/-- Trivial condition 2 (`suffSupersetFalse`): holds iff `α = ⊥`. -/
theorem satisfiesCondition_suffSupersetFalse_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) : satisfiesCondition .suffSupersetFalse α f ↔ α = ⊥ := by
  refine ⟨fun h ↦ ?_, by rintro rfl b ⟨_, ha, _⟩; exact False.elim ha⟩
  by_contra hbot
  obtain ⟨a, ha⟩ := Order.Antichain.coe_nonempty.mpr hbot
  have hu : f Finset.univ = false := h Finset.univ ⟨a, ha, Finset.subset_univ a⟩
  simp at hu

/-- Trivial condition 3 (`necSupersetFalse`): holds iff `α = Order.Antichain.singleton ∅`. -/
theorem satisfiesCondition_necSupersetFalse_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .necSupersetFalse α f ↔ α = Order.Antichain.singleton ∅ := by
  constructor
  · intro h
    have hempty : (∅ : Finset ι) ∈ α := by
      by_contra hne
      have h0 : f ∅ = true := h ∅ (by
        rintro ⟨a, ha, ha0⟩; rw [Finset.subset_empty] at ha0; exact hne (ha0 ▸ ha))
      simp at h0
    ext b; rw [Order.Antichain.mem_singleton_iff]
    exact ⟨fun hb ↦ (α.eq hempty hb (Finset.empty_subset b)).symm, fun hb ↦ hb ▸ hempty⟩
  · rintro rfl b hnb
    exact False.elim (hnb ⟨∅, Order.Antichain.mem_singleton_iff.mpr rfl, Finset.empty_subset b⟩)

/-- Trivial condition 4 (`necSubsetTrue`): holds iff `α = Order.Antichain.singleton Finset.univ`. -/
theorem satisfiesCondition_necSubsetTrue_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .necSubsetTrue α f ↔ α = Order.Antichain.singleton Finset.univ := by
  constructor
  · intro h
    have huniv : (Finset.univ : Finset ι) ∈ α := by
      by_contra hnu
      have hu : f Finset.univ = false := h Finset.univ (by
        rintro ⟨a, ha, hua⟩
        exact hnu ((Finset.Subset.antisymm (Finset.subset_univ a) hua) ▸ ha))
      simp at hu
    ext b; rw [Order.Antichain.mem_singleton_iff]
    exact ⟨fun hb ↦ α.eq hb huniv (Finset.subset_univ b), fun hb ↦ hb ▸ huniv⟩
  · rintro rfl b hnb
    exact False.elim
      (hnb ⟨Finset.univ, Order.Antichain.mem_singleton_iff.mpr rfl, Finset.subset_univ b⟩)

/-- Trivial condition 5 (`insuffSubsetTrue`): holds iff `α ≠ ⊥`. -/
theorem satisfiesCondition_insuffSubsetTrue_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) : satisfiesCondition .insuffSubsetTrue α f ↔ α ≠ ⊥ :=
  (satisfiesCondition_suffSubsetTrue_iff α f).not

/-- Trivial condition 6 (`insuffSupersetFalse`): holds iff `α ≠ ⊥`. -/
theorem satisfiesCondition_insuffSupersetFalse_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) : satisfiesCondition .insuffSupersetFalse α f ↔ α ≠ ⊥ :=
  (satisfiesCondition_suffSupersetFalse_iff α f).not

/-- Trivial condition 7 (`unnecSupersetFalse`): holds iff `α ≠ Order.Antichain.singleton ∅`. -/
theorem satisfiesCondition_unnecSupersetFalse_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .unnecSupersetFalse α f ↔ α ≠ Order.Antichain.singleton ∅ :=
  (satisfiesCondition_necSupersetFalse_iff α f).not

/-- Trivial condition 8 (`unnecSubsetTrue`): holds iff
`α ≠ Order.Antichain.singleton Finset.univ`. -/
theorem satisfiesCondition_unnecSubsetTrue_iff (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .unnecSubsetTrue α f ↔ α ≠ Order.Antichain.singleton Finset.univ :=
  (satisfiesCondition_necSubsetTrue_iff α f).not

section TrivialMeasures

variable [DecidableEq ι]

private theorem measureOfCondition_eq_zero_of_false {c : ParthoodCondition}
    {α : Order.Antichain (Finset ι)} (atom : ParthoodDist ι → ℝ)
    (h : ∀ f : ParthoodDist ι, ¬ satisfiesCondition c α f) :
    measureOfCondition c atom α = 0 := by
  classical
  rw [measureOfCondition_eq]
  exact Finset.sum_eq_zero fun f hf ↦ False.elim (h f (Finset.mem_filter.mp hf).2)

private theorem measureOfCondition_eq_sum_of_true {c : ParthoodCondition}
    {α : Order.Antichain (Finset ι)} (atom : ParthoodDist ι → ℝ)
    (h : ∀ f : ParthoodDist ι, satisfiesCondition c α f) :
    measureOfCondition c atom α = ∑ f : ParthoodDist ι, atom f := by
  classical
  rw [measureOfCondition_eq]; simp [h]

/-- Measure value `0` for `suffSubsetTrue` when `α ≠ ⊥`. -/
theorem measureOfCondition_suffSubsetTrue_eq_zero (atom : ParthoodDist ι → ℝ)
    {α : Order.Antichain (Finset ι)} (hα : α ≠ ⊥) :
    measureOfCondition .suffSubsetTrue atom α = 0 :=
  measureOfCondition_eq_zero_of_false atom fun f h ↦
    hα ((satisfiesCondition_suffSubsetTrue_iff α f).mp h)

/-- Measure value `0` for `suffSupersetFalse` when `α ≠ ⊥`. -/
theorem measureOfCondition_suffSupersetFalse_eq_zero (atom : ParthoodDist ι → ℝ)
    {α : Order.Antichain (Finset ι)} (hα : α ≠ ⊥) :
    measureOfCondition .suffSupersetFalse atom α = 0 :=
  measureOfCondition_eq_zero_of_false atom fun f h ↦
    hα ((satisfiesCondition_suffSupersetFalse_iff α f).mp h)

/-- Measure value for `necSupersetFalse`: `∑ f, atom f` at `{∅}`, and `0` otherwise. -/
theorem measureOfCondition_necSupersetFalse_eq_ite (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) [Decidable (α = Order.Antichain.singleton ∅)] :
    measureOfCondition .necSupersetFalse atom α =
      if α = Order.Antichain.singleton ∅ then ∑ f : ParthoodDist ι, atom f else 0 := by
  split_ifs with hα
  · exact measureOfCondition_eq_sum_of_true atom fun f ↦
      (satisfiesCondition_necSupersetFalse_iff α f).mpr hα
  · exact measureOfCondition_eq_zero_of_false atom fun f h ↦
      hα ((satisfiesCondition_necSupersetFalse_iff α f).mp h)

/-- Measure value for `necSubsetTrue`: `∑ f, atom f` at `{univ}`, and `0` otherwise. -/
theorem measureOfCondition_necSubsetTrue_eq_ite (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) [Decidable (α = Order.Antichain.singleton Finset.univ)] :
    measureOfCondition .necSubsetTrue atom α =
      if α = Order.Antichain.singleton Finset.univ then ∑ f : ParthoodDist ι, atom f else 0 := by
  split_ifs with hα
  · exact measureOfCondition_eq_sum_of_true atom fun f ↦
      (satisfiesCondition_necSubsetTrue_iff α f).mpr hα
  · exact measureOfCondition_eq_zero_of_false atom fun f h ↦
      hα ((satisfiesCondition_necSubsetTrue_iff α f).mp h)

/-- Measure value `∑ f, atom f` for `insuffSubsetTrue` when `α ≠ ⊥`. -/
theorem measureOfCondition_insuffSubsetTrue_eq_sum (atom : ParthoodDist ι → ℝ)
    {α : Order.Antichain (Finset ι)} (hα : α ≠ ⊥) :
    measureOfCondition .insuffSubsetTrue atom α = ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_eq_sum_of_true atom fun f ↦
    (satisfiesCondition_insuffSubsetTrue_iff α f).mpr hα

/-- Measure value `∑ f, atom f` for `insuffSupersetFalse` when `α ≠ ⊥`. -/
theorem measureOfCondition_insuffSupersetFalse_eq_sum (atom : ParthoodDist ι → ℝ)
    {α : Order.Antichain (Finset ι)} (hα : α ≠ ⊥) :
    measureOfCondition .insuffSupersetFalse atom α = ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_eq_sum_of_true atom fun f ↦
    (satisfiesCondition_insuffSupersetFalse_iff α f).mpr hα

/-- Measure value for `unnecSupersetFalse`: `0` at `{∅}`, and `∑ f, atom f` otherwise. -/
theorem measureOfCondition_unnecSupersetFalse_eq_ite (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) [Decidable (α = Order.Antichain.singleton ∅)] :
    measureOfCondition .unnecSupersetFalse atom α =
      if α = Order.Antichain.singleton ∅ then 0 else ∑ f : ParthoodDist ι, atom f := by
  split_ifs with hα
  · exact measureOfCondition_eq_zero_of_false atom fun f h ↦
      (satisfiesCondition_unnecSupersetFalse_iff α f).mp h hα
  · exact measureOfCondition_eq_sum_of_true atom fun f ↦
      (satisfiesCondition_unnecSupersetFalse_iff α f).mpr hα

/-- Measure value for `unnecSubsetTrue`: `0` at `{univ}`, and `∑ f, atom f` otherwise. -/
theorem measureOfCondition_unnecSubsetTrue_eq_ite (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) [Decidable (α = Order.Antichain.singleton Finset.univ)] :
    measureOfCondition .unnecSubsetTrue atom α =
      if α = Order.Antichain.singleton Finset.univ then 0 else ∑ f : ParthoodDist ι, atom f := by
  split_ifs with hα
  · exact measureOfCondition_eq_zero_of_false atom fun f h ↦
      (satisfiesCondition_unnecSubsetTrue_iff α f).mp h hα
  · exact measureOfCondition_eq_sum_of_true atom fun f ↦
      (satisfiesCondition_unnecSubsetTrue_iff α f).mpr hα

end TrivialMeasures

/-! #### The 4 Partner Identities and 4 Complementarity Relations -/

/-- Predicate equivalence for redundancy partner `I̲_∩(α̲) ↔ I_∩(α)`. -/
theorem satisfiesCondition_necSubsetFalse_underline (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .necSubsetFalse (underlineAntichain α) f ↔
      satisfiesCondition .suffSupersetTrue α f := by
  simp only [satisfiesCondition, mem_nonSubsetsUpperSet_underlineAntichain]

/-- Predicate equivalence for weak synergy partner `Ī_ws(ᾱ) ↔ I_ws(α)`. -/
theorem satisfiesCondition_necSupersetTrue_overline (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .necSupersetTrue (overlineAntichain α) f ↔
      satisfiesCondition .suffSubsetFalse α f := by
  simp only [satisfiesCondition, mem_nonSupersetsLowerSet_overlineAntichain]

/-- Predicate equivalence for vulnerable information partner `I̲_vul(α̲) ↔ I_vul(α)`. -/
theorem satisfiesCondition_unnecSubsetFalse_underline (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .unnecSubsetFalse (underlineAntichain α) f ↔
      satisfiesCondition .insuffSupersetTrue α f :=
  (satisfiesCondition_necSubsetFalse_underline α f).not

/-- Predicate equivalence for union information partner `Ī_∪(ᾱ) ↔ I_∪(α)`. -/
theorem satisfiesCondition_unnecSupersetTrue_overline (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    satisfiesCondition .unnecSupersetTrue (overlineAntichain α) f ↔
      satisfiesCondition .insuffSubsetFalse α f :=
  (satisfiesCondition_necSupersetTrue_overline α f).not

section PartnerAndComplementMeasures

variable [DecidableEq ι]

private theorem measureOfCondition_congr {c₁ c₂ : ParthoodCondition}
    {α₁ α₂ : Order.Antichain (Finset ι)} (atom : ParthoodDist ι → ℝ)
    (h : ∀ f : ParthoodDist ι, satisfiesCondition c₁ α₁ f ↔ satisfiesCondition c₂ α₂ f) :
    measureOfCondition c₁ atom α₁ = measureOfCondition c₂ atom α₂ := by
  classical
  rw [measureOfCondition_eq, measureOfCondition_eq]; congr 1; ext f; simp [h]

private theorem measureOfCondition_add_neg {c₁ c₂ : ParthoodCondition}
    (atom : ParthoodDist ι → ℝ) (α : Order.Antichain (Finset ι))
    (h : ∀ f : ParthoodDist ι, satisfiesCondition c₁ α f ↔ ¬ satisfiesCondition c₂ α f) :
    measureOfCondition c₁ atom α + measureOfCondition c₂ atom α =
      ∑ f : ParthoodDist ι, atom f := by
  classical
  rw [measureOfCondition_eq, measureOfCondition_eq, add_comm]
  have hf : Finset.univ.filter (satisfiesCondition c₁ α) =
      Finset.univ.filter (fun f ↦ ¬ satisfiesCondition c₂ α f) := by ext f; simp [h]
  rw [hf]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (satisfiesCondition c₂ α) atom

/-- Partner identity 1 (Section 4, line 320): `I̲_∩(α̲) = I_∩(α)`. -/
theorem measureOfCondition_necSubsetFalse_underline (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) :
    measureOfCondition .necSubsetFalse atom (underlineAntichain α) =
      measureOfCondition .suffSupersetTrue atom α :=
  measureOfCondition_congr atom (satisfiesCondition_necSubsetFalse_underline α)

/-- Partner identity 2 (Section 4, line 322): `Ī_ws(ᾱ) = I_ws(α)`. -/
theorem measureOfCondition_necSupersetTrue_overline (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) :
    measureOfCondition .necSupersetTrue atom (overlineAntichain α) =
      measureOfCondition .suffSubsetFalse atom α :=
  measureOfCondition_congr atom (satisfiesCondition_necSupersetTrue_overline α)

/-- Partner identity 3 (Section 4, line 341): `I̲_vul(α̲) = I_vul(α)`. -/
theorem measureOfCondition_unnecSubsetFalse_underline (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) :
    measureOfCondition .unnecSubsetFalse atom (underlineAntichain α) =
      measureOfCondition .insuffSupersetTrue atom α :=
  measureOfCondition_congr atom (satisfiesCondition_unnecSubsetFalse_underline α)

/-- Partner identity 4 (Section 4, line 343): `Ī_∪(ᾱ) = I_∪(α)`. -/
theorem measureOfCondition_unnecSupersetTrue_overline (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) :
    measureOfCondition .unnecSupersetTrue atom (overlineAntichain α) =
      measureOfCondition .insuffSubsetFalse atom α :=
  measureOfCondition_congr atom (satisfiesCondition_unnecSupersetTrue_overline α)

/-- `I_∩` and `I̲_∩` are partner measures on `Order.Antichain (Finset ι)`. -/
theorem isPartnerMeasure_redundancy (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure (measureOfCondition .suffSupersetTrue atom)
      (measureOfCondition .necSubsetFalse atom) :=
  IsPartnerMeasure.of_equiv (partnerAntichainEquiv ι).symm fun α ↦
    (measureOfCondition_necSubsetFalse_underline atom α).symm

/-- `I_ws` and `Ī_ws` are partner measures on `Order.Antichain (Finset ι)`. -/
theorem isPartnerMeasure_weakSynergy (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure (measureOfCondition .suffSubsetFalse atom)
      (measureOfCondition .necSupersetTrue atom) :=
  IsPartnerMeasure.of_equiv (partnerAntichainEquiv ι) fun α ↦
    (measureOfCondition_necSupersetTrue_overline atom α).symm

/-- `I_vul` and `I̲_vul` are partner measures on `Order.Antichain (Finset ι)`. -/
theorem isPartnerMeasure_vulnerable (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure (measureOfCondition .insuffSupersetTrue atom)
      (measureOfCondition .unnecSubsetFalse atom) :=
  IsPartnerMeasure.of_equiv (partnerAntichainEquiv ι).symm fun α ↦
    (measureOfCondition_unnecSubsetFalse_underline atom α).symm

/-- `I_∪` and `Ī_∪` are partner measures on `Order.Antichain (Finset ι)`. -/
theorem isPartnerMeasure_union (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure (measureOfCondition .insuffSubsetFalse atom)
      (measureOfCondition .unnecSupersetTrue atom) :=
  IsPartnerMeasure.of_equiv (partnerAntichainEquiv ι) fun α ↦
    (measureOfCondition_unnecSupersetTrue_overline atom α).symm

/-- Complementarity 1 (Section 4, line 333): `I_vul(α) + I_∩(α) = ∑ f, atom f`. -/
theorem measureOfCondition_insuffSupersetTrue_add_suffSupersetTrue
    (atom : ParthoodDist ι → ℝ) (α : Order.Antichain (Finset ι)) :
    measureOfCondition .insuffSupersetTrue atom α +
        measureOfCondition .suffSupersetTrue atom α =
      ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_add_neg atom α fun _ ↦ Iff.rfl

/-- Complementarity 2: `I̲_vul(α) + I̲_∩(α) = ∑ f, atom f`. -/
theorem measureOfCondition_unnecSubsetFalse_add_necSubsetFalse
    (atom : ParthoodDist ι → ℝ) (α : Order.Antichain (Finset ι)) :
    measureOfCondition .unnecSubsetFalse atom α +
        measureOfCondition .necSubsetFalse atom α =
      ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_add_neg atom α fun _ ↦ Iff.rfl

/-- Complementarity 3 (Section 4, line 395): `I_∪(α) + I_ws(α) = ∑ f, atom f`. -/
theorem measureOfCondition_insuffSubsetFalse_add_suffSubsetFalse
    (atom : ParthoodDist ι → ℝ) (α : Order.Antichain (Finset ι)) :
    measureOfCondition .insuffSubsetFalse atom α +
        measureOfCondition .suffSubsetFalse atom α =
      ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_add_neg atom α fun _ ↦ Iff.rfl

/-- Complementarity 4: `Ī_∪(α) + Ī_ws(α) = ∑ f, atom f`. -/
theorem measureOfCondition_unnecSupersetTrue_add_necSupersetTrue
    (atom : ParthoodDist ι → ℝ) (α : Order.Antichain (Finset ι)) :
    measureOfCondition .unnecSupersetTrue atom α +
        measureOfCondition .necSupersetTrue atom α =
      ∑ f : ParthoodDist ι, atom f :=
  measureOfCondition_add_neg atom α fun _ ↦ Iff.rfl

end PartnerAndComplementMeasures

end SixteenConditions

/-! ### Unique Information and Its Partner Measure (Equations 38–39) -/

section UniqueInformation

variable {ι : Type*} [Fintype ι]

/-- Logical condition for unique information `I_unq` (Equation 38): conjunction of `I_∩` and
`Ī_ws`. -/
def uniqueInfoCondition (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) : Prop :=
  (∀ b, (∃ a ∈ α, a ⊆ b) → f b = true) ∧ (∀ b, ¬(∃ a ∈ α, a ⊆ b) → f b = false)

/-- `uniqueInfoCondition` is the conjunction of `suffSupersetTrue` and `necSupersetTrue`. -/
theorem uniqueInfoCondition_iff_and_conditions (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    uniqueInfoCondition α f ↔
      satisfiesCondition .suffSupersetTrue α f ∧ satisfiesCondition .necSupersetTrue α f :=
  Iff.rfl

/-- For `α : RedundancyAntichain ι`, `uniqueInfoCondition` uniquely selects
`parthoodOfRedundancy α` (Section 4, line 358). -/
@[simp] theorem uniqueInfoCondition_iff_eq_parthoodOfRedundancy (α : RedundancyAntichain ι)
    (f : ParthoodDist ι) :
    uniqueInfoCondition α.toAntichain f ↔ f = parthoodOfRedundancy α := by
  constructor
  · rintro ⟨h1, h0⟩; ext b
    by_cases hb : ∃ a ∈ α.toAntichain, a ⊆ b
    · rw [h1 b hb, (parthoodOfRedundancy_apply α b).mpr hb]
    · rw [h0 b hb]
      cases hp : parthoodOfRedundancy α b with
      | false => rfl
      | true => exact absurd ((parthoodOfRedundancy_apply α b).mp hp) hb
  · rintro rfl
    refine ⟨fun b hb ↦ (parthoodOfRedundancy_apply α b).mpr hb, fun b hb ↦ ?_⟩
    cases hp : parthoodOfRedundancy α b with
    | false => rfl
    | true => exact absurd ((parthoodOfRedundancy_apply α b).mp hp) hb

/-- Logical condition for the partner of unique information `I̲_unq` (Equation 39): conjunction of
`I_ws` and `I̲_∩`. -/
def underlineUniqueInfoCondition (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) : Prop :=
  (∀ b, (∃ a ∈ α, b ⊆ a) → f b = false) ∧ (∀ b, ¬(∃ a ∈ α, b ⊆ a) → f b = true)

/-- `underlineUniqueInfoCondition` is the conjunction of `suffSubsetFalse` and
`necSubsetFalse`. -/
theorem underlineUniqueInfoCondition_iff_and_conditions (α : Order.Antichain (Finset ι))
    (f : ParthoodDist ι) :
    underlineUniqueInfoCondition α f ↔
      satisfiesCondition .suffSubsetFalse α f ∧ satisfiesCondition .necSubsetFalse α f :=
  Iff.rfl

/-- `underlineUniqueInfoCondition` at `α̲` is equivalent to `uniqueInfoCondition` at `α`. -/
@[simp] theorem underlineUniqueInfoCondition_underline_iff_uniqueInfoCondition
    (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) :
    underlineUniqueInfoCondition (underlineAntichain α) f ↔ uniqueInfoCondition α f := by
  have hiff (b : Finset ι) :
      (∃ u ∈ underlineAntichain α, b ⊆ u) ↔ ¬ ∃ a ∈ α, a ⊆ b :=
    not_not.symm.trans (mem_nonSubsetsUpperSet_underlineAntichain α b).not
  simp only [underlineUniqueInfoCondition, uniqueInfoCondition, hiff, not_not]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨h0, h1⟩⟩

/-- For `α : RedundancyAntichain ι`, `underlineUniqueInfoCondition` at `α̲` uniquely selects
`parthoodOfRedundancy α` (`f̃_{α̲} = f_α`, Equation 39). -/
theorem underlineUniqueInfoCondition_underline_iff (α : RedundancyAntichain ι)
    (f : ParthoodDist ι) :
    underlineUniqueInfoCondition (underlineAntichain α.toAntichain) f ↔
      f = parthoodOfRedundancy α := by
  rw [underlineUniqueInfoCondition_underline_iff_uniqueInfoCondition,
    uniqueInfoCondition_iff_eq_parthoodOfRedundancy]

/-- `underlineUniqueInfoCondition β f` characterizes the synergy parthood distribution `f̃_β`
assigning `true` iff `¬ ∃ a ∈ β, b ⊆ a` (Section 3 & Equation 39). -/
theorem underlineUniqueInfoCondition_iff_synergy_spec
    (β : Order.Antichain (Finset ι)) (f : ParthoodDist ι) :
    underlineUniqueInfoCondition β f ↔ ∀ b : Finset ι, f b = true ↔ ¬ ∃ a ∈ β, b ⊆ a := by
  constructor
  · rintro ⟨h0, h1⟩ b
    refine ⟨fun hfb hsub ↦ ?_, fun hnsub ↦ h1 b hnsub⟩
    rw [h0 b hsub] at hfb; cases hfb
  · intro h
    refine ⟨fun b hsub ↦ ?_, fun b hnsub ↦ (h b).mpr hnsub⟩
    cases hfb : f b with
    | false => rfl
    | true => exact absurd hsub ((h b).mp hfb)

/-- Unique information measure `I_unq(α)` induced by `uniqueInfoCondition` (Equation 38). -/
noncomputable def uniqueInfoMeasure [DecidableEq ι] (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) : ℝ := by
  classical
  exact ∑ f : ParthoodDist ι with uniqueInfoCondition α f, atom f

/-- Partner unique information measure `I̲_unq(α)` induced by `underlineUniqueInfoCondition`
(Equation 39). -/
noncomputable def underlineUniqueInfoMeasure [DecidableEq ι] (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) : ℝ := by
  classical
  exact ∑ f : ParthoodDist ι with underlineUniqueInfoCondition α f, atom f

/-- Equation 38: for `α : RedundancyAntichain ι`, `I_unq(α) = atom(f_α)`. -/
theorem uniqueInfoMeasure_eq_atom [DecidableEq ι] (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) :
    uniqueInfoMeasure atom α.toAntichain = atom (parthoodOfRedundancy α) := by
  classical
  rw [uniqueInfoMeasure]; simp [Finset.sum_filter]

/-- Partner identity for unique information: `I̲_unq(α̲) = I_unq(α)`. -/
theorem underlineUniqueInfoMeasure_underline [DecidableEq ι] (atom : ParthoodDist ι → ℝ)
    (α : Order.Antichain (Finset ι)) :
    underlineUniqueInfoMeasure atom (underlineAntichain α) = uniqueInfoMeasure atom α := by
  classical
  rw [underlineUniqueInfoMeasure, uniqueInfoMeasure]; congr 1; ext f; simp

/-- Equation 39: for `α : RedundancyAntichain ι`, `I̲_unq(α̲) = atom(f_α)`. -/
theorem underlineUniqueInfoMeasure_underline_eq_atom [DecidableEq ι] (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) :
    underlineUniqueInfoMeasure atom (underlineAntichain α.toAntichain) =
      atom (parthoodOfRedundancy α) := by
  rw [underlineUniqueInfoMeasure_underline, uniqueInfoMeasure_eq_atom]

/-- `I_unq` and `I̲_unq` are partner measures on `Order.Antichain (Finset ι)`. -/
theorem isPartnerMeasure_uniqueInfo [DecidableEq ι] (atom : ParthoodDist ι → ℝ) :
    IsPartnerMeasure (uniqueInfoMeasure atom) (underlineUniqueInfoMeasure atom) :=
  IsPartnerMeasure.of_equiv (partnerAntichainEquiv ι).symm fun α ↦
    (underlineUniqueInfoMeasure_underline atom α).symm

end UniqueInformation

end

end Papers.arxiv_2306_00734
