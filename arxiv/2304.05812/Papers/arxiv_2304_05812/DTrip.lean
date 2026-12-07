module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.Deterministic

/-!
# Deterministic Attribute Triple Domain (`DTrip`)

Formalizes the deterministic attribute triple domain and combination calculus of Lopuhaä-Zwakenberg
and Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`, Section 6 and
Appendix E):

- **Deterministic triple domain `DTrip`**: triples `(c, d, b)` in
  `ℝ≥0 × ℝ≥0 × Bool` with Pareto order `(c, d, b) ≤ (c', d', b') ↔ c ≤ c' ∧ d' ≤ d ∧ b' ≤ b`,
  order-preserving projection `DTrip.toAttrPair : DTrip → AttrPair`, cost-budget filter
  `DTrip.filterBudget` (`H_U`), and budget-restricted Pareto front `DTrip.minU` (`m_U`).
- **Gate combination operators**: `DTrip.combAnd`, `DTrip.combOr`, and their pointwise set-lifted
  versions `DTrip.combAndSet`, `DTrip.combOrSet`, with commutativity, monotonicity, cardinality
  bounds, and the commutation laws (Lemma 3, Eqs. (18)–(22), plus the Appendix E
  projection lemma `paretoMin_toAttrPair_image_paretoMin`).

## Main declarations

- `Papers.arxiv_2304_05812.DTrip`
- `Papers.arxiv_2304_05812.DTrip.toAttrPair`, `DTrip.toAttrPair_mono`
- `Papers.arxiv_2304_05812.DTrip.filterBudget`, `DTrip.minU`
- `Papers.arxiv_2304_05812.DTrip.combAnd`, `DTrip.combOr`, `DTrip.combAndSet`, `DTrip.combOrSet`
- `Papers.arxiv_2304_05812.DTrip.minU_combAndSet_minU`, `DTrip.minU_combOrSet_minU`,
  `DTrip.paretoMin_toAttrPair_image_paretoMin`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 6.1, Appendix E):
  - Section 6.1 (`DTrip` definition, L538–558): `DTrip`, `DTrip.instPartialOrder`,
    `DTrip.toAttrPair`
  - Section 6.1 (`m_U` definition, L568–584): `DTrip.filterBudget`, `DTrip.minU`,
    `DTrip.combAnd`, `DTrip.combOr`, `DTrip.combAndSet`, `DTrip.combOrSet`
  - Lemma 3, Eqs. (18)–(22) (L1404–1435): `DTrip.filterBudget_paretoMin`,
    `DTrip.filterBudget_combAndSet_{right,left}`, `DTrip.filterBudget_combOrSet_{right,left}`,
    `DTrip.paretoMin_combAndSet_{right,left}`, `DTrip.paretoMin_combOrSet_{right,left}`,
    `DTrip.minU_combAndSet_minU`, `DTrip.minU_combOrSet_minU`
  - Appendix E projection lemma (L1475–1477): `DTrip.paretoMin_toAttrPair_image_paretoMin`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function

/-- The deterministic attribute triple domain `DTrip := ℝ≥0 × ℝ≥0 × Bool`, ordered by
`(c, d, b) ⊑ (c', d', b') ↔ c ≤ c' ∧ d ≥ d' ∧ b ≥ b'`. -/
@[ext]
structure DTrip : Type where
  /-- Cost coordinate `c ≥ 0`. -/
  cost : NNReal
  /-- Damage coordinate `d ≥ 0`. -/
  damage : NNReal
  /-- Root activation flag `b ∈ Bool`. -/
  reached : Bool

namespace DTrip

/-- Pareto partial order `(c, d, b) ⊑ (c', d', b') ↔ c ≤ c' ∧ d' ≤ d ∧ b' ≤ b` on `DTrip`. -/
instance instPartialOrder : PartialOrder DTrip where
  le p q := p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.reached ≤ p.reached
  le_refl p := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hqr.2.1.trans hpq.2.1, hqr.2.2.trans hpq.2.2⟩
  le_antisymm _ _ hpq hqp :=
    DTrip.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2.1 hpq.2.1)
      (le_antisymm hqp.2.2 hpq.2.2)

/-- Characterization of `≤` on `DTrip`. -/
@[simp, grind =]
theorem le_iff (p q : DTrip) :
    p ≤ q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.reached ≤ p.reached := by rfl

/-- Characterization of `<` on `DTrip`. -/
theorem lt_iff (p q : DTrip) :
    p < q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.reached ≤ p.reached ∧
      (p.cost < q.cost ∨ q.damage < p.damage ∨ q.reached < p.reached) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨⟨hc, hd, hb⟩, hnot⟩
    refine ⟨hc, hd, hb, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hnot ⟨le_antisymm hc hcon.1 ▸ le_rfl, le_antisymm hd hcon.2.1 ▸ le_rfl,
      le_antisymm hb hcon.2.2 ▸ le_rfl⟩
  · rintro ⟨hc, hd, hb, hlt | hlt | hlt⟩
    · exact ⟨⟨hc, hd, hb⟩, fun h ↦ hlt.not_ge h.1⟩
    · exact ⟨⟨hc, hd, hb⟩, fun h ↦ hlt.not_ge h.2.1⟩
    · exact ⟨⟨hc, hd, hb⟩, fun h ↦ hlt.not_ge h.2.2⟩

/-- Projection `π : DTrip → AttrPair` forgetting the root-activation component. -/
def toAttrPair (t : DTrip) : AttrPair := ⟨t.cost, t.damage⟩

/-- Definitional unfolding of `DTrip.toAttrPair`. -/
lemma toAttrPair_def (t : DTrip) : t.toAttrPair = ⟨t.cost, t.damage⟩ := by rfl

@[simp] theorem toAttrPair_cost (t : DTrip) : t.toAttrPair.cost = t.cost := by rfl
@[simp] theorem toAttrPair_damage (t : DTrip) : t.toAttrPair.damage = t.damage := by rfl
@[simp] theorem toAttrPair_mk (c d : NNReal) (b : Bool) :
    (⟨c, d, b⟩ : DTrip).toAttrPair = ⟨c, d⟩ := by rfl

/-- The projection `toAttrPair : DTrip → AttrPair` is order-preserving. -/
theorem toAttrPair_mono : Monotone toAttrPair := fun _ _ h ↦ ⟨h.1, h.2.1⟩

/-- Cost-budget filter `H_U(X) = {(c, d, b) ∈ X | c ≤ U}` for `U ∈ [0, ∞]`. -/
def filterBudget (U : WithTop NNReal) (X : Set DTrip) : Set DTrip :=
  {t ∈ X | (t.cost : WithTop NNReal) ≤ U}

/-- Definitional unfolding of `DTrip.filterBudget`. -/
lemma filterBudget_def (U : WithTop NNReal) (X : Set DTrip) :
    filterBudget U X = {t ∈ X | (t.cost : WithTop NNReal) ≤ U} := by rfl

/-- Membership characterization for `DTrip.filterBudget`. -/
@[simp, grind =]
theorem mem_filterBudget_iff {U : WithTop NNReal} {X : Set DTrip} {t : DTrip} :
    t ∈ filterBudget U X ↔ t ∈ X ∧ (t.cost : WithTop NNReal) ≤ U := by rfl

/-- `filterBudget U X` is a subset of `X`. -/
theorem filterBudget_subset (U : WithTop NNReal) (X : Set DTrip) :
    filterBudget U X ⊆ X := fun _ ht ↦ ht.1

/-- For `U = ⊤`, `filterBudget ⊤` is the identity on sets of triples. -/
@[simp] theorem filterBudget_top (X : Set DTrip) : filterBudget ⊤ X = X := by ext t; simp

/-- `filterBudget` preserves finiteness. -/
theorem filterBudget_finite {U : WithTop NNReal} {X : Set DTrip} (hX : X.Finite) :
    (filterBudget U X).Finite :=
  hX.subset (filterBudget_subset U X)

/-- Budget-restricted Pareto minima `m_U(X) = umin_⊑ (H_U(X))`. -/
def minU (U : WithTop NNReal) (X : Set DTrip) : Set DTrip :=
  paretoMin (filterBudget U X)

/-- Definitional unfolding of `DTrip.minU`. -/
lemma minU_def (U : WithTop NNReal) (X : Set DTrip) :
    minU U X = paretoMin (filterBudget U X) := by rfl

/-- Membership characterization for `DTrip.minU`. -/
@[simp, grind =]
theorem mem_minU_iff {U : WithTop NNReal} {X : Set DTrip} {t : DTrip} :
    t ∈ minU U X ↔ (t ∈ X ∧ (t.cost : WithTop NNReal) ≤ U) ∧
      ∀ ⦃s⦄, s ∈ X → (s.cost : WithTop NNReal) ≤ U → ¬ s < t := by
  rw [minU_def, mem_paretoMin_iff, mem_filterBudget_iff]
  simp only [mem_filterBudget_iff, and_imp]

/-- `minU U X` is a subset of `filterBudget U X`. -/
theorem minU_subset_filterBudget (U : WithTop NNReal) (X : Set DTrip) :
    minU U X ⊆ filterBudget U X :=
  paretoMin_subset _

/-- `minU U X` is a subset of `X`. -/
theorem minU_subset (U : WithTop NNReal) (X : Set DTrip) : minU U X ⊆ X :=
  (minU_subset_filterBudget U X).trans (filterBudget_subset U X)

/-- At `U = ⊤`, `minU ⊤` reduces to `paretoMin`. -/
@[simp] theorem minU_top (X : Set DTrip) : minU ⊤ X = paretoMin X := by
  rw [minU_def, filterBudget_top]

/-- `minU` preserves finiteness. -/
theorem minU_finite {U : WithTop NNReal} {X : Set DTrip} (hX : X.Finite) :
    (minU U X).Finite :=
  (filterBudget_finite hX).subset (minU_subset_filterBudget U X)

/-- Deterministic `AND`-gate combination operator on `DTrip`, parameterized by node damage `d`. -/
def combAnd (d : NNReal) (t₁ t₂ : DTrip) : DTrip where
  cost := t₁.cost + t₂.cost
  damage := t₁.damage + t₂.damage + (if t₁.reached && t₂.reached then d else 0)
  reached := t₁.reached && t₂.reached

/-- Deterministic `OR`-gate combination operator on `DTrip`, parameterized by node damage `d`. -/
def combOr (d : NNReal) (t₁ t₂ : DTrip) : DTrip where
  cost := t₁.cost + t₂.cost
  damage := t₁.damage + t₂.damage + (if t₁.reached || t₂.reached then d else 0)
  reached := t₁.reached || t₂.reached

/-- Definitional unfolding of `DTrip.combAnd`. -/
lemma combAnd_def (d : NNReal) (t₁ t₂ : DTrip) :
    combAnd d t₁ t₂ =
      ⟨t₁.cost + t₂.cost, t₁.damage + t₂.damage + (if t₁.reached && t₂.reached then d else 0),
        t₁.reached && t₂.reached⟩ := by rfl

/-- Definitional unfolding of `DTrip.combOr`. -/
lemma combOr_def (d : NNReal) (t₁ t₂ : DTrip) :
    combOr d t₁ t₂ =
      ⟨t₁.cost + t₂.cost, t₁.damage + t₂.damage + (if t₁.reached || t₂.reached then d else 0),
        t₁.reached || t₂.reached⟩ := by rfl

@[simp] theorem combAnd_cost (d : NNReal) (t₁ t₂ : DTrip) :
    (combAnd d t₁ t₂).cost = t₁.cost + t₂.cost := by rfl
@[simp] theorem combAnd_damage (d : NNReal) (t₁ t₂ : DTrip) :
    (combAnd d t₁ t₂).damage =
      t₁.damage + t₂.damage + (if t₁.reached && t₂.reached then d else 0) := by rfl
@[simp] theorem combAnd_reached (d : NNReal) (t₁ t₂ : DTrip) :
    (combAnd d t₁ t₂).reached = (t₁.reached && t₂.reached) := by rfl
@[simp] theorem combOr_cost (d : NNReal) (t₁ t₂ : DTrip) :
    (combOr d t₁ t₂).cost = t₁.cost + t₂.cost := by rfl
@[simp] theorem combOr_damage (d : NNReal) (t₁ t₂ : DTrip) :
    (combOr d t₁ t₂).damage =
      t₁.damage + t₂.damage + (if t₁.reached || t₂.reached then d else 0) := by rfl
@[simp] theorem combOr_reached (d : NNReal) (t₁ t₂ : DTrip) :
    (combOr d t₁ t₂).reached = (t₁.reached || t₂.reached) := by rfl

/-- Symmetry of `DTrip.combAnd`. -/
theorem combAnd_comm (d : NNReal) (t₁ t₂ : DTrip) : combAnd d t₁ t₂ = combAnd d t₂ t₁ := by
  ext <;> simp [add_comm, Bool.and_comm]

/-- Symmetry of `DTrip.combOr`. -/
theorem combOr_comm (d : NNReal) (t₁ t₂ : DTrip) : combOr d t₁ t₂ = combOr d t₂ t₁ := by
  ext <;> simp [add_comm, Bool.or_comm]

private lemma bool_and_mono {a a' b b' : Bool} (ha : a' ≤ a) (hb : b' ≤ b) :
    (a' && b') ≤ (a && b) := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

private lemma bool_or_mono {a a' b b' : Bool} (ha : a' ≤ a) (hb : b' ≤ b) :
    (a' || b') ≤ (a || b) := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

/-- Monotonicity of `DTrip.combAnd` with respect to the Pareto order on `DTrip`. -/
theorem combAnd_mono (d : NNReal) {t₁ t₁' t₂ t₂' : DTrip}
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') : combAnd d t₁ t₂ ≤ combAnd d t₁' t₂' := by
  rw [le_iff] at h₁ h₂ ⊢
  have hbool : (t₁'.reached && t₂'.reached) ≤ (t₁.reached && t₂.reached) :=
    bool_and_mono h₁.2.2 h₂.2.2
  refine ⟨add_le_add h₁.1 h₂.1, add_le_add (add_le_add h₁.2.1 h₂.2.1) ?_, hbool⟩
  split_ifs with h12' h12
  · exact le_rfl
  · rw [h12'] at hbool
    exact absurd (Bool.eq_true_of_true_le hbool) h12
  · exact zero_le
  · exact le_rfl

/-- Monotonicity of `DTrip.combOr` with respect to the Pareto order on `DTrip`. -/
theorem combOr_mono (d : NNReal) {t₁ t₁' t₂ t₂' : DTrip}
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') : combOr d t₁ t₂ ≤ combOr d t₁' t₂' := by
  rw [le_iff] at h₁ h₂ ⊢
  have hbool : (t₁'.reached || t₂'.reached) ≤ (t₁.reached || t₂.reached) :=
    bool_or_mono h₁.2.2 h₂.2.2
  refine ⟨add_le_add h₁.1 h₂.1, add_le_add (add_le_add h₁.2.1 h₂.2.1) ?_, hbool⟩
  split_ifs with h12' h12
  · exact le_rfl
  · rw [h12'] at hbool
    exact absurd (Bool.eq_true_of_true_le hbool) h12
  · exact zero_le
  · exact le_rfl

/-- Pointwise `AND`-combination of two sets of triples. -/
def combAndSet (d : NNReal) (X Y : Set DTrip) : Set DTrip := Set.image2 (combAnd d) X Y

/-- Pointwise `OR`-combination of two sets of triples. -/
def combOrSet (d : NNReal) (X Y : Set DTrip) : Set DTrip := Set.image2 (combOr d) X Y

/-- Definitional unfolding of `DTrip.combAndSet`. -/
lemma combAndSet_def (d : NNReal) (X Y : Set DTrip) :
    combAndSet d X Y = Set.image2 (combAnd d) X Y := by rfl

/-- Definitional unfolding of `DTrip.combOrSet`. -/
lemma combOrSet_def (d : NNReal) (X Y : Set DTrip) :
    combOrSet d X Y = Set.image2 (combOr d) X Y := by rfl

/-- Membership characterization for `DTrip.combAndSet`. -/
@[simp, grind =]
theorem mem_combAndSet_iff {d : NNReal} {X Y : Set DTrip} {t : DTrip} :
    t ∈ combAndSet d X Y ↔ ∃ t₁ ∈ X, ∃ t₂ ∈ Y, combAnd d t₁ t₂ = t := by rfl

/-- Membership characterization for `DTrip.combOrSet`. -/
@[simp, grind =]
theorem mem_combOrSet_iff {d : NNReal} {X Y : Set DTrip} {t : DTrip} :
    t ∈ combOrSet d X Y ↔ ∃ t₁ ∈ X, ∃ t₂ ∈ Y, combOr d t₁ t₂ = t := by rfl

/-- Symmetry of `DTrip.combAndSet`. -/
theorem combAndSet_comm (d : NNReal) (X Y : Set DTrip) :
    combAndSet d X Y = combAndSet d Y X := by
  ext t
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (combAnd_comm d a b).symm.trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (combAnd_comm d b a).symm.trans h⟩⟩

/-- Symmetry of `DTrip.combOrSet`. -/
theorem combOrSet_comm (d : NNReal) (X Y : Set DTrip) :
    combOrSet d X Y = combOrSet d Y X := by
  ext t
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (combOr_comm d a b).symm.trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (combOr_comm d b a).symm.trans h⟩⟩

/-- `combAndSet` preserves finiteness. -/
theorem combAndSet_finite {d : NNReal} {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combAndSet d X Y).Finite := Set.Finite.image2 (combAnd d) hX hY

/-- `combOrSet` preserves finiteness. -/
theorem combOrSet_finite {d : NNReal} {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combOrSet d X Y).Finite := Set.Finite.image2 (combOr d) hX hY

private lemma ncard_image2_le_mul {α β γ : Type*} (f : α → β → γ)
    {X : Set α} {Y : Set β} (hX : X.Finite) (hY : Y.Finite) :
    (Set.image2 f X Y).ncard ≤ X.ncard * Y.ncard := by
  have heq : Set.image2 f X Y = (fun p : α × β ↦ f p.1 p.2) '' (X ×ˢ Y) := by
    ext z; simp [Set.mem_image2]
  rw [heq, ← Set.ncard_prod]
  exact Set.ncard_image_le (hX.prod hY)

/-- Cardinality upper bound for `DTrip.combAndSet`. -/
theorem ncard_combAndSet_le {d : NNReal} {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combAndSet d X Y).ncard ≤ X.ncard * Y.ncard := ncard_image2_le_mul (combAnd d) hX hY

/-- Cardinality upper bound for `DTrip.combOrSet`. -/
theorem ncard_combOrSet_le {d : NNReal} {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combOrSet d X Y).ncard ≤ X.ncard * Y.ncard := ncard_image2_le_mul (combOr d) hX hY

/-- Commutation of the budget filter with `paretoMin`: `H_U(umin X) = umin(H_U(X))`. -/
theorem filterBudget_paretoMin (U : WithTop NNReal) (X : Set DTrip) :
    filterBudget U (paretoMin X) = minU U X := by
  ext t
  simp only [mem_filterBudget_iff, mem_paretoMin_iff, mem_minU_iff]
  refine ⟨fun ⟨⟨htX, hmin⟩, htU⟩ ↦ ⟨⟨htX, htU⟩, fun s hsX _ hlt ↦ hmin hsX hlt⟩, ?_⟩
  rintro ⟨⟨htX, htU⟩, hmin⟩
  exact ⟨⟨htX, fun s hsX hlt ↦ hmin hsX
    ((WithTop.coe_le_coe.mpr ((le_iff s t).mp hlt.le).1).trans htU) hlt⟩, htU⟩

private lemma filterBudget_combSet_right {f : DTrip → DTrip → DTrip}
    (hcost : ∀ t₁ t₂, (f t₁ t₂).cost = t₁.cost + t₂.cost)
    (U : WithTop NNReal) (X Y : Set DTrip) :
    filterBudget U (Set.image2 f X (filterBudget U Y)) = filterBudget U (Set.image2 f X Y) := by
  ext t
  simp only [mem_filterBudget_iff, Set.mem_image2]
  constructor
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    exact ⟨⟨t₁, ht₁, t₂, ht₂.1, rfl⟩, htU⟩
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    refine ⟨⟨t₁, ht₁, t₂, ⟨ht₂, ?_⟩, rfl⟩, htU⟩
    exact (WithTop.coe_le_coe.mpr ((hcost t₁ t₂).symm ▸ le_add_self)).trans htU

private lemma filterBudget_combSet_left {f : DTrip → DTrip → DTrip}
    (hcost : ∀ t₁ t₂, (f t₁ t₂).cost = t₁.cost + t₂.cost)
    (U : WithTop NNReal) (X Y : Set DTrip) :
    filterBudget U (Set.image2 f (filterBudget U X) Y) = filterBudget U (Set.image2 f X Y) := by
  ext t
  simp only [mem_filterBudget_iff, Set.mem_image2]
  constructor
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    exact ⟨⟨t₁, ht₁.1, t₂, ht₂, rfl⟩, htU⟩
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    refine ⟨⟨t₁, ⟨ht₁, ?_⟩, t₂, ht₂, rfl⟩, htU⟩
    exact (WithTop.coe_le_coe.mpr ((hcost t₁ t₂).symm ▸ le_self_add)).trans htU

/-- Commutation of `filterBudget` with `combAndSet` on the right. -/
theorem filterBudget_combAndSet_right (U : WithTop NNReal) (d : NNReal) (X Y : Set DTrip) :
    filterBudget U (combAndSet d X (filterBudget U Y)) = filterBudget U (combAndSet d X Y) :=
  filterBudget_combSet_right (combAnd_cost d) U X Y

/-- Commutation of `filterBudget` with `combAndSet` on the left. -/
theorem filterBudget_combAndSet_left (U : WithTop NNReal) (d : NNReal) (X Y : Set DTrip) :
    filterBudget U (combAndSet d (filterBudget U X) Y) = filterBudget U (combAndSet d X Y) :=
  filterBudget_combSet_left (combAnd_cost d) U X Y

/-- Commutation of `filterBudget` with `combOrSet` on the right. -/
theorem filterBudget_combOrSet_right (U : WithTop NNReal) (d : NNReal) (X Y : Set DTrip) :
    filterBudget U (combOrSet d X (filterBudget U Y)) = filterBudget U (combOrSet d X Y) :=
  filterBudget_combSet_right (combOr_cost d) U X Y

/-- Commutation of `filterBudget` with `combOrSet` on the left. -/
theorem filterBudget_combOrSet_left (U : WithTop NNReal) (d : NNReal) (X Y : Set DTrip) :
    filterBudget U (combOrSet d (filterBudget U X) Y) = filterBudget U (combOrSet d X Y) :=
  filterBudget_combSet_left (combOr_cost d) U X Y

private lemma paretoMin_image2_right {f : DTrip → DTrip → DTrip}
    (hmono : ∀ ⦃t₁ t₁' t₂ t₂'⦄, t₁ ≤ t₁' → t₂ ≤ t₂' → f t₁ t₂ ≤ f t₁' t₂')
    {X Y : Set DTrip} (hY : Y.Finite) :
    paretoMin (Set.image2 f X (paretoMin Y)) = paretoMin (Set.image2 f X Y) := by
  ext z
  rw [mem_paretoMin_iff, mem_paretoMin_iff]
  simp only [Set.mem_image2]
  constructor
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, hmin⟩
    refine ⟨⟨t₁, ht₁, t₂, paretoMin_subset Y ht₂, rfl⟩, fun w hw hlt ↦ ?_⟩
    rcases hw with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    obtain ⟨s₂', hs₂', hs₂'le⟩ := exists_mem_paretoMin_le hY hs₂
    exact hmin ⟨s₁, hs₁, s₂', hs₂', rfl⟩ ((hmono le_rfl hs₂'le).trans_lt hlt)
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, hmin⟩
    obtain ⟨t₂', ht₂', ht₂'le⟩ := exists_mem_paretoMin_le hY ht₂
    have heq : f t₁ t₂' = f t₁ t₂ := by
      rcases eq_or_lt_of_le (hmono le_rfl ht₂'le) with h | hlt
      · exact h
      · exact False.elim (hmin ⟨t₁, ht₁, t₂', paretoMin_subset Y ht₂', rfl⟩ hlt)
    refine ⟨⟨t₁, ht₁, t₂', ht₂', heq⟩, fun w hw hlt ↦ ?_⟩
    rcases hw with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact hmin ⟨s₁, hs₁, s₂, paretoMin_subset Y hs₂, rfl⟩ hlt

/-- Commutation of `paretoMin` with `combAndSet` on the right. -/
theorem paretoMin_combAndSet_right (d : NNReal) {X Y : Set DTrip} (hY : Y.Finite) :
    paretoMin (combAndSet d X (paretoMin Y)) = paretoMin (combAndSet d X Y) :=
  paretoMin_image2_right (fun _ _ _ _ h₁ h₂ ↦ combAnd_mono d h₁ h₂) hY

/-- Commutation of `paretoMin` with `combAndSet` on the left. -/
theorem paretoMin_combAndSet_left (d : NNReal) {X Y : Set DTrip} (hX : X.Finite) :
    paretoMin (combAndSet d (paretoMin X) Y) = paretoMin (combAndSet d X Y) := by
  rw [combAndSet_comm, paretoMin_combAndSet_right d hX, combAndSet_comm]

/-- Commutation of `paretoMin` with `combOrSet` on the right. -/
theorem paretoMin_combOrSet_right (d : NNReal) {X Y : Set DTrip} (hY : Y.Finite) :
    paretoMin (combOrSet d X (paretoMin Y)) = paretoMin (combOrSet d X Y) :=
  paretoMin_image2_right (fun _ _ _ _ h₁ h₂ ↦ combOr_mono d h₁ h₂) hY

/-- Commutation of `paretoMin` with `combOrSet` on the left. -/
theorem paretoMin_combOrSet_left (d : NNReal) {X Y : Set DTrip} (hX : X.Finite) :
    paretoMin (combOrSet d (paretoMin X) Y) = paretoMin (combOrSet d X Y) := by
  rw [combOrSet_comm, paretoMin_combOrSet_right d hX, combOrSet_comm]

/-- Commutation of `minU` with `combAndSet` on finite inputs:
`m_U(m_U(X) ▽_{d,∧} m_U(Y)) = m_U(X ▽_{d,∧} Y)`. -/
theorem minU_combAndSet_minU (U : WithTop NNReal) (d : NNReal)
    {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    minU U (combAndSet d (minU U X) (minU U Y)) = minU U (combAndSet d X Y) := by
  rw [minU_def U X, minU_def U Y, ← filterBudget_paretoMin U (combAndSet d _ _),
    paretoMin_combAndSet_left d (filterBudget_finite hX),
    paretoMin_combAndSet_right d (filterBudget_finite hY),
    filterBudget_paretoMin, minU_def,
    filterBudget_combAndSet_left, filterBudget_combAndSet_right, ← minU_def]

/-- Commutation of `minU` with `combOrSet` on finite inputs:
`m_U(m_U(X) ▽_{d,∨} m_U(Y)) = m_U(X ▽_{d,∨} Y)`. -/
theorem minU_combOrSet_minU (U : WithTop NNReal) (d : NNReal)
    {X Y : Set DTrip} (hX : X.Finite) (hY : Y.Finite) :
    minU U (combOrSet d (minU U X) (minU U Y)) = minU U (combOrSet d X Y) := by
  rw [minU_def U X, minU_def U Y, ← filterBudget_paretoMin U (combOrSet d _ _),
    paretoMin_combOrSet_left d (filterBudget_finite hX),
    paretoMin_combOrSet_right d (filterBudget_finite hY),
    filterBudget_paretoMin, minU_def,
    filterBudget_combOrSet_left, filterBudget_combOrSet_right, ← minU_def]

/-- Projection commutes with outer Pareto minimization for any finite subset `X ⊆ DTrip`:
`umin (π (umin X)) = umin (π X)`. -/
theorem paretoMin_toAttrPair_image_paretoMin {X : Set DTrip} (hX : X.Finite) :
    paretoMin (toAttrPair '' paretoMin X) = paretoMin (toAttrPair '' X) := by
  ext p
  rw [mem_paretoMin_iff, mem_paretoMin_iff]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    refine ⟨⟨x, paretoMin_subset X hx, rfl⟩, fun q hq hlt ↦ ?_⟩
    rcases hq with ⟨x', hx', rfl⟩
    obtain ⟨x'', hx'', hx''le⟩ := exists_mem_paretoMin_le hX hx'
    exact hmin ⟨x'', hx'', rfl⟩ ((toAttrPair_mono hx''le).trans_lt hlt)
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    obtain ⟨x', hx', hx'le⟩ := exists_mem_paretoMin_le hX hx
    have heq : toAttrPair x' = toAttrPair x := by
      rcases eq_or_lt_of_le (toAttrPair_mono hx'le) with h | hlt
      · exact h
      · exact False.elim (hmin ⟨x', paretoMin_subset X hx', rfl⟩ hlt)
    refine ⟨⟨x', hx', heq⟩, fun q hq hlt ↦ ?_⟩
    rcases hq with ⟨y, hy, rfl⟩
    exact hmin ⟨y, paretoMin_subset X hy, rfl⟩ hlt

end DTrip

end Papers.arxiv_2304_05812
