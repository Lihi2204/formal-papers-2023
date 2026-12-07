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

public import Papers.arxiv_2304_05812.DTrip
public import Mathlib.Algebra.Order.Interval.Set.Instances

import Mathlib.Tactic.Linarith

/-!
# Probabilistic Attribute Triple Domain (`PTrip`)

Formalizes the probabilistic attribute triple domain and gate-combination calculus of
Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`,
Section 9 and Appendix E):

- **Unit-interval probability combinators**: independent disjunctive probability
  `probStar p q = p + q - p * q` (`⋆`) and conjunctive product `probMul p q = p * q` on
  `Set.Icc (0 : ℝ) 1`, with commutativity, associativity, neutral/absorbing elements, and
  monotonicity.
- **Probabilistic triple domain `PTrip`**: triples `(c, d, p)` in
  `ℝ≥0 × ℝ≥0 × [0, 1]` with Pareto partial order
  `(c, d, p) ≤ (c', d', p') ↔ c ≤ c' ∧ d' ≤ d ∧ p' ≤ p`, projection
  `PTrip.toAttrPair : PTrip → AttrPair`, order-embedding `DTrip.toPTrip : DTrip → PTrip`,
  cost-budget filter `PTrip.filterBudget` (`H_U`), and budget-restricted Pareto front
  `PTrip.minU` (`m_U`).
- **Gate combination operators**: `PTrip.combAnd` (`△_d`), `PTrip.combOr` (`▽_d`), and set lifts
  `PTrip.combAndSet`, `PTrip.combOrSet`, with `DTrip.toPTrip` homomorphism identities,
  commutativity, monotonicity, finiteness preservation, cardinality bounds, and the commutation
  laws (Lemma 3, Eqs. (18)–(22), and `paretoMin_toAttrPair_image_paretoMin`).
- **Sharpness of finiteness**: explicit infinite subsets of `PTrip` showing that Eqs. (21)–(22)
  and `paretoMin_toAttrPair_image_paretoMin` require finiteness of the underlying sets.

## Main declarations

- `Papers.arxiv_2304_05812.probStar`, `Papers.arxiv_2304_05812.probMul`
- `Papers.arxiv_2304_05812.PTrip`, `PTrip.toAttrPair`, `DTrip.toPTrip`
- `Papers.arxiv_2304_05812.PTrip.filterBudget`, `PTrip.minU`
- `Papers.arxiv_2304_05812.PTrip.combAnd`, `PTrip.combOr`, `PTrip.combAndSet`, `PTrip.combOrSet`
- `Papers.arxiv_2304_05812.PTrip.minU_combAndSet_minU`, `PTrip.minU_combOrSet_minU`,
  `PTrip.paretoMin_toAttrPair_image_paretoMin`
- `Papers.arxiv_2304_05812.PTrip.paretoMin_toAttrPair_image_paretoMin_infinite_counterexample`,
  `PTrip.paretoMin_combAndSet_infinite_counterexample`,
  `PTrip.paretoMin_combOrSet_infinite_counterexample`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 9, Appendix E):
  - Section 9 (`PTrip` and `m_U` definitions, L790): `probStar`, `probMul`, `PTrip`,
    `PTrip.instPartialOrder`, `PTrip.toAttrPair`, `PTrip.filterBudget`, `PTrip.minU`
  - Appendix E (L1365–1370, L1459): `PTrip.combAnd`, `PTrip.combOr`, `PTrip.combAndSet`,
    `PTrip.combOrSet`, `DTrip.toPTrip`, `DTrip.toPTrip_combAnd`, `DTrip.toPTrip_combOr`
  - Lemma 3, Eqs. (18)–(22) (L1410–1435):
    `PTrip.filterBudget_paretoMin`, `PTrip.filterBudget_combAndSet_{right,left}`,
    `PTrip.filterBudget_combOrSet_{right,left}`, `PTrip.paretoMin_combAndSet_{right,left}`,
    `PTrip.paretoMin_combOrSet_{right,left}`, `PTrip.minU_combAndSet_minU`,
    `PTrip.minU_combOrSet_minU`
  - Appendix E projection claim (L1475–1477): `PTrip.paretoMin_toAttrPair_image_paretoMin`

## Formalization Notes

In `camready_heavy.tex` (`arXiv:2304.05812v1`, Appendix E, L1410–1435 and L1475–1477), Eqs.
(21)–(22) and the projection identity
`umin (π (umin X)) = umin (π X)` are stated for arbitrary subsets `X, Y ⊆ ℝ≥0 × ℝ≥0 × [0, 1]`,
while their proofs select `y' ∈ umin Y` below an arbitrary `y ∈ Y` (resp. `x' ∈ umin X` below
`x ∈ X`). This holds for all finite subsets (including all attack-tree attribute sets in the
paper), whereas on infinite subsets of `PTrip` strict descending chains need not attain a minimal
element (`PTrip.paretoMin_combAndSet_infinite_counterexample`,
`PTrip.paretoMin_combOrSet_infinite_counterexample`,
`PTrip.paretoMin_toAttrPair_image_paretoMin_infinite_counterexample`).
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function

section UnitIntervalOps

/-- Disjunctive probability combination `p ⋆ q = p + q - p * q` on `[0, 1]`, giving the union
probability of two independent events with probabilities `p` and `q`. -/
def probStar (p q : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ), by
    have hp := p.2
    have hq := q.2
    have h1 : 0 ≤ (p : ℝ) * (1 - (q : ℝ)) := mul_nonneg hp.1 (sub_nonneg.mpr hq.2)
    have h2 : 0 ≤ (1 - (p : ℝ)) * (1 - (q : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
    have heq1 : (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ) =
        (p : ℝ) * (1 - (q : ℝ)) + (q : ℝ) := by ring
    have heq2 : 1 - ((p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ)) =
        (1 - (p : ℝ)) * (1 - (q : ℝ)) := by ring
    exact ⟨by linarith [hq.1], by linarith⟩⟩

/-- Definitional unfolding of `probStar`. -/
lemma probStar_def (p q : Set.Icc (0 : ℝ) 1) :
    (probStar p q : ℝ) = (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ) := by rfl

@[simp]
theorem coe_probStar (p q : Set.Icc (0 : ℝ) 1) :
    ((probStar p q : Set.Icc (0 : ℝ) 1) : ℝ) = (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ) := by rfl

/-- Commutativity of `probStar`. -/
theorem probStar_comm (p q : Set.Icc (0 : ℝ) 1) : probStar p q = probStar q p := by
  ext; simp; ring

/-- Associativity of `probStar`. -/
theorem probStar_assoc (p q r : Set.Icc (0 : ℝ) 1) :
    probStar (probStar p q) r = probStar p (probStar q r) := by
  ext; simp; ring

@[simp]
theorem probStar_zero_left (p : Set.Icc (0 : ℝ) 1) : probStar 0 p = p := by
  ext; simp

@[simp]
theorem probStar_zero_right (p : Set.Icc (0 : ℝ) 1) : probStar p 0 = p := by
  ext; simp

@[simp]
theorem probStar_one_left (p : Set.Icc (0 : ℝ) 1) : probStar 1 p = 1 := by
  ext; simp

@[simp]
theorem probStar_one_right (p : Set.Icc (0 : ℝ) 1) : probStar p 1 = 1 := by
  ext; simp

/-- Monotonicity of `probStar` in both arguments on `[0, 1]`. -/
theorem probStar_mono {p₁ p₂ q₁ q₂ : Set.Icc (0 : ℝ) 1} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    probStar p₁ q₁ ≤ probStar p₂ q₂ := by
  change ((probStar p₁ q₁ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ (probStar p₂ q₂ : ℝ)
  rw [coe_probStar, coe_probStar]
  have hp' : (p₁ : ℝ) ≤ (p₂ : ℝ) := hp
  have hq' : (q₁ : ℝ) ≤ (q₂ : ℝ) := hq
  have hmul : (1 - (p₂ : ℝ)) * (1 - (q₂ : ℝ)) ≤ (1 - (p₁ : ℝ)) * (1 - (q₁ : ℝ)) :=
    mul_le_mul (sub_le_sub_left hp' 1) (sub_le_sub_left hq' 1)
      (sub_nonneg.mpr q₂.2.2) (sub_nonneg.mpr p₁.2.2)
  linarith

/-- Conjunctive probability combination `probMul p q = p * q` on `[0, 1]`, giving the joint
probability of two independent events with probabilities `p` and `q`. -/
def probMul (p q : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 := p * q

/-- Definitional unfolding of `probMul`. -/
lemma probMul_def (p q : Set.Icc (0 : ℝ) 1) : probMul p q = p * q := by rfl

@[simp]
theorem coe_probMul (p q : Set.Icc (0 : ℝ) 1) :
    ((probMul p q : Set.Icc (0 : ℝ) 1) : ℝ) = (p : ℝ) * (q : ℝ) := by rfl

/-- Commutativity of `probMul`. -/
theorem probMul_comm (p q : Set.Icc (0 : ℝ) 1) : probMul p q = probMul q p :=
  mul_comm p q

/-- Associativity of `probMul`. -/
theorem probMul_assoc (p q r : Set.Icc (0 : ℝ) 1) :
    probMul (probMul p q) r = probMul p (probMul q r) :=
  mul_assoc p q r

@[simp]
theorem probMul_zero_left (p : Set.Icc (0 : ℝ) 1) : probMul 0 p = 0 :=
  zero_mul p

@[simp]
theorem probMul_zero_right (p : Set.Icc (0 : ℝ) 1) : probMul p 0 = 0 :=
  mul_zero p

@[simp]
theorem probMul_one_left (p : Set.Icc (0 : ℝ) 1) : probMul 1 p = p :=
  one_mul p

@[simp]
theorem probMul_one_right (p : Set.Icc (0 : ℝ) 1) : probMul p 1 = p :=
  mul_one p

/-- Monotonicity of `probMul` in both arguments on `[0, 1]`. -/
theorem probMul_mono {p₁ p₂ q₁ q₂ : Set.Icc (0 : ℝ) 1} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    probMul p₁ q₁ ≤ probMul p₂ q₂ :=
  mul_le_mul' hp hq

/-- Canonical embedding of `[0, 1]` into `ℝ≥0`. -/
def probNNReal (p : Set.Icc (0 : ℝ) 1) : NNReal := ⟨(p : ℝ), p.2.1⟩

/-- Definitional unfolding of `probNNReal`. -/
lemma probNNReal_def (p : Set.Icc (0 : ℝ) 1) : (probNNReal p : ℝ) = (p : ℝ) := by rfl

@[simp] theorem coe_probNNReal (p : Set.Icc (0 : ℝ) 1) : (probNNReal p : ℝ) = (p : ℝ) := by rfl
@[simp] theorem probNNReal_zero : probNNReal 0 = 0 := by rfl
@[simp] theorem probNNReal_one : probNNReal 1 = 1 := by rfl

end UnitIntervalOps

/-- The probabilistic attribute triple domain `PTrip := ℝ≥0 × ℝ≥0 × [0, 1]`, ordered by
`(c, d, p) ⊑ (c', d', p') ↔ c ≤ c' ∧ d ≥ d' ∧ p ≥ p'`. -/
@[ext]
structure PTrip : Type where
  /-- Cost coordinate `c ≥ 0`. -/
  cost : NNReal
  /-- Expected damage coordinate `d ≥ 0`. -/
  damage : NNReal
  /-- Activation probability coordinate `p ∈ [0, 1]`. -/
  prob : Set.Icc (0 : ℝ) 1

namespace PTrip

/-- Pareto partial order `(c, d, p) ≤ (c', d', p') ↔ c ≤ c' ∧ d' ≤ d ∧ p' ≤ p` on `PTrip`. -/
instance instPartialOrder : PartialOrder PTrip where
  le p q := p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.prob ≤ p.prob
  le_refl p := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hqr.2.1.trans hpq.2.1, hqr.2.2.trans hpq.2.2⟩
  le_antisymm _ _ hpq hqp :=
    PTrip.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2.1 hpq.2.1)
      (le_antisymm hqp.2.2 hpq.2.2)

/-- Characterization of `≤` on `PTrip`. -/
@[simp, grind =]
theorem le_iff (p q : PTrip) :
    p ≤ q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.prob ≤ p.prob := by rfl

/-- Characterization of `<` on `PTrip`. -/
theorem lt_iff (p q : PTrip) :
    p < q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ q.prob ≤ p.prob ∧
      (p.cost < q.cost ∨ q.damage < p.damage ∨ q.prob < p.prob) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨⟨hc, hd, hp⟩, hnot⟩
    refine ⟨hc, hd, hp, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hnot ⟨le_antisymm hc hcon.1 ▸ le_rfl, le_antisymm hd hcon.2.1 ▸ le_rfl,
      le_antisymm hp hcon.2.2 ▸ le_rfl⟩
  · rintro ⟨hc, hd, hp, hlt | hlt | hlt⟩
    · exact ⟨⟨hc, hd, hp⟩, fun h ↦ hlt.not_ge h.1⟩
    · exact ⟨⟨hc, hd, hp⟩, fun h ↦ hlt.not_ge h.2.1⟩
    · exact ⟨⟨hc, hd, hp⟩, fun h ↦ hlt.not_ge h.2.2⟩

/-- Projection `π : PTrip → AttrPair` forgetting the probability coordinate. -/
def toAttrPair (t : PTrip) : AttrPair := ⟨t.cost, t.damage⟩

/-- Definitional unfolding of `PTrip.toAttrPair`. -/
lemma toAttrPair_def (t : PTrip) : t.toAttrPair = ⟨t.cost, t.damage⟩ := by rfl

@[simp] theorem toAttrPair_cost (t : PTrip) : t.toAttrPair.cost = t.cost := by rfl
@[simp] theorem toAttrPair_damage (t : PTrip) : t.toAttrPair.damage = t.damage := by rfl
@[simp] theorem toAttrPair_mk (c d : NNReal) (p : Set.Icc (0 : ℝ) 1) :
    (⟨c, d, p⟩ : PTrip).toAttrPair = ⟨c, d⟩ := by rfl

/-- The projection `PTrip.toAttrPair : PTrip → AttrPair` is monotone. -/
theorem toAttrPair_mono : Monotone toAttrPair := fun _ _ h ↦ ⟨h.1, h.2.1⟩

/-- Cost-budget filter `H_U(X) = {(c, d, p) ∈ X | c ≤ U}` for `U ∈ [0, ∞]`. -/
def filterBudget (U : WithTop NNReal) (X : Set PTrip) : Set PTrip :=
  {t ∈ X | (t.cost : WithTop NNReal) ≤ U}

/-- Definitional unfolding of `PTrip.filterBudget`. -/
lemma filterBudget_def (U : WithTop NNReal) (X : Set PTrip) :
    filterBudget U X = {t ∈ X | (t.cost : WithTop NNReal) ≤ U} := by rfl

@[simp, grind =]
theorem mem_filterBudget_iff {U : WithTop NNReal} {X : Set PTrip} {t : PTrip} :
    t ∈ filterBudget U X ↔ t ∈ X ∧ (t.cost : WithTop NNReal) ≤ U := by rfl

/-- `filterBudget U X` is a subset of `X`. -/
theorem filterBudget_subset (U : WithTop NNReal) (X : Set PTrip) :
    filterBudget U X ⊆ X := fun _ ht ↦ ht.1

@[simp]
theorem filterBudget_top (X : Set PTrip) : filterBudget ⊤ X = X := by ext t; simp

/-- `filterBudget` preserves finiteness. -/
theorem filterBudget_finite {U : WithTop NNReal} {X : Set PTrip} (hX : X.Finite) :
    (filterBudget U X).Finite :=
  hX.subset (filterBudget_subset U X)

/-- Budget-restricted Pareto minima `m_U(X) = umin_⊑ (H_U(X))`. -/
def minU (U : WithTop NNReal) (X : Set PTrip) : Set PTrip :=
  paretoMin (filterBudget U X)

/-- Definitional unfolding of `PTrip.minU`. -/
lemma minU_def (U : WithTop NNReal) (X : Set PTrip) :
    minU U X = paretoMin (filterBudget U X) := by rfl

@[simp, grind =]
theorem mem_minU_iff {U : WithTop NNReal} {X : Set PTrip} {t : PTrip} :
    t ∈ minU U X ↔ (t ∈ X ∧ (t.cost : WithTop NNReal) ≤ U) ∧
      ∀ ⦃s⦄, s ∈ X → (s.cost : WithTop NNReal) ≤ U → ¬ s < t := by
  rw [minU_def, mem_paretoMin_iff, mem_filterBudget_iff]
  simp only [mem_filterBudget_iff, and_imp]

/-- `minU U X` is a subset of `filterBudget U X`. -/
theorem minU_subset_filterBudget (U : WithTop NNReal) (X : Set PTrip) :
    minU U X ⊆ filterBudget U X :=
  paretoMin_subset _

/-- `minU U X` is a subset of `X`. -/
theorem minU_subset (U : WithTop NNReal) (X : Set PTrip) : minU U X ⊆ X :=
  (minU_subset_filterBudget U X).trans (filterBudget_subset U X)

@[simp]
theorem minU_top (X : Set PTrip) : minU ⊤ X = paretoMin X := by
  rw [minU_def, filterBudget_top]

/-- `minU` preserves finiteness. -/
theorem minU_finite {U : WithTop NNReal} {X : Set PTrip} (hX : X.Finite) :
    (minU U X).Finite :=
  (filterBudget_finite hX).subset (minU_subset_filterBudget U X)

/-- Probabilistic `AND`-gate combination `t₁ △_d t₂ = (c₁ + c₂, d₁ + d₂ + p₁ p₂ d, p₁ p₂)` on
`PTrip`, parameterized by node damage `d`. -/
def combAnd (d : NNReal) (t₁ t₂ : PTrip) : PTrip where
  cost := t₁.cost + t₂.cost
  damage := t₁.damage + t₂.damage + probNNReal (probMul t₁.prob t₂.prob) * d
  prob := probMul t₁.prob t₂.prob

/-- Probabilistic `OR`-gate combination `t₁ ▽_d t₂ = (c₁ + c₂, d₁ + d₂ + (p₁ ⋆ p₂) d, p₁ ⋆ p₂)` on
`PTrip`, parameterized by node damage `d`. -/
def combOr (d : NNReal) (t₁ t₂ : PTrip) : PTrip where
  cost := t₁.cost + t₂.cost
  damage := t₁.damage + t₂.damage + probNNReal (probStar t₁.prob t₂.prob) * d
  prob := probStar t₁.prob t₂.prob

/-- Definitional unfolding of `PTrip.combAnd`. -/
lemma combAnd_def (d : NNReal) (t₁ t₂ : PTrip) :
    combAnd d t₁ t₂ =
      ⟨t₁.cost + t₂.cost,
       t₁.damage + t₂.damage + probNNReal (probMul t₁.prob t₂.prob) * d,
       probMul t₁.prob t₂.prob⟩ := by rfl

/-- Definitional unfolding of `PTrip.combOr`. -/
lemma combOr_def (d : NNReal) (t₁ t₂ : PTrip) :
    combOr d t₁ t₂ =
      ⟨t₁.cost + t₂.cost,
       t₁.damage + t₂.damage + probNNReal (probStar t₁.prob t₂.prob) * d,
       probStar t₁.prob t₂.prob⟩ := by rfl

@[simp] theorem combAnd_cost (d : NNReal) (t₁ t₂ : PTrip) :
    (combAnd d t₁ t₂).cost = t₁.cost + t₂.cost := by rfl
@[simp] theorem combAnd_damage (d : NNReal) (t₁ t₂ : PTrip) :
    (combAnd d t₁ t₂).damage =
      t₁.damage + t₂.damage + probNNReal (probMul t₁.prob t₂.prob) * d := by rfl
@[simp] theorem combAnd_prob (d : NNReal) (t₁ t₂ : PTrip) :
    (combAnd d t₁ t₂).prob = probMul t₁.prob t₂.prob := by rfl

@[simp] theorem combOr_cost (d : NNReal) (t₁ t₂ : PTrip) :
    (combOr d t₁ t₂).cost = t₁.cost + t₂.cost := by rfl
@[simp] theorem combOr_damage (d : NNReal) (t₁ t₂ : PTrip) :
    (combOr d t₁ t₂).damage =
      t₁.damage + t₂.damage + probNNReal (probStar t₁.prob t₂.prob) * d := by rfl
@[simp] theorem combOr_prob (d : NNReal) (t₁ t₂ : PTrip) :
    (combOr d t₁ t₂).prob = probStar t₁.prob t₂.prob := by rfl

/-- Symmetry of `PTrip.combAnd`. -/
theorem combAnd_comm (d : NNReal) (t₁ t₂ : PTrip) : combAnd d t₁ t₂ = combAnd d t₂ t₁ := by
  ext <;> simp [add_comm, probMul_comm]

/-- Symmetry of `PTrip.combOr`. -/
theorem combOr_comm (d : NNReal) (t₁ t₂ : PTrip) : combOr d t₁ t₂ = combOr d t₂ t₁ := by
  ext <;> simp [add_comm, probStar_comm]

/-- Monotonicity of `PTrip.combAnd` with respect to the Pareto order on `PTrip`. -/
theorem combAnd_mono (d : NNReal) {t₁ t₁' t₂ t₂' : PTrip}
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') : combAnd d t₁ t₂ ≤ combAnd d t₁' t₂' := by
  rw [le_iff] at h₁ h₂ ⊢
  have hp : probMul t₁'.prob t₂'.prob ≤ probMul t₁.prob t₂.prob := probMul_mono h₁.2.2 h₂.2.2
  refine ⟨add_le_add h₁.1 h₂.1, add_le_add (add_le_add h₁.2.1 h₂.2.1) ?_, hp⟩
  exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_right hp d.2)

/-- Monotonicity of `PTrip.combOr` with respect to the Pareto order on `PTrip`. -/
theorem combOr_mono (d : NNReal) {t₁ t₁' t₂ t₂' : PTrip}
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') : combOr d t₁ t₂ ≤ combOr d t₁' t₂' := by
  rw [le_iff] at h₁ h₂ ⊢
  have hp : probStar t₁'.prob t₂'.prob ≤ probStar t₁.prob t₂.prob := probStar_mono h₁.2.2 h₂.2.2
  refine ⟨add_le_add h₁.1 h₂.1, add_le_add (add_le_add h₁.2.1 h₂.2.1) ?_, hp⟩
  exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_right hp d.2)

/-- Pointwise `AND`-combination `X △_d Y` of two sets of probabilistic triples. -/
def combAndSet (d : NNReal) (X Y : Set PTrip) : Set PTrip := Set.image2 (combAnd d) X Y

/-- Pointwise `OR`-combination `X ▽_d Y` of two sets of probabilistic triples. -/
def combOrSet (d : NNReal) (X Y : Set PTrip) : Set PTrip := Set.image2 (combOr d) X Y

/-- Definitional unfolding of `PTrip.combAndSet`. -/
lemma combAndSet_def (d : NNReal) (X Y : Set PTrip) :
    combAndSet d X Y = Set.image2 (combAnd d) X Y := by rfl

/-- Definitional unfolding of `PTrip.combOrSet`. -/
lemma combOrSet_def (d : NNReal) (X Y : Set PTrip) :
    combOrSet d X Y = Set.image2 (combOr d) X Y := by rfl

@[simp, grind =]
theorem mem_combAndSet_iff {d : NNReal} {X Y : Set PTrip} {t : PTrip} :
    t ∈ combAndSet d X Y ↔ ∃ t₁ ∈ X, ∃ t₂ ∈ Y, combAnd d t₁ t₂ = t := by rfl

@[simp, grind =]
theorem mem_combOrSet_iff {d : NNReal} {X Y : Set PTrip} {t : PTrip} :
    t ∈ combOrSet d X Y ↔ ∃ t₁ ∈ X, ∃ t₂ ∈ Y, combOr d t₁ t₂ = t := by rfl

/-- Symmetry of `PTrip.combAndSet`. -/
theorem combAndSet_comm (d : NNReal) (X Y : Set PTrip) :
    combAndSet d X Y = combAndSet d Y X := by
  ext t
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (combAnd_comm d a b).symm.trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (combAnd_comm d b a).symm.trans h⟩⟩

/-- Symmetry of `PTrip.combOrSet`. -/
theorem combOrSet_comm (d : NNReal) (X Y : Set PTrip) :
    combOrSet d X Y = combOrSet d Y X := by
  ext t
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (combOr_comm d a b).symm.trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (combOr_comm d b a).symm.trans h⟩⟩

/-- `PTrip.combAndSet` preserves finiteness. -/
theorem combAndSet_finite {d : NNReal} {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combAndSet d X Y).Finite := Set.Finite.image2 (combAnd d) hX hY

/-- `PTrip.combOrSet` preserves finiteness. -/
theorem combOrSet_finite {d : NNReal} {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combOrSet d X Y).Finite := Set.Finite.image2 (combOr d) hX hY

private lemma ncard_image2_le_mul {α β γ : Type*} (f : α → β → γ)
    {X : Set α} {Y : Set β} (hX : X.Finite) (hY : Y.Finite) :
    (Set.image2 f X Y).ncard ≤ X.ncard * Y.ncard := by
  have heq : Set.image2 f X Y = (fun p : α × β ↦ f p.1 p.2) '' (X ×ˢ Y) := by
    ext z; simp [Set.mem_image2]
  rw [heq, ← Set.ncard_prod]
  exact Set.ncard_image_le (hX.prod hY)

/-- Cardinality upper bound for `PTrip.combAndSet`. -/
theorem ncard_combAndSet_le {d : NNReal} {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combAndSet d X Y).ncard ≤ X.ncard * Y.ncard := ncard_image2_le_mul (combAnd d) hX hY

/-- Cardinality upper bound for `PTrip.combOrSet`. -/
theorem ncard_combOrSet_le {d : NNReal} {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    (combOrSet d X Y).ncard ≤ X.ncard * Y.ncard := ncard_image2_le_mul (combOr d) hX hY

/-- Commutation of the budget filter with `paretoMin`: `H_U(umin X) = umin(H_U(X))` on `PTrip`. -/
theorem filterBudget_paretoMin (U : WithTop NNReal) (X : Set PTrip) :
    filterBudget U (paretoMin X) = minU U X := by
  ext t
  simp only [mem_filterBudget_iff, mem_paretoMin_iff, mem_minU_iff]
  refine ⟨fun ⟨⟨htX, hmin⟩, htU⟩ ↦ ⟨⟨htX, htU⟩, fun s hsX _ hlt ↦ hmin hsX hlt⟩, ?_⟩
  rintro ⟨⟨htX, htU⟩, hmin⟩
  exact ⟨⟨htX, fun s hsX hlt ↦ hmin hsX
    ((WithTop.coe_le_coe.mpr ((le_iff s t).mp hlt.le).1).trans htU) hlt⟩, htU⟩

private lemma filterBudget_combSet_right {f : PTrip → PTrip → PTrip}
    (hcost : ∀ t₁ t₂, (f t₁ t₂).cost = t₁.cost + t₂.cost)
    (U : WithTop NNReal) (X Y : Set PTrip) :
    filterBudget U (Set.image2 f X (filterBudget U Y)) = filterBudget U (Set.image2 f X Y) := by
  ext t
  simp only [mem_filterBudget_iff, Set.mem_image2]
  constructor
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    exact ⟨⟨t₁, ht₁, t₂, ht₂.1, rfl⟩, htU⟩
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    refine ⟨⟨t₁, ht₁, t₂, ⟨ht₂, ?_⟩, rfl⟩, htU⟩
    exact (WithTop.coe_le_coe.mpr ((hcost t₁ t₂).symm ▸ le_add_self)).trans htU

private lemma filterBudget_combSet_left {f : PTrip → PTrip → PTrip}
    (hcost : ∀ t₁ t₂, (f t₁ t₂).cost = t₁.cost + t₂.cost)
    (U : WithTop NNReal) (X Y : Set PTrip) :
    filterBudget U (Set.image2 f (filterBudget U X) Y) = filterBudget U (Set.image2 f X Y) := by
  ext t
  simp only [mem_filterBudget_iff, Set.mem_image2]
  constructor
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    exact ⟨⟨t₁, ht₁.1, t₂, ht₂, rfl⟩, htU⟩
  · rintro ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, htU⟩
    refine ⟨⟨t₁, ⟨ht₁, ?_⟩, t₂, ht₂, rfl⟩, htU⟩
    exact (WithTop.coe_le_coe.mpr ((hcost t₁ t₂).symm ▸ le_self_add)).trans htU

/-- Commutation of `PTrip.filterBudget` with `PTrip.combAndSet` on the right. -/
theorem filterBudget_combAndSet_right (U : WithTop NNReal) (d : NNReal) (X Y : Set PTrip) :
    filterBudget U (combAndSet d X (filterBudget U Y)) = filterBudget U (combAndSet d X Y) :=
  filterBudget_combSet_right (combAnd_cost d) U X Y

/-- Commutation of `PTrip.filterBudget` with `PTrip.combAndSet` on the left. -/
theorem filterBudget_combAndSet_left (U : WithTop NNReal) (d : NNReal) (X Y : Set PTrip) :
    filterBudget U (combAndSet d (filterBudget U X) Y) = filterBudget U (combAndSet d X Y) :=
  filterBudget_combSet_left (combAnd_cost d) U X Y

/-- Commutation of `PTrip.filterBudget` with `PTrip.combOrSet` on the right. -/
theorem filterBudget_combOrSet_right (U : WithTop NNReal) (d : NNReal) (X Y : Set PTrip) :
    filterBudget U (combOrSet d X (filterBudget U Y)) = filterBudget U (combOrSet d X Y) :=
  filterBudget_combSet_right (combOr_cost d) U X Y

/-- Commutation of `PTrip.filterBudget` with `PTrip.combOrSet` on the left. -/
theorem filterBudget_combOrSet_left (U : WithTop NNReal) (d : NNReal) (X Y : Set PTrip) :
    filterBudget U (combOrSet d (filterBudget U X) Y) = filterBudget U (combOrSet d X Y) :=
  filterBudget_combSet_left (combOr_cost d) U X Y

private lemma paretoMin_image2_right {f : PTrip → PTrip → PTrip}
    (hmono : ∀ ⦃t₁ t₁' t₂ t₂'⦄, t₁ ≤ t₁' → t₂ ≤ t₂' → f t₁ t₂ ≤ f t₁' t₂')
    {X Y : Set PTrip} (hY : Y.Finite) :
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

/-- Commutation of `paretoMin` with `PTrip.combAndSet` on the right for finite `Y`. -/
theorem paretoMin_combAndSet_right (d : NNReal) {X Y : Set PTrip} (hY : Y.Finite) :
    paretoMin (combAndSet d X (paretoMin Y)) = paretoMin (combAndSet d X Y) :=
  paretoMin_image2_right (fun _ _ _ _ h₁ h₂ ↦ combAnd_mono d h₁ h₂) hY

/-- Commutation of `paretoMin` with `PTrip.combAndSet` on the left for finite `X`. -/
theorem paretoMin_combAndSet_left (d : NNReal) {X Y : Set PTrip} (hX : X.Finite) :
    paretoMin (combAndSet d (paretoMin X) Y) = paretoMin (combAndSet d X Y) := by
  rw [combAndSet_comm, paretoMin_combAndSet_right d hX, combAndSet_comm]

/-- Commutation of `paretoMin` with `PTrip.combOrSet` on the right for finite `Y`. -/
theorem paretoMin_combOrSet_right (d : NNReal) {X Y : Set PTrip} (hY : Y.Finite) :
    paretoMin (combOrSet d X (paretoMin Y)) = paretoMin (combOrSet d X Y) :=
  paretoMin_image2_right (fun _ _ _ _ h₁ h₂ ↦ combOr_mono d h₁ h₂) hY

/-- Commutation of `paretoMin` with `PTrip.combOrSet` on the left for finite `X`. -/
theorem paretoMin_combOrSet_left (d : NNReal) {X Y : Set PTrip} (hX : X.Finite) :
    paretoMin (combOrSet d (paretoMin X) Y) = paretoMin (combOrSet d X Y) := by
  rw [combOrSet_comm, paretoMin_combOrSet_right d hX, combOrSet_comm]

/-- Commutation of `PTrip.minU` with `PTrip.combAndSet` on finite inputs:
`m_U(m_U(X) △_d m_U(Y)) = m_U(X △_d Y)`. -/
theorem minU_combAndSet_minU (U : WithTop NNReal) (d : NNReal)
    {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    minU U (combAndSet d (minU U X) (minU U Y)) = minU U (combAndSet d X Y) := by
  rw [minU_def U X, minU_def U Y, ← filterBudget_paretoMin U (combAndSet d _ _),
    paretoMin_combAndSet_left d (filterBudget_finite hX),
    paretoMin_combAndSet_right d (filterBudget_finite hY),
    filterBudget_paretoMin, minU_def,
    filterBudget_combAndSet_left, filterBudget_combAndSet_right, ← minU_def]

/-- Commutation of `PTrip.minU` with `PTrip.combOrSet` on finite inputs:
`m_U(m_U(X) ▽_d m_U(Y)) = m_U(X ▽_d Y)`. -/
theorem minU_combOrSet_minU (U : WithTop NNReal) (d : NNReal)
    {X Y : Set PTrip} (hX : X.Finite) (hY : Y.Finite) :
    minU U (combOrSet d (minU U X) (minU U Y)) = minU U (combOrSet d X Y) := by
  rw [minU_def U X, minU_def U Y, ← filterBudget_paretoMin U (combOrSet d _ _),
    paretoMin_combOrSet_left d (filterBudget_finite hX),
    paretoMin_combOrSet_right d (filterBudget_finite hY),
    filterBudget_paretoMin, minU_def,
    filterBudget_combOrSet_left, filterBudget_combOrSet_right, ← minU_def]

/-- Projection commutes with outer Pareto minimization for any finite subset `X ⊆ PTrip`:
`umin (π (umin X)) = umin (π X)`. -/
theorem paretoMin_toAttrPair_image_paretoMin {X : Set PTrip} (hX : X.Finite) :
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

/-- On the infinite set `X = {(0, 0, 1 - 1 / (n + 1)) | n ∈ ℕ} ⊆ PTrip`, `paretoMin X` is empty
while `paretoMin (toAttrPair '' X) = {(0, 0)}`, showing finiteness is essential in
`paretoMin_toAttrPair_image_paretoMin`. -/
theorem paretoMin_toAttrPair_image_paretoMin_infinite_counterexample :
    paretoMin (toAttrPair '' paretoMin
      {t : PTrip | ∃ n : ℕ, t = ⟨0, 0, ⟨1 - 1 / ((n : ℝ) + 1),
        ⟨sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg)
          (add_nonneg n.cast_nonneg zero_le_one)),
         sub_le_self 1 (div_nonneg zero_le_one (add_nonneg n.cast_nonneg zero_le_one))⟩⟩⟩}) ≠
    paretoMin (toAttrPair ''
      {t : PTrip | ∃ n : ℕ, t = ⟨0, 0, ⟨1 - 1 / ((n : ℝ) + 1),
        ⟨sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg)
          (add_nonneg n.cast_nonneg zero_le_one)),
         sub_le_self 1 (div_nonneg zero_le_one (add_nonneg n.cast_nonneg zero_le_one))⟩⟩⟩}) := by
  let pSeq (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨1 - 1 / ((n : ℝ) + 1),
      ⟨sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg)
        (add_nonneg n.cast_nonneg zero_le_one)),
       sub_le_self 1 (div_nonneg zero_le_one (add_nonneg n.cast_nonneg zero_le_one))⟩⟩
  let X : Set PTrip := {t : PTrip | ∃ n : ℕ, t = ⟨0, 0, pSeq n⟩}
  change paretoMin (toAttrPair '' paretoMin X) ≠ paretoMin (toAttrPair '' X)
  have hempty : paretoMin X = ∅ := by
    ext t
    simp only [mem_paretoMin_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨n, rfl⟩ hmin
    have hsucc_mem : (⟨0, 0, pSeq (n + 1)⟩ : PTrip) ∈ X := ⟨n + 1, rfl⟩
    refine hmin hsucc_mem ?_
    rw [lt_iff]
    refine ⟨le_rfl, le_rfl, ?_, .inr (.inr ?_)⟩
    · change (pSeq n : ℝ) ≤ (pSeq (n + 1) : ℝ)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
        push_cast
        exact one_div_lt_one_div_of_lt hpos (by linarith)
      exact sub_le_sub_left hlt.le 1
    · change (pSeq n : ℝ) < (pSeq (n + 1) : ℝ)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
        push_cast
        exact one_div_lt_one_div_of_lt hpos (by linarith)
      exact sub_lt_sub_left hlt 1
  intro heq
  rw [hempty, Set.image_empty] at heq
  have hmemR : (⟨0, 0⟩ : AttrPair) ∈ paretoMin (toAttrPair '' X) := by
    rw [mem_paretoMin_iff]
    refine ⟨⟨⟨0, 0, pSeq 0⟩, ⟨0, rfl⟩, rfl⟩, ?_⟩
    rintro q ⟨_, ⟨n, rfl⟩, rfl⟩ hlt
    exact lt_irrefl _ hlt
  rw [← heq, mem_paretoMin_iff] at hmemR
  exact hmemR.1

private lemma combZero_infinite_witness :
    let X : Set PTrip := {⟨0, 0, 0⟩, ⟨1, 20, 0⟩}
    let Y : Set PTrip :=
      insert ⟨2, 10, 0⟩ {t : PTrip | ∃ n : ℕ, t = ⟨1 / ((n : NNReal) + 1), 0, 0⟩}
    (⟨2, 10, 0⟩ : PTrip) ∈ paretoMin (combAndSet 0 X (paretoMin Y)) ∧
      (⟨2, 10, 0⟩ : PTrip) ∉ paretoMin (combAndSet 0 X Y) ∧
      combOrSet 0 X (paretoMin Y) = combAndSet 0 X (paretoMin Y) ∧
      combOrSet 0 X Y = combAndSet 0 X Y := by
  intro X Y
  have hYmin : paretoMin Y = {⟨2, 10, 0⟩} := by
    ext t
    rw [mem_paretoMin_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨htY, hmin⟩
      rcases htY with rfl | ⟨n, rfl⟩
      · rfl
      · exfalso
        have hsucc : (⟨1 / (((n + 1 : ℕ) : NNReal) + 1), 0, 0⟩ : PTrip) ∈ Y :=
          .inr ⟨n + 1, rfl⟩
        refine hmin hsucc ?_
        rw [lt_iff]
        have hlt : (1 / (((n + 1 : ℕ) : NNReal) + 1) : NNReal) < 1 / ((n : NNReal) + 1) := by
          rw [← NNReal.coe_lt_coe]; push_cast
          exact one_div_lt_one_div_of_lt (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)
        exact ⟨hlt.le, le_rfl, le_rfl, .inl hlt⟩
    · rintro rfl
      refine ⟨.inl rfl, ?_⟩
      rintro s (rfl | ⟨n, rfl⟩) hlt
      · exact lt_irrefl _ hlt
      · have hd : (10 : NNReal) ≤ 0 := ((le_iff _ _).mp hlt.le).2.1
        norm_num at hd
  have hmemL : (⟨2, 10, 0⟩ : PTrip) ∈ paretoMin (combAndSet 0 X (paretoMin Y)) := by
    rw [hYmin, mem_paretoMin_iff]
    refine ⟨⟨⟨0, 0, 0⟩, .inl rfl, ⟨2, 10, 0⟩, rfl, by ext <;> simp⟩, ?_⟩
    rintro s ⟨t₁, ht₁ | ht₁, t₂, ht₂, rfl⟩ hlt
    · rw [ht₁, Set.mem_singleton_iff.mp ht₂] at hlt
      have heq : combAnd 0 ⟨0, 0, 0⟩ ⟨2, 10, 0⟩ = ⟨2, 10, 0⟩ := by ext <;> simp
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · rw [ht₁, Set.mem_singleton_iff.mp ht₂] at hlt
      have hc : (3 : NNReal) ≤ 2 := by simpa using ((le_iff _ _).mp hlt.le).1
      norm_num at hc
  have hnotR : (⟨2, 10, 0⟩ : PTrip) ∉ paretoMin (combAndSet 0 X Y) := by
    rw [mem_paretoMin_iff]
    rintro ⟨-, hmin⟩
    have hdom_mem :
        combAnd 0 ⟨1, 20, 0⟩ ⟨1 / (((1 : ℕ) : NNReal) + 1), 0, 0⟩ ∈ combAndSet 0 X Y :=
      ⟨⟨1, 20, 0⟩, .inr rfl, ⟨1 / (((1 : ℕ) : NNReal) + 1), 0, 0⟩, .inr ⟨1, rfl⟩, rfl⟩
    refine hmin hdom_mem ?_
    rw [lt_iff]
    refine ⟨?_, ?_, ?_, .inl ?_⟩
    · rw [combAnd_cost, ← NNReal.coe_le_coe]; push_cast; norm_num
    · rw [combAnd_damage, ← NNReal.coe_le_coe]; push_cast; norm_num
    · simp
    · rw [combAnd_cost, ← NNReal.coe_lt_coe]; push_cast; norm_num
  have hprobX : ∀ t ∈ X, t.prob = 0 := by rintro t (rfl | rfl) <;> rfl
  have hprobY : ∀ t ∈ Y, t.prob = 0 := by rintro t (rfl | ⟨n, rfl⟩) <;> rfl
  have heqSet : ∀ Z : Set PTrip, (∀ t ∈ Z, t.prob = 0) → combOrSet 0 X Z = combAndSet 0 X Z := by
    intro Z hZ
    ext w
    simp only [mem_combOrSet_iff, mem_combAndSet_iff]
    refine ⟨fun ⟨t₁, ht₁, t₂, ht₂, hw⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, ?_⟩,
      fun ⟨t₁, ht₁, t₂, ht₂, hw⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, ?_⟩⟩ <;>
    · rw [← hw]; ext <;> simp [hprobX t₁ ht₁, hZ t₂ ht₂]
  exact ⟨hmemL, hnotR, heqSet _ (fun t ht ↦ hprobY t (paretoMin_subset Y ht)), heqSet Y hprobY⟩

/-- Explicit infinite counterexample showing `paretoMin (combAndSet d X (paretoMin Y)) ≠
paretoMin (combAndSet d X Y)` when `Y ⊆ PTrip` is infinite. -/
theorem paretoMin_combAndSet_infinite_counterexample :
    paretoMin (combAndSet 0 ({⟨0, 0, 0⟩, ⟨1, 20, 0⟩} : Set PTrip)
      (paretoMin (insert ⟨2, 10, 0⟩
        {t : PTrip | ∃ n : ℕ, t = ⟨1 / ((n : NNReal) + 1), 0, 0⟩}))) ≠
    paretoMin (combAndSet 0 ({⟨0, 0, 0⟩, ⟨1, 20, 0⟩} : Set PTrip)
      (insert ⟨2, 10, 0⟩ {t : PTrip | ∃ n : ℕ, t = ⟨1 / ((n : NNReal) + 1), 0, 0⟩})) := by
  obtain ⟨hmem, hnot, -, -⟩ := combZero_infinite_witness
  intro heq
  exact hnot (heq ▸ hmem)

/-- Explicit infinite counterexample showing `paretoMin (combOrSet d X (paretoMin Y)) ≠
paretoMin (combOrSet d X Y)` when `Y ⊆ PTrip` is infinite. -/
theorem paretoMin_combOrSet_infinite_counterexample :
    paretoMin (combOrSet 0 ({⟨0, 0, 0⟩, ⟨1, 20, 0⟩} : Set PTrip)
      (paretoMin (insert ⟨2, 10, 0⟩
        {t : PTrip | ∃ n : ℕ, t = ⟨1 / ((n : NNReal) + 1), 0, 0⟩}))) ≠
    paretoMin (combOrSet 0 ({⟨0, 0, 0⟩, ⟨1, 20, 0⟩} : Set PTrip)
      (insert ⟨2, 10, 0⟩ {t : PTrip | ∃ n : ℕ, t = ⟨1 / ((n : NNReal) + 1), 0, 0⟩})) := by
  obtain ⟨hmem, hnot, hOr1, hOr2⟩ := combZero_infinite_witness
  rw [hOr1, hOr2]
  intro heq
  exact hnot (heq ▸ hmem)

end PTrip

namespace DTrip

/-- Canonical order-embedding of deterministic attribute triples `DTrip` into probabilistic
attribute triples `PTrip` sending `reached = true` to `1` and `reached = false` to `0`. -/
def toPTrip (t : DTrip) : PTrip where
  cost := t.cost
  damage := t.damage
  prob := if t.reached then 1 else 0

/-- Definitional unfolding of `DTrip.toPTrip`. -/
lemma toPTrip_def (t : DTrip) : t.toPTrip = ⟨t.cost, t.damage, if t.reached then 1 else 0⟩ := by rfl

@[simp] theorem toPTrip_cost (t : DTrip) : t.toPTrip.cost = t.cost := by rfl
@[simp] theorem toPTrip_damage (t : DTrip) : t.toPTrip.damage = t.damage := by rfl
@[simp] theorem toPTrip_prob (t : DTrip) : t.toPTrip.prob = if t.reached then 1 else 0 := by rfl

/-- Projecting `t.toPTrip` to `AttrPair` recovers `t.toAttrPair`. -/
@[simp]
theorem toPTrip_toAttrPair (t : DTrip) : t.toPTrip.toAttrPair = t.toAttrPair := by
  rw [PTrip.toAttrPair_def, toPTrip_cost, toPTrip_damage, DTrip.toAttrPair_def]

/-- `DTrip.toPTrip` is injective. -/
theorem toPTrip_injective : Function.Injective toPTrip := by
  intro t₁ t₂ h
  have hc : t₁.cost = t₂.cost := congrArg PTrip.cost h
  have hd : t₁.damage = t₂.damage := congrArg PTrip.damage h
  have hp : t₁.toPTrip.prob = t₂.toPTrip.prob := congrArg PTrip.prob h
  have hb : t₁.reached = t₂.reached := by
    cases h1 : t₁.reached <;> cases h2 : t₂.reached <;> simp [h1, h2] at hp ⊢
  exact DTrip.ext hc hd hb

/-- `DTrip.toPTrip` is an order-embedding with respect to `≤`. -/
theorem toPTrip_le_iff {t₁ t₂ : DTrip} : t₁.toPTrip ≤ t₂.toPTrip ↔ t₁ ≤ t₂ := by
  rw [PTrip.le_iff, DTrip.le_iff]
  simp only [toPTrip_cost, toPTrip_damage, toPTrip_prob]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases t₁.reached <;> cases t₂.reached <;> simp

/-- `DTrip.toPTrip` preserves and reflects strict Pareto dominance `<`. -/
@[simp]
theorem toPTrip_lt_iff {t₁ t₂ : DTrip} : t₁.toPTrip < t₂.toPTrip ↔ t₁ < t₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, toPTrip_le_iff, toPTrip_le_iff]

/-- `DTrip.toPTrip` intertwines `DTrip.combAnd` with `PTrip.combAnd`. -/
theorem toPTrip_combAnd (d : NNReal) (t₁ t₂ : DTrip) :
    (DTrip.combAnd d t₁ t₂).toPTrip = PTrip.combAnd d t₁.toPTrip t₂.toPTrip := by
  cases h1 : t₁.reached <;> cases h2 : t₂.reached <;>
    ext <;> simp [h1, h2]

/-- `DTrip.toPTrip` intertwines `DTrip.combOr` with `PTrip.combOr`. -/
theorem toPTrip_combOr (d : NNReal) (t₁ t₂ : DTrip) :
    (DTrip.combOr d t₁ t₂).toPTrip = PTrip.combOr d t₁.toPTrip t₂.toPTrip := by
  cases h1 : t₁.reached <;> cases h2 : t₂.reached <;>
    ext <;> simp [h1, h2]

end DTrip

end Papers.arxiv_2304_05812
