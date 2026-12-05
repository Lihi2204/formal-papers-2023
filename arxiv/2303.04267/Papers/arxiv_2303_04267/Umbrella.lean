module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "An extension of Birkhoff's
   representation theorem to infinite distributive lattices", arXiv:2303.04267 (v2),
   https://arxiv.org/abs/2303.04267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04267.Archetypes
public import Papers.arxiv_2303_04267.ChainConditions
public import Papers.arxiv_2303_04267.ErrataWitnesses
public import Papers.arxiv_2303_04267.Representation

/-!
# An Extension of Birkhoff's Representation Theorem to Infinite Distributive Lattices

Lean 4 formalization of **Dale R. Worley**, *An extension of Birkhoff's representation theorem to
infinite distributive lattices*, `arXiv:2303.04267v2` (13 March 2023). All definitions, lemmas, and
theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no external megatheorems and no unproven conjecture hypotheses.

## Mathematical Overview and Module Structure

- **Finite and Locally Finite Order-Ideal Representations**
  (`Papers.arxiv_2303_04267.Representation`):
  - Finite-join characterization of join-irreducible elements
    (`Papers.arxiv_2303_04267.supIrred_iff_not_exists_finset_lt_sup_eq`,
    `Papers.arxiv_2303_04267.exists_empty_finset_lt_sup_eq_bot`) and binary weak
    join-irreducibility (`Papers.arxiv_2303_04267.IsWeakJoinIrred`) demonstrating why including
    $\bot$ yields two distinct order ideals $\varnothing$ and $\{\bot\}$ and raises the finite
    order-ideal count from $|L|$ to $|L| + 1$
    (`Papers.arxiv_2303_04267.bot_ne_Iic_bot_isWeakJoinIrred`,
    `Papers.arxiv_2303_04267.natCard_lowerSet_isWeakJoinIrred`,
    `Papers.arxiv_2303_04267.isEmpty_orderIso_lowerSet_isWeakJoinIrred`).
  - Birkhoff's representation theorem for finite distributive lattices:
    `Papers.arxiv_2303_04267.birkhoffFiniteOrderIso` (`L ≃o LowerSet {x : L // SupIrred x}` on
    `[DistribLattice L] [Finite L] [Nonempty L]`).
  - Alias `Papers.arxiv_2303_04267.FiniteLowerSet` for the canonical lattice
    `Order.FiniteLowerSet` (`PaperLib.Order.UpperLower.FiniteLowerSet`) and poset recovery
    `Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso`.
  - Extended Birkhoff representation for locally finite distributive lattices with a least element:
    `Papers.arxiv_2303_04267.birkhoffExtensionOrderIso`
    (`L ≃o FiniteLowerSet {x : L // SupIrred x}` on
    `[DistribLattice L] [LocallyFiniteOrder L] [OrderBot L]`), explicit interval-finiteness form
    `Papers.arxiv_2303_04267.birkhoffExtensionOfFiniteIcc`, Mathlib-subtype form
    `Papers.arxiv_2303_04267.birkhoffExtensionSubtypeOrderIso`, and join-irreducible poset
    classification `Papers.arxiv_2303_04267.nonempty_orderIso_iff_supIrred_of_locallyFinite`.
- **Motivating Combinatorial Archetypes** (`Papers.arxiv_2303_04267.Archetypes`):
  - Young's lattice (`YoungDiagram`) realized as the finite order ideals of the positive quadrant
    $\mathbb{P}^2$ (`ℕ+ × ℕ+`) via
    `Papers.arxiv_2303_04267.youngDiagramOrderIsoFiniteLowerSetQuadrant`, with
    `Papers.arxiv_2303_04267.supIrredYoungDiagramOrderIsoQuadrant` and
    `Papers.arxiv_2303_04267.birkhoffExtension_youngDiagram_quadrant`.
  - Shifted shapes (`ShiftedYoungDiagram`) realized as the distributive lattice
    (`Papers.arxiv_2303_04267.distribLatticeShiftedYoungDiagram`) of finite order ideals of the
    octant $\{(x, y) \in \mathbb{P}^2 \mid x \ge y\}$ via
    `Papers.arxiv_2303_04267.shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`, with
    `Papers.arxiv_2303_04267.supIrredShiftedYoungDiagramOrderIsoOctant` and
    `Papers.arxiv_2303_04267.birkhoffExtension_shiftedYoungDiagram_octant`.
- **Chain-Condition Characterizations** (`Papers.arxiv_2303_04267.ChainConditions`):
  - Equivalences for the descending chain condition (`Papers.arxiv_2303_04267.wellFoundedLT_tfae`)
    and bounded ascending chain condition (`Papers.arxiv_2303_04267.HasNoBddInfiniteAscChain`,
    `Papers.arxiv_2303_04267.hasNoBddInfiniteAscChain_tfae`,
    `Papers.arxiv_2303_04267.hasNoBddInfiniteAscChain_iff_no_bdd_infinite_chain`).
  - Proof steps via unique minimal element (`Papers.arxiv_2303_04267.exists_bot_of_wellFoundedLT`,
    `Papers.arxiv_2303_04267.orderBotOfWellFoundedLT`), infinite relative join-irreducibles in an
    infinite interval (`Papers.arxiv_2303_04267.infinite_supIrred_Icc_of_infinite`), infinite
    Ramsey chain-or-antichain dichotomy
    (`Papers.arxiv_2303_04267.exists_infinite_chain_or_antichain`), and strictly ascending prefix
    joins (`Papers.arxiv_2303_04267.strictMono_prefixSup_of_antichain_supIrred`).
  - Main equivalence `Papers.arxiv_2303_04267.chain_conditions_iff_locallyFinite_and_hasBot` and
    `Papers.arxiv_2303_04267.chain_conditions_tfae`.
- **Source Discrepancy and Hypothesis-Sharpness Witnesses**
  (`Papers.arxiv_2303_04267.ErrataWitnesses`):
  - Counterexamples and forward implications distinguishing well-partial-ordering
    (`WellQuasiOrderedLE`) from `WellFoundedLT` on `Finset ℕ`
    (`Papers.arxiv_2303_04267.finset_nat_locallyFinite_not_wellQuasiOrderedLE`,
    `Papers.arxiv_2303_04267.locallyFinite_and_hasBot_of_wellQuasiOrderedLE`), lower-endpoint
    inequalities for prefix joins in $[x, y]$
    (`Papers.arxiv_2303_04267.lt_prefixSup_of_supIrred_Icc`,
    `Papers.arxiv_2303_04267.finset_nat_prefixSup_not_lt_left`), and independence witnesses for
    the two chain conditions (`Papers.arxiv_2303_04267.int_hasNoBddInfiniteAscChain_not_hasBot`,
    `Papers.arxiv_2303_04267.withTop_nat_wellFoundedLT_not_locallyFinite`).
- **Combined Chain-Condition Representation and Intended-Domain Benchmarks** (this module):
  - `Papers.arxiv_2303_04267.birkhoffExtensionOfChainConditions` and
    `Papers.arxiv_2303_04267.birkhoffExtensionOfWellFounded` combining the chain-condition
    characterization directly with the extended order-ideal isomorphism.
  - `Papers.arxiv_2303_04267.youngDiagram_joint_intended_domain_benchmark` and
    `Papers.arxiv_2303_04267.shiftedYoungDiagram_joint_intended_domain_benchmark` verifying all
    premises and representations simultaneously on `YoungDiagram` and `ShiftedYoungDiagram`.

## Main declarations

- `Papers.arxiv_2303_04267.birkhoffFiniteOrderIso`
- `Papers.arxiv_2303_04267.supIrred_iff_not_exists_finset_lt_sup_eq`
- `Papers.arxiv_2303_04267.FiniteLowerSet`
- `Papers.arxiv_2303_04267.birkhoffExtensionOrderIso`
- `Papers.arxiv_2303_04267.birkhoffExtensionSubtypeOrderIso`
- `Papers.arxiv_2303_04267.youngDiagramOrderIsoFiniteLowerSetQuadrant`
- `Papers.arxiv_2303_04267.shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`
- `Papers.arxiv_2303_04267.distribLatticeShiftedYoungDiagram`
- `Papers.arxiv_2303_04267.chain_conditions_iff_locallyFinite_and_hasBot`
- `Papers.arxiv_2303_04267.birkhoffExtensionOfChainConditions`
- `Papers.arxiv_2303_04267.youngDiagram_joint_intended_domain_benchmark`
- `Papers.arxiv_2303_04267.shiftedYoungDiagram_joint_intended_domain_benchmark`

## Source correspondence

- `main.tex` (`arXiv:2303.04267v2`), Theorem 1 (lines 46–61) and
  $\hat{0}$ join-irreducibility remark (lines 63–70):
  `Papers.arxiv_2303_04267.Representation`.
- `main.tex` (`arXiv:2303.04267v2`), Young-lattice and shifted-shape
  archetypes (lines 72–89): `Papers.arxiv_2303_04267.Archetypes`.
- `main.tex` (`arXiv:2303.04267v2`), Theorem 2 (lines 92–142):
  `Papers.arxiv_2303_04267.Representation`.
- `main.tex` (`arXiv:2303.04267v2`), Theorem 3 and proof
  (lines 144–211): `Papers.arxiv_2303_04267.ChainConditions`,
  `Papers.arxiv_2303_04267.ErrataWitnesses`, and this umbrella module.
-/

public section

namespace Papers.arxiv_2303_04267

/-- Direct synthesis of the two main results of `arXiv:2303.04267v2`: any nonempty distributive
lattice $L$ containing no infinite descending chains and no bounded infinite ascending chains is
order-isomorphic to the lattice `FiniteLowerSet {x : L // SupIrred x}` of finite order ideals of
its join-irreducible elements, sending $x \mapsto \{p \mid p \le x\}$ with inverse
$S \mapsto \bigvee S$. -/
noncomputable def birkhoffExtensionOfChainConditions (L : Type*) [DistribLattice L] [Nonempty L]
    (hDesc : ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n)
    (hAsc : ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b) :
    L ≃o FiniteLowerSet {x : L // SupIrred x} :=
  let _ : WellFoundedLT L := (wellFoundedLT_iff_not_exists_descending_chain L).mpr hDesc
  let _ : OrderBot L := orderBotOfWellFoundedLT L
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  birkhoffExtensionOrderIso L

/-- Definitional unfolding of `birkhoffExtensionOfChainConditions`. -/
lemma birkhoffExtensionOfChainConditions_def (L : Type*) [DistribLattice L] [Nonempty L]
    (hDesc : ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n)
    (hAsc : ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b) :
    birkhoffExtensionOfChainConditions L hDesc hAsc =
      (let _ : WellFoundedLT L := (wellFoundedLT_iff_not_exists_descending_chain L).mpr hDesc
      let _ : OrderBot L := orderBotOfWellFoundedLT L
      let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
      birkhoffExtensionOrderIso L) := by
  unfold birkhoffExtensionOfChainConditions
  rfl

/-- Membership characterization for `birkhoffExtensionOfChainConditions`: a join-irreducible element
$p$ belongs to the image of $x \in L$ if and only if $p \le x$. -/
@[simp, grind =] theorem mem_birkhoffExtensionOfChainConditions_iff {L : Type*} [DistribLattice L]
    [Nonempty L] (hDesc : ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n)
    (hAsc : ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b)
    {x : L} {p : {x : L // SupIrred x}} :
    p ∈ birkhoffExtensionOfChainConditions L hDesc hAsc x ↔ p.1 ≤ x := by
  let _ : WellFoundedLT L := (wellFoundedLT_iff_not_exists_descending_chain L).mpr hDesc
  let _ : OrderBot L := orderBotOfWellFoundedLT L
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  rw [birkhoffExtensionOfChainConditions_def]
  exact mem_birkhoffExtensionOrderIso_iff

/-- Inverse evaluation of `birkhoffExtensionOfChainConditions` at a finite order ideal $S$. -/
theorem birkhoffExtensionOfChainConditions_symm_apply {L : Type*} [DistribLattice L] [Nonempty L]
    [OrderBot L] (hDesc : ¬ ∃ a : ℕ → L, ∀ n, a (n + 1) < a n)
    (hAsc : ¬ ∃ (a : ℕ → L) (b : L), (∀ n, a n < a (n + 1)) ∧ ∀ n, a n < b)
    (S : FiniteLowerSet {x : L // SupIrred x}) :
    (birkhoffExtensionOfChainConditions L hDesc hAsc).symm S =
      S.finite'.toFinset.sup Subtype.val := by
  let wf : WellFoundedLT L := (wellFoundedLT_iff_not_exists_descending_chain L).mpr hDesc
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  have hbot : @orderBotOfWellFoundedLT L _ _ wf = ‹OrderBot L› := Subsingleton.elim _ _
  rw [birkhoffExtensionOfChainConditions_def]
  dsimp only
  rw [hbot, birkhoffExtensionOrderIso_symm_apply]

/-- Typeclass formulation of `birkhoffExtensionOfChainConditions` under `[WellFoundedLT L]` and
`HasNoBddInfiniteAscChain L`. -/
noncomputable def birkhoffExtensionOfWellFounded (L : Type*) [DistribLattice L] [Nonempty L]
    [WellFoundedLT L] (hAsc : HasNoBddInfiniteAscChain L) :
    L ≃o FiniteLowerSet {x : L // SupIrred x} :=
  let _ : OrderBot L := orderBotOfWellFoundedLT L
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  birkhoffExtensionOrderIso L

/-- Membership characterization for `birkhoffExtensionOfWellFounded`. -/
@[simp, grind =] theorem mem_birkhoffExtensionOfWellFounded_iff {L : Type*} [DistribLattice L]
    [Nonempty L] [WellFoundedLT L] (hAsc : HasNoBddInfiniteAscChain L)
    {x : L} {p : {x : L // SupIrred x}} :
    p ∈ birkhoffExtensionOfWellFounded L hAsc x ↔ p.1 ≤ x := by
  let _ : OrderBot L := orderBotOfWellFoundedLT L
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  unfold birkhoffExtensionOfWellFounded
  exact mem_birkhoffExtensionOrderIso_iff

/-- Inverse evaluation of `birkhoffExtensionOfWellFounded` at a finite order ideal $S$. -/
theorem birkhoffExtensionOfWellFounded_symm_apply {L : Type*} [DistribLattice L] [Nonempty L]
    [WellFoundedLT L] [OrderBot L] (hAsc : HasNoBddInfiniteAscChain L)
    (S : FiniteLowerSet {x : L // SupIrred x}) :
    (birkhoffExtensionOfWellFounded L hAsc).symm S =
      S.finite'.toFinset.sup Subtype.val := by
  let _ : LocallyFiniteOrder L := locallyFiniteOrderOfChainConditions L hAsc
  have hbot : orderBotOfWellFoundedLT L = ‹OrderBot L› := Subsingleton.elim _ _
  unfold birkhoffExtensionOfWellFounded
  dsimp only
  rw [hbot, birkhoffExtensionOrderIso_symm_apply]

/-- Joint non-vacuity verification on the paper's archetype infinite distributive lattice
`YoungDiagram`: Young's lattice is infinite, has least element `⊥`, is locally finite, satisfies
both chain conditions (`WellFoundedLT` and `HasNoBddInfiniteAscChain`), and is canonically
order-isomorphic both to `FiniteLowerSet {μ : YoungDiagram // SupIrred μ}` and to
`FiniteLowerSet (ℕ+ × ℕ+)`. -/
theorem youngDiagram_joint_intended_domain_benchmark :
    Infinite YoungDiagram ∧
      (∀ μ ν : YoungDiagram, (Set.Icc μ ν).Finite) ∧
      (∃ bot : YoungDiagram, ∀ μ : YoungDiagram, bot ≤ μ) ∧
      WellFoundedLT YoungDiagram ∧
      HasNoBddInfiniteAscChain YoungDiagram ∧
      Nonempty (YoungDiagram ≃o FiniteLowerSet {μ : YoungDiagram // SupIrred μ}) ∧
      Nonempty (YoungDiagram ≃o FiniteLowerSet (ℕ+ × ℕ+)) := by
  let _ : LocallyFiniteOrder YoungDiagram := locallyFiniteOrderYoungDiagram
  exact ⟨infinite_youngDiagram,
    Set.finite_Icc,
    ⟨⊥, fun _ ↦ bot_le⟩,
    wellFoundedLT_of_locallyFiniteOrder_of_orderBot YoungDiagram,
    hasNoBddInfiniteAscChain_of_locallyFiniteOrder YoungDiagram,
    ⟨birkhoffExtensionOrderIso YoungDiagram⟩,
    ⟨youngDiagramOrderIsoFiniteLowerSetQuadrant⟩⟩

/-- Joint non-vacuity verification on the paper's shifted-shape archetype `ShiftedYoungDiagram`:
under its distributive lattice structure `distribLatticeShiftedYoungDiagram`, the lattice of
shifted shapes is infinite, locally finite, has least element `⊥`, satisfies both chain conditions
(`WellFoundedLT` and `HasNoBddInfiniteAscChain`), and is canonically order-isomorphic both to
`FiniteLowerSet {S : ShiftedYoungDiagram // SupIrred S}` and to
`FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1}`. -/
theorem shiftedYoungDiagram_joint_intended_domain_benchmark :
    let _ : DistribLattice ShiftedYoungDiagram := distribLatticeShiftedYoungDiagram
    Infinite ShiftedYoungDiagram ∧
      (∀ S₁ S₂ : ShiftedYoungDiagram, (Set.Icc S₁ S₂).Finite) ∧
      (∃ bot : ShiftedYoungDiagram, ∀ S : ShiftedYoungDiagram, bot ≤ S) ∧
      WellFoundedLT ShiftedYoungDiagram ∧
      HasNoBddInfiniteAscChain ShiftedYoungDiagram ∧
      Nonempty (ShiftedYoungDiagram ≃o
        FiniteLowerSet {S : ShiftedYoungDiagram // SupIrred S}) ∧
      Nonempty (ShiftedYoungDiagram ≃o
        FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1}) := by
  dsimp only
  let _ : DistribLattice ShiftedYoungDiagram := distribLatticeShiftedYoungDiagram
  let _ : LocallyFiniteOrder ShiftedYoungDiagram := locallyFiniteOrderShiftedYoungDiagram
  exact ⟨infinite_shiftedYoungDiagram,
    Set.finite_Icc,
    ⟨⊥, fun _ ↦ bot_le⟩,
    wellFoundedLT_of_locallyFiniteOrder_of_orderBot ShiftedYoungDiagram,
    hasNoBddInfiniteAscChain_of_locallyFiniteOrder ShiftedYoungDiagram,
    ⟨birkhoffExtensionOrderIso ShiftedYoungDiagram⟩,
    ⟨shiftedYoungDiagramOrderIsoFiniteLowerSetOctant⟩⟩

end Papers.arxiv_2303_04267
