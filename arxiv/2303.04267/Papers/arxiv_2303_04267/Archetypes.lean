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

public import Papers.arxiv_2303_04267.Representation
public import PaperLib.Combinatorics.Young.ShiftedPlanePartition
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval

/-!
# Motivating Combinatorial Archetypes: Young's Lattice and Shifted Shapes

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
two motivating infinite distributive-lattice archetypes from Dale R. Worley, *An extension of
Birkhoff's representation theorem to infinite distributive lattices* (`arXiv:2303.04267v2`,
`main.tex` lines 72–89):

1. **Young's lattice (`YoungDiagram`)**: canonical order isomorphism
   `youngDiagramOrderIsoFiniteLowerSetQuadrant : YoungDiagram ≃o FiniteLowerSet (ℕ+ × ℕ+)`
   identifying Ferrers diagrams / unshifted shapes with finite order ideals of the positive
   quadrant $\mathbb{P}^2 = \mathbb{N}_+ \times \mathbb{N}_+$, local finiteness
   (`locallyFiniteOrderYoungDiagram`), infinitude (`infinite_youngDiagram`), identification of
   join-irreducible Young diagrams with $\mathbb{P}^2$ (`supIrredYoungDiagramOrderIsoQuadrant`),
   and explicit compatibility with the extended Birkhoff representation
   (`birkhoffExtension_youngDiagram_quadrant`).
2. **Shifted shapes (`ShiftedYoungDiagram`)**: canonical order isomorphism
   `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant` identifying shifted Young diagrams with finite
   order ideals of the positive octant $\{(x, y) \in \mathbb{P}^2 \mid x \ge y\}$
   (`{p : ℕ+ × ℕ+ // p.2 ≤ p.1}`), together with the induced distributive lattice structure
   (`distribLatticeShiftedYoungDiagram`), local finiteness
   (`locallyFiniteOrderShiftedYoungDiagram`), infinitude (`infinite_shiftedYoungDiagram`),
   identification of join-irreducible shifted shapes with the octant
   (`supIrredShiftedYoungDiagramOrderIsoOctant`), and explicit compatibility with the extended
   Birkhoff representation (`birkhoffExtension_shiftedYoungDiagram_octant`).

## Main declarations

- `Papers.arxiv_2303_04267.natProdOrderIsoQuadrant`
- `Papers.arxiv_2303_04267.youngDiagramOrderIsoFiniteLowerSetNatProd`
- `Papers.arxiv_2303_04267.youngDiagramOrderIsoFiniteLowerSetQuadrant`
- `Papers.arxiv_2303_04267.locallyFiniteOrderYoungDiagram`
- `Papers.arxiv_2303_04267.infinite_youngDiagram`
- `Papers.arxiv_2303_04267.supIrredYoungDiagramOrderIsoQuadrant`
- `Papers.arxiv_2303_04267.birkhoffExtension_youngDiagram_quadrant`
- `Papers.arxiv_2303_04267.shiftedGridOrderIsoOctant`
- `Papers.arxiv_2303_04267.shiftedYoungDiagramOrderIsoFiniteLowerSetGrid`
- `Papers.arxiv_2303_04267.shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`
- `Papers.arxiv_2303_04267.distribLatticeShiftedYoungDiagram`
- `Papers.arxiv_2303_04267.locallyFiniteOrderShiftedYoungDiagram`
- `Papers.arxiv_2303_04267.infinite_shiftedYoungDiagram`
- `Papers.arxiv_2303_04267.supIrredShiftedYoungDiagramOrderIsoOctant`
- `Papers.arxiv_2303_04267.birkhoffExtension_shiftedYoungDiagram_octant`
-/

public section

namespace Papers.arxiv_2303_04267

/-! ### Young's Lattice as Finite Order Ideals of the Positive Quadrant $\mathbb{P}^2$ -/

section YoungLatticeQuadrant

/-- Coordinate shift `(i, j) ↦ (i + 1, j + 1)` identifying `ℕ × ℕ` with the positive quadrant
$\mathbb{P}^2 = \mathbb{N}_+ \times \mathbb{N}_+$. -/
def natProdOrderIsoQuadrant : (ℕ × ℕ) ≃o (ℕ+ × ℕ+) where
  toFun c := (Nat.succPNat c.1, Nat.succPNat c.2)
  invFun p := (p.1.natPred, p.2.natPred)
  left_inv c := Prod.ext (OrderIso.pnatIsoNat.right_inv c.1) (OrderIso.pnatIsoNat.right_inv c.2)
  right_inv p := Prod.ext (OrderIso.pnatIsoNat.left_inv p.1) (OrderIso.pnatIsoNat.left_inv p.2)
  map_rel_iff' {c₁ c₂} := by
    change (Nat.succPNat c₁.1 ≤ Nat.succPNat c₂.1 ∧ Nat.succPNat c₁.2 ≤ Nat.succPNat c₂.2) ↔
      (c₁.1 ≤ c₂.1 ∧ c₁.2 ≤ c₂.2)
    rw [Nat.succPNat_le_succPNat, Nat.succPNat_le_succPNat]

/-- Forward evaluation of `natProdOrderIsoQuadrant`. -/
@[simp, grind =] theorem natProdOrderIsoQuadrant_apply (c : ℕ × ℕ) :
    natProdOrderIsoQuadrant c = (Nat.succPNat c.1, Nat.succPNat c.2) := by
  unfold natProdOrderIsoQuadrant
  rfl

/-- Inverse evaluation of `natProdOrderIsoQuadrant`. -/
@[simp, grind =] theorem natProdOrderIsoQuadrant_symm_apply (p : ℕ+ × ℕ+) :
    natProdOrderIsoQuadrant.symm p = (p.1.natPred, p.2.natPred) := by
  unfold natProdOrderIsoQuadrant
  rfl

/-- Canonical order isomorphism between `YoungDiagram` and `FiniteLowerSet (ℕ × ℕ)`. -/
noncomputable def youngDiagramOrderIsoFiniteLowerSetNatProd :
    YoungDiagram ≃o FiniteLowerSet (ℕ × ℕ) where
  toFun μ := ⟨⟨(μ.cells : Set (ℕ × ℕ)), μ.isLowerSet⟩, μ.cells.finite_toSet⟩
  invFun I :=
    { cells := I.finite'.toFinset
      isLowerSet := by rw [Set.Finite.coe_toFinset]; exact I.lower }
  left_inv μ := by ext c; simp
  right_inv I := by ext c; simp
  map_rel_iff' := Iff.rfl

/-- Cell-membership characterization for `youngDiagramOrderIsoFiniteLowerSetNatProd`. -/
@[simp, grind =] theorem mem_youngDiagramOrderIsoFiniteLowerSetNatProd_iff {μ : YoungDiagram}
    {c : ℕ × ℕ} :
    c ∈ youngDiagramOrderIsoFiniteLowerSetNatProd μ ↔ c ∈ μ := Iff.rfl

/-- Cell-membership characterization for `(youngDiagramOrderIsoFiniteLowerSetNatProd).symm`. -/
@[simp, grind =] theorem mem_youngDiagramOrderIsoFiniteLowerSetNatProd_symm_iff
    {I : FiniteLowerSet (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ youngDiagramOrderIsoFiniteLowerSetNatProd.symm I ↔ c ∈ I :=
  Set.Finite.mem_toFinset _

/-- **Young's Lattice as Finite Order Ideals of the Positive Quadrant $\mathbb{P}^2$**: canonical
order isomorphism `YoungDiagram ≃o FiniteLowerSet (ℕ+ × ℕ+)` induced by the 1-indexed coordinate
shift `(i, j) ↦ (i + 1, j + 1)`. -/
noncomputable def youngDiagramOrderIsoFiniteLowerSetQuadrant :
    YoungDiagram ≃o FiniteLowerSet (ℕ+ × ℕ+) :=
  youngDiagramOrderIsoFiniteLowerSetNatProd.trans
    (Order.FiniteLowerSet.map natProdOrderIsoQuadrant)

/-- Definitional unfolding of `youngDiagramOrderIsoFiniteLowerSetQuadrant`. -/
lemma youngDiagramOrderIsoFiniteLowerSetQuadrant_def :
    youngDiagramOrderIsoFiniteLowerSetQuadrant =
      youngDiagramOrderIsoFiniteLowerSetNatProd.trans
        (Order.FiniteLowerSet.map natProdOrderIsoQuadrant) := by
  unfold youngDiagramOrderIsoFiniteLowerSetQuadrant
  rfl

/-- Cell-membership characterization for `youngDiagramOrderIsoFiniteLowerSetQuadrant`: a positive
grid point $(x, y) \in \mathbb{N}_+ \times \mathbb{N}_+$ belongs to the finite order ideal of $\mu$
if and only if $(x - 1, y - 1) \in \mu$. -/
@[simp, grind =] theorem mem_youngDiagramOrderIsoFiniteLowerSetQuadrant_iff {μ : YoungDiagram}
    {p : ℕ+ × ℕ+} :
    p ∈ youngDiagramOrderIsoFiniteLowerSetQuadrant μ ↔ (p.1.natPred, p.2.natPred) ∈ μ := by
  rw [youngDiagramOrderIsoFiniteLowerSetQuadrant_def, OrderIso.trans_apply,
    Order.FiniteLowerSet.mem_map, mem_youngDiagramOrderIsoFiniteLowerSetNatProd_iff,
    natProdOrderIsoQuadrant_symm_apply]

/-- Cell-membership characterization for `(youngDiagramOrderIsoFiniteLowerSetQuadrant).symm`. -/
@[simp, grind =] theorem mem_youngDiagramOrderIsoFiniteLowerSetQuadrant_symm_iff
    {I : FiniteLowerSet (ℕ+ × ℕ+)} {c : ℕ × ℕ} :
    c ∈ youngDiagramOrderIsoFiniteLowerSetQuadrant.symm I ↔
      (Nat.succPNat c.1, Nat.succPNat c.2) ∈ I := by
  rw [youngDiagramOrderIsoFiniteLowerSetQuadrant_def, OrderIso.symm_trans_apply,
    mem_youngDiagramOrderIsoFiniteLowerSetNatProd_symm_iff, Order.FiniteLowerSet.symm_map,
    Order.FiniteLowerSet.mem_map, OrderIso.symm_symm, natProdOrderIsoQuadrant_apply]

/-- Local finiteness of Young's lattice (`LocallyFiniteOrder YoungDiagram`), transferred across
`youngDiagramOrderIsoFiniteLowerSetQuadrant`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderYoungDiagram : LocallyFiniteOrder YoungDiagram :=
  youngDiagramOrderIsoFiniteLowerSetQuadrant.locallyFiniteOrder

/-- `LocallyFiniteOrderBot` structure on the positive quadrant `ℕ+ × ℕ+`. -/
@[instance_reducible]
def locallyFiniteOrderBotQuadrant : LocallyFiniteOrderBot (ℕ+ × ℕ+) :=
  let _ : DecidableLE (ℕ+ × ℕ+) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  inferInstance

/-- Young's lattice `YoungDiagram` is infinite, witnessed by the injective family of rectangular
principal ideals indexed by `ℕ+ × ℕ+`. -/
theorem infinite_youngDiagram : Infinite YoungDiagram := by
  let _ : LocallyFiniteOrderBot (ℕ+ × ℕ+) := locallyFiniteOrderBotQuadrant
  exact Infinite.of_injective
    (fun p : ℕ+ × ℕ+ ↦
      youngDiagramOrderIsoFiniteLowerSetQuadrant.symm (Order.FiniteLowerSet.Iic p))
    (youngDiagramOrderIsoFiniteLowerSetQuadrant.symm.injective.comp
      Order.FiniteLowerSet.Iic_injective)

/-- Canonical order isomorphism identifying the join-irreducible Young diagrams
`{μ : YoungDiagram // SupIrred μ}` (nonempty rectangles) with the positive quadrant `ℕ+ × ℕ+`. -/
noncomputable def supIrredYoungDiagramOrderIsoQuadrant :
    {μ : YoungDiagram // SupIrred μ} ≃o (ℕ+ × ℕ+) :=
  let _ : LocallyFiniteOrderBot (ℕ+ × ℕ+) := locallyFiniteOrderBotQuadrant
  youngDiagramOrderIsoFiniteLowerSetQuadrant.supIrredCongr.trans
    (Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso (ℕ+ × ℕ+)).symm

private lemma coe_supIrredYoungDiagramOrderIsoQuadrant_symm (p : ℕ+ × ℕ+) :
    (supIrredYoungDiagramOrderIsoQuadrant.symm p).1 =
      youngDiagramOrderIsoFiniteLowerSetQuadrant.symm (Order.FiniteLowerSet.Iic p) := by
  let _ : LocallyFiniteOrderBot (ℕ+ × ℕ+) := locallyFiniteOrderBotQuadrant
  unfold supIrredYoungDiagramOrderIsoQuadrant
  rw [OrderIso.symm_trans_apply, OrderIso.symm_symm]
  exact congrArg youngDiagramOrderIsoFiniteLowerSetQuadrant.symm
    (Order.FiniteLowerSet.coe_supIrredFiniteLowerSetOrderIso_apply p)

/-- Explicit agreement of the extended Birkhoff isomorphism on `YoungDiagram` with
`youngDiagramOrderIsoFiniteLowerSetQuadrant` upon identifying `{μ : YoungDiagram // SupIrred μ}`
with `ℕ+ × ℕ+`. -/
theorem birkhoffExtension_youngDiagram_quadrant :
    (let _ : LocallyFiniteOrder YoungDiagram := locallyFiniteOrderYoungDiagram
    (birkhoffExtensionOrderIso YoungDiagram).trans
      (Order.FiniteLowerSet.map supIrredYoungDiagramOrderIsoQuadrant)) =
      youngDiagramOrderIsoFiniteLowerSetQuadrant := by
  let _ : LocallyFiniteOrder YoungDiagram := locallyFiniteOrderYoungDiagram
  let _ : LocallyFiniteOrderBot (ℕ+ × ℕ+) := locallyFiniteOrderBotQuadrant
  ext μ p
  change p ∈ Order.FiniteLowerSet.map supIrredYoungDiagramOrderIsoQuadrant
      (birkhoffExtensionOrderIso YoungDiagram μ) ↔
    p ∈ youngDiagramOrderIsoFiniteLowerSetQuadrant μ
  rw [Order.FiniteLowerSet.mem_map, mem_birkhoffExtensionOrderIso_iff,
    coe_supIrredYoungDiagramOrderIsoQuadrant_symm,
    youngDiagramOrderIsoFiniteLowerSetQuadrant.symm_apply_le, Order.FiniteLowerSet.Iic_le_iff]

end YoungLatticeQuadrant

/-! ### Shifted Shapes as the Distributive Lattice of Finite Order Ideals of the Octant -/

section ShiftedShapesOctant

/-- Coordinate order isomorphism between the 0-indexed shifted grid
`{c : ℕ × ℕ // c.1 ≤ c.2}` (row `i ≤` column `j`) and the positive octant
`{p : ℕ+ × ℕ+ // p.2 ≤ p.1}` ($\{(x, y) \in \mathbb{P}^2 \mid x \ge y\}$), sending $(i, j)$ to
$(x, y) = (j + 1, i + 1)$. -/
def shiftedGridOrderIsoOctant :
    {c : ℕ × ℕ // c.1 ≤ c.2} ≃o {p : ℕ+ × ℕ+ // p.2 ≤ p.1} where
  toFun c := ⟨(Nat.succPNat c.1.2, Nat.succPNat c.1.1), Nat.succPNat_le_succPNat.mpr c.2⟩
  invFun p := ⟨(p.1.2.natPred, p.1.1.natPred), PNat.natPred_le_natPred.mpr p.2⟩
  left_inv c := Subtype.ext (Prod.ext
    (OrderIso.pnatIsoNat.right_inv c.1.1)
    (OrderIso.pnatIsoNat.right_inv c.1.2))
  right_inv p := Subtype.ext (Prod.ext
    (OrderIso.pnatIsoNat.left_inv p.1.1)
    (OrderIso.pnatIsoNat.left_inv p.1.2))
  map_rel_iff' {c₁ c₂} := by
    change (Nat.succPNat c₁.1.2 ≤ Nat.succPNat c₂.1.2 ∧
        Nat.succPNat c₁.1.1 ≤ Nat.succPNat c₂.1.1) ↔
      (c₁.1.1 ≤ c₂.1.1 ∧ c₁.1.2 ≤ c₂.1.2)
    rw [Nat.succPNat_le_succPNat, Nat.succPNat_le_succPNat, and_comm]

/-- Forward coordinate evaluation of `shiftedGridOrderIsoOctant`. -/
@[simp, grind =] theorem coe_shiftedGridOrderIsoOctant_apply (c : {c : ℕ × ℕ // c.1 ≤ c.2}) :
    (shiftedGridOrderIsoOctant c).1 = (Nat.succPNat c.1.2, Nat.succPNat c.1.1) := by
  unfold shiftedGridOrderIsoOctant
  rfl

/-- Inverse coordinate evaluation of `shiftedGridOrderIsoOctant`. -/
@[simp, grind =] theorem coe_shiftedGridOrderIsoOctant_symm_apply
    (p : {p : ℕ+ × ℕ+ // p.2 ≤ p.1}) :
    (shiftedGridOrderIsoOctant.symm p).1 = (p.1.2.natPred, p.1.1.natPred) := by
  unfold shiftedGridOrderIsoOctant
  rfl

/-- Unshifted Young diagram reconstructed from a finite lower set $I$ of the shifted grid
`{c : ℕ × ℕ // c.1 ≤ c.2}`, placing `(i, k)` in `unshiftedDiagram I` whenever `(i, i + k) ∈ I`. -/
private noncomputable def unshiftedDiagram (I : FiniteLowerSet {c : ℕ × ℕ // c.1 ≤ c.2}) :
    YoungDiagram where
  cells := I.finite'.toFinset.image (fun c ↦ (c.1.1, c.1.2 - c.1.1))
  isLowerSet := by
    rintro ⟨i₂, k₂⟩ ⟨i₁, k₁⟩ ⟨hi : i₁ ≤ i₂, hk : k₁ ≤ k₂⟩ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem ⊢
    rcases hmem with ⟨⟨⟨r, s⟩, hrs⟩, hmemI, heq⟩
    dsimp only at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hI₂ : (⟨(r, s), hrs⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) ∈ I :=
      (Set.Finite.mem_toFinset _).mp hmemI
    have hrs_le : r ≤ s := hrs
    have hle_grid : (⟨(i₁, i₁ + k₁), Nat.le_add_right i₁ k₁⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) ≤
        ⟨(r, s), hrs⟩ := by
      change i₁ ≤ r ∧ i₁ + k₁ ≤ s
      omega
    exact ⟨⟨(i₁, i₁ + k₁), Nat.le_add_right i₁ k₁⟩,
      (Set.Finite.mem_toFinset _).mpr (I.lower hle_grid hI₂),
      Prod.ext rfl (Nat.add_sub_cancel_left i₁ k₁)⟩

/-- Membership characterization for `unshiftedDiagram`. -/
private lemma mem_unshiftedDiagram_iff (I : FiniteLowerSet {c : ℕ × ℕ // c.1 ≤ c.2}) (i k : ℕ) :
    (i, k) ∈ unshiftedDiagram I ↔
      (⟨(i, i + k), Nat.le_add_right i k⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) ∈ I := by
  change (i, k) ∈ I.finite'.toFinset.image (fun c ↦ (c.1.1, c.1.2 - c.1.1)) ↔ _
  rw [Finset.mem_image]
  refine ⟨fun ⟨⟨⟨r, s⟩, hrs⟩, hmem, heq⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · dsimp only at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have heq_sub :
        (⟨(r, r + (s - r)), Nat.le_add_right r (s - r)⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) =
          ⟨(r, s), hrs⟩ :=
      Subtype.ext (Prod.ext rfl (Nat.add_sub_of_le hrs))
    rw [heq_sub]
    exact (Set.Finite.mem_toFinset _).mp hmem
  · exact ⟨⟨(i, i + k), Nat.le_add_right i k⟩, (Set.Finite.mem_toFinset _).mpr hmem,
      Prod.ext rfl (Nat.add_sub_cancel_left i k)⟩

/-- Downward closure inside the shifted grid `{c : ℕ × ℕ // c.1 ≤ c.2}` forces strict decrease of
positive row lengths: if `(i + 1, i + 1 + k) ∈ I`, then `(i, i + (k + 1)) = (i, i + 1 + k) ∈ I`
because `i ≤ i + 1` and `i ≤ i + 1 + k`. -/
private lemma isStrictPartition_unshiftedDiagram (I : FiniteLowerSet {c : ℕ × ℕ // c.1 ≤ c.2}) :
    (unshiftedDiagram I).IsStrictPartition := by
  rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
  intro i hi_pos
  rcases Nat.eq_zero_or_pos ((unshiftedDiagram I).rowLen (i + 1)) with h0 | hsucc_pos
  · omega
  · let k := (unshiftedDiagram I).rowLen (i + 1) - 1
    have hk_mem : (i + 1, k) ∈ unshiftedDiagram I :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt hsucc_pos Nat.one_pos)
    rw [mem_unshiftedDiagram_iff] at hk_mem
    have hle_grid :
        (⟨(i, i + (k + 1)), Nat.le_add_right i (k + 1)⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) ≤
          ⟨(i + 1, i + 1 + k), Nat.le_add_right (i + 1) k⟩ := by
      change i ≤ i + 1 ∧ i + (k + 1) ≤ i + 1 + k
      omega
    have hprev : (i, k + 1) ∈ unshiftedDiagram I :=
      (mem_unshiftedDiagram_iff I i (k + 1)).mpr (I.lower hle_grid hk_mem)
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hprev
    omega

/-- Forward map sending a `ShiftedYoungDiagram` to its finite lower set in the shifted grid
`{c : ℕ × ℕ // c.1 ≤ c.2}`. -/
private def shiftedToFiniteLowerSetGrid (S : ShiftedYoungDiagram) :
    FiniteLowerSet {c : ℕ × ℕ // c.1 ≤ c.2} where
  toLowerSet :=
    { carrier := {c : {c : ℕ × ℕ // c.1 ≤ c.2} | c.1 ∈ S}
      lower' := by
        rintro ⟨⟨i₂, j₂⟩, _⟩ ⟨⟨i₁, j₁⟩, hij₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ (hmem : (i₂, j₂) ∈ S)
        exact ShiftedYoungDiagram.up_left_mem S hi hij₁ hj hmem }
  finite' := by
    exact ((S.cells.finite_toSet).preimage Subtype.val_injective.injOn).subset
      fun _ hc ↦ ShiftedYoungDiagram.mem_cells.mpr hc

/-- Cell-membership characterization for `shiftedToFiniteLowerSetGrid`. -/
private lemma mem_shiftedToFiniteLowerSetGrid_iff {S : ShiftedYoungDiagram}
    {c : {c : ℕ × ℕ // c.1 ≤ c.2}} :
    c ∈ shiftedToFiniteLowerSetGrid S ↔ c.1 ∈ S := Iff.rfl

/-- Canonical order isomorphism between `ShiftedYoungDiagram` and finite lower sets of the 0-indexed
shifted grid `{c : ℕ × ℕ // c.1 ≤ c.2}`. -/
noncomputable def shiftedYoungDiagramOrderIsoFiniteLowerSetGrid :
    ShiftedYoungDiagram ≃o FiniteLowerSet {c : ℕ × ℕ // c.1 ≤ c.2} where
  toFun := shiftedToFiniteLowerSetGrid
  invFun I := ⟨unshiftedDiagram I, by exact isStrictPartition_unshiftedDiagram I⟩
  left_inv S := by
    apply SetLike.ext
    rintro ⟨i, j⟩
    rw [ShiftedYoungDiagram.mem_iff, ShiftedYoungDiagram.mem_iff]
    refine and_congr_right fun hij ↦ ?_
    change j < i + (unshiftedDiagram (shiftedToFiniteLowerSetGrid S)).rowLen i ↔
      j < i + S.shape.rowLen i
    have hmem := mem_unshiftedDiagram_iff (shiftedToFiniteLowerSetGrid S) i (j - i)
    rw [mem_shiftedToFiniteLowerSetGrid_iff] at hmem
    change (i, j - i) ∈ unshiftedDiagram (shiftedToFiniteLowerSetGrid S) ↔
      (i, i + (j - i)) ∈ S at hmem
    rw [Nat.add_sub_of_le hij, YoungDiagram.mem_iff_lt_rowLen, ShiftedYoungDiagram.mem_iff] at hmem
    exact ⟨fun h ↦ (hmem.mp (by omega)).2, fun h ↦ by have := hmem.mpr ⟨hij, h⟩; omega⟩
  right_inv I := by
    apply SetLike.ext
    rintro ⟨⟨i, j⟩, hij⟩
    rw [mem_shiftedToFiniteLowerSetGrid_iff]
    change (i, j) ∈ (⟨unshiftedDiagram I, _⟩ : ShiftedYoungDiagram) ↔
      (⟨(i, j), hij⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) ∈ I
    rw [ShiftedYoungDiagram.mem_iff]
    simp only [hij, true_and]
    have hmem := mem_unshiftedDiagram_iff I i (j - i)
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    have heq : (⟨(i, i + (j - i)), Nat.le_add_right i (j - i)⟩ : {c : ℕ × ℕ // c.1 ≤ c.2}) =
        ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext rfl (Nat.add_sub_of_le hij))
    rw [heq] at hmem
    exact ⟨fun h ↦ hmem.mp (by omega), fun h ↦ by have := hmem.mpr h; omega⟩
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ h hc⟩
    rcases c with ⟨i, j⟩
    exact @h ⟨(i, j), (ShiftedYoungDiagram.mem_iff.mp hc).1⟩ hc

/-- Cell-membership characterization for `shiftedYoungDiagramOrderIsoFiniteLowerSetGrid`. -/
@[simp, grind =] theorem mem_shiftedYoungDiagramOrderIsoFiniteLowerSetGrid_iff
    {S : ShiftedYoungDiagram} {c : {c : ℕ × ℕ // c.1 ≤ c.2}} :
    c ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetGrid S ↔ c.1 ∈ S := Iff.rfl

/-- **Shifted Shapes as Finite Order Ideals of the Octant**: canonical order isomorphism between
`ShiftedYoungDiagram` and `FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1}`
($\{(x, y) \in \mathbb{P}^2 \mid x \ge y\}$), sending row-column cell `(i, j)` with `i ≤ j` to
`(x, y) = (j + 1, i + 1)`. -/
noncomputable def shiftedYoungDiagramOrderIsoFiniteLowerSetOctant :
    ShiftedYoungDiagram ≃o FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1} :=
  shiftedYoungDiagramOrderIsoFiniteLowerSetGrid.trans
    (Order.FiniteLowerSet.map shiftedGridOrderIsoOctant)

/-- Definitional unfolding of `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`. -/
lemma shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_def :
    shiftedYoungDiagramOrderIsoFiniteLowerSetOctant =
      shiftedYoungDiagramOrderIsoFiniteLowerSetGrid.trans
        (Order.FiniteLowerSet.map shiftedGridOrderIsoOctant) := by
  unfold shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
  rfl

/-- Octant-membership characterization for `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`: a
point $(x, y)$ in the octant $x \ge y$ belongs to the finite order ideal of $S$ if and only if
$(y - 1, x - 1) \in S$. -/
@[simp, grind =] theorem mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff
    {S : ShiftedYoungDiagram} {p : {p : ℕ+ × ℕ+ // p.2 ≤ p.1}} :
    p ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S ↔
      (p.1.2.natPred, p.1.1.natPred) ∈ S := by
  rw [shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_def, OrderIso.trans_apply,
    Order.FiniteLowerSet.mem_map, mem_shiftedYoungDiagramOrderIsoFiniteLowerSetGrid_iff,
    coe_shiftedGridOrderIsoOctant_symm_apply]

/-- Membership characterization for `(shiftedYoungDiagramOrderIsoFiniteLowerSetOctant).symm` on
shifted grid cells `(i, j)` with `i ≤ j`. -/
@[grind =] theorem mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_symm_iff
    {I : FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1}} {i j : ℕ} (hij : i ≤ j) :
    (i, j) ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm I ↔
      (⟨(Nat.succPNat j, Nat.succPNat i), Nat.succPNat_le_succPNat.mpr hij⟩ :
        {p : ℕ+ × ℕ+ // p.2 ≤ p.1}) ∈ I := by
  have h := mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff
    (S := shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm I)
    (p := ⟨(Nat.succPNat j, Nat.succPNat i), Nat.succPNat_le_succPNat.mpr hij⟩)
  rw [OrderIso.apply_symm_apply] at h
  have hi : (Nat.succPNat i).natPred = i := OrderIso.pnatIsoNat.right_inv i
  have hj : (Nat.succPNat j).natPred = j := OrderIso.pnatIsoNat.right_inv j
  change _ ↔ (i.succPNat.natPred, j.succPNat.natPred) ∈
    shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm I at h
  rw [hi, hj] at h
  exact h.symm

/-- `LocallyFiniteOrderBot` structure on the octant `{p : ℕ+ × ℕ+ // p.2 ≤ p.1}`. -/
@[instance_reducible]
def locallyFiniteOrderBotOctant : LocallyFiniteOrderBot {p : ℕ+ × ℕ+ // p.2 ≤ p.1} :=
  let _ : LocallyFiniteOrderBot (ℕ+ × ℕ+) := locallyFiniteOrderBotQuadrant
  inferInstance

/-- The poset of shifted shapes `ShiftedYoungDiagram` is infinite. -/
theorem infinite_shiftedYoungDiagram : Infinite ShiftedYoungDiagram := by
  let _ : LocallyFiniteOrderBot {p : ℕ+ × ℕ+ // p.2 ≤ p.1} := locallyFiniteOrderBotOctant
  have _ : Infinite {p : ℕ+ × ℕ+ // p.2 ≤ p.1} :=
    Infinite.of_injective
      (fun n : ℕ ↦ (⟨(Nat.succPNat n, 1), (Nat.succPNat n).2⟩ : {p : ℕ+ × ℕ+ // p.2 ≤ p.1}))
      (fun _ _ h ↦ Nat.succPNat_injective (Prod.mk.inj (Subtype.mk.inj h)).1)
  exact Infinite.of_injective
    (fun p : {p : ℕ+ × ℕ+ // p.2 ≤ p.1} ↦
      shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm (Order.FiniteLowerSet.Iic p))
    (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm.injective.comp
      Order.FiniteLowerSet.Iic_injective)

/-- Canonical order isomorphism identifying the join-irreducible finite order ideals of the octant
`{I : FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1} // SupIrred I}` with the octant
`{p : ℕ+ × ℕ+ // p.2 ≤ p.1}` itself. -/
noncomputable def supIrredFiniteLowerSetOctantOrderIso :
    {I : FiniteLowerSet {p : ℕ+ × ℕ+ // p.2 ≤ p.1} // SupIrred I} ≃o
      {p : ℕ+ × ℕ+ // p.2 ≤ p.1} :=
  let _ : LocallyFiniteOrderBot {p : ℕ+ × ℕ+ // p.2 ≤ p.1} := locallyFiniteOrderBotOctant
  (Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso {p : ℕ+ × ℕ+ // p.2 ≤ p.1}).symm

/-- Distributive lattice structure on `ShiftedYoungDiagram` transferred across
`shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`, preserving the existing
`PartialOrder ShiftedYoungDiagram`. -/
@[expose, instance_reducible]
noncomputable def distribLatticeShiftedYoungDiagram : DistribLattice ShiftedYoungDiagram :=
  { (inferInstance : PartialOrder ShiftedYoungDiagram) with
    sup := fun S₁ S₂ ↦ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
      (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊔
        shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂)
    le_sup_left := fun S₁ S₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le, OrderIso.apply_symm_apply]
      exact le_sup_left
    le_sup_right := fun S₁ S₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le, OrderIso.apply_symm_apply]
      exact le_sup_right
    sup_le := fun S₁ S₂ S₃ h₁ h₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le] at h₁ h₂ ⊢
      rw [OrderIso.apply_symm_apply]
      exact sup_le h₁ h₂
    inf := fun S₁ S₂ ↦ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
      (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊓
        shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂)
    inf_le_left := fun S₁ S₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le, OrderIso.apply_symm_apply]
      exact inf_le_left
    inf_le_right := fun S₁ S₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le, OrderIso.apply_symm_apply]
      exact inf_le_right
    le_inf := fun S₁ S₂ S₃ h₁ h₂ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le] at h₁ h₂ ⊢
      rw [OrderIso.apply_symm_apply]
      exact le_inf h₁ h₂
    le_sup_inf := fun S₁ S₂ S₃ ↦ by
      rw [← shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.le_iff_le]
      change shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
          (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
            (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
              (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
                (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊔
                  shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂)) ⊓
            shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
              (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
                (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊔
                  shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₃)))) ≤
        shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
          (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
            (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊔
              shiftedYoungDiagramOrderIsoFiniteLowerSetOctant
                (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
                  (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂ ⊓
                    shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₃))))
      simp only [OrderIso.apply_symm_apply]
      exact le_sup_inf }

/-- Local finiteness of the lattice of shifted shapes (`LocallyFiniteOrder ShiftedYoungDiagram`),
transferred across `shiftedYoungDiagramOrderIsoFiniteLowerSetOctant`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderShiftedYoungDiagram :
    LocallyFiniteOrder ShiftedYoungDiagram :=
  shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.locallyFiniteOrder

/-- Cell-membership characterization of the join `S₁ ⊔ S₂` in `distribLatticeShiftedYoungDiagram`:
a cell belongs to `S₁ ⊔ S₂` if and only if it belongs to `S₁` or `S₂`. -/
theorem mem_sup_shiftedYoungDiagram (S₁ S₂ : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    let _ := distribLatticeShiftedYoungDiagram
    c ∈ S₁ ⊔ S₂ ↔ c ∈ S₁ ∨ c ∈ S₂ := by
  dsimp only
  let _ := distribLatticeShiftedYoungDiagram
  rcases c with ⟨i, j⟩
  by_cases hij : i ≤ j
  · change (i, j) ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
        (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊔
          shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂) ↔
      (i, j) ∈ S₁ ∨ (i, j) ∈ S₂
    rw [mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_symm_iff hij,
      Order.FiniteLowerSet.mem_sup,
      mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff,
      mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff]
    have hi : (Nat.succPNat i).natPred = i := OrderIso.pnatIsoNat.right_inv i
    have hj : (Nat.succPNat j).natPred = j := OrderIso.pnatIsoNat.right_inv j
    change (i.succPNat.natPred, j.succPNat.natPred) ∈ S₁ ∨
      (i.succPNat.natPred, j.succPNat.natPred) ∈ S₂ ↔ _
    rw [hi, hj]
  · refine ⟨fun h ↦ absurd (ShiftedYoungDiagram.mem_iff.mp h).1 hij, ?_⟩
    rintro (h | h)
    · exact absurd (ShiftedYoungDiagram.mem_iff.mp h).1 hij
    · exact absurd (ShiftedYoungDiagram.mem_iff.mp h).1 hij

/-- Cell-membership characterization of the meet `S₁ ⊓ S₂` in `distribLatticeShiftedYoungDiagram`:
a cell belongs to `S₁ ⊓ S₂` if and only if it belongs to both `S₁` and `S₂`. -/
theorem mem_inf_shiftedYoungDiagram (S₁ S₂ : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    let _ := distribLatticeShiftedYoungDiagram
    c ∈ S₁ ⊓ S₂ ↔ c ∈ S₁ ∧ c ∈ S₂ := by
  dsimp only
  let _ := distribLatticeShiftedYoungDiagram
  rcases c with ⟨i, j⟩
  by_cases hij : i ≤ j
  · change (i, j) ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
        (shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₁ ⊓
          shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S₂) ↔
      (i, j) ∈ S₁ ∧ (i, j) ∈ S₂
    rw [mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_symm_iff hij,
      Order.FiniteLowerSet.mem_inf,
      mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff,
      mem_shiftedYoungDiagramOrderIsoFiniteLowerSetOctant_iff]
    have hi : (Nat.succPNat i).natPred = i := OrderIso.pnatIsoNat.right_inv i
    have hj : (Nat.succPNat j).natPred = j := OrderIso.pnatIsoNat.right_inv j
    change (i.succPNat.natPred, j.succPNat.natPred) ∈ S₁ ∧
      (i.succPNat.natPred, j.succPNat.natPred) ∈ S₂ ↔ _
    rw [hi, hj]
  · refine ⟨fun h ↦ absurd (ShiftedYoungDiagram.mem_iff.mp h).1 hij, ?_⟩
    rintro ⟨h, _⟩
    exact absurd (ShiftedYoungDiagram.mem_iff.mp h).1 hij

/-- Canonical order isomorphism identifying the join-irreducible shifted shapes
`{S : ShiftedYoungDiagram // SupIrred S}` (shifted trapezoids) with the positive octant
`{p : ℕ+ × ℕ+ // p.2 ≤ p.1}`. -/
noncomputable def supIrredShiftedYoungDiagramOrderIsoOctant :
    let _ := distribLatticeShiftedYoungDiagram
    {S : ShiftedYoungDiagram // SupIrred S} ≃o {p : ℕ+ × ℕ+ // p.2 ≤ p.1} := by
  dsimp only
  let _ := distribLatticeShiftedYoungDiagram
  exact shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.supIrredCongr.trans
    supIrredFiniteLowerSetOctantOrderIso

private lemma coe_supIrredShiftedYoungDiagramOrderIsoOctant_symm
    (p : {p : ℕ+ × ℕ+ // p.2 ≤ p.1}) :
    (let _ := distribLatticeShiftedYoungDiagram
    (supIrredShiftedYoungDiagramOrderIsoOctant.symm p).1) =
      shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm (Order.FiniteLowerSet.Iic p) := by
  dsimp only
  let _ := distribLatticeShiftedYoungDiagram
  let _ : LocallyFiniteOrderBot {p : ℕ+ × ℕ+ // p.2 ≤ p.1} := locallyFiniteOrderBotOctant
  unfold supIrredShiftedYoungDiagramOrderIsoOctant supIrredFiniteLowerSetOctantOrderIso
  dsimp only
  rw [id_eq, OrderIso.symm_trans_apply, OrderIso.symm_symm]
  exact congrArg shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm
    (Order.FiniteLowerSet.coe_supIrredFiniteLowerSetOrderIso_apply p)

/-- Explicit agreement of the extended Birkhoff isomorphism on `ShiftedYoungDiagram` with
`shiftedYoungDiagramOrderIsoFiniteLowerSetOctant` upon identifying
`{S : ShiftedYoungDiagram // SupIrred S}` with `{p : ℕ+ × ℕ+ // p.2 ≤ p.1}`. -/
theorem birkhoffExtension_shiftedYoungDiagram_octant :
    (let _ := distribLatticeShiftedYoungDiagram
    let _ := locallyFiniteOrderShiftedYoungDiagram
    (birkhoffExtensionOrderIso ShiftedYoungDiagram).trans
      (Order.FiniteLowerSet.map supIrredShiftedYoungDiagramOrderIsoOctant)) =
      shiftedYoungDiagramOrderIsoFiniteLowerSetOctant := by
  dsimp only
  let _ := distribLatticeShiftedYoungDiagram
  let _ := locallyFiniteOrderShiftedYoungDiagram
  let _ : LocallyFiniteOrderBot {p : ℕ+ × ℕ+ // p.2 ≤ p.1} := locallyFiniteOrderBotOctant
  ext S p
  change p ∈ Order.FiniteLowerSet.map supIrredShiftedYoungDiagramOrderIsoOctant
      (birkhoffExtensionOrderIso ShiftedYoungDiagram S) ↔
    p ∈ shiftedYoungDiagramOrderIsoFiniteLowerSetOctant S
  rw [Order.FiniteLowerSet.mem_map, mem_birkhoffExtensionOrderIso_iff,
    coe_supIrredShiftedYoungDiagramOrderIsoOctant_symm,
    shiftedYoungDiagramOrderIsoFiniteLowerSetOctant.symm_apply_le,
    Order.FiniteLowerSet.Iic_le_iff]

end ShiftedShapesOctant

end Papers.arxiv_2303_04267
