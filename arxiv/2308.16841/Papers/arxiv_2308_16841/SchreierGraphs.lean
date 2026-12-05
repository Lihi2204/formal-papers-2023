module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Elisa Fernandes, Claudio Alexandre
   Piedade, "The degrees of the orientation-preserving automorphism groups of toroidal maps and
   hypermaps", arXiv:2308.16841, https://arxiv.org/abs/2308.16841, DOI:
   https://doi.org/10.1007/s10801-025-01418-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import Papers.arxiv_2308_16841.CoreFreeImprimitivity
public import Papers.arxiv_2308_16841.TranslationLattices
public import Papers.arxiv_2308_16841.Presentations

/-!
# Schreier Coset Graphs and Minimal-Degree Permutation Examples

This module formalizes Section 7 of Maria Elisa Fernandes and Claudio Alexandre Piedade, *The
degrees of the orientation-preserving automorphism groups of toroidal maps and hypermaps*
(`arXiv:2308.16841`):

1. **Schreier coset graph characterization (Section 7, lines 483–485)**:
   For a subgroup `H ≤ G`, the right-coset space `Quotient (QuotientGroup.rightRel H)` has
   cardinality `H.index`; the right action of `G` (via `Gᵐᵒᵖ`) on right cosets is faithful if
   and only if `H.normalCore = ⊥`, yielding a faithful transitive action
   `IsFaithfulTransitive Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H))`; when `Subgroup.closure S = ⊤`,
   the right-coset Schreier graph `SimpleGraph.cosetSchreier H S` is connected; and involutive
   generators (`g ^ 2 = 1`) pair opposite directed edges `(q₁, q₂)` and `(q₂, q₁)` symmetrically.
2. **Example 7.1 (`{4,4}_{(2,1)}`, Figure 3)**:
   Explicit 5-vertex permutations `perm44ExA = (1,2,4,3)` and `perm44ExB = (2,3,5,4)` (shifted to
   `Fin 5`) realizing the minimal-degree Schreier coset graph of the rotational group of
   `{4,4}_{(2,1)}` of order `20`, proving `5 ∈ faithfulTransitiveDegrees (Model44 2 1)`.
3. **Example 7.2 (`(3,3,3)_{(3,2)}`, Figure 4)**:
   Explicit 19-vertex permutations `perm333ExA` and `perm333ExB` (shifted to `Fin 19`) realizing
   the minimal-degree Schreier coset graph of the rotational group of `(3,3,3)_{(3,2)}` of order
   `57`, proving `19 ∈ faithfulTransitiveDegrees (Model333 3 2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Schreier coset graph properties**:
  `card_cosetSchreier_vertex_eq_index`, `faithfulSMul_op_rightRel_iff_normalCore_eq_bot`,
  `isFaithfulTransitive_op_rightRel_of_normalCore_eq_bot`,
  `cosetSchreier_connected_of_closure_eq_top`, `graph_cosetSchreier_isLink_of_op_smul`,
  `op_smul_rightRel_involutive`, `faithfulTransitiveDegrees_op_of_isFaithfulTransitive`.
* **Example 7.1 (`{4,4}_{(2,1)}`, Figure 3)**:
  `perm44ExA`, `perm44ExB`, `perm44ExA_transitions`, `perm44ExB_transitions`,
  `perm44Ex_relations`, `rightRep44Ex`, `rep44Ex`, `rightRep44Ex_injective`,
  `rightRep44Ex_transitive`, `rep44Ex_injective`, `rep44Ex_transitive`,
  `five_mem_faithfulTransitiveDegrees_presentedGroup44_two_one`,
  `five_mem_faithfulTransitiveDegrees_model44_two_one`.
* **Example 7.2 (`(3,3,3)_{(3,2)}`, Figure 4)**:
  `perm333ExA`, `perm333ExB`, `perm333ExA_transitions`, `perm333ExB_transitions`,
  `perm333Ex_relations`, `rightRep333Ex`, `rep333Ex`, `rightRep333Ex_injective`,
  `rightRep333Ex_transitive`, `rep333Ex_injective`, `rep333Ex_transitive`,
  `nineteen_mem_faithfulTransitiveDegrees_presentedGroup333_three_two`,
  `nineteen_mem_faithfulTransitiveDegrees_model333_three_two`.

## Source correspondence

* `ChiralToroidalMaps.tex` (`arXiv:2308.16841`):
  * Section 7 (lines 483–485): `card_cosetSchreier_vertex_eq_index`,
    `faithfulSMul_op_rightRel_iff_normalCore_eq_bot`,
    `isFaithfulTransitive_op_rightRel_of_normalCore_eq_bot`,
    `cosetSchreier_connected_of_closure_eq_top`, `graph_cosetSchreier_isLink_of_op_smul`,
    `op_smul_rightRel_involutive`.
  * Section 7, Figure 3 (lines 491–513): `perm44ExA`, `perm44ExB`, `perm44ExA_transitions`,
    `perm44ExB_transitions`, `perm44Ex_relations`, `rep44Ex`, `rep44Ex_injective`,
    `rep44Ex_transitive`, `five_mem_faithfulTransitiveDegrees_model44_two_one`.
  * Section 7, Figure 4 (lines 491, 516–633): `perm333ExA`, `perm333ExB`,
    `perm333ExA_transitions`, `perm333ExB_transitions`, `perm333Ex_relations`, `rep333Ex`,
    `rep333Ex_injective`, `rep333Ex_transitive`,
    `nineteen_mem_faithfulTransitiveDegrees_model333_three_two`.
-/

public section

namespace Papers.arxiv_2308_16841

universe u

/-! ### Part 1: Schreier Coset Graphs and Core-Free Subgroups -/

/-- The vertex set `Quotient (QuotientGroup.rightRel H)` of the right-coset Schreier graph has
cardinality equal to the subgroup index `H.index`. -/
theorem card_cosetSchreier_vertex_eq_index {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (Quotient (QuotientGroup.rightRel H)) = H.index := by
  rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)]
  rfl

/-- The canonical right action of `G` (via `Gᵐᵒᵖ`) on the right-coset space
`Quotient (QuotientGroup.rightRel H)` is faithful if and only if `H` is core-free
(`H.normalCore = ⊥`). -/
theorem faithfulSMul_op_rightRel_iff_normalCore_eq_bot {G : Type*} [Group G] (H : Subgroup G) :
    FaithfulSMul Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) ↔ H.normalCore = ⊥ := by
  constructor
  · intro hfaith
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    refine MulOpposite.op_injective (hfaith.eq_of_smul_eq_smul fun q ↦ ?_)
    refine Quotient.inductionOn q fun x ↦ ?_
    rw [QuotientGroup.op_smul_mk_rightRel, QuotientGroup.op_smul_mk_rightRel, Quotient.eq,
      QuotientGroup.rightRel_apply, mul_one, mul_inv_rev, ← mul_assoc]
    exact H.normalCore_le (H.normalCore_normal.conj_mem g⁻¹ (H.normalCore.inv_mem hg) x)
  · intro hcore
    refine ⟨fun {a b} hab ↦ ?_⟩
    rw [H.normalCore_eq_ker] at hcore
    have hmem : b.unop * a.unop⁻¹ ∈ (MulAction.toPermHom G (G ⧸ H)).ker := by
      rw [MonoidHom.mem_ker]
      refine Equiv.Perm.ext fun q ↦ Quotient.inductionOn q fun x ↦ ?_
      change Quotient.mk (QuotientGroup.leftRel H) ((b.unop * a.unop⁻¹) * x) =
        Quotient.mk (QuotientGroup.leftRel H) x
      rw [Quotient.eq, QuotientGroup.leftRel_apply]
      have hq : MulOpposite.op b.unop • Quotient.mk (QuotientGroup.rightRel H) x⁻¹ =
          MulOpposite.op a.unop • Quotient.mk (QuotientGroup.rightRel H) x⁻¹ := (hab _).symm
      rw [QuotientGroup.op_smul_mk_rightRel, QuotientGroup.op_smul_mk_rightRel, Quotient.eq,
        QuotientGroup.rightRel_apply, mul_inv_rev, inv_inv] at hq
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using hq
    rw [hcore, Subgroup.mem_bot, mul_inv_eq_one] at hmem
    exact MulOpposite.unop_injective hmem.symm

/-- When `H ≤ G` is core-free (`H.normalCore = ⊥`), the right action of `G` on right cosets
`Quotient (QuotientGroup.rightRel H)` is faithful and transitive. -/
theorem isFaithfulTransitive_op_rightRel_of_normalCore_eq_bot {G : Type*} [Group G]
    {H : Subgroup G} (hcore : H.normalCore = ⊥) :
    IsFaithfulTransitive Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) :=
  ⟨inferInstance, (faithfulSMul_op_rightRel_iff_normalCore_eq_bot H).mpr hcore, inferInstance⟩

/-- When `S` generates `G` (`Subgroup.closure S = ⊤`), the simple right-coset Schreier graph
`SimpleGraph.cosetSchreier H S` is connected. -/
theorem cosetSchreier_connected_of_closure_eq_top {G : Type*} [Group G] (H : Subgroup G)
    {S : Set G} (hGen : Subgroup.closure S = ⊤) :
    (SimpleGraph.cosetSchreier H S).Connected :=
  SimpleGraph.connected_cosetSchreier H hGen

/-- Whenever `(H g) * s = H g'` (i.e., `MulOpposite.op s • q₁ = q₂`), the edge-labelled Schreier
coset multigraph `Graph.cosetSchreier H S` contains the directed edge `(q₁, ⟨s, hs⟩)` from `q₁`
to `q₂`. -/
theorem graph_cosetSchreier_isLink_of_op_smul {G : Type*} [Group G] (H : Subgroup G)
    {S : Set G} {s : G} (hs : s ∈ S) {q₁ q₂ : Quotient (QuotientGroup.rightRel H)}
    (hstep : MulOpposite.op s • q₁ = q₂) :
    (Graph.cosetSchreier H S).IsLink (q₁, ⟨s, hs⟩) q₁ q₂ :=
  Or.inl ⟨rfl, hstep.symm⟩

/-- When a generator `g : G` is an involution (`g ^ 2 = 1`), the right-action steps
`q₁ * g = q₂` and `q₂ * g = q₁` are equivalent, pairing opposite directed edges into a single
undirected edge. -/
theorem op_smul_rightRel_involutive {G : Type*} [Group G] (H : Subgroup G) {g : G}
    (hg : g ^ 2 = 1) (q₁ q₂ : Quotient (QuotientGroup.rightRel H)) :
    MulOpposite.op g • q₁ = q₂ ↔ MulOpposite.op g • q₂ = q₁ := by
  have hinv : ∀ q : Quotient (QuotientGroup.rightRel H),
      MulOpposite.op g • (MulOpposite.op g • q) = q := fun q ↦ by
    rw [← mul_smul, ← MulOpposite.op_mul, ← sq, hg, MulOpposite.op_one, one_smul]
  exact ⟨fun h ↦ h ▸ hinv q₁, fun h ↦ h ▸ hinv q₂⟩

/-- Any finite faithful transitive right `G`-set `X` (`IsFaithfulTransitive Gᵐᵒᵖ X`) yields a
faithful transitive permutation degree `Nat.card X ∈ faithfulTransitiveDegrees G`. -/
theorem faithfulTransitiveDegrees_op_of_isFaithfulTransitive {G : Type u} [Group G] {X : Type u}
    [MulAction Gᵐᵒᵖ X] [Finite X] (hFT : IsFaithfulTransitive Gᵐᵒᵖ X) :
    Nat.card X ∈ faithfulTransitiveDegrees G := by
  obtain ⟨hne, hfaith, htrans⟩ := hFT
  let instLeft : MulAction G X :=
    { smul := fun g x ↦ MulOpposite.op g⁻¹ • x
      one_smul := fun x ↦ by
        change MulOpposite.op (1 : G)⁻¹ • x = x
        simp
      mul_smul := fun g₁ g₂ x ↦ by
        change MulOpposite.op (g₁ * g₂)⁻¹ • x = MulOpposite.op g₁⁻¹ • (MulOpposite.op g₂⁻¹ • x)
        rw [mul_inv_rev, MulOpposite.op_mul, mul_smul] }
  refine ⟨X, instLeft, inferInstance, ⟨hne, ⟨fun {g₁ g₂} hEq ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩, rfl⟩
  · have hop : MulOpposite.op g₁⁻¹ = MulOpposite.op g₂⁻¹ :=
      hfaith.eq_of_smul_eq_smul fun x ↦ hEq x
    exact inv_injective (MulOpposite.op_injective hop)
  · obtain ⟨g, hg⟩ := htrans.exists_smul_eq x y
    refine ⟨g.unop⁻¹, ?_⟩
    change MulOpposite.op g.unop⁻¹⁻¹ • x = y
    simpa using hg

/-! ### Shared Permutation-Homomorphism Helpers -/

private def finTwoPair {α : Type*} (a b : α) : Fin 2 → α
  | 0 => a
  | 1 => b

private lemma lift_genA {G : Type*} [Group G] (f : Fin 2 → G) :
    FreeGroup.lift f genA = f 0 := FreeGroup.lift_apply_of

private lemma lift_genB {G : Type*} [Group G] (f : Fin 2 → G) :
    FreeGroup.lift f genB = f 1 := FreeGroup.lift_apply_of

private def leftPermOfOpHom {G : Type*} [Group G] {n : ℕ}
    (φ : G →* (Equiv.Perm (Fin n))ᵐᵒᵖ) : G →* Equiv.Perm (Fin n) where
  toFun g := ((φ g).unop)⁻¹
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [map_mul, MulOpposite.unop_mul, mul_inv_rev]

private theorem leftPermOfOpHom_injective {G : Type*} [Group G] {n : ℕ}
    {φ : G →* (Equiv.Perm (Fin n))ᵐᵒᵖ} (hinj : Function.Injective φ) :
    Function.Injective (leftPermOfOpHom φ) := by
  intro g₁ g₂ hEq
  exact hinj (MulOpposite.unop_injective (inv_injective hEq))

private theorem leftPermOfOpHom_transitive {G : Type*} [Group G] {n : ℕ}
    {φ : G →* (Equiv.Perm (Fin n))ᵐᵒᵖ}
    (htrans : ∀ x y : Fin n, ∃ g : G, (φ g).unop x = y) :
    ∀ x y : Fin n, ∃ g : G, leftPermOfOpHom φ g x = y := by
  intro x y
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨g⁻¹, ?_⟩
  change ((φ g⁻¹).unop)⁻¹ x = y
  rw [map_inv, MulOpposite.unop_inv, inv_inv]
  exact hg

private theorem card_range_dvd_of_finite {G H : Type*} [Group G] [Group H]
    (φ : G →* H) : Nat.card φ.range ∣ Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm]
  exact φ.ker.index_dvd_card

private theorem orbit_mul_stabilizer_card_perm {n : ℕ} (K : Subgroup (Equiv.Perm (Fin n)))
    (x₀ : Fin n) (htrans : ∀ y : Fin n, ∃ σ ∈ K, σ x₀ = y) :
    n * Nat.card (MulAction.stabilizer K x₀) = Nat.card K := by
  have horb : MulAction.orbit K x₀ = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    obtain ⟨σ, hσ, rfl⟩ := htrans y
    exact ⟨⟨σ, hσ⟩, rfl⟩
  have hcardOrb : Nat.card (MulAction.orbit K x₀) = n := by
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hmul := (MulAction.stabilizer K x₀).index_mul_card
  rw [Subgroup.index_eq_card, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K x₀),
    hcardOrb] at hmul
  exact hmul

private theorem orderOf_dvd_card_stabilizer_perm {n : ℕ} (K : Subgroup (Equiv.Perm (Fin n)))
    (x₀ : Fin n) {σ : Equiv.Perm (Fin n)} (hσK : σ ∈ K) (hfix : σ x₀ = x₀) :
    orderOf σ ∣ Nat.card (MulAction.stabilizer K x₀) := by
  let s : K := ⟨σ, hσK⟩
  have hsMem : s ∈ MulAction.stabilizer K x₀ := hfix
  have hle : Subgroup.zpowers s ≤ MulAction.stabilizer K x₀ :=
    Subgroup.zpowers_le.mpr hsMem
  have hdvd : Nat.card (Subgroup.zpowers s) ∣ Nat.card (MulAction.stabilizer K x₀) :=
    Subgroup.card_dvd_of_le hle
  rw [Nat.card_zpowers, ← Subgroup.orderOf_coe s] at hdvd
  exact hdvd

/-! ### Part 2: Example 7.1 — Minimal-Degree Schreier Coset Graph of `{4,4}_{(2,1)}` (Figure 3) -/

/-- Forward map of `perm44ExA` on `Fin 5`. -/
@[expose] def perm44ExAFun : Fin 5 → Fin 5
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 2
  | ⟨_, _⟩ => 4

/-- Inverse map of `perm44ExA` on `Fin 5`. -/
@[expose] def perm44ExAInv : Fin 5 → Fin 5
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 1
  | ⟨_, _⟩ => 4

/-- First generator permutation `(1,2,4,3)` (shifted to 0-indexed `Fin 5`) for the minimal-degree
Schreier coset graph of `{4,4}_{(2,1)}` in Section 7, Figure 3 of `arXiv:2308.16841`. -/
@[expose] def perm44ExA : Equiv.Perm (Fin 5) where
  toFun := perm44ExAFun
  invFun := perm44ExAInv
  left_inv := by decide
  right_inv := by decide

@[simp] lemma perm44ExA_apply (x : Fin 5) : perm44ExA x = perm44ExAFun x := rfl

/-- Forward map of `perm44ExB` on `Fin 5`. -/
@[expose] def perm44ExBFun : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 1
  | ⟨_, _⟩ => 3

/-- Inverse map of `perm44ExB` on `Fin 5`. -/
@[expose] def perm44ExBInv : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨_, _⟩ => 2

/-- Second generator permutation `(2,3,5,4)` (shifted to 0-indexed `Fin 5`) for the minimal-degree
Schreier coset graph of `{4,4}_{(2,1)}` in Section 7, Figure 3 of `arXiv:2308.16841`. -/
@[expose] def perm44ExB : Equiv.Perm (Fin 5) where
  toFun := perm44ExBFun
  invFun := perm44ExBInv
  left_inv := by decide
  right_inv := by decide

@[simp] lemma perm44ExB_apply (x : Fin 5) : perm44ExB x = perm44ExBFun x := rfl

/-- Exact directed `a`-edges of Figure 3 (`DrawFTPR.pdf`): `1 → 2 → 4 → 3 → 1` (with `5` fixed). -/
theorem perm44ExA_transitions :
    perm44ExA 0 = 1 ∧ perm44ExA 1 = 3 ∧ perm44ExA 3 = 2 ∧ perm44ExA 2 = 0 ∧ perm44ExA 4 = 4 := by
  decide

/-- Exact directed `b`-edges of Figure 3 (`DrawFTPR.pdf`): `2 → 3 → 5 → 4 → 2` (with `1` fixed). -/
theorem perm44ExB_transitions :
    perm44ExB 1 = 2 ∧ perm44ExB 2 = 4 ∧ perm44ExB 4 = 3 ∧ perm44ExB 3 = 1 ∧ perm44ExB 0 = 0 := by
  decide

/-- Defining presentation relations of `{4,4}_{(2,1)}` satisfied under right-action multiplication
by `perm44ExA` and `perm44ExB`. -/
theorem perm44Ex_relations :
    perm44ExA ^ 4 = 1 ∧ perm44ExB ^ 4 = 1 ∧ (perm44ExB * perm44ExA) ^ 2 = 1 ∧
      (perm44ExB * perm44ExA⁻¹) ^ 1 * (perm44ExB⁻¹ * perm44ExA) ^ 2 = 1 := by
  decide

/-- Right-action permutation representation of `PresentedGroup (relators44 2 1)` on `Fin 5`
realizing Figure 3 of `arXiv:2308.16841`. -/
noncomputable def rightRep44Ex : PresentedGroup (relators44 2 1) →* (Equiv.Perm (Fin 5))ᵐᵒᵖ :=
  PresentedGroup.toGroup
    (f := finTwoPair (MulOpposite.op perm44ExA) (MulOpposite.op perm44ExB)) fun r hr ↦ by
      have hrel := perm44Ex_relations
      rcases hr with rfl | rfl | rfl | hr4
      · simp only [finTwoPair, map_pow, lift_genA, ← MulOpposite.op_pow,
          hrel.1, MulOpposite.op_one]
      · simp only [finTwoPair, map_pow, lift_genB, ← MulOpposite.op_pow,
          hrel.2.1, MulOpposite.op_one]
      · simp only [finTwoPair, map_pow, map_mul, lift_genA, lift_genB,
          ← MulOpposite.op_mul, ← MulOpposite.op_pow, hrel.2.2.1, MulOpposite.op_one]
      · rw [Set.mem_singleton_iff] at hr4
        subst hr4
        simp only [finTwoPair, map_mul, map_pow, map_inv, lift_genA, lift_genB,
          ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_pow, hrel.2.2.2,
          MulOpposite.op_one]

@[simp] theorem rightRep44Ex_of_zero :
    rightRep44Ex (PresentedGroup.of 0) = MulOpposite.op perm44ExA := by
  rw [rightRep44Ex, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem rightRep44Ex_of_one :
    rightRep44Ex (PresentedGroup.of 1) = MulOpposite.op perm44ExB := by
  rw [rightRep44Ex, PresentedGroup.toGroup.of]
  rfl

/-- Left-action permutation representation `PresentedGroup (relators44 2 1) →* Equiv.Perm (Fin 5)`
associated with `rightRep44Ex`. -/
noncomputable def rep44Ex : PresentedGroup (relators44 2 1) →* Equiv.Perm (Fin 5) :=
  leftPermOfOpHom rightRep44Ex

/-- The right-action permutation representation `rightRep44Ex` acts transitively on `Fin 5`. -/
theorem rightRep44Ex_transitive :
    ∀ x y : Fin 5, ∃ g : PresentedGroup (relators44 2 1), (rightRep44Ex g).unop x = y := by
  let a : PresentedGroup (relators44 2 1) := PresentedGroup.of 0
  let b : PresentedGroup (relators44 2 1) := PresentedGroup.of 1
  have hreach : ∀ y : Fin 5,
      ∃ g : PresentedGroup (relators44 2 1), (rightRep44Ex g).unop 0 = y := by
    intro y
    fin_cases y
    · exact ⟨1, rfl⟩
    · refine ⟨a, ?_⟩
      simp only [a, rightRep44Ex_of_zero, MulOpposite.unop_op, perm44ExA_apply]; decide
    · refine ⟨a * b, ?_⟩
      simp only [a, b, map_mul, rightRep44Ex_of_zero, rightRep44Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm44ExA_apply, perm44ExB_apply]; decide
    · refine ⟨a * a, ?_⟩
      simp only [a, map_mul, rightRep44Ex_of_zero, MulOpposite.unop_mul, MulOpposite.unop_op,
        Equiv.Perm.mul_apply, perm44ExA_apply]; decide
    · refine ⟨a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep44Ex_of_zero, rightRep44Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm44ExA_apply, perm44ExB_apply]; decide
  intro x y
  obtain ⟨gx, hgx⟩ := hreach x
  obtain ⟨gy, hgy⟩ := hreach y
  refine ⟨gx⁻¹ * gy, ?_⟩
  rw [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, ← hgx]
  change (MulOpposite.unop (rightRep44Ex gy))
    ((MulOpposite.unop (rightRep44Ex gx)).symm ((MulOpposite.unop (rightRep44Ex gx)) 0)) = y
  rw [Equiv.symm_apply_apply, hgy]

/-- The right-action permutation representation `rightRep44Ex` is injective (its image has order
`20 = Nat.card (PresentedGroup (relators44 2 1))`). -/
theorem rightRep44Ex_injective : Function.Injective rightRep44Ex := by
  have _ : Finite (Model44 2 1) := finite_model44 (Or.inl (by decide))
  have hfinG : Finite (PresentedGroup (relators44 2 1)) :=
    Finite.of_equiv (Model44 2 1) (presentedGroup44EquivModel44 2 1).symm.toEquiv
  have hcardG : Nat.card (PresentedGroup (relators44 2 1)) = 20 := by
    rw [Nat.card_congr (presentedGroup44EquivModel44 2 1).toEquiv,
      card_model44 (Or.inl (by decide))]
    decide
  have hdvd20 : Nat.card rightRep44Ex.range ∣ 20 :=
    hcardG ▸ card_range_dvd_of_finite rightRep44Ex
  let K : Subgroup (Equiv.Perm (Fin 5)) :=
    { carrier := {σ | MulOpposite.op σ ∈ rightRep44Ex.range}
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ ↦ by
        change MulOpposite.op (σ₁ * σ₂) ∈ rightRep44Ex.range
        rw [MulOpposite.op_mul]
        exact rightRep44Ex.range.mul_mem h₂ h₁
      one_mem' := rightRep44Ex.range.one_mem
      inv_mem' := fun {σ} h ↦ by
        change MulOpposite.op σ⁻¹ ∈ rightRep44Ex.range
        rw [MulOpposite.op_inv]
        exact rightRep44Ex.range.inv_mem h }
  have hcardK : Nat.card K = Nat.card rightRep44Ex.range :=
    Nat.card_congr
      ⟨fun ⟨σ, hσ⟩ ↦ ⟨MulOpposite.op σ, hσ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ.unop, hτ⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hpermB_mem : perm44ExB ∈ K := ⟨PresentedGroup.of 1, rightRep44Ex_of_one⟩
  have htransK : ∀ y : Fin 5, ∃ σ ∈ K, σ (0 : Fin 5) = y := by
    intro y
    obtain ⟨g, hg⟩ := rightRep44Ex_transitive (0 : Fin 5) y
    exact ⟨(rightRep44Ex g).unop, ⟨g, rfl⟩, hg⟩
  have horbStab : 5 * Nat.card (MulAction.stabilizer K (0 : Fin 5)) = Nat.card K :=
    orbit_mul_stabilizer_card_perm K (0 : Fin 5) htransK
  have hordB : orderOf perm44ExB = 4 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm0 hm4 ↦ ?_⟩
    interval_cases m <;> decide
  have h4dvd : 4 ∣ Nat.card (MulAction.stabilizer K (0 : Fin 5)) := by
    have h := orderOf_dvd_card_stabilizer_perm K (0 : Fin 5) hpermB_mem rfl
    rwa [hordB] at h
  have h20dvd : 20 ∣ Nat.card rightRep44Ex.range := by
    rcases h4dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hcardK, ← horbStab, hc]
    ring
  have hcardRange : Nat.card rightRep44Ex.range = 20 := Nat.dvd_antisymm hdvd20 h20dvd
  have hmul : Nat.card rightRep44Ex.range * Nat.card rightRep44Ex.ker =
      Nat.card (PresentedGroup (relators44 2 1)) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange rightRep44Ex).toEquiv.symm]
    exact rightRep44Ex.ker.index_mul_card
  rw [hcardRange, hcardG] at hmul
  have hkerCard : Nat.card rightRep44Ex.ker = 1 := by omega
  rw [← MonoidHom.ker_eq_bot_iff]
  exact Subgroup.card_eq_one.mp hkerCard

/-- The permutation representation `rep44Ex` is injective. -/
theorem rep44Ex_injective : Function.Injective rep44Ex :=
  leftPermOfOpHom_injective rightRep44Ex_injective

/-- The permutation representation `rep44Ex` acts transitively on `Fin 5`. -/
theorem rep44Ex_transitive :
    ∀ x y : Fin 5, ∃ g : PresentedGroup (relators44 2 1), rep44Ex g x = y :=
  leftPermOfOpHom_transitive rightRep44Ex_transitive

/-- `5` is a faithful transitive permutation degree of `PresentedGroup (relators44 2 1)`. -/
theorem five_mem_faithfulTransitiveDegrees_presentedGroup44_two_one :
    5 ∈ faithfulTransitiveDegrees (PresentedGroup (relators44 2 1)) :=
  mem_faithfulTransitiveDegrees_iff_perm.mpr
    ⟨by decide, rep44Ex, rep44Ex_injective, rep44Ex_transitive⟩

/-- `5` is a faithful transitive permutation degree of `Model44 2 1` (Section 7, Example 7.1 /
Figure 3 of `arXiv:2308.16841`). -/
theorem five_mem_faithfulTransitiveDegrees_model44_two_one :
    5 ∈ faithfulTransitiveDegrees (Model44 2 1) := by
  rw [← faithfulTransitiveDegrees_presentedGroup44 2 1]
  exact five_mem_faithfulTransitiveDegrees_presentedGroup44_two_one

/-! ### Part 3: Example 7.2 — Minimal-Degree Schreier Coset Graph of `(3,3,3)_{(3,2)}` (Figure 4) -/

/-- Forward map of `perm333ExA` on `Fin 19`. -/
@[expose] def perm333ExAFun : Fin 19 → Fin 19
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 8 | ⟨5, _⟩ => 10
  | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 9
  | ⟨9, _⟩ => 4 | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 5
  | ⟨12, _⟩ => 18 | ⟨13, _⟩ => 15 | ⟨14, _⟩ => 13
  | ⟨15, _⟩ => 14 | ⟨16, _⟩ => 12 | ⟨17, _⟩ => 17
  | ⟨_, _⟩ => 16

/-- Inverse map of `perm333ExA` on `Fin 19`. -/
@[expose] def perm333ExAInv : Fin 19 → Fin 19
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 9 | ⟨5, _⟩ => 11
  | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 8 | ⟨10, _⟩ => 5 | ⟨11, _⟩ => 10
  | ⟨12, _⟩ => 16 | ⟨13, _⟩ => 14 | ⟨14, _⟩ => 15
  | ⟨15, _⟩ => 13 | ⟨16, _⟩ => 18 | ⟨17, _⟩ => 17
  | ⟨_, _⟩ => 12

/-- First generator permutation `(1,2,3)(4,7,8)(5,9,10)(6,11,12)(13,19,17)(14,16,15)` (shifted to
0-indexed `Fin 19`) for the minimal-degree Schreier coset graph of `(3,3,3)_{(3,2)}` in Section 7,
Figure 4 of `arXiv:2308.16841`. -/
@[expose] def perm333ExA : Equiv.Perm (Fin 19) where
  toFun := perm333ExAFun
  invFun := perm333ExAInv
  left_inv := by decide
  right_inv := by decide

@[simp] lemma perm333ExA_apply (x : Fin 19) : perm333ExA x = perm333ExAFun x := rfl

/-- Forward map of `perm333ExB` on `Fin 19`. -/
@[expose] def perm333ExBFun : Fin 19 → Fin 19
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 12 | ⟨8, _⟩ => 14 | ⟨9, _⟩ => 16
  | ⟨10, _⟩ => 9 | ⟨11, _⟩ => 17 | ⟨12, _⟩ => 13
  | ⟨13, _⟩ => 7 | ⟨14, _⟩ => 15 | ⟨15, _⟩ => 8
  | ⟨16, _⟩ => 10 | ⟨17, _⟩ => 18 | ⟨_, _⟩ => 11

/-- Inverse map of `perm333ExB` on `Fin 19`. -/
@[expose] def perm333ExBInv : Fin 19 → Fin 19
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 13 | ⟨8, _⟩ => 15 | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 16 | ⟨11, _⟩ => 18 | ⟨12, _⟩ => 7
  | ⟨13, _⟩ => 12 | ⟨14, _⟩ => 8 | ⟨15, _⟩ => 14
  | ⟨16, _⟩ => 9 | ⟨17, _⟩ => 11 | ⟨_, _⟩ => 17

/-- Second generator permutation `(2,4,5)(3,6,7)(8,13,14)(9,15,16)(10,17,11)(12,18,19)` (shifted to
0-indexed `Fin 19`) for the minimal-degree Schreier coset graph of `(3,3,3)_{(3,2)}` in Section 7,
Figure 4 of `arXiv:2308.16841`. -/
@[expose] def perm333ExB : Equiv.Perm (Fin 19) where
  toFun := perm333ExBFun
  invFun := perm333ExBInv
  left_inv := by decide
  right_inv := by decide

@[simp] lemma perm333ExB_apply (x : Fin 19) : perm333ExB x = perm333ExBFun x := rfl

/-- Exact directed `a`-cycles of Figure 4 (`333figTex`, lines 534–630). -/
theorem perm333ExA_transitions :
    (perm333ExA 0 = 1 ∧ perm333ExA 1 = 2 ∧ perm333ExA 2 = 0) ∧
    (perm333ExA 3 = 6 ∧ perm333ExA 6 = 7 ∧ perm333ExA 7 = 3) ∧
    (perm333ExA 4 = 8 ∧ perm333ExA 8 = 9 ∧ perm333ExA 9 = 4) ∧
    (perm333ExA 5 = 10 ∧ perm333ExA 10 = 11 ∧ perm333ExA 11 = 5) ∧
    (perm333ExA 12 = 18 ∧ perm333ExA 18 = 16 ∧ perm333ExA 16 = 12) ∧
    (perm333ExA 13 = 15 ∧ perm333ExA 15 = 14 ∧ perm333ExA 14 = 13) ∧
    perm333ExA 17 = 17 := by
  decide

/-- Exact directed `b`-cycles of Figure 4 (`333figTex`, lines 534–630). -/
theorem perm333ExB_transitions :
    perm333ExB 0 = 0 ∧
    (perm333ExB 1 = 3 ∧ perm333ExB 3 = 4 ∧ perm333ExB 4 = 1) ∧
    (perm333ExB 2 = 5 ∧ perm333ExB 5 = 6 ∧ perm333ExB 6 = 2) ∧
    (perm333ExB 7 = 12 ∧ perm333ExB 12 = 13 ∧ perm333ExB 13 = 7) ∧
    (perm333ExB 8 = 14 ∧ perm333ExB 14 = 15 ∧ perm333ExB 15 = 8) ∧
    (perm333ExB 9 = 16 ∧ perm333ExB 16 = 10 ∧ perm333ExB 10 = 9) ∧
    (perm333ExB 11 = 17 ∧ perm333ExB 17 = 18 ∧ perm333ExB 18 = 11) := by
  decide

/-- Defining presentation relations of `(3,3,3)_{(3,2)}` satisfied under right-action
multiplication by `perm333ExA` and `perm333ExB`. -/
theorem perm333Ex_relations :
    perm333ExA ^ 3 = 1 ∧ perm333ExB ^ 3 = 1 ∧ (perm333ExB * perm333ExA) ^ 3 = 1 ∧
      (perm333ExB * perm333ExA⁻¹) ^ 2 * (perm333ExB⁻¹ * perm333ExA) ^ 3 = 1 := by
  decide

/-- Right-action permutation representation of `PresentedGroup (relators333 3 2)` on `Fin 19`
realizing Figure 4 of `arXiv:2308.16841`. -/
noncomputable def rightRep333Ex : PresentedGroup (relators333 3 2) →* (Equiv.Perm (Fin 19))ᵐᵒᵖ :=
  PresentedGroup.toGroup
    (f := finTwoPair (MulOpposite.op perm333ExA) (MulOpposite.op perm333ExB)) fun r hr ↦ by
      have hrel := perm333Ex_relations
      rcases hr with rfl | rfl | rfl | hr4
      · simp only [finTwoPair, map_pow, lift_genA, ← MulOpposite.op_pow,
          hrel.1, MulOpposite.op_one]
      · simp only [finTwoPair, map_pow, lift_genB, ← MulOpposite.op_pow,
          hrel.2.1, MulOpposite.op_one]
      · simp only [finTwoPair, map_pow, map_mul, lift_genA, lift_genB,
          ← MulOpposite.op_mul, ← MulOpposite.op_pow, hrel.2.2.1, MulOpposite.op_one]
      · rw [Set.mem_singleton_iff] at hr4
        subst hr4
        simp only [finTwoPair, map_mul, map_pow, map_inv, lift_genA, lift_genB,
          ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_pow, hrel.2.2.2,
          MulOpposite.op_one]

@[simp] theorem rightRep333Ex_of_zero :
    rightRep333Ex (PresentedGroup.of 0) = MulOpposite.op perm333ExA := by
  rw [rightRep333Ex, PresentedGroup.toGroup.of]
  rfl

@[simp] theorem rightRep333Ex_of_one :
    rightRep333Ex (PresentedGroup.of 1) = MulOpposite.op perm333ExB := by
  rw [rightRep333Ex, PresentedGroup.toGroup.of]
  rfl

/-- Left-action permutation representation `PresentedGroup (relators333 3 2) →* Equiv.Perm (Fin 19)`
associated with `rightRep333Ex`. -/
noncomputable def rep333Ex : PresentedGroup (relators333 3 2) →* Equiv.Perm (Fin 19) :=
  leftPermOfOpHom rightRep333Ex

/-- The right-action permutation representation `rightRep333Ex` acts transitively on `Fin 19`. -/
theorem rightRep333Ex_transitive :
    ∀ x y : Fin 19, ∃ g : PresentedGroup (relators333 3 2), (rightRep333Ex g).unop x = y := by
  let a : PresentedGroup (relators333 3 2) := PresentedGroup.of 0
  let b : PresentedGroup (relators333 3 2) := PresentedGroup.of 1
  have hreach : ∀ y : Fin 19,
      ∃ g : PresentedGroup (relators333 3 2), (rightRep333Ex g).unop 0 = y := by
    intro y
    fin_cases y
    · exact ⟨1, rfl⟩
    · refine ⟨a, ?_⟩
      simp only [a, rightRep333Ex_of_zero, MulOpposite.unop_op, perm333ExA_apply]; decide
    · refine ⟨a * a, ?_⟩
      simp only [a, map_mul, rightRep333Ex_of_zero, MulOpposite.unop_mul, MulOpposite.unop_op,
        Equiv.Perm.mul_apply, perm333ExA_apply]; decide
    · refine ⟨a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * a * a, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b * a, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b * a * a, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b * a, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b * a * a, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * a * a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * a * a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b * a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b * a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * b * b * a * a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b * a * a * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
    · refine ⟨a * a * b * a * a * b * b, ?_⟩
      simp only [a, b, map_mul, rightRep333Ex_of_zero, rightRep333Ex_of_one, MulOpposite.unop_mul,
        MulOpposite.unop_op, Equiv.Perm.mul_apply, perm333ExA_apply, perm333ExB_apply]; decide
  intro x y
  obtain ⟨gx, hgx⟩ := hreach x
  obtain ⟨gy, hgy⟩ := hreach y
  refine ⟨gx⁻¹ * gy, ?_⟩
  rw [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, ← hgx]
  change (MulOpposite.unop (rightRep333Ex gy))
    ((MulOpposite.unop (rightRep333Ex gx)).symm ((MulOpposite.unop (rightRep333Ex gx)) 0)) = y
  rw [Equiv.symm_apply_apply, hgy]

/-- The right-action permutation representation `rightRep333Ex` is injective (its image has order
`57 = Nat.card (PresentedGroup (relators333 3 2))`). -/
theorem rightRep333Ex_injective : Function.Injective rightRep333Ex := by
  have _ : Finite (Model333 3 2) := finite_model333 (Or.inl (by decide))
  have hfinG : Finite (PresentedGroup (relators333 3 2)) :=
    Finite.of_equiv (Model333 3 2) (presentedGroup333EquivModel333 3 2).symm.toEquiv
  have hcardG : Nat.card (PresentedGroup (relators333 3 2)) = 57 := by
    rw [Nat.card_congr (presentedGroup333EquivModel333 3 2).toEquiv,
      card_model333 (Or.inl (by decide))]
    decide
  have hdvd57 : Nat.card rightRep333Ex.range ∣ 57 :=
    hcardG ▸ card_range_dvd_of_finite rightRep333Ex
  let K : Subgroup (Equiv.Perm (Fin 19)) :=
    { carrier := {σ | MulOpposite.op σ ∈ rightRep333Ex.range}
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ ↦ by
        change MulOpposite.op (σ₁ * σ₂) ∈ rightRep333Ex.range
        rw [MulOpposite.op_mul]
        exact rightRep333Ex.range.mul_mem h₂ h₁
      one_mem' := rightRep333Ex.range.one_mem
      inv_mem' := fun {σ} h ↦ by
        change MulOpposite.op σ⁻¹ ∈ rightRep333Ex.range
        rw [MulOpposite.op_inv]
        exact rightRep333Ex.range.inv_mem h }
  have hcardK : Nat.card K = Nat.card rightRep333Ex.range :=
    Nat.card_congr
      ⟨fun ⟨σ, hσ⟩ ↦ ⟨MulOpposite.op σ, hσ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ.unop, hτ⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hpermB_mem : perm333ExB ∈ K := ⟨PresentedGroup.of 1, rightRep333Ex_of_one⟩
  have htransK : ∀ y : Fin 19, ∃ σ ∈ K, σ (0 : Fin 19) = y := by
    intro y
    obtain ⟨g, hg⟩ := rightRep333Ex_transitive (0 : Fin 19) y
    exact ⟨(rightRep333Ex g).unop, ⟨g, rfl⟩, hg⟩
  have horbStab : 19 * Nat.card (MulAction.stabilizer K (0 : Fin 19)) = Nat.card K :=
    orbit_mul_stabilizer_card_perm K (0 : Fin 19) htransK
  have hordB : orderOf perm333ExB = 3 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm0 hm3 ↦ ?_⟩
    interval_cases m <;> decide
  have h3dvd : 3 ∣ Nat.card (MulAction.stabilizer K (0 : Fin 19)) := by
    rw [← hordB]
    exact orderOf_dvd_card_stabilizer_perm K (0 : Fin 19) hpermB_mem rfl
  have h57dvd : 57 ∣ Nat.card rightRep333Ex.range := by
    rcases h3dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hcardK, ← horbStab, hc]
    ring
  have hcardRange : Nat.card rightRep333Ex.range = 57 := Nat.dvd_antisymm hdvd57 h57dvd
  have hmul : Nat.card rightRep333Ex.range * Nat.card rightRep333Ex.ker =
      Nat.card (PresentedGroup (relators333 3 2)) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange rightRep333Ex).toEquiv.symm]
    exact rightRep333Ex.ker.index_mul_card
  rw [hcardRange, hcardG] at hmul
  have hkerCard : Nat.card rightRep333Ex.ker = 1 := by omega
  rw [← MonoidHom.ker_eq_bot_iff]
  exact Subgroup.card_eq_one.mp hkerCard

/-- The permutation representation `rep333Ex` is injective. -/
theorem rep333Ex_injective : Function.Injective rep333Ex :=
  leftPermOfOpHom_injective rightRep333Ex_injective

/-- The permutation representation `rep333Ex` acts transitively on `Fin 19`. -/
theorem rep333Ex_transitive :
    ∀ x y : Fin 19, ∃ g : PresentedGroup (relators333 3 2), rep333Ex g x = y :=
  leftPermOfOpHom_transitive rightRep333Ex_transitive

/-- `19` is a faithful transitive permutation degree of `PresentedGroup (relators333 3 2)`. -/
theorem nineteen_mem_faithfulTransitiveDegrees_presentedGroup333_three_two :
    19 ∈ faithfulTransitiveDegrees (PresentedGroup (relators333 3 2)) :=
  mem_faithfulTransitiveDegrees_iff_perm.mpr
    ⟨by decide, rep333Ex, rep333Ex_injective, rep333Ex_transitive⟩

/-- `19` is a faithful transitive permutation degree of `Model333 3 2` (Section 7, Example 7.2 /
Figure 4 of `arXiv:2308.16841`). -/
theorem nineteen_mem_faithfulTransitiveDegrees_model333_three_two :
    19 ∈ faithfulTransitiveDegrees (Model333 3 2) := by
  rw [← faithfulTransitiveDegrees_presentedGroup333 3 2]
  exact nineteen_mem_faithfulTransitiveDegrees_presentedGroup333_three_two

end Papers.arxiv_2308_16841
