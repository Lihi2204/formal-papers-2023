module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Yang, Pengfei He, Juntao Wang, "On
   profiniteness and Hausdorffness of topological residuated lattices", arXiv:2302.11333,
   https://arxiv.org/abs/2302.11333. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ResiduatedSpectrum.SubdirectLimit
public import PaperLib.Topology.Algebra.ProfiniteSpace
public import Papers.arxiv_2302_11333.Basic

/-!
# Profinite Residuated Lattices and Compact Characterizations

This module formalizes Section 3 (*Profinite residuated lattices*, `main.tex:347-540`) of Jiang
Yang, Pengfei He, and Juntao Wang, *On profiniteness and Hausdorffness of topological residuated
lattices* (`arXiv:2302.11333v1`).

## Main declarations

- `thm_3_2_inverse_limit_universal`, `FiniteIndexFilter`, `ProfiniteCompletion`,
  `canonicalToProfiniteCompletion`: categorical universal property of inverse limits of residuated
  lattices and the profinite completion `L̂` over finite-index filters.
- `TopRLIso`, `prop_3_3_cofinal_inverse_limit_iso`, `prop_3_3_cofinal_inverse_limit_topRLIso`:
  topological residuated-lattice isomorphisms and cofinal restriction isomorphisms.
- `thm_3_4_profinite_space_tfae`, `IsProfiniteRL`, `IsProfiniteTopRL`,
  `prop_3_6_profinite_is_boolean_topRL`, `rem_3_7_inverseLimit_closed_boolean`: profinite spaces,
  profinite residuated lattices, and compact Hausdorff zero-dimensional topological-algebra
  properties.
- `prop_3_8a_baire_category`, `not_prop_3_8b_finite_or_uncountable`,
  `not_prop_3_8b_algebraic_finite_or_uncountable`, `prop_3_8b_hypotheses_nonvacuous`,
  `prop_3_8b_uncountable_of_empty_interior_singletons`: Baire category property on profinite
  residuated lattices, formal disproofs of the countable-size exclusion claim (`\label{3.8}`(b))
  via the inverse limit of finite Gödel chains, standing non-vacuity, and sharp uncountability
  under absence of isolated points.
- `lem_3_9_inverse_limit_topRL`, `prop_3_10_ker_nhds_basis_one`,
  `thm_3_11_compact_profinite_iff_clopen_filters`,
  `thm_3_11_compact_profinite_iff_clopen_congruences`, `prop_3_12_subdirect_product_iff_filters`,
  `IsResiduallyFiniteTopRL`, `IsClosedSubdirectProductOfFiniteTopRL`,
  `thm_3_13_compact_profinite_tfae`: topological properties of inverse limits, kernel neighborhood
  bases at `1`, clopen-filter / clopen-congruence characterizations, and the three-way equivalence
  for compact topological residuated lattices.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2302.11333v1`):
- `\label{3.1}`–`\label{3.2}` (`main.tex:354-380`): `RLInverseSystem`,
  `thm_3_2_inverse_limit_universal`, `FiniteIndexFilter`, `ProfiniteCompletion`,
  `canonicalToProfiniteCompletion`.
- `\label{3.3}` (`main.tex:384-395`): `prop_3_3_cofinal_inverse_limit_iso`,
  `prop_3_3_cofinal_inverse_limit_topRLIso`.
- `\label{3.4}` (`main.tex:401-408`): `thm_3_4_profinite_space_tfae`.
- `\label{3.5}`–`\label{3.7}` (`main.tex:410-424`): `IsProfiniteRL`, `IsProfiniteTopRL`,
  `isTopologicalRL_directedInverseLimit`, `prop_3_6_profinite_is_boolean_topRL`,
  `rem_3_7_inverseLimit_closed_boolean`.
- `\label{3.8}` (`main.tex:427-447`): `prop_3_8a_baire_category`,
  `not_prop_3_8b_finite_or_uncountable`, `not_prop_3_8b_algebraic_finite_or_uncountable`,
  `prop_3_8b_hypotheses_nonvacuous`, `prop_3_8b_uncountable_of_empty_interior_singletons`.
- `\label{3.8a}` (`main.tex:449-463`): `lem_3_9_inverse_limit_topRL`.
- `\label{3.9}` (`main.tex:465-479`): `prop_3_10_ker_nhds_basis_one`.
- `\label{3.10}` (`main.tex:481-500`): `thm_3_11_compact_profinite_iff_clopen_filters`,
  `thm_3_11_compact_profinite_iff_clopen_congruences`.
- `\label{4.6}` (`main.tex:503-509`): `prop_3_12_subdirect_product_iff_filters`.
- `\label{3.11}` (`main.tex:511-540`): `IsResiduallyFiniteTopRL`,
  `IsClosedSubdirectProductOfFiniteTopRL`, `thm_3_13_compact_profinite_tfae`.

## Formalization Notes

In Proposition `\label{3.8}`(b) (`main.tex:432`), the claim that every profinite residuated lattice
is either finite or uncountable does not hold without a homogeneity or no-isolated-points
hypothesis: the inverse limit `GodelFinInvLim` of the finite Gödel chains `Godel (Fin (n + 2))`
along upper-segment truncations is a countably infinite profinite topological residuated lattice
(`not_prop_3_8b_finite_or_uncountable`, `not_prop_3_8b_algebraic_finite_or_uncountable`). Part (a)
holds unconditionally (`prop_3_8a_baire_category`), and Part (b) holds whenever no singleton is open
(`prop_3_8b_uncountable_of_empty_interior_singletons`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11333

open ResiduatedLattice Set Topology
open scoped Topology

universe u

section InverseSystemsAndProfiniteCompletion

/-- Bundled isomorphism of topological residuated lattices: an `RLIso` that is simultaneously a
homeomorphism. -/
structure TopRLIso (L M : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] [CommResiduatedLattice M] [BoundedOrder M] [TopologicalSpace M]
    extends RLIso L M where
  /-- Continuity of the forward isomorphism. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of the inverse isomorphism. -/
  continuous_invFun : Continuous invFun

/-- Underlying algebraic isomorphism of a `TopRLIso`. -/
add_decl_doc TopRLIso.toRLIso

namespace TopRLIso

section Basic

variable {L M N : Type*} [CommResiduatedLattice L] [BoundedOrder L] [TopologicalSpace L]
  [CommResiduatedLattice M] [BoundedOrder M] [TopologicalSpace M]
  [CommResiduatedLattice N] [BoundedOrder N] [TopologicalSpace N]

/-- Function-like coercion on `TopRLIso L M`. -/
instance instFunLike : FunLike (TopRLIso L M) L M where
  coe e := e.toRLIso
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr 1
    exact DFunLike.coe_injective h

/-- Underlying `Homeomorph` of a `TopRLIso`. -/
def toHomeomorph (e : TopRLIso L M) : L ≃ₜ M where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

lemma toHomeomorph_apply (e : TopRLIso L M) (x : L) : e.toHomeomorph x = e x := rfl

variable (L) in
/-- Identity `TopRLIso` on `L`. -/
def refl : TopRLIso L L :=
  { RLIso.refl L with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

/-- Symmetry of `TopRLIso`. -/
def symm (e : TopRLIso L M) : TopRLIso M L :=
  { RLIso.symm e.toRLIso with
    continuous_toFun := e.continuous_invFun
    continuous_invFun := e.continuous_toFun }

/-- Composition of `TopRLIso`s. -/
def trans (e₁ : TopRLIso L M) (e₂ : TopRLIso M N) : TopRLIso L N :=
  { e₁.toRLIso.trans e₂.toRLIso with
    continuous_toFun := e₂.continuous_toFun.comp e₁.continuous_toFun
    continuous_invFun := e₁.continuous_invFun.comp e₂.continuous_invFun }

/-- Upgrade an `RLIso` from a compact space `L` to a Hausdorff space `M` with continuous forward map
into a `TopRLIso`. -/
noncomputable def ofContinuousCompactToT2 [CompactSpace L] [T2Space M] (e : RLIso L M)
    (hcont : Continuous e) : TopRLIso L M :=
  let h := hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with
    continuous_toFun := h.continuous_toFun
    continuous_invFun := h.continuous_invFun }

end Basic

end TopRLIso

/-- Universal property and subalgebra embedding of the inverse limit `DirectedInverseLimit B π` of
an inverse system `(B, π)` of bounded commutative integral residuated lattices. -/
theorem thm_3_2_inverse_limit_universal {I : Type*} [Preorder I] {B : I → Type*}
    [∀ i, CommResiduatedLattice (B i)] [∀ i, BoundedOrder (B i)]
    [∀ i, IsIntegralResiduated (B i)]
    {π : ∀ ⦃j i : I⦄, j ≤ i → B i → B j} [hπ : Fact (RLInverseSystem π)] :
    IsRLHom (fun x : DirectedInverseLimit B π ↦ x.1) ∧
    (∀ ⦃j i : I⦄ (h : j ≤ i) (x : DirectedInverseLimit B π),
      π h (DirectedInverseLimit.projRLHom i x) = DirectedInverseLimit.projRLHom j x) ∧
    ∀ {B' : Type*} [CommResiduatedLattice B'] [BoundedOrder B'] [IsIntegralResiduated B']
      (lam : ∀ i : I, RLHom B' (B i)),
      (∀ ⦃j i : I⦄ (h : j ≤ i) (z : B'), π h (lam i z) = lam j z) →
      ∃! φ : RLHom B' (DirectedInverseLimit B π),
        ∀ i : I, (DirectedInverseLimit.projRLHom (f := π) i).comp φ = lam i := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩,
    fun _ _ h x ↦ x.bond h, fun {B'} _ _ _ lam hcompat ↦ ?_⟩
  let g : B' → DirectedInverseLimit B π := DirectedInverseLimit.lift (fun i z ↦ lam i z) hcompat
  let φ : RLHom B' (DirectedInverseLimit B π) :=
    ⟨g, fun x y ↦ DirectedInverseLimit.ext fun i ↦ (lam i).map_sup x y,
      fun x y ↦ DirectedInverseLimit.ext fun i ↦ (lam i).map_inf x y,
      fun x y ↦ DirectedInverseLimit.ext fun i ↦ (lam i).map_mul x y,
      fun x y ↦ DirectedInverseLimit.ext fun i ↦ (lam i).map_himp x y,
      DirectedInverseLimit.ext fun i ↦ (lam i).map_bot,
      DirectedInverseLimit.ext fun i ↦ (lam i).map_top⟩
  refine ⟨φ, fun i ↦ RLHom.ext fun _ ↦ rfl, fun ψ hψ ↦ RLHom.ext fun z ↦ ?_⟩
  exact DirectedInverseLimit.ext fun i ↦ DFunLike.congr_fun (hψ i) z

/-- Type of finite-index filters `{F : RLFilter L // Finite (QuotientRL F.toCon)}` of `L`. -/
def FiniteIndexFilter (L : Type*) [CommResiduatedLattice L] : Type _ :=
  {F : RLFilter L // Finite (QuotientRL F.toCon)}

namespace FiniteIndexFilter

variable {L : Type*} [CommResiduatedLattice L]

/-- Partial order on `FiniteIndexFilter L` by filter inclusion. -/
instance instPartialOrder : PartialOrder (FiniteIndexFilter L) :=
  PartialOrder.lift Subtype.val Subtype.val_injective

@[simp]
lemma le_iff {F G : FiniteIndexFilter L} : F ≤ G ↔ F.1 ≤ G.1 := Iff.rfl

/-- Every bounded commutative residuated lattice has `⊤` as a finite-index filter (with subsingleton
quotient), so `(FiniteIndexFilter L)ᵒᵈ` is nonempty and directed under reverse inclusion `⊇`. -/
instance instNonempty : Nonempty (FiniteIndexFilter L) := by
  refine ⟨⟨⊤, ?_⟩⟩
  have hsub : Subsingleton (QuotientRL (⊤ : RLFilter L).toCon) :=
    ⟨Quotient.ind₂ fun x y ↦ (QuotientRL.mk_eq_mk_iff _).mpr
      (RLFilter.mem_toCon_iff.mpr ⟨trivial, trivial⟩)⟩
  exact Finite.of_subsingleton

/-- Binary intersection of two finite-index filters has finite index. -/
theorem finite_quotient_inf [BoundedOrder L] [IsIntegralResiduated L]
    (F G : FiniteIndexFilter L) : Finite (QuotientRL (F.1 ⊓ G.1).toCon) := by
  have hFinF : Finite (QuotientRL F.1.toCon) := F.2
  have hFinG : Finite (QuotientRL G.1.toCon) := G.2
  let f : RLHom L (QuotientRL F.1.toCon × QuotientRL G.1.toCon) :=
    ⟨fun x ↦ (QuotientRL.mk F.1.toCon x, QuotientRL.mk G.1.toCon x),
      fun x y ↦ Prod.ext (QuotientRL.mk_sup _ x y) (QuotientRL.mk_sup _ x y),
      fun x y ↦ Prod.ext (QuotientRL.mk_inf _ x y) (QuotientRL.mk_inf _ x y),
      fun x y ↦ Prod.ext (QuotientRL.mk_mul _ x y) (QuotientRL.mk_mul _ x y),
      fun x y ↦ Prod.ext (QuotientRL.mk_himp _ x y) (QuotientRL.mk_himp _ x y),
      Prod.ext (QuotientRL.mk_bot _) (QuotientRL.mk_bot _),
      Prod.ext (QuotientRL.mk_top _) (QuotientRL.mk_top _)⟩
  have hker : f.ker = F.1 ⊓ G.1 := by
    ext x
    rw [RLHom.mem_ker_iff, Prod.ext_iff, RLFilter.mem_inf_iff]
    change QuotientRL.mk F.1.toCon x = 1 ∧ QuotientRL.mk G.1.toCon x = 1 ↔ _
    rw [QuotientRL.mk_eq_one_iff, QuotientRL.mk_eq_one_iff, RLFilter.toCon_def,
      RLFilter.toCon_def, upOneOfRLCon_cTheta, upOneOfRLCon_cTheta,
      RLFilter.mem_toNormalRLFilter, RLFilter.mem_toNormalRLFilter]
  have hle : (F.1 ⊓ G.1).toCon ≤ f.ker.toCon := by rw [hker]
  have hinj : Function.Injective (QuotientRL.liftRLHom (F.1 ⊓ G.1).toCon f hle) :=
    (QuotientRL.injective_liftRLHom_iff _ _ _).mpr (congrArg RLFilter.toCon hker)
  exact Finite.of_injective _ hinj

/-- `(FiniteIndexFilter L)ᵒᵈ` (reverse inclusion `⊇`) is upward directed. -/
instance instIsDirectedOrderDual [BoundedOrder L] [IsIntegralResiduated L] :
    IsDirected (FiniteIndexFilter L)ᵒᵈ (· ≤ ·) where
  directed a b :=
    let F := OrderDual.ofDual a
    let G := OrderDual.ofDual b
    ⟨OrderDual.toDual ⟨F.1 ⊓ G.1, finite_quotient_inf F G⟩,
      show F.1 ⊓ G.1 ≤ F.1 from inf_le_left,
      show F.1 ⊓ G.1 ≤ G.1 from inf_le_right⟩

end FiniteIndexFilter

/-- Canonical quotient transition homomorphism `L / F → L / G` whenever `F ≤ G`. -/
def quotientTransitionHom {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] {F G : RLFilter L} (h : F ≤ G) :
    RLHom (QuotientRL F.toCon) (QuotientRL G.toCon) :=
  QuotientRL.liftRLHom F.toCon (QuotientRL.mkRLHom G.toCon) <| by
    rw [QuotientRL.ker_mkRLHom_toCon]
    exact RLFilter.rlFilterOrderIsoRLCon.monotone h

@[simp]
lemma quotientTransitionHom_mk {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] {F G : RLFilter L} (h : F ≤ G) (x : L) :
    quotientTransitionHom h (QuotientRL.mk F.toCon x) = QuotientRL.mk G.toCon x := rfl

/-- Transition maps `L / F → L / G` for `G ≤ᵒᵈ F` (`F ⊆ G`) on `(FiniteIndexFilter L)ᵒᵈ`. -/
def profiniteCompletionBond (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] ⦃i j : (FiniteIndexFilter L)ᵒᵈ⦄ (h : i ≤ j) :
    QuotientRL (OrderDual.ofDual j).1.toCon → QuotientRL (OrderDual.ofDual i).1.toCon :=
  quotientTransitionHom (FiniteIndexFilter.le_iff.mp (OrderDual.ofDual_le_ofDual.mp h))

/-- Functorial `RLInverseSystem` witness for `profiniteCompletionBond L`. -/
instance instFactRLInverseSystemProfiniteCompletion (L : Type*) [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] :
    Fact (RLInverseSystem (profiniteCompletionBond L)) where
  out := RLInverseSystem.of_rlHom
    (fun _ _ h ↦
      quotientTransitionHom (FiniteIndexFilter.le_iff.mp (OrderDual.ofDual_le_ofDual.mp h)))
    (fun _ ↦ Quotient.ind fun _ ↦ rfl)
    (fun _ _ _ _ _ ↦ Quotient.ind fun _ ↦ rfl)

/-- The *profinite completion* `L̂` (`main.tex:377-380`) of a bounded commutative integral
residuated lattice `L`, constructed as the directed inverse limit of its finite quotients `L / F`.
-/
def ProfiniteCompletion (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : Type _ :=
  DirectedInverseLimit (fun i : (FiniteIndexFilter L)ᵒᵈ ↦ QuotientRL (OrderDual.ofDual i).1.toCon)
    (profiniteCompletionBond L)

namespace ProfiniteCompletion

variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

/-- Lattice structure on `ProfiniteCompletion L`. -/
instance instLattice : Lattice (ProfiniteCompletion L) :=
  DirectedInverseLimit.instLattice

/-- Bounded-order structure on `ProfiniteCompletion L`. -/
instance instBoundedOrder : BoundedOrder (ProfiniteCompletion L) :=
  DirectedInverseLimit.instBoundedOrder

/-- Commutative residuated-lattice structure on `ProfiniteCompletion L`. -/
instance instCommResiduatedLattice : CommResiduatedLattice (ProfiniteCompletion L) :=
  DirectedInverseLimit.instCommResiduatedLattice

/-- Integrality of `ProfiniteCompletion L`. -/
instance instIsIntegralResiduated : IsIntegralResiduated (ProfiniteCompletion L) :=
  DirectedInverseLimit.instIsIntegralResiduated

end ProfiniteCompletion

/-- Canonical homomorphism `e_L : L → L̂` (`main.tex:379`) sending `a` to `([a]_F)_{F}`. -/
def canonicalToProfiniteCompletion (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : RLHom L (ProfiniteCompletion L) :=
  ⟨fun a ↦ ⟨fun i ↦ QuotientRL.mk (OrderDual.ofDual i).1.toCon a, fun _ _ _ ↦ rfl⟩,
    fun x y ↦ DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_sup _ x y,
    fun x y ↦ DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_inf _ x y,
    fun x y ↦ DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_mul _ x y,
    fun x y ↦ DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_himp _ x y,
    DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_bot _,
    DirectedInverseLimit.ext fun _ ↦ QuotientRL.mk_top _⟩

/-- Cofinal subsystem isomorphism (`\label{3.3}`, algebraic form): restricting an inverse system of
residuated lattices over a directed poset `I` to a cofinal subset `I' ⊆ I` yields an `RLIso`. -/
noncomputable def prop_3_3_cofinal_inverse_limit_iso {I : Type*} [Preorder I]
    [IsDirected I (· ≤ ·)] {A : I → Type*} [∀ i, CommResiduatedLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsIntegralResiduated (A i)]
    {φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j} [Fact (RLInverseSystem φ)]
    {I' : Set I} (hcof : ∀ i : I, ∃ i' ∈ I', i ≤ i') :
    RLIso (DirectedInverseLimit A φ)
      (DirectedInverseLimit (fun i' : I' ↦ A i'.1) (fun _ _ h ↦ φ h)) :=
  DirectedInverseLimit.cofinalRLIso hcof

/-- Cofinal subsystem isomorphism (`\label{3.3}`, topological-algebraic form): when the bonding maps
are continuous, restriction to a cofinal subset yields a `TopRLIso`. -/
noncomputable def prop_3_3_cofinal_inverse_limit_topRLIso {I : Type*} [Preorder I]
    [IsDirected I (· ≤ ·)] {A : I → Type*} [∀ i, CommResiduatedLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsIntegralResiduated (A i)] [∀ i, TopologicalSpace (A i)]
    {φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j} [hf : Fact (RLInverseSystem φ)]
    (hcont : ∀ ⦃j i : I⦄ (h : j ≤ i), Continuous (φ h))
    {I' : Set I} (hcof : ∀ i : I, ∃ i' ∈ I', i ≤ i') :
    TopRLIso (DirectedInverseLimit A φ)
      (DirectedInverseLimit (fun i' : I' ↦ A i'.1) (fun _ _ h ↦ φ h)) :=
  let hhomeo := DirectedInverseLimit.cofinalHomeomorph hcof
    (fun _ _ _ h₁₂ h₂₃ x ↦ (hf.out.1.map_map h₁₂ h₂₃ x).symm) hcont
  { DirectedInverseLimit.cofinalRLIso hcof with
    continuous_toFun := hhomeo.continuous_toFun
    continuous_invFun := hhomeo.continuous_invFun }

end InverseSystemsAndProfiniteCompletion

section ProfiniteSpacesAndAlgebras

/-- Three-way characterization of profinite spaces: profinite iff compact Hausdorff
and totally disconnected, iff compact Hausdorff and zero-dimensional. -/
theorem thm_3_4_profinite_space_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE [
      IsProfiniteSpace X,
      CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X,
      CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X] :=
  isProfiniteSpace_tfae X

/-- Algebraic profiniteness: a residuated lattice `L : Type u` is profinite if it is
isomorphic as a residuated lattice to the inverse limit of a directed inverse system of finite
residuated lattices over a nonempty directed poset. -/
def IsProfiniteRL (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (A : I → Type u) (_ : ∀ i, CommResiduatedLattice (A i)) (_ : ∀ i, BoundedOrder (A i))
    (_ : ∀ i, IsIntegralResiduated (A i)) (_ : ∀ i, Finite (A i))
    (φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j) (_ : Fact (RLInverseSystem φ)),
    Nonempty (RLIso L (DirectedInverseLimit A φ))

/-- Topological-algebraic profiniteness: a topological residuated lattice `(L, τ)` is profinite if
it is topologically and algebraically isomorphic (`TopRLIso`) to the inverse limit of an inverse
system of finite discrete residuated lattices over a nonempty directed poset. -/
def IsProfiniteTopRL (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (A : I → Type u) (_ : ∀ i, CommResiduatedLattice (A i)) (_ : ∀ i, BoundedOrder (A i))
    (_ : ∀ i, IsIntegralResiduated (A i)) (_ : ∀ i, TopologicalSpace (A i))
    (_ : ∀ i, DiscreteTopology (A i)) (_ : ∀ i, Finite (A i))
    (φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j) (_ : Fact (RLInverseSystem φ)),
    Nonempty (TopRLIso L (DirectedInverseLimit A φ))

/-- Every inverse limit of topological residuated lattices is a topological residuated lattice in
its subspace topology inherited from `∀ i, A i` (`\label{3.7}`, `\label{3.8a}`(i)). -/
theorem isTopologicalRL_directedInverseLimit {I : Type*} [Preorder I] {A : I → Type*}
    [∀ i, CommResiduatedLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsIntegralResiduated (A i)] [∀ i, TopologicalSpace (A i)]
    (hA : ∀ i, IsTopologicalRL (A i))
    {φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j} [Fact (RLInverseSystem φ)] :
    IsTopologicalRL (DirectedInverseLimit A φ) := by
  let X := DirectedInverseLimit A φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_pi fun i ↦ (hA i).continuous_sup.comp <|
      ((DirectedInverseLimit.continuous_proj i).comp continuous_fst).prodMk
        ((DirectedInverseLimit.continuous_proj i).comp continuous_snd)).subtype_mk _
  · exact (continuous_pi fun i ↦ (hA i).continuous_inf.comp <|
      ((DirectedInverseLimit.continuous_proj i).comp continuous_fst).prodMk
        ((DirectedInverseLimit.continuous_proj i).comp continuous_snd)).subtype_mk _
  · exact (continuous_pi fun i ↦ (hA i).continuous_mul.comp <|
      ((DirectedInverseLimit.continuous_proj i).comp continuous_fst).prodMk
        ((DirectedInverseLimit.continuous_proj i).comp continuous_snd)).subtype_mk _
  · exact (continuous_pi fun i ↦ (hA i).continuous_himp.comp <|
      ((DirectedInverseLimit.continuous_proj i).comp continuous_fst).prodMk
        ((DirectedInverseLimit.continuous_proj i).comp continuous_snd)).subtype_mk _

/-- Transport `IsTopologicalRL` across a `TopRLIso`. -/
theorem TopRLIso.isTopologicalRL {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] [CommResiduatedLattice M] [BoundedOrder M] [TopologicalSpace M]
    (e : TopRLIso L M) (hM : IsTopologicalRL M) : IsTopologicalRL L := by
  have hprod : Continuous (fun p : L × L ↦ (e p.1, e p.2)) :=
    (e.continuous_toFun.comp continuous_fst).prodMk (e.continuous_toFun.comp continuous_snd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun p : L × L ↦ p.1 ⊔ p.2) =
        fun p : L × L ↦ e.symm (e p.1 ⊔ e p.2) := by
      ext p; change p.1 ⊔ p.2 = RLIso.symm e.toRLIso (e.toRLIso p.1 ⊔ e.toRLIso p.2)
      rw [← e.toRLIso.map_sup, RLIso.symm_apply_apply]
    rw [heq]; exact e.continuous_invFun.comp (hM.continuous_sup.comp hprod)
  · have heq : (fun p : L × L ↦ p.1 ⊓ p.2) =
        fun p : L × L ↦ e.symm (e p.1 ⊓ e p.2) := by
      ext p; change p.1 ⊓ p.2 = RLIso.symm e.toRLIso (e.toRLIso p.1 ⊓ e.toRLIso p.2)
      rw [← e.toRLIso.map_inf, RLIso.symm_apply_apply]
    rw [heq]; exact e.continuous_invFun.comp (hM.continuous_inf.comp hprod)
  · have heq : (fun p : L × L ↦ p.1 * p.2) =
        fun p : L × L ↦ e.symm (e p.1 * e p.2) := by
      ext p; change p.1 * p.2 = RLIso.symm e.toRLIso (e.toRLIso p.1 * e.toRLIso p.2)
      rw [← e.toRLIso.map_mul, RLIso.symm_apply_apply]
    rw [heq]; exact e.continuous_invFun.comp (hM.continuous_mul.comp hprod)
  · have heq : (fun p : L × L ↦ p.1 ⇨ p.2) =
        fun p : L × L ↦ e.symm (e p.1 ⇨ e p.2) := by
      ext p; change p.1 ⇨ p.2 = RLIso.symm e.toRLIso (e.toRLIso p.1 ⇨ e.toRLIso p.2)
      rw [← e.toRLIso.map_himp, RLIso.symm_apply_apply]
    rw [heq]; exact e.continuous_invFun.comp (hM.continuous_himp.comp hprod)

/-- Every profinite residuated lattice is a Boolean (compact, Hausdorff, zero-dimensional,
profinite) topological residuated lattice in its profinite topology. -/
theorem prop_3_6_profinite_is_boolean_topRL {L : Type u} [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] (hL : IsProfiniteTopRL L) :
    IsTopologicalRL L ∧ CompactSpace L ∧ T2Space L ∧ ZeroDimensionalSpace L ∧
      IsProfiniteSpace L := by
  rcases hL with ⟨I, _, _, _, A, _, _, _, _, _, _, φ, hφ, ⟨e⟩⟩
  have hdisc_topRL : ∀ i, IsTopologicalRL (A i) := fun _ ↦
    ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  have htopRL_lim : IsTopologicalRL (DirectedInverseLimit A φ) :=
    isTopologicalRL_directedInverseLimit hdisc_topRL
  have hprof : IsProfiniteSpace L :=
    ⟨I, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance, inferInstance,
      φ, fun i ↦ funext fun x ↦ hφ.out.1.map_self x,
      fun _ _ _ h₁ h₂ ↦ funext fun x ↦ (hφ.out.1.map_map h₁ h₂ x).symm, ⟨e.toHomeomorph⟩⟩
  exact ⟨e.isTopologicalRL htopRL_lim, hprof.compactSpace, hprof.t2Space,
    hprof.zeroDimensionalSpace, hprof⟩

/-- Remark `\label{3.7}` (`main.tex:420-424`): for any inverse system of finite discrete
residuated lattices `A : I → Type u` over a nonempty directed poset `I`, the inverse limit
`DirectedInverseLimit A φ` is a topological residuated lattice, its underlying set
`DirectedInverseLimitSet A φ` is closed in `∀ i, A i`, and `DirectedInverseLimit A φ` is a
compact Hausdorff zero-dimensional profinite space. -/
theorem rem_3_7_inverseLimit_closed_boolean {I : Type u} [PartialOrder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] {A : I → Type u}
    [∀ i, CommResiduatedLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsIntegralResiduated (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] [∀ i, Finite (A i)]
    {φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j} [hφ : Fact (RLInverseSystem φ)] :
    IsTopologicalRL (DirectedInverseLimit A φ) ∧
    IsClosed (DirectedInverseLimitSet A φ) ∧
    CompactSpace (DirectedInverseLimit A φ) ∧
    T2Space (DirectedInverseLimit A φ) ∧
    ZeroDimensionalSpace (DirectedInverseLimit A φ) ∧
    IsProfiniteSpace (DirectedInverseLimit A φ) := by
  have hdisc_topRL : ∀ i, IsTopologicalRL (A i) := fun _ ↦
    ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  have hcont : ∀ ⦃j i : I⦄ (h : j ≤ i), Continuous (φ h) :=
    fun _ _ _ ↦ continuous_of_discreteTopology
  have hclosed : IsClosed (DirectedInverseLimitSet A φ) :=
    @Topology.isClosed_directedInverseLimitSet I _ A φ _ inferInstance hcont
  have hprof : IsProfiniteTopRL (DirectedInverseLimit A φ) :=
    ⟨I, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ, ⟨TopRLIso.refl _⟩⟩
  obtain ⟨htopRL, hcomp, ht2, hzd, hps⟩ := prop_3_6_profinite_is_boolean_topRL hprof
  exact ⟨htopRL, hclosed, hcomp, ht2, hzd, hps⟩

/-- Every profinite topological residuated lattice forgets to an algebraically profinite residuated
lattice. -/
theorem IsProfiniteTopRL.isProfiniteRL {L : Type u} [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] (hL : IsProfiniteTopRL L) : IsProfiniteRL L := by
  rcases hL with ⟨I, _, _, _, A, _, _, _, _, _, _, φ, hφ, ⟨e⟩⟩
  exact ⟨I, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, hφ, ⟨e.toRLIso⟩⟩

end ProfiniteSpacesAndAlgebras

section BaireCategoryAndCountableCounterexample

/-- Baire category property for profinite residuated lattices (`\label{3.8}`(a)): a profinite
topological residuated lattice `L` is never covered by countably many closed subsets with empty
interior. -/
theorem prop_3_8a_baire_category {L : Type u} [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] (hL : IsProfiniteTopRL L) (C : ℕ → Set L)
    (hC_closed : ∀ n, IsClosed (C n)) (hC_int : ∀ n, interior (C n) = ∅) :
    (⋃ n, C n) ≠ Set.univ := by
  obtain ⟨_, hcomp, _, hzd, _⟩ := prop_3_6_profinite_is_boolean_topRL hL
  intro hcov
  let D : ℕ → Set L := fun n ↦ (C n)ᶜ
  have hD_open : ∀ n, IsOpen (D n) := fun n ↦ (hC_closed n).isOpen_compl
  have hD_inter : ∀ {W : Set L}, IsOpen W → W.Nonempty → ∀ n, (W ∩ D n).Nonempty := by
    intro W hW hWne n
    by_contra! hempty
    have hsub : W ⊆ C n := fun x hxW ↦ by
      by_contra hxC
      exact Set.notMem_empty x (hempty ▸ ⟨hxW, hxC⟩)
    have hW_sub_int : W ⊆ interior (C n) := interior_maximal hsub hW
    rw [hC_int n, Set.subset_empty_iff] at hW_sub_int
    exact hWne.ne_empty hW_sub_int
  have hex_clopen : ∀ {W : Set L}, IsOpen W → W.Nonempty → ∀ n,
      ∃ U : Set L, U.Nonempty ∧ IsClopen U ∧ U ⊆ W ∩ D n := by
    intro W hW hWne n
    obtain ⟨x, hx⟩ := hD_inter hW hWne n
    have hnhds : W ∩ D n ∈ 𝓝 x := (hW.inter (hD_open n)).mem_nhds hx
    obtain ⟨U, ⟨hU_clopen, hxU⟩, hU_sub⟩ :=
      (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp hzd x).mem_iff.mp hnhds
    exact ⟨U, ⟨x, hxU⟩, hU_clopen, hU_sub⟩
  have h0 := hex_clopen isOpen_univ ⟨1, trivial⟩ 0
  let step : ∀ (n : ℕ) (S : {U : Set L // U.Nonempty ∧ IsClopen U}),
      {U : Set L // U.Nonempty ∧ IsClopen U ∧ U ⊆ S.1 ∩ D (n + 1)} := fun n S ↦
    let hex := hex_clopen S.2.2.2 S.2.1 n.succ
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : ℕ → {U : Set L // U.Nonempty ∧ IsClopen U} :=
    Nat.rec ⟨Classical.choose h0, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2.1⟩
      fun n S ↦ ⟨(step n S).1, (step n S).2.1, (step n S).2.2.1⟩
  have hseq_sub : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 :=
    fun n x hx ↦ ((step n (seq n)).2.2.2 hx).1
  have hseq_D : ∀ n, (seq n).1 ⊆ D n := by
    rintro (_ | n)
    · exact fun x hx ↦ ((Classical.choose_spec h0).2.2 hx).2
    · exact fun x hx ↦ ((step n (seq n)).2.2.2 hx).2
  have hanti : Antitone (fun n ↦ (seq n).1) := antitone_nat_of_succ_le hseq_sub
  have hdir : Directed (· ⊇ ·) (fun n ↦ (seq n).1) := fun i j ↦
    ⟨max i j, hanti (le_max_left i j), hanti (le_max_right i j)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun n ↦ (seq n).1) hdir (fun n ↦ (seq n).2.1) (fun n ↦ (seq n).2.2.1.isCompact)
    (fun n ↦ (seq n).2.2.1)
  have hz_univ : z ∈ ⋃ n, C n := hcov ▸ trivial
  obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp hz_univ
  exact hseq_D n (Set.mem_iInter.mp hz n) hzn

/-- Sharp uncountability version of `\label{3.8}`(b): if `L` is a profinite topological residuated
lattice in which every singleton `{x}` has empty interior (no isolated points), then `L` is
uncountable. -/
theorem prop_3_8b_uncountable_of_empty_interior_singletons {L : Type u}
    [CommResiduatedLattice L] [BoundedOrder L] [TopologicalSpace L] (hL : IsProfiniteTopRL L)
    (hiso : ∀ x : L, interior ({x} : Set L) = ∅) :
    ¬ Countable L := by
  obtain ⟨_, _, ht2, _, _⟩ := prop_3_6_profinite_is_boolean_topRL hL
  intro hcount
  have hneL : Nonempty L := ⟨1⟩
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hcount
  refine prop_3_8a_baire_category hL (fun n ↦ {f n}) (fun _ ↦ isClosed_singleton)
    (fun n ↦ hiso (f n)) ?_
  ext x
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  obtain ⟨n, rfl⟩ := hf x
  exact ⟨n, rfl⟩

/-- Upper-segment truncation homomorphism `Godel (Fin (m + 2)) → Godel (Fin (n + 2))` for `n ≤ m`,
preserving `0, …, n` and collapsing `{n + 1, …, m + 1}` to `⊤`. -/
def godelFinTruncRLHom {n m : ℕ} (h : n ≤ m) :
    RLHom (Godel (Fin (m + 2))) (Godel (Fin (n + 2))) where
  toFun x := ⟨⟨min x.val.val (n + 1), by omega⟩⟩
  map_sup' x y := by
    rcases le_total x y with hxy | hyx
    · have hle : x.val.val ≤ y.val.val := hxy
      have hsup : (⟨⟨min x.val.val (n + 1), by omega⟩⟩ : Godel (Fin (n + 2))) ≤
          ⟨⟨min y.val.val (n + 1), by omega⟩⟩ := by
        change min x.val.val (n + 1) ≤ min y.val.val (n + 1); omega
      rw [sup_eq_right.mpr hxy, sup_eq_right.mpr hsup]
    · have hle : y.val.val ≤ x.val.val := hyx
      have hsup : (⟨⟨min y.val.val (n + 1), by omega⟩⟩ : Godel (Fin (n + 2))) ≤
          ⟨⟨min x.val.val (n + 1), by omega⟩⟩ := by
        change min y.val.val (n + 1) ≤ min x.val.val (n + 1); omega
      rw [sup_eq_left.mpr hyx, sup_eq_left.mpr hsup]
  map_inf' x y := by
    rcases le_total x y with hxy | hyx
    · have hle : x.val.val ≤ y.val.val := hxy
      have hinf : (⟨⟨min x.val.val (n + 1), by omega⟩⟩ : Godel (Fin (n + 2))) ≤
          ⟨⟨min y.val.val (n + 1), by omega⟩⟩ := by
        change min x.val.val (n + 1) ≤ min y.val.val (n + 1); omega
      rw [inf_eq_left.mpr hxy, inf_eq_left.mpr hinf]
    · have hle : y.val.val ≤ x.val.val := hyx
      have hinf : (⟨⟨min y.val.val (n + 1), by omega⟩⟩ : Godel (Fin (n + 2))) ≤
          ⟨⟨min x.val.val (n + 1), by omega⟩⟩ := by
        change min y.val.val (n + 1) ≤ min x.val.val (n + 1); omega
      rw [inf_eq_right.mpr hyx, inf_eq_right.mpr hinf]
  map_mul' x y := by
    apply Godel.ext; apply Fin.ext
    change min (min x.val.val y.val.val) (n + 1) =
      min (min x.val.val (n + 1)) (min y.val.val (n + 1))
    omega
  map_himp' x y := by
    apply Godel.ext; apply Fin.ext
    have hx_lt : x.val.val < m + 2 := x.val.isLt
    have hy_lt : y.val.val < m + 2 := y.val.isLt
    by_cases hxy : x.val ≤ y.val
    · have hle : x.val.val ≤ y.val.val := hxy
      have hmin_le : (⟨min x.val.val (n + 1), by omega⟩ : Fin (n + 2)) ≤
          ⟨min y.val.val (n + 1), by omega⟩ := by
        change min x.val.val (n + 1) ≤ min y.val.val (n + 1); omega
      simp [Godel.val_himp, hxy, hmin_le]
      omega
    · have hlt : y.val.val < x.val.val := not_le.mp hxy
      by_cases hy : y.val.val ≤ n
      · have hnot_min : ¬ (⟨min x.val.val (n + 1), by omega⟩ : Fin (n + 2)) ≤
            ⟨min y.val.val (n + 1), by omega⟩ := by
          change ¬ min x.val.val (n + 1) ≤ min y.val.val (n + 1); omega
        simp [Godel.val_himp, hxy, hnot_min]
      · have hmin_le : (⟨min x.val.val (n + 1), by omega⟩ : Fin (n + 2)) ≤
            ⟨min y.val.val (n + 1), by omega⟩ := by
          change min x.val.val (n + 1) ≤ min y.val.val (n + 1); omega
        simp [Godel.val_himp, hxy, hmin_le]
        omega
  map_bot' := by
    apply Godel.ext; apply Fin.ext
    change min 0 (n + 1) = 0; omega
  map_top' := by
    apply Godel.ext; apply Fin.ext
    change min (m + 1) (n + 1) = n + 1; omega

/-- Functorial bonding maps on `Godel (Fin (n + 2))` over `ℕ`. -/
def godelFinTruncBond ⦃n m : ℕ⦄ (h : n ≤ m) :
    Godel (Fin (m + 2)) → Godel (Fin (n + 2)) :=
  godelFinTruncRLHom h

/-- `RLInverseSystem` instance for `godelFinTruncBond`. -/
instance instFactRLInverseSystemGodelFinTrunc : Fact (RLInverseSystem godelFinTruncBond) where
  out := RLInverseSystem.of_rlHom (fun _ _ h ↦ godelFinTruncRLHom h)
    (fun n x ↦ by
      apply Godel.ext; apply Fin.ext
      change min x.val.val (n + 1) = x.val.val
      have hlt : x.val.val < n + 2 := x.val.isLt
      omega)
    (fun k n m hkn hnm x ↦ by
      apply Godel.ext; apply Fin.ext
      change min (min x.val.val (n + 1)) (k + 1) = min x.val.val (k + 1)
      omega)

/-- Discrete topology on finite Gödel chains `Godel (Fin (n + 2))`. -/
local instance instTopologicalSpaceGodelFin (n : ℕ) : TopologicalSpace (Godel (Fin (n + 2))) := ⊥

/-- Discrete-topology witness on `Godel (Fin (n + 2))`. -/
local instance instDiscreteTopologyGodelFin (n : ℕ) : DiscreteTopology (Godel (Fin (n + 2))) :=
  ⟨rfl⟩

/-- Countably infinite profinite residuated lattice `varprojlim_{n ∈ ℕ} Godel (Fin (n + 2))`. -/
abbrev GodelFinInvLim : Type :=
  DirectedInverseLimit (fun n : ℕ ↦ Godel (Fin (n + 2))) godelFinTruncBond

/-- Standing-hypothesis non-vacuity for Proposition `\label{3.8}`(b): `GodelFinInvLim` is a genuine
nontrivial profinite topological residuated lattice. -/
theorem prop_3_8b_hypotheses_nonvacuous :
    Nontrivial GodelFinInvLim ∧ IsProfiniteTopRL GodelFinInvLim := by
  have hFinGodel : ∀ n : ℕ, Finite (Godel (Fin (n + 2))) := fun n ↦
    Finite.of_equiv (Fin (n + 2)) ⟨fun a ↦ ⟨a⟩, Godel.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hnt : Nontrivial GodelFinInvLim :=
    ⟨⊥, ⊤, fun h ↦ by
      have h0 := congrArg (fun z : GodelFinInvLim ↦ (z.1 0).val.val) h
      exact absurd h0 (by decide)⟩
  exact ⟨hnt, ⟨ℕ, inferInstance, inferInstance, ⟨0⟩, fun n ↦ Godel (Fin (n + 2)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hFinGodel,
    godelFinTruncBond, inferInstance, ⟨TopRLIso.refl _⟩⟩⟩

private theorem godelFinInvLim_infinite_and_countable :
    ¬ Finite GodelFinInvLim ∧ Countable GodelFinInvLim := by
  let embedNat : ℕ → GodelFinInvLim := fun k ↦
    ⟨fun n ↦ ⟨⟨min k (n + 1), by omega⟩⟩, fun n m hnm ↦ by
      apply Godel.ext; apply Fin.ext
      change min (min k (m + 1)) (n + 1) = min k (n + 1)
      omega⟩
  have hinj_nat : Function.Injective embedNat := fun k₁ k₂ heq ↦ by
    let N := max k₁ k₂
    have hN := congrArg (fun z : GodelFinInvLim ↦ (z.1 N).val.val) heq
    change min k₁ (N + 1) = min k₂ (N + 1) at hN
    omega
  have hnot_fin : ¬ Finite GodelFinInvLim := fun hfin ↦
    Infinite.not_finite (Finite.of_injective embedNat hinj_nat)
  classical
  let decode : GodelFinInvLim → Option ℕ := fun z ↦
    if h : ∃ n : ℕ, z.1 n ≠ ⊤ then
      some (z.1 (Nat.find h)).val.val
    else
      none
  have hconst_of_ne_top : ∀ (z : GodelFinInvLim) {n : ℕ}, z.1 n ≠ ⊤ →
      (z.1 n).val.val ≤ n ∧ ∀ m : ℕ, (z.1 m).val.val = min (z.1 n).val.val (m + 1) := by
    intro z n hne
    have hlt : (z.1 n).val.val < n + 2 := (z.1 n).val.isLt
    have hnot_last : (z.1 n).val.val ≠ n + 1 := fun hlast ↦ hne (Godel.ext (Fin.ext hlast))
    have hle_n : (z.1 n).val.val ≤ n := by omega
    refine ⟨hle_n, fun m ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · have hbond := congrArg (fun u : Godel (Fin (n + 2)) ↦ u.val.val) (z.bond hnm)
      change min (z.1 m).val.val (n + 1) = (z.1 n).val.val at hbond
      omega
    · have hbond := congrArg (fun u : Godel (Fin (m + 2)) ↦ u.val.val) (z.bond hmn)
      change min (z.1 n).val.val (m + 1) = (z.1 m).val.val at hbond
      omega
  have hinj_decode : Function.Injective decode := by
    intro z₁ z₂ hdec
    by_cases h₁ : ∃ n : ℕ, z₁.1 n ≠ ⊤ <;> by_cases h₂ : ∃ n : ℕ, z₂.1 n ≠ ⊤
    · simp only [decode, h₁, h₂, ↓reduceDIte, Option.some.injEq] at hdec
      have hc₁ := (hconst_of_ne_top z₁ (Nat.find_spec h₁)).2
      have hc₂ := (hconst_of_ne_top z₂ (Nat.find_spec h₂)).2
      refine DirectedInverseLimit.ext fun m ↦ Godel.ext (Fin.ext ?_)
      rw [hc₁ m, hc₂ m, hdec]
    · simp [decode, h₁, h₂] at hdec
    · simp [decode, h₁, h₂] at hdec
    · push Not at h₁ h₂
      exact DirectedInverseLimit.ext fun m ↦ (h₁ m).trans (h₂ m).symm
  have hcount : Countable GodelFinInvLim := Function.Injective.countable hinj_decode
  exact ⟨hnot_fin, hcount⟩

/-- Disproof of Proposition `\label{3.8}`(b) (`main.tex:432`, `arXiv:2302.11333v1`): there exists a
profinite topological residuated lattice (`GodelFinInvLim`) whose underlying set is countably
infinite (neither finite nor uncountable). -/
theorem not_prop_3_8b_finite_or_uncountable :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        [TopologicalSpace L], IsProfiniteTopRL L → Finite L ∨ ¬ Countable L) := by
  intro hall
  obtain ⟨hnot_fin, hcount⟩ := godelFinInvLim_infinite_and_countable
  rcases hall GodelFinInvLim prop_3_8b_hypotheses_nonvacuous.2 with hfin | huncount
  · exact hnot_fin hfin
  · exact huncount hcount

/-- Disproof of Proposition `\label{3.8}`(b) (`main.tex:432`, `arXiv:2302.11333v1`) in its
purely algebraic `IsProfiniteRL` formulation: `GodelFinInvLim` is an algebraically profinite
residuated lattice whose underlying set is countably infinite. -/
theorem not_prop_3_8b_algebraic_finite_or_uncountable :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L],
        IsProfiniteRL L → Finite L ∨ ¬ Countable L) := by
  intro hall
  obtain ⟨hnot_fin, hcount⟩ := godelFinInvLim_infinite_and_countable
  rcases hall GodelFinInvLim prop_3_8b_hypotheses_nonvacuous.2.isProfiniteRL with hfin | huncount
  · exact hnot_fin hfin
  · exact huncount hcount

end BaireCategoryAndCountableCounterexample

section CompactProfiniteCharacterizations

/-- Structural and topological properties of inverse limits of topological residuated lattices. -/
theorem lem_3_9_inverse_limit_topRL {I : Type*} [Preorder I] {L : I → Type*}
    [∀ i, CommResiduatedLattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, IsIntegralResiduated (L i)] [∀ i, TopologicalSpace (L i)]
    (hL : ∀ i, IsTopologicalRL (L i))
    {φ : ∀ ⦃j i : I⦄, j ≤ i → L i → L j} [Fact (RLInverseSystem φ)]
    (hcont : ∀ ⦃j i : I⦄ (h : j ≤ i), Continuous (φ h)) :
    (IsRLHom (fun x : DirectedInverseLimit L φ ↦ x.1) ∧
      IsTopologicalRL (DirectedInverseLimit L φ)) ∧
    ((∀ i, T2Space (L i)) → IsClosed (DirectedInverseLimitSet L φ)) ∧
    ((∀ i, CompactSpace (L i)) → (∀ i, T2Space (L i)) → Nonempty (DirectedInverseLimit L φ)) :=
  ⟨⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩,
      isTopologicalRL_directedInverseLimit hL⟩,
    fun hT2 ↦ @Topology.isClosed_directedInverseLimitSet I _ L φ _ hT2 hcont,
    fun _ _ ↦ ⟨1⟩⟩

/-- In an inverse limit `L = varprojlim L_i` of finite discrete residuated lattices over a nonempty
directed poset `I`, the projection kernels `S_i = ker(π_i)` are clopen (hence open) neighborhoods of
`1` forming a fundamental system of open neighborhoods of `1`. -/
theorem prop_3_10_ker_nhds_basis_one {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {A : I → Type*} [∀ i, CommResiduatedLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsIntegralResiduated (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)]
    {φ : ∀ ⦃j i : I⦄, j ≤ i → A i → A j} [Fact (RLInverseSystem φ)] :
    (∀ i : I, IsClopen (((DirectedInverseLimit.projRLHom (f := φ) i).ker : RLFilter
      (DirectedInverseLimit A φ)) : Set (DirectedInverseLimit A φ))) ∧
    (𝓝 (1 : DirectedInverseLimit A φ)).HasBasis (fun _ : I ↦ True)
      (fun i : I ↦ (((DirectedInverseLimit.projRLHom (f := φ) i).ker : RLFilter
        (DirectedInverseLimit A φ)) : Set (DirectedInverseLimit A φ))) := by
  let L := DirectedInverseLimit A φ
  have hclopen : ∀ i : I,
      IsClopen (((DirectedInverseLimit.projRLHom (f := φ) i).ker : RLFilter L) : Set L) := by
    intro i
    have hpre : (((DirectedInverseLimit.projRLHom (f := φ) i).ker : RLFilter L) : Set L) =
        DirectedInverseLimit.proj i ⁻¹' ({(1 : A i)} : Set (A i)) := by
      ext x; rfl
    rw [hpre]
    exact isClopen_discrete {(1 : A i)} |>.preimage (DirectedInverseLimit.continuous_proj i)
  refine ⟨hclopen, ⟨fun U ↦ ?_⟩⟩
  let coeFn : DirectedInverseLimit A φ → ∀ i, A i := fun x ↦ x.1
  have hInd : IsInducing coeFn := ⟨rfl⟩
  rw [hInd.nhds_eq_comap, Filter.mem_comap]
  change (∃ V ∈ 𝓝 (fun i : I ↦ (1 : A i)), coeFn ⁻¹' V ⊆ U) ↔ _
  rw [nhds_pi]
  constructor
  · rintro ⟨V, hV, hVU⟩
    obtain ⟨S, hS_fin, t, ht_nhds, hSub⟩ := Filter.mem_pi.mp hV
    obtain ⟨i₀, hi₀⟩ := hS_fin.bddAbove
    refine ⟨i₀, trivial, fun x hx ↦ hVU ?_⟩
    have hx1 : x.1 i₀ = 1 := hx
    apply hSub
    intro j hjS
    have hxj : x.1 j = 1 := by
      rw [← x.bond (hi₀ hjS), hx1]
      exact ((Fact.out : RLInverseSystem φ).2 (hi₀ hjS)).map_one
    change x.1 j ∈ t j
    rw [hxj]
    exact mem_of_mem_nhds (ht_nhds j)
  · rintro ⟨i₀, -, hsub⟩
    classical
    refine ⟨Set.pi {i₀} fun _ ↦ {(1 : A _)}, Filter.mem_pi.mpr
      ⟨{i₀}, Set.finite_singleton i₀, fun i ↦ if i = i₀ then {(1 : A i)} else Set.univ,
        fun i ↦ ?_, fun y hy ↦ ?_⟩,
      fun x hx ↦ hsub ?_⟩
    · by_cases h : i = i₀
      · simp [h]
      · simp [h]
    · intro j hj
      rw [Set.mem_singleton_iff.mp hj]
      simpa using hy i₀ (Set.mem_singleton i₀)
    · exact hx i₀ (Set.mem_singleton i₀)

/-- Every clopen filter `F` in a compact topological residuated lattice `(L, τ)` has finite quotient
`QuotientRL F.toCon` and continuous quotient projection into discrete `QuotientRL F.toCon`. -/
theorem finite_and_continuous_quotient_of_clopen_filter {L : Type*} [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [TopologicalSpace L] [CompactSpace L]
    (hL : IsTopologicalRL L) {F : RLFilter L} (hF : IsClopen (F : Set L)) :
    Finite (QuotientRL F.toCon) ∧
      @Continuous L (QuotientRL F.toCon) _ ⊥ (QuotientRL.mk F.toCon) := by
  have hopen_coset : ∀ x : L, IsOpen (F.coset x) :=
    (hL.isOpen_filter_iff_forall_coset F).mp hF.2
  have hcont : @Continuous L (QuotientRL F.toCon) _ ⊥ (QuotientRL.mk F.toCon) := by
    let instTopQ : TopologicalSpace (QuotientRL F.toCon) := ⊥
    have hDiscQ : DiscreteTopology (QuotientRL F.toCon) := ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro q
    obtain ⟨a, rfl⟩ := QuotientRL.mkRLHom_surjective F.toCon q
    have hpre : QuotientRL.mk F.toCon ⁻¹' {QuotientRL.mk F.toCon a} = F.coset a := by
      ext x
      change QuotientRL.mk F.toCon x = QuotientRL.mk F.toCon a ↔ x ∈ F.coset a
      rw [QuotientRL.mk_eq_mk_iff, RLFilter.mem_coset_iff_mem_cTheta, RLFilter.toCon_def]
      exact ⟨F.toCon.isLatticeCongruence.symm, F.toCon.isLatticeCongruence.symm⟩
    change IsOpen (QuotientRL.mk F.toCon ⁻¹' {QuotientRL.mk F.toCon a})
    rw [hpre]
    exact hopen_coset a
  have hcov : (Set.univ : Set L) ⊆ ⋃ x : L, F.coset x :=
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, F.self_mem_coset y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : L ↦ F.coset x) hopen_coset hcov
  have hfin : Finite (QuotientRL F.toCon) :=
    Finite.of_surjective (fun x : t ↦ QuotientRL.mk F.toCon x.1) fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientRL.mkRLHom_surjective F.toCon q
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      refine ⟨⟨x, hxt⟩, (QuotientRL.mk_eq_mk_iff F.toCon).mpr ?_⟩
      rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def] at hyx
  exact ⟨hfin, hcont⟩

/-- Characterization of profiniteness for compact topological residuated lattices via clopen
filters (`\label{3.10}`, filter form). -/
theorem thm_3_11_compact_profinite_iff_clopen_filters (L : Type u) [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [TopologicalSpace L] [CompactSpace L]
    (hL : IsTopologicalRL L) :
    IsProfiniteTopRL L ↔
      ∃ 𝒮 : Set (RLFilter L), IsFilterSystem 𝒮 ∧ (∀ F ∈ 𝒮, IsClopen (F : Set L)) ∧
        ∀ x y : L, x ≠ y → ∃ F ∈ 𝒮, F.coset x ≠ F.coset y := by
  constructor
  · rintro ⟨I, _, _, ⟨i₀⟩, A, _, _, _, _, _, _, φ, hφ, ⟨e⟩⟩
    let k : I → RLFilter L := fun i ↦
      ((DirectedInverseLimit.projRLHom (f := φ) i).comp e.toRLHom).ker
    refine ⟨Set.range k, ⟨⟨k i₀, i₀, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
      obtain ⟨i₃, h₁, h₂⟩ := directed_of (· ≤ ·) i₁ i₂
      refine ⟨k i₃, ⟨i₃, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change (e x).1 i₁ = 1
        rw [← (e x).bond h₁]
        change φ h₁ (DirectedInverseLimit.proj i₃ (e x)) = 1
        rw [show DirectedInverseLimit.proj i₃ (e x) = 1 from hx]
        exact (hφ.out.2 h₁).map_one
      · change (e x).1 i₂ = 1
        rw [← (e x).bond h₂]
        change φ h₂ (DirectedInverseLimit.proj i₃ (e x)) = 1
        rw [show DirectedInverseLimit.proj i₃ (e x) = 1 from hx]
        exact (hφ.out.2 h₂).map_one
    · rintro _ ⟨i, rfl⟩
      have hpre : (k i : Set L) =
          (fun x : L ↦ DirectedInverseLimit.proj i (e x)) ⁻¹' ({(1 : A i)} : Set (A i)) := rfl
      rw [hpre]
      exact (isClopen_discrete {(1 : A i)}).preimage
        ((DirectedInverseLimit.continuous_proj i).comp e.continuous_toFun)
    · intro x y hxy
      have hne : e.toRLIso x ≠ e.toRLIso y := fun heq ↦ hxy ((EquivLike.injective e.toRLIso) heq)
      have hex : ∃ i : I, (e.toRLIso x).1 i ≠ (e.toRLIso y).1 i := by
        by_contra! hall
        exact hne (DirectedInverseLimit.ext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨k i, ⟨i, rfl⟩, fun hcoset ↦ hi ?_⟩
      have hcon := (k i).coset_eq_coset_iff.mp hcoset
      exact (((DirectedInverseLimit.projRLHom (f := φ) i).comp e.toRLHom).mem_ker_toCon_iff).mp hcon
  · rintro ⟨𝒮, ⟨⟨F₀, hF₀⟩, hdir⟩, hclopen, hsep⟩
    let Γ := (𝒮 : Type u)ᵒᵈ
    let instPO : PartialOrder Γ := inferInstanceAs (PartialOrder 𝒮ᵒᵈ)
    have hNeΓ : Nonempty Γ := ⟨OrderDual.toDual ⟨F₀, hF₀⟩⟩
    have hDirΓ : IsDirected Γ (· ≤ ·) :=
      ⟨fun a b ↦
        let ⟨G, hG, hGa, hGb⟩ := hdir (OrderDual.ofDual a).1 (OrderDual.ofDual a).2
          (OrderDual.ofDual b).1 (OrderDual.ofDual b).2
        ⟨OrderDual.toDual ⟨G, hG⟩, hGa, hGb⟩⟩
    let P : Γ → Type u := fun g ↦ QuotientRL (OrderDual.ofDual g).1.toCon
    let instTopP : ∀ g : Γ, TopologicalSpace (P g) := fun _ ↦ ⊥
    have hDiscP : ∀ g : Γ, DiscreteTopology (P g) := fun _ ↦ ⟨rfl⟩
    have hFinP : ∀ g : Γ, Finite (P g) := fun g ↦
      (finite_and_continuous_quotient_of_clopen_filter hL
        (hclopen _ (OrderDual.ofDual g).2)).1
    let f : ∀ ⦃g₁ g₂ : Γ⦄, g₁ ≤ g₂ → P g₂ → P g₁ :=
      fun _ _ h ↦ quotientTransitionHom (Subtype.coe_le_coe.mpr (OrderDual.ofDual_le_ofDual.mp h))
    have hFactF : Fact (RLInverseSystem f) :=
      ⟨RLInverseSystem.of_rlHom
        (fun _ _ h ↦
          quotientTransitionHom (Subtype.coe_le_coe.mpr (OrderDual.ofDual_le_ofDual.mp h)))
        (fun _ ↦ Quotient.ind fun _ ↦ rfl) (fun _ _ _ _ _ ↦ Quotient.ind fun _ ↦ rfl)⟩
    let φ : ∀ g : Γ, L → P g := fun g x ↦ QuotientRL.mk (OrderDual.ofDual g).1.toCon x
    have hφ_compat : ∀ ⦃g₁ g₂ : Γ⦄ (h : g₁ ≤ g₂) (x : L), f h (φ g₂ x) = φ g₁ x :=
      fun _ _ _ _ ↦ rfl
    have hφ_cont : ∀ g : Γ, Continuous (φ g) := fun g ↦
      (finite_and_continuous_quotient_of_clopen_filter hL
        (hclopen _ (OrderDual.ofDual g).2)).2
    have hφ_surj : ∀ g : Γ, Function.Surjective (φ g) := fun g ↦
      QuotientRL.mkRLHom_surjective (OrderDual.ofDual g).1.toCon
    have hinj : Function.Injective (DirectedInverseLimit.lift φ hφ_compat) := by
      rw [DirectedInverseLimit.injective_lift_iff]
      intro x y hxy
      by_contra hne
      obtain ⟨F, hF, hcos⟩ := hsep x y hne
      apply hcos
      rw [RLFilter.coset_eq_coset_iff, ← QuotientRL.mk_eq_mk_iff]
      exact hxy (OrderDual.toDual ⟨F, hF⟩)
    let hhomeo : L ≃ₜ DirectedInverseLimit P f :=
      DirectedInverseLimit.liftHomeomorph φ hφ_compat hφ_cont hφ_surj hinj
    let hiso : TopRLIso L (DirectedInverseLimit P f) :=
      { toEquiv := hhomeo.toEquiv
        map_sup' := fun x y ↦ DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_sup _ x y
        map_inf' := fun x y ↦ DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_inf _ x y
        map_mul' := fun x y ↦ DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_mul _ x y
        map_himp' := fun x y ↦ DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_himp _ x y
        map_bot' := DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_bot _
        map_top' := DirectedInverseLimit.ext fun g ↦ QuotientRL.mk_top _
        continuous_toFun := hhomeo.continuous_toFun
        continuous_invFun := hhomeo.continuous_invFun }
    exact ⟨Γ, inferInstance, inferInstance, inferInstance, P, inferInstance, inferInstance,
      inferInstance, fun _ ↦ ⊥, fun _ ↦ ⟨rfl⟩, inferInstance, f, inferInstance, ⟨hiso⟩⟩

/-- Characterization of profiniteness for compact topological residuated lattices via clopen
congruences (`\label{3.10}`, congruence form). -/
theorem thm_3_11_compact_profinite_iff_clopen_congruences (L : Type u) [CommResiduatedLattice L]
    [BoundedOrder L] [IsIntegralResiduated L] [TopologicalSpace L] [CompactSpace L]
    (hL : IsTopologicalRL L) :
    IsProfiniteTopRL L ↔
      ∃ 𝒞 : Set (RLCon L), 𝒞.Nonempty ∧ DirectedOn (· ≥ ·) 𝒞 ∧
        (∀ θ ∈ 𝒞, IsClopen (θ : Set (L × L))) ∧
        ∀ x y : L, x ≠ y → ∃ θ ∈ 𝒞, (x, y) ∉ θ := by
  rw [thm_3_11_compact_profinite_iff_clopen_filters L hL]
  let e := thm_2_4_filter_congruence_iso L
  constructor
  · rintro ⟨𝒮, ⟨hne, hdir⟩, hclopen, hsep⟩
    refine ⟨e '' 𝒮, hne.image e, ?_, ?_, ?_⟩
    · rintro _ ⟨F₁, h₁, rfl⟩ _ ⟨F₂, h₂, rfl⟩
      obtain ⟨F₃, h₃, hle₁, hle₂⟩ := hdir F₁ h₁ F₂ h₂
      exact ⟨e F₃, ⟨F₃, h₃, rfl⟩, e.monotone hle₁, e.monotone hle₂⟩
    · rintro _ ⟨F, hF, rfl⟩
      rw [hL.isClopen_con_iff_isClopen_filter]
      change IsClopen ((e.symm (e F) : RLFilter L) : Set L)
      rw [e.symm_apply_apply]
      exact hclopen F hF
    · intro x y hxy
      obtain ⟨F, hF, hcos⟩ := hsep x y hxy
      exact ⟨e F, ⟨F, hF, rfl⟩, fun hmem ↦ hcos (F.coset_eq_coset_iff.mpr hmem)⟩
  · rintro ⟨𝒞, hne, hdir, hclopen, hsep⟩
    refine ⟨e.symm '' 𝒞, ⟨hne.image e.symm, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨θ₁, h₁, rfl⟩ _ ⟨θ₂, h₂, rfl⟩
      obtain ⟨θ₃, h₃, hle₁, hle₂⟩ := hdir θ₁ h₁ θ₂ h₂
      exact ⟨e.symm θ₃, ⟨θ₃, h₃, rfl⟩, e.symm.monotone hle₁, e.symm.monotone hle₂⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact (hL.isClopen_con_iff_isClopen_filter θ).mp (hclopen θ hθ)
    · intro x y hxy
      obtain ⟨θ, hθ, hnot⟩ := hsep x y hxy
      refine ⟨e.symm θ, ⟨θ, hθ, rfl⟩, fun hcos ↦ hnot ?_⟩
      have hm := (e.symm θ).coset_eq_coset_iff.mp hcos
      change (x, y) ∈ e (e.symm θ) at hm
      rwa [e.apply_symm_apply] at hm

/-- Filter-family characterization of subdirect products of residuated lattices. -/
theorem prop_3_12_subdirect_product_iff_filters (L : Type*) {ι : Type*} (Q : ι → Type*)
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
    [∀ i, CommResiduatedLattice (Q i)] [∀ i, BoundedOrder (Q i)]
    [∀ i, IsIntegralResiduated (Q i)] :
    IsRLSubdirectProduct L Q ↔
      ∃ F : ι → RLFilter L,
        (⨅ i, F i) = ⊥ ∧ ∀ i, Nonempty (RLIso (QuotientRL (F i).toCon) (Q i)) :=
  isRLSubdirectProduct_iff_exists_filters L Q

/-- Residual finiteness of a topological residuated lattice (`main.tex:511-512`): distinct elements
are separated by continuous homomorphisms into finite discrete residuated lattices. -/
def IsResiduallyFiniteTopRL (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] : Prop :=
  ∀ x y : L, x ≠ y →
    ∃ (F : Type u) (_ : CommResiduatedLattice F) (_ : BoundedOrder F)
      (_ : IsIntegralResiduated F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : Finite F) (φ : RLHom L F), Continuous φ ∧ φ x ≠ φ y

/-- Closed subdirect product of finite discrete residuated lattices (`main.tex:518`): `(L, τ)`
admits a closed topological embedding that is simultaneously a subdirect residuated-lattice
embedding into an indexed product of finite discrete residuated lattices. -/
def IsClosedSubdirectProductOfFiniteTopRL (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
    [TopologicalSpace L] : Prop :=
  ∃ (ι : Type u) (Q : ι → Type u) (_ : ∀ i, CommResiduatedLattice (Q i))
    (_ : ∀ i, BoundedOrder (Q i)) (_ : ∀ i, IsIntegralResiduated (Q i))
    (_ : ∀ i, TopologicalSpace (Q i)) (_ : ∀ i, DiscreteTopology (Q i))
    (_ : ∀ i, Finite (Q i)) (e : RLHom L (∀ i, Q i)),
    IsRLSubdirectEmbedding e ∧ IsClosedEmbedding e

/-- Three-way characterization of profiniteness for compact topological residuated lattices:
residually finite iff profinite iff a closed subdirect product of finite discrete
residuated lattices. -/
theorem thm_3_13_compact_profinite_tfae (L : Type u) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] [TopologicalSpace L] [CompactSpace L] (hL : IsTopologicalRL L) :
    List.TFAE [
      IsResiduallyFiniteTopRL L,
      IsProfiniteTopRL L,
      IsClosedSubdirectProductOfFiniteTopRL L] := by
  tfae_have 2 → 1 := by
    rintro ⟨I, _, _, _, A, _, _, _, _, _, _, φ, _, ⟨e⟩⟩ x y hxy
    have hne : e.toRLIso x ≠ e.toRLIso y := fun h ↦ hxy ((EquivLike.injective e.toRLIso) h)
    have hex : ∃ i : I, (e.toRLIso x).1 i ≠ (e.toRLIso y).1 i := by
      by_contra! hall; exact hne (DirectedInverseLimit.ext hall)
    obtain ⟨i, hi⟩ := hex
    exact ⟨A i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, (DirectedInverseLimit.projRLHom (f := φ) i).comp e.toRLHom,
      (DirectedInverseLimit.continuous_proj i).comp e.continuous_toFun, hi⟩
  tfae_have 1 → 3 := by
    intro hrf
    let ι : Type u := {p : L × L // p.1 ≠ p.2}
    have hchoice : ∀ p : ι, ∃ (F : Type u) (_ : CommResiduatedLattice F) (_ : BoundedOrder F)
        (_ : IsIntegralResiduated F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
        (_ : Finite F) (φ : RLHom L F), Continuous φ ∧ φ p.1.1 ≠ φ p.1.2 :=
      fun p ↦ hrf p.1.1 p.1.2 p.2
    choose M instCRM instBO instInt instTop instDisc instFin φ hφ_cont hφ_sep using hchoice
    let Q : ι → Type u := fun p ↦ (φ p).range
    let instTopQ : ∀ p, TopologicalSpace (Q p) := fun _ ↦ ⊥
    have hDiscQ : ∀ p, DiscreteTopology (Q p) := fun _ ↦ ⟨rfl⟩
    have hFinQ : ∀ p, Finite (Q p) := fun p ↦ by
      have hFinM : Finite (M p) := instFin p
      exact Finite.of_injective RLHom.range.val fun _ _ h ↦ RLHom.range.ext h
    let ψ : ∀ p, RLHom L (Q p) := fun p ↦ (φ p).rangeRestrict
    have hψ_cont : ∀ p, Continuous (ψ p) := fun p ↦ by
      rw [continuous_discrete_rng]
      rintro ⟨y, x₀, rfl⟩
      have hpre : ψ p ⁻¹' {⟨φ p x₀, x₀, rfl⟩} = φ p ⁻¹' {φ p x₀} := by
        ext z
        exact ⟨fun h ↦ congrArg RLHom.range.val h, fun h ↦ RLHom.range.ext h⟩
      rw [hpre]
      let instTopM : TopologicalSpace (M p) := instTop p
      have hDiscM : DiscreteTopology (M p) := instDisc p
      exact (isOpen_discrete {φ p x₀}).preimage (hφ_cont p)
    let e : RLHom L (∀ p, Q p) := RLHom.pi ψ
    have hinj : Function.Injective e := fun x y hxy ↦ by
      by_contra hne
      have hp := congrArg RLHom.range.val (congrFun hxy ⟨(x, y), hne⟩)
      exact hφ_sep ⟨(x, y), hne⟩ hp
    have hsurj : ∀ p : ι, Function.Surjective ((RLHom.proj Q p).comp e) := fun p ↦ by
      rw [RLHom.proj_comp_pi]
      exact (φ p).rangeRestrict_surjective
    have he_cont : Continuous e := continuous_pi hψ_cont
    exact ⟨ι, Q, inferInstance, inferInstance, inferInstance, fun _ ↦ ⊥, fun _ ↦ ⟨rfl⟩,
      inferInstance, e, ⟨hinj, hsurj⟩, he_cont.isClosedEmbedding hinj⟩
  tfae_have 3 → 2 := by
    rintro ⟨ι, Q, _, _, _, _, _, _, e, ⟨hinj, _⟩, hclosed⟩
    rw [thm_3_11_compact_profinite_iff_clopen_filters L hL]
    classical
    let restrictHom : ∀ J : Finset ι, RLHom L (∀ j : J, Q j.1) := fun J ↦
      RLHom.pi fun j ↦ (RLHom.proj Q j.1).comp e
    let K : Finset ι → RLFilter L := fun J ↦ (restrictHom J).ker
    refine ⟨Set.range K, ⟨⟨K ∅, ∅, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨J₁, rfl⟩ _ ⟨J₂, rfl⟩
      refine ⟨K (J₁ ∪ J₂), ⟨J₁ ∪ J₂, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx' : restrictHom (J₁ ∪ J₂) x = 1 := hx
        change restrictHom J₁ x = 1
        ext j
        exact congrFun hx' ⟨j.1, Finset.subset_union_left j.2⟩
      · have hx' : restrictHom (J₁ ∪ J₂) x = 1 := hx
        change restrictHom J₂ x = 1
        ext j
        exact congrFun hx' ⟨j.1, Finset.subset_union_right j.2⟩
    · rintro _ ⟨J, rfl⟩
      have hcont_J : Continuous (restrictHom J) :=
        continuous_pi fun j ↦ (continuous_apply j.1).comp hclosed.continuous
      have hpre : (K J : Set L) = restrictHom J ⁻¹' {(1 : ∀ j : J, Q j.1)} := rfl
      rw [hpre]
      exact (isClopen_discrete {(1 : ∀ j : J, Q j.1)}).preimage hcont_J
    · intro x y hxy
      have hne : e x ≠ e y := fun h ↦ hxy (hinj h)
      have hex : ∃ i : ι, e x i ≠ e y i := by
        by_contra! hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨K {i}, ⟨{i}, rfl⟩, fun hcos ↦ hi ?_⟩
      have hcon := ((restrictHom {i}).mem_ker_toCon_iff).mp ((K {i}).coset_eq_coset_iff.mp hcos)
      exact congrFun hcon ⟨i, Finset.mem_singleton_self i⟩
  tfae_finish

end CompactProfiniteCharacterizations

end Papers.arxiv_2302_11333
