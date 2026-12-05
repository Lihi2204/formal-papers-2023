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

public import PaperLib.Order.Lattice.ResiduatedSpectrum.Basic
public import PaperLib.Order.Lattice.ResiduatedSpectrum.PrimeSpectrum
public import PaperLib.Topology.Algebra.UniformAlgebra

/-!
# Preliminaries on Residuated Lattices, Uniformities, and Filter-System Topologies

This module formalizes Section 2 (*Preliminaries*, `main.tex:212-335`) of Jiang Yang, Pengfei He,
and Juntao Wang, *On profiniteness and Hausdorffness of topological residuated lattices*
(`arXiv:2302.11333v1`), together with the core topological residuated lattice predicates used
throughout Sections 3–5.

## Main declarations

- `IsPaperFilter`, `IsDeductiveSystem`, `isPaperFilter_iff_isMultiplicativeOneFilter`,
  `isPaperFilter_iff_isDeductiveSystem`: two-condition filter definition, deductive-system
  characterization, and canonical identification with `ResiduatedLattice.RLFilter`.
- `prop_2_2_residuation_properties`: bundled residuation laws `(R_1)`–`(R_7)` for bounded
  commutative integral residuated lattices.
- `filterOfCon`, `conOfFilter`, `QuotientByFilter`, `thm_2_4_filter_congruence_iso`:
  filter-congruence correspondence `[1]_θ` and `θ_F`, quotients `L / F`, and order isomorphism
  `RLFilter L ≃o RLCon L`.
- `def_2_5_uniform_t2_iff`, `prop_2_6_existsUnique_uniformSpace`,
  `thm_2_7_congruence_permutable_topological_algebra`, `rlCon_commute`: uniform-space separation,
  uniform bases, congruence-permutable topological universal algebras, and Maltsev permutability of
  residuated-lattice congruences.
- `IsFilterSystem`, `IsTopologicalRL`, `IsLinearTopology`, `IsLinearTopologicalRL`,
  `IsZeroDimLinearTopologicalRL`, `filterSystemTopology`, `isTopologicalRL_filterSystemTopology`,
  `isZeroDimLinearTopologicalRL_filterSystemTopology`: downward-directed systems of filters and
  their induced zero-dimensional linear topological residuated lattices.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2302.11333v1`):
- `\label{2.1a}` (`main.tex:217-224`): bounded commutative integral residuated lattices via
  `[CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]` and `def_2_1_axioms`.
- `\label{2.5a}` (`main.tex:231-244`): `prop_2_2_residuation_properties`.
- `\label{2.6a}` (`main.tex:246-258`): `IsPaperFilter`, `IsDeductiveSystem`,
  `isPaperFilter_iff_isMultiplicativeOneFilter`, `isPaperFilter_iff_isDeductiveSystem`,
  `filterOfCon`, `conOfFilter`, `QuotientByFilter`.
- `\label{4.1}` (`main.tex:259-260`): `thm_2_4_filter_congruence_iso`.
- `\label{2.5}` (`main.tex:269-282`): `def_2_5_uniform_t2_iff`, `def_2_5_mem_nhds_iff`.
- `\label{2.6}` (`main.tex:284-292`): `prop_2_6_uniform_base_iff`,
  `prop_2_6_existsUnique_uniformSpace`.
- Unlabelled Theorem (`main.tex:308-310`): `thm_2_7_congruence_permutable_topological_algebra`,
  `rlCon_commute`.
- `\label{2.1}` (`main.tex:327-334`): `IsFilterSystem`, `IsTopologicalRL`, `IsLinearTopology`,
  `IsLinearTopologicalRL`, `IsZeroDimLinearTopologicalRL`, `filterSystemTopology`,
  `isOpen_filterSystemTopology_iff`, `isZeroDimLinearTopologicalRL_filterSystemTopology`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11333

open Filter ResiduatedLattice Set Topology
open scoped Uniformity

section ResiduationAndFilters

section BoundedIntegral

variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

/-- Verification of the defining bounded-lattice, commutative-monoid, and Galois-residuation axioms
of a bounded commutative integral residuated lattice (`(L, ⊓, ⊔, *, ⇨, ⊥, 1)` with `1 = ⊤`). -/
theorem def_2_1_axioms :
    ((1 : L) = ⊤) ∧
    (∀ x : L, (⊥ : L) ≤ x ∧ x ≤ 1) ∧
    (∀ x y z : L, (x * y) * z = x * (y * z) ∧ x * y = y * x ∧ x * 1 = x) ∧
    (∀ x y z : L, x * y ≤ z ↔ x ≤ y ⇨ z) := by
  refine ⟨IsIntegralResiduated.one_eq_top, fun x ↦ ⟨bot_le, IsIntegralResiduated.le_one x⟩,
    fun x y z ↦ ⟨mul_assoc x y z, mul_comm x y, mul_one x⟩, fun x y z ↦ ?_⟩
  rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]

end BoundedIntegral

section CommOnly

variable {L : Type*} [CommResiduatedLattice L]

/-- Two-condition filter predicate on a bounded commutative integral residuated lattice: nonempty,
closed under multiplication, and upward-closed. -/
def IsPaperFilter (F : Set L) : Prop :=
  F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F) ∧
    ∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F

lemma isPaperFilter_def (F : Set L) :
    IsPaperFilter F =
      (F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F) ∧
        ∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F) := rfl

@[simp]
lemma isPaperFilter_iff {F : Set L} :
    IsPaperFilter F ↔
      F.Nonempty ∧ (∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F) ∧
        ∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F := Iff.rfl

/-- Deductive system predicate on a residuated lattice: contains `1` and is closed under modus
ponens (`x ∈ F → x ⇨ y ∈ F → y ∈ F`). -/
def IsDeductiveSystem (F : Set L) : Prop :=
  (1 : L) ∈ F ∧ ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F

lemma isDeductiveSystem_def (F : Set L) :
    IsDeductiveSystem F = ((1 : L) ∈ F ∧ ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F) := rfl

@[simp]
lemma isDeductiveSystem_iff {F : Set L} :
    IsDeductiveSystem F ↔ (1 : L) ∈ F ∧ ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F := Iff.rfl

/-- The filter `[1]_θ = {x ∈ L | (1, x) ∈ θ}` determined by a congruence `θ : RLCon L`. -/
def filterOfCon (θ : RLCon L) : RLFilter L :=
  (upOneOfRLCon θ).toRLFilter

lemma filterOfCon_def (θ : RLCon L) : filterOfCon θ = (upOneOfRLCon θ).toRLFilter := rfl

/-- The congruence `θ_F = {(x, y) | (x ⇨ y) * (y ⇨ x) ∈ F}` determined by a filter `F`. -/
def conOfFilter (F : RLFilter L) : RLCon L :=
  F.toCon

lemma conOfFilter_def (F : RLFilter L) : conOfFilter F = F.toCon := rfl

/-- Membership in `conOfFilter F` is equivalent to `(x ⇨ y) * (y ⇨ x) ∈ F`. -/
@[simp]
theorem mem_conOfFilter_iff [IsIntegralResiduated L] {F : RLFilter L} {x y : L} :
    (x, y) ∈ conOfFilter F ↔ (x ⇨ y) * (y ⇨ x) ∈ F := by
  rw [conOfFilter_def, RLFilter.mem_toCon_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ F.mul_mem h₁ h₂,
    fun h ↦ ⟨F.mem_of_le h (CommResiduatedLattice.mul_le_left _ _),
      F.mem_of_le h (CommResiduatedLattice.mul_le_right _ _)⟩⟩

/-- Quotient residuated lattice `L / F` modulo the congruence `θ_F` determined by `F`. -/
abbrev QuotientByFilter (F : RLFilter L) : Type _ :=
  QuotientRL F.toCon

variable (L) in
/-- Lattice and order isomorphism `RLFilter L ≃o RLCon L` between filters and congruences of any
bounded commutative integral residuated lattice `L`. -/
def thm_2_4_filter_congruence_iso : RLFilter L ≃o RLCon L :=
  RLFilter.rlFilterOrderIsoRLCon

@[simp]
lemma thm_2_4_filter_congruence_iso_apply (F : RLFilter L) :
    thm_2_4_filter_congruence_iso L F = conOfFilter F := rfl

@[simp]
lemma thm_2_4_filter_congruence_iso_symm_apply (θ : RLCon L) :
    (thm_2_4_filter_congruence_iso L).symm θ = filterOfCon θ := rfl

end CommOnly

section IntegralProps

variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]

/-- Basic residuation properties `(R_1)`–`(R_7)` in any bounded commutative integral residuated
lattice. -/
theorem prop_2_2_residuation_properties (x y z : L) (m n : ℕ) :
    ((1 : L) ⇨ x = x ∧ x ⇨ 1 = 1) ∧
    (x ≤ y ↔ x ⇨ y = 1) ∧
    (x ≤ y → y ⇨ z ≤ x ⇨ z ∧ z ⇨ x ≤ z ⇨ y ∧ x * z ≤ y * z) ∧
    (x * (x ⇨ y) ≤ y) ∧
    (x * y ≤ x ⊓ y ∧ x ≤ y ⇨ x) ∧
    (x ⇨ (y ⇨ z) = (x * y) ⇨ z ∧ (x * y) ⇨ z = y ⇨ (x ⇨ z)) ∧
    ((x ⊔ y) * (x ⊔ z) ≤ x ⊔ (y * z) ∧ (x ⊔ y) ^ (m * n) ≤ x ^ m ⊔ y ^ n) := by
  refine ⟨⟨CommResiduatedLattice.one_himp x, CommResiduatedLattice.himp_one x⟩,
    CommResiduatedLattice.le_iff_himp_eq_one,
    fun hxy ↦ ⟨by simpa [CommResiduatedLattice.ldiv_eq_himp] using ldiv_anti_left hxy z,
      by simpa [CommResiduatedLattice.ldiv_eq_himp] using ldiv_mono_right z hxy,
      CommResiduatedLattice.mul_le_mul hxy le_rfl⟩,
    CommResiduatedLattice.mul_himp_le x y,
    ⟨CommResiduatedLattice.mul_le_inf x y, CommResiduatedLattice.le_himp_self y x⟩,
    ⟨(CommResiduatedLattice.mul_himp_eq_himp_himp x y z).symm,
      (CommResiduatedLattice.mul_himp_eq_himp_himp x y z).trans
        (CommResiduatedLattice.himp_himp_comm x y z)⟩,
    ⟨?_, CommResiduatedLattice.pow_mul_le_sup_pow x y m n⟩⟩
  simpa [sup_comm] using CommResiduatedLattice.sup_mul_sup_le y z x

/-- Equivalence between the two-condition filter predicate `IsPaperFilter` and the canonical
`ResiduatedLattice.IsMultiplicativeOneFilter` predicate defining `RLFilter L`. -/
theorem isPaperFilter_iff_isMultiplicativeOneFilter {F : Set L} :
    IsPaperFilter F ↔ IsMultiplicativeOneFilter F := by
  refine ⟨fun ⟨⟨a, ha⟩, hmul, hup⟩ ↦ ?_, fun ⟨h1, hup, _, hmul⟩ ↦ ⟨⟨1, h1⟩, hmul, hup⟩⟩
  have h1 : (1 : L) ∈ F := hup ha (IsIntegralResiduated.le_one a)
  exact ⟨h1, hup, fun x y hx hy ↦ hup (hmul hx hy) (CommResiduatedLattice.mul_le_inf x y), hmul⟩

/-- Equivalence between filters and deductive systems in a bounded commutative integral residuated
lattice. -/
theorem isPaperFilter_iff_isDeductiveSystem {F : Set L} :
    IsPaperFilter F ↔ IsDeductiveSystem F :=
  isPaperFilter_iff_isMultiplicativeOneFilter.trans
    RLFilter.isMultiplicativeOneFilter_iff_deductive

/-- Membership in `filterOfCon θ` is equivalent to `(1, x) ∈ θ`. -/
@[simp]
theorem mem_filterOfCon_iff {θ : RLCon L} {x : L} :
    x ∈ filterOfCon θ ↔ ((1 : L), x) ∈ θ := by
  change x ∈ upOneOfRLCon θ ↔ ((1 : L), x) ∈ θ
  rw [mem_upOneOfRLCon_iff]
  exact ⟨fun h ↦ θ.isLatticeCongruence.symm
      (θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mpr
        ⟨θ.isLatticeCongruence.leModCon_of_le (IsIntegralResiduated.le_one x), h⟩),
    fun h ↦ (θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mp
      (θ.isLatticeCongruence.symm h)).2⟩

end IntegralProps

end ResiduationAndFilters

section UniformitiesAndCongruencePermutability

/-- Characterization of neighborhoods in a uniform space via entourages: `N ∈ 𝓝 x` iff there exists
an entourage `V ∈ 𝓤 X` with `{y | (y, x) ∈ V} = N` (matching the upward-closed entourage
characterization in `main.tex:280-281`). -/
theorem def_2_5_mem_nhds_iff {X : Type*} [UniformSpace X] {x : X} {N : Set X} :
    N ∈ 𝓝 x ↔ ∃ V ∈ 𝓤 X, {y : X | (y, x) ∈ V} = N := by
  rw [mem_nhds_uniformity_iff_right]
  refine ⟨fun hN ↦ ⟨{p : X × X | p.2 = x → p.1 ∈ N}, ?_, ?_⟩, fun ⟨V, hV, hVN⟩ ↦ ?_⟩
  · exact Filter.mem_of_superset (Filter.mem_map.mp (symm_le_uniformity hN))
      fun ⟨y, z⟩ hyz hzx ↦ hyz hzx
  · ext y; simp
  · rw [← hVN]
    exact Filter.mem_of_superset (Filter.mem_map.mp (symm_le_uniformity hV))
      fun ⟨y, z⟩ hyz hyx ↦ by subst hyx; exact hyz

/-- A uniform space is Hausdorff if and only if the intersection of all its entourages equals the
diagonal `Set.diagonal X`. -/
theorem def_2_5_uniform_t2_iff (X : Type*) [UniformSpace X] :
    T2Space X ↔ (⋂ U ∈ 𝓤 X, U) = Set.diagonal X := by
  rw [R1Space.t2Space_iff_t0Space, t0Space_iff_ker_uniformity, Filter.ker_def]

/-- Characterization of a family `B : Set (Set (X × X))` as a base of entourages for a uniform
structure on `X`. -/
theorem prop_2_6_uniform_base_iff {X : Type*} (B : Set (Set (X × X))) :
    IsUniformBase B ↔
      B.Nonempty ∧
      (∀ V ∈ B, Set.diagonal X ⊆ V) ∧
      (∀ V ∈ B, ∀ W ∈ B, ∃ U ∈ B, U ⊆ V ∩ W) ∧
      (∀ V ∈ B, ∃ W ∈ B, Prod.swap ⁻¹' W ⊆ V) ∧
      (∀ V ∈ B, ∃ W ∈ B, SetRel.comp W W ⊆ V) :=
  isUniformBase_iff B

/-- Existence and uniqueness of the uniform structure generated by a uniform base `B`. -/
theorem prop_2_6_existsUnique_uniformSpace {X : Type*} {B : Set (Set (X × X))}
    (hB : IsUniformBase B) :
    ∃! u : UniformSpace X, 𝓤[u] = Filter.generate B :=
  hB.existsUnique_uniformSpace

/-- Universal-algebra congruence-system topology theorem: on an algebra `A` equipped with finitary
operations `(op α)_{α ∈ I}` of arity `arity α`, any downward-directed nonempty family `𝒞` of
pairwise-permuting congruences makes `(A, congruenceSystemTopology h𝒞)` a topological universal
algebra (every `op α` is continuous from the product topology) and realizes the supremum of the
discrete-quotient topologies `{θ.quotientTopology | θ ∈ 𝒞}`. -/
theorem thm_2_7_congruence_permutable_topological_algebra {A I : Type*} (arity : I → ℕ)
    (op : ∀ α : I, (Fin (arity α) → A) → A) {𝒞 : Set (Setoid A)}
    (h𝒞 : IsCommutingCongruences 𝒞)
    (hcompat : ∀ (α : I) (θ : Setoid A), θ ∈ 𝒞 →
      ∀ ⦃x y : Fin (arity α) → A⦄, (∀ k, θ (x k) (y k)) → θ (op α x) (op α y)) :
    (congruenceSystemTopology h𝒞 = ⨅ θ : 𝒞, θ.1.quotientTopology) ∧
    ∀ α : I, @Continuous (Fin (arity α) → A) A
      (@Pi.topologicalSpace (Fin (arity α)) (fun _ ↦ A) (fun _ ↦ congruenceSystemTopology h𝒞))
      (congruenceSystemTopology h𝒞) (op α) :=
  ⟨congruenceSystemTopology_eq_iInf h𝒞,
    fun α ↦ continuous_fin_of_congruenceSystem h𝒞 (hcompat α)⟩

/-- Maltsev term `((x ⇨ y) ⇨ z) ⊓ ((z ⇨ y) ⇨ x)` proving that every integral commutative
residuated lattice is congruence permutable (`θ₁ ∘ θ₂ = θ₂ ∘ θ₁` for all `θ₁, θ₂ : RLCon L`). -/
theorem rlCon_commute {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
    (θ₁ θ₂ : RLCon L) :
    Setoid.Commute θ₁.isLatticeCongruence.toSetoid θ₂.isLatticeCongruence.toSetoid := by
  have hle_himp : ∀ a b : L, a ≤ (a ⇨ b) ⇨ b := CommResiduatedLattice.le_himp_himp
  have hp_left : ∀ x z : L, ((x ⇨ x) ⇨ z) ⊓ ((z ⇨ x) ⇨ x) = z := fun x z ↦ by
    rw [CommResiduatedLattice.himp_self, CommResiduatedLattice.one_himp]
    exact inf_eq_left.mpr (hle_himp z x)
  have hp_right : ∀ x z : L, ((x ⇨ z) ⇨ z) ⊓ ((z ⇨ z) ⇨ x) = x := fun x z ↦ by
    rw [CommResiduatedLattice.himp_self, CommResiduatedLattice.one_himp]
    exact inf_eq_right.mpr (hle_himp x z)
  have hstep : ∀ {φ ψ : RLCon L} {x y z : L}, (x, y) ∈ φ → (y, z) ∈ ψ →
      ∃ w : L, (x, w) ∈ ψ ∧ (w, z) ∈ φ := fun {φ ψ x y z} hxy hyz ↦ by
    let w : L := ((x ⇨ y) ⇨ z) ⊓ ((z ⇨ y) ⇨ x)
    have h_imp : ∀ {ρ : RLCon L} {a₁ a₂ b₁ b₂ : L}, (a₁, a₂) ∈ ρ → (b₁, b₂) ∈ ρ →
        (a₁ ⇨ b₁, a₂ ⇨ b₂) ∈ ρ := fun {ρ} _ _ _ _ h₁ h₂ ↦ by
      rw [← CommResiduatedLattice.ldiv_eq_himp, ← CommResiduatedLattice.ldiv_eq_himp]
      exact ρ.isRLCongruence.2.2.1 h₁ h₂
    have hwz : (w, z) ∈ φ := by
      have h1 : (w, ((y ⇨ y) ⇨ z) ⊓ ((z ⇨ y) ⇨ y)) ∈ φ :=
        φ.isLatticeCongruence.inf_compat
          (h_imp (h_imp hxy (φ.isLatticeCongruence.refl y)) (φ.isLatticeCongruence.refl z))
          (h_imp (h_imp (φ.isLatticeCongruence.refl z) (φ.isLatticeCongruence.refl y)) hxy)
      rwa [hp_left y z] at h1
    have hxw : (x, w) ∈ ψ := by
      have h2 : (((x ⇨ z) ⇨ z) ⊓ ((z ⇨ z) ⇨ x), w) ∈ ψ :=
        ψ.isLatticeCongruence.inf_compat
          (h_imp (h_imp (ψ.isLatticeCongruence.refl x) (ψ.isLatticeCongruence.symm hyz))
            (ψ.isLatticeCongruence.refl z))
          (h_imp (h_imp (ψ.isLatticeCongruence.refl z) (ψ.isLatticeCongruence.symm hyz))
            (ψ.isLatticeCongruence.refl x))
      rwa [hp_right x z] at h2
    exact ⟨w, hxw, hwz⟩
  rw [Setoid.commute_iff]
  intro x z
  exact ⟨fun ⟨y, hxy, hyz⟩ ↦ hstep hxy hyz, fun ⟨y, hxy, hyz⟩ ↦ hstep hxy hyz⟩

end UniformitiesAndCongruencePermutability

section TopologicalResiduatedLattices

/-- A family `ℱ : Set (RLFilter L)` is a *system of filters* of `L` if `ℱ` is
nonempty and downward directed under filter inclusion (`∀ F ∈ ℱ, ∀ G ∈ ℱ, ∃ H ∈ ℱ, H ≤ F ∧ H ≤ G`).
-/
def IsFilterSystem {L : Type*} [CommResiduatedLattice L] (ℱ : Set (RLFilter L)) : Prop :=
  ℱ.Nonempty ∧ DirectedOn (· ≥ ·) ℱ

lemma isFilterSystem_def {L : Type*} [CommResiduatedLattice L] (ℱ : Set (RLFilter L)) :
    IsFilterSystem ℱ = (ℱ.Nonempty ∧ DirectedOn (· ≥ ·) ℱ) := rfl

@[simp]
lemma isFilterSystem_iff {L : Type*} [CommResiduatedLattice L] {ℱ : Set (RLFilter L)} :
    IsFilterSystem ℱ ↔ ℱ.Nonempty ∧ DirectedOn (· ≥ ·) ℱ := Iff.rfl

/-- A singleton `{F}` always forms a system of filters. -/
theorem isFilterSystem_singleton {L : Type*} [CommResiduatedLattice L] (F : RLFilter L) :
    IsFilterSystem ({F} : Set (RLFilter L)) :=
  ⟨⟨F, rfl⟩, fun _ ha _ hb ↦ ⟨F, rfl, le_of_eq (Set.mem_singleton_iff.mp ha).symm,
    le_of_eq (Set.mem_singleton_iff.mp hb).symm⟩⟩

/-- Predicate asserting that `(L, τ)` is a *topological residuated lattice*: all four binary
operations `⊔`, `⊓`, `*`, and `⇨` are jointly continuous from `L × L` to `L` (nullary constants
`⊥` and `1` are automatically continuous). -/
structure IsTopologicalRL (L : Type*) [CommResiduatedLattice L] [TopologicalSpace L] : Prop where
  /-- Joint continuity of lattice join `⊔`. -/
  continuous_sup : Continuous (fun p : L × L ↦ p.1 ⊔ p.2)
  /-- Joint continuity of lattice meet `⊓`. -/
  continuous_inf : Continuous (fun p : L × L ↦ p.1 ⊓ p.2)
  /-- Joint continuity of monoidal multiplication `*`. -/
  continuous_mul : Continuous (fun p : L × L ↦ p.1 * p.2)
  /-- Joint continuity of residuated implication `⇨`. -/
  continuous_himp : Continuous (fun p : L × L ↦ p.1 ⇨ p.2)

namespace IsTopologicalRL

section CosetOpenClosed

private lemma coset_eq_inter_preimage {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (F : RLFilter L) (a : L) :
    F.coset a = ((fun x : L ↦ a ⇨ x) ⁻¹' (F : Set L)) ∩
      ((fun x : L ↦ x ⇨ a) ⁻¹' (F : Set L)) := by
  ext x
  rw [RLFilter.mem_coset_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage]
  exact ⟨fun h ↦ ⟨F.mem_of_le h (CommResiduatedLattice.mul_le_left _ _),
      F.mem_of_le h (CommResiduatedLattice.mul_le_right _ _)⟩,
    fun ⟨h₁, h₂⟩ ↦ F.mul_mem h₁ h₂⟩

variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L] [TopologicalSpace L]

/-- In a topological residuated lattice, a filter `F` is open iff every coset `a / F` is open. -/
theorem isOpen_filter_iff_forall_coset (hL : IsTopologicalRL L) (F : RLFilter L) :
    IsOpen (F : Set L) ↔ ∀ a : L, IsOpen (F.coset a) := by
  refine ⟨fun hF a ↦ ?_, fun hall ↦ by simpa [F.one_coset] using hall 1⟩
  rw [coset_eq_inter_preimage]
  have hc₁ : Continuous (fun x : L ↦ a ⇨ x) :=
    hL.continuous_himp.comp (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous (fun x : L ↦ x ⇨ a) :=
    hL.continuous_himp.comp (continuous_id.prodMk continuous_const)
  exact (hF.preimage hc₁).inter (hF.preimage hc₂)

/-- In a topological residuated lattice, a filter `F` is closed iff every coset `a / F` is closed.
-/
theorem isClosed_filter_iff_forall_coset (hL : IsTopologicalRL L) (F : RLFilter L) :
    IsClosed (F : Set L) ↔ ∀ a : L, IsClosed (F.coset a) := by
  refine ⟨fun hF a ↦ ?_, fun hall ↦ by simpa [F.one_coset] using hall 1⟩
  rw [coset_eq_inter_preimage]
  have hc₁ : Continuous (fun x : L ↦ a ⇨ x) :=
    hL.continuous_himp.comp (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous (fun x : L ↦ x ⇨ a) :=
    hL.continuous_himp.comp (continuous_id.prodMk continuous_const)
  exact (hF.preimage hc₁).inter (hF.preimage hc₂)

/-- Every open filter in a topological residuated lattice is automatically clopen (its complement is
the union of its remaining open cosets). -/
theorem isClopen_of_isOpen_filter (hL : IsTopologicalRL L) {F : RLFilter L}
    (hF : IsOpen (F : Set L)) : IsClopen (F : Set L) := by
  refine ⟨?_, hF⟩
  rw [← isOpen_compl_iff]
  have hcompl : (F : Set L)ᶜ = ⋃ x ∈ (F : Set L)ᶜ, F.coset x := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    refine ⟨fun hy ↦ ⟨y, hy, F.self_mem_coset y⟩, fun ⟨x, hx, hyx⟩ hyF ↦ hx ?_⟩
    have heq : F.coset x = F.coset 1 :=
      (F.coset_disjoint_or_eq x 1).resolve_left
        (Set.not_disjoint_iff.mpr ⟨y, hyx, by rwa [F.one_coset]⟩)
    have hx1 : x ∈ F.coset 1 := heq ▸ F.self_mem_coset x
    rwa [F.one_coset] at hx1
  rw [hcompl]
  exact isOpen_biUnion fun x _ ↦ (hL.isOpen_filter_iff_forall_coset F).mp hF x

/-- In a topological residuated lattice, a filter `F` is clopen iff every coset `a / F` is clopen.
-/
theorem isClopen_filter_iff_forall_coset (hL : IsTopologicalRL L) (F : RLFilter L) :
    IsClopen (F : Set L) ↔ ∀ a : L, IsClopen (F.coset a) :=
  ⟨fun ⟨hc, ho⟩ a ↦ ⟨(hL.isClosed_filter_iff_forall_coset F).mp hc a,
      (hL.isOpen_filter_iff_forall_coset F).mp ho a⟩,
   fun hall ↦ by simpa [F.one_coset] using hall 1⟩

/-- In a topological residuated lattice, a congruence `θ` is clopen in `L × L` iff its associated
filter `filterOfCon θ` is clopen in `L`. -/
theorem isClopen_con_iff_isClopen_filter (hL : IsTopologicalRL L) (θ : RLCon L) :
    IsClopen (θ : Set (L × L)) ↔ IsClopen (filterOfCon θ : Set L) := by
  have heq : (θ : Set (L × L)) =
      (fun p : L × L ↦ (p.1 ⇨ p.2) * (p.2 ⇨ p.1)) ⁻¹' (filterOfCon θ : Set L) := by
    ext ⟨x, y⟩
    have hθ : θ = conOfFilter (filterOfCon θ) :=
      (thm_2_4_filter_congruence_iso L).apply_symm_apply θ |>.symm
    conv_lhs => rw [hθ]
    exact mem_conOfFilter_iff
  have hcont_bi : Continuous (fun p : L × L ↦ (p.1 ⇨ p.2) * (p.2 ⇨ p.1)) :=
    hL.continuous_mul.comp <| hL.continuous_himp.prodMk <|
      hL.continuous_himp.comp continuous_swap
  have hcont_in : Continuous (fun x : L ↦ ((1 : L), x)) :=
    continuous_const.prodMk continuous_id
  have hpre_in : (fun x : L ↦ ((1 : L), x)) ⁻¹' (θ : Set (L × L)) = (filterOfCon θ : Set L) := by
    ext x; exact mem_filterOfCon_iff.symm
  exact ⟨fun hθ ↦ hpre_in ▸ hθ.preimage hcont_in, fun hF ↦ heq ▸ hF.preimage hcont_bi⟩

end CosetOpenClosed

end IsTopologicalRL

/-- A topology on `L` is a *linear topology* (`main.tex:331`) if it admits a topological basis `β`
such that every basic open set `B ∈ β` containing `1` is a multiplicative `1`-filter of `L`. -/
def IsLinearTopology (L : Type*) [CommResiduatedLattice L] [TopologicalSpace L] : Prop :=
  ∃ β : Set (Set L), TopologicalSpace.IsTopologicalBasis β ∧
    ∀ B ∈ β, (1 : L) ∈ B → IsMultiplicativeOneFilter B

lemma isLinearTopology_def (L : Type*) [CommResiduatedLattice L] [TopologicalSpace L] :
    IsLinearTopology L =
      (∃ β : Set (Set L), TopologicalSpace.IsTopologicalBasis β ∧
        ∀ B ∈ β, (1 : L) ∈ B → IsMultiplicativeOneFilter B) := rfl

@[simp]
lemma isLinearTopology_iff {L : Type*} [CommResiduatedLattice L] [TopologicalSpace L] :
    IsLinearTopology L ↔
      ∃ β : Set (Set L), TopologicalSpace.IsTopologicalBasis β ∧
        ∀ B ∈ β, (1 : L) ∈ B → IsMultiplicativeOneFilter B := Iff.rfl

/-- `(L, τ)` is a *linear topological residuated lattice* if it is a topological residuated lattice
whose topology is linear. -/
def IsLinearTopologicalRL (L : Type*) [CommResiduatedLattice L] [TopologicalSpace L] : Prop :=
  IsTopologicalRL L ∧ IsLinearTopology L

lemma isLinearTopologicalRL_def (L : Type*) [CommResiduatedLattice L] [TopologicalSpace L] :
    IsLinearTopologicalRL L = (IsTopologicalRL L ∧ IsLinearTopology L) := rfl

@[simp]
lemma isLinearTopologicalRL_iff {L : Type*} [CommResiduatedLattice L] [TopologicalSpace L] :
    IsLinearTopologicalRL L ↔ IsTopologicalRL L ∧ IsLinearTopology L := Iff.rfl

/-- `(L, τ)` is a *zero-dimensional linear topological residuated lattice* if it is a linear
topological residuated lattice whose underlying space is zero-dimensional. -/
def IsZeroDimLinearTopologicalRL (L : Type*) [CommResiduatedLattice L]
    [TopologicalSpace L] : Prop :=
  IsLinearTopologicalRL L ∧ ZeroDimensionalSpace L

lemma isZeroDimLinearTopologicalRL_def (L : Type*) [CommResiduatedLattice L]
    [TopologicalSpace L] :
    IsZeroDimLinearTopologicalRL L = (IsLinearTopologicalRL L ∧ ZeroDimensionalSpace L) := rfl

@[simp]
lemma isZeroDimLinearTopologicalRL_iff {L : Type*} [CommResiduatedLattice L]
    [TopologicalSpace L] :
    IsZeroDimLinearTopologicalRL L ↔ IsLinearTopologicalRL L ∧ ZeroDimensionalSpace L := Iff.rfl

section FilterSystemInduced

/-- Family of equivalence relations `{θ_F | F ∈ ℱ}` associated to a filter family `ℱ`. -/
def filterSystemSetoidFamily {L : Type*} [CommResiduatedLattice L]
    (ℱ : Set (RLFilter L)) : Set (Setoid L) :=
  (fun F : RLFilter L ↦ F.toCon.isLatticeCongruence.toSetoid) '' ℱ

lemma filterSystemSetoidFamily_def {L : Type*} [CommResiduatedLattice L]
    (ℱ : Set (RLFilter L)) :
    filterSystemSetoidFamily ℱ =
      (fun F : RLFilter L ↦ F.toCon.isLatticeCongruence.toSetoid) '' ℱ := rfl

@[simp]
lemma mem_filterSystemSetoidFamily_iff {L : Type*} [CommResiduatedLattice L]
    {ℱ : Set (RLFilter L)} {s : Setoid L} :
    s ∈ filterSystemSetoidFamily ℱ ↔
      ∃ F ∈ ℱ, F.toCon.isLatticeCongruence.toSetoid = s := Iff.rfl

variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
  {ℱ : Set (RLFilter L)}

/-- Every system of filters `ℱ` induces a commuting congruence family on `L`. -/
theorem isCommutingCongruences_filterSystem (hℱ : IsFilterSystem ℱ) :
    IsCommutingCongruences (filterSystemSetoidFamily ℱ) where
  nonempty := hℱ.1.image _
  directed := by
    rintro _ ⟨F₁, h₁, rfl⟩ _ ⟨F₂, h₂, rfl⟩
    obtain ⟨F₃, h₃, hle₁, hle₂⟩ := hℱ.2 F₁ h₁ F₂ h₂
    refine ⟨F₃.toCon.isLatticeCongruence.toSetoid, ⟨F₃, h₃, rfl⟩, fun x y hxy ↦ ⟨?_, ?_⟩⟩
    · exact RLFilter.rlFilterOrderIsoRLCon.monotone hle₁ hxy
    · exact RLFilter.rlFilterOrderIsoRLCon.monotone hle₂ hxy
  comm := by
    rintro _ ⟨F₁, _, rfl⟩ _ ⟨F₂, _, rfl⟩
    exact rlCon_commute F₁.toCon F₂.toCon

/-- The linear topology `𝒯_ℱ` induced by a system of filters `ℱ` (`main.tex:333`). -/
@[instance_reducible]
def filterSystemTopology (hℱ : IsFilterSystem ℱ) : TopologicalSpace L :=
  congruenceSystemTopology (isCommutingCongruences_filterSystem hℱ)

lemma filterSystemTopology_def (hℱ : IsFilterSystem ℱ) :
    filterSystemTopology hℱ =
      congruenceSystemTopology (isCommutingCongruences_filterSystem hℱ) := rfl

private lemma setoid_class_eq_coset (F : RLFilter L) (x : L) :
    {y : L | F.toCon.isLatticeCongruence.toSetoid x y} = F.coset x := by
  ext y
  change (x, y) ∈ F.toCon ↔ y ∈ F.coset x
  rw [RLFilter.mem_coset_iff_mem_cTheta, RLFilter.toCon_def]

/-- Open-set characterization of `filterSystemTopology hℱ` matching `main.tex:333`:
`U` is open in `𝒯_ℱ` iff `∀ x ∈ U, ∃ F ∈ ℱ, x / F ⊆ U`. -/
@[simp]
theorem isOpen_filterSystemTopology_iff (hℱ : IsFilterSystem ℱ) {U : Set L} :
    IsOpen[filterSystemTopology hℱ] U ↔ ∀ x ∈ U, ∃ F ∈ ℱ, F.coset x ⊆ U := by
  rw [filterSystemTopology_def,
    isOpen_congruenceSystemTopology_iff (isCommutingCongruences_filterSystem hℱ)]
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, hsub⟩
    exact ⟨F, hF, by rwa [← setoid_class_eq_coset]⟩
  · rintro ⟨F, hF, hsub⟩
    exact ⟨F.toCon.isLatticeCongruence.toSetoid, ⟨F, hF, rfl⟩, by rwa [setoid_class_eq_coset]⟩

/-- Neighborhood characterization in `filterSystemTopology hℱ`: `N ∈ 𝓝 x` iff `x / F ⊆ N` for some
`F ∈ ℱ`. -/
theorem mem_nhds_filterSystemTopology_iff (hℱ : IsFilterSystem ℱ) {x : L} {N : Set L} :
    N ∈ @nhds L (filterSystemTopology hℱ) x ↔ ∃ F ∈ ℱ, F.coset x ⊆ N := by
  rw [filterSystemTopology_def,
    mem_nhds_congruenceSystemTopology_iff (isCommutingCongruences_filterSystem hℱ)]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, hsub⟩
    exact ⟨F, hF, by rwa [← setoid_class_eq_coset]⟩
  · rintro ⟨F, hF, hsub⟩
    exact ⟨F.toCon.isLatticeCongruence.toSetoid, ⟨F, hF, rfl⟩, by rwa [setoid_class_eq_coset]⟩

/-- Every coset `x / F` (`F ∈ ℱ`) is clopen in `filterSystemTopology hℱ`. -/
theorem isClopen_coset_filterSystemTopology (hℱ : IsFilterSystem ℱ) {F : RLFilter L}
    (hF : F ∈ ℱ) (x : L) :
    @IsClopen L (filterSystemTopology hℱ) (F.coset x) := by
  rw [filterSystemTopology_def, ← setoid_class_eq_coset F x]
  exact isClopen_class_congruenceSystemTopology (isCommutingCongruences_filterSystem hℱ)
    ⟨F, hF, rfl⟩ x

/-- Every system of filters induces a topological residuated lattice. -/
theorem isTopologicalRL_filterSystemTopology (hℱ : IsFilterSystem ℱ) :
    @IsTopologicalRL L _ (filterSystemTopology hℱ) := by
  let _ : TopologicalSpace L := filterSystemTopology hℱ
  let hc := isCommutingCongruences_filterSystem hℱ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine continuous₂_of_congruenceSystem hc ?_
    rintro _ ⟨F, _, rfl⟩ x₁ x₂ y₁ y₂ hx hy
    exact F.toCon.isLatticeCongruence.sup_compat hx hy
  · refine continuous₂_of_congruenceSystem hc ?_
    rintro _ ⟨F, _, rfl⟩ x₁ x₂ y₁ y₂ hx hy
    exact F.toCon.isLatticeCongruence.inf_compat hx hy
  · refine continuous₂_of_congruenceSystem hc ?_
    rintro _ ⟨F, _, rfl⟩ x₁ x₂ y₁ y₂ hx hy
    exact F.toCon.isRLCongruence.2.1 hx hy
  · refine continuous₂_of_congruenceSystem hc ?_
    rintro _ ⟨F, _, rfl⟩ x₁ x₂ y₁ y₂ hx hy
    change (x₁ ⇨ y₁, x₂ ⇨ y₂) ∈ F.toCon
    rw [← CommResiduatedLattice.ldiv_eq_himp, ← CommResiduatedLattice.ldiv_eq_himp]
    exact F.toCon.isRLCongruence.2.2.1 hx hy

/-- Every system of filters induces a linear topology with coset basis `{x / F | F ∈ ℱ, x ∈ L}`. -/
theorem isLinearTopology_filterSystemTopology (hℱ : IsFilterSystem ℱ) :
    @IsLinearTopology L _ (filterSystemTopology hℱ) := by
  let _ : TopologicalSpace L := filterSystemTopology hℱ
  let β : Set (Set L) := {B : Set L | ∃ F ∈ ℱ, ∃ x : L, B = F.coset x}
  refine ⟨β, ?_, ?_⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨F, hF, x, rfl⟩
      exact (isClopen_coset_filterSystemTopology hℱ hF x).2
    · intro x U hxU hU
      obtain ⟨F, hF, hsub⟩ := (isOpen_filterSystemTopology_iff hℱ).mp hU x hxU
      exact ⟨F.coset x, ⟨F, hF, x, rfl⟩, F.self_mem_coset x, hsub⟩
  · rintro _ ⟨F, _, x, rfl⟩ h1
    have heq : F.coset x = F.coset 1 :=
      (F.coset_disjoint_or_eq x 1).resolve_left
        (Set.not_disjoint_iff.mpr ⟨1, h1, F.self_mem_coset 1⟩)
    rw [heq, F.one_coset]
    exact F.2

/-- Every system of filters induces a zero-dimensional linear topological residuated lattice. -/
theorem isZeroDimLinearTopologicalRL_filterSystemTopology (hℱ : IsFilterSystem ℱ) :
    @IsZeroDimLinearTopologicalRL L _ (filterSystemTopology hℱ) :=
  ⟨⟨isTopologicalRL_filterSystemTopology hℱ, isLinearTopology_filterSystemTopology hℱ⟩,
    zeroDimensionalSpace_congruenceSystemTopology (isCommutingCongruences_filterSystem hℱ)⟩

end FilterSystemInduced

end TopologicalResiduatedLattices

end Papers.arxiv_2302_11333
