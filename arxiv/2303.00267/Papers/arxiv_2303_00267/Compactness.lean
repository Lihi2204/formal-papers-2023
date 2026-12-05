module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2303_00267.Locus

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Quasi-Compactness, `T₁` Separation, and Noetherian-to-Artinian Transfer

This module establishes quasi-compactness, `T₁` separation, and the Noetherian-to-Artinian
criterion for subsemimodule spaces `SubsemimoduleSpace D`:

1. **Maximal-containment criterion and quasi-compactness**:
   - `maximalSubmodules_subset_of_vLocus_eq_empty`,
     `vLocus_eq_empty_of_maximalSubmodules_subset_of_finite`, and
     `vLocus_eq_empty_iff_maximalSubmodules_subset_of_finite`: equivalence between the empty-locus
     property `(∀ N, vLocus D N = ∅ → N = ⊤)` and containment `maximalSubmodules R M ⊆ D` for
     finitely generated semimodules when `⊤ ∉ D`.
   - `compactSpace_of_vLocus_eq_empty`, `compactSpace_of_maximalSubmodules_subset`, and concrete
     specializations (`compactSpace_properSubmodules`, `compactSpace_maximalSubmodules`,
     `compactSpace_irreducibleSubmodules`, `compactSpace_completelyIrreducibleSubmodules`,
     `compactSpace_primeSubmodules`, `compactSpace_primarySubmodules`,
     `compactSpace_weaklyPrimeSubmodules`, `compactSpace_primalSubmodules`,
     `compactSpace_semiprimeSubmodules`, `compactSpace_subtractiveSubmodules`).
2. **`T₁` separation and Noetherian-to-Artinian transfer**:
   - `t1Space_iff_isAntichain`, `t1Space_of_subset_maximalSubmodules`,
     `t1Space_iff_subset_maximalSubmodules_of_forall_exists_le`, and `t1Space_maximalSubmodules`.
   - `isArtinian_of_isNoetherian_of_t1Space`, `isArtinian_of_isNoetherian_of_discreteTopology`,
     and `isArtinian_of_isNoetherian_of_discreteTopology_prime` over commutative rings via
     Krull-dimension-zero reduction and Hopkins–Levitzki, together with the concrete witness
     `nonempty_nontrivial_t1Space_primeSubmodules_isArtinian` on `ZMod 6`.

## Source correspondence

- `sass.tex` (arXiv:2303.00267v1):
  - Lemma `\label{ncc}` and finite converse: `maximalSubmodules_subset_of_vLocus_eq_empty`,
    `vLocus_eq_empty_of_maximalSubmodules_subset_of_finite`,
    `vLocus_eq_empty_iff_maximalSubmodules_subset_of_finite`.
  - Theorem `\label{comp}` (repaired via the empty-locus / maximal-containment hypothesis):
    `compactSpace_of_vLocus_eq_empty`, `compactSpace_of_maximalSubmodules_subset`, and
    specializations to distinguished classes containing all maximal subsemimodules.
  - Theorem `\label{t1}` (repaired via antichain characterization): `t1Space_iff_isAntichain`,
    `t1Space_of_subset_maximalSubmodules`,
    `t1Space_iff_subset_maximalSubmodules_of_forall_exists_le`, `t1Space_maximalSubmodules`.
  - Corollary 3.9 (repaired over commutative rings containing `primeSubmodules`):
    `isArtinian_of_isNoetherian_of_t1Space`, `isArtinian_of_isNoetherian_of_discreteTopology`,
    `isArtinian_of_isNoetherian_of_discreteTopology_prime`.
-/

public section

namespace Papers.arxiv_2303_00267

open PaperLib

private lemma TopologicalSpace.compactSpace_of_closedSubbasis {X : Type*}
    [t : _root_.TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : t = PaperLib.TopologicalSpace.closedSubbasisTopology 𝒮)
    (h : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → ⋂₀ ℱ = ∅ →
      ∃ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ ∧ 𝒢.Finite ∧ ⋂₀ 𝒢 = ∅) :
    CompactSpace X := by
  refine compactSpace_generateFrom
    (ht.trans (PaperLib.TopologicalSpace.closedSubbasisTopology_def 𝒮))
    fun P hPsub hPuniv ↦ ?_
  let ℱ : Set (Set X) := {S ∈ 𝒮 | Sᶜ ∈ P}
  have hℱsub : ℱ ⊆ 𝒮 := fun _ hS ↦ hS.1
  have hℱemp : ⋂₀ ℱ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxU : x ∈ ⋃₀ P := hPuniv.symm ▸ Set.mem_univ x
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp hxU
    obtain ⟨S, hS𝒮, rfl⟩ := hPsub hUP
    exact hxU (hx S ⟨hS𝒮, hUP⟩)
  obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢emp⟩ := h ℱ hℱsub hℱemp
  refine ⟨Set.compl '' 𝒢, ?_, h𝒢fin.image _, ?_⟩
  · rintro _ ⟨S, hS𝒢, rfl⟩
    exact (h𝒢sub hS𝒢).2
  · rw [Set.eq_univ_iff_forall]
    intro x
    by_contra hx
    have hmem : x ∈ ⋂₀ 𝒢 := by
      intro S hS𝒢
      by_contra hxS
      exact hx ⟨Sᶜ, ⟨S, hS𝒢, rfl⟩, hxS⟩
    rw [h𝒢emp] at hmem
    exact hmem

/-! ### Maximal-containment criterion and quasi-compactness -/

section Compactness

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If `⊤ ∉ D` and every subsemimodule with empty locus in `D` equals `⊤`, then `D` contains all
maximal subsemimodules of `M`. -/
theorem maximalSubmodules_subset_of_vLocus_eq_empty {D : Set (Submodule R M)}
    (htop : (⊤ : Submodule R M) ∉ D) (hscc : ∀ N : Submodule R M, vLocus D N = ∅ → N = ⊤) :
    maximalSubmodules R M ⊆ D := by
  intro N hN
  rw [mem_maximalSubmodules_iff] at hN
  by_contra hND
  have hEmp : vLocus D N = ∅ := by
    ext L
    simp only [mem_vLocus_iff, Set.mem_empty_iff_false, iff_false]
    intro hNL
    rcases eq_or_lt_of_le hNL with hEq | hLt
    · exact hND (hEq ▸ L.mem)
    · exact htop ((hN.2 L.toSubmodule hLt) ▸ L.mem)
  exact hN.ne_top (hscc N hEmp)

/-- Over a finitely generated semimodule, if `D` contains all maximal subsemimodules, then every
subsemimodule with empty locus in `D` equals `⊤`. -/
theorem vLocus_eq_empty_of_maximalSubmodules_subset_of_finite [Module.Finite R M]
    {D : Set (Submodule R M)} (hmax : maximalSubmodules R M ⊆ D) {N : Submodule R M}
    (hEmp : vLocus D N = ∅) : N = ⊤ := by
  by_contra hne
  obtain ⟨K, hKcoat, hNK⟩ := (eq_top_or_exists_le_coatom N).resolve_left hne
  have hKD : K ∈ D := hmax (mem_maximalSubmodules_iff.mpr hKcoat)
  have hmem : (⟨K, hKD⟩ : SubsemimoduleSpace D) ∈ vLocus D N := mem_vLocus_iff.mpr hNK
  rw [hEmp] at hmem
  exact hmem

/-- Over a finitely generated semimodule `M` with `⊤ ∉ D`, the empty-locus property holds for `D`
if and only if `D` contains all maximal subsemimodules of `M`. -/
theorem vLocus_eq_empty_iff_maximalSubmodules_subset_of_finite [Module.Finite R M]
    {D : Set (Submodule R M)} (htop : (⊤ : Submodule R M) ∉ D) :
    (∀ N : Submodule R M, vLocus D N = ∅ → N = ⊤) ↔ maximalSubmodules R M ⊆ D :=
  ⟨maximalSubmodules_subset_of_vLocus_eq_empty htop,
    fun hmax _ hEmp ↦ vLocus_eq_empty_of_maximalSubmodules_subset_of_finite hmax hEmp⟩

/-- If `M` is finitely generated and every subsemimodule with empty locus in `D` equals `⊤`, then
`SubsemimoduleSpace D` is compact. -/
theorem compactSpace_of_vLocus_eq_empty [Module.Finite R M] {D : Set (Submodule R M)}
    (hscc : ∀ N : Submodule R M, vLocus D N = ∅ → N = ⊤) :
    CompactSpace (SubsemimoduleSpace D) := by
  classical
  refine TopologicalSpace.compactSpace_of_closedSubbasis
    (topology_eq_closedSubbasisTopology D) ?_
  intro ℱ hℱsub hℱemp
  by_cases htop : (⊤ : Submodule R M) ∈ D
  · exfalso
    have hmem : (⟨⊤, htop⟩ : SubsemimoduleSpace D) ∈ ⋂₀ ℱ := by
      intro S hS
      obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp (hℱsub hS)
      exact mem_vLocus_iff.mpr le_top
    rw [hℱemp] at hmem
    exact hmem
  · let I := {N : Submodule R M | vLocus D N ∈ ℱ}
    have hsInter_eq : ⋂₀ ℱ = vLocus D (⨆ N : I, N.1) := by
      rw [← iInter_vLocus_eq_vLocus_iSup]
      ext L
      simp only [Set.mem_sInter, Set.mem_iInter, Subtype.forall, I]
      exact ⟨fun h N hN ↦ h (vLocus D N) hN, fun h S hS ↦ by
        obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp (hℱsub hS)
        exact h N hS⟩
    have hsup_top : (⨆ N : I, N.1) = ⊤ := hscc _ (hsInter_eq.symm.trans hℱemp)
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
    have hmem_iSup : ∀ i : Fin n, ∃ t : Finset I, s i ∈ ⨆ N ∈ t, N.1 := fun i ↦
      Submodule.mem_iSup_iff_exists_finset.mp (hsup_top ▸ Submodule.mem_top)
    choose t ht using hmem_iSup
    let T : Finset I := Finset.univ.biUnion t
    have hT_top : (⨆ N ∈ T, N.1) = ⊤ := by
      refine top_unique (hs ▸ Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      have hle : (⨆ N ∈ t i, N.1) ≤ ⨆ N ∈ T, N.1 :=
        iSup_le_iSup_of_subset (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))
      exact hle (ht i)
    let 𝒢 : Set (Set (SubsemimoduleSpace D)) := (fun N : I ↦ vLocus D N.1) '' (T : Set I)
    refine ⟨𝒢, fun _ ⟨N, _, hN⟩ ↦ hN ▸ N.2, T.finite_toSet.image _, ?_⟩
    have h𝒢_eq : ⋂₀ 𝒢 = vLocus D (⨆ N : T, N.1.1) := by
      rw [← iInter_vLocus_eq_vLocus_iSup]
      ext L
      simp only [𝒢, Set.sInter_image, Set.mem_iInter, Finset.mem_coe, Subtype.forall]
    have hT_sup_eq : (⨆ N : T, N.1.1) = ⨆ N ∈ T, N.1 := iSup_subtype
    rw [h𝒢_eq, hT_sup_eq, hT_top, vLocus_top htop]

/-- If `M` is finitely generated and `D` contains all maximal subsemimodules of `M`, then
`SubsemimoduleSpace D` is compact. -/
theorem compactSpace_of_maximalSubmodules_subset [Module.Finite R M] {D : Set (Submodule R M)}
    (hmax : maximalSubmodules R M ⊆ D) : CompactSpace (SubsemimoduleSpace D) := by
  by_cases htop : (⊤ : Submodule R M) ∈ D
  · refine TopologicalSpace.compactSpace_of_closedSubbasis
      (topology_eq_closedSubbasisTopology D) ?_
    intro ℱ hℱsub hℱemp
    exfalso
    have hmem : (⟨⊤, htop⟩ : SubsemimoduleSpace D) ∈ ⋂₀ ℱ := by
      intro S hS
      obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp (hℱsub hS)
      exact mem_vLocus_iff.mpr le_top
    rw [hℱemp] at hmem
    exact hmem
  · exact compactSpace_of_vLocus_eq_empty
      (fun _ hEmp ↦ vLocus_eq_empty_of_maximalSubmodules_subset_of_finite hmax hEmp)

/-- For a finitely generated semimodule `M`, the space of proper subsemimodules is compact. -/
theorem compactSpace_properSubmodules [Module.Finite R M] :
    CompactSpace (SubsemimoduleSpace (properSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset maximalSubmodules_subset_properSubmodules

/-- For a finitely generated semimodule `M`, the space of maximal subsemimodules is compact. -/
theorem compactSpace_maximalSubmodules [Module.Finite R M] :
    CompactSpace (SubsemimoduleSpace (maximalSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset Set.Subset.rfl

/-- For a finitely generated semimodule `M`, the space of irreducible subsemimodules is
compact. -/
theorem compactSpace_irreducibleSubmodules [Module.Finite R M] :
    CompactSpace (SubsemimoduleSpace (irreducibleSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset maximalSubmodules_subset_irreducibleSubmodules

/-- For a finitely generated semimodule `M`, the space of completely irreducible subsemimodules is
compact. -/
theorem compactSpace_completelyIrreducibleSubmodules [Module.Finite R M] :
    CompactSpace (SubsemimoduleSpace (completelyIrreducibleSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    maximalSubmodules_subset_completelyIrreducibleSubmodules

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M]

/-- For a finitely generated semimodule over a commutative semiring, the space of prime
subsemimodules is compact. -/
theorem compactSpace_primeSubmodules :
    CompactSpace (SubsemimoduleSpace (primeSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset maximalSubmodules_subset_primeSubmodules

/-- For a finitely generated semimodule over a commutative semiring, the space of primary
subsemimodules is compact. -/
theorem compactSpace_primarySubmodules :
    CompactSpace (SubsemimoduleSpace (primarySubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    (maximalSubmodules_subset_primeSubmodules.trans primeSubmodules_subset_primarySubmodules)

/-- For a finitely generated semimodule over a commutative semiring, the space of weakly prime
subsemimodules is compact. -/
theorem compactSpace_weaklyPrimeSubmodules :
    CompactSpace (SubsemimoduleSpace (weaklyPrimeSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    (maximalSubmodules_subset_primeSubmodules.trans
      primeSubmodules_subset_weaklyPrimeSubmodules)

/-- For a finitely generated semimodule over a commutative semiring, the space of primal
subsemimodules is compact. -/
theorem compactSpace_primalSubmodules :
    CompactSpace (SubsemimoduleSpace (primalSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    (maximalSubmodules_subset_primeSubmodules.trans primeSubmodules_subset_primalSubmodules)

/-- For a finitely generated semimodule over a commutative semiring, the space of proper semiprime
subsemimodules is compact. -/
theorem compactSpace_semiprimeSubmodules :
    CompactSpace (SubsemimoduleSpace (semiprimeSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    (maximalSubmodules_subset_primeSubmodules.trans
      primeSubmodules_subset_semiprimeSubmodules)

end CommSemiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- For a finitely generated module over a ring, the space of proper subtractive submodules is
compact. -/
theorem compactSpace_subtractiveSubmodules :
    CompactSpace (SubsemimoduleSpace (subtractiveSubmodules R M)) :=
  compactSpace_of_maximalSubmodules_subset
    (maximalSubmodules_subset_properSubmodules.trans
      properSubmodules_subset_subtractiveSubmodules)

end Ring

end Compactness

/-! ### `T₁` separation and Noetherian-to-Artinian transfer -/

section T1AndNoetherianArtinian

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subsemimodule space `SubsemimoduleSpace D` is `T₁` if and only if `D` is an antichain under
inclusion. -/
theorem t1Space_iff_isAntichain (D : Set (Submodule R M)) :
    T1Space (SubsemimoduleSpace D) ↔ IsAntichain (· ≤ ·) D := by
  rw [TopologicalSpace.t1Space_iff_of_closedSubbasis (topology_eq_closedSubbasisTopology D)]
  constructor
  · intro h L₁ hL₁ L₂ hL₂ hne hle
    have heq : (⟨L₁, hL₁⟩ : SubsemimoduleSpace D) = ⟨L₂, hL₂⟩ :=
      h ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ fun S hS hmem ↦ by
        obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS
        exact mem_vLocus_iff.mpr ((mem_vLocus_iff.mp hmem).trans hle)
    exact hne (congrArg SubsemimoduleSpace.toSubmodule heq)
  · intro hanti L₁ L₂ h
    have hle : L₁.toSubmodule ≤ L₂.toSubmodule :=
      mem_vLocus_iff.mp (h (vLocus D L₁.toSubmodule)
        (mem_subsemimoduleClosedSubbasis_iff.mpr ⟨L₁.toSubmodule, rfl⟩)
        (mem_vLocus_iff.mpr le_rfl))
    exact SubsemimoduleSpace.ext (hanti.eq L₁.mem L₂.mem hle)

/-- Every subset `D` of the maximal subsemimodules induces a `T₁` subsemimodule space. -/
theorem t1Space_of_subset_maximalSubmodules {D : Set (Submodule R M)}
    (hD : D ⊆ maximalSubmodules R M) : T1Space (SubsemimoduleSpace D) := by
  rw [t1Space_iff_isAntichain]
  intro L₁ hL₁ L₂ hL₂ hne hle
  have hc₁ : IsCoatom L₁ := mem_maximalSubmodules_iff.mp (hD hL₁)
  have hc₂ : IsCoatom L₂ := mem_maximalSubmodules_iff.mp (hD hL₂)
  exact hc₂.ne_top (hc₁.2 L₂ (lt_of_le_of_ne hle hne))

/-- If every subsemimodule in `D` is contained in a maximal subsemimodule belonging to `D`, then
`SubsemimoduleSpace D` is `T₁` if and only if `D ⊆ maximalSubmodules R M`. -/
theorem t1Space_iff_subset_maximalSubmodules_of_forall_exists_le {D : Set (Submodule R M)}
    (hmax : ∀ L ∈ D, ∃ K ∈ D, IsCoatom K ∧ L ≤ K) :
    T1Space (SubsemimoduleSpace D) ↔ D ⊆ maximalSubmodules R M := by
  refine ⟨fun ht1 L hL ↦ ?_, t1Space_of_subset_maximalSubmodules⟩
  obtain ⟨K, hKD, hKcoat, hLK⟩ := hmax L hL
  have hEq : L = K := ((t1Space_iff_isAntichain D).mp ht1).eq hL hKD hLK
  exact mem_maximalSubmodules_iff.mpr (hEq ▸ hKcoat)

end Semiring

/-- The space of maximal subsemimodules is `T₁`. -/
theorem t1Space_maximalSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    T1Space (SubsemimoduleSpace (maximalSubmodules R M)) :=
  t1Space_of_subset_maximalSubmodules Set.Subset.rfl

section NoetherianArtinian

/-- If `M` is a Noetherian module over a commutative ring `R` and `SubsemimoduleSpace D` is `T₁`
for a class `D` containing all prime submodules of `M`, then `M` is Artinian. -/
theorem isArtinian_of_isNoetherian_of_t1Space {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] {D : Set (Submodule R M)}
    (hprime : primeSubmodules R M ⊆ D) (ht1 : T1Space (SubsemimoduleSpace D)) :
    IsArtinian R M := by
  by_cases hsub : Subsingleton M
  · exact isArtinian_of_finite
  · let A : Ideal R := Module.annihilator R M
    let R₀ := R ⧸ A
    have hA_eq : (⊥ : Submodule R M).colon Set.univ = A := by
      ext r
      simp [A, Module.mem_annihilator]
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
    let Φ : R →ₗ[R] (Fin n → M) :=
      { toFun := fun r i ↦ r • s i
        map_add' := fun r₁ r₂ ↦ by ext i; exact add_smul r₁ r₂ (s i)
        map_smul' := fun c r ↦ by ext i; exact smul_eq_mul c r ▸ mul_smul c r (s i) }
    have hker : LinearMap.ker Φ = A := by
      ext r
      rw [LinearMap.mem_ker, funext_iff]
      refine ⟨fun h ↦ Module.mem_annihilator.mpr fun x ↦ ?_,
        fun hr i ↦ Module.mem_annihilator.mp hr (s i)⟩
      have hx : x ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨i, rfl⟩ := hy
        exact h i
      | zero => exact smul_zero r
      | add _ _ _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
      | smul a y _ ih => rw [smul_comm, ih, smul_zero]
    have hnoeth_R_R₀ : IsNoetherian R R₀ := by
      let e : R₀ ≃ₗ[R] LinearMap.range Φ :=
        (Submodule.quotEquivOfEq A (LinearMap.ker Φ) hker.symm).trans Φ.quotKerEquivRange
      exact (LinearEquiv.isNoetherian_iff e).mpr inferInstance
    have hnoeth_R₀ : IsNoetherianRing R₀ := by
      let e₀ : R₀ →ₛₗ[Ideal.Quotient.mk A] R₀ :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact (e₀.isNoetherian_iff_of_bijective Function.bijective_id).mp hnoeth_R_R₀
    have hkrull : Ring.KrullDimLE 0 R₀ := by
      rw [Ring.krullDimLE_zero_iff]
      intro p₀ hp₀
      let p : Ideal R := p₀.comap (Ideal.Quotient.mk A)
      have hp_prime : p.IsPrime := hp₀.comap (Ideal.Quotient.mk A)
      have hAp : (⊥ : Submodule R M).colon Set.univ ≤ p := by
        rw [hA_eq]
        intro r hr
        change Ideal.Quotient.mk A r ∈ p₀
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact p₀.zero_mem
      obtain ⟨P, hP_prime, hP_col⟩ := Submodule.exists_isPrime_colon_eq hAp
      obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hp_prime.ne_top
      have hne_top : P ⊔ m • (⊤ : Submodule R M) ≠ ⊤ := by
        intro hsup
        have hle_smul : (⊤ : Submodule R (M ⧸ P)) ≤ m • (⊤ : Submodule R (M ⧸ P)) := by
          intro y _
          obtain ⟨x, rfl⟩ := P.mkQ_surjective y
          have hx : x ∈ P ⊔ m • (⊤ : Submodule R M) := hsup.symm ▸ Submodule.mem_top
          obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
          rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hu, zero_add]
          have hv_map : P.mkQ v ∈ (m • (⊤ : Submodule R M)).map P.mkQ :=
            Submodule.mem_map_of_mem hv
          rwa [Submodule.map_smul'', Submodule.map_top,
            LinearMap.range_eq_top.mpr P.mkQ_surjective] at hv_map
        have hfg : (⊤ : Submodule R (M ⧸ P)).FG := Module.Finite.fg_top
        obtain ⟨r, hr1, hrann⟩ :=
          Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤ hfg hle_smul
        have hr_col : r ∈ P.colon Set.univ := by
          rw [Submodule.mem_colon_univ_iff]
          intro x
          rw [← Submodule.Quotient.mk_eq_zero P, ← Submodule.mkQ_apply, map_smul]
          exact hrann (P.mkQ x) Submodule.mem_top
        have hr_m : r ∈ m := hpm (hP_col ▸ hr_col)
        have h1_m : (1 : R) ∈ m := by
          simpa only [sub_sub_cancel] using m.sub_mem hr_m hr1
        exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1_m)
      obtain ⟨Q, hQ_coat, hPQ⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne_top
      have hQ_prime : Q.IsPrime := Submodule.IsPrime.of_isCoatom_semiring hQ_coat
      have hPD : P ∈ D := hprime (mem_primeSubmodules_iff.mpr hP_prime)
      have hQD : Q ∈ D := hprime (mem_primeSubmodules_iff.mpr hQ_prime)
      have hPQ_eq : P = Q :=
        ((t1Space_iff_isAntichain D).mp ht1).eq hPD hQD (le_sup_left.trans hPQ)
      have hm_le_p : m ≤ p := by
        intro r hr
        rw [← hP_col, Submodule.mem_colon_univ_iff]
        intro x
        rw [hPQ_eq]
        exact hPQ (Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top))
      have hp_max : p.IsMaximal := (le_antisymm hpm hm_le_p) ▸ hm_max
      rw [Ideal.isMaximal_def]
      refine ⟨hp₀.ne_top, fun J hlt ↦ ?_⟩
      have hcomap_lt : p < J.comap (Ideal.Quotient.mk A) := by
        refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
        exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq
      by_contra hJne
      have hcomap_ne_top : J.comap (Ideal.Quotient.mk A) ≠ ⊤ := fun htop ↦ by
        have h1 : (1 : R) ∈ J.comap (Ideal.Quotient.mk A) := htop ▸ Submodule.mem_top
        have h1_J : (1 : R₀) ∈ J := by simpa only [Ideal.mem_comap, map_one] using h1
        exact hJne ((Ideal.eq_top_iff_one J).mpr h1_J)
      exact hcomap_lt.ne (hp_max.eq_of_le hcomap_ne_top hcomap_lt.le)
    have hart_R₀ : IsArtinianRing R₀ := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    let instMod : Module R₀ M := Module.quotientAnnihilator
    have hfin_R₀ : @Module.Finite R₀ M _ _ instMod :=
      ((Module.isTorsionBySet_annihilator R M).semilinearMap.finite_iff_of_bijective
        Function.bijective_id).mp inferInstance
    have hart_R₀_M : @IsArtinian R₀ M _ _ instMod :=
      @isArtinian_of_fg_of_artinian' R₀ M _ _ instMod hart_R₀ hfin_R₀
    exact ((Module.isTorsionBySet_annihilator R M).semilinearMap.isArtinian_iff_of_bijective
      Function.bijective_id).mpr hart_R₀_M

/-- If `M` is a Noetherian module over a commutative ring `R` and `SubsemimoduleSpace D` is
discrete for a class `D` containing all prime submodules of `M`, then `M` is Artinian. -/
theorem isArtinian_of_isNoetherian_of_discreteTopology {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] {D : Set (Submodule R M)}
    (hprime : primeSubmodules R M ⊆ D) [DiscreteTopology (SubsemimoduleSpace D)] :
    IsArtinian R M :=
  isArtinian_of_isNoetherian_of_t1Space hprime inferInstance

/-- If `M` is a Noetherian module over a commutative ring `R` whose prime subsemimodule space is
discrete, then `M` is Artinian. -/
theorem isArtinian_of_isNoetherian_of_discreteTopology_prime (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M]
    [DiscreteTopology (SubsemimoduleSpace (primeSubmodules R M))] :
    IsArtinian R M :=
  isArtinian_of_isNoetherian_of_discreteTopology Set.Subset.rfl

private lemma mem_span_singleton_zmod6_iff (g x : ZMod 6) :
    x ∈ Submodule.span ℤ {g} ↔ ∃ a : ZMod 6, a * g = x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ZMod 6), ?_⟩, fun ⟨a, ha⟩ ↦ ⟨(a.val : ℤ), ?_⟩⟩
  · rwa [← zsmul_eq_mul]
  · rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ha]

private lemma isPrime_span_singleton_zmod6 (g : ZMod 6)
    (h1 : ¬ ∃ a : ZMod 6, a * g = 1)
    (hp : ∀ u x : ZMod 6, (∃ c : ZMod 6, c * g = u * x) →
      (∃ a : ZMod 6, a * g = x) ∨ (∃ b : ZMod 6, b * g = u)) :
    (Submodule.span ℤ {g}).IsPrime := by
  rw [Submodule.isPrime_iff]
  refine ⟨fun htop ↦ h1 ((mem_span_singleton_zmod6_iff g 1).mp (htop.symm ▸ Submodule.mem_top)),
    fun {r x} hrx ↦ ?_⟩
  rw [zsmul_eq_mul, mem_span_singleton_zmod6_iff] at hrx
  rcases hp (r : ZMod 6) x hrx with hx | ⟨b, hb⟩
  · exact Or.inl ((mem_span_singleton_zmod6_iff g x).mpr hx)
  · refine Or.inr (Submodule.mem_colon_univ_iff.mpr fun y ↦ ?_)
    rw [zsmul_eq_mul, mem_span_singleton_zmod6_iff]
    exact ⟨b * y, by rw [mul_right_comm, hb]⟩

private lemma eq_span_two_or_three_of_isPrime_zmod6 {P : Submodule ℤ (ZMod 6)} (hP : P.IsPrime) :
    P = Submodule.span ℤ {(2 : ZMod 6)} ∨ P = Submodule.span ℤ {(3 : ZMod 6)} := by
  have h1 : (1 : ZMod 6) ∉ P := by
    intro h1P
    apply hP.ne_top
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    have hy : (y.val : ℤ) • (1 : ZMod 6) ∈ P := P.smul_mem (y.val : ℤ) h1P
    rwa [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one] at hy
  have h23 : (2 : ZMod 6) ∈ P ∨ (3 : ZMod 6) ∈ P := by
    have hmul : (2 : ℤ) • (3 : ZMod 6) ∈ P := by
      have hz : (2 : ℤ) • (3 : ZMod 6) = 0 := by decide
      rw [hz]
      exact P.zero_mem
    rcases hP.mem_or_mem hmul with h3 | h2
    · exact Or.inr h3
    · refine Or.inl ?_
      have h21 : (2 : ℤ) • (1 : ZMod 6) ∈ P := Submodule.mem_colon_univ_iff.mp h2 1
      have heq : (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6) := by decide
      rwa [heq] at h21
  rcases h23 with h2 | h3
  · left
    refine le_antisymm (fun x hxP ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h2))
    have hdec : ∀ z : ZMod 6,
        (∃ a : ZMod 6, a * 2 = z) ∨ z = 1 ∨ z - 2 = 1 ∨ z - 2 - 2 = 1 := by decide
    rcases hdec x with hx | rfl | hx | hx
    · exact (mem_span_singleton_zmod6_iff 2 x).mpr hx
    · exact False.elim (h1 hxP)
    · exact False.elim (h1 (hx ▸ P.sub_mem hxP h2))
    · exact False.elim (h1 (hx ▸ P.sub_mem (P.sub_mem hxP h2) h2))
  · right
    refine le_antisymm (fun x hxP ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h3))
    have hdec : ∀ z : ZMod 6,
        (∃ a : ZMod 6, a * 3 = z) ∨ z = 1 ∨ 3 - z = 1 ∨ z - 3 = 1 ∨ 3 + 3 - z = 1 := by
      decide
    rcases hdec x with hx | rfl | hx | hx | hx
    · exact (mem_span_singleton_zmod6_iff 3 x).mpr hx
    · exact False.elim (h1 hxP)
    · exact False.elim (h1 (hx ▸ P.sub_mem h3 hxP))
    · exact False.elim (h1 (hx ▸ P.sub_mem hxP h3))
    · exact False.elim (h1 (hx ▸ P.sub_mem (P.add_mem h3 h3) hxP))

/-- Over `ℤ`, the finite nontrivial module `ZMod 6` is Noetherian and Artinian, its prime
submodule space contains two distinct points `ℤ ∙ (2 : ZMod 6)` and `ℤ ∙ (3 : ZMod 6)`, and
`SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))` is both `T₁` and discrete. -/
theorem nonempty_nontrivial_t1Space_primeSubmodules_isArtinian :
    let P₂ : Submodule ℤ (ZMod 6) := Submodule.span ℤ {(2 : ZMod 6)}
    let P₃ : Submodule ℤ (ZMod 6) := Submodule.span ℤ {(3 : ZMod 6)}
    Nontrivial (ZMod 6) ∧
      IsNoetherian ℤ (ZMod 6) ∧
      P₂ ≠ P₃ ∧
      P₂ ∈ primeSubmodules ℤ (ZMod 6) ∧
      P₃ ∈ primeSubmodules ℤ (ZMod 6) ∧
      T1Space (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))) ∧
      DiscreteTopology (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))) ∧
      IsArtinian ℤ (ZMod 6) := by
  intro P₂ P₃
  have hnt : Nontrivial (ZMod 6) := ZMod.nontrivial_iff.mpr (by decide)
  have hnoeth : IsNoetherian ℤ (ZMod 6) := isNoetherian_of_finite ℤ (ZMod 6)
  have hnot_2_3 : (2 : ZMod 6) ∉ P₃ := by
    intro hmem
    exact absurd ((mem_span_singleton_zmod6_iff 3 2).mp hmem) (by decide)
  have hnot_3_2 : (3 : ZMod 6) ∉ P₂ := by
    intro hmem
    exact absurd ((mem_span_singleton_zmod6_iff 2 3).mp hmem) (by decide)
  have hne : P₂ ≠ P₃ := fun hEq ↦ hnot_2_3 (hEq ▸ Submodule.mem_span_singleton_self 2)
  have hP₂ : P₂ ∈ primeSubmodules ℤ (ZMod 6) :=
    mem_primeSubmodules_iff.mpr (isPrime_span_singleton_zmod6 2 (by decide) (by decide))
  have hP₃ : P₃ ∈ primeSubmodules ℤ (ZMod 6) :=
    mem_primeSubmodules_iff.mpr (isPrime_span_singleton_zmod6 3 (by decide) (by decide))
  have ht1 : T1Space (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))) := by
    rw [t1Space_iff_isAntichain]
    intro L₁ hL₁ L₂ hL₂ hne₁₂ hle
    rcases eq_span_two_or_three_of_isPrime_zmod6 (mem_primeSubmodules_iff.mp hL₁) with rfl | rfl <;>
      rcases eq_span_two_or_three_of_isPrime_zmod6 (mem_primeSubmodules_iff.mp hL₂) with rfl | rfl
    · exact hne₁₂ rfl
    · exact hnot_2_3 (hle (Submodule.mem_span_singleton_self 2))
    · exact hnot_3_2 (hle (Submodule.mem_span_singleton_self 3))
    · exact hne₁₂ rfl
  have hfin : Finite (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))) :=
    Finite.of_injective
      (fun L : SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6)) ↦ (L.toSubmodule : Set (ZMod 6)))
      (SetLike.coe_injective.comp SubsemimoduleSpace.toSubmodule_injective)
  have hdisc : DiscreteTopology (SubsemimoduleSpace (primeSubmodules ℤ (ZMod 6))) :=
    @Finite.instDiscreteTopology _ _ ht1 hfin
  have hart : IsArtinian ℤ (ZMod 6) :=
    @isArtinian_of_isNoetherian_of_discreteTopology_prime ℤ (ZMod 6) _ _ _ hnoeth hdisc
  exact ⟨hnt, hnoeth, hne, hP₂, hP₃, ht1, hdisc, hart⟩

end NoetherianArtinian

end T1AndNoetherianArtinian

end Papers.arxiv_2303_00267
