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

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2302_11333.Finiteness

/-!
# Zero-Dimensional Linear Topologies, Finite Approximability, and Cardinality Characterizations

This module formalizes the first half of Section 5 (*The existence of Hausdorff topological
residuated lattices*, `main.tex:725-829`) of Jiang Yang, Pengfei He, and Juntao Wang, *On
profiniteness and Hausdorffness of topological residuated lattices* (`arXiv:2302.11333v1`).

## Main declarations

- `simpleFilterTopology`, `openFilterSet`, `isFilterSystem_openFilterSet`,
  `le_filterSystemTopology_openFilterSet`: simple linear topologies `𝒯_F`, the open-filter system
  `X_𝒰`, and the universal comparison showing `𝒰` is always finer than `𝒯_{X_𝒰}` (`𝒱`).
- `IsFinitelyApproximableRL`, `finiteIndexFilters`, `finiteIndexTopology`,
  `thm_5_2_finitelyApproximable_iff_finiteIndexTopology_t2`: finite approximability and its
  characterization via Hausdorffness of the finite-index topology.
- `AreEquivalentFilterSystems`, `prop_5_7_equivalent_filterSystems_eq_topology`: mutually coinitial
  systems of filters induce identical topologies.
- `FiveChainRL`, `RestrictedFiveChainRL`, `restrictedZeroDimTopology`,
  `not_thm_5_1_zeroDimLinear_eq_sup_simple`, `not_thm_5_3_induced_finer_than_zeroDimLinear`,
  `not_cor_5_4_zeroDimLinear_determined_by_nhds_one`,
  `not_cor_5_5_zeroDimLinear_eq_filterSystemTopology`,
  `zeroDimLinear_counterexample_nonvacuous`: restricted-product residuated lattice refuting the
  unconditional filter-system representation claims, paired with
  `eq_simpleFilterTopology_of_isLeast_openFilterSet` establishing exact equality whenever `X_𝒰`
  possesses a minimum open filter (in particular under `DCC`).
- `ZLTRL`, `simpleZLTRLMap`, `simpleZLTRLMap_injective`,
  `thm_5_9_dcc_iff_surjective_simpleZLTRLMap`, `thm_5_9_card_eq_of_dcc`,
  `thm_5_9_cardinal_eq_of_dcc`, `not_thm_5_9_dcc_of_card_eq`,
  `not_thm_5_9_dcc_of_cardinal_eq`, `thm_5_9_hypotheses_nonvacuous`: surjectivity
  characterization of `DCC`, forward equipotence `DCC → |ℱ(L)| = |ZLTRL(L)|`, and disproof of
  the cardinal converse on `Godel (WithTop ℕ)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.11333v1`, `main.tex:725-829`):
- `\label{7.12}` (`main.tex:735-737`): `not_thm_5_1_zeroDimLinear_eq_sup_simple`,
  `eq_simpleFilterTopology_of_isLeast_openFilterSet`.
- `\label{8.2}` (`main.tex:749-755`): `IsFinitelyApproximableRL`, `finiteIndexTopology`,
  `thm_5_2_finitelyApproximable_iff_finiteIndexTopology_t2`.
- `\label{7.13}`–`\label{7.15}` (`main.tex:757-785`):
  `not_thm_5_3_induced_finer_than_zeroDimLinear`,
  `not_cor_5_4_zeroDimLinear_determined_by_nhds_one`,
  `not_cor_5_5_zeroDimLinear_eq_filterSystemTopology`,
  `zeroDimLinear_counterexample_nonvacuous`.
- `\label{7.17}`–`\label{7.18}` (`main.tex:787-799`): `AreEquivalentFilterSystems`,
  `prop_5_7_equivalent_filterSystems_eq_topology`.
- `\label{7.16}` (`main.tex:820-828`): `ZLTRL`, `simpleZLTRLMap`,
  `thm_5_9_dcc_iff_surjective_simpleZLTRLMap`, `thm_5_9_card_eq_of_dcc`,
  `thm_5_9_cardinal_eq_of_dcc`, `not_thm_5_9_dcc_of_card_eq`,
  `not_thm_5_9_dcc_of_cardinal_eq`, `thm_5_9_hypotheses_nonvacuous`.

## Formalization Notes

1. In Theorem `\label{7.13}` (`main.tex:762-767`), the proof argues that because `U` is clopen in
   `𝒰` and `𝒰` is finer than `𝒱`, `U` must also be clopen in `𝒱` (`main.tex:766`). This reverses
   topological fineness, and Theorems `\label{7.12}` and `\label{7.13}` together with Corollaries
   `\label{7.14}` and `\label{7.15}` do not hold in general: on the restricted-product algebra
   `RestrictedFiveChainRL`, `restrictedZeroDimTopology` and its induced filter-system topology have
   the exact same open filters and neighborhoods of `1` yet are distinct zero-dimensional linear
   topological residuated lattices. When `X_𝒰` admits a minimum open filter (for example under
   `DCC`), equality `𝒰 = 𝒯_{F₀}` holds (`eq_simpleFilterTopology_of_isLeast_openFilterSet`).
2. In Theorem `\label{7.16}` (`main.tex:820-828`), `DCC` is equivalent to surjectivity (hence
   bijectivity) of `F ↦ (L, 𝒯_F)` (`thm_5_9_dcc_iff_surjective_simpleZLTRLMap`) and therefore
   implies `|ℱ(L)| = |ZLTRL(L)|` (`thm_5_9_card_eq_of_dcc`, `thm_5_9_cardinal_eq_of_dcc`), whereas
   cardinal equality alone does not force `DCC` on infinite algebras: for
   `L = Godel (WithTop ℕ)`, both `ℱ(L)` and `ZLTRL(L)` are countably infinite
   (`not_thm_5_9_dcc_of_card_eq`, `not_thm_5_9_dcc_of_cardinal_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11333

open ResiduatedLattice Set Topology
open scoped Topology

universe u

section SimpleAndOpenFilterSystems

/-- Simple zero-dimensional linear topology `𝒯_F` induced by a single filter `F` (`main.tex:730`).
-/
@[instance_reducible]
def simpleFilterTopology {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
    (F : RLFilter L) : TopologicalSpace L :=
  filterSystemTopology (isFilterSystem_singleton F)

lemma simpleFilterTopology_def {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
    (F : RLFilter L) :
    simpleFilterTopology F = filterSystemTopology (isFilterSystem_singleton F) := rfl

theorem isOpen_simpleFilterTopology_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {F : RLFilter L} {U : Set L} :
    IsOpen[simpleFilterTopology F] U ↔ ∀ x ∈ U, F.coset x ⊆ U := by
  rw [simpleFilterTopology_def, isOpen_filterSystemTopology_iff]
  simp

/-- Agreement between `simpleFilterTopology F` and `F.toCon`'s discrete-quotient topology. -/
theorem simpleFilterTopology_eq_quotientTopology {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] (F : RLFilter L) :
    simpleFilterTopology F = F.toCon.isLatticeCongruence.toSetoid.quotientTopology := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_simpleFilterTopology_iff, Setoid.isOpen_quotientTopology_iff]
  refine ⟨fun h x y hx hxy ↦ h x hx ?_, fun h x hx y hy ↦ h hx ?_⟩
  · rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def]
  · rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def] at hy

/-- In `(L, simpleFilterTopology F)`, a filter `G` is open if and only if `F ≤ G`. -/
theorem isOpen_filter_simpleFilterTopology_iff {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {F G : RLFilter L} :
    IsOpen[simpleFilterTopology F] (G : Set L) ↔ F ≤ G := by
  rw [isOpen_simpleFilterTopology_iff]
  refine ⟨fun h x hxF ↦ ?_, fun hle x hxG y hy ↦ ?_⟩
  · have hsub := h 1 G.one_mem
    rw [F.one_coset] at hsub
    exact hsub hxF
  · have hxy : (x ⇨ y) * (y ⇨ x) ∈ G := hle (RLFilter.mem_coset_iff.mp hy)
    exact G.mem_of_le (G.mul_mem hxG hxy) <| by
      calc x * ((x ⇨ y) * (y ⇨ x))
          ≤ x * (x ⇨ y) := CommResiduatedLattice.mul_le_mul le_rfl
            (CommResiduatedLattice.mul_le_left _ _)
        _ ≤ y := CommResiduatedLattice.mul_himp_le x y

/-- Set `X_𝒰 = {F : RLFilter L | IsOpen[τ] F}` of open filters of `(L, τ)` (`main.tex:734`). -/
def openFilterSet (L : Type*) [CommResiduatedLattice L] (τ : TopologicalSpace L) :
    Set (RLFilter L) :=
  {F : RLFilter L | IsOpen[τ] (F : Set L)}

@[simp]
lemma mem_openFilterSet_iff {L : Type*} [CommResiduatedLattice L] {τ : TopologicalSpace L}
    {F : RLFilter L} :
    F ∈ openFilterSet L τ ↔ IsOpen[τ] (F : Set L) := Iff.rfl

/-- On any topological space `(L, τ)`, `openFilterSet L τ` is a downward-directed system of filters
containing `⊤`. -/
theorem isFilterSystem_openFilterSet (L : Type*) [CommResiduatedLattice L]
    (τ : TopologicalSpace L) : IsFilterSystem (openFilterSet L τ) :=
  ⟨⟨⊤, @isOpen_univ L τ⟩, fun F hF G hG ↦ ⟨F ⊓ G, @IsOpen.inter L τ F G hF hG,
    inf_le_left, inf_le_right⟩⟩

/-- In a linear topology `(L, τ)`, the open filters `openFilterSet L τ` form a fundamental system
of open neighborhoods of `1`. -/
theorem hasBasis_nhds_one_openFilterSet {L : Type*} [CommResiduatedLattice L]
    [TopologicalSpace L] (hlin : IsLinearTopology L) :
    (𝓝 (1 : L)).HasBasis (· ∈ openFilterSet L ‹TopologicalSpace L›)
      (fun F : RLFilter L ↦ (F : Set L)) := by
  obtain ⟨β, hβ, hfil⟩ := hlin
  refine ⟨fun U ↦ ?_⟩
  rw [hβ.mem_nhds_iff]
  exact ⟨fun ⟨B, hBβ, h1B, hBU⟩ ↦ ⟨⟨B, hfil B hBβ h1B⟩, hβ.isOpen hBβ, hBU⟩,
    fun ⟨F, hF_open, hFU⟩ ↦
      let ⟨B, hBβ, h1B, hBF⟩ := hβ.mem_nhds_iff.mp (hF_open.mem_nhds F.one_mem)
      ⟨B, hBβ, h1B, hBF.trans hFU⟩⟩

/-- Every topological residuated lattice `(L, τ)` is finer than (`τ ≤ ...`) the filter-system
topology induced by any filter system `ℱ ⊆ openFilterSet L τ` (`main.tex:766`). -/
theorem le_filterSystemTopology_of_subset_openFilterSet {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] [τ : TopologicalSpace L] (hL : IsTopologicalRL L)
    {ℱ : Set (RLFilter L)} (hℱ : IsFilterSystem ℱ) (hsub : ℱ ⊆ openFilterSet L τ) :
    τ ≤ filterSystemTopology hℱ := by
  intro U hU
  rw [isOpen_filterSystemTopology_iff hℱ] at hU
  have hcov : U = ⋃ (x : L) (hx : x ∈ U), (Classical.choose (hU x hx)).coset x := by
    ext y
    simp only [Set.mem_iUnion]
    exact ⟨fun hy ↦ ⟨y, hy, (Classical.choose (hU y hy)).self_mem_coset y⟩,
      fun ⟨x, hx, hyx⟩ ↦ (Classical.choose_spec (hU x hx)).2 hyx⟩
  rw [hcov]
  exact isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦
    (hL.isOpen_filter_iff_forall_coset _).mp
      (hsub (Classical.choose_spec (hU x hx)).1) x

/-- If `(L, τ)` is a zero-dimensional linear topological residuated lattice whose open-filter
system `openFilterSet L τ` has a minimum element `F₀`, then `τ = simpleFilterTopology F₀`. -/
theorem eq_simpleFilterTopology_of_isLeast_openFilterSet {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] [τ : TopologicalSpace L]
    (hzd : IsZeroDimLinearTopologicalRL L) {F₀ : RLFilter L}
    (hleast : IsLeast (openFilterSet L τ) F₀) :
    τ = simpleFilterTopology F₀ := by
  have hle : τ ≤ simpleFilterTopology F₀ := by
    rw [simpleFilterTopology_def]
    exact le_filterSystemTopology_of_subset_openFilterSet hzd.1.1 (isFilterSystem_singleton F₀)
      (fun F hF ↦ (Set.mem_singleton_iff.mp hF) ▸ hleast.1)
  refine le_antisymm hle fun U hU ↦ ?_
  rw [isOpen_simpleFilterTopology_iff]
  intro a haU y hya
  let hind : RLCon L :=
    ⟨{p : L × L | ∀ W : Set L, IsOpen W → (p.1 ∈ W ↔ p.2 ∈ W)}, by
      have hcompat₂ : ∀ (op : L → L → L), Continuous (fun q : L × L ↦ op q.1 q.2) →
          ∀ {x₁ x₂ y₁ y₂ : L}, (∀ W, IsOpen W → (x₁ ∈ W ↔ x₂ ∈ W)) →
            (∀ W, IsOpen W → (y₁ ∈ W ↔ y₂ ∈ W)) →
            ∀ W, IsOpen W → (op x₁ y₁ ∈ W ↔ op x₂ y₂ ∈ W) := by
        intro op hop x₁ x₂ y₁ y₂ hx hy W hW
        have hpre : IsOpen ((fun q : L × L ↦ op q.1 q.2) ⁻¹' W) := hW.preimage hop
        have hstep₁ : (x₁, y₁) ∈ (fun q : L × L ↦ op q.1 q.2) ⁻¹' W ↔
            (x₂, y₁) ∈ (fun q : L × L ↦ op q.1 q.2) ⁻¹' W :=
          hx _ (hpre.preimage (continuous_id.prodMk continuous_const))
        have hstep₂ : (x₂, y₁) ∈ (fun q : L × L ↦ op q.1 q.2) ⁻¹' W ↔
            (x₂, y₂) ∈ (fun q : L × L ↦ op q.1 q.2) ⁻¹' W :=
          hy _ (hpre.preimage (continuous_const.prodMk continuous_id))
        exact hstep₁.trans hstep₂
      refine ⟨⟨fun _ _ _ ↦ Iff.rfl, fun _ _ h W hW ↦ (h W hW).symm,
        fun _ _ _ h₁ h₂ W hW ↦ (h₁ W hW).trans (h₂ W hW),
        fun _ _ _ _ h₁ h₂ ↦ hcompat₂ (· ⊔ ·) hzd.1.1.continuous_sup h₁ h₂,
        fun _ _ _ _ h₁ h₂ ↦ hcompat₂ (· ⊓ ·) hzd.1.1.continuous_inf h₁ h₂⟩,
        fun _ _ _ _ h₁ h₂ ↦ hcompat₂ (· * ·) hzd.1.1.continuous_mul h₁ h₂, ?_, ?_⟩
      · intro x₁ x₂ y₁ y₂ h₁ h₂
        simp only [CommResiduatedLattice.ldiv_eq_himp]
        exact hcompat₂ (· ⇨ ·) hzd.1.1.continuous_himp h₁ h₂
      · intro x₁ x₂ y₁ y₂ h₁ h₂
        simp only [CommResiduatedLattice.rdiv_eq_himp]
        exact hcompat₂ (fun u v ↦ v ⇨ u)
          (hzd.1.1.continuous_himp.comp continuous_swap) h₁ h₂⟩
  have hF₀_le : F₀ ≤ filterOfCon hind := by
    intro z hz
    change z ∈ filterOfCon hind
    rw [mem_filterOfCon_iff]
    change ∀ W : Set L, IsOpen W → ((1 : L) ∈ W ↔ z ∈ W)
    intro W hW
    let _ : ZeroDimensionalSpace L := hzd.2
    have hbasis := hasBasis_nhds_one_openFilterSet hzd.1.2
    have hclopen_iff : ∀ K : Set L, IsClopen K → ((1 : L) ∈ K ↔ z ∈ K) := by
      intro K hK
      refine ⟨fun h1K ↦ ?_, fun hzK ↦ ?_⟩
      · obtain ⟨G, hG_open, hGK⟩ := hbasis.mem_iff.mp (hK.2.mem_nhds h1K)
        exact hGK (hleast.2 hG_open hz)
      · by_contra h1not
        obtain ⟨G, hG_open, hGKc⟩ := hbasis.mem_iff.mp (hK.1.isOpen_compl.mem_nhds h1not)
        exact hGKc (hleast.2 hG_open hz) hzK
    refine ⟨fun h1W ↦ ?_, fun hzW ↦ ?_⟩
    · obtain ⟨K, ⟨hKcl, h1K⟩, hKW⟩ :=
        (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp hzd.2 (1 : L)).mem_iff.mp
          (hW.mem_nhds h1W)
      exact hKW ((hclopen_iff K hKcl).mp h1K)
    · obtain ⟨K, ⟨hKcl, hzK⟩, hKW⟩ :=
        (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp hzd.2 z).mem_iff.mp
          (hW.mem_nhds hzW)
      exact hKW ((hclopen_iff K hKcl).mpr hzK)
  have hcon_le : F₀.toCon ≤ hind := by
    rw [← RLFilter.rlFilterOrderIsoRLCon_apply,
      ← RLFilter.rlFilterOrderIsoRLCon.apply_symm_apply hind]
    exact RLFilter.rlFilterOrderIsoRLCon.monotone hF₀_le
  have hay_con : (a, y) ∈ F₀.toCon := by
    rwa [RLFilter.mem_coset_iff_mem_cTheta, ← RLFilter.toCon_def] at hya
  have hay_hind : ∀ W : Set L, IsOpen W → (a ∈ W ↔ y ∈ W) := hcon_le hay_con
  exact (hay_hind U hU).mp haU

end SimpleAndOpenFilterSystems

section FiniteIndexTopologyAndEquivalence

/-- Set `ℱ(L)_{fin}` of finite-index filters of `L` (`main.tex:739`). -/
def finiteIndexFilters (L : Type*) [CommResiduatedLattice L] : Set (RLFilter L) :=
  {F : RLFilter L | Finite (QuotientRL F.toCon)}

/-- `finiteIndexFilters L` is always a system of filters (`main.tex:739-740`). -/
theorem isFilterSystem_finiteIndexFilters (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : IsFilterSystem (finiteIndexFilters L) := by
  obtain ⟨⟨F₀, hF₀⟩⟩ := (inferInstance : Nonempty (FiniteIndexFilter L))
  exact ⟨⟨F₀, hF₀⟩, fun F hF G hG ↦
    ⟨F ⊓ G, FiniteIndexFilter.finite_quotient_inf ⟨F, hF⟩ ⟨G, hG⟩, inf_le_left, inf_le_right⟩⟩

/-- The *finite index topology* `𝒯_{ℱ(L)_{fin}}` of a residuated lattice `L` (`main.tex:740-741`).
-/
@[instance_reducible]
def finiteIndexTopology (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] : TopologicalSpace L :=
  filterSystemTopology (isFilterSystem_finiteIndexFilters L)

/-- A residuated lattice `L` is *finitely approximable* (`main.tex:741-743`) if it embeds into an
indexed product of finite residuated lattices. -/
def IsFinitelyApproximableRL (L : Type u) [CommResiduatedLattice L] [BoundedOrder L] : Prop :=
  ∃ (ι : Type u) (A : ι → Type u) (_ : ∀ i, CommResiduatedLattice (A i))
    (_ : ∀ i, BoundedOrder (A i)) (_ : ∀ i, IsIntegralResiduated (A i))
    (_ : ∀ i, Finite (A i)) (e : RLHom L (∀ i, A i)),
    Function.Injective e

/-- Theorem `\label{8.2}` (`main.tex:749-751`): a residuated lattice is finitely approximable if and
only if its finite index topology is Hausdorff (and iff `sInf (finiteIndexFilters L) = ⊥`). -/
theorem thm_5_2_finitelyApproximable_iff_finiteIndexTopology_t2 (L : Type u)
    [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L] :
    (IsFinitelyApproximableRL L ↔ @T2Space L (finiteIndexTopology L)) ∧
    (@T2Space L (finiteIndexTopology L) ↔ sInf (finiteIndexFilters L) = ⊥) := by
  have ht2_iff : @T2Space L (finiteIndexTopology L) ↔ sInf (finiteIndexFilters L) = ⊥ :=
    t2Space_filterSystemTopology_iff_sInf_eq_bot (isFilterSystem_finiteIndexFilters L)
  refine ⟨?_, ht2_iff⟩
  rw [ht2_iff]
  constructor
  · rintro ⟨ι, A, _, _, _, hFin, e, hinj⟩
    refine le_bot_iff.mp fun x hx ↦ ?_
    have hx' : x ∈ sInf (finiteIndexFilters L) := hx
    change x ∈ (⊥ : RLFilter L)
    rw [RLFilter.mem_bot_iff_eq_one]
    apply hinj
    ext i
    let fi : RLHom L (A i) := (RLHom.proj A i).comp e
    have hfi_fin : fi.ker ∈ finiteIndexFilters L := by
      have hFinAi : Finite (A i) := hFin i
      have hFinRange : Finite fi.range :=
        Finite.of_injective RLHom.range.val fun _ _ h ↦ RLHom.range.ext h
      exact Finite.of_equiv fi.range (RLIso.symm fi.quotientKerIsoRange).toEquiv
    have hx_ker : x ∈ fi.ker := RLFilter.mem_sInf_iff.mp hx' fi.ker hfi_fin
    change fi x = e 1 i
    rw [RLHom.mem_ker_iff.mp hx_ker, e.map_one]; rfl
  · intro hsInf
    refine ⟨FiniteIndexFilter L, fun F ↦ QuotientRL F.1.toCon, inferInstance, inferInstance,
      inferInstance, fun F ↦ F.2, RLHom.pi fun F ↦ QuotientRL.mkRLHom F.1.toCon, ?_⟩
    rw [RLHom.injective_iff_ker_eq_bot]
    refine le_bot_iff.mp ?_
    rw [← hsInf]
    refine le_sInf fun F hF x hx ↦ ?_
    have hmk : QuotientRL.mk F.toCon x = 1 := congrFun (RLHom.mem_ker_iff.mp hx) ⟨F, hF⟩
    have hm := (QuotientRL.mk_eq_one_iff F.toCon).mp hmk
    rwa [RLFilter.toCon_def, upOneOfRLCon_cTheta, RLFilter.mem_toNormalRLFilter] at hm

/-- Two systems of filters `ℱ₁` and `ℱ₂` on `L` are *equivalent* (`\label{7.17}`,
`main.tex:787-791`) if they are mutually coinitial under filter inclusion `⊆`. -/
def AreEquivalentFilterSystems {L : Type*} [CommResiduatedLattice L]
    (ℱ₁ ℱ₂ : Set (RLFilter L)) : Prop :=
  (∀ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, F₂ ≤ F₁) ∧ ∀ F₂ ∈ ℱ₂, ∃ F₁ ∈ ℱ₁, F₁ ≤ F₂

/-- Proposition `\label{7.18}` (`main.tex:793-795`): equivalent systems of filters on `L` induce the
same topology. -/
theorem prop_5_7_equivalent_filterSystems_eq_topology {L : Type*} [CommResiduatedLattice L]
    [IsIntegralResiduated L] {ℱ₁ ℱ₂ : Set (RLFilter L)}
    (h₁ : IsFilterSystem ℱ₁) (h₂ : IsFilterSystem ℱ₂)
    (heqv : AreEquivalentFilterSystems ℱ₁ ℱ₂) :
    filterSystemTopology h₁ = filterSystemTopology h₂ := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_filterSystemTopology_iff h₁, isOpen_filterSystemTopology_iff h₂]
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨F₁, hF₁, hsub⟩
    obtain ⟨F₂, hF₂, hle⟩ := heqv.1 F₁ hF₁
    exact ⟨F₂, hF₂, (RLFilter.coset_mono hle x).trans hsub⟩
  · rintro ⟨F₂, hF₂, hsub⟩
    obtain ⟨F₁, hF₁, hle⟩ := heqv.2 F₂ hF₂
    exact ⟨F₁, hF₁, (RLFilter.coset_mono hle x).trans hsub⟩

end FiniteIndexTopologyAndEquivalence

section RestrictedProductCounterexample

/-- Five-element chain residuated lattice `0 < 1 < 2 < 3 < 4` (`0 < x < w < z < 1`) with `4` as
multiplicative identity, `3 * 3 = 3`, and all other non-unit products equal to `0`. Notice that
`{0, 2, 3, 4}` is a subalgebra excluding `1`, while `1 ⇨ 0 = 3`. -/
@[ext]
structure FiveChainRL : Type where
  /-- Underlying index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq, Repr

namespace FiveChainRL

/-- `Fintype` instance on `FiveChainRL`. -/
instance instFintype : Fintype FiveChainRL :=
  Fintype.ofEquiv (Fin 5) ⟨FiveChainRL.mk, FiveChainRL.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Linear order on `FiveChainRL` inherited from `Fin 5`. -/
instance instLinearOrder : LinearOrder FiveChainRL :=
  LinearOrder.lift' FiveChainRL.val fun _ _ h ↦ FiveChainRL.ext h

/-- Bounded order on `FiveChainRL` (`⊥ = ⟨0⟩`, `⊤ = ⟨4⟩`). -/
instance instBoundedOrder : BoundedOrder FiveChainRL where
  bot := ⟨0⟩
  bot_le x := Fin.zero_le x.val
  top := ⟨4⟩
  le_top x := Fin.le_last x.val

/-- Monoidal multiplication on `FiveChainRL`. -/
def mulOp (a b : FiveChainRL) : FiveChainRL :=
  if a.val = 4 then b
  else if b.val = 4 then a
  else if a.val = 3 ∧ b.val = 3 then ⟨3⟩
  else ⟨0⟩

/-- Residuated implication `a ⇨ b = max {t | mulOp a t ≤ b}` on `FiveChainRL`. -/
def himpOp (a b : FiveChainRL) : FiveChainRL :=
  List.foldr (fun t acc ↦ if mulOp a ⟨t⟩ ≤ b then max ⟨t⟩ acc else acc) ⟨0⟩ [0, 1, 2, 3, 4]

/-- Commutative residuated-lattice structure on `FiveChainRL`. -/
instance instCommResiduatedLattice : CommResiduatedLattice FiveChainRL where
  mul := mulOp
  one := ⟨4⟩
  himp := himpOp
  mul_assoc a b c := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; fin_cases a <;>
    fin_cases b <;> fin_cases c <;> decide
  one_mul a := by rcases a with ⟨a⟩; fin_cases a <;> decide
  mul_one a := by rcases a with ⟨a⟩; fin_cases a <;> decide
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide
  mul_le_iff_le_himp {a b c} := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Integrality of `FiveChainRL`. -/
instance instIsIntegralResiduated : IsIntegralResiduated FiveChainRL where
  le_one a := Fin.le_last a.val

/-- Subalgebra predicate `a.val ≠ 1` (`{0, 2, 3, 4}`) on `FiveChainRL`. -/
lemma ne_one_closed :
    (⊥ : FiveChainRL).val ≠ 1 ∧ (⊤ : FiveChainRL).val ≠ 1 ∧ (1 : FiveChainRL).val ≠ 1 ∧
    (∀ a b : FiveChainRL, a.val ≠ 1 → b.val ≠ 1 →
      (a ⊔ b).val ≠ 1 ∧ (a ⊓ b).val ≠ 1 ∧ (a * b).val ≠ 1 ∧ (a ⇨ b).val ≠ 1) := by
  decide

/-- Tail equivalence relation on `FiveChainRL` partitioning `{0, 1, 2, 3, 4}` into
`{0, 2}`, `{1}`, and `{3, 4}`. -/
def tailBlock (a : FiveChainRL) : Fin 3 :=
  if a.val = 1 then 1 else if 3 ≤ a.val then 2 else 0

private lemma tailBlock_compat_decide :
    ∀ a₁ a₂ b₁ b₂ : FiveChainRL,
      a₁.val ≠ 1 → b₁.val ≠ 1 →
      tailBlock a₁ = tailBlock a₂ → tailBlock b₁ = tailBlock b₂ →
      tailBlock (a₁ ⊔ b₁) = tailBlock (a₂ ⊔ b₂) ∧
      tailBlock (a₁ ⊓ b₁) = tailBlock (a₂ ⊓ b₂) ∧
      tailBlock (a₁ * b₁) = tailBlock (a₂ * b₂) ∧
      tailBlock (a₁ ⇨ b₁) = tailBlock (a₂ ⇨ b₂) := by
  decide

lemma tailBlock_compat_on_subalgebra {a₁ a₂ b₁ b₂ : FiveChainRL}
    (ha₁ : a₁.val ≠ 1) (hb₁ : b₁.val ≠ 1)
    (ha : tailBlock a₁ = tailBlock a₂) (hb : tailBlock b₁ = tailBlock b₂) :
    tailBlock (a₁ ⊔ b₁) = tailBlock (a₂ ⊔ b₂) ∧
    tailBlock (a₁ ⊓ b₁) = tailBlock (a₂ ⊓ b₂) ∧
    tailBlock (a₁ * b₁) = tailBlock (a₂ * b₂) ∧
    tailBlock (a₁ ⇨ b₁) = tailBlock (a₂ ⇨ b₂) :=
  tailBlock_compat_decide a₁ a₂ b₁ b₂ ha₁ hb₁ ha hb

end FiveChainRL

/-- Restricted-product subalgebra `{u : ℕ → FiveChainRL // ∃ N, ∀ k ≥ N, (u k).val ≠ 1}` of
sequences taking the excluded value `⟨1⟩` at most finitely often. -/
@[ext]
structure RestrictedFiveChainRL : Type where
  /-- Underlying sequence `ℕ → FiveChainRL`. -/
  seq : ℕ → FiveChainRL
  /-- Eventual membership in the subalgebra `{0, 2, 3, 4}`. -/
  eventually_ne_one : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (seq k).val ≠ 1

namespace RestrictedFiveChainRL

/-- Eventual membership in `{0, 2, 3, 4}` is preserved under any binary operation preserving
`{0, 2, 3, 4}` coordinatewise. -/
lemma binary_eventually_ne_one (op : FiveChainRL → FiveChainRL → FiveChainRL)
    (hop : ∀ a b : FiveChainRL, a.val ≠ 1 → b.val ≠ 1 → (op a b).val ≠ 1)
    (u v : RestrictedFiveChainRL) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (op (u.seq k) (v.seq k)).val ≠ 1 := by
  obtain ⟨N₁, h₁⟩ := u.eventually_ne_one
  obtain ⟨N₂, h₂⟩ := v.eventually_ne_one
  exact ⟨max N₁ N₂, fun k hk ↦
    hop _ _ (h₁ k ((le_max_left N₁ N₂).trans hk)) (h₂ k ((le_max_right N₁ N₂).trans hk))⟩

/-- Coordinatewise lattice structure on `RestrictedFiveChainRL`. -/
instance instLattice : Lattice RestrictedFiveChainRL where
  le u v := ∀ k, u.seq k ≤ v.seq k
  lt u v := (∀ k, u.seq k ≤ v.seq k) ∧ ¬ ∀ k, v.seq k ≤ u.seq k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ k := (h₁ k).trans (h₂ k)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ :=
    RestrictedFiveChainRL.ext (funext fun k ↦ le_antisymm (h₁ k) (h₂ k))
  sup u v := ⟨fun k ↦ u.seq k ⊔ v.seq k,
    binary_eventually_ne_one (· ⊔ ·) (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).1)
      u v⟩
  le_sup_left u v k := le_sup_left (a := u.seq k) (b := v.seq k)
  le_sup_right u v k := le_sup_right (a := u.seq k) (b := v.seq k)
  sup_le _ _ _ h₁ h₂ k := sup_le (h₁ k) (h₂ k)
  inf u v := ⟨fun k ↦ u.seq k ⊓ v.seq k,
    binary_eventually_ne_one (· ⊓ ·)
      (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.1) u v⟩
  inf_le_left u v k := inf_le_left (a := u.seq k) (b := v.seq k)
  inf_le_right u v k := inf_le_right (a := u.seq k) (b := v.seq k)
  le_inf _ _ _ h₁ h₂ k := le_inf (h₁ k) (h₂ k)

/-- Coordinatewise bounded-order structure on `RestrictedFiveChainRL`. -/
instance instBoundedOrder : BoundedOrder RestrictedFiveChainRL where
  bot := ⟨fun _ ↦ ⊥, ⟨0, fun _ _ ↦ FiveChainRL.ne_one_closed.1⟩⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ ↦ ⊤, ⟨0, fun _ _ ↦ FiveChainRL.ne_one_closed.2.1⟩⟩
  le_top _ _ := le_top

/-- Coordinatewise commutative residuated-lattice structure on `RestrictedFiveChainRL`. -/
instance instCommResiduatedLattice : CommResiduatedLattice RestrictedFiveChainRL where
  mul u v := ⟨fun k ↦ u.seq k * v.seq k,
    binary_eventually_ne_one (· * ·)
      (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.2.1) u v⟩
  one := ⟨fun _ ↦ 1, ⟨0, fun _ _ ↦ FiveChainRL.ne_one_closed.2.2.1⟩⟩
  himp u v := ⟨fun k ↦ u.seq k ⇨ v.seq k,
    binary_eventually_ne_one (· ⇨ ·)
      (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.2.2) u v⟩
  mul_assoc _ _ _ := RestrictedFiveChainRL.ext (funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := RestrictedFiveChainRL.ext (funext fun _ ↦ one_mul _)
  mul_one _ := RestrictedFiveChainRL.ext (funext fun _ ↦ mul_one _)
  mul_comm _ _ := RestrictedFiveChainRL.ext (funext fun _ ↦ mul_comm _ _)
  mul_le_iff_le_himp := forall_congr' fun _ ↦ CommResiduatedLattice.mul_le_iff_le_himp

/-- Integrality of `RestrictedFiveChainRL`. -/
instance instIsIntegralResiduated : IsIntegralResiduated RestrictedFiveChainRL :=
  ⟨fun u k ↦ IsIntegralResiduated.le_one (u.seq k)⟩

@[simp] lemma bot_seq (k : ℕ) : (⊥ : RestrictedFiveChainRL).seq k = ⊥ := rfl
@[simp] lemma one_seq (k : ℕ) : (1 : RestrictedFiveChainRL).seq k = 1 := rfl
@[simp] lemma mul_seq (u v : RestrictedFiveChainRL) (k : ℕ) :
    (u * v).seq k = u.seq k * v.seq k := rfl
@[simp] lemma himp_seq (u v : RestrictedFiveChainRL) (k : ℕ) :
    (u ⇨ v).seq k = u.seq k ⇨ v.seq k := rfl

/-- `N`-th restricted equivalence relation `Θ_N` on `RestrictedFiveChainRL`: exact agreement on
coordinates `< N`, and agreement of `FiveChainRL.tailBlock` on coordinates `≥ N`. -/
@[instance_reducible]
def thetaSetoid (N : ℕ) : Setoid RestrictedFiveChainRL where
  r u v := (∀ k < N, u.seq k = v.seq k) ∧
    ∀ k ≥ N, FiveChainRL.tailBlock (u.seq k) = FiveChainRL.tailBlock (v.seq k)
  iseqv :=
    ⟨fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
     fun ⟨h₁, h₂⟩ ↦ ⟨fun k hk ↦ (h₁ k hk).symm, fun k hk ↦ (h₂ k hk).symm⟩,
     fun ⟨h₁, h₂⟩ ⟨g₁, g₂⟩ ↦ ⟨fun k hk ↦ (h₁ k hk).trans (g₁ k hk),
       fun k hk ↦ (h₂ k hk).trans (g₂ k hk)⟩⟩

lemma thetaSetoid_anti {M N : ℕ} (h : M ≤ N) : thetaSetoid N ≤ thetaSetoid M := by
  intro u v ⟨h₁, h₂⟩
  refine ⟨fun k hk ↦ h₁ k (lt_of_lt_of_le hk h), fun k hk ↦ ?_⟩
  by_cases hkN : k < N
  · rw [h₁ k hkN]
  · exact h₂ k (not_lt.mp hkN)

/-- The descending chain `{thetaSetoid N | N ∈ ℕ}` forms a commuting congruence system on
`RestrictedFiveChainRL`. -/
theorem isCommutingCongruences_theta :
    IsCommutingCongruences (Set.range thetaSetoid) where
  nonempty := ⟨thetaSetoid 0, 0, rfl⟩
  directed := by
    rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩
    exact ⟨thetaSetoid (max M N), ⟨max M N, rfl⟩, fun u v h ↦
      ⟨thetaSetoid_anti (le_max_left M N) h, thetaSetoid_anti (le_max_right M N) h⟩⟩
  comm := by
    rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩
    rw [Setoid.commute_iff]
    intro u w
    rcases le_total M N with hMN | hNM
    · exact ⟨fun ⟨v, huv, hvw⟩ ↦ ⟨u, (thetaSetoid N).refl' u,
          (thetaSetoid M).trans' huv (thetaSetoid_anti hMN hvw)⟩,
        fun ⟨v, huv, hvw⟩ ↦ ⟨w, (thetaSetoid M).trans' (thetaSetoid_anti hMN huv) hvw,
          (thetaSetoid N).refl' w⟩⟩
    · exact ⟨fun ⟨v, huv, hvw⟩ ↦ ⟨w, (thetaSetoid N).trans' (thetaSetoid_anti hNM huv) hvw,
          (thetaSetoid M).refl' w⟩,
        fun ⟨v, huv, hvw⟩ ↦ ⟨u, (thetaSetoid M).refl' u,
          (thetaSetoid N).trans' huv (thetaSetoid_anti hNM hvw)⟩⟩

/-- Zero-dimensional linear topology `𝒰` on `RestrictedFiveChainRL` generated by `{thetaSetoid N}`.
-/
@[instance_reducible]
def restrictedZeroDimTopology : TopologicalSpace RestrictedFiveChainRL :=
  congruenceSystemTopology isCommutingCongruences_theta

private lemma continuous_binOp_restricted (op : FiveChainRL → FiveChainRL → FiveChainRL)
    (hop_ne : ∀ a b : FiveChainRL, a.val ≠ 1 → b.val ≠ 1 → (op a b).val ≠ 1)
    (hop_blk : ∀ {a₁ a₂ b₁ b₂ : FiveChainRL}, a₁.val ≠ 1 → b₁.val ≠ 1 →
      FiveChainRL.tailBlock a₁ = FiveChainRL.tailBlock a₂ →
      FiveChainRL.tailBlock b₁ = FiveChainRL.tailBlock b₂ →
      FiveChainRL.tailBlock (op a₁ b₁) = FiveChainRL.tailBlock (op a₂ b₂)) :
    @Continuous (RestrictedFiveChainRL × RestrictedFiveChainRL) RestrictedFiveChainRL
      (@instTopologicalSpaceProd _ _ restrictedZeroDimTopology restrictedZeroDimTopology)
      restrictedZeroDimTopology
      (fun p ↦ ⟨fun k ↦ op (p.1.seq k) (p.2.seq k),
        binary_eventually_ne_one op hop_ne p.1 p.2⟩) := by
  let _ : TopologicalSpace RestrictedFiveChainRL := restrictedZeroDimTopology
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, v₀⟩ U hU
  rw [mem_nhds_congruenceSystemTopology_iff isCommutingCongruences_theta] at hU
  obtain ⟨_, ⟨N, rfl⟩, hsub⟩ := hU
  obtain ⟨Nu, hNu⟩ := u₀.eventually_ne_one
  obtain ⟨Nv, hNv⟩ := v₀.eventually_ne_one
  let N' := max N (max Nu Nv)
  have hN_le : N ≤ N' := le_max_left _ _
  have hNu_le : Nu ≤ N' := (le_max_left Nu Nv).trans (le_max_right N _)
  have hNv_le : Nv ≤ N' := (le_max_right Nu Nv).trans (le_max_right N _)
  have hnhds_u : {u | thetaSetoid N' u₀ u} ∈ 𝓝 u₀ :=
    (mem_nhds_congruenceSystemTopology_iff isCommutingCongruences_theta).mpr
      ⟨thetaSetoid N', ⟨N', rfl⟩, Subset.rfl⟩
  have hnhds_v : {v | thetaSetoid N' v₀ v} ∈ 𝓝 v₀ :=
    (mem_nhds_congruenceSystemTopology_iff isCommutingCongruences_theta).mpr
      ⟨thetaSetoid N', ⟨N', rfl⟩, Subset.rfl⟩
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (prod_mem_nhds hnhds_u hnhds_v) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  apply hsub
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : k < N' := lt_of_lt_of_le hk hN_le
    change op (u₀.seq k) (v₀.seq k) = op (u.seq k) (v.seq k)
    rw [hu.1 k hk', hv.1 k hk']
  · by_cases hk' : k < N'
    · change FiveChainRL.tailBlock (op (u₀.seq k) (v₀.seq k)) =
        FiveChainRL.tailBlock (op (u.seq k) (v.seq k))
      rw [hu.1 k hk', hv.1 k hk']
    · have hge : N' ≤ k := not_lt.mp hk'
      exact hop_blk (hNu k (hNu_le.trans hge)) (hNv k (hNv_le.trans hge)) (hu.2 k hge) (hv.2 k hge)

/-- `(RestrictedFiveChainRL, restrictedZeroDimTopology)` is a Hausdorff zero-dimensional linear
topological residuated lattice. -/
theorem isZeroDimLinearTopologicalRL_restricted :
    @IsZeroDimLinearTopologicalRL RestrictedFiveChainRL _ restrictedZeroDimTopology ∧
    @T2Space RestrictedFiveChainRL restrictedZeroDimTopology := by
  let _ : TopologicalSpace RestrictedFiveChainRL := restrictedZeroDimTopology
  have htopRL : @IsTopologicalRL RestrictedFiveChainRL _ restrictedZeroDimTopology :=
    ⟨continuous_binOp_restricted (· ⊔ ·)
        (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).1)
        (fun ha hb h₁ h₂ ↦ (FiveChainRL.tailBlock_compat_on_subalgebra ha hb h₁ h₂).1),
     continuous_binOp_restricted (· ⊓ ·)
        (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.1)
        (fun ha hb h₁ h₂ ↦ (FiveChainRL.tailBlock_compat_on_subalgebra ha hb h₁ h₂).2.1),
     continuous_binOp_restricted (· * ·)
        (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.2.1)
        (fun ha hb h₁ h₂ ↦ (FiveChainRL.tailBlock_compat_on_subalgebra ha hb h₁ h₂).2.2.1),
     continuous_binOp_restricted (· ⇨ ·)
        (fun a b ha hb ↦ (FiveChainRL.ne_one_closed.2.2.2 a b ha hb).2.2.2)
        (fun ha hb h₁ h₂ ↦ (FiveChainRL.tailBlock_compat_on_subalgebra ha hb h₁ h₂).2.2.2)⟩
  have hlin : @IsLinearTopology RestrictedFiveChainRL _ restrictedZeroDimTopology := by
    let β : Set (Set RestrictedFiveChainRL) :=
      {B | ∃ (N : ℕ) (u₀ : RestrictedFiveChainRL), B = {v | thetaSetoid N u₀ v}}
    refine ⟨β, ?_, ?_⟩
    · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨N, u₀, rfl⟩
        exact (isClopen_class_congruenceSystemTopology isCommutingCongruences_theta
          ⟨N, rfl⟩ u₀).2
      · intro u U huU hU
        obtain ⟨_, ⟨N, rfl⟩, hsub⟩ :=
          (isOpen_congruenceSystemTopology_iff isCommutingCongruences_theta).mp hU u huU
        exact ⟨{v | thetaSetoid N u v}, ⟨N, u, rfl⟩, (thetaSetoid N).refl' u, hsub⟩
    · rintro _ ⟨N, u₀, rfl⟩ h1
      have heq_cls : {v | thetaSetoid N u₀ v} = {v | thetaSetoid N 1 v} := by
        ext v; exact ⟨fun hv ↦ (thetaSetoid N).trans' ((thetaSetoid N).symm' h1) hv,
          fun hv ↦ (thetaSetoid N).trans' h1 hv⟩
      rw [heq_cls]
      have hblk_char : ∀ c : FiveChainRL,
          FiveChainRL.tailBlock ⟨4⟩ = FiveChainRL.tailBlock c ↔ 3 ≤ c.val := by decide
      have hchar : {v : RestrictedFiveChainRL | thetaSetoid N 1 v} =
          {v | (∀ k < N, v.seq k = ⟨4⟩) ∧ ∀ k ≥ N, 3 ≤ (v.seq k).val} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        exact and_congr (forall₂_congr fun k _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩)
          (forall₂_congr fun k _ ↦ hblk_char (v.seq k))
      rw [hchar]
      have hinf_ge : ∀ a b : FiveChainRL, 3 ≤ a.val → 3 ≤ b.val → 3 ≤ (a ⊓ b).val := by decide
      have hmul_ge : ∀ a b : FiveChainRL, 3 ≤ a.val → 3 ≤ b.val → 3 ≤ (a * b).val := by decide
      refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ by change 3 ≤ (4 : Fin 5); decide⟩,
        fun u v ⟨hu₁, hu₂⟩ huv ↦ ⟨?_, ?_⟩,
        fun u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩ ↦ ⟨?_, ?_⟩,
        fun u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩ ↦ ⟨?_, ?_⟩⟩
      · intro k hk
        have hle : (⟨4⟩ : FiveChainRL) ≤ v.seq k := hu₁ k hk ▸ huv k
        exact le_antisymm (Fin.le_last _) hle
      · intro k hk; exact (hu₂ k hk).trans (huv k)
      · intro k hk
        change u.seq k ⊓ v.seq k = ⟨4⟩
        rw [hu₁ k hk, hv₁ k hk]; decide
      · intro k hk
        exact hinf_ge (u.seq k) (v.seq k) (hu₂ k hk) (hv₂ k hk)
      · intro k hk
        change u.seq k * v.seq k = ⟨4⟩
        rw [hu₁ k hk, hv₁ k hk]; decide
      · intro k hk
        exact hmul_ge (u.seq k) (v.seq k) (hu₂ k hk) (hv₂ k hk)
  have ht2 : @T2Space RestrictedFiveChainRL restrictedZeroDimTopology := by
    rw [t2Space_congruenceSystemTopology_iff_sInf_eq_bot isCommutingCongruences_theta, eq_bot_iff]
    intro u v huv
    refine RestrictedFiveChainRL.ext (funext fun k ↦ ?_)
    have hm := Setoid.sInf_iff.mp huv (thetaSetoid (k + 1)) ⟨k + 1, rfl⟩
    exact hm.1 k (Nat.lt_succ_self k)
  exact ⟨⟨⟨htopRL, hlin⟩,
    zeroDimensionalSpace_congruenceSystemTopology isCommutingCongruences_theta⟩, ht2⟩

/-- Key witness set `U₀ = {v | thetaSetoid 0 ⊥ v}` open in `restrictedZeroDimTopology`, yet not open
in `filterSystemTopology (isFilterSystem_openFilterSet _ restrictedZeroDimTopology)`. -/
theorem not_isOpen_zeroBlock_in_openFilterTopology :
    IsOpen[restrictedZeroDimTopology]
      {v : RestrictedFiveChainRL | thetaSetoid 0 ⊥ v} ∧
    ¬ IsOpen[filterSystemTopology
        (isFilterSystem_openFilterSet RestrictedFiveChainRL restrictedZeroDimTopology)]
      {v : RestrictedFiveChainRL | thetaSetoid 0 ⊥ v} := by
  let U₀ : Set RestrictedFiveChainRL := {v | thetaSetoid 0 ⊥ v}
  have hopen_U₀ : IsOpen[restrictedZeroDimTopology] U₀ :=
    (isClopen_class_congruenceSystemTopology isCommutingCongruences_theta ⟨0, rfl⟩ ⊥).2
  refine ⟨hopen_U₀, fun hopen_V ↦ ?_⟩
  rw [isOpen_filterSystemTopology_iff] at hopen_V
  obtain ⟨F, hF_open, hcos_sub⟩ := hopen_V ⊥ ((thetaSetoid 0).refl' ⊥)
  obtain ⟨_, ⟨N, rfl⟩, hN_sub⟩ :=
    (isOpen_congruenceSystemTopology_iff isCommutingCongruences_theta).mp hF_open 1 F.one_mem
  let yN : RestrictedFiveChainRL :=
    ⟨fun k ↦ if k = N then ⟨1⟩ else ⟨0⟩,
      ⟨N + 1, fun k hk ↦ by
        have hne : k ≠ N := by omega
        simp [hne]⟩⟩
  have hyN_cos : yN ∈ F.coset ⊥ := by
    rw [RLFilter.mem_coset_iff]
    apply hN_sub
    have hval₀ : (1 : FiveChainRL) = ((⊥ : FiveChainRL) ⇨ ⟨0⟩) * ((⟨0⟩ : FiveChainRL) ⇨ ⊥) := by
      decide
    have hblk₁ : FiveChainRL.tailBlock (1 : FiveChainRL) =
        FiveChainRL.tailBlock (((⊥ : FiveChainRL) ⇨ ⟨1⟩) * ((⟨1⟩ : FiveChainRL) ⇨ ⊥)) := by
      decide
    have hblk₀ : FiveChainRL.tailBlock (1 : FiveChainRL) =
        FiveChainRL.tailBlock (((⊥ : FiveChainRL) ⇨ ⟨0⟩) * ((⟨0⟩ : FiveChainRL) ⇨ ⊥)) := by
      decide
    refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · have hne : k ≠ N := by omega
      have hyk : yN.seq k = ⟨0⟩ := by simp [yN, hne]
      rw [one_seq, mul_seq, himp_seq, himp_seq, bot_seq, hyk]
      exact hval₀
    · by_cases hkn : k = N
      · have hyk : yN.seq k = ⟨1⟩ := by simp [yN, hkn]
        rw [one_seq, mul_seq, himp_seq, himp_seq, bot_seq, hyk]
        exact hblk₁
      · have hyk : yN.seq k = ⟨0⟩ := by simp [yN, hkn]
        rw [one_seq, mul_seq, himp_seq, himp_seq, bot_seq, hyk]
        exact hblk₀
  have hyN_U₀ : yN ∈ U₀ := hcos_sub hyN_cos
  have hblk := hyN_U₀.2 N (Nat.zero_le N)
  simp only [bot_seq, yN, ite_true] at hblk
  exact absurd hblk (by decide)

end RestrictedFiveChainRL

/-- Non-vacuity of the standing hypotheses for Theorems `\label{7.12}`, `\label{7.13}` and
Corollaries `\label{7.14}`, `\label{7.15}`: `(RestrictedFiveChainRL, restrictedZeroDimTopology)` is
a nontrivial Hausdorff zero-dimensional linear topological residuated lattice. -/
theorem zeroDimLinear_counterexample_nonvacuous :
    Nontrivial RestrictedFiveChainRL ∧
    @IsZeroDimLinearTopologicalRL RestrictedFiveChainRL _
      RestrictedFiveChainRL.restrictedZeroDimTopology ∧
    @T2Space RestrictedFiveChainRL RestrictedFiveChainRL.restrictedZeroDimTopology :=
  ⟨⟨⊥, ⊤, fun h ↦ by
      have h0 := congrArg (fun u : RestrictedFiveChainRL ↦ (u.seq 0).val) h
      exact absurd h0 (by decide)⟩,
    RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.1,
    RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.2⟩

/-- Disproof of Theorem `\label{7.12}` (`main.tex:735-737`, `arXiv:2302.11333v1`): not every
zero-dimensional linear topological residuated lattice `(L, 𝒰)` equals the supremum
`⨅ F ∈ X_𝒰, 𝒯_F` of the simple filter topologies of its open filters. -/
theorem not_thm_5_1_zeroDimLinear_eq_sup_simple :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        (𝒰 : TopologicalSpace L),
        @IsZeroDimLinearTopologicalRL L _ 𝒰 →
        𝒰 = ⨅ F : openFilterSet L 𝒰, simpleFilterTopology F.1) := by
  intro hall
  let τ := RestrictedFiveChainRL.restrictedZeroDimTopology
  have heq := hall RestrictedFiveChainRL τ
    RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.1
  have hsup_eq : (⨅ F : openFilterSet RestrictedFiveChainRL τ, simpleFilterTopology F.1) =
      filterSystemTopology (isFilterSystem_openFilterSet RestrictedFiveChainRL τ) := by
    rw [filterSystemTopology_def, congruenceSystemTopology_eq_iInf]
    refine le_antisymm (le_iInf fun θ ↦ ?_) (le_iInf fun F ↦ ?_)
    · rcases θ.2 with ⟨F, hF, hθ⟩
      rw [← hθ, ← simpleFilterTopology_eq_quotientTopology F]
      exact iInf_le (fun G : openFilterSet RestrictedFiveChainRL τ ↦ simpleFilterTopology G.1)
        ⟨F, hF⟩
    · rw [simpleFilterTopology_eq_quotientTopology F.1]
      exact iInf_le (fun θ : filterSystemSetoidFamily (openFilterSet RestrictedFiveChainRL τ) ↦
        θ.1.quotientTopology) ⟨F.1.toCon.isLatticeCongruence.toSetoid, F.1, F.2, rfl⟩
  rw [hsup_eq] at heq
  obtain ⟨ho₁, ho₂⟩ := RestrictedFiveChainRL.not_isOpen_zeroBlock_in_openFilterTopology
  exact ho₂ (heq ▸ ho₁)

/-- Disproof of Theorem `\label{7.13}` (`main.tex:762-763`, `arXiv:2302.11333v1`): for a
zero-dimensional linear topological residuated lattice `(L, 𝒰)` with filter-respecting basis `β`,
the topology `𝒱` induced by finite intersections `Y` of `{B ∈ β | 1 ∈ B}` need not be finer than
`𝒰` (`𝒱 ≤ 𝒰` fails). -/
theorem not_thm_5_3_induced_finer_than_zeroDimLinear :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        (𝒰 : TopologicalSpace L),
        @IsZeroDimLinearTopologicalRL L _ 𝒰 →
        ∃ (β : Set (Set L)) (_ : @TopologicalSpace.IsTopologicalBasis L 𝒰 β)
          (_ : ∀ B ∈ β, (1 : L) ∈ B → IsMultiplicativeOneFilter B)
          (Y : Set (RLFilter L)) (hY : IsFilterSystem Y),
          (∀ F ∈ Y, ∃ S : Finset {B : Set L // B ∈ β ∧ (1 : L) ∈ B},
            (F : Set L) = ⋂ b ∈ S, b.1) ∧
          filterSystemTopology hY ≤ 𝒰) := by
  intro hall
  let τ := RestrictedFiveChainRL.restrictedZeroDimTopology
  obtain ⟨β, hβ, hfil, Y, hY, hY_inter, hle⟩ := hall RestrictedFiveChainRL τ
    RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.1
  have hY_open : Y ⊆ openFilterSet RestrictedFiveChainRL τ := by
    intro F hFY
    obtain ⟨S, hSF⟩ := hY_inter F hFY
    rw [mem_openFilterSet_iff, hSF]
    exact @isOpen_biInter_finset _ _ τ S _ fun b _ ↦ hβ.isOpen b.2.1
  have hV_coarse : filterSystemTopology
      (isFilterSystem_openFilterSet RestrictedFiveChainRL τ) ≤ filterSystemTopology hY := by
    intro U hU
    rw [isOpen_filterSystemTopology_iff] at hU ⊢
    intro x hxU
    obtain ⟨F, hFY, hsub⟩ := hU x hxU
    exact ⟨F, hY_open hFY, hsub⟩
  obtain ⟨ho₁, ho₂⟩ := RestrictedFiveChainRL.not_isOpen_zeroBlock_in_openFilterTopology
  exact ho₂ ((hV_coarse.trans hle) _ ho₁)

/-- Disproof of Corollary `\label{7.14}` (`main.tex:769-771`, `arXiv:2302.11333v1`): two distinct
zero-dimensional linear topological residuated lattices on the same underlying algebra can share the
exact same neighborhood filter at `1`. -/
theorem not_cor_5_4_zeroDimLinear_determined_by_nhds_one :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        (τ₁ τ₂ : TopologicalSpace L),
        @IsZeroDimLinearTopologicalRL L _ τ₁ →
        @IsZeroDimLinearTopologicalRL L _ τ₂ →
        @nhds L τ₁ 1 = @nhds L τ₂ 1 → τ₁ = τ₂) := by
  intro hall
  let τ₁ := RestrictedFiveChainRL.restrictedZeroDimTopology
  let hsys := isFilterSystem_openFilterSet RestrictedFiveChainRL τ₁
  have hzd₁ := RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.1
  have hzd₂ := isZeroDimLinearTopologicalRL_filterSystemTopology hsys
  have hnhds : @nhds RestrictedFiveChainRL τ₁ 1 =
      @nhds RestrictedFiveChainRL (filterSystemTopology hsys) 1 := by
    ext U
    rw [(@hasBasis_nhds_one_openFilterSet RestrictedFiveChainRL _ τ₁ hzd₁.1.2).mem_iff,
      mem_nhds_filterSystemTopology_iff hsys]
    exact ⟨fun ⟨F, hF, hFU⟩ ↦ ⟨F, hF, by rwa [F.one_coset]⟩,
      fun ⟨F, hF, hFU⟩ ↦ ⟨F, hF, by rwa [F.one_coset] at hFU⟩⟩
  have heq := hall RestrictedFiveChainRL τ₁ (filterSystemTopology hsys) hzd₁ hzd₂ hnhds
  obtain ⟨ho₁, ho₂⟩ := RestrictedFiveChainRL.not_isOpen_zeroBlock_in_openFilterTopology
  exact ho₂ (heq ▸ ho₁)

/-- Disproof of Corollary `\label{7.15}` (`main.tex:778-780`, `arXiv:2302.11333v1`): there exists a
zero-dimensional linear topological residuated lattice `(L, 𝒰)` that is not equal to
`filterSystemTopology hℱ` for any system of filters `ℱ` on `L`. -/
theorem not_cor_5_5_zeroDimLinear_eq_filterSystemTopology :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
        (𝒰 : TopologicalSpace L),
        @IsZeroDimLinearTopologicalRL L _ 𝒰 →
        ∃ (ℱ : Set (RLFilter L)) (hℱ : IsFilterSystem ℱ), 𝒰 = filterSystemTopology hℱ) := by
  intro hall
  let τ := RestrictedFiveChainRL.restrictedZeroDimTopology
  obtain ⟨ℱ, hℱ, heq⟩ := hall RestrictedFiveChainRL τ
    RestrictedFiveChainRL.isZeroDimLinearTopologicalRL_restricted.1
  have hsub : ℱ ⊆ openFilterSet RestrictedFiveChainRL τ := by
    intro F hF
    rw [mem_openFilterSet_iff, heq, ← F.one_coset]
    exact (isClopen_coset_filterSystemTopology hℱ hF 1).2
  have hcoarse : filterSystemTopology (isFilterSystem_openFilterSet RestrictedFiveChainRL τ) ≤
      filterSystemTopology hℱ := by
    intro U hU
    rw [isOpen_filterSystemTopology_iff] at hU ⊢
    intro x hxU
    obtain ⟨F, hF, hcos⟩ := hU x hxU
    exact ⟨F, hsub hF, hcos⟩
  obtain ⟨ho₁, ho₂⟩ := RestrictedFiveChainRL.not_isOpen_zeroBlock_in_openFilterTopology
  exact ho₂ (hcoarse _ (heq ▸ ho₁))

end RestrictedProductCounterexample

section ZLTRLCardinalityAndDCC

/-- Type `ZLTRL(L)` of all zero-dimensional linear topological residuated-lattice topologies on `L`
(`main.tex:815`). -/
def ZLTRL (L : Type*) [CommResiduatedLattice L] : Type _ :=
  {τ : TopologicalSpace L // @IsZeroDimLinearTopologicalRL L _ τ}

/-- Partial order on `ZLTRL L` ordered by inclusion of open-set families (`τ₁ ⊆ τ₂`, i.e., `τ₂` is
finer/larger than `τ₁`, so discrete `⊥` is `⊤` in `ZLTRL L`). -/
instance instPartialOrderZLTRL {L : Type*} [CommResiduatedLattice L] : PartialOrder (ZLTRL L) :=
  PartialOrder.lift (fun τ : ZLTRL L ↦ OrderDual.toDual τ.1) fun _ _ h ↦
    Subtype.ext (OrderDual.toDual.injective h)

@[simp]
lemma zltrl_le_iff {L : Type*} [CommResiduatedLattice L] {τ₁ τ₂ : ZLTRL L} :
    τ₁ ≤ τ₂ ↔ τ₂.1 ≤ τ₁.1 := Iff.rfl

/-- Canonical embedding `φ : RLFilter L → ZLTRL L` sending `F` to `simpleFilterTopology F`
(`main.tex:825`). -/
def simpleZLTRLMap (L : Type*) [CommResiduatedLattice L] [IsIntegralResiduated L]
    (F : RLFilter L) : ZLTRL L :=
  ⟨simpleFilterTopology F, isZeroDimLinearTopologicalRL_filterSystemTopology
    (isFilterSystem_singleton F)⟩

@[simp]
lemma simpleZLTRLMap_val (L : Type*) [CommResiduatedLattice L] [IsIntegralResiduated L]
    (F : RLFilter L) :
    (simpleZLTRLMap L F).1 = simpleFilterTopology F := rfl

/-- `simpleZLTRLMap L` is injective on every integral commutative residuated lattice
(`main.tex:825`). -/
theorem simpleZLTRLMap_injective (L : Type*) [CommResiduatedLattice L] [IsIntegralResiduated L] :
    Function.Injective (simpleZLTRLMap L) := by
  intro F G heq
  have htop : simpleFilterTopology F = simpleFilterTopology G := congrArg Subtype.val heq
  have hFG : F ≤ G := by
    rw [← isOpen_filter_simpleFilterTopology_iff, htop]
    exact isOpen_filter_simpleFilterTopology_iff.mpr le_rfl
  have hGF : G ≤ F := by
    rw [← isOpen_filter_simpleFilterTopology_iff, ← htop]
    exact isOpen_filter_simpleFilterTopology_iff.mpr le_rfl
  exact le_antisymm hFG hGF

/-- Order-reversing property of `simpleZLTRLMap L`:
`F ≤ G ↔ simpleZLTRLMap L G ≤ simpleZLTRLMap L F`. -/
theorem simpleZLTRLMap_le_iff {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
    {F G : RLFilter L} :
    simpleZLTRLMap L G ≤ simpleZLTRLMap L F ↔ F ≤ G := by
  rw [zltrl_le_iff]
  refine ⟨fun h ↦ ?_, fun hle U hU ↦ ?_⟩
  · have ho : IsOpen[simpleFilterTopology G] (G : Set L) :=
      isOpen_filter_simpleFilterTopology_iff.mpr le_rfl
    exact isOpen_filter_simpleFilterTopology_iff.mp (h _ ho)
  · change IsOpen[simpleFilterTopology G] U at hU
    change IsOpen[simpleFilterTopology F] U
    rw [isOpen_simpleFilterTopology_iff] at hU ⊢
    exact fun x hxU ↦ (RLFilter.coset_mono hle x).trans (hU x hxU)

/-- Repaired bijective form of Theorem `\label{7.16}` (`main.tex:820-828`): `simpleZLTRLMap L` is
surjective (hence an order anti-isomorphism `(RLFilter L)ᵒᵈ ≃o ZLTRL L`) if and only if `L`
satisfies the descending chain condition on filters. -/
theorem thm_5_9_dcc_iff_surjective_simpleZLTRLMap (L : Type*) [CommResiduatedLattice L]
    [IsIntegralResiduated L] :
    Function.Surjective (simpleZLTRLMap L) ↔ SatisfiesFilterDCC L := by
  have h13 := (prop_4_3_dcc_tfae L).out 1 3
  constructor
  · intro hsurj
    refine h13.mpr fun ℱ hℱ ↦ ?_
    obtain ⟨G, hG⟩ := hsurj ⟨filterSystemTopology hℱ,
      isZeroDimLinearTopologicalRL_filterSystemTopology hℱ⟩
    have htop_eq : simpleFilterTopology G = filterSystemTopology hℱ := congrArg Subtype.val hG
    have hG_open : IsOpen[filterSystemTopology hℱ] (G : Set L) := by
      rw [← htop_eq]
      exact isOpen_filter_simpleFilterTopology_iff.mpr le_rfl
    obtain ⟨F, hF_mem, hFG⟩ := (isOpen_filterSystemTopology_iff hℱ).mp hG_open 1 G.one_mem
    rw [F.one_coset] at hFG
    have hGF : ∀ H ∈ ℱ, G ≤ H := fun H hH ↦ by
      have hH_open : IsOpen[simpleFilterTopology G] (H : Set L) := by
        rw [htop_eq, ← H.one_coset]
        exact (isClopen_coset_filterSystemTopology hℱ hH 1).2
      exact isOpen_filter_simpleFilterTopology_iff.mp hH_open
    have hGF_eq : G = F := le_antisymm (hGF F hF_mem) hFG
    exact ⟨G, hGF_eq ▸ hF_mem, hGF⟩
  · intro hdcc ⟨τ, hzd⟩
    obtain ⟨F₀, hleast⟩ := h13.mp hdcc
      (openFilterSet L τ) (isFilterSystem_openFilterSet L τ)
    refine ⟨F₀, Subtype.ext ?_⟩
    exact (eq_simpleFilterTopology_of_isLeast_openFilterSet hzd hleast).symm

/-- Valid forward implication of Theorem `\label{7.16}` (`main.tex:820-826`): if `L` satisfies
`DCC`, then `RLFilter L` and `ZLTRL L` are equipotent (`Nonempty (RLFilter L ≃ ZLTRL L)`). -/
theorem thm_5_9_card_eq_of_dcc (L : Type*) [CommResiduatedLattice L]
    [IsIntegralResiduated L] (hdcc : SatisfiesFilterDCC L) :
    Nonempty (RLFilter L ≃ ZLTRL L) :=
  ⟨Equiv.ofBijective (simpleZLTRLMap L)
    ⟨simpleZLTRLMap_injective L, (thm_5_9_dcc_iff_surjective_simpleZLTRLMap L).mpr hdcc⟩⟩

/-- Cardinal-equality form of Theorem `\label{7.16}` (`main.tex:820-826`): if `L` satisfies
`DCC`, then `Cardinal.mk (RLFilter L) = Cardinal.mk (ZLTRL L)`. -/
theorem thm_5_9_cardinal_eq_of_dcc (L : Type*) [CommResiduatedLattice L]
    [IsIntegralResiduated L] (hdcc : SatisfiesFilterDCC L) :
    Cardinal.mk (RLFilter L) = Cardinal.mk (ZLTRL L) :=
  Cardinal.eq.mpr (thm_5_9_card_eq_of_dcc L hdcc)

/-- Explicit bijection `Option ℕ ≃ RLFilter (Godel (WithTop ℕ))` classifying all filters on
`Godel (WithTop ℕ)`. -/
noncomputable def godelWithTopNatFilterEquiv :
    Option ℕ ≃ RLFilter (Godel (WithTop ℕ)) := by
  classical
  refine
    { toFun := fun o ↦ match o with
        | none => ⊥
        | some n => godelUpperFilter (n : WithTop ℕ)
      invFun := fun F ↦
        if h : ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈ F then
          some (Nat.find h)
        else
          none
      left_inv := fun o ↦ ?_
      right_inv := fun F ↦ ?_ }
  · cases o with
    | none =>
      have hnot : ¬ ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈
          (⊥ : RLFilter (Godel (WithTop ℕ))) := by
        rintro ⟨n, hn⟩
        have heq := RLFilter.mem_bot_iff_eq_one.mp hn
        exact WithTop.coe_ne_top (congrArg Godel.val heq)
      simp [hnot]
    | some m =>
      have hex : ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈
          godelUpperFilter (m : WithTop ℕ) :=
        ⟨m, mem_godelUpperFilter_iff.mpr le_rfl⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      refine le_antisymm (Nat.find_min' hex (mem_godelUpperFilter_iff.mpr le_rfl)) ?_
      exact WithTop.coe_le_coe.mp (mem_godelUpperFilter_iff.mp (Nat.find_spec hex))
  · by_cases hex : ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈ F
    · simp only [hex, ↓reduceDIte]
      ext ⟨x⟩
      rw [mem_godelUpperFilter_iff]
      cases x with
      | top => exact ⟨fun _ ↦ F.one_mem, fun _ ↦ le_top⟩
      | coe k =>
        exact ⟨fun hle ↦ F.mem_of_le (Nat.find_spec hex) hle,
          fun hkF ↦ WithTop.coe_le_coe.mpr (Nat.find_min' hex hkF)⟩
    · simp only [hex, ↓reduceDIte]
      push Not at hex
      refine RLFilter.ext fun ⟨x⟩ ↦ ?_
      rw [RLFilter.mem_bot_iff_eq_one]
      cases x with
      | top => exact ⟨fun _ ↦ F.one_mem, fun _ ↦ rfl⟩
      | coe k =>
        exact ⟨fun h ↦ absurd (congrArg Godel.val h) WithTop.coe_ne_top,
          fun hkF ↦ (hex k hkF).elim⟩

/-- Classification of filters on `Godel (WithTop ℕ)`: every filter is either `⊥` or
`godelUpperFilter n` for some `n : ℕ`. -/
theorem eq_bot_or_exists_nat_godelUpperFilter (F : RLFilter (Godel (WithTop ℕ))) :
    F = ⊥ ∨ ∃ n : ℕ, F = godelUpperFilter (n : WithTop ℕ) := by
  by_cases hex : ∃ n : ℕ, (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈ F
  · classical
    refine Or.inr ⟨Nat.find hex, RLFilter.ext fun ⟨x⟩ ↦ ?_⟩
    rw [mem_godelUpperFilter_iff]
    cases x with
    | top => exact ⟨fun _ ↦ le_top, fun _ ↦ F.one_mem⟩
    | coe k =>
      exact ⟨fun hkF ↦ WithTop.coe_le_coe.mpr (Nat.find_min' hex hkF),
        fun hle ↦ F.mem_of_le (Nat.find_spec hex) hle⟩
  · push Not at hex
    refine Or.inl (RLFilter.ext fun ⟨x⟩ ↦ ?_)
    rw [RLFilter.mem_bot_iff_eq_one]
    cases x with
    | top => exact ⟨fun _ ↦ rfl, fun _ ↦ F.one_mem⟩
    | coe k =>
      exact ⟨fun hkF ↦ (hex k hkF).elim,
        fun h ↦ absurd (congrArg Godel.val h) WithTop.coe_ne_top⟩

/-- `ℱ(Godel (WithTop ℕ)) \ {{1}}` is a global system of filters. -/
theorem isGlobalFilterSystem_godelWithTopNat :
    IsGlobalFilterSystem (Godel (WithTop ℕ)) := by
  refine ⟨⟨⊤, RLFilter.isProper_bot.symm⟩, fun F₁ h₁ F₂ h₂ ↦ ?_⟩
  obtain ⟨n₁, rfl⟩ := (eq_bot_or_exists_nat_godelUpperFilter F₁).resolve_left h₁
  obtain ⟨n₂, rfl⟩ := (eq_bot_or_exists_nat_godelUpperFilter F₂).resolve_left h₂
  let K := godelUpperFilter ((max n₁ n₂ : ℕ) : WithTop ℕ)
  have hK_ne : K ≠ ⊥ := fun hb ↦ by
    have hm : (⟨((max n₁ n₂ : ℕ) : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈
        (⊥ : RLFilter (Godel (WithTop ℕ))) :=
      hb ▸ mem_godelUpperFilter_iff.mpr le_rfl
    exact WithTop.coe_ne_top (congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hm))
  exact ⟨K, hK_ne,
    fun x hx ↦ (WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)).trans hx,
    fun x hx ↦ (WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)).trans hx⟩

/-- Standing-hypothesis non-vacuity for Theorem `\label{7.16}`: `Godel (WithTop ℕ)` is a nontrivial
bounded commutative integral residuated lattice with equipotent `RLFilter` and `ZLTRL`. -/
theorem thm_5_9_hypotheses_nonvacuous :
    Nontrivial (Godel (WithTop ℕ)) ∧
    Nonempty (RLFilter (Godel (WithTop ℕ)) ≃ ZLTRL (Godel (WithTop ℕ))) := by
  let G := Godel (WithTop ℕ)
  have hglob : IsGlobalFilterSystem G := isGlobalFilterSystem_godelWithTopNat
  let τ_inf : ZLTRL G := ⟨filterSystemTopology hglob,
    isZeroDimLinearTopologicalRL_filterSystemTopology hglob⟩
  have hclassify : ∀ z : ZLTRL G, z = τ_inf ∨ ∃ F : RLFilter G, z = simpleZLTRLMap G F := by
    rintro ⟨τ, hzd⟩
    by_cases hbot_open : (⊥ : RLFilter G) ∈ openFilterSet G τ
    · exact Or.inr ⟨⊥, Subtype.ext <| eq_simpleFilterTopology_of_isLeast_openFilterSet hzd
        ⟨hbot_open, fun _ _ ↦ bot_le⟩⟩
    · by_cases hall_nat : ∀ n : ℕ, godelUpperFilter (n : WithTop ℕ) ∈ openFilterSet G τ
      · refine Or.inl (Subtype.ext ?_)
        have hopen_set_eq : openFilterSet G τ = globalNonTrivialFilters G := by
          ext F
          refine ⟨fun hF hFb ↦ hbot_open (hFb ▸ hF), fun hFne ↦ ?_⟩
          obtain ⟨n, rfl⟩ := (eq_bot_or_exists_nat_godelUpperFilter F).resolve_left hFne
          exact hall_nat n
        have hle₁ : τ ≤ filterSystemTopology hglob :=
          le_filterSystemTopology_of_subset_openFilterSet hzd.1.1 hglob hopen_set_eq.symm.subset
        refine le_antisymm hle₁ fun U hU ↦ ?_
        rw [isOpen_filterSystemTopology_iff hglob]
        intro x hxU
        by_cases htop : x.val = ⊤
        · have h1 : x = 1 := Godel.ext htop
          subst h1
          obtain ⟨F, hF_open, hFU⟩ :=
            (@hasBasis_nhds_one_openFilterSet G _ τ hzd.1.2).mem_iff.mp (hU.mem_nhds hxU)
          exact ⟨F, hopen_set_eq ▸ hF_open, by rwa [F.one_coset]⟩
        · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
          have hx : x.val = (k : WithTop ℕ) := hk.symm
          let Fk := godelUpperFilter ((k + 1 : ℕ) : WithTop ℕ)
          have hFk_mem : Fk ∈ globalNonTrivialFilters G := fun hb ↦ by
            have hm : (⟨((k + 1 : ℕ) : WithTop ℕ)⟩ : G) ∈ (⊥ : RLFilter G) :=
              hb ▸ mem_godelUpperFilter_iff.mpr le_rfl
            exact WithTop.coe_ne_top (congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hm))
          refine ⟨Fk, hFk_mem, fun y hy ↦ ?_⟩
          rw [RLFilter.mem_coset_iff, mem_godelUpperFilter_iff] at hy
          have hy_eq : y = x := by
            by_contra hyx
            rcases lt_or_gt_of_ne hyx with hlt | hgt
            · have hlt' : y.val < x.val := hlt
              have hnot : ¬ x.val ≤ y.val := not_le_of_gt hlt'
              have hval : ((x ⇨ y) * (y ⇨ x)).val ≤ y.val := by
                rw [Godel.val_mul]
                refine inf_le_left.trans ?_
                rw [Godel.val_himp]
                simp only [hnot, ↓reduceIte, le_rfl]
              have hyk : y.val < (k : WithTop ℕ) := hx ▸ hlt'
              have hbad : ((k + 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ) :=
                lt_of_le_of_lt (hy.trans hval) hyk
              exact absurd (Nat.cast_lt.mp hbad) (by omega)
            · have hgt' : x.val < y.val := hgt
              have hnot : ¬ y.val ≤ x.val := not_le_of_gt hgt'
              have hval : ((x ⇨ y) * (y ⇨ x)).val ≤ (k : WithTop ℕ) := by
                rw [Godel.val_mul]
                refine inf_le_right.trans ?_
                rw [Godel.val_himp]
                simp only [hnot, ↓reduceIte]
                rw [hx]
              have hbad : ((k + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) := hy.trans hval
              exact absurd (Nat.cast_le.mp hbad) (by omega)
          rwa [hy_eq]
      · push Not at hall_nat
        classical
        let m := Nat.find hall_nat
        have hm_not : godelUpperFilter (m : WithTop ℕ) ∉ openFilterSet G τ := Nat.find_spec hall_nat
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          have htop_eq : godelUpperFilter ((0 : ℕ) : WithTop ℕ) = ⊤ := by
            ext ⟨y⟩; cases y <;> simp [mem_godelUpperFilter_iff]
          rw [hm_eq, htop_eq] at hm_not
          exact hm_not (@isOpen_univ G τ)
        let k := m - 1
        have hk_lt : k < m := by omega
        have hk_open : godelUpperFilter (k : WithTop ℕ) ∈ openFilterSet G τ :=
          by_contra fun hnk ↦ Nat.lt_irrefl k (hk_lt.trans_le (Nat.find_min' hall_nat hnk))
        have hleast : IsLeast (openFilterSet G τ) (godelUpperFilter (k : WithTop ℕ)) := by
          refine ⟨hk_open, fun F hF_open ↦ ?_⟩
          rcases eq_bot_or_exists_nat_godelUpperFilter F with rfl | ⟨j, rfl⟩
          · exact (hbot_open hF_open).elim
          · have hjm : j < m := by
              by_contra hge
              have hmj : m ≤ j := not_lt.mp hge
              have hm_le_F : godelUpperFilter (j : WithTop ℕ) ≤
                  godelUpperFilter (m : WithTop ℕ) :=
                fun x hx ↦ (WithTop.coe_le_coe.mpr hmj).trans hx
              have hup : IsOpen[τ] (godelUpperFilter (m : WithTop ℕ) : Set G) := by
                have heq_u : (godelUpperFilter (m : WithTop ℕ) : Set G) =
                    ⋃ x ∈ godelUpperFilter (m : WithTop ℕ),
                      (godelUpperFilter (j : WithTop ℕ)).coset x := by
                  ext z
                  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
                  refine ⟨fun hz ↦ ⟨z, hz, (godelUpperFilter (j : WithTop ℕ)).self_mem_coset z⟩,
                    fun ⟨x, hx, hzx⟩ ↦ ?_⟩
                  have hzx' : z ∈ (godelUpperFilter (m : WithTop ℕ)).coset x :=
                    RLFilter.coset_mono hm_le_F x hzx
                  exact (godelUpperFilter (m : WithTop ℕ)).mem_of_le
                    ((godelUpperFilter (m : WithTop ℕ)).mul_mem hx
                      (RLFilter.mem_coset_iff.mp hzx')) <| by
                    calc x * ((x ⇨ z) * (z ⇨ x))
                        ≤ x * (x ⇨ z) := CommResiduatedLattice.mul_le_mul le_rfl
                          (CommResiduatedLattice.mul_le_left _ _)
                      _ ≤ z := CommResiduatedLattice.mul_himp_le x z
                rw [heq_u]
                exact @isOpen_biUnion G G τ _ _ fun x _ ↦
                  (hzd.1.1.isOpen_filter_iff_forall_coset _).mp hF_open x
              exact hm_not hup
            have hjk : j ≤ k := by omega
            intro x hx
            exact mem_godelUpperFilter_iff.mpr
              ((WithTop.coe_le_coe.mpr hjk).trans (mem_godelUpperFilter_iff.mp hx))
        exact Or.inr ⟨godelUpperFilter (k : WithTop ℕ), Subtype.ext <|
          eq_simpleFilterTopology_of_isLeast_openFilterSet hzd hleast⟩
  have hnot_simple : ∀ F : RLFilter G, τ_inf ≠ simpleZLTRLMap G F := by
    intro F heq
    have htop_eq : filterSystemTopology hglob = simpleFilterTopology F := congrArg Subtype.val heq
    have hF_open : IsOpen[filterSystemTopology hglob] (F : Set G) := by
      rw [htop_eq]
      exact isOpen_filter_simpleFilterTopology_iff.mpr le_rfl
    obtain ⟨H, hH_ne, hHF⟩ := (isOpen_filterSystemTopology_iff hglob).mp hF_open 1 F.one_mem
    rw [H.one_coset] at hHF
    have hF_ne : F ≠ ⊥ := fun hb ↦ hH_ne (le_bot_iff.mp (hb ▸ hHF))
    obtain ⟨n, rfl⟩ := (eq_bot_or_exists_nat_godelUpperFilter F).resolve_left hF_ne
    let Fn1 := godelUpperFilter ((n + 1 : ℕ) : WithTop ℕ)
    have hFn1_mem : Fn1 ∈ globalNonTrivialFilters G := fun hb ↦ by
      have hm : (⟨((n + 1 : ℕ) : WithTop ℕ)⟩ : G) ∈ (⊥ : RLFilter G) :=
        hb ▸ mem_godelUpperFilter_iff.mpr le_rfl
      exact WithTop.coe_ne_top (congrArg Godel.val (RLFilter.mem_bot_iff_eq_one.mp hm))
    have hFn1_open : IsOpen[simpleFilterTopology (godelUpperFilter (n : WithTop ℕ))]
        (Fn1 : Set G) := by
      rw [← htop_eq, ← Fn1.one_coset]
      exact (isClopen_coset_filterSystemTopology hglob hFn1_mem 1).2
    have hle : godelUpperFilter (n : WithTop ℕ) ≤ Fn1 :=
      isOpen_filter_simpleFilterTopology_iff.mp hFn1_open
    have hn : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) :=
      mem_godelUpperFilter_iff.mp (hle (mem_godelUpperFilter_iff.mpr le_rfl))
    exact absurd (Nat.cast_le.mp hn) (by omega)
  classical
  let eOption : Option (RLFilter G) ≃ ZLTRL G :=
    { toFun := fun o ↦ match o with | none => τ_inf | some F => simpleZLTRLMap G F
      invFun := fun z ↦
        if hz : z = τ_inf then none
        else some (Classical.choose ((hclassify z).resolve_left hz))
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some F =>
          have hne : simpleZLTRLMap G F ≠ τ_inf := (hnot_simple F).symm
          simp only [hne, ↓reduceDIte, Option.some.injEq]
          exact simpleZLTRLMap_injective G
            (Classical.choose_spec ((hclassify (simpleZLTRLMap G F)).resolve_left hne)).symm
      right_inv := fun z ↦ by
        by_cases hz : z = τ_inf
        · simp [hz]
        · simp only [hz, ↓reduceDIte]
          exact (Classical.choose_spec ((hclassify z).resolve_left hz)).symm }
  let stepEquiv : Option (Option ℕ) ≃ Option ℕ :=
    { toFun := fun x ↦ match x with
        | none => none
        | some none => some 0
        | some (some n) => some (n + 1)
      invFun := fun y ↦ match y with
        | none => none
        | some 0 => some none
        | some (n + 1) => some (some n)
      left_inv := fun x ↦ by rcases x with _ | (_ | n) <;> rfl
      right_inv := fun y ↦ by rcases y with _ | (_ | n) <;> rfl }
  exact ⟨inferInstance,
    ⟨godelWithTopNatFilterEquiv.symm.trans <| stepEquiv.symm.trans <|
      (Equiv.optionCongr godelWithTopNatFilterEquiv).trans eOption⟩⟩

/-- Disproof of the cardinal-equality converse of Theorem `\label{7.16}` (`main.tex:820-822`,
`arXiv:2302.11333v1`): `Nonempty (RLFilter L ≃ ZLTRL L)` does not imply `SatisfiesFilterDCC L`
(witnessed by `Godel (WithTop ℕ)`, which has infinite strictly descending filter chain
`godelUpperFilter n`). -/
theorem not_thm_5_9_dcc_of_card_eq :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L],
        Nonempty (RLFilter L ≃ ZLTRL L) → SatisfiesFilterDCC L) := by
  intro hall
  have hdcc := hall (Godel (WithTop ℕ)) thm_5_9_hypotheses_nonvacuous.2
  rw [satisfiesFilterDCC_iff] at hdcc
  refine hdcc ⟨fun n ↦ godelUpperFilter (n : WithTop ℕ), fun n ↦ lt_of_le_of_ne ?_ ?_⟩
  · exact fun x hx ↦ (WithTop.coe_le_coe.mpr (Nat.le_succ n)).trans hx
  · intro heq
    dsimp only at heq
    have hm : (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ)) ∈
        godelUpperFilter ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [heq, mem_godelUpperFilter_iff]
    exact absurd (Nat.cast_le.mp (mem_godelUpperFilter_iff.mp hm)) (by omega)

/-- Disproof of the cardinal-equality converse of Theorem `\label{7.16}` (`main.tex:820-822`,
`arXiv:2302.11333v1`) using `Cardinal.mk`: `Cardinal.mk (RLFilter L) = Cardinal.mk (ZLTRL L)`
does not imply `SatisfiesFilterDCC L`. -/
theorem not_thm_5_9_dcc_of_cardinal_eq :
    ¬ (∀ (L : Type) [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L],
        Cardinal.mk (RLFilter L) = Cardinal.mk (ZLTRL L) → SatisfiesFilterDCC L) := by
  intro hall
  exact not_thm_5_9_dcc_of_card_eq fun L _ _ _ h ↦ hall L (Cardinal.eq.mpr h)

end ZLTRLCardinalityAndDCC

end Papers.arxiv_2302_11333
