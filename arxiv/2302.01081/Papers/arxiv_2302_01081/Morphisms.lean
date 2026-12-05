module

/- Source paper attribution (adapted work):
   Author: Amartya Goswami.
   Title: "$k$-spaces of non-domain-valued geometric points", arXiv:2302.01081 (v1),
   https://arxiv.org/abs/2302.01081v1 (Applied General Topology 25(2) (2024), 375-383).
   Copyright © 2023 Amartya Goswami. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5, Disclaimer of Warranties).
   Adaptation: this Lean 4 module is an AI-generated formalization adapted and modified from
   the source paper; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Papers.arxiv_2302_01081.Defs
public import Papers.arxiv_2302_01081.Topology

import PaperLib.Topology.Order.LowerSpectral
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.Ideal

/-!
# Functoriality, Quotients, Localizations, and Zariski Comparison for $k$-Spaces

This module formalizes Proposition 2.12, Corollary 2.13, Remark 2.14, and Section 3 (Conclusion
and Table 2) of Amartya Goswami, *"$k$-spaces of non-domain-valued geometric points"*,
arXiv:2302.01081v1.

For any homomorphism $\phi \colon A \to A'$ of commutative semirings, contracting proper ideals
defines a continuous pullback map `ProperSpectrum.comap φ : ProperSpectrum A' → ProperSpectrum A`
with $(\phi^*)^{-1}(\mathcal{V}(s)) = \mathcal{V}(\phi(s))$ and
$(\phi^*)^{-1}(\mathcal{V}(\mathfrak{a})) = \mathcal{V}(\langle \phi(\mathfrak{a}) \rangle)$.
When $\phi$ is surjective, `ProperSpectrum.comap φ` is a closed topological embedding onto
$\mathcal{V}(\ker \phi)$, yielding a homeomorphism
$\mathrm{Spi}(A/\mathfrak{a}) \simeq_t \mathcal{V}(\mathfrak{a})$. In general, the closure of
$\phi^*(\mathcal{V}(\mathfrak{b}))$ equals $\mathcal{V}(\phi^{-1}(\mathfrak{b}))$, so
$\phi^*(\mathrm{Spi}\,A')$ is dense in $\mathrm{Spi}\,A$ if and only if
$\ker \phi \subseteq \bigcap_{\mathfrak{s} \in \mathrm{Spi}\,A} \mathfrak{s}$ (equivalently
$\ker \phi = \bot$). For a localization $A \to A_S$, the induced map
$\mathrm{Spi}(A_S) \to (\mathrm{Spi}\,A)_S$ is an injective topological embedding onto the
$S$-saturated proper ideals disjoint from $S$, though unlike the Zariski case it need not be a
closed map.

## Main declarations

- `ProperSpectrum.comap`, `ProperSpectrum.comapAlg`,
  `ProperSpectrum.preimage_comap_zeroLocus_set`, `ProperSpectrum.preimage_comap_zeroLocus`,
  `ProperSpectrum.continuous_comap`, `ProperSpectrum.continuous_comapAlg`: pullback maps on proper
  ideal spectra and continuity (Proposition 2.12(1)).
- `ProperSpectrum.range_comap_of_surjective`, `ProperSpectrum.comap_injective_of_surjective`,
  `ProperSpectrum.image_comap_zeroLocus_of_surjective`,
  `ProperSpectrum.isClosedMap_comap_of_surjective`,
  `ProperSpectrum.isClosedEmbedding_comap_of_surjective`,
  `ProperSpectrum.homeomorphZeroLocusKerOfSurjective`,
  `ProperSpectrum.isClosedEmbedding_comapAlg_of_surjective`,
  `ProperSpectrum.homeomorphZeroLocusKerOfSurjectiveAlg`,
  `ProperSpectrum.coe_homeomorphZeroLocusKerOfSurjectiveAlg_apply`: closed-embedding
  homeomorphisms onto `zeroLocus (RingHom.ker φ : Set A)` for surjective ring and `k`-algebra
  homomorphisms (Proposition 2.12(2)).
- `ProperSpectrum.closure_image_comap_zeroLocus`, `ProperSpectrum.closure_range_comap`,
  `ProperSpectrum.denseRange_comap_iff_subset_iInter`,
  `ProperSpectrum.denseRange_comapAlg_iff_subset_iInter`,
  `ProperSpectrum.denseRange_comap_iff_le_vanishingIdeal_univ`,
  `ProperSpectrum.denseRange_comap_iff_ker_eq_bot`: closures of images and dense-range criteria
  (Proposition 2.12(3)).
- `ProperSpectrum.disjointSubmonoidLocus`, `ProperSpectrum.comapLocalization`,
  `ProperSpectrum.comapAlgLocalization`, `ProperSpectrum.coe_comapAlgLocalization`,
  `ProperSpectrum.comapAlgLocalization_def`, `ProperSpectrum.comapLocalization_injective`,
  `ProperSpectrum.comapAlgLocalization_injective`, `ProperSpectrum.continuous_comapLocalization`,
  `ProperSpectrum.continuous_comapAlgLocalization`,
  `ProperSpectrum.isEmbedding_comapLocalization`,
  `ProperSpectrum.isEmbedding_comapAlgLocalization`, `ProperSpectrum.range_comapLocalization`,
  `ProperSpectrum.range_comapAlgLocalization`,
  `ProperSpectrum.not_isClosed_range_comapLocalization_int_poly`,
  `ProperSpectrum.not_isClosedMap_comapLocalization_int_poly`,
  `ProperSpectrum.nonempty_properSpectrum_localization_int_prod`,
  `ProperSpectrum.not_exists_isClosedMap_continuous_injective_localization`: localization
  embedding onto $S$-saturated proper ideals disjoint from $S$ and counterexamples refuting
  closed range and closedness (Proposition 2.12(4)).
- `ProperSpectrum.quotientHomeomorphZeroLocus`: homeomorphism
  `ProperSpectrum (A ⧸ I) ≃ₜ zeroLocus (I : Set A)` (Corollary 2.13).
- `PrimeSpectrum.quotientNilradicalHomeomorph`, `PrimeSpectrum.denseRange_comap_iff`,
  `PrimeSpectrum.denseRange_comap_iff_subset_iInter`: Zariski spectrum comparison under
  nilradical quotient and dense-range criteria (Remark 2.14).
- `ProperSpectrum.isPrime_iff_compl_closed_mul_and_one_mem`,
  `ProperSpectrum.not_compl_mul_closed_zmod_four`, `ProperSpectrum.tableTwoComparison`,
  `ProperSpectrum.tableTwoComparison_zmod_four`: failure of local-ring localization on non-prime
  proper ideals and summary comparison of Zariski spaces and $k$-spaces (Section 3 and Table 2).

## Source correspondence

- Proposition 2.12(1) (`\label{contxr}`, line 294): `ProperSpectrum.comap`,
  `ProperSpectrum.comapAlg`, `ProperSpectrum.preimage_comap_zeroLocus_set`,
  `ProperSpectrum.preimage_comap_zeroLocus`, `ProperSpectrum.continuous_comap`,
  `ProperSpectrum.continuous_comapAlg`.
- Proposition 2.12(2) (`\label{shcs}`, line 296): `ProperSpectrum.range_comap_of_surjective`,
  `ProperSpectrum.comap_injective_of_surjective`,
  `ProperSpectrum.image_comap_zeroLocus_of_surjective`,
  `ProperSpectrum.isClosedMap_comap_of_surjective`,
  `ProperSpectrum.isClosedEmbedding_comap_of_surjective`,
  `ProperSpectrum.homeomorphZeroLocusKerOfSurjective`,
  `ProperSpectrum.isClosedEmbedding_comapAlg_of_surjective`,
  `ProperSpectrum.homeomorphZeroLocusKerOfSurjectiveAlg`,
  `ProperSpectrum.coe_homeomorphZeroLocusKerOfSurjectiveAlg_apply`.
- Proposition 2.12(3) (`\label{imde}`, line 298): `ProperSpectrum.closure_image_comap_zeroLocus`,
  `ProperSpectrum.closure_range_comap`, `ProperSpectrum.denseRange_comap_iff_subset_iInter`,
  `ProperSpectrum.denseRange_comapAlg_iff_subset_iInter`,
  `ProperSpectrum.denseRange_comap_iff_le_vanishingIdeal_univ`,
  `ProperSpectrum.denseRange_comap_iff_ker_eq_bot`.
- Proposition 2.12(4) (`\label{loca}`, line 300): `ProperSpectrum.disjointSubmonoidLocus`,
  `ProperSpectrum.comapLocalization`, `ProperSpectrum.comapAlgLocalization`,
  `ProperSpectrum.coe_comapAlgLocalization`, `ProperSpectrum.comapAlgLocalization_def`,
  `ProperSpectrum.comapLocalization_injective`, `ProperSpectrum.comapAlgLocalization_injective`,
  `ProperSpectrum.continuous_comapLocalization`, `ProperSpectrum.continuous_comapAlgLocalization`,
  `ProperSpectrum.isEmbedding_comapLocalization`,
  `ProperSpectrum.isEmbedding_comapAlgLocalization`, `ProperSpectrum.range_comapLocalization`,
  `ProperSpectrum.range_comapAlgLocalization`,
  `ProperSpectrum.not_isClosed_range_comapLocalization_int_poly`,
  `ProperSpectrum.not_isClosedMap_comapLocalization_int_poly`,
  `ProperSpectrum.nonempty_properSpectrum_localization_int_prod`,
  `ProperSpectrum.not_exists_isClosedMap_continuous_injective_localization`.
- Corollary 2.13 (line 314): `ProperSpectrum.quotientHomeomorphZeroLocus`.
- Remark 2.14 (line 319): `PrimeSpectrum.quotientNilradicalHomeomorph`,
  `PrimeSpectrum.denseRange_comap_iff`, `PrimeSpectrum.denseRange_comap_iff_subset_iInter`.
- Section 3 (`\label{lor}`, lines 323–334) and Table 2 (`\label{tabB}`, lines 335–370):
  `ProperSpectrum.isPrime_iff_compl_closed_mul_and_one_mem`,
  `ProperSpectrum.not_compl_mul_closed_zmod_four`, `ProperSpectrum.tableTwoComparison`,
  `ProperSpectrum.tableTwoComparison_zmod_four`.

## Formalization Notes

In Proposition 2.12(4) (`\label{loca}`, line 300) of arXiv:2302.01081v1, the map
$\phi^* \colon \mathrm{Spi}(A_S) \to (\mathrm{Spi}\,A)_S$ induced by localization at a
multiplicative subset $S$ is stated to be closed as well as continuous and injective. While
$\phi^*$ is indeed continuous, injective, and a topological embedding onto the subset of
$S$-saturated proper ideals in $(\mathrm{Spi}\,A)_S$
(`ProperSpectrum.isEmbedding_comapLocalization`, `ProperSpectrum.range_comapLocalization`), it
need not be a closed map: on `Polynomial ℤ` localized at `Submonoid.powers Polynomial.X`, the
proper ideal `Ideal.span {2 * Polynomial.X}` belongs to `disjointSubmonoidLocus (Polynomial ℤ) S`
and lies in `closure (Set.range (comapLocalization S))` without being $S$-saturated
(`ProperSpectrum.not_isClosed_range_comapLocalization_int_poly`,
`ProperSpectrum.not_isClosedMap_comapLocalization_int_poly`). Moreover, for `ℤ × ℤ` localized
at `nonZeroDivisors (ℤ × ℤ)`, `ProperSpectrum (Localization S)` has three points while
`disjointSubmonoidLocus (ℤ × ℤ) S` is infinite, and no continuous injective map
`ProperSpectrum (Localization S) → disjointSubmonoidLocus (ℤ × ℤ) S` can be a closed map
(`ProperSpectrum.not_exists_isClosedMap_continuous_injective_localization`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01081

open Set TopologicalSpace Topology

/-- `ZMod 4` is nontrivial. -/
local instance instNontrivialZModFourMorphisms : Nontrivial (ZMod 4) :=
  @ZMod.nontrivial 4 ⟨by decide⟩

namespace ProperSpectrum

/-! ### Pullback Map and Continuity (Proposition 2.12(1)) -/

section Pullback

/-- Pullback map $\phi^* \colon \mathrm{Spi}\,A' \to \mathrm{Spi}\,A$ induced by a ring
homomorphism `φ : A →+* A'`, sending a proper ideal `b` of `A'` to `Ideal.comap φ b.asIdeal`. -/
def comap {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A') :
    ProperSpectrum A' → ProperSpectrum A :=
  fun b ↦ ⟨Ideal.comap φ b.asIdeal, fun htop ↦ b.ne_top ((Ideal.eq_top_iff_one b.asIdeal).mpr
    (by simpa [Ideal.mem_comap] using (Ideal.eq_top_iff_one _).mp htop))⟩

/-- Unfolding equation for `ProperSpectrum.comap`. -/
theorem comap_def {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A')
    (b : ProperSpectrum A') :
    comap φ b = ⟨Ideal.comap φ b.asIdeal, fun htop ↦ b.ne_top ((Ideal.eq_top_iff_one b.asIdeal).mpr
      (by simpa [Ideal.mem_comap] using (Ideal.eq_top_iff_one _).mp htop))⟩ :=
  rfl

@[simp]
theorem asIdeal_comap {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A')
    (b : ProperSpectrum A') :
    (comap φ b).asIdeal = Ideal.comap φ b.asIdeal :=
  rfl

@[simp]
theorem comap_id {A : Type*} [CommSemiring A] :
    comap (RingHom.id A) = id := by
  ext b : 1
  exact ProperSpectrum.ext (Ideal.comap_id b.asIdeal)

@[simp]
theorem comap_comp {A A' A'' : Type*} [CommSemiring A] [CommSemiring A'] [CommSemiring A'']
    (φ : A →+* A') (ψ : A' →+* A'') :
    comap (ψ.comp φ) = (comap φ).comp (comap ψ) := by
  ext b : 1
  exact ProperSpectrum.ext (Ideal.comap_comap φ ψ).symm

/-- `ProperSpectrum.comap φ` is monotone with respect to ideal inclusion. -/
theorem monotone_comap {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A') :
    Monotone (comap φ) :=
  fun _ _ h ↦ Ideal.comap_mono h

/-- Pullback map $\phi^* \colon \mathrm{Spi}\,A' \to \mathrm{Spi}\,A$ induced by a
`k`-algebra homomorphism `φ : A →ₐ[k] A'`. -/
def comapAlg {k A A' : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring A']
    [Algebra k A] [Algebra k A'] (φ : A →ₐ[k] A') :
    ProperSpectrum A' → ProperSpectrum A :=
  comap (φ : A →+* A')

/-- Unfolding equation for `ProperSpectrum.comapAlg`. -/
theorem comapAlg_def {k A A' : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring A']
    [Algebra k A] [Algebra k A'] (φ : A →ₐ[k] A') :
    comapAlg φ = comap (φ : A →+* A') :=
  rfl

@[simp]
theorem asIdeal_comapAlg {k A A' : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring A']
    [Algebra k A] [Algebra k A'] (φ : A →ₐ[k] A') (b : ProperSpectrum A') :
    (comapAlg φ b).asIdeal = Ideal.comap (φ : A →+* A') b.asIdeal :=
  rfl

/-- Preimage of a subset zero locus `zeroLocus s` under `ProperSpectrum.comap φ` is
`zeroLocus (φ '' s)`. -/
@[simp]
theorem preimage_comap_zeroLocus_set {A A' : Type*} [CommSemiring A] [CommSemiring A']
    (φ : A →+* A') (s : Set A) :
    comap φ ⁻¹' zeroLocus s = zeroLocus (φ '' s) := by
  ext b
  simp only [mem_preimage, mem_zeroLocus_iff, asIdeal_comap, Ideal.coe_comap, image_subset_iff]

/-- Preimage of an ideal zero locus `zeroLocus (I : Set A)` under `ProperSpectrum.comap φ` is
`zeroLocus ((Ideal.map φ I : Ideal A') : Set A')`. -/
theorem preimage_comap_zeroLocus {A A' : Type*} [CommSemiring A] [CommSemiring A']
    (φ : A →+* A') (I : Ideal A) :
    comap φ ⁻¹' zeroLocus (I : Set A) = zeroLocus ((Ideal.map φ I : Ideal A') : Set A') := by
  rw [preimage_comap_zeroLocus_set, Ideal.map, zeroLocus_span]

/-- **Proposition 2.12(1)**: for every ring homomorphism `φ : A →+* A'`, `ProperSpectrum.comap φ`
is continuous in the $k$-topology. -/
theorem continuous_comap {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A') :
    Continuous (comap φ) := by
  rw [topology_eq_generateFrom_closedSubbasis (A := A),
    topology_eq_generateFrom_closedSubbasis (A := A')]
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨_, ⟨I, rfl⟩, rfl⟩
  rw [preimage_compl, preimage_comap_zeroLocus]
  exact GenerateOpen.basic _
    ⟨zeroLocus ((Ideal.map φ I : Ideal A') : Set A'), zeroLocus_mem_closedSubbasis _, rfl⟩

/-- **Proposition 2.12(1)** (`k`-algebra form): for every `k`-algebra homomorphism
`φ : A →ₐ[k] A'`, `ProperSpectrum.comapAlg φ` is continuous in the $k$-topology. -/
theorem continuous_comapAlg {k A A' : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring A']
    [Algebra k A] [Algebra k A'] (φ : A →ₐ[k] A') :
    Continuous (comapAlg φ) :=
  continuous_comap (φ : A →+* A')

end Pullback

/-! ### Surjective Homomorphisms and Closed Embeddings (Proposition 2.12(2)) -/

section Surjective

/-- For a surjective ring homomorphism `φ : A →+* A'`, the range of `ProperSpectrum.comap φ` is
`zeroLocus (RingHom.ker φ : Set A)`. -/
theorem range_comap_of_surjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) :
    Set.range (comap φ) = zeroLocus (RingHom.ker φ : Set A) := by
  ext P
  simp only [mem_range, mem_zeroLocus_ideal_iff]
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨b, rfl⟩ x hx
    rw [RingHom.mem_ker] at hx
    simp [asIdeal_comap, Ideal.mem_comap, hx]
  · have hcomap_map : Ideal.comap φ (Ideal.map φ P.asIdeal) = P.asIdeal := by
      rw [Ideal.comap_map_of_surjective φ hφ P.asIdeal, ← RingHom.ker_eq_comap_bot,
        sup_of_le_left hker]
    have hne_top : Ideal.map φ P.asIdeal ≠ ⊤ := fun htop ↦
      P.ne_top (by rw [← hcomap_map, htop, Ideal.comap_top])
    exact ⟨⟨Ideal.map φ P.asIdeal, hne_top⟩, ProperSpectrum.ext hcomap_map⟩

/-- For a surjective ring homomorphism `φ : A →+* A'`, `ProperSpectrum.comap φ` is injective. -/
theorem comap_injective_of_surjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) :
    Function.Injective (comap φ) := by
  intro b₁ b₂ h
  have h1 := Ideal.map_comap_of_surjective φ hφ b₁.asIdeal
  have h2 := Ideal.map_comap_of_surjective φ hφ b₂.asIdeal
  rw [← asIdeal_comap φ b₁, h, asIdeal_comap φ b₂] at h1
  exact ProperSpectrum.ext (h1.symm.trans h2)

/-- For a surjective ring homomorphism `φ : A →+* A'` and any ideal `J : Ideal A'`, the direct
image of `zeroLocus (J : Set A')` under `ProperSpectrum.comap φ` equals
`zeroLocus ((Ideal.comap φ J : Ideal A) : Set A)`. -/
theorem image_comap_zeroLocus_of_surjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) (J : Ideal A') :
    comap φ '' zeroLocus (J : Set A') = zeroLocus ((Ideal.comap φ J : Ideal A) : Set A) := by
  ext P
  simp only [mem_image, mem_zeroLocus_ideal_iff]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨b, hb, rfl⟩
    exact Ideal.comap_mono hb
  · have hker : RingHom.ker φ ≤ P.asIdeal :=
      (Ideal.comap_mono (_root_.bot_le : (⊥ : Ideal A') ≤ J)).trans hle
    obtain ⟨b, hb⟩ := (Set.ext_iff.mp (range_comap_of_surjective hφ) P).mpr
      (mem_zeroLocus_ideal_iff.mpr hker)
    refine ⟨b, ?_, hb⟩
    have hmap : Ideal.map φ (Ideal.comap φ J) ≤ Ideal.map φ P.asIdeal := Ideal.map_mono hle
    rw [Ideal.map_comap_of_surjective φ hφ J, ← congrArg asIdeal hb, asIdeal_comap,
      Ideal.map_comap_of_surjective φ hφ b.asIdeal] at hmap
    exact hmap

/-- For a surjective ring homomorphism `φ : A →+* A'`, `ProperSpectrum.comap φ` is a closed
map, proved via the closed-subbasis representation `IsClosed.eq_sInter_sUnion_of_closedSubbasis`. -/
theorem isClosedMap_comap_of_surjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) :
    IsClosedMap (comap φ) := by
  intro K hK
  let ℱ₀ : Set (Set (ProperSpectrum A')) :=
    {W | ∃ ℱ : Set (Set (ProperSpectrum A')),
      ℱ ⊆ closedSubbasis A' ∧ ℱ.Finite ∧ ⋃₀ ℱ = W ∧ K ⊆ W}
  have hK_eq : K = ⋂₀ ℱ₀ :=
    hK.eq_sInter_sUnion_of_closedSubbasis (topology_eq_generateFrom_closedSubbasis A')
  have hℱ₀_ne : ℱ₀.Nonempty := by
    refine ⟨univ, {zeroLocus ((⊥ : Ideal A') : Set A')}, ?_, finite_singleton _, ?_, subset_univ _⟩
    · intro C hC
      rw [mem_singleton_iff.mp hC]
      exact zeroLocus_mem_closedSubbasis ⊥
    · rw [sUnion_singleton, zeroLocus_bot]
  have h_img : comap φ '' K = ⋂ W ∈ ℱ₀, comap φ '' W := by
    rw [hK_eq]
    ext P
    simp only [mem_image, mem_sInter, mem_iInter]
    refine ⟨fun ⟨b, hb, hbp⟩ W hW ↦ ⟨b, hb W hW, hbp⟩, fun hall ↦ ?_⟩
    obtain ⟨W₀, hW₀⟩ := hℱ₀_ne
    obtain ⟨b₀, _, hb₀⟩ := hall W₀ hW₀
    refine ⟨b₀, fun W hW ↦ ?_, hb₀⟩
    obtain ⟨b, hbW, hbp⟩ := hall W hW
    have hb_eq : b = b₀ := comap_injective_of_surjective hφ (hbp.trans hb₀.symm)
    exact hb_eq ▸ hbW
  rw [h_img]
  refine isClosed_biInter fun W ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_eq, _⟩ ↦ ?_
  rw [← hℱ_eq, image_sUnion, sUnion_image]
  refine hℱ_fin.isClosed_biUnion fun C hC ↦ ?_
  have hC_sub : C ∈ closedSubbasis A' := hℱ_sub hC
  obtain ⟨J, rfl⟩ := mem_closedSubbasis_iff.mp hC_sub
  rw [image_comap_zeroLocus_of_surjective hφ J]
  exact isClosed_zeroLocus (Ideal.comap φ J)

/-- For a surjective ring homomorphism `φ : A →+* A'`, `ProperSpectrum.comap φ` is a closed
topological embedding. -/
theorem isClosedEmbedding_comap_of_surjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) :
    Topology.IsClosedEmbedding (comap φ) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_comap φ) (comap_injective_of_surjective hφ) (isClosedMap_comap_of_surjective hφ)

/-- **Proposition 2.12(2)**: for a surjective ring homomorphism `φ : A →+* A'`,
`ProperSpectrum.comap φ` induces a homeomorphism
`ProperSpectrum A' ≃ₜ zeroLocus (RingHom.ker φ : Set A)`. -/
noncomputable def homeomorphZeroLocusKerOfSurjective {A A' : Type*} [CommRing A] [CommRing A']
    {φ : A →+* A'} (hφ : Function.Surjective φ) :
    ProperSpectrum A' ≃ₜ zeroLocus (RingHom.ker φ : Set A) :=
  (isClosedEmbedding_comap_of_surjective hφ).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_of_surjective hφ))

@[simp]
theorem coe_homeomorphZeroLocusKerOfSurjective_apply {A A' : Type*} [CommRing A]
    [CommRing A'] {φ : A →+* A'} (hφ : Function.Surjective φ) (b : ProperSpectrum A') :
    ((homeomorphZeroLocusKerOfSurjective hφ b : zeroLocus (RingHom.ker φ : Set A)) :
      ProperSpectrum A) = comap φ b :=
  rfl

/-- For a surjective `k`-algebra homomorphism `φ : A →ₐ[k] A'`, `ProperSpectrum.comapAlg φ` is a
closed topological embedding. -/
theorem isClosedEmbedding_comapAlg_of_surjective {k A A' : Type*} [CommRing k] [CommRing A]
    [CommRing A'] [Algebra k A] [Algebra k A'] {φ : A →ₐ[k] A'}
    (hφ : Function.Surjective φ) :
    Topology.IsClosedEmbedding (comapAlg φ) :=
  isClosedEmbedding_comap_of_surjective (φ := (φ : A →+* A')) hφ

/-- **Proposition 2.12(2)** (`k`-algebra form): for a surjective `k`-algebra homomorphism
`φ : A →ₐ[k] A'`, `ProperSpectrum.comapAlg φ` induces a homeomorphism
`ProperSpectrum A' ≃ₜ zeroLocus (RingHom.ker (φ : A →+* A') : Set A)`. -/
noncomputable def homeomorphZeroLocusKerOfSurjectiveAlg {k A A' : Type*} [CommRing k]
    [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] {φ : A →ₐ[k] A'}
    (hφ : Function.Surjective φ) :
    ProperSpectrum A' ≃ₜ zeroLocus (RingHom.ker (φ : A →+* A') : Set A) :=
  homeomorphZeroLocusKerOfSurjective (φ := (φ : A →+* A')) hφ

@[simp]
theorem coe_homeomorphZeroLocusKerOfSurjectiveAlg_apply {k A A' : Type*} [CommRing k]
    [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] {φ : A →ₐ[k] A'}
    (hφ : Function.Surjective φ) (b : ProperSpectrum A') :
    ((homeomorphZeroLocusKerOfSurjectiveAlg hφ b :
      zeroLocus (RingHom.ker (φ : A →+* A') : Set A)) : ProperSpectrum A) =
      comapAlg φ b :=
  rfl

end Surjective

/-! ### Image Closures and Dense-Range Criteria (Proposition 2.12(3)) -/

section DenseRange

/-- For any ring homomorphism `φ : A →+* A'` and ideal `J : Ideal A'`, the closure of
`comap φ '' zeroLocus (J : Set A')` in `ProperSpectrum A` equals
`zeroLocus ((Ideal.comap φ J : Ideal A) : Set A)`. -/
theorem closure_image_comap_zeroLocus {A A' : Type*} [CommSemiring A] [CommSemiring A']
    (φ : A →+* A') (J : Ideal A') :
    closure (comap φ '' zeroLocus (J : Set A')) =
      zeroLocus ((Ideal.comap φ J : Ideal A) : Set A) := by
  refine Subset.antisymm ?_ ?_
  · refine (isClosed_zeroLocus (Ideal.comap φ J)).closure_subset_iff.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact mem_zeroLocus_ideal_iff.mpr (Ideal.comap_mono (mem_zeroLocus_ideal_iff.mp hb))
  · by_cases hJ : Ideal.comap φ J = ⊤
    · rw [hJ, zeroLocus_top]
      exact empty_subset _
    · have hJ' : J ≠ ⊤ := fun htop ↦ hJ (by rw [htop, Ideal.comap_top])
      let P₀ : ProperSpectrum A := ⟨Ideal.comap φ J, hJ⟩
      let b₀ : ProperSpectrum A' := ⟨J, hJ'⟩
      have hb₀ : b₀ ∈ zeroLocus (J : Set A') := mem_zeroLocus_ideal_iff.mpr le_rfl
      have hP₀_mem : P₀ ∈ comap φ '' zeroLocus (J : Set A') := ⟨b₀, hb₀, rfl⟩
      have h_eq : zeroLocus ((Ideal.comap φ J : Ideal A) : Set A) =
          closure ({P₀} : Set (ProperSpectrum A)) :=
        (closure_singleton P₀).symm
      rw [h_eq]
      exact closure_mono (singleton_subset_iff.mpr hP₀_mem)

/-- The closure of `Set.range (comap φ)` in `ProperSpectrum A` equals
`zeroLocus (RingHom.ker φ : Set A)`. -/
theorem closure_range_comap {A A' : Type*} [CommSemiring A] [CommSemiring A'] (φ : A →+* A') :
    closure (Set.range (comap φ)) = zeroLocus (RingHom.ker φ : Set A) := by
  have hrange : Set.range (comap φ) = comap φ '' zeroLocus ((⊥ : Ideal A') : Set A') := by
    rw [zeroLocus_bot, image_univ]
  rw [hrange, closure_image_comap_zeroLocus, ← RingHom.ker_eq_comap_bot]

/-- **Proposition 2.12(3)**: `ProperSpectrum.comap φ` has dense range if and only if
`RingHom.ker φ` is contained in the intersection of all proper ideals of `A`. -/
theorem denseRange_comap_iff_subset_iInter {A A' : Type*} [CommSemiring A] [CommSemiring A']
    (φ : A →+* A') :
    DenseRange (comap φ) ↔
      (RingHom.ker φ : Set A) ⊆ ⋂ s : ProperSpectrum A, (s.asIdeal : Set A) := by
  rw [denseRange_iff_closure_range, closure_range_comap]
  refine ⟨fun huniv x hx ↦ mem_iInter.mpr fun s ↦ ?_, fun hsub ↦ eq_univ_of_forall fun s ↦ ?_⟩
  · exact mem_zeroLocus_iff.mp (huniv ▸ mem_univ s) hx
  · exact mem_zeroLocus_iff.mpr fun x hx ↦ mem_iInter.mp (hsub hx) s

/-- **Proposition 2.12(3)** (`k`-algebra form): `ProperSpectrum.comapAlg φ` has dense range if
and only if `RingHom.ker (φ : A →+* A')` is contained in the intersection of all proper ideals
of `A`. -/
theorem denseRange_comapAlg_iff_subset_iInter {k A A' : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring A'] [Algebra k A] [Algebra k A'] (φ : A →ₐ[k] A') :
    DenseRange (comapAlg φ) ↔
      (RingHom.ker (φ : A →+* A') : Set A) ⊆ ⋂ s : ProperSpectrum A, (s.asIdeal : Set A) :=
  denseRange_comap_iff_subset_iInter (φ : A →+* A')

/-- Equivalent formulation of **Proposition 2.12(3)** in terms of `ProperSpectrum.vanishingIdeal`:
`ProperSpectrum.comap φ` has dense range iff `RingHom.ker φ ≤ vanishingIdeal Set.univ`. -/
theorem denseRange_comap_iff_le_vanishingIdeal_univ {A A' : Type*} [CommSemiring A]
    [CommSemiring A'] (φ : A →+* A') :
    DenseRange (comap φ) ↔ RingHom.ker φ ≤ vanishingIdeal (Set.univ : Set (ProperSpectrum A)) := by
  rw [denseRange_iff_closure_range, closure_range_comap, zeroLocus_eq_univ_iff, vanishingIdeal_univ,
    le_bot_iff]

/-- Over any commutative semiring, `ProperSpectrum.comap φ` has dense range if and only if `φ` is
injective (`RingHom.ker φ = ⊥`). -/
theorem denseRange_comap_iff_ker_eq_bot {A A' : Type*} [CommSemiring A] [CommSemiring A']
    (φ : A →+* A') :
    DenseRange (comap φ) ↔ RingHom.ker φ = ⊥ := by
  rw [denseRange_comap_iff_le_vanishingIdeal_univ, vanishingIdeal_univ, le_bot_iff]

end DenseRange

/-! ### Localization Embedding, Saturated Locus, and Counterexample (Proposition 2.12(4)) -/

section Localization

/-- The subspace $(\mathrm{Spi}\,A)_S = \{\mathfrak{s} \in \mathrm{Spi}\,A \mid
\mathfrak{s} \cap S = \emptyset\}$ of proper ideals disjoint from a submonoid `S`. -/
def disjointSubmonoidLocus (A : Type*) [CommSemiring A] (S : Submonoid A) :
    Set (ProperSpectrum A) :=
  {P | Disjoint (P.asIdeal : Set A) (S : Set A)}

/-- Unfolding equation for `ProperSpectrum.disjointSubmonoidLocus`. -/
theorem disjointSubmonoidLocus_def (A : Type*) [CommSemiring A] (S : Submonoid A) :
    disjointSubmonoidLocus A S = {P | Disjoint (P.asIdeal : Set A) (S : Set A)} :=
  rfl

@[simp]
theorem mem_disjointSubmonoidLocus_iff {A : Type*} [CommSemiring A] {S : Submonoid A}
    {P : ProperSpectrum A} :
    P ∈ disjointSubmonoidLocus A S ↔ Disjoint (P.asIdeal : Set A) (S : Set A) :=
  Iff.rfl

/-- Pullback map $\phi^* \colon \mathrm{Spi}(A_S) \to (\mathrm{Spi}\,A)_S$ induced by the canonical
localization map `algebraMap A (Localization S)`. -/
def comapLocalization {A : Type*} [CommRing A] (S : Submonoid A) :
    ProperSpectrum (Localization S) → disjointSubmonoidLocus A S :=
  fun Q ↦ ⟨comap (algebraMap A (Localization S)) Q, by
    rw [mem_disjointSubmonoidLocus_iff, Set.disjoint_left]
    intro x hxP hxS
    have hxQ : algebraMap A (Localization S) x ∈ Q.asIdeal := hxP
    have hunit : IsUnit (algebraMap A (Localization S) x) :=
      IsLocalization.map_units (Localization S) ⟨x, hxS⟩
    exact Q.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hxQ hunit)⟩

/-- Unfolding equation for `ProperSpectrum.comapLocalization`. -/
theorem comapLocalization_def {A : Type*} [CommRing A] (S : Submonoid A)
    (Q : ProperSpectrum (Localization S)) :
    (comapLocalization S Q : ProperSpectrum A) = comap (algebraMap A (Localization S)) Q :=
  rfl

@[simp]
theorem coe_comapLocalization {A : Type*} [CommRing A] (S : Submonoid A)
    (Q : ProperSpectrum (Localization S)) :
    ((comapLocalization S Q : disjointSubmonoidLocus A S) : ProperSpectrum A) =
      comap (algebraMap A (Localization S)) Q :=
  rfl

/-- Pullback map $\phi^* \colon \mathrm{Spi}(A_S) \to (\mathrm{Spi}\,A)_S$ induced by the canonical
`k`-algebra localization map `IsScalarTower.toAlgHom k A (Localization S)`. -/
def comapAlgLocalization {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    ProperSpectrum (Localization S) → disjointSubmonoidLocus A S :=
  fun Q ↦ ⟨comapAlg (IsScalarTower.toAlgHom k A (Localization S)) Q,
    (comapLocalization S Q).2⟩

@[simp]
theorem coe_comapAlgLocalization {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) (Q : ProperSpectrum (Localization S)) :
    ((comapAlgLocalization (k := k) S Q : disjointSubmonoidLocus A S) : ProperSpectrum A) =
      comapAlg (IsScalarTower.toAlgHom k A (Localization S)) Q :=
  rfl

/-- Unfolding equation for `ProperSpectrum.comapAlgLocalization`. -/
theorem comapAlgLocalization_def {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    comapAlgLocalization (k := k) S = comapLocalization S :=
  rfl

/-- `ProperSpectrum.comapLocalization S` is injective. -/
theorem comapLocalization_injective {A : Type*} [CommRing A] (S : Submonoid A) :
    Function.Injective (comapLocalization S) := by
  intro Q₁ Q₂ h
  have hideal : Q₁.asIdeal.under A = Q₂.asIdeal.under A :=
    congrArg (fun x : disjointSubmonoidLocus A S ↦ x.1.asIdeal) h
  have h1 := IsLocalization.map_under S (Localization S) Q₁.asIdeal
  have h2 := IsLocalization.map_under S (Localization S) Q₂.asIdeal
  rw [hideal] at h1
  exact ProperSpectrum.ext (h1.symm.trans h2)

/-- `ProperSpectrum.comapAlgLocalization S` is injective. -/
theorem comapAlgLocalization_injective {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    Function.Injective (comapAlgLocalization (k := k) S) :=
  comapLocalization_injective S

/-- `ProperSpectrum.comapLocalization S` is continuous into the subspace
`disjointSubmonoidLocus A S`. -/
theorem continuous_comapLocalization {A : Type*} [CommRing A] (S : Submonoid A) :
    Continuous (comapLocalization S) :=
  (continuous_comap (algebraMap A (Localization S))).subtype_mk _

/-- `ProperSpectrum.comapAlgLocalization S` is continuous into the subspace
`disjointSubmonoidLocus A S`. -/
theorem continuous_comapAlgLocalization {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    Continuous (comapAlgLocalization (k := k) S) :=
  continuous_comapLocalization S

/-- **Proposition 2.12(4)** (sharp topological statement): `ProperSpectrum.comapLocalization S` is
a topological embedding of `ProperSpectrum (Localization S)` into `disjointSubmonoidLocus A S`. -/
theorem isEmbedding_comapLocalization {A : Type*} [CommRing A] (S : Submonoid A) :
    Topology.IsEmbedding (comapLocalization S) := by
  refine ⟨?_, comapLocalization_injective S⟩
  refine IsInducing.subtypeVal.of_comp_iff.mp ?_
  change IsInducing (comap (algebraMap A (Localization S)))
  let φ := algebraMap A (Localization S)
  refine ⟨le_antisymm (continuous_comap φ).le_induced ?_⟩
  rw [topology_eq_generateFrom_closedSubbasis (A := Localization S)]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨J, rfl⟩, rfl⟩
  have hpre : comap φ ⁻¹' zeroLocus ((Ideal.comap φ J : Ideal A) : Set A) =
      zeroLocus (J : Set (Localization S)) := by
    rw [preimage_comap_zeroLocus]
    exact congrArg (fun I : Ideal (Localization S) ↦ zeroLocus (I : Set (Localization S)))
      (IsLocalization.map_under S (Localization S) J)
  rw [← hpre, ← preimage_compl]
  exact isOpen_induced (isClosed_zeroLocus (Ideal.comap φ J)).isOpen_compl

/-- **Proposition 2.12(4)** (`k`-algebra form): `ProperSpectrum.comapAlgLocalization S` is a
topological embedding of `ProperSpectrum (Localization S)` into `disjointSubmonoidLocus A S`. -/
theorem isEmbedding_comapAlgLocalization {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    Topology.IsEmbedding (comapAlgLocalization (k := k) S) :=
  isEmbedding_comapLocalization S

/-- **Proposition 2.12(4)** (exact range characterization): the range of
`ProperSpectrum.comapLocalization S` consists precisely of those proper ideals in
`disjointSubmonoidLocus A S` that are $S$-saturated. -/
theorem range_comapLocalization {A : Type*} [CommRing A] (S : Submonoid A) :
    Set.range (comapLocalization S) =
      {Q : disjointSubmonoidLocus A S |
        ∀ s ∈ S, ∀ a : A, s * a ∈ Q.1.asIdeal → a ∈ Q.1.asIdeal} := by
  ext Q
  simp only [mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hsat ↦ ?_⟩
  · rintro ⟨P, rfl⟩ s hs a hsa
    have hmul :
        algebraMap A (Localization S) s * algebraMap A (Localization S) a ∈ P.asIdeal := by
      rw [← map_mul]
      exact hsa
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) ⟨s, hs⟩
    have ha : algebraMap A (Localization S) a ∈ P.asIdeal := by
      have hmem := P.asIdeal.mul_mem_left (u⁻¹ : (Localization S)ˣ) hmul
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hmem
    exact ha
  · let P_ideal : Ideal (Localization S) := Ideal.map (algebraMap A (Localization S)) Q.1.asIdeal
    have hcomap : Ideal.comap (algebraMap A (Localization S)) P_ideal = Q.1.asIdeal := by
      refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
      rw [Ideal.mem_comap,
        IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S)] at ha
      obtain ⟨s, hs, hsa⟩ := ha
      exact hsat s hs a hsa
    have hne_top : P_ideal ≠ ⊤ := fun htop ↦
      Q.1.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
    refine ⟨⟨P_ideal, hne_top⟩, Subtype.ext (ProperSpectrum.ext hcomap)⟩

/-- **Proposition 2.12(4)** (`k`-algebra form): the range of
`ProperSpectrum.comapAlgLocalization S` consists precisely of those proper ideals in
`disjointSubmonoidLocus A S` that are $S$-saturated. -/
theorem range_comapAlgLocalization {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Submonoid A) :
    Set.range (comapAlgLocalization (k := k) S) =
      {Q : disjointSubmonoidLocus A S |
        ∀ s ∈ S, ∀ a : A, s * a ∈ Q.1.asIdeal → a ∈ Q.1.asIdeal} :=
  range_comapLocalization S

/-- Counterexample to closed range in Proposition 2.12(4): for `R = Polynomial ℤ` and
`S = Submonoid.powers Polynomial.X`, the range of `comapLocalization S` is not closed in
`disjointSubmonoidLocus (Polynomial ℤ) S`, since the proper ideal
`Ideal.span {2 * Polynomial.X}` belongs to `disjointSubmonoidLocus (Polynomial ℤ) S` and lies
in `closure (Set.range (comapLocalization S))` without being `S`-saturated. -/
theorem not_isClosed_range_comapLocalization_int_poly :
    ¬ IsClosed
      (Set.range (comapLocalization (Submonoid.powers (Polynomial.X : Polynomial ℤ)))) := by
  intro hrange_closed
  let S : Submonoid (Polynomial ℤ) := Submonoid.powers (Polynomial.X : Polynomial ℤ)
  let I₀ : Ideal (Polynomial ℤ) := Ideal.span {(2 : Polynomial ℤ) * Polynomial.X}
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial ℤ) ∈ I₀ := htop ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h1
    have hev := congrArg (Polynomial.eval (0 : ℤ)) hg
    simp at hev
  let Q₀ : ProperSpectrum (Polynomial ℤ) := ⟨I₀, hI₀_ne_top⟩
  have hQ₀_disj : Q₀ ∈ disjointSubmonoidLocus (Polynomial ℤ) S := by
    rw [mem_disjointSubmonoidLocus_iff, Set.disjoint_left]
    intro f hfI hfS
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hfI
    obtain ⟨n, hn⟩ := hfS
    have hev := congrArg (Polynomial.eval (1 : ℤ)) (hn.trans hg)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat] at hev
    omega
  let x₀ : disjointSubmonoidLocus (Polynomial ℤ) S := ⟨Q₀, hQ₀_disj⟩
  have hx₀_not_range : x₀ ∉ Set.range (comapLocalization S) := by
    rw [range_comapLocalization]
    intro hsat
    have hmul : Polynomial.X * (2 : Polynomial ℤ) ∈ I₀ := by
      have hcomm : Polynomial.X * (2 : Polynomial ℤ) = (2 : Polynomial ℤ) * Polynomial.X := by
        ring
      rw [hcomm]
      exact Ideal.mem_span_singleton_self _
    have h2_mem : (2 : Polynomial ℤ) ∈ I₀ :=
      hsat Polynomial.X (Submonoid.mem_powers Polynomial.X) 2 hmul
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h2_mem
    have hev := congrArg (Polynomial.eval (0 : ℤ)) hg
    simp at hev
  have hS_nonZeroDiv : S ≤ nonZeroDivisors (Polynomial ℤ) := by
    intro f hfS
    obtain ⟨n, rfl⟩ := hfS
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n Polynomial.X_ne_zero)
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) (Localization S)) :=
    IsLocalization.injective (Localization S) hS_nonZeroDiv
  have hloc_nontriv : Nontrivial (Localization S) :=
    ⟨⟨0, 1, fun h01 ↦ one_ne_zero (hinj (by simpa using h01.symm))⟩⟩
  have hbot_eq : (comapLocalization S (bot (Localization S)) : ProperSpectrum (Polynomial ℤ)) =
      bot (Polynomial ℤ) := by
    apply ProperSpectrum.ext
    rw [coe_comapLocalization, asIdeal_comap, asIdeal_bot, asIdeal_bot, ← RingHom.ker_eq_comap_bot,
      RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    exact hinj (hx.trans (map_zero _).symm)
  have hx₀_closure : x₀ ∈ closure (Set.range (comapLocalization S)) := by
    have hsub : ({comapLocalization S (bot (Localization S))} :
        Set (disjointSubmonoidLocus (Polynomial ℤ) S)) ⊆ Set.range (comapLocalization S) :=
      singleton_subset_iff.mpr (mem_range_self _)
    refine closure_mono hsub ?_
    rw [closure_subtype, image_singleton, hbot_eq, closure_singleton, asIdeal_bot, zeroLocus_bot]
    exact mem_univ _
  rw [hrange_closed.closure_eq] at hx₀_closure
  exact hx₀_not_range hx₀_closure

/-- Counterexample to closedness in Proposition 2.12(4): for `R = Polynomial ℤ` and
`S = Submonoid.powers Polynomial.X`, the proper ideal `Ideal.span {2 * Polynomial.X}` lies in
`disjointSubmonoidLocus (Polynomial ℤ) S` and in `closure (Set.range (comapLocalization S))`
without being `S`-saturated, so `comapLocalization S` is not a closed map. -/
theorem not_isClosedMap_comapLocalization_int_poly :
    ¬ IsClosedMap (comapLocalization (Submonoid.powers (Polynomial.X : Polynomial ℤ))) := by
  intro hclosed
  exact not_isClosed_range_comapLocalization_int_poly
    (by simpa only [image_univ] using hclosed univ isClosed_univ)

private theorem mem_nonZeroDivisors_intProd_iff (x : ℤ × ℤ) :
    x ∈ nonZeroDivisors (ℤ × ℤ) ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun ⟨hL, _⟩ ↦ ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have hmul : x * (1, 0) = 0 := Prod.ext (by simp [hx1]) (by simp)
    exact one_ne_zero (congrArg Prod.fst (hL (1, 0) hmul))
  · have hmul : x * (0, 1) = 0 := Prod.ext (by simp) (by simp [hx2])
    exact one_ne_zero (congrArg Prod.snd (hL (0, 1) hmul))
  · exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst hy)).resolve_left hx1)
      ((mul_eq_zero.mp (congrArg Prod.snd hy)).resolve_left hx2)
  · exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst hy)).resolve_right hx1)
      ((mul_eq_zero.mp (congrArg Prod.snd hy)).resolve_right hx2)

private theorem algebraMap_intProd_injective :
    Function.Injective
      (algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ)))) :=
  IsLocalization.injective (Localization (nonZeroDivisors (ℤ × ℤ))) le_rfl

private theorem span_intProd_fst_ne_top (n : ℤ) :
    Ideal.span {((n, 0) : ℤ × ℤ)} ≠ ⊤ := by
  intro htop
  obtain ⟨c, hc⟩ :=
    Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : ((1, 1) : ℤ × ℤ) ∈ _)
  have h2 := congrArg Prod.snd hc
  simp at h2

private theorem span_intProd_fst_disjoint (n : ℤ) :
    Disjoint (Ideal.span {((n, 0) : ℤ × ℤ)} : Set (ℤ × ℤ))
      (nonZeroDivisors (ℤ × ℤ) : Set (ℤ × ℤ)) := by
  rw [Set.disjoint_left]
  intro x hxI hxS
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
  rw [SetLike.mem_coe, mem_nonZeroDivisors_intProd_iff] at hxS
  simp at hxS

private theorem intProd_span_fst_ne_of_not_dvd {m n : ℤ} (hndvd : ¬ n ∣ m) :
    Ideal.span {((m, 0) : ℤ × ℤ)} ≠ Ideal.span {((n, 0) : ℤ × ℤ)} := by
  intro heq
  have hmem : ((m, 0) : ℤ × ℤ) ∈ Ideal.span {((n, 0) : ℤ × ℤ)} :=
    heq ▸ Ideal.mem_span_singleton_self ((m, 0) : ℤ × ℤ)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have h1 := congrArg Prod.fst hc
  simp only [Prod.fst_mul] at h1
  exact hndvd ⟨c.1, by rw [mul_comm]; exact h1.symm⟩

private theorem span_intProd_snd_ne_top :
    Ideal.span {((0, 1) : ℤ × ℤ)} ≠ ⊤ := by
  intro htop
  obtain ⟨c, hc⟩ :=
    Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : ((1, 1) : ℤ × ℤ) ∈ _)
  have h1 := congrArg Prod.fst hc
  simp at h1

private theorem span_intProd_snd_disjoint :
    Disjoint (Ideal.span {((0, 1) : ℤ × ℤ)} : Set (ℤ × ℤ))
      (nonZeroDivisors (ℤ × ℤ) : Set (ℤ × ℤ)) := by
  rw [Set.disjoint_left]
  intro x hxI hxS
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
  rw [SetLike.mem_coe, mem_nonZeroDivisors_intProd_iff] at hxS
  simp at hxS

private theorem intProd_ideal_disjoint_nzd_cases {I : Ideal (ℤ × ℤ)}
    (hdisj : Disjoint (I : Set (ℤ × ℤ)) (nonZeroDivisors (ℤ × ℤ) : Set (ℤ × ℤ))) :
    (∀ x ∈ I, x.2 = 0) ∨ (∀ x ∈ I, x.1 = 0) := by
  by_contra! h
  obtain ⟨⟨x₁, hx₁I, hx₁2⟩, ⟨x₂, hx₂I, hx₂1⟩⟩ := h
  have hzI : (0, 1) * x₁ + (1, 0) * x₂ ∈ I :=
    I.add_mem (I.mul_mem_left (0, 1) hx₁I) (I.mul_mem_left (1, 0) hx₂I)
  have hzS : (0, 1) * x₁ + (1, 0) * x₂ ∈ nonZeroDivisors (ℤ × ℤ) := by
    rw [mem_nonZeroDivisors_intProd_iff]
    exact ⟨by simpa using hx₂1, by simpa using hx₁2⟩
  exact Set.disjoint_left.mp hdisj hzI hzS

private theorem intProd_ideal_le_span_fst {I : Ideal (ℤ × ℤ)} (h : ∀ x ∈ I, x.2 = 0) :
    I ≤ Ideal.span {(1, 0)} := by
  intro x hx
  rw [Ideal.mem_span_singleton']
  exact ⟨(x.1, 0), Prod.ext (by simp) (by simp [h x hx])⟩

private theorem intProd_ideal_le_span_snd {I : Ideal (ℤ × ℤ)} (h : ∀ x ∈ I, x.1 = 0) :
    I ≤ Ideal.span {(0, 1)} := by
  intro x hx
  rw [Ideal.mem_span_singleton']
  exact ⟨(0, x.2), Prod.ext (by simp [h x hx]) (by simp)⟩

private theorem intProd_loc_e1_ne_top :
    Ideal.span
      {(algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ))) (1, 0))} ≠ ⊤ := by
  let S := nonZeroDivisors (ℤ × ℤ)
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  intro htop
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : L) ∈ _)
  have hmul0 : φ (1, 0) * φ (0, 1) = 0 := by
    rw [← map_mul]
    exact map_zero φ
  have he2 : φ (0, 1) = 0 := by
    calc φ (0, 1) = 1 * φ (0, 1) := (one_mul _).symm
      _ = (x * φ (1, 0)) * φ (0, 1) := by rw [hx]
      _ = x * (φ (1, 0) * φ (0, 1)) := mul_assoc _ _ _
      _ = 0 := by rw [hmul0, mul_zero]
  have h01 := algebraMap_intProd_injective (he2.trans (map_zero φ).symm)
  exact one_ne_zero (congrArg Prod.snd h01)

private theorem intProd_loc_e2_ne_top :
    Ideal.span
      {(algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ))) (0, 1))} ≠ ⊤ := by
  let S := nonZeroDivisors (ℤ × ℤ)
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  intro htop
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : L) ∈ _)
  have hmul0 : φ (0, 1) * φ (1, 0) = 0 := by
    rw [← map_mul]
    exact map_zero φ
  have he1 : φ (1, 0) = 0 := by
    calc φ (1, 0) = 1 * φ (1, 0) := (one_mul _).symm
      _ = (x * φ (0, 1)) * φ (1, 0) := by rw [hx]
      _ = x * (φ (0, 1) * φ (1, 0)) := mul_assoc _ _ _
      _ = 0 := by rw [hmul0, mul_zero]
  have h10 := algebraMap_intProd_injective (he1.trans (map_zero φ).symm)
  exact one_ne_zero (congrArg Prod.fst h10)

private theorem intProd_loc_bot_ne_e1 :
    bot (Localization (nonZeroDivisors (ℤ × ℤ))) ≠
      ⟨Ideal.span
        {algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ))) (1, 0)},
        intProd_loc_e1_ne_top⟩ := by
  let S := nonZeroDivisors (ℤ × ℤ)
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  intro heq
  have hmem : φ (1, 0) ∈ (⊥ : Ideal L) := by
    rw [← asIdeal_bot (A := L), heq]
    exact Ideal.mem_span_singleton_self (φ (1, 0))
  have he1_0 : φ (1, 0) = 0 := Ideal.mem_bot.mp hmem
  exact one_ne_zero (congrArg Prod.fst
    (algebraMap_intProd_injective (he1_0.trans (map_zero φ).symm)))

private theorem intProd_loc_e1_mem_of_mk'_fst_ne_zero
    {Q : ProperSpectrum (Localization (nonZeroDivisors (ℤ × ℤ)))}
    {a b : ℤ} {s : nonZeroDivisors (ℤ × ℤ)}
    (hx : IsLocalization.mk' (Localization (nonZeroDivisors (ℤ × ℤ))) (a, b) s ∈ Q.asIdeal)
    (ha : a ≠ 0) :
    algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ))) (1, 0) ∈ Q.asIdeal := by
  let S := nonZeroDivisors (ℤ × ℤ)
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  have hab : φ (a, b) ∈ Q.asIdeal := by
    rw [← IsLocalization.mk'_spec' L (a, b) s]
    exact Q.asIdeal.mul_mem_left (φ s) hx
  have ha1S : ((a, 1) : ℤ × ℤ) ∈ S :=
    (mem_nonZeroDivisors_intProd_iff (a, 1)).mpr ⟨ha, one_ne_zero⟩
  obtain ⟨u, hu⟩ := IsLocalization.map_units L ⟨(a, 1), ha1S⟩
  have heq : ((a, 1) : ℤ × ℤ) * (1, 0) = (a, b) * (1, 0) := by
    ext <;> simp
  have hmem : (u : L) * φ (1, 0) ∈ Q.asIdeal := by
    rw [hu, ← map_mul, heq, map_mul]
    exact Q.asIdeal.mul_mem_right (φ (1, 0)) hab
  have hmem2 := Q.asIdeal.mul_mem_left (u⁻¹ : Lˣ) hmem
  rwa [← mul_assoc, Units.inv_mul, one_mul] at hmem2

private theorem intProd_loc_e2_mem_of_mk'_snd_ne_zero
    {Q : ProperSpectrum (Localization (nonZeroDivisors (ℤ × ℤ)))}
    {a b : ℤ} {s : nonZeroDivisors (ℤ × ℤ)}
    (hx : IsLocalization.mk' (Localization (nonZeroDivisors (ℤ × ℤ))) (a, b) s ∈ Q.asIdeal)
    (hb : b ≠ 0) :
    algebraMap (ℤ × ℤ) (Localization (nonZeroDivisors (ℤ × ℤ))) (0, 1) ∈ Q.asIdeal := by
  let S := nonZeroDivisors (ℤ × ℤ)
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  have hab : φ (a, b) ∈ Q.asIdeal := by
    rw [← IsLocalization.mk'_spec' L (a, b) s]
    exact Q.asIdeal.mul_mem_left (φ s) hx
  have h1bS : ((1, b) : ℤ × ℤ) ∈ S :=
    (mem_nonZeroDivisors_intProd_iff (1, b)).mpr ⟨one_ne_zero, hb⟩
  obtain ⟨u, hu⟩ := IsLocalization.map_units L ⟨(1, b), h1bS⟩
  have heq : ((1, b) : ℤ × ℤ) * (0, 1) = (a, b) * (0, 1) := by
    ext <;> simp
  have hmem : (u : L) * φ (0, 1) ∈ Q.asIdeal := by
    rw [hu, ← map_mul, heq, map_mul]
    exact Q.asIdeal.mul_mem_right (φ (0, 1)) hab
  have hmem2 := Q.asIdeal.mul_mem_left (u⁻¹ : Lˣ) hmem
  rwa [← mul_assoc, Units.inv_mul, one_mul] at hmem2

private theorem properSpectrum_localization_intProd_eq_three
    (Q : ProperSpectrum (Localization (nonZeroDivisors (ℤ × ℤ)))) :
    let S := nonZeroDivisors (ℤ × ℤ)
    let L := Localization S
    Q = bot L ∨
      Q = ⟨Ideal.span {algebraMap (ℤ × ℤ) L (1, 0)}, intProd_loc_e1_ne_top⟩ ∨
      Q = ⟨Ideal.span {algebraMap (ℤ × ℤ) L (0, 1)}, intProd_loc_e2_ne_top⟩ := by
  intro S L
  let φ := algebraMap (ℤ × ℤ) L
  let e₁ : L := φ (1, 0)
  let e₂ : L := φ (0, 1)
  have he_add : e₁ + e₂ = 1 := by
    rw [← map_add]
    exact map_one φ
  by_cases he1 : e₁ ∈ Q.asIdeal <;> by_cases he2 : e₂ ∈ Q.asIdeal
  · have h1 : (1 : L) ∈ Q.asIdeal := he_add ▸ Q.asIdeal.add_mem he1 he2
    exact absurd ((Ideal.eq_top_iff_one Q.asIdeal).mpr h1) Q.ne_top
  · right; left
    apply ProperSpectrum.ext
    refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr he1))
    intro x hx
    obtain ⟨⟨⟨a, b⟩, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    have hb : b = 0 := by
      by_contra hb0
      exact he2 (intProd_loc_e2_mem_of_mk'_snd_ne_zero hx hb0)
    subst hb
    obtain ⟨us, hus⟩ := IsLocalization.map_units L s
    have hmul0 : (us : L) * (IsLocalization.mk' L (a, 0) s * e₂) = 0 := by
      calc (us : L) * (IsLocalization.mk' L (a, 0) s * e₂)
          = (φ s * IsLocalization.mk' L (a, 0) s) * e₂ := by rw [hus, mul_assoc]
        _ = φ (a, 0) * φ (0, 1) := by rw [IsLocalization.mk'_spec' L (a, 0) s]
        _ = φ ((a, 0) * (0, 1)) := (map_mul φ _ _).symm
        _ = 0 := by
          have h0 : ((a, 0) : ℤ × ℤ) * (0, 1) = 0 := by ext <;> simp
          rw [h0, map_zero]
    have hxe2 : IsLocalization.mk' L (a, 0) s * e₂ = 0 := by
      calc IsLocalization.mk' L (a, 0) s * e₂
          = (us⁻¹ : Lˣ) * ((us : L) * (IsLocalization.mk' L (a, 0) s * e₂)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hmul0, mul_zero]
    rw [Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' L (a, 0) s, ?_⟩
    calc IsLocalization.mk' L (a, 0) s * e₁
        = IsLocalization.mk' L (a, 0) s * e₁ + IsLocalization.mk' L (a, 0) s * e₂ := by
          rw [hxe2, add_zero]
      _ = IsLocalization.mk' L (a, 0) s * (e₁ + e₂) := (mul_add _ _ _).symm
      _ = IsLocalization.mk' L (a, 0) s := by rw [he_add, mul_one]
  · right; right
    apply ProperSpectrum.ext
    refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr he2))
    intro x hx
    obtain ⟨⟨⟨a, b⟩, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    have ha : a = 0 := by
      by_contra ha0
      exact he1 (intProd_loc_e1_mem_of_mk'_fst_ne_zero hx ha0)
    subst ha
    obtain ⟨us, hus⟩ := IsLocalization.map_units L s
    have hmul0 : (us : L) * (IsLocalization.mk' L (0, b) s * e₁) = 0 := by
      calc (us : L) * (IsLocalization.mk' L (0, b) s * e₁)
          = (φ s * IsLocalization.mk' L (0, b) s) * e₁ := by rw [hus, mul_assoc]
        _ = φ (0, b) * φ (1, 0) := by rw [IsLocalization.mk'_spec' L (0, b) s]
        _ = φ ((0, b) * (1, 0)) := (map_mul φ _ _).symm
        _ = 0 := by
          have h0 : ((0, b) : ℤ × ℤ) * (1, 0) = 0 := by ext <;> simp
          rw [h0, map_zero]
    have hxe1 : IsLocalization.mk' L (0, b) s * e₁ = 0 := by
      calc IsLocalization.mk' L (0, b) s * e₁
          = (us⁻¹ : Lˣ) * ((us : L) * (IsLocalization.mk' L (0, b) s * e₁)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hmul0, mul_zero]
    rw [Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' L (0, b) s, ?_⟩
    calc IsLocalization.mk' L (0, b) s * e₂
        = IsLocalization.mk' L (0, b) s * e₁ + IsLocalization.mk' L (0, b) s * e₂ := by
          rw [hxe1, zero_add]
      _ = IsLocalization.mk' L (0, b) s * (e₁ + e₂) := (mul_add _ _ _).symm
      _ = IsLocalization.mk' L (0, b) s := by rw [he_add, mul_one]
  · left
    apply ProperSpectrum.ext
    rw [asIdeal_bot, eq_bot_iff]
    intro x hx
    obtain ⟨⟨⟨a, b⟩, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    have ha : a = 0 := by
      by_contra ha0
      exact he1 (intProd_loc_e1_mem_of_mk'_fst_ne_zero hx ha0)
    have hb : b = 0 := by
      by_contra hb0
      exact he2 (intProd_loc_e2_mem_of_mk'_snd_ne_zero hx hb0)
    subst ha hb
    obtain ⟨us, hus⟩ := IsLocalization.map_units L s
    have hmul0 : (us : L) * IsLocalization.mk' L (0, 0) s = 0 := by
      rw [hus, IsLocalization.mk'_spec' L (0, 0) s]
      exact map_zero φ
    have hx0 : IsLocalization.mk' L (0, 0) s = 0 := by
      calc IsLocalization.mk' L (0, 0) s
          = (us⁻¹ : Lˣ) * ((us : L) * IsLocalization.mk' L (0, 0) s) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [hmul0, mul_zero]
    change IsLocalization.mk' L (0, 0) s ∈ (⊥ : Ideal L)
    rw [hx0]
    exact Submodule.zero_mem _

private theorem not_four_pairwise_ne_of_eq_three {α : Type*} (a b c : α)
    (h : ∀ x : α, x = a ∨ x = b ∨ x = c) (x₀ x₁ x₂ x₃ : α)
    (h10 : x₁ ≠ x₀) (h20 : x₂ ≠ x₀) (h30 : x₃ ≠ x₀)
    (h21 : x₂ ≠ x₁) (h31 : x₃ ≠ x₁) (h32 : x₃ ≠ x₂) : False := by
  rcases h x₀ with rfl | rfl | rfl <;>
    rcases h x₁ with rfl | rfl | rfl <;>
    rcases h x₂ with rfl | rfl | rfl <;>
    rcases h x₃ with rfl | rfl | rfl <;>
    first | exact h10 rfl | exact h20 rfl | exact h30 rfl |
      exact h21 rfl | exact h31 rfl | exact h32 rfl

/-- Non-vacuity witness for the localization counterexample: for `S = nonZeroDivisors (ℤ × ℤ)`,
both `ProperSpectrum (Localization S)` and `disjointSubmonoidLocus (ℤ × ℤ) S` are nontrivial, and
`comapLocalization S` maps `ProperSpectrum (Localization S)` injectively and continuously into
`disjointSubmonoidLocus (ℤ × ℤ) S`. -/
theorem nonempty_properSpectrum_localization_int_prod :
    let S : Submonoid (ℤ × ℤ) := nonZeroDivisors (ℤ × ℤ)
    Nontrivial (ProperSpectrum (Localization S)) ∧
      Nontrivial (disjointSubmonoidLocus (ℤ × ℤ) S) ∧
      Function.Injective (comapLocalization S) ∧
      Continuous (comapLocalization S) := by
  intro S
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  let Q₀ : ProperSpectrum L := bot L
  let Q₁ : ProperSpectrum L := ⟨Ideal.span {φ (1, 0)}, intProd_loc_e1_ne_top⟩
  let y₀ : disjointSubmonoidLocus (ℤ × ℤ) S :=
    ⟨⟨Ideal.span {((0, 0) : ℤ × ℤ)}, span_intProd_fst_ne_top 0⟩, span_intProd_fst_disjoint 0⟩
  let y₁ : disjointSubmonoidLocus (ℤ × ℤ) S :=
    ⟨⟨Ideal.span {((1, 0) : ℤ × ℤ)}, span_intProd_fst_ne_top 1⟩, span_intProd_fst_disjoint 1⟩
  have hy_ne : y₀ ≠ y₁ := by
    intro heq
    have hId : Ideal.span {((1, 0) : ℤ × ℤ)} = Ideal.span {((0, 0) : ℤ × ℤ)} :=
      (congrArg (fun x : disjointSubmonoidLocus (ℤ × ℤ) S ↦ x.1.asIdeal) heq).symm
    exact intProd_span_fst_ne_of_not_dvd (by decide : ¬ (0 : ℤ) ∣ 1) hId
  exact ⟨⟨⟨Q₀, Q₁, intProd_loc_bot_ne_e1⟩⟩, ⟨⟨y₀, y₁, hy_ne⟩⟩,
    comapLocalization_injective S, continuous_comapLocalization S⟩

/-- Strong existential refutation of Proposition 2.12(4) (`\label{loca}`, line 300): for
`R = ℤ × ℤ` and `S = nonZeroDivisors (ℤ × ℤ)`, there does not exist any closed, continuous,
injective map `ProperSpectrum (Localization S) → disjointSubmonoidLocus (ℤ × ℤ) S`. -/
theorem not_exists_isClosedMap_continuous_injective_localization :
    let S : Submonoid (ℤ × ℤ) := nonZeroDivisors (ℤ × ℤ)
    ¬ ∃ f : ProperSpectrum (Localization S) → disjointSubmonoidLocus (ℤ × ℤ) S,
      IsClosedMap f ∧ Continuous f ∧ Function.Injective f := by
  intro S ⟨f, hf_closed, hf_cont, hf_inj⟩
  let L := Localization S
  let φ := algebraMap (ℤ × ℤ) L
  let Q₀ : ProperSpectrum L := bot L
  let Q₁ : ProperSpectrum L := ⟨Ideal.span {φ (1, 0)}, intProd_loc_e1_ne_top⟩
  let Q₂ : ProperSpectrum L := ⟨Ideal.span {φ (0, 1)}, intProd_loc_e2_ne_top⟩
  have hnot_12 : ¬ (Q₁ ≤ Q₂) := by
    intro hle
    have hmem : φ (1, 0) ∈ Ideal.span {φ (0, 1)} :=
      hle (Ideal.mem_span_singleton_self (φ (1, 0)))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have he1_sq : φ (1, 0) * φ (1, 0) = φ (1, 0) := by
      rw [← map_mul]
      rfl
    have hmul0 : φ (1, 0) * φ (0, 1) = 0 := by
      rw [← map_mul]
      exact map_zero φ
    have he1_0 : φ (1, 0) = 0 := by
      calc φ (1, 0) = φ (1, 0) * φ (1, 0) := he1_sq.symm
        _ = φ (1, 0) * (c * φ (0, 1)) := by rw [hc]
        _ = c * (φ (1, 0) * φ (0, 1)) := by ring
        _ = 0 := by rw [hmul0, mul_zero]
    exact one_ne_zero (congrArg Prod.fst
      (algebraMap_intProd_injective (he1_0.trans (map_zero φ).symm)))
  have hnot_21 : ¬ (Q₂ ≤ Q₁) := by
    intro hle
    have hmem : φ (0, 1) ∈ Ideal.span {φ (1, 0)} :=
      hle (Ideal.mem_span_singleton_self (φ (0, 1)))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have he2_sq : φ (0, 1) * φ (0, 1) = φ (0, 1) := by
      rw [← map_mul]
      rfl
    have hmul0 : φ (0, 1) * φ (1, 0) = 0 := by
      rw [← map_mul]
      exact map_zero φ
    have he2_0 : φ (0, 1) = 0 := by
      calc φ (0, 1) = φ (0, 1) * φ (0, 1) := he2_sq.symm
        _ = φ (0, 1) * (c * φ (1, 0)) := by rw [hc]
        _ = c * (φ (0, 1) * φ (1, 0)) := by ring
        _ = 0 := by rw [hmul0, mul_zero]
    exact one_ne_zero (congrArg Prod.snd
      (algebraMap_intProd_injective (he2_0.trans (map_zero φ).symm)))
  have hf_emb : Topology.IsEmbedding f :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hf_cont hf_inj hf_closed).toIsEmbedding
  have hf_ind : Topology.IsInducing f := hf_emb.isInducing
  have hsub_ind :
      IsInducing (Subtype.val : disjointSubmonoidLocus (ℤ × ℤ) S → ProperSpectrum (ℤ × ℤ)) :=
    IsInducing.subtypeVal
  have hf_range_closed : IsClosed (Set.range f) := by
    simpa only [image_univ] using hf_closed univ isClosed_univ
  have hmem_range_of_le : ∀ (Q : ProperSpectrum L) (y : disjointSubmonoidLocus (ℤ × ℤ) S),
      (f Q).1.asIdeal ≤ y.1.asIdeal → y ∈ Set.range f := by
    intro Q y hle
    have hspec : f Q ⤳ y := hsub_ind.specializes_iff.mp (specializes_iff_le.mpr hle)
    exact hspec.mem_closed hf_range_closed (mem_range_self Q)
  let P₀ : Ideal (ℤ × ℤ) := (f Q₀).1.asIdeal
  by_cases hP₀_bot : P₀ = ⊥
  · let mkY : ℤ → disjointSubmonoidLocus (ℤ × ℤ) S := fun n ↦
      ⟨⟨Ideal.span {((n, 0) : ℤ × ℤ)}, span_intProd_fst_ne_top n⟩, span_intProd_fst_disjoint n⟩
    have hbot_le_mkY : ∀ n : ℤ, (f Q₀).1.asIdeal ≤ (mkY n).1.asIdeal := by
      intro n
      change P₀ ≤ _
      rw [hP₀_bot]
      exact _root_.bot_le
    obtain ⟨q₀, hq₀⟩ := hmem_range_of_le Q₀ (mkY 0) (hbot_le_mkY 0)
    obtain ⟨q₁, hq₁⟩ := hmem_range_of_le Q₀ (mkY 2) (hbot_le_mkY 2)
    obtain ⟨q₂, hq₂⟩ := hmem_range_of_le Q₀ (mkY 3) (hbot_le_mkY 3)
    obtain ⟨q₃, hq₃⟩ := hmem_range_of_le Q₀ (mkY 5) (hbot_le_mkY 5)
    have hne_of_ndvd : ∀ {i j : ℤ}, ¬ j ∣ i → ∀ {a b : ProperSpectrum L},
        f a = mkY i → f b = mkY j → a ≠ b := by
      intro i j hndvd a b ha hb hab
      have hEq : (mkY i).1.asIdeal = (mkY j).1.asIdeal :=
        congrArg (fun x : disjointSubmonoidLocus (ℤ × ℤ) S ↦ x.1.asIdeal)
          (ha.symm.trans ((congrArg f hab).trans hb))
      exact intProd_span_fst_ne_of_not_dvd hndvd hEq
    exact not_four_pairwise_ne_of_eq_three Q₀ Q₁ Q₂
      properSpectrum_localization_intProd_eq_three q₀ q₁ q₂ q₃
      (hne_of_ndvd (by decide) hq₁ hq₀)
      (hne_of_ndvd (by decide) hq₂ hq₀)
      (hne_of_ndvd (by decide) hq₃ hq₀)
      (hne_of_ndvd (by decide) hq₂ hq₁)
      (hne_of_ndvd (by decide) hq₃ hq₁)
      (hne_of_ndvd (by decide) hq₃ hq₂)
  · obtain ⟨z, hzP₀, hz0⟩ : ∃ z ∈ P₀, z ≠ 0 := by
      by_contra! h
      apply hP₀_bot
      rw [eq_bot_iff]
      exact fun x hx ↦ Ideal.mem_bot.mpr (h x hx)
    rcases intProd_ideal_disjoint_nzd_cases (f Q₀).2 with hfst | hsnd
    · have hz2 : z.2 = 0 := hfst z hzP₀
      have hz1 : z.1 ≠ 0 := fun h1 ↦ hz0 (Prod.ext h1 hz2)
      let y₁ : disjointSubmonoidLocus (ℤ × ℤ) S :=
        ⟨⟨Ideal.span {((1, 0) : ℤ × ℤ)}, span_intProd_fst_ne_top 1⟩,
          span_intProd_fst_disjoint 1⟩
      obtain ⟨Q, hQ⟩ := hmem_range_of_le Q₀ y₁ (intProd_ideal_le_span_fst hfst)
      have hle_Q : ∀ R : ProperSpectrum L, R ≤ Q := by
        intro R
        have hP₀_le : P₀ ≤ (f R).1.asIdeal := by
          have hspec : f Q₀ ⤳ f R := (specializes_iff_le.mpr (bot_le R)).map hf_cont
          exact specializes_iff_le.mp (hsub_ind.specializes_iff.mpr hspec)
        have hRfst : ∀ x ∈ (f R).1.asIdeal, x.2 = 0 := by
          rcases intProd_ideal_disjoint_nzd_cases (f R).2 with hR1 | hR2
          · exact hR1
          · exact absurd (hR2 z (hP₀_le hzP₀)) hz1
        have hspec : f R ⤳ f Q := by
          rw [hQ]
          exact hsub_ind.specializes_iff.mp
            (specializes_iff_le.mpr (intProd_ideal_le_span_fst hRfst))
        exact specializes_iff_le.mp (hf_ind.specializes_iff.mp hspec)
      rcases properSpectrum_localization_intProd_eq_three Q with rfl | rfl | rfl
      · exact intProd_loc_bot_ne_e1 (le_antisymm (bot_le Q₁) (hle_Q Q₁))
      · exact hnot_21 (hle_Q Q₂)
      · exact hnot_12 (hle_Q Q₁)
    · have hz1 : z.1 = 0 := hsnd z hzP₀
      have hz2 : z.2 ≠ 0 := fun h2 ↦ hz0 (Prod.ext hz1 h2)
      let y₂ : disjointSubmonoidLocus (ℤ × ℤ) S :=
        ⟨⟨Ideal.span {((0, 1) : ℤ × ℤ)}, span_intProd_snd_ne_top⟩, span_intProd_snd_disjoint⟩
      obtain ⟨Q, hQ⟩ := hmem_range_of_le Q₀ y₂ (intProd_ideal_le_span_snd hsnd)
      have hle_Q : ∀ R : ProperSpectrum L, R ≤ Q := by
        intro R
        have hP₀_le : P₀ ≤ (f R).1.asIdeal := by
          have hspec : f Q₀ ⤳ f R := (specializes_iff_le.mpr (bot_le R)).map hf_cont
          exact specializes_iff_le.mp (hsub_ind.specializes_iff.mpr hspec)
        have hRsnd : ∀ x ∈ (f R).1.asIdeal, x.1 = 0 := by
          rcases intProd_ideal_disjoint_nzd_cases (f R).2 with hR1 | hR2
          · exact absurd (hR1 z (hP₀_le hzP₀)) hz2
          · exact hR2
        have hspec : f R ⤳ f Q := by
          rw [hQ]
          exact hsub_ind.specializes_iff.mp
            (specializes_iff_le.mpr (intProd_ideal_le_span_snd hRsnd))
        exact specializes_iff_le.mp (hf_ind.specializes_iff.mp hspec)
      rcases properSpectrum_localization_intProd_eq_three Q with rfl | rfl | rfl
      · exact intProd_loc_bot_ne_e1 (le_antisymm (bot_le Q₁) (hle_Q Q₁))
      · exact hnot_21 (hle_Q Q₂)
      · exact hnot_12 (hle_Q Q₁)

end Localization

/-! ### Quotient Homeomorphism (Corollary 2.13) -/

section Quotient

/-- **Corollary 2.13**: for any ideal `I` of a commutative ring `A`, the $k$-space
`ProperSpectrum (A ⧸ I)` is homeomorphic to the closed subspace `zeroLocus (I : Set A)` of
`ProperSpectrum A`. -/
noncomputable def quotientHomeomorphZeroLocus {A : Type*} [CommRing A] (I : Ideal A) :
    ProperSpectrum (A ⧸ I) ≃ₜ zeroLocus (I : Set A) :=
  (homeomorphZeroLocusKerOfSurjective (Ideal.Quotient.mk_surjective (I := I))).trans
    (Homeomorph.setCongr (by rw [Ideal.mk_ker]))

@[simp]
theorem coe_quotientHomeomorphZeroLocus_apply {A : Type*} [CommRing A] (I : Ideal A)
    (b : ProperSpectrum (A ⧸ I)) :
    ((quotientHomeomorphZeroLocus I b : zeroLocus (I : Set A)) : ProperSpectrum A) =
      comap (Ideal.Quotient.mk I) b :=
  rfl

end Quotient

end ProperSpectrum

/-! ### Zariski Spectrum Comparison (Remark 2.14) -/

namespace PrimeSpectrum

section Remark214

/-- **Remark 2.14(1)**: for any commutative ring `A`, the Zariski spectra
`PrimeSpectrum (A ⧸ nilradical A)` and `PrimeSpectrum A` are canonically homeomorphic. -/
noncomputable def quotientNilradicalHomeomorph (A : Type*) [CommRing A] :
    _root_.PrimeSpectrum (A ⧸ nilradical A) ≃ₜ _root_.PrimeSpectrum A :=
  ((_root_.PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R := A) (S := A ⧸ nilradical A)
      (f := Ideal.Quotient.mk (nilradical A))
      Ideal.Quotient.mk_surjective).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by
      ext p
      simp only [mem_range, mem_univ, iff_true]
      have hker : RingHom.ker (Ideal.Quotient.mk (nilradical A)) ≤ p.asIdeal := by
        rw [Ideal.mk_ker]
        exact nilradical_le_prime p.asIdeal
      refine ⟨⟨Ideal.map (Ideal.Quotient.mk (nilradical A)) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker⟩, ?_⟩
      apply _root_.PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk (nilradical A))
        (Ideal.map (Ideal.Quotient.mk (nilradical A)) p.asIdeal) = p.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        sup_of_le_left hker]))).trans
    (Homeomorph.Set.univ (_root_.PrimeSpectrum A))

@[simp]
theorem quotientNilradicalHomeomorph_apply (A : Type*) [CommRing A]
    (p : _root_.PrimeSpectrum (A ⧸ nilradical A)) :
    quotientNilradicalHomeomorph A p =
      _root_.PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical A)) p :=
  rfl

/-- **Remark 2.14(2)**: for any homomorphism `φ : A →+* A'` of commutative rings,
`PrimeSpectrum.comap φ` has dense range if and only if `RingHom.ker φ ≤ nilradical A`. -/
theorem denseRange_comap_iff {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DenseRange (_root_.PrimeSpectrum.comap φ) ↔ RingHom.ker φ ≤ nilradical A := by
  rw [denseRange_iff_closure_range, _root_.PrimeSpectrum.closure_range_comap,
    ← _root_.PrimeSpectrum.zeroLocus_bot, _root_.PrimeSpectrum.zeroLocus_eq_iff,
    nilradical, Ideal.zero_eq_bot]
  exact ⟨fun h ↦ h ▸ Ideal.le_radical, fun h ↦ le_antisymm
    (Ideal.radical_le_radical_iff.mpr h) (Ideal.radical_mono _root_.bot_le)⟩

/-- Equivalent intersection formulation of **Remark 2.14(2)**: `PrimeSpectrum.comap φ` has dense
range if and only if `RingHom.ker φ` is contained in the intersection of all prime ideals of
`A` (which equals `nilradical A`). -/
theorem denseRange_comap_iff_subset_iInter {A A' : Type*} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    DenseRange (_root_.PrimeSpectrum.comap φ) ↔
      (RingHom.ker φ : Set A) ⊆ ⋂ p : _root_.PrimeSpectrum A, (p.asIdeal : Set A) := by
  rw [denseRange_comap_iff, nilradical_eq_sInf]
  refine ⟨fun hle x hx ↦ mem_iInter.mpr fun p ↦ ?_, fun hsub x hx ↦ ?_⟩
  · exact Ideal.mem_sInf.mp (hle hx) p.isPrime
  · exact Ideal.mem_sInf.mpr fun J hJ ↦ mem_iInter.mp (hsub hx) ⟨J, hJ⟩

end Remark214

end PrimeSpectrum

/-! ### Conclusion and Table 2 Summary (Section 3) -/

namespace ProperSpectrum

section ConclusionAndTableTwo

/-- **Section 3(2)** (`\label{lor}`, line 333): a proper ideal `I` of a commutative ring `A` is
prime if and only if its complement `(I : Set A)ᶜ` contains `1` and is closed under
multiplication (so localization at `A \ I` is well-defined). -/
theorem isPrime_iff_compl_closed_mul_and_one_mem {A : Type*} [CommRing A] {I : Ideal A}
    (hI : I ≠ ⊤) :
    I.IsPrime ↔
      (1 : A) ∈ (I : Set A)ᶜ ∧ ∀ x ∈ (I : Set A)ᶜ, ∀ y ∈ (I : Set A)ᶜ, x * y ∈ (I : Set A)ᶜ := by
  refine ⟨fun hp ↦ ⟨fun h1 ↦ hp.ne_top ((Ideal.eq_top_iff_one I).mpr h1), ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact (hp.mem_or_mem hxy).elim hx hy
  · rintro ⟨_, hmul⟩
    refine ⟨hI, fun {x y} hxy ↦ ?_⟩
    by_contra! hnot
    exact hmul x hnot.1 y hnot.2 hxy

/-- Counterexample in `ZMod 4` illustrating Section 3(2) (`\label{lor}`, line 333): for the proper
ideal `⊥ : Ideal (ZMod 4)`, the complement `(⊥ : Set (ZMod 4))ᶜ` is not closed under
multiplication (`2 ∈ (⊥ : Set (ZMod 4))ᶜ`, yet `2 * 2 = 0 ∉ (⊥ : Set (ZMod 4))ᶜ`). -/
theorem not_compl_mul_closed_zmod_four :
    let I : Ideal (ZMod 4) := ⊥
    I ≠ ⊤ ∧
      ¬ ∀ x ∈ (I : Set (ZMod 4))ᶜ, ∀ y ∈ (I : Set (ZMod 4))ᶜ, x * y ∈ (I : Set (ZMod 4))ᶜ := by
  intro I
  have hne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 4) ∈ (⊤ : Ideal (ZMod 4)) := Submodule.mem_top
    rw [← htop] at h1
    simp only [I, Submodule.mem_bot] at h1
    revert h1
    decide
  refine ⟨hne, fun hmul ↦ ?_⟩
  have h2 : (2 : ZMod 4) ∈ (I : Set (ZMod 4))ᶜ := by
    simp only [I, Submodule.bot_coe, mem_compl_iff, mem_singleton_iff]
    decide
  have h22 : (2 : ZMod 4) * 2 ∈ (I : Set (ZMod 4))ᶜ := hmul 2 h2 2 h2
  simp only [I, Submodule.bot_coe, mem_compl_iff, mem_singleton_iff] at h22
  revert h22
  decide

/-- Helper equivalence for Table 2: `PrimeSpectrum A` is connected if and only if `A` has no
nontrivial idempotents. -/
private theorem primeSpectrum_connectedSpace_iff_isIdempotentElem
    (A : Type*) [CommRing A] [Nontrivial A] :
    ConnectedSpace (_root_.PrimeSpectrum A) ↔
      ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [connectedSpace_iff_clopen]
  refine ⟨fun ⟨_, hcl⟩ e he ↦ ?_, fun hidemp ↦ ⟨inferInstance, fun s hs ↦ ?_⟩⟩
  · have hopen_cl : IsClopen (_root_.PrimeSpectrum.basicOpen e : Set (_root_.PrimeSpectrum A)) :=
      _root_.PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
    rcases hcl _ hopen_cl with hemp | huniv
    · left
      have hbot : _root_.PrimeSpectrum.basicOpen e = ⊥ := TopologicalSpace.Opens.coe_inj.mp hemp
      obtain ⟨n, hn⟩ := (_root_.PrimeSpectrum.basicOpen_eq_bot_iff e).mp hbot
      have hpow : ∀ k : ℕ, e ^ (k + 1) = e := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, he.eq]
      rw [← hpow n, pow_succ, hn, zero_mul]
    · right
      have hbot : _root_.PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
        rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_bot,
          ← _root_.PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem e he,
          ← compl_compl (_root_.PrimeSpectrum.zeroLocus ({e} : Set A)),
          ← _root_.PrimeSpectrum.basicOpen_eq_zeroLocus_compl, huniv, compl_univ]
      obtain ⟨n, hn⟩ := (_root_.PrimeSpectrum.basicOpen_eq_bot_iff (1 - e)).mp hbot
      have hpow : ∀ k : ℕ, (1 - e) ^ (k + 1) = 1 - e := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, he.one_sub.eq]
      have hsub0 : 1 - e = 0 := by
        rw [← hpow n, pow_succ, hn, zero_mul]
      exact (sub_eq_zero.mp hsub0).symm
  · obtain ⟨e, he, rfl⟩ := _root_.PrimeSpectrum.isClopen_iff.mp hs
    rcases hidemp e he with rfl | rfl
    · left
      simp
    · right
      simp

/-- **Table 2 (`\label{tabB}`, lines 335–370)**: summary comparison of algebraic and topological
properties of Zariski spaces (`PrimeSpectrum A`) and $k$-spaces (`ProperSpectrum A`) over a
nontrivial commutative ring `A`. -/
theorem tableTwoComparison (A : Type*) [CommRing A] [Nontrivial A] :
    (∀ I J : Ideal A,
      _root_.PrimeSpectrum.zeroLocus (I : Set A) ∪ _root_.PrimeSpectrum.zeroLocus (J : Set A) =
        _root_.PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal A) : Set A) ∧
      _root_.PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal A) : Set A) =
        _root_.PrimeSpectrum.zeroLocus ((I * J : Ideal A) : Set A) ∧
      zeroLocus (I : Set A) ∪ zeroLocus (J : Set A) ⊆ zeroLocus ((I ⊓ J : Ideal A) : Set A) ∧
      zeroLocus ((I ⊓ J : Ideal A) : Set A) ⊆ zeroLocus ((I * J : Ideal A) : Set A)) ∧
    (∀ I : Ideal A,
      _root_.PrimeSpectrum.zeroLocus (I : Set A) =
        _root_.PrimeSpectrum.zeroLocus (I.radical : Set A) ∧
      zeroLocus (I.radical : Set A) ⊆ zeroLocus (I : Set A)) ∧
    (∀ I : Ideal A,
      _root_.PrimeSpectrum.vanishingIdeal (_root_.PrimeSpectrum.zeroLocus (I : Set A)) =
        I.radical ∧
      I ≤ vanishingIdeal (zeroLocus (I : Set A))) ∧
    (CompactSpace (_root_.PrimeSpectrum A) ∧ T0Space (_root_.PrimeSpectrum A) ∧
      CompactSpace (ProperSpectrum A) ∧ T0Space (ProperSpectrum A)) ∧
    ((∀ p : _root_.PrimeSpectrum A,
        IsIrreducible (_root_.PrimeSpectrum.zeroLocus (p.asIdeal : Set A)) ∧
          IsClosed (_root_.PrimeSpectrum.zeroLocus (p.asIdeal : Set A))) ∧
      (∀ C ∈ closedSubbasis A, C.Nonempty → IsIrreducible C ∧ IsClosed C)) ∧
    (QuasiSober (_root_.PrimeSpectrum A) ∧ QuasiSober (ProperSpectrum A)) ∧
    (SpectralSpace (_root_.PrimeSpectrum A) ∧ SpectralSpace (ProperSpectrum A)) ∧
    ((ConnectedSpace (_root_.PrimeSpectrum A) ↔
        ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      ConnectedSpace (ProperSpectrum A)) := by
  refine ⟨fun I J ↦ ?_, fun I ↦ ?_, fun I ↦ ?_, ?_, ⟨fun p ↦ ?_, fun C hC hne ↦ ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨(_root_.PrimeSpectrum.zeroLocus_inf I J).symm,
      (_root_.PrimeSpectrum.zeroLocus_inf I J).trans (_root_.PrimeSpectrum.zeroLocus_mul I J).symm,
      zeroLocus_union_subset_zeroLocus_inf I J,
      zeroLocus_inf_subset_zeroLocus_mul I J⟩
  · exact ⟨(_root_.PrimeSpectrum.zeroLocus_radical I).symm, zeroLocus_radical_subset I⟩
  · exact ⟨_root_.PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I,
      le_vanishingIdeal_zeroLocus I⟩
  · exact ⟨inferInstance, inferInstance, compactSpace A, t0Space A⟩
  · refine ⟨?_, _root_.PrimeSpectrum.isClosed_zeroLocus _⟩
    rw [← _root_.PrimeSpectrum.closure_singleton]
    exact isIrreducible_singleton.closure
  · exact (isIrreducible_isClosed_iff_mem_closedSubbasis hne).mpr hC
  · exact ⟨inferInstance, quasiSober A⟩
  · exact ⟨inferInstance, spectralSpace A⟩
  · exact ⟨primeSpectrum_connectedSpace_iff_isIdempotentElem A, connectedSpace A⟩

/-- Non-vacuity instantiation of **Table 2** on the nontrivial finite commutative
ring `ZMod 4`. -/
theorem tableTwoComparison_zmod_four :
    (∀ I J : Ideal (ZMod 4),
      _root_.PrimeSpectrum.zeroLocus (I : Set (ZMod 4)) ∪
          _root_.PrimeSpectrum.zeroLocus (J : Set (ZMod 4)) =
        _root_.PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal (ZMod 4)) : Set (ZMod 4)) ∧
      _root_.PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal (ZMod 4)) : Set (ZMod 4)) =
        _root_.PrimeSpectrum.zeroLocus ((I * J : Ideal (ZMod 4)) : Set (ZMod 4)) ∧
      zeroLocus (I : Set (ZMod 4)) ∪ zeroLocus (J : Set (ZMod 4)) ⊆
        zeroLocus ((I ⊓ J : Ideal (ZMod 4)) : Set (ZMod 4)) ∧
      zeroLocus ((I ⊓ J : Ideal (ZMod 4)) : Set (ZMod 4)) ⊆
        zeroLocus ((I * J : Ideal (ZMod 4)) : Set (ZMod 4))) ∧
    (∀ I : Ideal (ZMod 4),
      _root_.PrimeSpectrum.zeroLocus (I : Set (ZMod 4)) =
        _root_.PrimeSpectrum.zeroLocus (I.radical : Set (ZMod 4)) ∧
      zeroLocus (I.radical : Set (ZMod 4)) ⊆ zeroLocus (I : Set (ZMod 4))) ∧
    (∀ I : Ideal (ZMod 4),
      _root_.PrimeSpectrum.vanishingIdeal
          (_root_.PrimeSpectrum.zeroLocus (I : Set (ZMod 4))) =
        I.radical ∧
      I ≤ vanishingIdeal (zeroLocus (I : Set (ZMod 4)))) ∧
    (CompactSpace (_root_.PrimeSpectrum (ZMod 4)) ∧ T0Space (_root_.PrimeSpectrum (ZMod 4)) ∧
      CompactSpace (ProperSpectrum (ZMod 4)) ∧ T0Space (ProperSpectrum (ZMod 4))) ∧
    ((∀ p : _root_.PrimeSpectrum (ZMod 4),
        IsIrreducible (_root_.PrimeSpectrum.zeroLocus (p.asIdeal : Set (ZMod 4))) ∧
          IsClosed (_root_.PrimeSpectrum.zeroLocus (p.asIdeal : Set (ZMod 4)))) ∧
      (∀ C ∈ closedSubbasis (ZMod 4), C.Nonempty → IsIrreducible C ∧ IsClosed C)) ∧
    (QuasiSober (_root_.PrimeSpectrum (ZMod 4)) ∧ QuasiSober (ProperSpectrum (ZMod 4))) ∧
    (SpectralSpace (_root_.PrimeSpectrum (ZMod 4)) ∧ SpectralSpace (ProperSpectrum (ZMod 4))) ∧
    ((ConnectedSpace (_root_.PrimeSpectrum (ZMod 4)) ↔
        ∀ e : ZMod 4, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      ConnectedSpace (ProperSpectrum (ZMod 4))) :=
  tableTwoComparison (ZMod 4)

end ConclusionAndTableTwo

end ProperSpectrum

end Papers.arxiv_2302_01081
