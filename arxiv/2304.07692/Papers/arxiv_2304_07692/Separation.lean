module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Topological properties of
   some classes of submodules", arXiv:2304.07692 (v1), https://arxiv.org/abs/2304.07692. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Topology.Spectral.Basic
public import Papers.arxiv_2304_07692.StructureSpace

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Separation Properties, Sobriety, and Spectrality of Structure Spaces (Subsection 2.2)

This module formalizes Subsection 2.2 (`main.tex:209-360`) of Amartya Goswami,
*Topological properties of some classes of submodules* (`arXiv:2304.07692v1`).

## Main declarations

- `Papers.arxiv_2304_07692.StructureSpace.t0Space`: every structure space is $T_0$
  (Proposition 2.8).
- `Papers.arxiv_2304_07692.StructureSpace.isIrreducible_subbasisClosed_of_mem` and
  `Papers.arxiv_2304_07692.isIrreducible_subbasisClosed_properClass_of_nonempty`: irreducibility
  of $\mathcal{C}(L)$ for $L \in \mathcal{D}(M)$ and of every nonempty subbasis closed set in
  the structure space of proper submodules (Lemma 2.9 and Corollary 2.10).
- `Papers.arxiv_2304_07692.t1Space_iff_antichain`,
  `Papers.arxiv_2304_07692.t1Space_of_subset_maximalClass`,
  `Papers.arxiv_2304_07692.t1Space_iff_subset_maximalClass_of_dominated`,
  `Papers.arxiv_2304_07692.t1Space_iff_subset_maximalClass`, and
  `Papers.arxiv_2304_07692.isArtinian_of_isNoetherian_of_discreteTopology_of_primeClass_subset`:
  characterization of $T_1$ structure spaces (Theorem 2.11) and Artinian criterion for Noetherian
  modules (Corollary 2.12).
- `Papers.arxiv_2304_07692.omegaHull`, `Papers.arxiv_2304_07692.omegaHull_eq_self_of_mem`,
  `Papers.arxiv_2304_07692.isGenericPoint_omegaHull_iff`,
  `Papers.arxiv_2304_07692.existsUnique_isGenericPoint_subbasisClosed_iff`, and
  `Papers.arxiv_2304_07692.quasiSober_iff_forall_omegaHull_mem`: the $\omega$-hull $N^\omega$ and
  sobriety criterion (Lemma 2.13 and Theorem 2.14).
- `Papers.arxiv_2304_07692.quasiSober_properClass`,
  `Papers.arxiv_2304_07692.quasiSober_primeClass`,
  `Papers.arxiv_2304_07692.quasiSober_minPrimeClass`,
  `Papers.arxiv_2304_07692.quasiSober_stronglyIrreducibleClass`,
  `Papers.arxiv_2304_07692.quasiSober_semiprimeClass`, and
  `Papers.arxiv_2304_07692.quasiSober_extraordinaryClass`: sobriety of the structure spaces of
  proper, prime, minimal prime, strongly irreducible, semiprime, and extraordinary submodules
  (Corollary 2.15 and Proposition 2.16).
- `Papers.arxiv_2304_07692.spectralSpace_properClass_of_moduleFinite`,
  `Papers.arxiv_2304_07692.spectralSpace_of_isOpen_of_compactSpace_of_quasiSober`, and
  `Papers.arxiv_2304_07692.spectralSpace_iff_quasiSober_of_isNoetherian`: spectrality of the
  structure space of proper submodules of a finitely generated module (Theorem 2.17), open
  quasi-compact subspace criterion for spectral spaces (Lemma 2.18), and characterization of
  spectral structure spaces of Noetherian modules (Corollary 2.19).

## Source correspondence

- Proposition 2.8 (`main.tex:212-215`):
  `StructureSpace.t0Space`.
- Lemma 2.9 (`main.tex:231-233`):
  `StructureSpace.isIrreducible_subbasisClosed_of_mem`.
- Corollary 2.10 (`main.tex:251-253`):
  `isIrreducible_subbasisClosed_properClass_of_nonempty`.
- Theorem 2.11 (`main.tex:258-260`): `t1Space_iff_antichain`,
  `t1Space_of_subset_maximalClass`,
  `t1Space_iff_subset_maximalClass_of_dominated`, `t1Space_iff_subset_maximalClass`.
- Corollary 2.12 (`main.tex:271-273`):
  `isArtinian_of_isNoetherian_of_discreteTopology_of_primeClass_subset`.
- Lemma 2.13 (`main.tex:278-281`): `omegaHull`, `omegaHull_eq_self_of_mem`.
- Theorem 2.14 (`main.tex:284-286`): `isGenericPoint_omegaHull_iff`,
  `existsUnique_isGenericPoint_subbasisClosed_iff`, `quasiSober_iff_forall_omegaHull_mem`.
- Corollary 2.15 (`main.tex:295-297`): `quasiSober_properClass`, `quasiSober_primeClass`,
  `quasiSober_minPrimeClass`.
- Proposition 2.16 (`main.tex:302-304`): `quasiSober_stronglyIrreducibleClass`,
  `quasiSober_semiprimeClass`, `quasiSober_extraordinaryClass`.
- Theorem 2.17 (`main.tex:309-311`): `spectralSpace_properClass_of_moduleFinite`.
- Lemma 2.18 (`main.tex:319-329`):
  `spectralSpace_of_isOpen_of_compactSpace_of_quasiSober`.
- Corollary 2.19 (`main.tex:358-360`):
  `spectralSpace_iff_quasiSober_of_isNoetherian`.

## Formalization notes

- In `arXiv:2304.07692v1`, Theorem 2.11 states $T_1 \iff \mathcal{D}(M) \subseteq
  \mathrm{maximalClass}(M)$ without assuming every member of $\mathcal{D}(M)$ is dominated by a
  maximal submodule belonging to $\mathcal{D}(M)$; for $M = \mathbb{Z}$ and
  $\mathcal{D}(\mathbb{Z}) = \mathrm{minPrimeClass}(\mathbb{Z}) = \{0\}$, the space is a
  singleton (hence $T_1$) while $\{0\} \not\subseteq \mathrm{maximalClass}(\mathbb{Z})$
  (`Errata.lean`; see also `README.md` `## Formalization Notes`). Likewise, Corollary 2.12
  requires `primeClass R M ⊆ D` (`Errata.lean`; see also `README.md` `## Formalization Notes`).
- Theorem 2.17 invokes Theorem 2.2 and therefore requires $M$
  to be finitely generated (`[Module.Finite R M]`); for the infinite-dimensional vector space
  $M = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$ over $\mathbb{Q}$, the structure space of proper
  submodules is not quasi-compact and hence not spectral (`Errata.lean`; see also `README.md`
  `## Formalization Notes`).
- In Corollary 2.19 (`main.tex:359`), "Let $R$ be a Noetherian module" is a minor
  typographical discrepancy for "Let $M$ be a Noetherian module".
-/

public section

namespace Papers.arxiv_2304_07692

open Submodule Topology TopologicalSpace

/-! ### $T_0$, irreducibility of $\mathcal{C}(L)$, $T_1$, and Artinianity -/

section SeparationT0T1

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Proposition 2.8**: every structure space `StructureSpace D` is a $T_0$-space. -/
theorem StructureSpace.t0Space (D : Set (Submodule R M)) :
    T0Space (StructureSpace D) :=
  inferInstance

/-- **Lemma 2.9**: for every point $L$ of `StructureSpace D`, the subbasis closed set
$\mathcal{C}(L)$ is irreducible. -/
theorem StructureSpace.isIrreducible_subbasisClosed_of_mem {D : Set (Submodule R M)}
    (L : StructureSpace D) :
    IsIrreducible (StructureSpace.subbasisClosed D L.val) :=
  Submodule.StructureSpace.isIrreducible_subbasisClosed_of_mem L.property

/-- **Corollary 2.10**: every nonempty subbasis closed subset of the structure space of proper
submodules is irreducible. -/
theorem isIrreducible_subbasisClosed_properClass_of_nonempty {N : Submodule R M}
    (hne : (StructureSpace.subbasisClosed (properClass R M) N).Nonempty) :
    IsIrreducible (StructureSpace.subbasisClosed (properClass R M) N) := by
  obtain ⟨L, hNL⟩ := hne
  have hNprop : N ∈ properClass R M := fun htop ↦ L.property (top_unique (htop ▸ hNL))
  exact StructureSpace.isIrreducible_subbasisClosed_of_mem ⟨N, hNprop⟩

/-- **Theorem 2.11 (general antichain characterization)**: `StructureSpace D` is a $T_1$-space if
and only if no element of $D$ is strictly contained in another element of $D$. -/
theorem t1Space_iff_antichain (D : Set (Submodule R M)) :
    T1Space (StructureSpace D) ↔ ∀ L₁ ∈ D, ∀ L₂ ∈ D, L₁ ≤ L₂ → L₁ = L₂ := by
  rw [t1Space_iff_specializes_imp_eq]
  refine ⟨fun h L₁ hL₁ L₂ hL₂ hle ↦ ?_, fun h L₁ L₂ hspec ↦ ?_⟩
  · exact congrArg StructureSpace.val
      (h (x := ⟨L₁, hL₁⟩) (y := ⟨L₂, hL₂⟩) (StructureSpace.specializes_iff_le.mpr hle))
  · exact StructureSpace.ext
      (h L₁.val L₁.property L₂.val L₂.property (StructureSpace.specializes_iff_le.mp hspec))

/-- **Theorem 2.11 (maximal-submodule sufficiency)**: any structure space `StructureSpace D`
whose members are all maximal submodules of $M$ is a $T_1$-space. -/
theorem t1Space_of_subset_maximalClass {D : Set (Submodule R M)} (hsub : D ⊆ maximalClass R M) :
    T1Space (StructureSpace D) :=
  (t1Space_iff_antichain D).mpr fun _ hL₁ L₂ hL₂ hle ↦
    by_contra fun hne ↦ absurd ((hsub hL₁).2 L₂ (lt_of_le_of_ne hle hne)) (hsub hL₂).1

/-- **Theorem 2.11 (maximal-submodule characterization, dominated case)**: when $D$ is a proper
class in which every member is contained in some maximal submodule belonging to $D$,
`StructureSpace D` is $T_1$ if and only if $D \subseteq \mathrm{maximalClass}(M)$. -/
theorem t1Space_iff_subset_maximalClass_of_dominated {D : Set (Submodule R M)}
    (hD : IsProperClass D) (hdom : ∀ L ∈ D, ∃ K ∈ D, IsCoatom K ∧ L ≤ K) :
    T1Space (StructureSpace D) ↔ D ⊆ maximalClass R M := by
  rw [t1Space_iff_antichain]
  refine ⟨fun h L hLD ↦ ?_, fun hsub L₁ hL₁ L₂ hL₂ hle ↦ ?_⟩
  · obtain ⟨K, hKD, hKmax, hLK⟩ := hdom L hLD
    exact (h L hLD K hKD hLK) ▸ hKmax
  · have hL₁max : IsCoatom L₁ := hsub hL₁
    by_contra hne
    exact hD.ne_top hL₂ (hL₁max.2 L₂ (lt_of_le_of_ne hle hne))

/-- **Theorem 2.11 (maximal-submodule characterization)**: when the submodule lattice of $M$ is
coatomic (for instance, whenever $M$ is finitely generated) and $D$ is a proper class containing
all maximal submodules of $M$, `StructureSpace D` is $T_1$ if and only if
$D \subseteq \mathrm{maximalClass}(M)$. -/
theorem t1Space_iff_subset_maximalClass [IsCoatomic (Submodule R M)] {D : Set (Submodule R M)}
    (hD : IsProperClass D) (hmax : maximalClass R M ⊆ D) :
    T1Space (StructureSpace D) ↔ D ⊆ maximalClass R M :=
  t1Space_iff_subset_maximalClass_of_dominated hD fun L hLD ↦ by
    obtain ⟨K, hKmax, hLK⟩ := (eq_top_or_exists_le_coatom L).resolve_left (hD.ne_top hLD)
    exact ⟨K, hmax hKmax, hKmax, hLK⟩

/-- **Corollary 2.12**: if $M$ is a Noetherian $R$-module and a structure space `StructureSpace D`
containing all prime submodules is discrete, then $M$ is an Artinian $R$-module. -/
theorem isArtinian_of_isNoetherian_of_discreteTopology_of_primeClass_subset
    [IsNoetherian R M] {D : Set (Submodule R M)} (hprime : primeClass R M ⊆ D)
    [DiscreteTopology (StructureSpace D)] :
    IsArtinian R M := by
  by_cases hsub : Subsingleton M
  · infer_instance
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have : Module.Finite R M := inferInstance
    have : T1Space (StructureSpace D) := inferInstance
    let A := R ⧸ Module.annihilator R M
    have hA_noeth : IsNoetherianRing A := by
      obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
      let φ : A →ₗ[R] (G → M) := Submodule.liftQ (Module.annihilator R M)
        (LinearMap.pi fun g : G ↦ LinearMap.toSpanSingleton R M (g : M)) fun r hr ↦ by
        ext g
        exact Module.mem_annihilator.mp hr (g : M)
      have hφ_inj : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [mem_bot, Submodule.Quotient.mk_eq_zero, Module.mem_annihilator]
        intro m
        have hm : m ∈ span R (G : Set M) := hG.symm ▸ mem_top
        induction hm using span_induction with
        | mem y hy =>
          exact congrFun (LinearMap.mem_ker.mp hx) ⟨y, hy⟩
        | zero => simp
        | add a b _ _ iha ihb => rw [smul_add, iha, ihb, add_zero]
        | smul c a _ iha => rw [smul_comm, iha, smul_zero]
      exact isNoetherianRing_iff.mpr
        (isNoetherian_of_tower R (isNoetherian_of_injective φ hφ_inj))
    have hkrull : Ring.KrullDimLE 0 A := by
      refine Ring.krullDimLE_zero_iff.mpr fun p _ ↦ ?_
      let P : Ideal R := p.comap (Ideal.Quotient.mk (Module.annihilator R M))
      have hP : P.IsPrime := Ideal.IsPrime.comap _
      have hann : Module.annihilator R M ≤ P := fun r hr ↦ by
        change Ideal.Quotient.mk (Module.annihilator R M) r ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact p.zero_mem
      have hbot : (⊥ : Submodule R M).colon Set.univ ≤ P := fun r hr ↦
        hann (Module.mem_annihilator.mpr fun m ↦ (mem_bot R).mp (mem_colon_univ_iff.mp hr m))
      have : P.IsPrime := hP
      obtain ⟨Q, hQprime, hQcolon⟩ :=
        Submodule.exists_isPrime_colon_eq (R := R) (M := M) (p := P) hbot
      obtain ⟨L, hLmax, hQL⟩ := (eq_top_or_exists_le_coatom Q).resolve_left hQprime.ne_top
      have hQL_eq : Q = L :=
        (t1Space_iff_antichain D).mp ‹T1Space (StructureSpace D)›
          Q (hprime hQprime) L (hprime (maximalClass_subset_primeClass hLmax)) hQL
      subst hQL_eq
      have hPmax : P.IsMaximal := by
        have hsimple : IsSimpleModule R (M ⧸ Q) := isSimpleModule_iff_isCoatom.mpr hLmax
        obtain ⟨x, hxQ⟩ : ∃ x : M, x ∉ Q := by
          by_contra hall
          push Not at hall
          exact hLmax.1 (eq_top_iff.mpr fun y _ ↦ hall y)
        let xbar : M ⧸ Q := Submodule.Quotient.mk x
        have hxbar : xbar ≠ 0 := by
          rw [ne_eq, Submodule.Quotient.mk_eq_zero]
          exact hxQ
        let ψ : R →ₗ[R] (M ⧸ Q) := LinearMap.toSpanSingleton R (M ⧸ Q) xbar
        have hψ_surj : Function.Surjective ψ := IsSimpleModule.toSpanSingleton_surjective R hxbar
        have hker : LinearMap.ker ψ = P := by
          rw [← hQcolon]
          ext r
          simp only [ψ, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, xbar,
            ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_colon_univ_iff]
          exact ⟨fun hrx ↦ mem_colon_univ_iff.mp ((hQprime.mem_or_mem hrx).resolve_left hxQ),
            fun h ↦ h x⟩
        have : IsSimpleModule R (R ⧸ P) := by
          rw [← hker]
          exact (LinearMap.quotKerEquivOfSurjective ψ hψ_surj).isSimpleModule_iff.mpr hsimple
        rw [Ideal.isMaximal_def, ← isSimpleModule_iff_isCoatom]
        exact this
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 ↦ hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
        fun q x hpq hxp hxq ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.isMaximal_iff.mp hPmax).2 (q.comap (Ideal.Quotient.mk _)) r
        (fun t ht ↦ hpq ht) hxp hxq
    have : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    let modAM : Module A M :=
      { smul := fun a m ↦ Quotient.liftOn' a (fun r ↦ r • m) fun r₁ r₂ h ↦
          sub_eq_zero.mp (by
            rw [← sub_smul]
            exact Module.mem_annihilator.mp ((Submodule.quotientRel_def _).mp h) m)
        one_smul := fun m ↦ one_smul R m
        mul_smul := fun a b m ↦ Quotient.inductionOn₂' a b fun r s ↦ mul_smul r s m
        smul_zero := fun a ↦ Quotient.inductionOn' a fun r ↦ smul_zero r
        smul_add := fun a m₁ m₂ ↦ Quotient.inductionOn' a fun r ↦ smul_add r m₁ m₂
        add_smul := fun a b m ↦ Quotient.inductionOn₂' a b fun r s ↦ add_smul r s m
        zero_smul := fun m ↦ zero_smul R m }
    have hfinAM : @Module.Finite A M _ _ modAM := by
      obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
      refine (@Module.finite_def A M _ _ modAM).mpr ⟨G, eq_top_iff.mpr fun m hmtop ↦ ?_⟩
      clear hmtop
      have hm : m ∈ span R (G : Set M) := hG.symm ▸ mem_top
      induction hm using span_induction with
      | mem y hy => exact @subset_span A M _ _ modAM (G : Set M) y hy
      | zero => exact @Submodule.zero_mem A M _ _ modAM _
      | add a b _ _ iha ihb => exact @Submodule.add_mem A M _ _ modAM _ _ _ iha ihb
      | smul r a _ iha =>
        have hsm : modAM.smul (Ideal.Quotient.mk (Module.annihilator R M) r) a = r • a := rfl
        rw [← hsm]
        exact @Submodule.smul_mem A M _ _ modAM _ _ _ iha
    have hArtA : @IsArtinian A M _ _ modAM :=
      @isArtinian_of_fg_of_artinian' A M _ _ modAM _ hfinAM
    let toSubA (N : Submodule R M) : Submodule A M :=
      { toAddSubmonoid := N.toAddSubmonoid
        smul_mem' := fun a _ hx ↦ Quotient.inductionOn' a fun r ↦ N.smul_mem r hx }
    have hmono : StrictMono toSubA := fun _ _ hlt ↦ hlt
    have : WellFoundedLT (Submodule A M) := hArtA
    exact hmono.wellFoundedLT

end SeparationT0T1

/-! ### Lemma 2.13, Theorem 2.14, Corollary 2.15, and Proposition 2.16: Sobriety -/

section Sobriety

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a class $D \subseteq \mathcal{S}(M)$ and a submodule $N \le M$, the $\omega$-hull
$N^\omega = \bigcap \{L \in D \mid N \le L\}$. -/
public abbrev omegaHull := @Submodule.omegaHull

/-- Definitional unfolding of `omegaHull`. -/
theorem omegaHull_def (D : Set (Submodule R M)) (N : Submodule R M) :
    omegaHull D N = sInf {L : Submodule R M | L ∈ D ∧ N ≤ L} :=
  Submodule.omegaHull_def D N

/-- Elementwise membership characterization of `omegaHull`. -/
theorem mem_omegaHull_iff {D : Set (Submodule R M)} {N : Submodule R M} {x : M} :
    x ∈ omegaHull D N ↔ ∀ L ∈ D, N ≤ L → x ∈ L :=
  Submodule.mem_omegaHull_iff

/-- Every submodule $N \le M$ is contained in its $\omega$-hull $N^\omega$. -/
theorem le_omegaHull (D : Set (Submodule R M)) (N : Submodule R M) :
    N ≤ omegaHull D N :=
  Submodule.le_omegaHull D N

/-- If $L \in D$ contains $N$, then $N^\omega \le L$. -/
theorem omegaHull_le_of_mem {D : Set (Submodule R M)} {N L : Submodule R M}
    (hLD : L ∈ D) (hNL : N ≤ L) : omegaHull D N ≤ L :=
  Submodule.omegaHull_le_of_mem hLD hNL

/-- The $\omega$-hull coincides with `sInf` of underlying submodules of `subbasisClosed D N`. -/
theorem omegaHull_eq_sInf_subbasisClosed (D : Set (Submodule R M)) (N : Submodule R M) :
    omegaHull D N = sInf (StructureSpace.val '' StructureSpace.subbasisClosed D N) :=
  Submodule.omegaHull_eq_sInf_subbasisClosed D N

/-- **Lemma 2.13**: whenever $N \in D$, one has $N = N^\omega$. -/
theorem omegaHull_eq_self_of_mem {D : Set (Submodule R M)} {N : Submodule R M} (hND : N ∈ D) :
    omegaHull D N = N :=
  Submodule.omegaHull_eq_self_of_mem hND

/-- In `StructureSpace D`, the subbasis closed set $\mathcal{C}(N^\omega)$ equals
$\mathcal{C}(N)$. -/
theorem subbasisClosed_omegaHull (D : Set (Submodule R M)) (N : Submodule R M) :
    StructureSpace.subbasisClosed D (omegaHull D N) = StructureSpace.subbasisClosed D N :=
  Submodule.subbasisClosed_omegaHull D N

/-- When $N^\omega \in D$, the point $N^\omega$ is a generic point of a subset $C$ of
`StructureSpace D` if and only if $C = \mathcal{C}(N)$. -/
theorem isGenericPoint_omegaHull_iff {D : Set (Submodule R M)} {N : Submodule R M}
    (hN : omegaHull D N ∈ D) {C : Set (StructureSpace D)} :
    IsGenericPoint (⟨omegaHull D N, hN⟩ : StructureSpace D) C ↔
      C = StructureSpace.subbasisClosed D N :=
  Submodule.isGenericPoint_omegaHull_iff hN

/-- **Theorem 2.14 (pointwise generic-point criterion)**: a subbasis closed set $\mathcal{C}(N)$
of `StructureSpace D` has a unique generic point if and only if $N^\omega \in D$ (equivalently,
$N^\omega \in \mathcal{C}(N)$). -/
theorem existsUnique_isGenericPoint_subbasisClosed_iff {D : Set (Submodule R M)}
    {N : Submodule R M} :
    (∃! L : StructureSpace D, IsGenericPoint L (StructureSpace.subbasisClosed D N)) ↔
      omegaHull D N ∈ D :=
  Submodule.existsUnique_isGenericPoint_subbasisClosed_iff

/-- **Theorem 2.14 (global sobriety characterization)**: `StructureSpace D` is quasi-sober (every
nonempty irreducible closed subset has a unique generic point) if and only if $N^\omega \in D$
whenever $\mathcal{C}(N)$ is irreducible. -/
theorem quasiSober_iff_forall_omegaHull_mem (D : Set (Submodule R M)) :
    QuasiSober (StructureSpace D) ↔
      ∀ N : Submodule R M,
        IsIrreducible (StructureSpace.subbasisClosed D N) →
          omegaHull D N ∈ D :=
  Submodule.quasiSober_iff_forall_omegaHull_mem D

end Sobriety

/-- **Corollary 2.15(1)**: the structure space of all proper submodules of $M$ is quasi-sober. -/
theorem quasiSober_properClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    QuasiSober (StructureSpace (properClass R M)) :=
  Submodule.quasiSober_properSubmodules

/-- **Corollary 2.15(2)**: the structure space of prime submodules of $M$ is quasi-sober. -/
theorem quasiSober_primeClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    QuasiSober (StructureSpace (primeClass R M)) := by
  rw [quasiSober_iff_forall_omegaHull_mem]
  intro N hirr
  obtain ⟨P₀, hNP₀⟩ := hirr.nonempty
  rw [mem_primeClass_iff, isPrime_iff]
  refine ⟨fun htop ↦ P₀.property.ne_top (top_unique (htop ▸ omegaHull_le_of_mem P₀.property hNP₀)),
    fun {r m} hrm ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hmH, hrH⟩ := hnot
  have hcover : StructureSpace.subbasisClosed (primeClass R M) N ⊆
      StructureSpace.subbasisClosed (primeClass R M) (N ⊔ span R {m}) ∪
        StructureSpace.subbasisClosed (primeClass R M)
          (N ⊔ LinearMap.range (LinearMap.lsmul R M r)) := by
    intro P hNP
    rcases P.property.mem_or_mem (omegaHull_le_of_mem P.property hNP hrm) with hm | hr
    · exact Or.inl (sup_le hNP (span_le.mpr (Set.singleton_subset_iff.mpr hm)))
    · refine Or.inr (show N ⊔ LinearMap.range (LinearMap.lsmul R M r) ≤ P.val from ?_)
      exact sup_le hNP (LinearMap.range_le_iff_comap.mpr
        (eq_top_iff.mpr fun x _ ↦ mem_colon_univ_iff.mp hr x))
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
      (StructureSpace.subbasisClosed (primeClass R M) (N ⊔ span R {m}))
      (StructureSpace.subbasisClosed (primeClass R M)
        (N ⊔ LinearMap.range (LinearMap.lsmul R M r)))
      (StructureSpace.isClosed_subbasisClosed _)
      (StructureSpace.isClosed_subbasisClosed _) hcover with h1 | h2
  · apply hmH
    rw [omegaHull_def, Submodule.mem_sInf]
    rintro P ⟨hPprime, hNP⟩
    have hmem : (⟨P, hPprime⟩ : StructureSpace (primeClass R M)) ∈
        StructureSpace.subbasisClosed (primeClass R M) (N ⊔ span R {m}) := h1 hNP
    rw [StructureSpace.mem_subbasisClosed_iff] at hmem
    exact (sup_le_iff.mp hmem).2 (mem_span_singleton_self m)
  · apply hrH
    rw [mem_colon_univ_iff]
    intro x
    rw [omegaHull_def, Submodule.mem_sInf]
    rintro P ⟨hPprime, hNP⟩
    have hmem : (⟨P, hPprime⟩ : StructureSpace (primeClass R M)) ∈
        StructureSpace.subbasisClosed (primeClass R M)
          (N ⊔ LinearMap.range (LinearMap.lsmul R M r)) := h2 hNP
    rw [StructureSpace.mem_subbasisClosed_iff] at hmem
    exact (sup_le_iff.mp hmem).2 ⟨x, rfl⟩

/-- **Corollary 2.15(3)**: the structure space of minimal prime submodules of $M$ is
quasi-sober. -/
theorem quasiSober_minPrimeClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    QuasiSober (StructureSpace (minPrimeClass R M)) := by
  rw [quasiSober_iff_forall_omegaHull_mem]
  intro N hirr
  obtain ⟨Q₀, hNQ₀⟩ := hirr.nonempty
  have hHprime : (omegaHull (minPrimeClass R M) N).IsPrime := by
    rw [isPrime_iff]
    refine ⟨fun htop ↦
        Q₀.property.ne_top (top_unique (htop ▸ omegaHull_le_of_mem Q₀.property hNQ₀)),
      fun {r m} hrm ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hmH, hrH⟩ := hnot
    have hcover : StructureSpace.subbasisClosed (minPrimeClass R M) N ⊆
        StructureSpace.subbasisClosed (minPrimeClass R M) (N ⊔ span R {m}) ∪
          StructureSpace.subbasisClosed (minPrimeClass R M)
            (N ⊔ LinearMap.range (LinearMap.lsmul R M r)) := by
      intro Q hNQ
      rcases Q.property.isPrime.mem_or_mem
          (omegaHull_le_of_mem Q.property hNQ hrm) with hm | hr
      · exact Or.inl (sup_le hNQ (span_le.mpr (Set.singleton_subset_iff.mpr hm)))
      · refine Or.inr (show N ⊔ LinearMap.range (LinearMap.lsmul R M r) ≤ Q.val from ?_)
        exact sup_le hNQ (LinearMap.range_le_iff_comap.mpr
          (eq_top_iff.mpr fun x _ ↦ mem_colon_univ_iff.mp hr x))
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
        (StructureSpace.subbasisClosed (minPrimeClass R M) (N ⊔ span R {m}))
        (StructureSpace.subbasisClosed (minPrimeClass R M)
          (N ⊔ LinearMap.range (LinearMap.lsmul R M r)))
        (StructureSpace.isClosed_subbasisClosed _)
        (StructureSpace.isClosed_subbasisClosed _) hcover with h1 | h2
    · apply hmH
      rw [omegaHull_def, Submodule.mem_sInf]
      rintro Q ⟨hQmin, hNQ⟩
      have hmem : (⟨Q, hQmin⟩ : StructureSpace (minPrimeClass R M)) ∈
          StructureSpace.subbasisClosed (minPrimeClass R M) (N ⊔ span R {m}) := h1 hNQ
      rw [StructureSpace.mem_subbasisClosed_iff] at hmem
      exact (sup_le_iff.mp hmem).2 (mem_span_singleton_self m)
    · apply hrH
      rw [mem_colon_univ_iff]
      intro x
      rw [omegaHull_def, Submodule.mem_sInf]
      rintro Q ⟨hQmin, hNQ⟩
      have hmem : (⟨Q, hQmin⟩ : StructureSpace (minPrimeClass R M)) ∈
          StructureSpace.subbasisClosed (minPrimeClass R M)
            (N ⊔ LinearMap.range (LinearMap.lsmul R M r)) := h2 hNQ
      rw [StructureSpace.mem_subbasisClosed_iff] at hmem
      exact (sup_le_iff.mp hmem).2 ⟨x, rfl⟩
  have hHeq : omegaHull (minPrimeClass R M) N = Q₀.val :=
    Q₀.property.eq_of_le hHprime (omegaHull_le_of_mem Q₀.property hNQ₀)
  change omegaHull (minPrimeClass R M) N ∈ minPrimeClass R M
  rw [hHeq]
  exact Q₀.property

/-- **Proposition 2.16(1)**: the structure space of strongly irreducible submodules of $M$ is
quasi-sober. -/
theorem quasiSober_stronglyIrreducibleClass (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    QuasiSober (StructureSpace (stronglyIrreducibleClass R M)) := by
  rw [quasiSober_iff_forall_omegaHull_mem]
  intro N hirr
  obtain ⟨P₀, hNP₀⟩ := hirr.nonempty
  refine ⟨fun hm ↦ P₀.property.ne_top
      (top_unique (hm.eq_top ▸ omegaHull_le_of_mem P₀.property hNP₀)), fun {L K} hLK ↦ ?_⟩
  have hcover : StructureSpace.subbasisClosed (stronglyIrreducibleClass R M) N ⊆
      StructureSpace.subbasisClosed (stronglyIrreducibleClass R M) L ∪
        StructureSpace.subbasisClosed (stronglyIrreducibleClass R M) K := by
    intro P hNP
    exact P.property.2 (hLK.trans (omegaHull_le_of_mem P.property hNP))
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
      (StructureSpace.subbasisClosed (stronglyIrreducibleClass R M) L)
      (StructureSpace.subbasisClosed (stronglyIrreducibleClass R M) K)
      (StructureSpace.isClosed_subbasisClosed L)
      (StructureSpace.isClosed_subbasisClosed K) hcover with hL | hK
  · exact Or.inl (le_sInf fun P ⟨hP, hNP⟩ ↦ hL (show (⟨P, hP⟩ : StructureSpace _) ∈ _ from hNP))
  · exact Or.inr (le_sInf fun P ⟨hP, hNP⟩ ↦ hK (show (⟨P, hP⟩ : StructureSpace _) ∈ _ from hNP))

/-- **Proposition 2.16(2)**: the structure space of semiprime (prime-intersection) submodules of
$M$ is quasi-sober. -/
theorem quasiSober_semiprimeClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    QuasiSober (StructureSpace (semiprimeClass R M)) := by
  rw [quasiSober_iff_forall_omegaHull_mem]
  intro N hirr
  obtain ⟨P₀, hNP₀⟩ := hirr.nonempty
  rw [omegaHull_def]
  exact IsPrimeInter.sInf ⟨P₀.val, P₀.property, hNP₀⟩ fun _ hL ↦ hL.1

/-- **Proposition 2.16(3)**: the structure space of extraordinary submodules of $M$ is
quasi-sober. -/
theorem quasiSober_extraordinaryClass (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    QuasiSober (StructureSpace (extraordinaryClass R M)) := by
  rw [quasiSober_iff_forall_omegaHull_mem]
  intro N hirr
  obtain ⟨P₀, hNP₀⟩ := hirr.nonempty
  refine ⟨fun htop ↦ P₀.property.ne_top
      (top_unique (htop ▸ omegaHull_le_of_mem P₀.property hNP₀)), fun {L K} hL hK hLK ↦ ?_⟩
  have hcover : StructureSpace.subbasisClosed (extraordinaryClass R M) N ⊆
      StructureSpace.subbasisClosed (extraordinaryClass R M) L ∪
        StructureSpace.subbasisClosed (extraordinaryClass R M) K := by
    intro P hNP
    exact P.property.2 hL hK (hLK.trans (omegaHull_le_of_mem P.property hNP))
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible)
      (StructureSpace.subbasisClosed (extraordinaryClass R M) L)
      (StructureSpace.subbasisClosed (extraordinaryClass R M) K)
      (StructureSpace.isClosed_subbasisClosed L)
      (StructureSpace.isClosed_subbasisClosed K) hcover with hLsub | hKsub
  · exact Or.inl (le_sInf fun P ⟨hP, hNP⟩ ↦ hLsub (show (⟨P, hP⟩ : StructureSpace _) ∈ _ from hNP))
  · exact Or.inr (le_sInf fun P ⟨hP, hNP⟩ ↦ hKsub (show (⟨P, hP⟩ : StructureSpace _) ∈ _ from hNP))

/-! ### Theorem 2.17, Lemma 2.18, and Corollary 2.19: Spectrality -/

section Spectrality

/-- **Lemma 2.18**: any quasi-compact, open, sober subspace $S$ of a spectral space $X$ is
itself a spectral space. -/
theorem spectralSpace_of_isOpen_of_compactSpace_of_quasiSober
    {X : Type*} [TopologicalSpace X] [SpectralSpace X] {S : Set X}
    (hcomp : CompactSpace S) (hopen : IsOpen S) (hsober : QuasiSober S) :
    SpectralSpace S := by
  have := hcomp
  have := hsober
  exact Submodule.spectralSpace_of_isOpen_of_compactSpace_of_quasiSober
    IsEmbedding.subtypeVal (by simpa using hopen)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Theorem 2.17 (repaired)**: for any finitely generated $R$-module $M$, the structure space
of all proper submodules is a spectral space. -/
theorem spectralSpace_properClass_of_moduleFinite [Module.Finite R M] :
    SpectralSpace (StructureSpace (properClass R M)) :=
  Submodule.spectralSpace_properSubmodules_of_moduleFinite

/-- **Corollary 2.19**: if $M$ is a Noetherian $R$-module, then a structure space
`StructureSpace D` is spectral if and only if it is quasi-sober. -/
theorem spectralSpace_iff_quasiSober_of_isNoetherian [IsNoetherian R M]
    (D : Set (Submodule R M)) :
    SpectralSpace (StructureSpace D) ↔ QuasiSober (StructureSpace D) :=
  Submodule.spectralSpace_structureSpace_iff_quasiSober_of_isNoetherian D

end Spectrality

end Papers.arxiv_2304_07692
