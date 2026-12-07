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

public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.NoetherianSpace
public import Papers.arxiv_2304_07692.StructureSpace

import Mathlib.Order.Atoms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Quasi-Compactness and Noetherianity of Structure Spaces (Subsection 2.1)

This module formalizes Subsection 2.1 (Theorems 2.2, 2.3, and 2.6, Corollaries 2.4 and 2.7, and
Proposition 2.5, `main.tex:141-208`) of Amartya Goswami, *Topological properties of some classes
of submodules* (`arXiv:2304.07692v1`).

## Main declarations

- `Papers.arxiv_2304_07692.compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top`
  and `Papers.arxiv_2304_07692.compactSpace_of_moduleFinite_of_maximalClass_subset`:
  quasi-compactness of structure spaces of finitely generated modules when every proper submodule
  is dominated by a member of the class (in particular, when the class contains all maximal
  submodules), together with specializations to the distinguished classes (Theorem 2.2 and
  Corollary 2.4).
- `Papers.arxiv_2304_07692.exists_isCoatom_of_isLeftPerfect`,
  `Papers.arxiv_2304_07692.exists_le_isCoatom_of_isLeftPerfect`,
  `Papers.arxiv_2304_07692.compactSpace_self_of_isLeftPerfect_of_maximalClass_subset`, and
  `Papers.arxiv_2304_07692.compactSpace_of_isLeftPerfect_of_moduleFinite_of_maximalClass_subset`:
  existence of maximal submodules over commutative left-perfect rings and quasi-compactness of
  structure spaces of the ring and of finitely generated modules when all maximal submodules belong
  to the class (Theorem 2.3).
- `Papers.arxiv_2304_07692.maximalClass_subset_fgProperClass_of_compactSpace`: if the structure
  space of finitely generated proper submodules is quasi-compact, then every maximal submodule is
  finitely generated (Proposition 2.5).
- `Papers.arxiv_2304_07692.compactSpace_of_isNoetherian` and
  `Papers.arxiv_2304_07692.noetherianSpace_of_isNoetherian`: every structure space of a
  Noetherian module is quasi-compact and Noetherian (Theorem 2.6 and Corollary 2.7).

## Source correspondence

- Theorem 2.2 (`main.tex:147-149`):
  `compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top`,
  `compactSpace_of_moduleFinite_of_maximalClass_subset`.
- Theorem 2.3 (`main.tex:158-160`):
  `exists_isCoatom_of_isLeftPerfect`, `exists_le_isCoatom_of_isLeftPerfect`,
  `compactSpace_self_of_isLeftPerfect_of_maximalClass_subset`,
  `compactSpace_of_isLeftPerfect_of_moduleFinite_of_maximalClass_subset`.
- Corollary 2.4 (`main.tex:172-174`): `compactSpace_properClass_of_moduleFinite`,
  `compactSpace_maximalClass_of_moduleFinite`, `compactSpace_primeClass_of_moduleFinite`,
  `compactSpace_semiprimeClass_of_moduleFinite`, `compactSpace_primaryClass_of_moduleFinite`,
  `compactSpace_radicalClass_of_moduleFinite`, `compactSpace_irreducibleClass_of_moduleFinite`,
  `compactSpace_completelyIrreducibleClass_of_moduleFinite`,
  `compactSpace_stronglyIrreducibleClass_of_isPrincipal_top`,
  `compactSpace_extraordinaryClass_of_isPrincipal_top`,
  `compactSpace_fgProperClass_of_isNoetherianRing`.
- Proposition 2.5 (`main.tex:181-183`): `maximalClass_subset_fgProperClass_of_compactSpace`.
- Theorem 2.6 (`main.tex:192-194`): `compactSpace_of_isNoetherian`.
- Corollary 2.7 (`main.tex:205-207`): `noetherianSpace_of_isNoetherian`.

## Formalization notes

- In `arXiv:2304.07692v1`, Theorem 2.2 states quasi-compactness for every structure space
  $\mathcal{D}(M)$ of a finitely generated module, assuming implicitly that
  $\mathcal{C}(T) = \emptyset \implies T = M$. That implication requires every proper submodule to
  be contained in a member of $\mathcal{D}(M)$ (e.g. `maximalClass R M ⊆ D`); without it,
  $\mathcal{D}(R) = \mathrm{fgProperClass}(R)$ for $R = \mathbb{Q}[x_0, x_1, \dots]$ gives a
  counterexample (`Errata.lean`; see also `README.md` `## Formalization Notes`).
- Theorem 2.3 and Corollary 2.4 omit the finite generation hypothesis on $M$ (the proof writes
  $1 \in \sum_\lambda N_\lambda$, conflating $M$ with $R$); for an infinite-dimensional vector
  space $M = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$ over the field $\mathbb{Q}$, the structure
  space of proper submodules is not quasi-compact (`Errata.lean`; see also `README.md`
  `## Formalization Notes`).
- In Corollary 2.4 (`main.tex:172-174`), `stronglyIrreducibleClass` and `extraordinaryClass`
  additionally require $M$ to be cyclic (`[(⊤ : Submodule R M).IsPrincipal]`), as shown by the
  $2$-generated left-perfect counterexample in `Errata.lean`; `fgProperClass` holds under
  `[IsNoetherianRing R] [Module.Finite R M]`.
- `maximalClass_subset_fgProperClass_of_compactSpace` generalizes Proposition 2.5
  (`main.tex:181-183`) by dropping the redundant hypothesis that $R$ is a perfect ring.
-/

public section

namespace Papers.arxiv_2304_07692

open Submodule Topology TopologicalSpace

/-! ### Alexander subbasis helpers for structure spaces -/

section SubbasisCompactness

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma compactSpace_of_subbasisClosed_iSup_finset (D : Set (Submodule R M))
    (hfin : ∀ (f : Submodule R M → Submodule R M),
      StructureSpace.subbasisClosed D (⨆ N, f N) = ∅ →
        ∃ t : Finset (Submodule R M), StructureSpace.subbasisClosed D (⨆ N ∈ t, f N) = ∅) :
    CompactSpace (StructureSpace D) := by
  classical
  refine isCompact_univ_iff.mp
    (isCompact_generateFrom (StructureSpace.topologicalSpace_eq_generateFrom D)
      fun P hP hcov ↦ ?_)
  choose g hg using fun U : P ↦ hP U.2
  let f : Submodule R M → Submodule R M := fun N ↦
    if h : ∃ U : P, g U = N then N else ⊥
  have hemp : StructureSpace.subbasisClosed D (⨆ N, f N) = ∅ := by
    rw [← StructureSpace.iInter_subbasisClosed, Set.eq_empty_iff_forall_notMem]
    intro L hLinter
    obtain ⟨U, hUP, hLU⟩ := Set.mem_sUnion.mp (hcov (Set.mem_univ L))
    have hLU' : L ∈ StructureSpace.subbasisClosed D (f (g ⟨U, hUP⟩)) :=
      Set.mem_iInter.mp hLinter (g ⟨U, hUP⟩)
    have hfeq : f (g ⟨U, hUP⟩) = g ⟨U, hUP⟩ := by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨⟨U, hUP⟩, rfl⟩)
    rw [hfeq, StructureSpace.mem_subbasisClosed_iff] at hLU'
    have hUeq : (StructureSpace.subbasisClosed D (g ⟨U, hUP⟩))ᶜ = U := hg ⟨U, hUP⟩
    rw [← hUeq] at hLU
    exact hLU hLU'
  obtain ⟨t, ht⟩ := hfin f hemp
  by_cases hP_empty : IsEmpty P
  · refine ⟨∅, Set.empty_subset P, Set.finite_empty, fun L hLs ↦ ?_⟩
    obtain ⟨U, hUP, _⟩ := Set.mem_sUnion.mp (hcov hLs)
    exact False.elim (hP_empty.false ⟨U, hUP⟩)
  · rw [not_isEmpty_iff] at hP_empty
    let pick : Submodule R M → P := fun N ↦
      if h : ∃ U : P, g U = N then h.choose else Classical.arbitrary P
    let Q : Set (Set (StructureSpace D)) := Subtype.val '' (t.image pick : Set P)
    refine ⟨Q, ?_, (t.image pick).finite_toSet.image Subtype.val, fun L _ ↦ ?_⟩
    · rintro _ ⟨U, _, rfl⟩
      exact U.2
    · have hLnot : L ∉ StructureSpace.subbasisClosed D (⨆ N ∈ (t : Set (Submodule R M)), f N) :=
        ht ▸ Set.notMem_empty L
      rw [← StructureSpace.biInter_subbasisClosed (t : Set (Submodule R M)) f] at hLnot
      simp only [Finset.mem_coe, Set.mem_iInter, StructureSpace.mem_subbasisClosed_iff,
        not_forall] at hLnot
      obtain ⟨N, hNt, hNL⟩ := hLnot
      have hex : ∃ U : P, g U = N := by
        by_contra hno
        have hbot : f N = ⊥ := by
          dsimp only [f]
          split_ifs
          rfl
        exact hNL (hbot ▸ bot_le)
      let U₀ : P := hex.choose
      have hU₀g : g U₀ = N := hex.choose_spec
      have hpick : pick N = U₀ := by
        dsimp only [pick]
        split_ifs
        rfl
      have hfeq₀ : f N = N := by
        dsimp only [f]
        split_ifs
        rfl
      rw [hfeq₀] at hNL
      refine Set.mem_sUnion.mpr ⟨U₀.1, ⟨U₀, Finset.mem_coe.mpr ?_, rfl⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨N, hNt, hpick⟩
      · have hU₀eq : (StructureSpace.subbasisClosed D (g U₀))ᶜ = U₀.1 := hg U₀
        rw [← hU₀eq, hU₀g]
        exact hNL

private lemma exists_finset_iSup_eq_top_of_fg [Module.Finite R M] {ι : Type*}
    (f : ι → Submodule R M) (htop : (⨆ i, f i) = ⊤) :
    ∃ s : Finset ι, (⨆ i ∈ s, f i) = ⊤ := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hmem : ∀ g : M, ∃ sg : Finset ι, g ∈ G → g ∈ ⨆ i ∈ sg, f i := by
    intro g
    by_cases hgG : g ∈ G
    · have hg : g ∈ ⨆ i, f i := htop ▸ mem_top
      obtain ⟨sg, hsg⟩ := mem_iSup_iff_exists_finset.mp hg
      exact ⟨sg, fun _ ↦ hsg⟩
    · exact ⟨∅, fun h ↦ absurd h hgG⟩
  choose sg hsg using hmem
  refine ⟨G.biUnion sg, eq_top_iff.mpr ?_⟩
  rw [← hG, span_le]
  intro g hgG
  have h1 : (⨆ i ∈ sg g, f i) ≤ ⨆ i ∈ G.biUnion sg, f i :=
    iSup₂_mono' fun i hi ↦ ⟨i, Finset.mem_biUnion.mpr ⟨g, hgG, hi⟩, le_rfl⟩
  exact h1 (hsg g hgG)

end SubbasisCompactness

/-! ### Theorem 2.2 and Corollary 2.4: Finitely generated modules -/

section FinitelyGenerated

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Theorem 2.2 (general criterion)**: if $M$ is a finitely generated $R$-module and a proper
class $D$ satisfies $\mathcal{C}(N) = \emptyset \implies N = \top$, then `StructureSpace D` is
quasi-compact. -/
theorem compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top [Module.Finite R M]
    {D : Set (Submodule R M)} (hD : IsProperClass D)
    (hempty : ∀ N : Submodule R M, StructureSpace.subbasisClosed D N = ∅ → N = ⊤) :
    CompactSpace (StructureSpace D) := by
  refine compactSpace_of_subbasisClosed_iSup_finset D fun f hsup ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_iSup_eq_top_of_fg f (hempty _ hsup)
  exact ⟨s, hs ▸ hD.subbasisClosed_top⟩

/-- **Theorem 2.2 (repaired)**: if $M$ is a finitely generated $R$-module and $D$ is a proper class
containing all maximal submodules of $M$, then `StructureSpace D` is quasi-compact. -/
theorem compactSpace_of_moduleFinite_of_maximalClass_subset [Module.Finite R M]
    {D : Set (Submodule R M)} (hD : IsProperClass D) (hmax : maximalClass R M ⊆ D) :
    CompactSpace (StructureSpace D) := by
  refine compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top hD fun N hN ↦ ?_
  by_contra hne
  obtain ⟨L, hLmax, hNL⟩ := (eq_top_or_exists_le_coatom N).resolve_left hne
  have hLD : L ∈ D := hmax hLmax
  exact Set.notMem_empty (⟨L, hLD⟩ : StructureSpace D) (hN ▸ hNL)

/-- For a finitely generated module $M$, the structure space of all proper submodules is
quasi-compact. -/
theorem compactSpace_properClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (properClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_properClass
    maximalClass_subset_properClass

/-- For a finitely generated module $M$, the structure space of maximal submodules is
quasi-compact. -/
theorem compactSpace_maximalClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (maximalClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_maximalClass (fun _ h ↦ h)

/-- For a finitely generated module $M$, the structure space of prime submodules is
quasi-compact. -/
theorem compactSpace_primeClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (primeClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_primeClass
    maximalClass_subset_primeClass

/-- For a finitely generated module $M$, the structure space of semiprime (prime-intersection)
submodules is quasi-compact. -/
theorem compactSpace_semiprimeClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (semiprimeClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_semiprimeClass
    maximalClass_subset_semiprimeClass

/-- For a finitely generated module $M$, the structure space of primary submodules is
quasi-compact. -/
theorem compactSpace_primaryClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (primaryClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_primaryClass
    maximalClass_subset_primaryClass

/-- For a finitely generated module $M$, the structure space of radical submodules is
quasi-compact. -/
theorem compactSpace_radicalClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (radicalClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_radicalClass
    maximalClass_subset_radicalClass

/-- For a finitely generated module $M$, the structure space of irreducible submodules is
quasi-compact. -/
theorem compactSpace_irreducibleClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (irreducibleClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_irreducibleClass
    maximalClass_subset_irreducibleClass

/-- For a finitely generated module $M$, the structure space of completely irreducible submodules
is quasi-compact. -/
theorem compactSpace_completelyIrreducibleClass_of_moduleFinite [Module.Finite R M] :
    CompactSpace (StructureSpace (completelyIrreducibleClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_completelyIrreducibleClass
    maximalClass_subset_completelyIrreducibleClass

/-- For a cyclic module $M$, the structure space of strongly irreducible submodules is
quasi-compact. -/
theorem compactSpace_stronglyIrreducibleClass_of_isPrincipal_top
    [(⊤ : Submodule R M).IsPrincipal] :
    CompactSpace (StructureSpace (stronglyIrreducibleClass R M)) := by
  have : Module.Finite R M :=
    Module.finite_def.mpr (Submodule.IsPrincipal.fg ‹(⊤ : Submodule R M).IsPrincipal›)
  exact compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_stronglyIrreducibleClass
    maximalClass_subset_stronglyIrreducibleClass_of_isPrincipal_top

/-- For a cyclic module $M$, the structure space of extraordinary submodules is quasi-compact. -/
theorem compactSpace_extraordinaryClass_of_isPrincipal_top
    [(⊤ : Submodule R M).IsPrincipal] :
    CompactSpace (StructureSpace (extraordinaryClass R M)) := by
  have : Module.Finite R M :=
    Module.finite_def.mpr (Submodule.IsPrincipal.fg ‹(⊤ : Submodule R M).IsPrincipal›)
  exact compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_extraordinaryClass
    maximalClass_subset_extraordinaryClass_of_isPrincipal_top

/-- For a finitely generated module $M$ over a Noetherian ring $R$, the structure space of
finitely generated proper submodules is quasi-compact. -/
theorem compactSpace_fgProperClass_of_isNoetherianRing
    [IsNoetherianRing R] [Module.Finite R M] :
    CompactSpace (StructureSpace (fgProperClass R M)) :=
  compactSpace_of_moduleFinite_of_maximalClass_subset isProperClass_fgProperClass
    fun L hL ↦ ⟨hL.1, IsNoetherian.noetherian L⟩

end FinitelyGenerated

/-! ### Theorem 2.3 and Proposition 2.5: Perfect rings and finitely generated submodules -/

section PerfectRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every nontrivial module $M$ over a commutative left-perfect ring $R$ possesses at least one
maximal submodule (`IsCoatom`). -/
theorem exists_isCoatom_of_isLeftPerfect (hR : Ring.IsLeftPerfect R) [Nontrivial M] :
    ∃ L : Submodule R M, IsCoatom L := by
  classical
  have h5 := ((Ring.isLeftPerfect_tfae R).out 1 5).mp hR
  let J := Ideal.jacobson (⊥ : Ideal R)
  have : IsSemisimpleRing (R ⧸ J) := h5.1
  have hJtnil : J.IsTNilpotent := h5.2
  have hJne : J • (⊤ : Submodule R M) ≠ ⊤ := fun htop ↦
    not_subsingleton M (hJtnil.nakayama htop)
  let V := M ⧸ J • (⊤ : Submodule R M)
  have : Nontrivial V := Submodule.Quotient.nontrivial_iff.mpr hJne
  have : IsSemisimpleModule R V := TauCeti.isSemisimpleModule_quotient_smul_top R J M
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : Submodule R V := span R {v}
  have hSbot : S ≠ ⊥ := fun hbot ↦ hv ((mem_bot R).mp (hbot ▸ mem_span_singleton_self v))
  have : Module.Finite R S := Module.Finite.iff_fg.mpr (fg_span_singleton v)
  have hS_bot_ne_top : (⊥ : Submodule R S) ≠ ⊤ := fun htop ↦
    hSbot (eq_bot_iff.mpr fun x hx ↦ by
      have hx' : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule R S) := htop.symm ▸ mem_top
      exact congrArg Subtype.val ((mem_bot R).mp hx'))
  obtain ⟨K₀, hK₀, _⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule R S)).resolve_left hS_bot_ne_top
  obtain ⟨W, hdisj, hcodisj⟩ :=
    (inferInstance : ComplementedLattice (Submodule R V)).exists_isCompl S
  let L_V : Submodule R V := K₀.map S.subtype ⊔ W
  have hv_not_LV : v ∉ L_V := by
    intro hvLV
    obtain ⟨k, hk, w, hw, hkw⟩ := mem_sup.mp hvLV
    obtain ⟨s, hsK₀, rfl⟩ := hk
    have hw_in_S : w ∈ S := by
      have hdiff : v - (s : V) ∈ S := S.sub_mem (mem_span_singleton_self v) s.2
      have heq : v - (s : V) = w := sub_eq_of_eq_add' hkw.symm
      rwa [← heq]
    have hw0 : w = 0 := (mem_bot R).mp (hdisj.le_bot ⟨hw_in_S, hw⟩)
    have hvs : (⟨v, mem_span_singleton_self v⟩ : S) = s := Subtype.ext (by simp [← hkw, hw0])
    exact hK₀.1 (eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨r, hr⟩ := mem_span_singleton.mp z.2
      have hz : z = r • (⟨v, mem_span_singleton_self v⟩ : S) := Subtype.ext hr.symm
      rw [hz, hvs]
      exact K₀.smul_mem r hsK₀)
  have hLV_coatom : IsCoatom L_V := by
    refine ⟨fun htop ↦ hv_not_LV (htop.symm ▸ mem_top), fun U hlt ↦ ?_⟩
    have hK₀_lt : K₀ < U.comap S.subtype := by
      refine lt_of_le_of_ne (fun z hz ↦ hlt.le (mem_sup_left ⟨z, hz, rfl⟩)) fun heq ↦ hlt.ne ?_
      refine le_antisymm hlt.le fun u huU ↦ ?_
      obtain ⟨s, hsS, w, hwW, rfl⟩ := mem_sup.mp (hcodisj.top_le (mem_top : u ∈ ⊤))
      have hsU : s ∈ U := by
        have hsub : s + w - w ∈ U := U.sub_mem huU (hlt.le (mem_sup_right hwW))
        simpa using hsub
      have hsK₀ : (⟨s, hsS⟩ : S) ∈ K₀ := heq ▸ hsU
      exact mem_sup.mpr ⟨s, ⟨⟨s, hsS⟩, hsK₀, rfl⟩, w, hwW, rfl⟩
    have hSU : S ≤ U := fun s hsS ↦ by
      have hmem : (⟨s, hsS⟩ : S) ∈ U.comap S.subtype := by rw [hK₀.2 _ hK₀_lt]; exact mem_top
      exact hmem
    have hWU : W ≤ U := le_sup_right.trans hlt.le
    exact eq_top_iff.mpr (hcodisj hSU hWU)
  exact ⟨L_V.comap (J • (⊤ : Submodule R M)).mkQ, mem_maximalClass_comap_mkQ_iff.mpr hLV_coatom⟩

/-- Over a commutative left-perfect ring $R$, every proper submodule $N \neq \top$ of any
$R$-module $M$ is contained in a maximal submodule of $M$. -/
theorem exists_le_isCoatom_of_isLeftPerfect (hR : Ring.IsLeftPerfect R) {N : Submodule R M}
    (hN : N ≠ ⊤) : ∃ L : Submodule R M, IsCoatom L ∧ N ≤ L := by
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  obtain ⟨L', hL'⟩ := exists_isCoatom_of_isLeftPerfect hR (M := M ⧸ N)
  exact ⟨L'.comap N.mkQ, mem_maximalClass_comap_mkQ_iff.mpr hL', le_comap_mkQ N L'⟩

/-- **Theorem 2.3 (ring case)**: over a commutative left-perfect ring $R$, for any proper class
$D$ of ideals of $R$ containing all maximal ideals, `StructureSpace D` is quasi-compact. -/
theorem compactSpace_self_of_isLeftPerfect_of_maximalClass_subset
    (hR : Ring.IsLeftPerfect R) {D : Set (Submodule R R)} (hD : IsProperClass D)
    (hmax : maximalClass R R ⊆ D) :
    CompactSpace (StructureSpace D) := by
  refine compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top hD fun N hemp ↦ ?_
  by_contra hN
  obtain ⟨L, hLmax, hNL⟩ := exists_le_isCoatom_of_isLeftPerfect hR hN
  have hmem : (⟨L, hmax hLmax⟩ : StructureSpace D) ∈ StructureSpace.subbasisClosed D N := hNL
  rw [hemp] at hmem
  exact Set.notMem_empty _ hmem

/-- **Theorem 2.3 (module case)**: over a commutative left-perfect ring $R$, for any finitely
generated $R$-module $M$ and any proper class $D$ of submodules of $M$ containing all maximal
submodules, `StructureSpace D` is quasi-compact. -/
theorem compactSpace_of_isLeftPerfect_of_moduleFinite_of_maximalClass_subset
    (hR : Ring.IsLeftPerfect R) [Module.Finite R M] {D : Set (Submodule R M)}
    (hD : IsProperClass D) (hmax : maximalClass R M ⊆ D) :
    CompactSpace (StructureSpace D) := by
  refine compactSpace_of_moduleFinite_of_subbasisClosed_eq_empty_imp_eq_top hD fun N hemp ↦ ?_
  by_contra hN
  obtain ⟨L, hLmax, hNL⟩ := exists_le_isCoatom_of_isLeftPerfect hR hN
  have hmem : (⟨L, hmax hLmax⟩ : StructureSpace D) ∈ StructureSpace.subbasisClosed D N := hNL
  rw [hemp] at hmem
  exact Set.notMem_empty _ hmem

end PerfectRing

/-- **Proposition 2.5**: if the structure space of finitely generated proper submodules of $M$ is
quasi-compact, then it contains every maximal submodule of $M$ (i.e., every maximal submodule is
finitely generated). -/
theorem maximalClass_subset_fgProperClass_of_compactSpace
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [CompactSpace (StructureSpace (fgProperClass R M))] :
    maximalClass R M ⊆ fgProperClass R M := by
  classical
  intro L hL
  by_contra hnotFG
  let f : L → Submodule R M := fun x ↦ span R {(x : M)}
  have hne_iInter :
      (⋂ x : L, StructureSpace.subbasisClosed (fgProperClass R M) (f x)).Nonempty := by
    rw [← Set.univ_inter (⋂ x : L, StructureSpace.subbasisClosed (fgProperClass R M) (f x))]
    refine IsCompact.inter_iInter_nonempty isCompact_univ
      (t := fun x : L ↦ StructureSpace.subbasisClosed (fgProperClass R M) (f x))
      (fun x ↦ StructureSpace.isClosed_subbasisClosed (f x)) fun s ↦ ?_
    let N_s : Submodule R M := span R ((fun x : L ↦ (x : M)) '' (s : Set L))
    have hN_s_le : N_s ≤ L := by
      refine span_le.mpr ?_
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hN_s_mem : N_s ∈ fgProperClass R M :=
      ⟨fun htop ↦ hL.1 (top_unique (htop ▸ hN_s_le)),
        ⟨s.image Subtype.val, by simp [N_s]⟩⟩
    refine ⟨⟨N_s, hN_s_mem⟩, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter, StructureSpace.mem_subbasisClosed_iff]
    intro x hxs
    exact span_le.mpr (Set.singleton_subset_iff.mpr (subset_span ⟨x, hxs, rfl⟩))
  obtain ⟨T, hT⟩ := hne_iInter
  rw [StructureSpace.iInter_subbasisClosed, StructureSpace.mem_subbasisClosed_iff] at hT
  have hLT : L ≤ T.val := fun x hx ↦
    le_iSup f ⟨x, hx⟩ (mem_span_singleton_self x) |> fun hmem ↦ hT hmem
  have hLeq : L = T.val := le_antisymm hLT fun x hxT ↦ by
    by_contra hxL
    have hlt : L < T.val := lt_of_le_of_ne hLT fun heq ↦ hxL (heq ▸ hxT)
    exact T.property.1 (hL.2 T.val hlt)
  exact hnotFG ⟨hL.1, hLeq ▸ T.property.2⟩

/-! ### Theorem 2.6 and Corollary 2.7: Noetherian modules -/

section Noetherian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Theorem 2.6**: if $M$ is a Noetherian $R$-module, then every structure space
`StructureSpace D` is quasi-compact. -/
theorem compactSpace_of_isNoetherian [IsNoetherian R M] (D : Set (Submodule R M)) :
    CompactSpace (StructureSpace D) :=
  Submodule.compactSpace_structureSpace_of_isNoetherian D

/-- **Corollary 2.7**: if $M$ is a Noetherian $R$-module, then every structure space
`StructureSpace D` is a Noetherian topological space. -/
theorem noetherianSpace_of_isNoetherian [IsNoetherian R M] (D : Set (Submodule R M)) :
    NoetherianSpace (StructureSpace D) :=
  Submodule.noetherianSpace_structureSpace_of_isNoetherian D

end Noetherian

end Papers.arxiv_2304_07692
