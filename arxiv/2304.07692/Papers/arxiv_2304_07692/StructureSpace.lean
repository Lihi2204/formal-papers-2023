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

public import PaperLib.RingTheory.Spectrum.SubmoduleStructureSpace
public import Papers.arxiv_2304_07692.Defs

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Inseparable

/-!
# Structure Spaces of Submodule Classes and Quotient Correspondences (Section 2 Opening)

This module formalizes the opening of Section 2 (`\label{ssms}`,
`main.tex:110-140`) of Amartya Goswami, *Topological properties of some classes of submodules*
(`arXiv:2304.07692v1`), together with quotient-pullback and pushforward membership equivalences
for the distinguished submodule classes along `Submodule.mkQ`.

For a class $D \subseteq \mathcal{S}(M)$ of submodules of an $R$-module $M$, we reuse the canonical
`PaperLib` carrier `Submodule.StructureSpace`
(`PaperLib.RingTheory.Spectrum.SubmoduleStructureSpace`) and expose:
1. The structure space carrier alias `StructureSpace` (`@Submodule.StructureSpace`) and subbasis
   closed sets $\mathcal{C}(N) = \{L \in D \mid N \le L\}$ (`StructureSpace.subbasisClosed`).
2. All five properties of Lemma 2.1 (`\label{bpvs}`, `main.tex:120-134`): antitonicity
   (`subbasisClosed_anti`), boundary values $\mathcal{C}(\bot) = \top$ and
   $\mathcal{C}(\top) = \emptyset$ (`subbasisClosed_bot`, `IsProperClass.subbasisClosed_top`),
   arbitrary and finite intersections (`iInter_subbasisClosed`, `biInter_subbasisClosed`,
   `subbasisClosed_sup`), union-intersection inclusion (`subbasisClosed_union_subset_inf`), and
   prime-radical inclusion (`subbasisClosed_primeRadical_subset`).
3. The top-module predicates (`IsTopModuleFor`, `IsTopModule`) and the Zariski closed-basis
   property (`IsTopModuleFor.eq_sInter_subbasisClosed`), the subbasis topology
   (`Submodule.StructureSpace.instTopologicalSpace`), specialization order (`specializes_iff_le`),
   singleton closures (`closure_singleton_eq_subbasisClosed`), and the topological `IsEmbedding`
   `StructureSpace.toWithLower` into `Topology.WithLower (Submodule R M)`.

## Main declarations

- `Papers.arxiv_2304_07692.StructureSpace`,
  `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed`,
  `Papers.arxiv_2304_07692.IsTopModuleFor`, `Papers.arxiv_2304_07692.IsTopModule`,
  `Papers.arxiv_2304_07692.IsTopModuleFor.eq_sInter_subbasisClosed`: structure space carrier,
  subbasis closed sets, and top-module Zariski closed-basis property.
- `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed_anti`,
  `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed_bot`,
  `Papers.arxiv_2304_07692.IsProperClass.subbasisClosed_top`,
  `Papers.arxiv_2304_07692.IsProperClass.iInter_all_subbasisClosed_eq_empty`,
  `Papers.arxiv_2304_07692.StructureSpace.iInter_subbasisClosed`,
  `Papers.arxiv_2304_07692.StructureSpace.biInter_subbasisClosed`,
  `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed_sup`,
  `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed_union_subset_inf`,
  `Papers.arxiv_2304_07692.StructureSpace.subbasisClosed_primeRadical_subset`: Lemma 2.1.
- `Papers.arxiv_2304_07692.StructureSpace.specializes_iff_le`,
  `Papers.arxiv_2304_07692.StructureSpace.closure_singleton_eq_subbasisClosed`,
  `Papers.arxiv_2304_07692.StructureSpace.isInducing_toWithLower`,
  `Papers.arxiv_2304_07692.StructureSpace.isEmbedding_toWithLower`: specialization order,
  singleton closures, and lower-topology embedding into `Topology.WithLower (Submodule R M)`.
- Quotient membership equivalences `mem_properClass_comap_mkQ_iff`,
  `mem_maximalClass_comap_mkQ_iff`, `mem_primeClass_comap_mkQ_iff`,
  `mem_semiprimeClass_comap_mkQ_iff`, `mem_radicalClass_comap_mkQ_iff`,
  `mem_primaryClass_comap_mkQ_iff`, `mem_irreducibleClass_comap_mkQ_iff`,
  `mem_completelyIrreducibleClass_comap_mkQ_iff` (and their `map_mkQ` counterparts).

## Source correspondence

- Equation (2.1) (`\label{vsl}`, `main.tex:113-115`): `StructureSpace.subbasisClosed`.
- Lemma 2.1 (`\label{bpvs}`, `main.tex:120-134`):
  - (1): `StructureSpace.subbasisClosed_anti`.
  - (2): `StructureSpace.subbasisClosed_bot`, `IsProperClass.subbasisClosed_top`,
    `IsProperClass.iInter_all_subbasisClosed_eq_empty`.
  - (3): `StructureSpace.iInter_subbasisClosed`,
    `StructureSpace.biInter_subbasisClosed`, `StructureSpace.subbasisClosed_sup`.
  - (4): `StructureSpace.subbasisClosed_union_subset_inf`.
  - (5): `StructureSpace.subbasisClosed_primeRadical_subset`.
- Top modules and structure space topology (`\label{ssms}`, `main.tex:136-140`):
  `IsTopModuleFor`, `IsTopModule`, `IsTopModuleFor.eq_sInter_subbasisClosed`, `StructureSpace`,
  `StructureSpace.specializes_iff_le`, `StructureSpace.closure_singleton_eq_subbasisClosed`.

## Formalization notes

- In `arXiv:2304.07692v1`, Equation (2.1) (`\label{vsl}`, `main.tex:114`) contains a minor
  typographical `S \subseteq L` for `N \subseteq L`.
- In Lemma 2.1(2) (`\label{a}`, `main.tex:126`), $\mathcal{C}(M) = \emptyset$ uses the standing
  properness convention $M \notin \mathcal{D}(M)$ (`main.tex:107`), formalized explicitly via
  `IsProperClass`.
- In `main.tex:136`, the top-module condition $\forall N, N',\, \exists N'',\,
  \mathcal{C}(N) \cup \mathcal{C}(N') = \mathcal{C}(N'')$ guarantees that $\{\mathcal{C}(N)\}$
  forms a closed basis (`IsTopModuleFor.eq_sInter_subbasisClosed`); equality with
  $\mathcal{C}(N \cap N')$ additionally holds when $N, N', N'' \in \mathcal{D}(M)$
  (`IsTopModuleFor.subbasisClosed_union_eq_inf_of_mem`), though not for arbitrary $N, N' \le M$
  in general (`Errata.lean`).
-/

public section

namespace Papers.arxiv_2304_07692

open Submodule Topology

/-! ### Quotient-pullback and pushforward correspondences for distinguished classes -/

section QuotientCorrespondences

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma comap_sInf_image_comap_mkQ (N : Submodule R M)
    (S' : Set (Submodule R (M ⧸ N))) :
    (sInf S').comap N.mkQ = sInf ((fun K' : Submodule R (M ⧸ N) ↦ K'.comap N.mkQ) '' S') := by
  ext x
  simp [mem_sInf]

private lemma comap_sInf_image_map_mkQ {N : Submodule R M} {S : Set (Submodule R M)}
    (hS : ∀ K ∈ S, N ≤ K) :
    (sInf ((fun K : Submodule R M ↦ K.map N.mkQ) '' S)).comap N.mkQ = sInf S := by
  ext x
  simp only [mem_comap, mem_sInf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun K hKS ↦ ?_
  change x ∈ (K.map N.mkQ).comap N.mkQ ↔ x ∈ K
  rw [comap_map_mkQ, sup_eq_right.mpr (hS K hKS)]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`properClass`. -/
theorem mem_properClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ properClass R M ↔ L' ∈ properClass R (M ⧸ N) :=
  (comap_injective_of_surjective (mkQ_surjective N)).ne_iff' (comap_top N.mkQ)

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `properClass` if and only if $L$
belongs to `properClass`. -/
theorem mem_properClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ properClass R (M ⧸ N) ↔ L ∈ properClass R M := by
  rw [← mem_properClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects maximality
(`IsCoatom`). -/
theorem mem_maximalClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ maximalClass R M ↔ L' ∈ maximalClass R (M ⧸ N) := by
  have hinj := comap_injective_of_surjective (mkQ_surjective N)
  refine ⟨fun h ↦ ⟨mem_properClass_comap_mkQ_iff.mp h.1, fun K' hlt ↦ ?_⟩,
    fun h ↦ ⟨mem_properClass_comap_mkQ_iff.mpr h.1, fun K hlt ↦ ?_⟩⟩
  · have hlt' : L'.comap N.mkQ < K'.comap N.mkQ :=
      lt_of_le_of_ne (comap_mono hlt.le) fun heq ↦ hlt.ne (hinj heq)
    exact hinj (by rw [h.2 _ hlt', comap_top])
  · have hNK : N ≤ K := (le_comap_mkQ N L').trans hlt.le
    have hK : (K.map N.mkQ).comap N.mkQ = K := by rw [comap_map_mkQ, sup_eq_right.mpr hNK]
    have hlt' : L' < K.map N.mkQ := by
      refine lt_of_le_of_ne ?_ fun heq ↦ hlt.ne (heq ▸ hK)
      exact (comap_le_comap_iff_of_surjective (mkQ_surjective N)).mp (hK.symm ▸ hlt.le)
    rw [← hK, h.2 _ hlt', comap_top]

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `maximalClass` if and only if $L$
belongs to `maximalClass`. -/
theorem mem_maximalClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ maximalClass R (M ⧸ N) ↔ L ∈ maximalClass R M := by
  rw [← mem_maximalClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`primeClass`. -/
theorem mem_primeClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ primeClass R M ↔ L' ∈ primeClass R (M ⧸ N) :=
  isPrime_comap_mkQ_iff

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `primeClass` if and only if $L$ belongs
to `primeClass`. -/
theorem mem_primeClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ primeClass R (M ⧸ N) ↔ L ∈ primeClass R M :=
  isPrime_map_mkQ_iff hNL

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`semiprimeClass`. -/
theorem mem_semiprimeClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ semiprimeClass R M ↔ L' ∈ semiprimeClass R (M ⧸ N) := by
  have hinj := comap_injective_of_surjective (mkQ_surjective N)
  refine ⟨fun ⟨hne, S, hS, heq⟩ ↦ ⟨mem_properClass_comap_mkQ_iff.mp hne,
      (fun P : Submodule R M ↦ P.map N.mkQ) '' S, ?_, ?_⟩,
    fun ⟨hne', S', hS', heq'⟩ ↦ ⟨mem_properClass_comap_mkQ_iff.mpr hne',
      (fun P' : Submodule R (M ⧸ N) ↦ P'.comap N.mkQ) '' S', ?_, ?_⟩⟩
  · rintro _ ⟨P, hPS, rfl⟩
    have hNP : N ≤ P := (le_comap_mkQ N L').trans (heq ▸ sInf_le hPS)
    exact (isPrime_map_mkQ_iff hNP).mpr (hS P hPS)
  · refine hinj ?_
    rw [comap_sInf_image_map_mkQ fun P hPS ↦ (le_comap_mkQ N L').trans (heq ▸ sInf_le hPS)]
    exact heq
  · rintro _ ⟨P', hP'S', rfl⟩
    exact isPrime_comap_mkQ_iff.mpr (hS' P' hP'S')
  · rw [heq', comap_sInf_image_comap_mkQ]

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `semiprimeClass` if and only if $L$
belongs to `semiprimeClass`. -/
theorem mem_semiprimeClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ semiprimeClass R (M ⧸ N) ↔ L ∈ semiprimeClass R M := by
  rw [← mem_semiprimeClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`radicalClass`. -/
theorem mem_radicalClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ radicalClass R M ↔ L' ∈ radicalClass R (M ⧸ N) := by
  rw [← semiprimeClass_eq_radicalClass, ← semiprimeClass_eq_radicalClass]
  exact mem_semiprimeClass_comap_mkQ_iff

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `radicalClass` if and only if $L$
belongs to `radicalClass`. -/
theorem mem_radicalClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ radicalClass R (M ⧸ N) ↔ L ∈ radicalClass R M := by
  rw [← mem_radicalClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`primaryClass`. -/
theorem mem_primaryClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ primaryClass R M ↔ L' ∈ primaryClass R (M ⧸ N) :=
  isPrimary_comap_mkQ_iff

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `primaryClass` if and only if $L$
belongs to `primaryClass`. -/
theorem mem_primaryClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ primaryClass R (M ⧸ N) ↔ L ∈ primaryClass R M :=
  isPrimary_map_mkQ_iff hNL

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`irreducibleClass`. -/
theorem mem_irreducibleClass_comap_mkQ_iff {N : Submodule R M} {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ irreducibleClass R M ↔ L' ∈ irreducibleClass R (M ⧸ N) := by
  have hinj := comap_injective_of_surjective (mkQ_surjective N)
  refine ⟨fun h ↦ ⟨fun hm ↦ (mem_properClass_comap_mkQ_iff.mp h.ne_top) hm.eq_top,
      fun {A' B'} hAB' ↦ ?_⟩,
    fun h ↦ ⟨fun hm ↦ (mem_properClass_comap_mkQ_iff.mpr h.ne_top) hm.eq_top,
      fun {A B} hAB ↦ ?_⟩⟩
  · have hcomap : A'.comap N.mkQ ⊓ B'.comap N.mkQ = L'.comap N.mkQ := by
      rw [← comap_inf, hAB']
    exact (h.2 hcomap).imp (fun hA ↦ hinj hA) (fun hB ↦ hinj hB)
  · have hNA : N ≤ A := (le_comap_mkQ N L').trans (hAB ▸ inf_le_left)
    have hNB : N ≤ B := (le_comap_mkQ N L').trans (hAB ▸ inf_le_right)
    have hA : (A.map N.mkQ).comap N.mkQ = A := by rw [comap_map_mkQ, sup_eq_right.mpr hNA]
    have hB : (B.map N.mkQ).comap N.mkQ = B := by rw [comap_map_mkQ, sup_eq_right.mpr hNB]
    have hmap : A.map N.mkQ ⊓ B.map N.mkQ = L' :=
      hinj (by rw [comap_inf, hA, hB, hAB])
    exact (h.2 hmap).imp (fun h₁ ↦ hA ▸ congrArg (comap N.mkQ) h₁)
      (fun h₂ ↦ hB ▸ congrArg (comap N.mkQ) h₂)

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `irreducibleClass` if and only if $L$
belongs to `irreducibleClass`. -/
theorem mem_irreducibleClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ irreducibleClass R (M ⧸ N) ↔ L ∈ irreducibleClass R M := by
  rw [← mem_irreducibleClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

/-- Pulling back a submodule of $M / N$ along `Submodule.mkQ` preserves and reflects membership in
`completelyIrreducibleClass`. -/
theorem mem_completelyIrreducibleClass_comap_mkQ_iff {N : Submodule R M}
    {L' : Submodule R (M ⧸ N)} :
    L'.comap N.mkQ ∈ completelyIrreducibleClass R M ↔
      L' ∈ completelyIrreducibleClass R (M ⧸ N) := by
  have hinj := comap_injective_of_surjective (mkQ_surjective N)
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨mem_properClass_comap_mkQ_iff.mp hne, fun {S'} hS' ↦ ?_⟩,
    fun ⟨hne', h'⟩ ↦ ⟨mem_properClass_comap_mkQ_iff.mpr hne', fun {S} hS ↦ ?_⟩⟩
  · have hmem := h (by rw [hS', comap_sInf_image_comap_mkQ])
    obtain ⟨K', hK'S', hK'⟩ := hmem
    exact hinj hK' ▸ hK'S'
  · have hNS : ∀ K ∈ S, N ≤ K := fun K hKS ↦ (le_comap_mkQ N L').trans (hS ▸ sInf_le hKS)
    have hL' : L' = sInf ((fun K : Submodule R M ↦ K.map N.mkQ) '' S) :=
      hinj (by rw [comap_sInf_image_map_mkQ hNS, ← hS])
    obtain ⟨K, hKS, hK⟩ := h' hL'
    have hKeq : K = L'.comap N.mkQ := by
      rw [← hK, comap_map_mkQ, sup_eq_right.mpr (hNS K hKS)]
    exact hKeq ▸ hKS

/-- For $N \le L$, the image $L / N$ in $M / N$ belongs to `completelyIrreducibleClass` if and
only if $L$ belongs to `completelyIrreducibleClass`. -/
theorem mem_completelyIrreducibleClass_map_mkQ_iff {N L : Submodule R M} (hNL : N ≤ L) :
    L.map N.mkQ ∈ completelyIrreducibleClass R (M ⧸ N) ↔
      L ∈ completelyIrreducibleClass R M := by
  rw [← mem_completelyIrreducibleClass_comap_mkQ_iff, comap_map_mkQ, sup_eq_right.mpr hNL]

end QuotientCorrespondences

/-! ### Structure spaces, subbasis closed sets, top modules, and topology -/

section StructureSpace

/-- Canonical `PaperLib` structure space carrier `Submodule.StructureSpace` associated with a
class $D$ of submodules of $M$. -/
public abbrev StructureSpace := @Submodule.StructureSpace

section Defs

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Extensionality for `StructureSpace D`. -/
theorem StructureSpace.ext {D : Set (Submodule R M)} {L₁ L₂ : StructureSpace D}
    (h : L₁.val = L₂.val) : L₁ = L₂ :=
  Submodule.StructureSpace.ext h

@[simp] theorem StructureSpace.val_mk {D : Set (Submodule R M)} (N : Submodule R M) (hN : N ∈ D) :
    (⟨N, hN⟩ : StructureSpace D).val = N := rfl

/-- The underlying-submodule projection `StructureSpace.val` is injective. -/
theorem StructureSpace.val_injective {D : Set (Submodule R M)} :
    Function.Injective (StructureSpace.val : StructureSpace D → Submodule R M) :=
  Submodule.StructureSpace.val_injective D

/-- Canonical equivalence between `StructureSpace D` and the subtype `↥D`. -/
public abbrev StructureSpace.equivSubtype := @Submodule.StructureSpace.equivSubtype

@[simp] theorem StructureSpace.equivSubtype_apply {D : Set (Submodule R M)} (L : StructureSpace D) :
    StructureSpace.equivSubtype D L = ⟨L.val, L.property⟩ := rfl

@[simp] theorem StructureSpace.equivSubtype_symm_apply {D : Set (Submodule R M)} (L : ↥D) :
    (StructureSpace.equivSubtype D).symm L = ⟨L.1, L.2⟩ := rfl

/-- For a class $D$ of submodules of $M$ and any submodule $N \le M$, the subbasis closed set
$\mathcal{C}(N) = \{L \in D \mid N \le L\}$ in `StructureSpace D`. -/
public abbrev StructureSpace.subbasisClosed := @Submodule.StructureSpace.subbasisClosed

/-- Definitional unfolding of `StructureSpace.subbasisClosed`. -/
theorem StructureSpace.subbasisClosed_def (D : Set (Submodule R M)) (N : Submodule R M) :
    StructureSpace.subbasisClosed D N = {L : StructureSpace D | N ≤ L.val} := rfl

theorem StructureSpace.mem_subbasisClosed_iff {D : Set (Submodule R M)}
    {N : Submodule R M} {L : StructureSpace D} :
    L ∈ StructureSpace.subbasisClosed D N ↔ N ≤ L.val := Iff.rfl

/-- The assignment $N \mapsto \mathcal{C}(N)$ reverses submodule inclusion: if $N \le N'$, then
$\mathcal{C}(N') \subseteq \mathcal{C}(N)$. -/
theorem StructureSpace.subbasisClosed_anti {D : Set (Submodule R M)} :
    Antitone (StructureSpace.subbasisClosed D) :=
  fun _ _ h ↦ Submodule.StructureSpace.subbasisClosed_anti D h

/-- The subbasis closed set $\mathcal{C}(\bot)$ of the zero submodule is the entire structure
space. -/
theorem StructureSpace.subbasisClosed_bot {D : Set (Submodule R M)} :
    StructureSpace.subbasisClosed D ⊥ = Set.univ :=
  Submodule.StructureSpace.subbasisClosed_bot D

/-- For any proper class $D$ of submodules of $M$, the subbasis closed set $\mathcal{C}(\top)$ of
the improper submodule $\top$ is empty. -/
theorem IsProperClass.subbasisClosed_top {D : Set (Submodule R M)} (hD : IsProperClass D) :
    StructureSpace.subbasisClosed D ⊤ = ∅ :=
  Submodule.StructureSpace.subbasisClosed_top_of_not_mem hD

/-- For any proper class $D$ of submodules of $M$, the intersection of $\mathcal{C}(N)$ over all
submodules $N \le M$ is empty. -/
theorem IsProperClass.iInter_all_subbasisClosed_eq_empty {D : Set (Submodule R M)}
    (hD : IsProperClass D) :
    (⋂ N : Submodule R M, StructureSpace.subbasisClosed D N) = ∅ :=
  Submodule.StructureSpace.iInter_all_subbasisClosed_eq_empty_of_not_mem hD

/-- An arbitrary indexed intersection of subbasis closed sets $\bigcap_i \mathcal{C}(f_i)$ equals
the subbasis closed set $\mathcal{C}(\bigsqcup_i f_i)$ of the supremum. -/
theorem StructureSpace.iInter_subbasisClosed {ι : Sort*} {D : Set (Submodule R M)}
    (f : ι → Submodule R M) :
    (⋂ i, StructureSpace.subbasisClosed D (f i)) = StructureSpace.subbasisClosed D (⨆ i, f i) :=
  Submodule.StructureSpace.iInter_subbasisClosed D f

/-- A bounded indexed intersection of subbasis closed sets $\bigcap_{i \in s} \mathcal{C}(f_i)$
equals the subbasis closed set $\mathcal{C}(\bigsqcup_{i \in s} f_i)$. -/
theorem StructureSpace.biInter_subbasisClosed {ι : Type*} {D : Set (Submodule R M)}
    (s : Set ι) (f : ι → Submodule R M) :
    (⋂ i ∈ s, StructureSpace.subbasisClosed D (f i)) =
      StructureSpace.subbasisClosed D (⨆ i ∈ s, f i) :=
  Submodule.StructureSpace.biInter_subbasisClosed D s f

/-- The subbasis closed set of a binary sum $N \sqcup N'$ equals the intersection
$\mathcal{C}(N) \cap \mathcal{C}(N')$. -/
theorem StructureSpace.subbasisClosed_sup {D : Set (Submodule R M)} (N N' : Submodule R M) :
    StructureSpace.subbasisClosed D (N ⊔ N') =
      StructureSpace.subbasisClosed D N ∩ StructureSpace.subbasisClosed D N' :=
  Submodule.StructureSpace.subbasisClosed_sup D N N'

/-- For any two submodules $N, N' \le M$, one has
$\mathcal{C}(N) \cup \mathcal{C}(N') \subseteq \mathcal{C}(N \sqcap N')$. -/
theorem StructureSpace.subbasisClosed_union_subset_inf {D : Set (Submodule R M)}
    (N N' : Submodule R M) :
    StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' ⊆
      StructureSpace.subbasisClosed D (N ⊓ N') :=
  Submodule.StructureSpace.subbasisClosed_union_subset_inf D N N'

/-- For every submodule $N \le M$, one has $\mathcal{C}(\sqrt{N}) \subseteq \mathcal{C}(N)$. -/
theorem StructureSpace.subbasisClosed_primeRadical_subset {D : Set (Submodule R M)}
    (N : Submodule R M) :
    StructureSpace.subbasisClosed D (primeRadical N) ⊆ StructureSpace.subbasisClosed D N :=
  StructureSpace.subbasisClosed_anti (le_primeRadical N)

/-- A module $M$ satisfies the *top-module condition relative to a class $D$* of submodules if for
every pair of submodules $N, N' \le M$ there exists a submodule $N'' \le M$ such that
$\mathcal{C}(N) \cup \mathcal{C}(N') = \mathcal{C}(N'')$ in `StructureSpace D`. -/
@[expose]
def IsTopModuleFor (D : Set (Submodule R M)) : Prop :=
  ∀ N N' : Submodule R M, ∃ N'' : Submodule R M,
    StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' =
      StructureSpace.subbasisClosed D N''

/-- Definitional unfolding of `IsTopModuleFor`. -/
theorem isTopModuleFor_def {D : Set (Submodule R M)} :
    IsTopModuleFor D =
      (∀ N N' : Submodule R M, ∃ N'' : Submodule R M,
        StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' =
          StructureSpace.subbasisClosed D N'') := rfl

@[simp, grind =] theorem isTopModuleFor_iff {D : Set (Submodule R M)} :
    IsTopModuleFor D ↔
      ∀ N N' : Submodule R M, ∃ N'' : Submodule R M,
        StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' =
          StructureSpace.subbasisClosed D N'' := Iff.rfl

/-- In a top module relative to a proper class $D$, the sets $\{\mathcal{C}(N)\}_{N \le M}$ form
a closed basis: every closed subset of `StructureSpace D` is an intersection of subbasis closed
sets. -/
theorem IsTopModuleFor.eq_sInter_subbasisClosed {D : Set (Submodule R M)}
    (hD : IsProperClass D) (htop : IsTopModuleFor D)
    {E : Set (StructureSpace D)} (hE : IsClosed E) :
    E = ⋂₀ {S : Set (StructureSpace D) |
      (∃ N : Submodule R M, S = StructureSpace.subbasisClosed D N) ∧ E ⊆ S} := by
  classical
  have hsub : (inferInstance : TopologicalSpace (StructureSpace D)) =
      TopologicalSpace.generateFrom
        {U : Set (StructureSpace D) |
          ∃ S ∈ Set.range (StructureSpace.subbasisClosed D), Sᶜ = U} := by
    rw [Submodule.StructureSpace.topologicalSpace_eq_generateFrom]
    congr 1
    ext U
    simp
  have hEeq := hE.eq_sInter_sUnion_of_closedSubbasis hsub
  refine le_antisymm (Set.subset_sInter fun S hS ↦ hS.2) fun x hx ↦ ?_
  rw [hEeq, Set.mem_sInter]
  intro U hU
  obtain ⟨F, hFsub, hFfin, hFU, hEU⟩ := hU
  have hUmem : ∃ N : Submodule R M, U = StructureSpace.subbasisClosed D N := by
    have hfin_union : ∀ (G : Finset (Set (StructureSpace D))),
        (↑G : Set (Set (StructureSpace D))) ⊆ Set.range (StructureSpace.subbasisClosed D) →
        ∃ N : Submodule R M, (⋃₀ (G : Set (Set (StructureSpace D)))) =
          StructureSpace.subbasisClosed D N := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨⊤, by simpa using hD.subbasisClosed_top.symm⟩
      | @insert A G' _ ih =>
        intro hsubG
        rw [Finset.coe_insert, Set.insert_subset_iff] at hsubG
        obtain ⟨N₁, rfl⟩ := hsubG.1
        obtain ⟨N₂, hN₂⟩ := ih hsubG.2
        obtain ⟨N'', hN''⟩ := htop N₁ N₂
        exact ⟨N'', by rw [Finset.coe_insert, Set.sUnion_insert, hN₂, hN'']⟩
    obtain ⟨N, hN⟩ := hfin_union hFfin.toFinset (by simpa using hFsub)
    exact ⟨N, by rw [← hFU, ← hN]; simp⟩
  exact Set.mem_sInter.mp hx U ⟨hUmem, hEU⟩

/-- When $N, N' \in D$ and $\mathcal{C}(N) \cup \mathcal{C}(N') = \mathcal{C}(N'')$, one
obtains exact equality $\mathcal{C}(N) \cup \mathcal{C}(N') = \mathcal{C}(N \sqcap N')$. -/
theorem IsTopModuleFor.subbasisClosed_union_eq_inf_of_mem {D : Set (Submodule R M)}
    {N N' N'' : Submodule R M} (hN : N ∈ D) (hN' : N' ∈ D)
    (hun : StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' =
      StructureSpace.subbasisClosed D N'') :
    StructureSpace.subbasisClosed D N ∪ StructureSpace.subbasisClosed D N' =
      StructureSpace.subbasisClosed D (N ⊓ N') := by
  refine Set.Subset.antisymm (StructureSpace.subbasisClosed_union_subset_inf N N') ?_
  have h1 : (⟨N, hN⟩ : StructureSpace D) ∈ StructureSpace.subbasisClosed D N'' :=
    hun ▸ Or.inl (le_rfl : N ≤ N)
  have h2 : (⟨N', hN'⟩ : StructureSpace D) ∈ StructureSpace.subbasisClosed D N'' :=
    hun ▸ Or.inr (le_rfl : N' ≤ N')
  have hle : N'' ≤ N ⊓ N' := le_inf h1 h2
  exact hun ▸ StructureSpace.subbasisClosed_anti hle

end Defs

section TopModule

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ is a *top module* if the subbasis closed sets on the class of prime
submodules `primeClass R M` are closed under binary unions. -/
@[expose]
def IsTopModule : Prop :=
  IsTopModuleFor (primeClass R M)

/-- Definitional unfolding of `IsTopModule`. -/
theorem isTopModule_def : IsTopModule R M = IsTopModuleFor (primeClass R M) := rfl

@[simp, grind =] theorem isTopModule_iff :
    IsTopModule R M ↔
      ∀ N N' : Submodule R M, ∃ N'' : Submodule R M,
        StructureSpace.subbasisClosed (primeClass R M) N ∪
            StructureSpace.subbasisClosed (primeClass R M) N' =
          StructureSpace.subbasisClosed (primeClass R M) N'' := Iff.rfl

end TopModule

section Topology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Explicit `TopologicalSpace.generateFrom` characterization of the topology on
`StructureSpace D`. -/
theorem StructureSpace.topologicalSpace_eq_generateFrom (D : Set (Submodule R M)) :
    (inferInstance : TopologicalSpace (StructureSpace D)) =
      TopologicalSpace.generateFrom
        (Set.range fun N : Submodule R M ↦ (StructureSpace.subbasisClosed D N)ᶜ) :=
  Submodule.StructureSpace.topologicalSpace_eq_generateFrom D

/-- The complement of every subbasis closed set $\mathcal{C}(N)$ is open in `StructureSpace D`. -/
theorem StructureSpace.isOpen_compl_subbasisClosed {D : Set (Submodule R M)}
    (N : Submodule R M) :
    IsOpen (StructureSpace.subbasisClosed D N)ᶜ :=
  Submodule.StructureSpace.isOpen_compl_subbasisClosed D N

/-- Every set $\mathcal{C}(N)$ is closed in `StructureSpace D`. -/
theorem StructureSpace.isClosed_subbasisClosed {D : Set (Submodule R M)} (N : Submodule R M) :
    IsClosed (StructureSpace.subbasisClosed D N) :=
  Submodule.StructureSpace.isClosed_subbasisClosed D N

/-- In `StructureSpace D`, a point $L_1$ specializes to $L_2$ if and only if $L_1 \le L_2$ as
submodules of $M$. -/
theorem StructureSpace.specializes_iff_le {D : Set (Submodule R M)}
    {L₁ L₂ : StructureSpace D} :
    (L₁ ⤳ L₂) ↔ L₁.val ≤ L₂.val :=
  Submodule.StructureSpace.specializes_iff_le

/-- For every point $L$ of `StructureSpace D`, the topological closure of $\{L\}$ equals the
subbasis closed set $\mathcal{C}(L)$. -/
theorem StructureSpace.closure_singleton_eq_subbasisClosed {D : Set (Submodule R M)}
    (L : StructureSpace D) :
    closure ({L} : Set (StructureSpace D)) = StructureSpace.subbasisClosed D L.val :=
  Submodule.StructureSpace.closure_singleton_eq_subbasisClosed L

/-- Embedding of `StructureSpace D` into the submodule lattice equipped with the lower topology,
`Topology.WithLower (Submodule R M)`. -/
public abbrev StructureSpace.toWithLower := @Submodule.StructureSpace.toWithLower

/-- `StructureSpace.toWithLower D` is injective. -/
theorem StructureSpace.toWithLower_injective (D : Set (Submodule R M)) :
    Function.Injective (StructureSpace.toWithLower D) :=
  Submodule.StructureSpace.toWithLower_injective D

/-- The topology on `StructureSpace D` is induced by `StructureSpace.toWithLower D` from the
lower topology on `Submodule R M`. -/
theorem StructureSpace.isInducing_toWithLower (D : Set (Submodule R M)) :
    IsInducing (StructureSpace.toWithLower D) :=
  Submodule.StructureSpace.isInducing_toWithLower D

/-- `StructureSpace.toWithLower D` is a topological embedding into
`Topology.WithLower (Submodule R M)`. -/
theorem StructureSpace.isEmbedding_toWithLower (D : Set (Submodule R M)) :
    IsEmbedding (StructureSpace.toWithLower D) :=
  Submodule.StructureSpace.isEmbedding_toWithLower D

end Topology

end StructureSpace

end Papers.arxiv_2304_07692
