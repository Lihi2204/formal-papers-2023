module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import PaperLib.Combinatorics.Digraph.QuasiKernel
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Foundational Definitions for the Kernel-Subdivision Number of a Digraph

This module develops the foundational definitions and structural lemmas for ordinary digraph
kernels and partial arc subdivisions in `arXiv:2312.16651v1` (*The kernel-subdivision number of a
digraph*, by Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy),
proved under standard Lean axioms on canonical `PaperLib` carriers:

1. **Kernels and absorption bridges** (`HasKernel`, `hasKernel_congr`,
   `isAbsorbingSet_iff_closedInNeighborSet_eq_univ`, `sinkSet_subset_of_isAbsorbingSet`,
   `absorbingNumber_le_card`, `le_absorbingNumber_iff_finset`,
   `exists_isAbsorbingSet_finset_card_eq`) built directly on `Digraph.IsIndepSet`,
   `Digraph.IsAbsorbingSet`, `Digraph.IsKernelSet`, `Digraph.closedInNeighborSet`,
   `Digraph.IsSink`, and `Digraph.absorbingNumber`.
2. **Partial arc subdivisions and kernel-subdivision number** (`subdivideArcs`,
   `fullSubdivision`, `hasKernel_fullSubdivision`, `ekernelSubdivisionNumber`,
   `kernelSubdivisionNumber`, `ekernelSubdivisionNumber_le_arcEncard`): the digraph
   $D_\Lambda$ on $V \oplus \Lambda$, Topp's theorem that $S(D)$ admits a kernel for every
   (possibly infinite) digraph $D$, and the extended (`ℕ∞`) and finite (`ℕ`) kernel-subdivision
   numbers $\kappa(D)$.
3. **Acyclic and transitive kernels, plus infinite outward paths**
   (`HasKernel.of_isAcyclic`, `HasKernel.of_isTrans`, `HasInfiniteOutwardPath`).
4. **Core data carriers** (`HColoredDigraph`, `PartialHSubdivision`, `FullHSubdivision`,
   `PithayaVertex`, `SplitRootVertex`).

## Main declarations

- `Papers.arxiv_2312_16651.HasKernel`, `Papers.arxiv_2312_16651.hasKernel_congr`
- `Papers.arxiv_2312_16651.subdivideArcs`, `Papers.arxiv_2312_16651.fullSubdivision`,
  `Papers.arxiv_2312_16651.hasKernel_fullSubdivision`
- `Papers.arxiv_2312_16651.ekernelSubdivisionNumber`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber`,
  `Papers.arxiv_2312_16651.ekernelSubdivisionNumber_le_arcEncard`,
  `Papers.arxiv_2312_16651.kernelSubdivisionNumber_le_arcCount`
- `Papers.arxiv_2312_16651.HasKernel.of_isAcyclic`,
  `Papers.arxiv_2312_16651.HasKernel.of_isTrans`,
  `Papers.arxiv_2312_16651.HasInfiniteOutwardPath`
- `Papers.arxiv_2312_16651.HColoredDigraph`,
  `Papers.arxiv_2312_16651.PartialHSubdivision`,
  `Papers.arxiv_2312_16651.FullHSubdivision`,
  `Papers.arxiv_2312_16651.PithayaVertex`,
  `Papers.arxiv_2312_16651.SplitRootVertex`

## Source correspondence

- Introduction, Definition (`\label{def1}`, lines 150–158): `fullSubdivision`,
  `hasKernel_fullSubdivision`.
- Introduction, Definition (lines 160–163): `subdivideArcs`, `ekernelSubdivisionNumber`,
  `kernelSubdivisionNumber`.
- Introduction, Remark (`\label{topp}`, lines 165–167): `ekernelSubdivisionNumber_le_arcEncard`,
  `kernelSubdivisionNumber_le_arcCount`.
- Section 1.1 (line 492): `Digraph.absorbingNumber`.

## Formalization notes

None in the foundational definitions.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Section 1: Kernels, Absorption, and Sinks -/

section Kernels
variable {V : Type*}

/-- `HasKernel D` holds if `D` admits at least one kernel `D.IsKernelSet K`. -/
def HasKernel (D : Digraph V) : Prop :=
  ∃ K : Set V, D.IsKernelSet K

theorem hasKernel_def (D : Digraph V) :
    HasKernel D = ∃ K : Set V, D.IsKernelSet K := by rfl

@[simp, grind =]
theorem hasKernel_iff {D : Digraph V} :
    HasKernel D ↔ ∃ K : Set V, D.IsKernelSet K := by rfl

/-- Digraph isomorphisms preserve kernel existence. -/
theorem hasKernel_congr {W : Type*}
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) :
    HasKernel D₁ ↔ HasKernel D₂ :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨e '' K, (Digraph.Iso.isKernelSet_image_iff e).mpr hK⟩,
   fun ⟨K, hK⟩ ↦ ⟨e.symm '' K,
     (Digraph.Iso.isKernelSet_image_iff (e.symm : D₂.Iso D₁)).mpr hK⟩⟩

/-- Construct `D.IsIndepSet I` from an explicit pairwise non-adjacency proof. -/
theorem isIndepSet_of_forall {D : Digraph V} {I : Set V}
    (h : ∀ u v : V, u ∈ I → v ∈ I → ¬ D.Adj u v) : D.IsIndepSet I := by
  rw [D.isIndepSet_iff]
  intro u hu v hv
  exact h u v hu hv

/-- `S` is absorbent in `D` if and only if its closed in-neighborhood covers `Set.univ`. -/
theorem isAbsorbingSet_iff_closedInNeighborSet_eq_univ {D : Digraph V} {S : Set V} :
    D.IsAbsorbingSet S ↔ D.closedInNeighborSet S = Set.univ := by
  rw [Set.eq_univ_iff_forall, D.isAbsorbingSet_iff]
  refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
  · by_cases hu : u ∈ S
    · exact D.mem_closedInNeighborSet_iff.mpr (Or.inl hu)
    · exact D.mem_closedInNeighborSet_iff.mpr (Or.inr (h u hu))
  · rcases (D.mem_closedInNeighborSet_iff.mp (h u)) with huS | ⟨s, hs, hadj⟩
    · exact (hu huS).elim
    · exact ⟨s, hs, hadj⟩

/-- Every absorbent set in `D` contains every sink of `D`. -/
theorem sinkSet_subset_of_isAbsorbingSet {D : Digraph V}
    {K : Set V} (hK : D.IsAbsorbingSet K) :
    {v : V | D.IsSink v} ⊆ K := by
  intro v hv
  by_contra hvK
  obtain ⟨w, _, hadj⟩ := D.isAbsorbingSet_iff.mp hK v hvK
  exact (D.isSink_iff.mp hv) w hadj

/-- Every absorbent finset `S` in a digraph `D` has `D.absorbingNumber ≤ S.card`. -/
theorem absorbingNumber_le_card {D : Digraph V} {S : Finset V}
    (hS : D.IsAbsorbingSet (S : Set V)) :
    D.absorbingNumber ≤ S.card := by
  rw [D.absorbingNumber_def, D.eabsorbingNumber_def]
  refine ENat.toNat_le_of_le_natCast ?_
  calc
    D.reverse.edominationNumber ≤ (S : Set V).encard :=
      D.reverse.edominationNumber_le_of_isDominatingSet
        (D.isDominatingSet_reverse_iff_isAbsorbingSet.mpr hS)
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S

/-- `D.absorbingNumber` is at least `m` whenever every absorbent finset has size at least `m`. -/
theorem le_absorbingNumber_iff_finset [Finite V] {D : Digraph V} {m : ℕ} :
    m ≤ D.absorbingNumber ↔
      ∀ S : Finset V, D.IsAbsorbingSet (S : Set V) → m ≤ S.card := by
  constructor
  · intro hm S hS
    exact hm.trans (absorbingNumber_le_card hS)
  · intro h
    obtain ⟨S, hS, hcard⟩ := D.exists_isAbsorbingSet_ncard_eq_absorbingNumber
    let hfin : S.Finite := Set.toFinite S
    let Sfin : Finset V := hfin.toFinset
    have hSfin : D.IsAbsorbingSet (Sfin : Set V) := by
      simpa [Sfin, hfin.coe_toFinset] using hS
    have hcard_eq : Sfin.card = D.absorbingNumber := by
      rw [← Set.ncard_coe_finset Sfin, hfin.coe_toFinset, hcard]
    exact hcard_eq ▸ h Sfin hSfin

/-- There exists an absorbent finset in `D` of cardinality `D.absorbingNumber`. -/
theorem exists_isAbsorbingSet_finset_card_eq [Finite V] (D : Digraph V) :
    ∃ S : Finset V, D.IsAbsorbingSet (S : Set V) ∧ S.card = D.absorbingNumber := by
  obtain ⟨S, hS, hcard⟩ := D.exists_isAbsorbingSet_ncard_eq_absorbingNumber
  let hfin : S.Finite := Set.toFinite S
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · simpa [hfin.coe_toFinset] using hS
  · rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]

end Kernels

/-! ### Section 2: Partial Arc Subdivisions $D_\Lambda$, Topp's Theorem, and $\kappa(D)$ -/

section Subdivisions
variable {V : Type*}

/-- The partial subdivision digraph $D_\Lambda$ on $V \oplus \Lambda$ obtained from `D : Digraph V`
by subdividing every arc $e = (u, v) \in \Lambda \cap A(D)$ into two arcs $(u, e)$ and $(e, v)$
while keeping all arcs in $A(D) \setminus \Lambda$ intact. -/
def subdivideArcs (D : Digraph V) (Λ : Set (V × V)) :
    Digraph (V ⊕ ↥(Λ ∩ D.arcSet)) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => D.Adj u v ∧ (u, v) ∉ Λ
    | .inl u, .inr e => u = e.1.1
    | .inr e, .inl v => v = e.1.2
    | .inr _, .inr _ => False

theorem subdivideArcs_def (D : Digraph V) (Λ : Set (V × V)) :
    subdivideArcs D Λ =
      { Adj := fun x y ↦
          match x, y with
          | .inl u, .inl v => D.Adj u v ∧ (u, v) ∉ Λ
          | .inl u, .inr e => u = e.1.1
          | .inr e, .inl v => v = e.1.2
          | .inr _, .inr _ => False } := by rfl

@[simp, grind =]
theorem subdivideArcs_adj_inl_inl (D : Digraph V) (Λ : Set (V × V)) (u v : V) :
    (subdivideArcs D Λ).Adj (.inl u) (.inl v) ↔ D.Adj u v ∧ (u, v) ∉ Λ := by rfl

@[simp, grind =]
theorem subdivideArcs_adj_inl_inr (D : Digraph V) (Λ : Set (V × V))
    (u : V) (e : ↥(Λ ∩ D.arcSet)) :
    (subdivideArcs D Λ).Adj (.inl u) (.inr e) ↔ u = e.1.1 := by rfl

@[simp, grind =]
theorem subdivideArcs_adj_inr_inl (D : Digraph V) (Λ : Set (V × V))
    (e : ↥(Λ ∩ D.arcSet)) (v : V) :
    (subdivideArcs D Λ).Adj (.inr e) (.inl v) ↔ v = e.1.2 := by rfl

@[simp]
theorem subdivideArcs_adj_inr_inr (D : Digraph V) (Λ : Set (V × V))
    (e₁ e₂ : ↥(Λ ∩ D.arcSet)) :
    ¬ (subdivideArcs D Λ).Adj (.inr e₁) (.inr e₂) := id

/-- Subdividing any subset of arcs of a loopless digraph yields a loopless digraph. -/
theorem isLoopless_subdivideArcs {D : Digraph V}
    (hD : D.IsLoopless) (Λ : Set (V × V)) :
    (subdivideArcs D Λ).IsLoopless := by
  rintro (u | e) h
  · exact hD u (subdivideArcs_adj_inl_inl D Λ u u |>.mp h).1
  · exact subdivideArcs_adj_inr_inr D Λ e e h

/-- Subdividing the empty set of arcs yields a digraph isomorphic to `D`. -/
def subdivideArcsEmptyIso (D : Digraph V) : (subdivideArcs D ∅).Iso D where
  toEquiv :=
    { toFun := fun x ↦ match x with | .inl v => v | .inr e => e.2.1.elim
      invFun := Sum.inl
      left_inv := fun x ↦ match x with | .inl _ => rfl | .inr e => e.2.1.elim
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with u | e
    · rcases y with v | f
      · simp
      · exact f.2.1.elim
    · exact e.2.1.elim

/-- `subdivideArcs D ∅` has a kernel if and only if `D` has a kernel. -/
theorem hasKernel_subdivideArcs_empty_iff (D : Digraph V) :
    HasKernel (subdivideArcs D ∅) ↔ HasKernel D :=
  hasKernel_congr (subdivideArcsEmptyIso D)

/-- Topp's full subdivision digraph $S(D) = D_{A(D)}$. -/
def fullSubdivision (D : Digraph V) : Digraph (V ⊕ ↥(D.arcSet ∩ D.arcSet)) :=
  subdivideArcs D D.arcSet

theorem fullSubdivision_def (D : Digraph V) :
    fullSubdivision D = subdivideArcs D D.arcSet := by rfl

/-- **Topp's theorem**: for every digraph `D` (possibly infinite and possibly with loops), its full
subdivision $S(D)$ admits at least one kernel, constructed via the Knaster–Tarski least fixed point
of $\Phi(S) = \{u \in V \mid \forall v,\, D.\mathrm{Adj}\ u\ v \implies v \in S\}$. -/
theorem hasKernel_fullSubdivision (D : Digraph V) : HasKernel (fullSubdivision D) := by
  let Φ : Set V →o Set V :=
    { toFun := fun S ↦ {u : V | ∀ v : V, D.Adj u v → v ∈ S}
      monotone' := fun S₁ S₂ hS u hu v huv ↦ hS (hu v huv) }
  let S₀ : Set V := OrderHom.lfp Φ
  have hfp : Φ S₀ = S₀ := OrderHom.map_lfp Φ
  have hS₀ : ∀ u : V, u ∈ S₀ ↔ ∀ v : V, D.Adj u v → v ∈ S₀ := fun u ↦ Set.ext_iff.mp hfp.symm u
  rw [fullSubdivision_def, hasKernel_iff]
  refine ⟨{x | match x with | .inl u => u ∈ S₀ | .inr e => e.1.2 ∉ S₀},
    (subdivideArcs D D.arcSet).isKernelSet_iff_sdiff.mpr
      ⟨isIndepSet_of_forall fun x y h₁ h₂ hadj ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rcases x with u | e₁ <;> rcases y with v | e₂
    · rw [subdivideArcs_adj_inl_inl] at hadj
      exact hadj.2 hadj.1
    · rw [subdivideArcs_adj_inl_inr] at hadj
      subst hadj
      exact h₂ ((hS₀ e₂.1.1).mp h₁ e₂.1.2 e₂.2.2)
    · rw [subdivideArcs_adj_inr_inl] at hadj
      subst hadj
      exact h₁ h₂
    · exact subdivideArcs_adj_inr_inr D D.arcSet e₁ e₂ hadj
  · rcases x with u | e
    · have hnot : ¬ ∀ v : V, D.Adj u v → v ∈ S₀ := fun hall ↦ hx ((hS₀ u).mpr hall)
      push Not at hnot
      obtain ⟨v, huv, hv⟩ := hnot
      have hm : (u, v) ∈ D.arcSet ∩ D.arcSet := ⟨huv, huv⟩
      exact ⟨.inr ⟨(u, v), hm⟩, hv, subdivideArcs_adj_inl_inr D D.arcSet u ⟨(u, v), hm⟩ |>.mpr rfl⟩
    · have hv : e.1.2 ∈ S₀ := by simpa using hx
      exact ⟨.inl e.1.2, hv, subdivideArcs_adj_inr_inl D D.arcSet e e.1.2 |>.mpr rfl⟩

/-- The extended **kernel-subdivision number** $\kappa(D) \in \mathbb{N}\cup\{\infty\}$ of an
arbitrary (possibly infinite) digraph `D`. -/
noncomputable def ekernelSubdivisionNumber (D : Digraph V) : ℕ∞ :=
  ⨅ Λ ∈ {Λ : Set (V × V) | (∀ e ∈ Λ, D.Adj e.1 e.2) ∧ HasKernel (subdivideArcs D Λ)},
    Λ.encard

theorem ekernelSubdivisionNumber_def (D : Digraph V) :
    ekernelSubdivisionNumber D =
      ⨅ Λ ∈ {Λ : Set (V × V) | (∀ e ∈ Λ, D.Adj e.1 e.2) ∧ HasKernel (subdivideArcs D Λ)},
        Λ.encard := by rfl

/-- The **kernel-subdivision number** $\kappa(D)$ of `D` as a natural number (truncated via
`ENat.toNat` if every valid subdivision of `D` is infinite). -/
noncomputable def kernelSubdivisionNumber (D : Digraph V) : ℕ :=
  (ekernelSubdivisionNumber D).toNat

theorem kernelSubdivisionNumber_def (D : Digraph V) :
    kernelSubdivisionNumber D = (ekernelSubdivisionNumber D).toNat := by rfl

/-- If $\Lambda \subseteq A(D)$ is any arc subset such that $D_\Lambda$ has a kernel, then
$\kappa(D) \le |\Lambda|$ in `ℕ∞`. -/
theorem ekernelSubdivisionNumber_le_encard {D : Digraph V} {Λ : Set (V × V)}
    (hΛ : ∀ e ∈ Λ, D.Adj e.1 e.2) (hK : HasKernel (subdivideArcs D Λ)) :
    ekernelSubdivisionNumber D ≤ Λ.encard :=
  iInf₂_le Λ ⟨hΛ, hK⟩

/-- **Topp's upper bound for arbitrary (possibly infinite) digraphs**:
$\kappa(D) \le |A(D)|$ in `ℕ∞` (Remark `\label{topp}`). -/
theorem ekernelSubdivisionNumber_le_arcEncard (D : Digraph V) :
    ekernelSubdivisionNumber D ≤ D.arcSet.encard :=
  ekernelSubdivisionNumber_le_encard (fun _ h ↦ h) (hasKernel_fullSubdivision D)

/-- If $\Lambda$ is a finite set of arcs of `D` such that $D_\Lambda$ has a kernel, then
$\kappa(D) \le |\Lambda|$. -/
theorem kernelSubdivisionNumber_le_card {D : Digraph V} {Λ : Finset (V × V)}
    (hΛ : ∀ e ∈ Λ, D.Adj e.1 e.2)
    (hK : HasKernel (subdivideArcs D (Λ : Set (V × V)))) :
    kernelSubdivisionNumber D ≤ Λ.card := by
  rw [kernelSubdivisionNumber]
  refine ENat.toNat_le_of_le_natCast ?_
  simpa [Set.encard_coe_eq_coe_finsetCard] using
    ekernelSubdivisionNumber_le_encard (fun e he ↦ hΛ e (Finset.mem_coe.mp he)) hK

/-- Subdividing any finset $\Lambda : \mathrm{Finset}\ (V \times V)$ (even if $\Lambda$ contains
non-arcs) yields $\kappa(D) \le |\Lambda|$. -/
theorem kernelSubdivisionNumber_le_card_of_hasKernel {D : Digraph V} {Λ : Finset (V × V)}
    (hK : HasKernel (subdivideArcs D (Λ : Set (V × V)))) :
    kernelSubdivisionNumber D ≤ Λ.card := by
  classical
  let Λ' : Finset (V × V) := Λ.filter fun e ↦ D.Adj e.1 e.2
  have hiso : (subdivideArcs D (Λ : Set (V × V))).Iso
      (subdivideArcs D (Λ' : Set (V × V))) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl V)
        { toFun := fun e ↦ ⟨e.1, ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨e.2.1, e.2.2⟩), e.2.2⟩⟩
          invFun := fun e ↦ ⟨e.1, ⟨(Finset.mem_filter.mp e.2.1).1, e.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | e <;> rcases y with v | f <;> simp [Λ']
        tauto }
  have hK' := (hasKernel_congr hiso).mp hK
  exact (kernelSubdivisionNumber_le_card
    (fun _ h ↦ (Finset.mem_filter.mp h).2) hK').trans (Finset.card_filter_le _ _)

/-- Witness existence for $\kappa(D)$ whenever $D$ has finitely many arcs (even if $V$ is infinite):
there exists $\Lambda \subseteq A(D)$ of cardinality $\kappa(D)$ such that $D_\Lambda$ has a
kernel. -/
theorem exists_subdivideArcs_hasKernel_card_eq_of_finite_arcSet {D : Digraph V}
    (hfin : D.arcSet.Finite) :
    ∃ Λ : Finset (V × V), (∀ e ∈ Λ, D.Adj e.1 e.2) ∧
      HasKernel (subdivideArcs D (Λ : Set (V × V))) ∧
      Λ.card = kernelSubdivisionNumber D := by
  let S : Set ℕ := {k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, D.Adj e.1 e.2) ∧
    HasKernel (subdivideArcs D (Λ : Set (V × V))) ∧ Λ.card = k}
  have hne : S.Nonempty := by
    let Λ₀ : Finset (V × V) := hfin.toFinset
    have hset : (Λ₀ : Set (V × V)) = D.arcSet := hfin.coe_toFinset
    have hK : HasKernel (subdivideArcs D (Λ₀ : Set (V × V))) := by
      rw [hset, ← fullSubdivision_def]
      exact hasKernel_fullSubdivision D
    exact ⟨Λ₀.card, Λ₀, fun _ h ↦ hfin.mem_toFinset.mp h, hK, rfl⟩
  obtain ⟨Λ, hΛ, hK, hcard⟩ := Nat.sInf_mem hne
  refine ⟨Λ, hΛ, hK, le_antisymm ?_ (kernelSubdivisionNumber_le_card hΛ hK)⟩
  have hcoe : (Λ.card : ℕ∞) ≤ ekernelSubdivisionNumber D := by
    refine le_iInf₂ fun Λ' ⟨hΛ', hK'⟩ ↦ ?_
    by_cases hfin' : Λ'.Finite
    · let Λ'fin : Finset (V × V) := hfin'.toFinset
      have heq_set : (Λ'fin : Set (V × V)) = Λ' := hfin'.coe_toFinset
      have hK'fin : HasKernel (subdivideArcs D (Λ'fin : Set (V × V))) := by
        rw [heq_set]; exact hK'
      have hmem : Λ'fin.card ∈ S :=
        ⟨Λ'fin, fun _ h ↦ hΛ' _ (hfin'.mem_toFinset.mp h), hK'fin, rfl⟩
      have hle_nat : Λ.card ≤ Λ'fin.card := hcard ▸ Nat.sInf_le hmem
      calc
        (Λ.card : ℕ∞) ≤ (Λ'fin.card : ℕ∞) := Nat.cast_le.mpr hle_nat
        _ = (Λ'fin : Set (V × V)).encard := (Set.encard_coe_eq_coe_finsetCard Λ'fin).symm
        _ = Λ'.encard := by rw [heq_set]
    · have hinf : Λ'.Infinite := hfin'
      rw [hinf.encard_eq]
      exact le_top
  have hle_coe : ekernelSubdivisionNumber D ≤ (Λ.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using
      ekernelSubdivisionNumber_le_encard (fun e he ↦ hΛ e (Finset.mem_coe.mp he)) hK
  have heq : ekernelSubdivisionNumber D = (Λ.card : ℕ∞) := le_antisymm hle_coe hcoe
  rw [kernelSubdivisionNumber, heq, ENat.toNat_natCast]

/-- Witness existence for $\kappa(D)$ on finite vertex types: there exists $\Lambda \subseteq A(D)$
of cardinality $\kappa(D)$ such that $D_\Lambda$ has a kernel. -/
theorem exists_subdivideArcs_hasKernel_card_eq [Finite V] (D : Digraph V) :
    ∃ Λ : Finset (V × V), (∀ e ∈ Λ, D.Adj e.1 e.2) ∧
      HasKernel (subdivideArcs D (Λ : Set (V × V))) ∧
      Λ.card = kernelSubdivisionNumber D :=
  exists_subdivideArcs_hasKernel_card_eq_of_finite_arcSet (Set.toFinite D.arcSet)

/-- For any digraph with finitely many arcs, $\kappa(D) = 0$ if and only if `D` has a kernel. -/
@[simp]
theorem kernelSubdivisionNumber_eq_zero_iff_of_finite_arcSet {D : Digraph V}
    (hfin : D.arcSet.Finite) :
    kernelSubdivisionNumber D = 0 ↔ HasKernel D := by
  classical
  constructor
  · intro h0
    obtain ⟨Λ, _, hK, hcard⟩ := exists_subdivideArcs_hasKernel_card_eq_of_finite_arcSet hfin
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    rw [Finset.coe_empty, hasKernel_subdivideArcs_empty_iff] at hK
    exact hK
  · intro hK
    have hK0 : HasKernel (subdivideArcs D ((∅ : Finset (V × V)) : Set (V × V))) := by
      rw [Finset.coe_empty, hasKernel_subdivideArcs_empty_iff]
      exact hK
    have hle := kernelSubdivisionNumber_le_card (fun _ h ↦ (Finset.notMem_empty _ h).elim) hK0
    simpa using hle

/-- $\kappa(D) = 0$ if and only if `D` itself has a kernel. -/
@[simp]
theorem kernelSubdivisionNumber_eq_zero_iff [Finite V] {D : Digraph V} :
    kernelSubdivisionNumber D = 0 ↔ HasKernel D :=
  kernelSubdivisionNumber_eq_zero_iff_of_finite_arcSet (Set.toFinite D.arcSet)

/-- For every finite digraph `D`, $0 \le \kappa(D) \le |A(D)|$. -/
theorem kernelSubdivisionNumber_le_arcCount [Fintype V] (D : Digraph V) :
    0 ≤ kernelSubdivisionNumber D ∧ kernelSubdivisionNumber D ≤ D.arcCount := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [kernelSubdivisionNumber, Digraph.arcCount_def]
  have hfin : D.arcSet.Finite := Set.toFinite D.arcSet
  refine ENat.toNat_le_of_le_natCast ?_
  calc
    ekernelSubdivisionNumber D ≤ D.arcSet.encard := ekernelSubdivisionNumber_le_arcEncard D
    _ = (D.arcSet.ncard : ℕ∞) := (hfin.cast_ncard_eq).symm

end Subdivisions

/-! ### Section 3: Acyclic & Transitive Kernels and Infinite Outward Paths -/

section AcyclicAndRays

/-- Every finite acyclic digraph `D` admits a kernel. -/
theorem HasKernel.of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) : HasKernel D :=
  hD.exists_isKernelSet

/-- Every finite loopless transitive digraph admits a kernel. -/
theorem HasKernel.of_isTrans {V : Type*} [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (htrans : IsTrans V D.Adj) : HasKernel D := by
  classical
  suffices ∀ (n : ℕ) (W : Type _) [Fintype W], Fintype.card W ≤ n →
      ∀ G : Digraph W, G.IsLoopless → IsTrans W G.Adj → HasKernel G by
    let _ : Fintype V := Fintype.ofFinite V
    exact this (Fintype.card V) V le_rfl D hloop htrans
  intro n
  induction n with
  | zero =>
    intro W _ hcard G _ _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    exact ⟨∅, G.isKernelSet_iff_sdiff.mpr ⟨G.isIndepSet_iff.mpr fun u _ ↦ hempty.elim u,
      fun u _ ↦ hempty.elim u⟩⟩
  | succ n ih =>
    intro W _ hcard G hG_loop hG_trans
    by_cases hne : Nonempty W
    · classical
      let A : Digraph W := ⟨fun u v ↦ G.Adj u v ∧ ¬ G.Adj v u⟩
      have hA_sub : ∀ {x y : W}, TransGen A.Adj x y → G.Adj x y := by
        intro x y htr
        induction htr with
        | single h => exact h.1
        | tail _ hyz ih_tr => exact hG_trans.trans _ _ _ ih_tr hyz.1
      have hA_acyc : A.IsAcyclic := by
        intro v hvv
        rcases TransGen.head'_iff.mp hvv with ⟨w, hvw, hwv⟩
        rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr
        · exact hG_loop v hvw.1
        · exact hvw.2 (hA_sub htr)
      obtain ⟨s, hs⟩ := hA_acyc.exists_isSink
      have hs_symm : ∀ w : W, G.Adj s w → G.Adj w s := by
        intro w hsw
        by_contra hws
        exact hs w ⟨hsw, hws⟩
      let R : Set W := {w : W | w ≠ s ∧ ¬ G.Adj w s}
      have hcard_R : Fintype.card ↥R ≤ n := by
        have hnotR : s ∉ R := fun h ↦ h.1 rfl
        have hlt : Fintype.card ↥R < Fintype.card W := by
          rw [Fintype.card_subtype]
          exact Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
              ⟨s, Finset.mem_univ s, fun h ↦ hnotR (Finset.mem_filter.mp h).2⟩)
        omega
      have hR_loop : (G.induce R).IsLoopless := fun u hu ↦ hG_loop u.1 (Digraph.induce_adj.mp hu)
      have hR_trans : IsTrans ↥R (G.induce R).Adj :=
        ⟨fun a b c hab hbc ↦ Digraph.induce_adj.mpr
          (hG_trans.trans _ _ _ (Digraph.induce_adj.mp hab) (Digraph.induce_adj.mp hbc))⟩
      obtain ⟨K₀, hK₀⟩ := ih ↥R hcard_R (G.induce R) hR_loop hR_trans
      obtain ⟨hind₀, habs₀⟩ := (G.induce R).isKernelSet_iff_sdiff.mp hK₀
      refine ⟨{s} ∪ Subtype.val '' K₀,
        G.isKernelSet_iff_sdiff.mpr
          ⟨isIndepSet_of_forall fun u v hu hv hadj ↦ ?_, fun u hu ↦ ?_⟩⟩
      · rcases hu with hu | ⟨u', hu', rfl⟩ <;> rcases hv with hv | ⟨v', hv', rfl⟩
        · rw [Set.mem_singleton_iff] at hu hv
          subst hu hv
          exact hG_loop _ hadj
        · rw [Set.mem_singleton_iff] at hu
          subst hu
          exact v'.2.2 (hs_symm v'.1 hadj)
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          exact u'.2.2 hadj
        · exact (G.induce R).isIndepSet_iff.mp hind₀ hu' hv' (Digraph.induce_adj.mpr hadj)
      · have hus : u ≠ s := fun h ↦ hu (Or.inl h)
        by_cases hadj_s : G.Adj u s
        · exact ⟨s, Or.inl rfl, hadj_s⟩
        · have huR : u ∈ R := ⟨hus, hadj_s⟩
          have huK₀ : (⟨u, huR⟩ : ↥R) ∉ K₀ := fun h ↦ hu (Or.inr ⟨⟨u, huR⟩, h, rfl⟩)
          obtain ⟨v', hv', hadj⟩ := habs₀ ⟨u, huR⟩ huK₀
          exact ⟨v'.1, Or.inr ⟨v', hv', rfl⟩, Digraph.induce_adj.mp hadj⟩
    · have hempty : IsEmpty W := not_nonempty_iff.mp hne
      exact ⟨∅, G.isKernelSet_iff_sdiff.mpr ⟨G.isIndepSet_iff.mpr fun u _ ↦ hempty.elim u,
        fun u _ ↦ hempty.elim u⟩⟩

/-- An **infinite outward path** (ray) in `D : Digraph V` is an injective sequence `f : ℕ → V`
with `D.Adj (f n) (f (n + 1))` for all `n : ℕ`. -/
def HasInfiniteOutwardPath {V : Type*} (D : Digraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n : ℕ, D.Adj (f n) (f (n + 1))

theorem hasInfiniteOutwardPath_def {V : Type*} (D : Digraph V) :
    HasInfiniteOutwardPath D =
      (∃ f : ℕ → V, Function.Injective f ∧ ∀ n : ℕ, D.Adj (f n) (f (n + 1))) := by rfl

@[simp]
theorem hasInfiniteOutwardPath_iff {V : Type*} {D : Digraph V} :
    HasInfiniteOutwardPath D ↔
      ∃ f : ℕ → V, Function.Injective f ∧ ∀ n : ℕ, D.Adj (f n) (f (n + 1)) := by rfl

/-- No finite digraph has an infinite outward path (by pigeonhole). -/
theorem not_hasInfiniteOutwardPath_of_finite {V : Type*} [Finite V]
    (D : Digraph V) : ¬ HasInfiniteOutwardPath D := by
  rintro ⟨f, hf, _⟩
  have hinf : Infinite V := Infinite.of_injective f hf
  exact hinf.false

end AcyclicAndRays

/-! ### Section 4: Core Paper Data Carriers -/

section CoreDataCarriers

/-- An **$H$-colored digraph** on vertex type `V` with color digraph `H : Digraph C` (possibly
with loops) consists of an underlying digraph `D : Digraph V` together with an arc coloring
`color : V → V → C` (Introduction, line 198). -/
@[ext]
structure HColoredDigraph (V C : Type*) where
  /-- Underlying digraph $D$. -/
  digraph : Digraph V
  /-- Arc coloring $c_D : V \to V \to V(H)$ assigning a color in $C$ to each ordered pair. -/
  color : V → V → C

/-- **Partial subdivision $R_H^G(D)$** of an $H$-colored digraph `Dc` with respect to `H`
and a spanning subdigraph `G ≤ Dc.digraph` satisfying $\delta^+_G(v) = 0 \iff \delta^+_D(v) = 0$. -/
structure PartialHSubdivision {V C : Type*} (H : Digraph C) (Dc : HColoredDigraph V C) where
  /-- Spanning subdigraph $G \subseteq D$ whose arcs are subdivided. -/
  subdigraph : Digraph V
  /-- $G$ is a spanning subdigraph of $D$. -/
  subdigraph_le : subdigraph ≤ Dc.digraph
  /-- Sink-preservation condition: $\delta^+_G(v) = 0 \iff \delta^+_D(v) = 0$. -/
  outDegree_zero_iff : ∀ v : V,
    (∀ w : V, ¬ subdigraph.Adj v w) ↔ (∀ w : V, ¬ Dc.digraph.Adj v w)
  /-- Color of $(u, e)$ for each arc $e \in A(G)$. -/
  firstColor : ↥subdigraph.arcSet → C
  /-- Color of $(e, v)$ for each arc $e \in A(G)$. -/
  secondColor : ↥subdigraph.arcSet → C
  /-- Condition that $(u, e, v)$ forms an $H$-walk of length 2 in the subdivision. -/
  adj_color : ∀ e : ↥subdigraph.arcSet, H.Adj (firstColor e) (secondColor e)

/-- Underlying vertex type $V(R_H^G(D)) = V(D) \oplus A(G)$ of a partial $H$-subdivision. -/
abbrev PartialHSubdivision.Vertex {V C : Type*} {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) : Type _ :=
  V ⊕ ↥R.subdigraph.arcSet

/-- **Full $H$-subdivision $S_H(D)$** of `Dc` with respect to `H`, assigning to every arc
$e = (u, v) \in A(D)$ colors `(firstColor e, secondColor e)` forming an arc in `H` so that
$(u, e, v)$ is an $H$-walk. -/
@[ext]
structure FullHSubdivision {V C : Type*} (H : Digraph C) (Dc : HColoredDigraph V C) where
  /-- Color assigned to $(u, e)$ for each arc $e = (u, v) \in A(D)$. -/
  firstColor : ↥Dc.digraph.arcSet → C
  /-- Color assigned to $(e, v)$ for each arc $e = (u, v) \in A(D)$. -/
  secondColor : ↥Dc.digraph.arcSet → C
  /-- Adjacency in $H$ ensuring $(u, e, v)$ is an $H$-walk. -/
  adj_color : ∀ e : ↥Dc.digraph.arcSet, H.Adj (firstColor e) (secondColor e)

/-- Vertex type of a `(p₀, …, p_{n-2})`-pithaya (dragon fruit) digraph with `n` hub vertices
`a₀, …, a_{n-1}` and, for each lobe `i : Fin (n - 1)`, `3 * p i` vertices `x_j^i, y_j^i, z_j^i`
indexed by `j : Fin (p i)`. -/
inductive PithayaVertex {n : ℕ} (p : Fin (n - 1) → ℕ) : Type
  | hub (k : Fin n)
  | x (i : Fin (n - 1)) (j : Fin (p i))
  | y (i : Fin (n - 1)) (j : Fin (p i))
  | z (i : Fin (n - 1)) (j : Fin (p i))
  deriving DecidableEq

/-- Finite enumeration of `PithayaVertex p`. -/
instance instFintypePithayaVertex {n : ℕ} (p : Fin (n - 1) → ℕ) :
    Fintype (PithayaVertex p) :=
  Fintype.ofEquiv (Fin n ⊕ Σ i : Fin (n - 1), Fin 3 × Fin (p i))
    { toFun := fun
        | .inl k => .hub k
        | .inr ⟨i, ⟨0, _⟩, j⟩ => .x i j
        | .inr ⟨i, ⟨1, _⟩, j⟩ => .y i j
        | .inr ⟨i, ⟨_ + 2, _⟩, j⟩ => .z i j
      invFun := fun
        | .hub k => .inl k
        | .x i j => .inr ⟨i, ⟨0, by decide⟩, j⟩
        | .y i j => .inr ⟨i, ⟨1, by decide⟩, j⟩
        | .z i j => .inr ⟨i, ⟨2, by decide⟩, j⟩
      left_inv := fun s ↦ by
        rcases s with k | ⟨i, ⟨_ | _ | _ | c, hc⟩, j⟩ <;> try rfl
        omega
      right_inv := fun v ↦ by cases v <;> rfl }

/-- Vertex type of a split-root product of `J : Digraph VJ` with a family `{G i}_{i : Fin m}`
at distinguished vertices `v : Fin m → VJ`: the undistinguished vertices `{u // ∀ i, v i ≠ u}`
together with the disjoint union of the component vertex types `Σ i, VG i`. -/
abbrev SplitRootVertex {m : ℕ} (VJ : Type*) (VG : Fin m → Type*) (v : Fin m → VJ) : Type _ :=
  {u : VJ // ∀ i : Fin m, v i ≠ u} ⊕ Σ i : Fin m, VG i

end CoreDataCarriers

end Papers.arxiv_2312_16651
