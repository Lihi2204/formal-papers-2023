module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Data.Finset.Laminar

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Semi-Uncrossable Set Families

Core definitions and basic structural properties from Section 1 and Section 3 of Zeev Nutov,
"Extending the primal-dual 2-approximation algorithm beyond uncrossable set families"
(`arXiv:2307.08270`).

## Main definitions

- `coversEdge`, `edgeCut`, `cutDegree`: edge cuts `δ_J(S)` and cut degrees `d_J(S)` of an
  undirected edge set `J : Finset (Sym2 V)`.
- `IsCover`, `IsMinimalCover`, `residual`, `cores`: edge covers, inclusion-minimal covers,
  residual families `ℱ^I`, and inclusion-minimal members (`ℱ`-cores) `𝒞(ℱ)`.
- `IsLaminar`, `IsWitnessSet`, `IsWitnessFamily`: laminar families (reusing
  `Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`) and witness families.
- `IsMonotone`, `IsSymmetric`, `IsDisjointnessCompliable`, `IsProper`, `IsUncrossable`,
  `IsSemiUncrossable`, `IsPliable`: set family classes studied in `arXiv:2307.08270`.

## Main results

- `isDisjointnessCompliable_iff_disjoint_union`: equivalence with Goemans–Williamson disjointness.
- `IsMonotone.isDisjointnessCompliable`, `IsMonotone.isUncrossable`, `IsProper.isUncrossable`.
- `IsUncrossable.isSemiUncrossable`, `IsSemiUncrossable.isPliable`.
- `isUncrossable_of_isSymmetric_of_inter_or_sdiff` and
  `isUncrossable_of_isSymmetric_of_isSemiUncrossable` (Observation (A)): for symmetric families,
  semi-uncrossable coincides with uncrossable.
- Submodularity (`cutDegree_inter_add_union_le`) and posimodularity
  (`cutDegree_sdiff_add_sdiff_le`) of undirected cut degrees.
-/

public section

namespace Papers.arxiv_2307_08270

section EdgeCuts

variable {V : Type*}

/-- An undirected edge `e : Sym2 V` covers a vertex set `S` if it has one endpoint in `S` and
the other outside `S`. -/
def coversEdge (e : Sym2 V) (S : Finset V) : Prop :=
  Sym2.lift ⟨fun u v ↦ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S), fun _ _ ↦ propext or_comm⟩ e

/-- Computable decidability of `coversEdge`. -/
instance instDecidableCoversEdge [DecidableEq V] (e : Sym2 V) (S : Finset V) :
    Decidable (coversEdge e S) :=
  decidable_of_iff
    (Sym2.lift ⟨fun u v ↦ (decide (u ∈ S) && !decide (v ∈ S)) ||
      (decide (v ∈ S) && !decide (u ∈ S)), fun _ _ ↦ Bool.or_comm _ _⟩ e = true)
    (by
      induction e using Sym2.ind with
      | _ u v =>
        change ((decide (u ∈ S) && !decide (v ∈ S)) ||
            (decide (v ∈ S) && !decide (u ∈ S))) = true ↔
          ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S))
        simp)

/-- Characterization of `coversEdge` on an explicit unordered pair `s(u, v)`. -/
@[simp]
theorem coversEdge_mk (u v : V) (S : Finset V) :
    coversEdge s(u, v) S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) :=
  Iff.rfl

/-- Characterization of `coversEdge` in terms of endpoint membership. -/
theorem coversEdge_iff {e : Sym2 V} {S : Finset V} :
    coversEdge e S ↔ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact ⟨a, ha, b, hb, rfl⟩
      · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩

/-- No edge covers the empty vertex set. -/
@[simp]
theorem not_coversEdge_empty (e : Sym2 V) : ¬ coversEdge e (∅ : Finset V) := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- No edge covers the full vertex set. -/
@[simp]
theorem not_coversEdge_univ [Fintype V] (e : Sym2 V) :
    ¬ coversEdge e (Finset.univ : Finset V) := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- A diagonal (self-loop) pair covers no set. -/
theorem not_coversEdge_of_isDiag {e : Sym2 V} (h : e.IsDiag) (S : Finset V) :
    ¬ coversEdge e S := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    simp

/-- An edge covers a set `S` if and only if it covers its complement `Sᶜ`. -/
@[simp]
theorem coversEdge_compl [Fintype V] [DecidableEq V] (e : Sym2 V) (S : Finset V) :
    coversEdge e Sᶜ ↔ coversEdge e S := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [coversEdge_mk, Finset.mem_compl]
    tauto

/-- If an edge covers `A ∩ B`, then it covers `A` or `B` (`arXiv:2307.08270`, Section 3). -/
theorem coversEdge_inter_or [DecidableEq V] {e : Sym2 V} {A B : Finset V}
    (h : coversEdge e (A ∩ B)) : coversEdge e A ∨ coversEdge e B := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [coversEdge_mk, Finset.mem_inter] at h ⊢
    tauto

/-- If an edge covers `A ∪ B`, then it covers `A` or `B` (`arXiv:2307.08270`, Section 3). -/
theorem coversEdge_union_or [DecidableEq V] {e : Sym2 V} {A B : Finset V}
    (h : coversEdge e (A ∪ B)) : coversEdge e A ∨ coversEdge e B := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [coversEdge_mk, Finset.mem_union] at h ⊢
    tauto

/-- If an edge covers `A \ B`, then it covers `A` or `B` (`arXiv:2307.08270`, Section 3). -/
theorem coversEdge_sdiff_or [DecidableEq V] {e : Sym2 V} {A B : Finset V}
    (h : coversEdge e (A \ B)) : coversEdge e A ∨ coversEdge e B := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [coversEdge_mk, Finset.mem_sdiff] at h ⊢
    tauto

/-- If `e` covers `S`, then its endpoints inside and outside `S` are uniquely determined. -/
theorem coversEdge_existsUnique_endpoints {e : Sym2 V} {S : Finset V} (h : coversEdge e S) :
    ∃! p : V × V, p.1 ∈ S ∧ p.2 ∉ S ∧ e = s(p.1, p.2) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := coversEdge_iff.mp h
  refine ⟨(u, v), ⟨hu, hv, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd ha hv

/-- The edge cut `δ_J(S)` of an edge set `J` across a vertex set `S`. -/
@[expose]
def edgeCut [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  J.filter fun e ↦ coversEdge e S

/-- The cut degree `d_J(S) = |δ_J(S)|` of an edge set `J` across `S`. -/
@[expose]
def cutDegree [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) : ℕ :=
  (edgeCut J S).card

/-- `cutDegree J S` equals `(edgeCut J S).card`. -/
theorem cutDegree_eq_card [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) :
    cutDegree J S = (edgeCut J S).card := rfl

/-- Membership characterization for `edgeCut`. -/
@[simp]
theorem mem_edgeCut [DecidableEq V] {J : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ edgeCut J S ↔ e ∈ J ∧ coversEdge e S :=
  Finset.mem_filter

/-- `edgeCut J S` is a subset of `J`. -/
theorem edgeCut_subset [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) :
    edgeCut J S ⊆ J :=
  Finset.filter_subset _ _

/-- `edgeCut` is monotone in the edge set `J`. -/
@[gcongr]
theorem edgeCut_mono [DecidableEq V] {J₁ J₂ : Finset (Sym2 V)} (h : J₁ ⊆ J₂) (S : Finset V) :
    edgeCut J₁ S ⊆ edgeCut J₂ S :=
  Finset.filter_subset_filter _ h

/-- `cutDegree` is monotone in the edge set `J`. -/
@[gcongr]
theorem cutDegree_mono [DecidableEq V] {J₁ J₂ : Finset (Sym2 V)} (h : J₁ ⊆ J₂) (S : Finset V) :
    cutDegree J₁ S ≤ cutDegree J₂ S :=
  Finset.card_le_card (edgeCut_mono h S)

/-- `edgeCut` on an empty edge set is empty. -/
@[simp]
theorem edgeCut_empty_left [DecidableEq V] (S : Finset V) :
    edgeCut (∅ : Finset (Sym2 V)) S = ∅ :=
  Finset.filter_empty _

/-- `cutDegree` on an empty edge set is zero. -/
@[simp]
theorem cutDegree_empty_left [DecidableEq V] (S : Finset V) :
    cutDegree (∅ : Finset (Sym2 V)) S = 0 := by
  simp [cutDegree]

/-- `edgeCut` of the empty vertex set is empty. -/
@[simp]
theorem edgeCut_empty_right [DecidableEq V] (J : Finset (Sym2 V)) :
    edgeCut J (∅ : Finset V) = ∅ := by
  ext e
  simp

/-- `cutDegree` of the empty vertex set is zero. -/
@[simp]
theorem cutDegree_empty_right [DecidableEq V] (J : Finset (Sym2 V)) :
    cutDegree J (∅ : Finset V) = 0 := by
  simp [cutDegree]

/-- `edgeCut` of the full vertex set is empty. -/
@[simp]
theorem edgeCut_univ_right [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) :
    edgeCut J (Finset.univ : Finset V) = ∅ := by
  ext e
  simp

/-- `cutDegree` of the full vertex set is zero. -/
@[simp]
theorem cutDegree_univ_right [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) :
    cutDegree J (Finset.univ : Finset V) = 0 := by
  simp [cutDegree]

/-- `edgeCut` is invariant under complementing `S`. -/
@[simp]
theorem edgeCut_compl [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) :
    edgeCut J Sᶜ = edgeCut J S := by
  ext e
  simp

/-- `cutDegree` is invariant under complementing `S`. -/
@[simp]
theorem cutDegree_compl [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) (S : Finset V) :
    cutDegree J Sᶜ = cutDegree J S := by
  simp [cutDegree]

/-- `edgeCut` distributes over unions of edge sets. -/
theorem edgeCut_union [DecidableEq V] (J₁ J₂ : Finset (Sym2 V)) (S : Finset V) :
    edgeCut (J₁ ∪ J₂) S = edgeCut J₁ S ∪ edgeCut J₂ S :=
  Finset.filter_union _ _ _

/-- `cutDegree` is additive on disjoint edge sets. -/
theorem cutDegree_union_of_disjoint [DecidableEq V] {J₁ J₂ : Finset (Sym2 V)}
    (h : Disjoint J₁ J₂) (S : Finset V) :
    cutDegree (J₁ ∪ J₂) S = cutDegree J₁ S + cutDegree J₂ S := by
  unfold cutDegree
  rw [edgeCut_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (edgeCut_subset J₁ S) (edgeCut_subset J₂ S) h

/-- Characterization of `cutDegree J S = 0`. -/
theorem cutDegree_eq_zero_iff [DecidableEq V] {J : Finset (Sym2 V)} {S : Finset V} :
    cutDegree J S = 0 ↔ ∀ e ∈ J, ¬ coversEdge e S := by
  simp [cutDegree, edgeCut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Characterization of `1 ≤ cutDegree J S`. -/
theorem one_le_cutDegree_iff [DecidableEq V] {J : Finset (Sym2 V)} {S : Finset V} :
    1 ≤ cutDegree J S ↔ ∃ e ∈ J, coversEdge e S := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, cutDegree_eq_zero_iff]
  push Not
  rfl

/-- Submodularity of the undirected cut degree function:
`d_J(A ∩ B) + d_J(A ∪ B) ≤ d_J(A) + d_J(B)`. -/
theorem cutDegree_inter_add_union_le [DecidableEq V] (J : Finset (Sym2 V)) (A B : Finset V) :
    cutDegree J (A ∩ B) + cutDegree J (A ∪ B) ≤ cutDegree J A + cutDegree J B := by
  have hcard : ∀ S : Finset V, cutDegree J S = ∑ e ∈ J, if coversEdge e S then 1 else 0 := by
    intro S
    rw [cutDegree, edgeCut, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
      simp [coversEdge_mk, huA, hvA, huB, hvB]

/-- Posimodularity of the undirected cut degree function:
`d_J(A \ B) + d_J(B \ A) ≤ d_J(A) + d_J(B)`. -/
theorem cutDegree_sdiff_add_sdiff_le [DecidableEq V] (J : Finset (Sym2 V)) (A B : Finset V) :
    cutDegree J (A \ B) + cutDegree J (B \ A) ≤ cutDegree J A + cutDegree J B := by
  have hcard : ∀ S : Finset V, cutDegree J S = ∑ e ∈ J, if coversEdge e S then 1 else 0 := by
    intro S
    rw [cutDegree, edgeCut, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
      simp [coversEdge_mk, huA, hvA, huB, hvB]

/-- An edge set `J` covers a set family `ℱ` if every `S ∈ ℱ` has `d_J(S) ≥ 1`. -/
def IsCover [DecidableEq V] (J : Finset (Sym2 V)) (ℱ : Finset (Finset V)) : Prop :=
  ∀ S ∈ ℱ, 1 ≤ cutDegree J S

/-- Characterization of `IsCover`. -/
theorem isCover_iff [DecidableEq V] {J : Finset (Sym2 V)} {ℱ : Finset (Finset V)} :
    IsCover J ℱ ↔ ∀ S ∈ ℱ, 1 ≤ cutDegree J S := Iff.rfl

/-- Computable decidability of `IsCover`. -/
instance instDecidableIsCover [DecidableEq V] (J : Finset (Sym2 V)) (ℱ : Finset (Finset V)) :
    Decidable (IsCover J ℱ) :=
  inferInstanceAs (Decidable (∀ S ∈ ℱ, 1 ≤ cutDegree J S))

/-- `IsCover` is monotone in the edge set `J`. -/
theorem IsCover.mono_edges [DecidableEq V] {J₁ J₂ : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    (h : IsCover J₁ ℱ) (hsub : J₁ ⊆ J₂) : IsCover J₂ ℱ :=
  fun S hS ↦ le_trans (h S hS) (cutDegree_mono hsub S)

/-- `IsCover` is antitone in the set family `ℱ`. -/
theorem IsCover.anti_family [DecidableEq V] {J : Finset (Sym2 V)} {ℱ₁ ℱ₂ : Finset (Finset V)}
    (h : IsCover J ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : IsCover J ℱ₁ :=
  fun S hS ↦ h S (hsub hS)

/-- Every edge set covers the empty family. -/
@[simp]
theorem isCover_empty_right [DecidableEq V] (J : Finset (Sym2 V)) :
    IsCover J (∅ : Finset (Finset V)) :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- If `J` covers `ℱ`, then `∅ ∉ ℱ`. -/
theorem IsCover.notMem_empty [DecidableEq V] {J : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    (h : IsCover J ℱ) : (∅ : Finset V) ∉ ℱ := by
  intro hmem
  have h1 := h ∅ hmem
  simp at h1

/-- If `J` covers `ℱ`, then `Finset.univ ∉ ℱ`. -/
theorem IsCover.notMem_univ [Fintype V] [DecidableEq V] {J : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (h : IsCover J ℱ) : (Finset.univ : Finset V) ∉ ℱ := by
  intro hmem
  have h1 := h Finset.univ hmem
  simp at h1

/-- An edge set `I` is an inclusion-minimal cover of `ℱ` if `I` covers `ℱ` and removing any
single edge from `I` yields a non-cover. -/
def IsMinimalCover [DecidableEq V] (I : Finset (Sym2 V)) (ℱ : Finset (Finset V)) : Prop :=
  IsCover I ℱ ∧ ∀ e ∈ I, ¬ IsCover (I.erase e) ℱ

/-- Characterization of `IsMinimalCover`. -/
theorem isMinimalCover_iff [DecidableEq V] {I : Finset (Sym2 V)} {ℱ : Finset (Finset V)} :
    IsMinimalCover I ℱ ↔ IsCover I ℱ ∧ ∀ e ∈ I, ¬ IsCover (I.erase e) ℱ := Iff.rfl

/-- An inclusion-minimal cover is a cover. -/
theorem IsMinimalCover.isCover [DecidableEq V] {I : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    (h : IsMinimalCover I ℱ) : IsCover I ℱ := h.1

/-- Computable decidability of `IsMinimalCover`. -/
instance instDecidableIsMinimalCover [DecidableEq V] (I : Finset (Sym2 V))
    (ℱ : Finset (Finset V)) : Decidable (IsMinimalCover I ℱ) :=
  inferInstanceAs (Decidable (IsCover I ℱ ∧ ∀ e ∈ I, ¬ IsCover (I.erase e) ℱ))

/-- Inclusion-minimal cover is equivalent to covering `ℱ` with no proper subset covering `ℱ`. -/
theorem isMinimalCover_iff_forall_ssubset [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} :
    IsMinimalCover I ℱ ↔ IsCover I ℱ ∧ ∀ J ⊂ I, ¬ IsCover J ℱ := by
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun J hJ hJcov ↦ ?_⟩
    obtain ⟨e, heI, heJ⟩ := Finset.exists_of_ssubset hJ
    exact hmin e heI (hJcov.mono_edges (Finset.subset_erase.mpr ⟨hJ.subset, heJ⟩))
  · rintro ⟨hcov, hmin⟩
    exact ⟨hcov, fun e he ↦ hmin (I.erase e) (Finset.erase_ssubset he)⟩

/-- Every edge in an inclusion-minimal cover `I` of `ℱ` admits a witness set `S ∈ ℱ` with
`δ_I(S) = {e}`. -/
theorem IsMinimalCover.exists_witness [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hmin : IsMinimalCover I ℱ) {e : Sym2 V} (he : e ∈ I) :
    ∃ S ∈ ℱ, edgeCut I S = {e} := by
  have hnot : ¬ IsCover (I.erase e) ℱ := hmin.2 e he
  simp only [IsCover, not_forall, not_le, Nat.lt_one_iff] at hnot
  obtain ⟨S, hSℱ, hdeg0⟩ := hnot
  have hnone := cutDegree_eq_zero_iff.mp hdeg0
  have hcovS : ∃ f ∈ I, coversEdge f S := one_le_cutDegree_iff.mp (hmin.1 S hSℱ)
  obtain ⟨f, hfI, hfcov⟩ := hcovS
  have hfe : f = e := by
    by_contra hne
    exact hnone f (Finset.mem_erase.mpr ⟨hne, hfI⟩) hfcov
  subst hfe
  refine ⟨S, hSℱ, ?_⟩
  ext g
  simp only [mem_edgeCut, Finset.mem_singleton]
  constructor
  · rintro ⟨hgI, hgcov⟩
    by_contra hne
    exact hnone g (Finset.mem_erase.mpr ⟨hne, hgI⟩) hgcov
  · rintro rfl
    exact ⟨he, hfcov⟩

/-- The residual family `ℱ^I = {S ∈ ℱ : d_I(S) = 0}` of sets not yet covered by `I`. -/
@[expose]
def residual [DecidableEq V] (ℱ : Finset (Finset V)) (I : Finset (Sym2 V)) : Finset (Finset V) :=
  ℱ.filter fun S ↦ cutDegree I S = 0

/-- Membership characterization for `residual`. -/
@[simp]
theorem mem_residual [DecidableEq V] {ℱ : Finset (Finset V)} {I : Finset (Sym2 V)} {S : Finset V} :
    S ∈ residual ℱ I ↔ S ∈ ℱ ∧ cutDegree I S = 0 :=
  Finset.mem_filter

/-- `residual ℱ I` is a subset of `ℱ`. -/
theorem residual_subset [DecidableEq V] (ℱ : Finset (Finset V)) (I : Finset (Sym2 V)) :
    residual ℱ I ⊆ ℱ :=
  Finset.filter_subset _ _

/-- The residual family with respect to the empty edge set is `ℱ` itself. -/
@[simp]
theorem residual_empty [DecidableEq V] (ℱ : Finset (Finset V)) :
    residual ℱ (∅ : Finset (Sym2 V)) = ℱ := by
  ext S
  simp

/-- `I` covers `ℱ` if and only if the residual family `ℱ^I` is empty. -/
theorem isCover_iff_residual_eq_empty [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} :
    IsCover I ℱ ↔ residual ℱ I = ∅ := by
  simp [IsCover, residual, Finset.filter_eq_empty_iff, Nat.one_le_iff_ne_zero]

/-- The family `𝒞(ℱ)` of `ℱ`-cores, i.e., inclusion-minimal members of `ℱ`. -/
@[expose]
def cores [DecidableEq V] (ℱ : Finset (Finset V)) : Finset (Finset V) :=
  ℱ.filter fun C ↦ ∀ S ∈ ℱ, S ⊆ C → S = C

/-- Membership characterization for `cores`. -/
theorem mem_cores [DecidableEq V] {ℱ : Finset (Finset V)} {C : Finset V} :
    C ∈ cores ℱ ↔ C ∈ ℱ ∧ ∀ S ∈ ℱ, S ⊆ C → S = C :=
  Finset.mem_filter

/-- Every core of `ℱ` belongs to `ℱ`. -/
theorem cores_subset [DecidableEq V] (ℱ : Finset (Finset V)) : cores ℱ ⊆ ℱ :=
  Finset.filter_subset _ _

/-- Every member of a finite set family `ℱ` contains an `ℱ`-core. -/
theorem exists_core_subset [DecidableEq V] {ℱ : Finset (Finset V)} {S : Finset V} (hS : S ∈ ℱ) :
    ∃ C ∈ cores ℱ, C ⊆ S := by
  let sub := ℱ.filter (fun T ↦ T ⊆ S)
  have hne : sub.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
  obtain ⟨C, hCsub, hCmin⟩ := Finset.exists_min_image sub Finset.card hne
  obtain ⟨hCℱ, hCS⟩ := Finset.mem_filter.mp hCsub
  refine ⟨C, mem_cores.mpr ⟨hCℱ, fun T hT hTC ↦ ?_⟩, hCS⟩
  have hTsub : T ∈ sub := Finset.mem_filter.mpr ⟨hT, hTC.trans hCS⟩
  exact Finset.eq_of_subset_of_card_le hTC (hCmin T hTsub)

/-- `cores ℱ` is nonempty if and only if `ℱ` is nonempty. -/
@[simp]
theorem cores_nonempty_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    (cores ℱ).Nonempty ↔ ℱ.Nonempty :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, cores_subset ℱ hC⟩,
    fun ⟨_, hS⟩ ↦ let ⟨C, hC, _⟩ := exists_core_subset hS; ⟨C, hC⟩⟩

/-- `cores ℱ` is empty if and only if `ℱ` is empty. -/
@[simp]
theorem cores_eq_empty_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    cores ℱ = ∅ ↔ ℱ = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty, cores_nonempty_iff]

/-- A set family `ℒ` is *laminar* if its members are pairwise nested or disjoint
(reusing `Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`). -/
def IsLaminar (ℒ : Finset (Finset V)) : Prop :=
  (ℒ : Set (Finset V)).Pairwise Finset.NestedOrDisjoint

/-- Pointwise characterization of `IsLaminar`. -/
theorem isLaminar_iff {ℒ : Finset (Finset V)} :
    IsLaminar ℒ ↔ ∀ A ∈ ℒ, ∀ B ∈ ℒ, Finset.NestedOrDisjoint A B := by
  constructor
  · intro h A hA B hB
    by_cases hAB : A = B
    · subst hAB; exact Finset.NestedOrDisjoint.of_subset Finset.Subset.rfl
    · exact h hA hB hAB
  · intro h A hA B hB _
    exact h A hA B hB

/-- Computable decidability of `IsLaminar`. -/
instance instDecidableIsLaminar [DecidableEq V] (ℒ : Finset (Finset V)) :
    Decidable (IsLaminar ℒ) :=
  decidable_of_iff (∀ A ∈ ℒ, ∀ B ∈ ℒ, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (by
    simp only [isLaminar_iff, Finset.nestedOrDisjoint_def])

/-- Any subfamily of a laminar family is laminar. -/
theorem IsLaminar.subset {ℒ₁ ℒ₂ : Finset (Finset V)} (h : IsLaminar ℒ₂) (hsub : ℒ₁ ⊆ ℒ₂) :
    IsLaminar ℒ₁ :=
  h.mono hsub

/-- If `U` is nested or disjoint with both `A` and `B`, and `¬ B ⊆ A`, then `U` is nested or
disjoint with `A \ B`. -/
theorem nestedOrDisjoint_sdiff_left [DecidableEq V] {A B U : Finset V}
    (hBA : ¬ B ⊆ A)
    (hA : Finset.NestedOrDisjoint A U) (hB : Finset.NestedOrDisjoint B U) :
    Finset.NestedOrDisjoint (A \ B) U := by
  rw [Finset.nestedOrDisjoint_def] at hA hB ⊢
  rcases hA with hAU | hUA | hdisjA
  · exact Or.inl (Finset.sdiff_subset.trans hAU)
  · rcases hB with hBU | hUB | hdisjB
    · exact absurd (hBU.trans hUA) hBA
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxA hxU ↦
        (Finset.mem_sdiff.mp hxA).2 (hUB hxU)))
    · exact Or.inr (Or.inl (Finset.subset_sdiff.mpr ⟨hUA, hdisjB.symm⟩))
  · exact Or.inr (Or.inr (hdisjA.mono_left Finset.sdiff_subset))

/-- The empty family is laminar. -/
@[simp]
theorem isLaminar_empty : IsLaminar (∅ : Finset (Finset V)) := by
  simp [IsLaminar]

/-- A set `S ∈ ℱ` is a *witness set* for `e` with respect to `I` if `δ_I(S) = {e}`. -/
def IsWitnessSet [DecidableEq V] (I : Finset (Sym2 V)) (ℱ : Finset (Finset V))
    (e : Sym2 V) (S : Finset V) : Prop :=
  S ∈ ℱ ∧ edgeCut I S = {e}

/-- Characterization of `IsWitnessSet`. -/
theorem isWitnessSet_iff [DecidableEq V] {I : Finset (Sym2 V)} {ℱ : Finset (Finset V)}
    {e : Sym2 V} {S : Finset V} :
    IsWitnessSet I ℱ e S ↔ S ∈ ℱ ∧ edgeCut I S = {e} := Iff.rfl

/-- A subfamily `ℒ ⊆ ℱ` is a *witness family* for `I` if `|ℒ| = |I|` and every `e ∈ I` has a
witness set in `ℒ` (`arXiv:2307.08270`, Section 3). -/
def IsWitnessFamily [DecidableEq V] (I : Finset (Sym2 V)) (ℱ : Finset (Finset V))
    (ℒ : Finset (Finset V)) : Prop :=
  ℒ ⊆ ℱ ∧ ℒ.card = I.card ∧ ∀ e ∈ I, ∃ S ∈ ℒ, edgeCut I S = {e}

/-- Characterization of `IsWitnessFamily`. -/
theorem isWitnessFamily_iff [DecidableEq V] {I : Finset (Sym2 V)} {ℱ ℒ : Finset (Finset V)} :
    IsWitnessFamily I ℱ ℒ ↔ ℒ ⊆ ℱ ∧ ℒ.card = I.card ∧ ∀ e ∈ I, ∃ S ∈ ℒ, edgeCut I S = {e} :=
  Iff.rfl

/-- Computable decidability of `IsWitnessFamily`. -/
instance instDecidableIsWitnessFamily [DecidableEq V] (I : Finset (Sym2 V))
    (ℱ ℒ : Finset (Finset V)) : Decidable (IsWitnessFamily I ℱ ℒ) :=
  inferInstanceAs (Decidable (ℒ ⊆ ℱ ∧ ℒ.card = I.card ∧ ∀ e ∈ I, ∃ S ∈ ℒ, edgeCut I S = {e}))

/-- In a witness family `ℒ` for `I`, every member `S ∈ ℒ` is a witness set for a unique edge
`e ∈ I`. -/
theorem IsWitnessFamily.forall_mem_existsUnique_edge [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ ℒ : Finset (Finset V)} (hℒ : IsWitnessFamily I ℱ ℒ) :
    ∀ S ∈ ℒ, ∃! e ∈ I, edgeCut I S = {e} := by
  rcases hℒ with ⟨_, hcard, hwit⟩
  choose f hfℒ hfe using fun e (he : e ∈ I) ↦ hwit e he
  have hmaps : Set.MapsTo (fun e : {e // e ∈ I} ↦ f e.1 e.2) Set.univ (ℒ : Set (Finset V)) :=
    fun e _ ↦ hfℒ e.1 e.2
  have hinj : Function.Injective (fun e : {e // e ∈ I} ↦ f e.1 e.2) := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    dsimp only at heq
    have h1 := hfe e₁ he₁
    have h2 := hfe e₂ he₂
    rw [heq] at h1
    have : ({e₁} : Finset (Sym2 V)) = {e₂} := h1.symm.trans h2
    exact Subtype.ext (Finset.singleton_injective this)
  have himg_sub : (I.attach.image fun e ↦ f e.1 e.2) ⊆ ℒ := by
    intro S hS
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact hfℒ e he
  have himg_card : (I.attach.image fun e ↦ f e.1 e.2).card = ℒ.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard]
  have himg_eq : (I.attach.image fun e ↦ f e.1 e.2) = ℒ :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  intro S hS
  rw [← himg_eq] at hS
  obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hS
  refine ⟨e, ⟨he, hfe e he⟩, ?_⟩
  rintro e' ⟨_, hcut'⟩
  have : ({e'} : Finset (Sym2 V)) = {e} := hcut'.symm.trans (hfe e he)
  exact Finset.singleton_injective this

/-- In a witness family `ℒ` for `I`, distinct sets in `ℒ` witness distinct edges. -/
theorem IsWitnessFamily.eq_of_edgeCut_eq [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ ℒ : Finset (Finset V)} (hℒ : IsWitnessFamily I ℱ ℒ)
    {S₁ S₂ : Finset V} (hS₁ : S₁ ∈ ℒ) (hS₂ : S₂ ∈ ℒ) {e : Sym2 V}
    (h1 : edgeCut I S₁ = {e}) (h2 : edgeCut I S₂ = {e}) : S₁ = S₂ := by
  by_contra hne
  rcases hℒ with ⟨_, hcard, hwit⟩
  choose f hfℒ hfe using fun g (hg : g ∈ I) ↦ hwit g hg
  have hinj : Function.Injective (fun g : {g // g ∈ I} ↦ f g.1 g.2) := by
    intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    dsimp only at heq
    have hg1 := hfe g₁ hg₁
    have hg2 := hfe g₂ hg₂
    rw [heq] at hg1
    exact Subtype.ext (Finset.singleton_injective (hg1.symm.trans hg2))
  have himg_sub : (I.attach.image fun g ↦ f g.1 g.2) ⊆ ℒ := by
    intro S hS
    obtain ⟨⟨g, hg⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact hfℒ g hg
  have himg_eq : (I.attach.image fun g ↦ f g.1 g.2) = ℒ :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard])
  rw [← himg_eq] at hS₁ hS₂
  obtain ⟨⟨g₁, hg₁⟩, _, rfl⟩ := Finset.mem_image.mp hS₁
  obtain ⟨⟨g₂, hg₂⟩, _, rfl⟩ := Finset.mem_image.mp hS₂
  have hge₁ : g₁ = e := Finset.singleton_injective ((hfe g₁ hg₁).symm.trans h1)
  have hge₂ : g₂ = e := Finset.singleton_injective ((hfe g₂ hg₂).symm.trans h2)
  subst hge₁
  subst hge₂
  exact hne rfl

end EdgeCuts

section SetFamilyClasses

variable {V : Type*}

/-- A set family `ℱ` is *monotone* if `∅ ≠ S' ⊆ S ∈ ℱ → S' ∈ ℱ`
(`arXiv:2307.08270`, Section 1). -/
def IsMonotone (ℱ : Finset (Finset V)) : Prop :=
  ∀ S ∈ ℱ, ∀ S' : Finset V, S'.Nonempty → S' ⊆ S → S' ∈ ℱ

/-- Characterization of `IsMonotone`. -/
theorem isMonotone_iff {ℱ : Finset (Finset V)} :
    IsMonotone ℱ ↔ ∀ S ∈ ℱ, ∀ S' : Finset V, S'.Nonempty → S' ⊆ S → S' ∈ ℱ := Iff.rfl

/-- A set family `ℱ` is *symmetric* if `S ∈ ℱ → Sᶜ ∈ ℱ`
(`arXiv:2307.08270`, Section 1). -/
def IsSymmetric [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ S ∈ ℱ, Sᶜ ∈ ℱ

/-- Characterization of `IsSymmetric`. -/
theorem isSymmetric_iff [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsSymmetric ℱ ↔ ∀ S ∈ ℱ, Sᶜ ∈ ℱ := Iff.rfl

/-- A set family `ℱ` is *disjointness compliable* if `∅ ≠ S' ⊆ S ∈ ℱ → S' ∈ ℱ ∨ S \ S' ∈ ℱ`
(`arXiv:2307.08270`, Section 1). -/
def IsDisjointnessCompliable [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ S ∈ ℱ, ∀ S' : Finset V, S'.Nonempty → S' ⊆ S → S' ∈ ℱ ∨ S \ S' ∈ ℱ

/-- Characterization of `IsDisjointnessCompliable`. -/
theorem isDisjointnessCompliable_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsDisjointnessCompliable ℱ ↔
      ∀ S ∈ ℱ, ∀ S' : Finset V, S'.Nonempty → S' ⊆ S → S' ∈ ℱ ∨ S \ S' ∈ ℱ := Iff.rfl

/-- Equivalence with the Goemans–Williamson disjointness property (`arXiv:2307.08270`,
Section 1): for disjoint `A, B`, `A ∪ B ∈ ℱ → A ∈ ℱ ∨ B ∈ ℱ`. -/
theorem isDisjointnessCompliable_iff_disjoint_union [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsDisjointnessCompliable ℱ ↔
      ∀ A B : Finset V, Disjoint A B → A ∪ B ∈ ℱ → A ∈ ℱ ∨ B ∈ ℱ := by
  constructor
  · intro h A B hdisj hAB
    by_cases hA : A.Nonempty
    · have := h (A ∪ B) hAB A hA Finset.subset_union_left
      rwa [Finset.union_sdiff_cancel_left hdisj] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      rw [Finset.empty_union] at hAB
      exact Or.inr hAB
  · intro h S hS S' _ hsub
    have hdisj : Disjoint S' (S \ S') := Finset.disjoint_sdiff
    have hunion : S' ∪ (S \ S') = S := Finset.union_sdiff_of_subset hsub
    rw [← hunion] at hS
    exact h S' (S \ S') hdisj hS

/-- A set family `ℱ` is *proper* if it is both symmetric and disjointness compliable
(`arXiv:2307.08270`, Section 1). -/
def IsProper [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  IsSymmetric ℱ ∧ IsDisjointnessCompliable ℱ

/-- Characterization of `IsProper`. -/
theorem isProper_iff [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsProper ℱ ↔ IsSymmetric ℱ ∧ IsDisjointnessCompliable ℱ := Iff.rfl

/-- A set family `ℱ` is *uncrossable* if for all `A, B ∈ ℱ`, either `A ∩ B, A ∪ B ∈ ℱ` or
`A \ B, B \ A ∈ ℱ` (`arXiv:2307.08270`, Section 1). -/
def IsUncrossable [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)

/-- Characterization of `IsUncrossable`. -/
theorem isUncrossable_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsUncrossable ℱ ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) :=
  Iff.rfl

/-- A set family `ℱ` is *semi-uncrossable* if for all `A, B ∈ ℱ`, either
`A ∩ B ∈ ℱ` together with at least one of `A ∪ B, A \ B, B \ A ∈ ℱ`, or `A \ B, B \ A ∈ ℱ`
(`arXiv:2307.08270`, Definition 1). -/
def IsSemiUncrossable [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    (A ∩ B ∈ ℱ ∧ (A ∪ B ∈ ℱ ∨ A \ B ∈ ℱ ∨ B \ A ∈ ℱ)) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)

/-- Characterization of `IsSemiUncrossable`. -/
theorem isSemiUncrossable_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsSemiUncrossable ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        (A ∩ B ∈ ℱ ∧ (A ∪ B ∈ ℱ ∨ A \ B ∈ ℱ ∨ B \ A ∈ ℱ)) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) := Iff.rfl

/-- A set family `ℱ` is *pliable* if for all `A, B ∈ ℱ`, at least two of the four expressions
`A ∩ B`, `A ∪ B`, `A \ B`, `B \ A` belong to `ℱ` (`arXiv:2307.08270`, Section 1 and Section 3). -/
def IsPliable [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ,
    (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨
    (A ∩ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
    (A ∩ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨
    (A ∪ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
    (A ∪ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨
    (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)

/-- Characterization of `IsPliable`. -/
theorem isPliable_iff [DecidableEq V] {ℱ : Finset (Finset V)} :
    IsPliable ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A ∩ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
        (A ∩ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨ (A ∪ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
        (A ∪ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) := Iff.rfl

/-- Computable decidability of `IsMonotone`. -/
instance instDecidableIsMonotone [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsMonotone ℱ) :=
  decidable_of_iff (∀ S ∈ ℱ, ∀ S' ∈ S.powerset, S'.Nonempty → S' ∈ ℱ) (by
    simp only [IsMonotone, Finset.mem_powerset]
    exact ⟨fun h S hS S' hne hsub ↦ h S hS S' hsub hne,
      fun h S hS S' hsub hne ↦ h S hS S' hne hsub⟩)

/-- Computable decidability of `IsSymmetric`. -/
instance instDecidableIsSymmetric [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsSymmetric ℱ) :=
  inferInstanceAs (Decidable (∀ S ∈ ℱ, Sᶜ ∈ ℱ))

/-- Computable decidability of `IsDisjointnessCompliable`. -/
instance instDecidableIsDisjointnessCompliable [DecidableEq V]
    (ℱ : Finset (Finset V)) : Decidable (IsDisjointnessCompliable ℱ) :=
  decidable_of_iff (∀ S ∈ ℱ, ∀ S' ∈ S.powerset, S'.Nonempty → S' ∈ ℱ ∨ S \ S' ∈ ℱ) (by
    simp only [IsDisjointnessCompliable, Finset.mem_powerset]
    exact ⟨fun h S hS S' hne hsub ↦ h S hS S' hsub hne,
      fun h S hS S' hsub hne ↦ h S hS S' hne hsub⟩)

/-- Computable decidability of `IsProper`. -/
instance instDecidableIsProper [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsProper ℱ) :=
  inferInstanceAs (Decidable (IsSymmetric ℱ ∧ IsDisjointnessCompliable ℱ))

/-- Computable decidability of `IsUncrossable`. -/
instance instDecidableIsUncrossable [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsUncrossable ℱ) :=
  inferInstanceAs (Decidable
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)))

/-- Computable decidability of `IsSemiUncrossable`. -/
instance instDecidableIsSemiUncrossable [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsSemiUncrossable ℱ) :=
  inferInstanceAs (Decidable
    (∀ A ∈ ℱ, ∀ B ∈ ℱ,
      (A ∩ B ∈ ℱ ∧ (A ∪ B ∈ ℱ ∨ A \ B ∈ ℱ ∨ B \ A ∈ ℱ)) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)))

/-- Computable decidability of `IsPliable`. -/
instance instDecidableIsPliable [DecidableEq V] (ℱ : Finset (Finset V)) :
    Decidable (IsPliable ℱ) :=
  inferInstanceAs (Decidable
    (∀ A ∈ ℱ, ∀ B ∈ ℱ,
      (A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ) ∨ (A ∩ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
      (A ∩ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨ (A ∪ B ∈ ℱ ∧ A \ B ∈ ℱ) ∨
      (A ∪ B ∈ ℱ ∧ B \ A ∈ ℱ) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)))

/-- Every monotone family is disjointness compliable (`arXiv:2307.08270`, Section 1). -/
theorem IsMonotone.isDisjointnessCompliable [DecidableEq V] {ℱ : Finset (Finset V)}
    (h : IsMonotone ℱ) : IsDisjointnessCompliable ℱ :=
  fun S hS S' hne hsub ↦ Or.inl (h S hS S' hne hsub)

/-- Every monotone family is uncrossable (`arXiv:2307.08270`, Section 1). -/
theorem IsMonotone.isUncrossable [DecidableEq V] {ℱ : Finset (Finset V)}
    (h : IsMonotone ℱ) : IsUncrossable ℱ := by
  intro A hA B hB
  by_cases hAB : A ⊆ B
  · exact Or.inl ⟨by rwa [Finset.inter_eq_left.mpr hAB], by rwa [Finset.union_eq_right.mpr hAB]⟩
  · by_cases hBA : B ⊆ A
    · exact Or.inl ⟨by rwa [Finset.inter_eq_right.mpr hBA], by rwa [Finset.union_eq_left.mpr hBA]⟩
    · have h1 : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAB
      have h2 : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hBA
      exact Or.inr ⟨h A hA (A \ B) h1 Finset.sdiff_subset, h B hB (B \ A) h2 Finset.sdiff_subset⟩

/-- Every proper family is uncrossable (`arXiv:2307.08270`, Section 1). -/
theorem IsProper.isUncrossable [Fintype V] [DecidableEq V] {ℱ : Finset (Finset V)}
    (h : IsProper ℱ) : IsUncrossable ℱ := by
  rcases h with ⟨hsym, hdisj⟩
  intro A hA B hB
  by_cases hAB : A ⊆ B
  · exact Or.inl ⟨by rwa [Finset.inter_eq_left.mpr hAB], by rwa [Finset.union_eq_right.mpr hAB]⟩
  · by_cases hBA : B ⊆ A
    · exact Or.inl ⟨by rwa [Finset.inter_eq_right.mpr hBA], by rwa [Finset.union_eq_left.mpr hBA]⟩
    · by_cases hdis : Disjoint A B
      · exact Or.inr ⟨by rwa [Finset.sdiff_eq_self_of_disjoint hdis],
          by rwa [Finset.sdiff_eq_self_of_disjoint hdis.symm]⟩
      · have hne_inter : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdis
        have hne_AB : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAB
        have hne_BA : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hBA
        have h1 : A ∩ B ∈ ℱ ∨ A \ B ∈ ℱ := by
          simpa [Finset.sdiff_inter_self_left] using
            hdisj A hA (A ∩ B) hne_inter Finset.inter_subset_left
        have h2 : A ∩ B ∈ ℱ ∨ B \ A ∈ ℱ := by
          simpa [Finset.sdiff_inter_self_right] using
            hdisj B hB (A ∩ B) hne_inter Finset.inter_subset_right
        have h3 : B \ A ∈ ℱ ∨ A ∪ B ∈ ℱ := by
          have hsub : B \ A ⊆ Aᶜ := fun x hx ↦
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
          have := hdisj Aᶜ (hsym A hA) (B \ A) hne_BA hsub
          have heq : Aᶜ \ (B \ A) = (A ∪ B)ᶜ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]; tauto
          rw [heq] at this
          exact this.imp_right fun hc ↦ by simpa [compl_compl] using hsym _ hc
        have h4 : A \ B ∈ ℱ ∨ A ∪ B ∈ ℱ := by
          have hsub : A \ B ⊆ Bᶜ := fun x hx ↦
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
          have := hdisj Bᶜ (hsym B hB) (A \ B) hne_AB hsub
          have heq : Bᶜ \ (A \ B) = (A ∪ B)ᶜ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]; tauto
          rw [heq] at this
          exact this.imp_right fun hc ↦ by simpa [compl_compl] using hsym _ hc
        tauto

/-- Every uncrossable family is semi-uncrossable (`arXiv:2307.08270`, Section 1). -/
theorem IsUncrossable.isSemiUncrossable [DecidableEq V] {ℱ : Finset (Finset V)}
    (h : IsUncrossable ℱ) : IsSemiUncrossable ℱ := by
  intro A hA B hB
  rcases h A hA B hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Every semi-uncrossable family is pliable (`arXiv:2307.08270`, Section 1). -/
theorem IsSemiUncrossable.isPliable [DecidableEq V] {ℱ : Finset (Finset V)}
    (h : IsSemiUncrossable ℱ) : IsPliable ℱ := by
  intro A hA B hB
  rcases h A hA B hB with ⟨hinter, h1 | h2 | h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hinter, h1⟩
  · exact Or.inr (Or.inl ⟨hinter, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hinter, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))

/-- If `ℱ` is symmetric and satisfies `A ∩ B ∈ ℱ ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)` for all `A, B ∈ ℱ`,
then `ℱ` is uncrossable (`arXiv:2307.08270`, Section 1). -/
theorem isUncrossable_of_isSymmetric_of_inter_or_sdiff [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} (hsym : IsSymmetric ℱ)
    (h : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∩ B ∈ ℱ ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)) : IsUncrossable ℱ := by
  intro A hA B hB
  rcases h A hA B hB with hinter | hsdiff
  · rcases h Aᶜ (hsym A hA) Bᶜ (hsym B hB) with hinter' | ⟨hs1, hs2⟩
    · have hunion : A ∪ B ∈ ℱ := by
        have hcomp : (Aᶜ ∩ Bᶜ)ᶜ = A ∪ B := by
          ext x; simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union]; tauto
        exact hcomp ▸ hsym _ hinter'
      exact Or.inl ⟨hinter, hunion⟩
    · have hBA : B \ A = Aᶜ \ Bᶜ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
      have hAB : A \ B = Bᶜ \ Aᶜ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
      exact Or.inr ⟨hAB ▸ hs2, hBA ▸ hs1⟩
  · exact Or.inr hsdiff

/-- If `ℱ` is symmetric and semi-uncrossable, then `ℱ` is uncrossable (`arXiv:2307.08270`,
Section 1 and Observation (A)). -/
theorem isUncrossable_of_isSymmetric_of_isSemiUncrossable [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} (hsym : IsSymmetric ℱ) (hsemi : IsSemiUncrossable ℱ) :
    IsUncrossable ℱ :=
  isUncrossable_of_isSymmetric_of_inter_or_sdiff hsym fun A hA B hB ↦
    (hsemi A hA B hB).imp_left And.left

end SetFamilyClasses

end Papers.arxiv_2307_08270
