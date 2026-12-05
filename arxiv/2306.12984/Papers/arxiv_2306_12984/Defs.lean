module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Coatomic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Shared Definitions for Mutual and Dichotomic Independence Patterns

This module establishes the core probability-theoretic and partition-lattice definitions of
G. Marrelec and A. Giron, *Inferring the finest pattern of mutual independence from data*,
`arXiv:2306.12984v1` (DOI `10.1007/s00362-023-01455-8`, *Statistical Papers* 65, 1677–1702
(2024)), under standard Lean axioms.

Given an index type `N` and an indexed family of random variables `X : ∀ i : N, Ω → E i` on a
measurable space `(Ω, P)`:

1. **Subvariables (`subvariable`, Section 2.1)**: for any subset `a : Set N`, `subvariable X a` is
   the restricted tuple `fun ω (i : a) ↦ X i ω : Ω → (∀ i : a, E i)`, with finite-set variant
   `finSubvariable X s` for `s : Finset N`.
2. **Mutual independence patterns (`IsMutualIndep`, `mutualIndepSet`, `finestMutualIndep`,
   Sections 2.2–2.4)**: a partition `π : Setoid.Partitions N` corresponds to a pattern of mutual
   independence on `X` when the family of block subvariables `(subvariable X c.1)_{c : π.toSet}` is
   mutually independent under `P` (`ProbabilityTheory.iIndepFun`). The set of all valid patterns is
   `mutualIndepSet X P : Set (Setoid.Partitions N)` ($\Pi(X)$), and the finest pattern is
   `finestMutualIndep X P := sInf (mutualIndepSet X P)` ($\mu(X)$), together with finite-partition
   counterparts `IsFinMutualIndep`, `finMutualIndepSet`, and `finFinestMutualIndep` on
   `Finpartition (Finset.univ : Finset N)` bridged via `Finpartition.partitionsOrderIso`.
3. **Dichotomic independence patterns (`IsSubsetDichotomicIndep`, `bipartitionSet`,
   `dichotomicIndepSet`, Sections 3.1–3.2)**: independence between `subvariable X a` and its
   complement `subvariable X aᶜ` (`ProbabilityTheory.IndepFun`), the set `bipartitionSet N`
   ($\Omega_2(N)$) of coatoms (2-block partitions) of `Setoid.Partitions N`, and the set
   `dichotomicIndepSet X P` ($\Delta(X) = \Pi(X) \cap \Omega_2(N)$) together with finite
   counterparts `finDichotomicIndepSet` and `inferredFinestMutualIndep` ($\hat{\mu}(X)$).

## Main declarations

- `Papers.arxiv_2306_12984.subvariable`, `Papers.arxiv_2306_12984.finSubvariable`:
  subset and finset subvariables $X_a = (X_i)_{i \in a}$.
- `Papers.arxiv_2306_12984.IsMutualIndep`, `Papers.arxiv_2306_12984.mutualIndepSet`,
  `Papers.arxiv_2306_12984.finestMutualIndep`: mutual independence along a partition
  $\pi \in \Omega(N)$, the pattern set $\Pi(X)$, and the finest pattern $\mu(X) = \bigwedge \Pi(X)$.
- `Papers.arxiv_2306_12984.IsFinMutualIndep`, `Papers.arxiv_2306_12984.finMutualIndepSet`,
  `Papers.arxiv_2306_12984.finFinestMutualIndep`: finite-index `Finpartition` counterparts and
  order-isomorphic bridges to `Setoid.Partitions N`.
- `Papers.arxiv_2306_12984.IsSubsetDichotomicIndep`, `Papers.arxiv_2306_12984.bipartitionSet`,
  `Papers.arxiv_2306_12984.dichotomicIndepSet`, `Papers.arxiv_2306_12984.finDichotomicIndepSet`,
  `Papers.arxiv_2306_12984.inferredFinestMutualIndep`,
  `Papers.arxiv_2306_12984.finInferredFinestMutualIndep`: dichotomic independence
  $X_a \perp X_{a^c}$, $\Omega_2(N)$, $\Delta(X)$, and $\hat{\mu}(X) = \bigwedge_{\delta} \delta$.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Section 2.1 (`\label{ss:not}`, lines 94–99): `subvariable`, `finSubvariable`,
    `univSubvariableMeasurableEquiv`, `subvariable_empty_eq_const`.
  - Section 2.2 (`\label{ss:mip}`, lines 100–107): `IsMutualIndep`,
    `IsFinMutualIndep`, `isFinMutualIndep_iff_map_eq_pi`.
  - Section 2.3 (Definition 1, lines 118–120 & Definition 2, lines 253–255): `mutualIndepSet`,
    `finestMutualIndep`, `finMutualIndepSet`, `finFinestMutualIndep`.
  - Section 3.1 (`\label{ss:dpi:def}`, Definition 3, lines 291–300):
    `IsSubsetDichotomicIndep`, `bipartitionSet`, `dichotomicIndepSet`, `finDichotomicIndepSet`.
  - Section 3.3 (`\label{ss:dpi:inf}`, lines 333–336): `inferredFinestMutualIndep`,
    `finInferredFinestMutualIndep`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

namespace Papers.arxiv_2306_12984

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Subvariables and Measurability -/

section Subvariables

variable {Ω N : Type*} {E : N → Type*}

/-- For a collection of random variables `X : ∀ i : N, Ω → E i` and a subset `a : Set N`,
`subvariable X a` is the restricted random variable $X_a = (X_i)_{i \in a}$ taking values in
`∀ i : a, E i`. -/
def subvariable (X : ∀ i : N, Ω → E i) (a : Set N) (ω : Ω) (i : a) : E i :=
  X i.1 ω

/-- Unapplied definitional unfolding of `subvariable`. -/
theorem subvariable_def (X : ∀ i : N, Ω → E i) (a : Set N) :
    subvariable X a = fun ω (i : a) ↦ X i.1 ω := by
  rfl

@[simp, grind =]
theorem subvariable_apply (X : ∀ i : N, Ω → E i) (a : Set N) (ω : Ω) (i : a) :
    subvariable X a ω i = X i.1 ω := by
  rfl

/-- Finite-set subvariable $X_s = (X_i)_{i \in s}$ for `s : Finset N`, taking values in
`∀ i : s, E i` (definitionally `subvariable X (s : Set N)`). -/
def finSubvariable (X : ∀ i : N, Ω → E i) (s : Finset N) (ω : Ω) (i : s) : E i :=
  X i.1 ω

/-- Unapplied definitional unfolding of `finSubvariable`. -/
theorem finSubvariable_def (X : ∀ i : N, Ω → E i) (s : Finset N) :
    finSubvariable X s = subvariable X (s : Set N) := by
  rfl

@[simp, grind =]
theorem finSubvariable_apply (X : ∀ i : N, Ω → E i) (s : Finset N) (ω : Ω) (i : s) :
    finSubvariable X s ω i = X i.1 ω := by
  rfl

/-- The empty subvariable $X_\emptyset$ is constant (since `∀ i : (∅ : Set N), E i` is
`Subsingleton`). -/
theorem subvariable_empty_eq_const (X : ∀ i : N, Ω → E i) :
    ∀ ω₁ ω₂ : Ω, subvariable X (∅ : Set N) ω₁ = subvariable X (∅ : Set N) ω₂ := by
  intro ω₁ ω₂
  funext ⟨i, hi⟩
  exact False.elim (Set.notMem_empty i hi)

/-- Measurable equivalence identifying the full subvariable space `∀ i : (Set.univ : Set N), E i`
with `∀ i : N, E i`. -/
def univSubvariableMeasurableEquiv [∀ i, MeasurableSpace (E i)] :
    (∀ i : (Set.univ : Set N), E i) ≃ᵐ (∀ i : N, E i) where
  toFun f i := f ⟨i, Set.mem_univ i⟩
  invFun g i := g i.1
  left_inv _ := funext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun _ ↦ rfl
  measurable_toFun := Measurable.of_eval fun i : N ↦
    measurable_pi_apply (⟨i, Set.mem_univ i⟩ : (Set.univ : Set N))
  measurable_invFun := Measurable.of_eval fun i : (Set.univ : Set N) ↦
    measurable_pi_apply i.1

@[simp, grind =]
theorem univSubvariableMeasurableEquiv_apply [∀ i, MeasurableSpace (E i)]
    (f : ∀ i : (Set.univ : Set N), E i) (i : N) :
    univSubvariableMeasurableEquiv f i = f ⟨i, Set.mem_univ i⟩ := by
  rfl

@[simp, grind =]
theorem univSubvariableMeasurableEquiv_comp_subvariable [∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) (ω : Ω) :
    univSubvariableMeasurableEquiv (subvariable X Set.univ ω) = fun i ↦ X i ω := by
  ext i
  simp

/-- If each coordinate `X i` is measurable, then `subvariable X a` is measurable on `Ω`. -/
theorem measurable_subvariable [MeasurableSpace Ω] [∀ i, MeasurableSpace (E i)]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (a : Set N) :
    Measurable (subvariable X a) :=
  Measurable.of_eval fun i : a ↦ hX i.1

/-- If each coordinate `X i` is measurable, then `finSubvariable X s` is measurable on `Ω`. -/
theorem measurable_finSubvariable [MeasurableSpace Ω] [∀ i, MeasurableSpace (E i)]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (s : Finset N) :
    Measurable (finSubvariable X s) :=
  Measurable.of_eval fun i : s ↦ hX i.1

/-- The pullback measurable space generated by `subvariable X a` is the supremum of the
coordinate pullback $\sigma$-algebras `(‹MeasurableSpace (E i)›).comap (X i)` over `i ∈ a`. -/
theorem comap_subvariable_eq_biSup [mE : ∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) (a : Set N) :
    MeasurableSpace.comap (subvariable X a) inferInstance =
      ⨆ i ∈ a, (mE i).comap (X i) := by
  change MeasurableSpace.comap (subvariable X a)
      (⨆ j : a, (mE j.1).comap (fun f : ∀ k : a, E k ↦ f j)) = _
  rw [MeasurableSpace.comap_iSup, iSup_subtype]
  refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- The pullback measurable space generated by `finSubvariable X s` is the supremum of the
coordinate pullback $\sigma$-algebras over `i ∈ s`. -/
theorem comap_finSubvariable_eq_biSup [mE : ∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) (s : Finset N) :
    MeasurableSpace.comap (finSubvariable X s) inferInstance =
      ⨆ i ∈ s, (mE i).comap (X i) := by
  rw [finSubvariable_def]
  simpa only [Finset.mem_coe] using comap_subvariable_eq_biSup X (s : Set N)

end Subvariables

/-! ### 2. Mutual Independence Patterns and Finest Pattern -/

section MutualIndependence

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- A partition `π : Setoid.Partitions N` represents a pattern of mutual independence on `X` under
`P` when the family of block subvariables `(subvariable X c.1)_{c : π.toSet}` is mutually
independent (`ProbabilityTheory.iIndepFun`) under `P`. -/
def IsMutualIndep (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Setoid.Partitions N) : Prop :=
  iIndepFun (fun c : π.toSet ↦ subvariable X c.1) P

/-- Definitional unfolding of `IsMutualIndep`. -/
theorem isMutualIndep_def (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Setoid.Partitions N) :
    IsMutualIndep X P π = iIndepFun (fun c : π.toSet ↦ subvariable X c.1) P := by
  rfl

@[simp, grind =]
theorem isMutualIndep_iff (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Setoid.Partitions N) :
    IsMutualIndep X P π ↔ iIndepFun (fun c : π.toSet ↦ subvariable X c.1) P :=
  Iff.rfl

/-- The subset $\Pi(X) \subseteq \Omega(N)$ of all partitions corresponding to patterns of mutual
independence that hold on `X` under `P` (Definition 1). -/
def mutualIndepSet (X : ∀ i : N, Ω → E i) (P : Measure Ω) : Set (Setoid.Partitions N) :=
  {π : Setoid.Partitions N | IsMutualIndep X P π}

/-- Definitional unfolding of `mutualIndepSet`. -/
theorem mutualIndepSet_def (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    mutualIndepSet X P = {π : Setoid.Partitions N | IsMutualIndep X P π} := by
  rfl

@[simp, grind =]
theorem mem_mutualIndepSet_iff (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Setoid.Partitions N) :
    π ∈ mutualIndepSet X P ↔ IsMutualIndep X P π :=
  Iff.rfl

/-- The partition $\mu(X) = \bigwedge_{\pi \in \Pi(X)} \pi$ associated with the finest pattern of
mutual independence for `X` under `P` (Definition 2 and Equation `\ref{eq:def:mu}`). -/
noncomputable def finestMutualIndep (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    Setoid.Partitions N :=
  sInf (mutualIndepSet X P)

/-- Definitional unfolding of `finestMutualIndep` as `sInf (mutualIndepSet X P)`. -/
theorem finestMutualIndep_def (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    finestMutualIndep X P = sInf (mutualIndepSet X P) := by
  rfl

/-- Finite-partition mutual independence predicate: `π : Finpartition (Finset.univ : Finset N)`
holds on `X` under `P` when the block subvariables `(finSubvariable X B.1)_{B : π.parts}` are
mutually independent under `P`. -/
def IsFinMutualIndep [Fintype N] [DecidableEq N] (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    (π : Finpartition (Finset.univ : Finset N)) : Prop :=
  iIndepFun (fun B : π.parts ↦ finSubvariable X B.1) P

/-- Definitional unfolding of `IsFinMutualIndep`. -/
theorem isFinMutualIndep_def [Fintype N] [DecidableEq N] (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    (π : Finpartition (Finset.univ : Finset N)) :
    IsFinMutualIndep X P π = iIndepFun (fun B : π.parts ↦ finSubvariable X B.1) P := by
  rfl

@[simp, grind =]
theorem isFinMutualIndep_iff [Fintype N] [DecidableEq N] (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    (π : Finpartition (Finset.univ : Finset N)) :
    IsFinMutualIndep X P π ↔ iIndepFun (fun B : π.parts ↦ finSubvariable X B.1) P :=
  Iff.rfl

private lemma toSet_partitionsOrderIso [Fintype N] [DecidableEq N]
    (π : Finpartition (Finset.univ : Finset N)) :
    (Finpartition.partitionsOrderIso π).toSet = π.univSetoid.classes := by
  rw [Finpartition.partitionsOrderIso_apply]
  rfl

private lemma coe_mem_partitionsOrderIso_toSet [Fintype N] [DecidableEq N]
    (π : Finpartition (Finset.univ : Finset N)) (B : π.parts) :
    (B.1 : Set N) ∈ (Finpartition.partitionsOrderIso π).toSet := by
  obtain ⟨z, hz⟩ := π.nonempty_of_mem_parts B.2
  rw [toSet_partitionsOrderIso]
  refine ⟨z, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finpartition.univSetoid_rel_iff]
  constructor
  · intro hx
    exact (π.part_eq_of_mem B.2 hx).trans (π.part_eq_of_mem B.2 hz).symm
  · intro hx
    rw [← π.part_eq_of_mem B.2 hz, ← hx]
    exact π.mem_part (Finset.mem_univ x)

private lemma filter_mem_parts_of_mem_partitionsOrderIso_toSet [Fintype N] [DecidableEq N]
    (π : Finpartition (Finset.univ : Finset N)) (c : (Finpartition.partitionsOrderIso π).toSet) :
    (@Finset.filter N (fun x ↦ x ∈ c.1) (Classical.decPred _) Finset.univ) ∈ π.parts := by
  have hc : c.1 ∈ π.univSetoid.classes := (toSet_partitionsOrderIso π) ▸ c.2
  obtain ⟨y, hy⟩ := hc
  have h_eq : (@Finset.filter N (fun x ↦ x ∈ c.1) (Classical.decPred _) Finset.univ) =
      π.part y := by
    ext x
    rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ x]
    simp only [Finset.mem_univ, true_and, hy, Set.mem_ofPred_eq, Finpartition.univSetoid_rel_iff]
    constructor
    · intro hxy
      rw [← hxy]
      exact π.mem_part (Finset.mem_univ x)
    · intro hx
      exact π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ y)) hx
  rw [h_eq]
  exact π.part_mem.mpr (Finset.mem_univ y)

/-- Equivalence between the blocks `π.parts` of `π : Finpartition (Finset.univ : Finset N)` and the
equivalence classes `(Finpartition.partitionsOrderIso π).toSet` of its corresponding setoid
partition. -/
noncomputable def finpartitionPartsEquivToSet [Fintype N] [DecidableEq N]
    (π : Finpartition (Finset.univ : Finset N)) :
    π.parts ≃ (Finpartition.partitionsOrderIso π).toSet where
  toFun B := ⟨(B.1 : Set N), coe_mem_partitionsOrderIso_toSet π B⟩
  invFun c := ⟨@Finset.filter N (fun x ↦ x ∈ c.1) (Classical.decPred _) Finset.univ,
    filter_mem_parts_of_mem_partitionsOrderIso_toSet π c⟩
  left_inv B := Subtype.ext <| by
    ext x
    rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ x]
    simp
  right_inv c := Subtype.ext <| by
    ext x
    simp only [Finset.mem_coe]
    rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ x]
    simp

/-- `IsFinMutualIndep X P π` agrees with `IsMutualIndep X P (Finpartition.partitionsOrderIso π)`
under `Finpartition.partitionsOrderIso`. -/
theorem isFinMutualIndep_iff_isMutualIndep [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Finpartition (Finset.univ : Finset N)) :
    IsFinMutualIndep X P π ↔ IsMutualIndep X P (Finpartition.partitionsOrderIso π) := by
  rw [isFinMutualIndep_iff, isMutualIndep_iff]
  let e := finpartitionPartsEquivToSet π
  rw [← iIndepFun_precomp_of_bijective e.bijective]
  simp only [iIndepFun_iff_iIndep]
  refine Eq.to_iff (congrArg (fun m ↦ iIndep m P) (funext fun B ↦ ?_))
  rw [comap_finSubvariable_eq_biSup, comap_subvariable_eq_biSup]
  have hcoe : (e B).1 = (B.1 : Set N) := rfl
  rw [hcoe]
  simp only [Finset.mem_coe]

/-- Product-measure characterization of mutual independence along a finite partition
(Equation `\ref{eq:def:mi:gen}`): for measurable coordinates `X i` under a probability measure `P`,
`IsFinMutualIndep X P π` holds iff the joint law of `(finSubvariable X B.1)_{B ∈ π.parts}` equals
the product of the block marginal laws. -/
theorem isFinMutualIndep_iff_map_eq_pi [Fintype N] [DecidableEq N] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i))
    (π : Finpartition (Finset.univ : Finset N)) :
    IsFinMutualIndep X P π ↔
      P.map (fun ω (B : π.parts) ↦ finSubvariable X B.1 ω) =
        Measure.pi (fun B : π.parts ↦ P.map (finSubvariable X B.1)) :=
  iIndepFun_iff_map_fun_eq_pi_map fun (B : π.parts) ↦
    (measurable_finSubvariable hX B.1).aemeasurable

/-- The finset of all finite partitions of `Finset.univ : Finset N` corresponding to patterns of
mutual independence on `X` under `P`. -/
noncomputable def finMutualIndepSet [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) : Finset (Finpartition (Finset.univ : Finset N)) :=
  @Finset.filter (Finpartition (Finset.univ : Finset N)) (IsFinMutualIndep X P)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `finMutualIndepSet`. -/
theorem finMutualIndepSet_def [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    finMutualIndepSet X P =
      @Finset.filter (Finpartition (Finset.univ : Finset N)) (IsFinMutualIndep X P)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_finMutualIndepSet_iff [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) (π : Finpartition (Finset.univ : Finset N)) :
    π ∈ finMutualIndepSet X P ↔ IsFinMutualIndep X P π := by
  rw [finMutualIndepSet_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ π).trans
    (and_iff_right (Finset.mem_univ π))

/-- Finite-index finest mutual independence partition
`(finMutualIndepSet X P).inf id : Finpartition (Finset.univ : Finset N)`. -/
noncomputable def finFinestMutualIndep [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) : Finpartition (Finset.univ : Finset N) :=
  (finMutualIndepSet X P).inf id

/-- Definitional unfolding of `finFinestMutualIndep`. -/
theorem finFinestMutualIndep_def [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    finFinestMutualIndep X P = (finMutualIndepSet X P).inf id := by
  rfl

/-- `Finpartition.partitionsOrderIso` maps `finFinestMutualIndep X P` to `finestMutualIndep X P`. -/
theorem partitionsOrderIso_finFinestMutualIndep [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    Finpartition.partitionsOrderIso (finFinestMutualIndep X P) = finestMutualIndep X P := by
  rw [finFinestMutualIndep_def, finestMutualIndep_def]
  apply le_antisymm
  · refine le_sInf fun q hq ↦ ?_
    let π := (Finpartition.partitionsOrderIso (α := N)).symm q
    have hπ : π ∈ finMutualIndepSet X P := by
      rw [mem_finMutualIndepSet_iff, isFinMutualIndep_iff_isMutualIndep,
        OrderIso.apply_symm_apply]
      exact hq
    calc Finpartition.partitionsOrderIso ((finMutualIndepSet X P).inf id)
        ≤ Finpartition.partitionsOrderIso π :=
          Finpartition.partitionsOrderIso.monotone (Finset.inf_le hπ)
      _ = q := (Finpartition.partitionsOrderIso (α := N)).apply_symm_apply q
  · rw [← (Finpartition.partitionsOrderIso (α := N)).symm_apply_le]
    refine Finset.le_inf fun π hπ ↦ ?_
    rw [(Finpartition.partitionsOrderIso (α := N)).symm_apply_le]
    refine sInf_le ?_
    rw [mem_mutualIndepSet_iff, ← isFinMutualIndep_iff_isMutualIndep]
    exact (mem_finMutualIndepSet_iff X P π).mp hπ

end MutualIndependence

/-! ### 3. Dichotomic Independence and Inferred Finest Pattern -/

section DichotomicIndependence

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- Subset-form dichotomic independence (Definition 3, Equation `\ref{eq:dicho}`): `X_a` is
independent of the complementary subvariable `X_{N \setminus a}` under `P`. -/
def IsSubsetDichotomicIndep (X : ∀ i : N, Ω → E i) (P : Measure Ω) (a : Set N) : Prop :=
  IndepFun (subvariable X a) (subvariable X aᶜ) P

/-- Definitional unfolding of `IsSubsetDichotomicIndep`. -/
theorem isSubsetDichotomicIndep_def (X : ∀ i : N, Ω → E i) (P : Measure Ω) (a : Set N) :
    IsSubsetDichotomicIndep X P a = IndepFun (subvariable X a) (subvariable X aᶜ) P := by
  rfl

@[simp, grind =]
theorem isSubsetDichotomicIndep_iff (X : ∀ i : N, Ω → E i) (P : Measure Ω) (a : Set N) :
    IsSubsetDichotomicIndep X P a ↔ IndepFun (subvariable X a) (subvariable X aᶜ) P := by
  rw [isSubsetDichotomicIndep_def]

/-- Symmetry of subset dichotomic independence under complementation $a \mapsto N \setminus a$. -/
theorem IsSubsetDichotomicIndep.compl {X : ∀ i : N, Ω → E i} {P : Measure Ω} {a : Set N}
    (h : IsSubsetDichotomicIndep X P a) : IsSubsetDichotomicIndep X P aᶜ := by
  rw [isSubsetDichotomicIndep_iff, compl_compl]
  exact (isSubsetDichotomicIndep_iff X P a).mp h |>.symm

/-- Product-law characterization of dichotomic independence (Equation `\ref{eq:dicho}`): for
measurable coordinates `X i` under a finite measure `P`, `IsSubsetDichotomicIndep X P a` holds iff
the joint law of `(X_a, X_{a^c})` factors as the product of the marginals of `X_a` and `X_{a^c}`. -/
theorem isSubsetDichotomicIndep_iff_map_prod_eq {P : Measure Ω} [IsFiniteMeasure P]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (a : Set N) :
    IsSubsetDichotomicIndep X P a ↔
      P.map (fun ω ↦ (subvariable X a ω, subvariable X aᶜ ω)) =
        (P.map (subvariable X a)).prod (P.map (subvariable X aᶜ)) := by
  rw [isSubsetDichotomicIndep_iff]
  exact indepFun_iff_map_prod_eq_prod_map_map (measurable_subvariable hX a).aemeasurable
    (measurable_subvariable hX aᶜ).aemeasurable

/-- The set $\Omega_2(N)$ of all bipartitions (2-block partitions / coatoms) of `N`
(Section 3.1, line 299). -/
def bipartitionSet (N : Type*) : Set (Setoid.Partitions N) :=
  {δ : Setoid.Partitions N | IsCoatom δ}

/-- Definitional unfolding of `bipartitionSet`. -/
theorem bipartitionSet_def (N : Type*) :
    bipartitionSet N = {δ : Setoid.Partitions N | IsCoatom δ} := by
  rfl

@[simp, grind =]
theorem mem_bipartitionSet_iff {δ : Setoid.Partitions N} :
    δ ∈ bipartitionSet N ↔ IsCoatom δ := by
  rw [bipartitionSet_def, Set.mem_ofPred_eq]

/-- The set $\Delta(X)$ of all patterns of dichotomic independence holding on `X` under `P`,
represented as 2-block partitions in `Setoid.Partitions N`. -/
def dichotomicIndepSet (X : ∀ i : N, Ω → E i) (P : Measure Ω) : Set (Setoid.Partitions N) :=
  {δ : Setoid.Partitions N | IsCoatom δ ∧ IsMutualIndep X P δ}

/-- Definitional unfolding of `dichotomicIndepSet`. -/
theorem dichotomicIndepSet_def (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    dichotomicIndepSet X P = {δ : Setoid.Partitions N | IsCoatom δ ∧ IsMutualIndep X P δ} := by
  rfl

@[simp, grind =]
theorem mem_dichotomicIndepSet_iff (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    (δ : Setoid.Partitions N) :
    δ ∈ dichotomicIndepSet X P ↔ IsCoatom δ ∧ IsMutualIndep X P δ := by
  rw [dichotomicIndepSet_def, Set.mem_ofPred_eq]

/-- Finite-index set $\Delta(X)$ of all 2-block `Finpartition`s of `Finset.univ : Finset N` that
hold as patterns of mutual (hence dichotomic) independence on `X` under `P`. -/
noncomputable def finDichotomicIndepSet [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) : Finset (Finpartition (Finset.univ : Finset N)) :=
  @Finset.filter (Finpartition (Finset.univ : Finset N)) (IsFinMutualIndep X P)
    (Classical.decPred _) (Finpartition.twoBlockPartitions Finset.univ)

/-- Definitional unfolding of `finDichotomicIndepSet`. -/
theorem finDichotomicIndepSet_def [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    finDichotomicIndepSet X P =
      @Finset.filter (Finpartition (Finset.univ : Finset N)) (IsFinMutualIndep X P)
        (Classical.decPred _) (Finpartition.twoBlockPartitions Finset.univ) := by
  rfl

@[simp, grind =]
theorem mem_finDichotomicIndepSet_iff [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) (δ : Finpartition (Finset.univ : Finset N)) :
    δ ∈ finDichotomicIndepSet X P ↔
      δ ∈ Finpartition.twoBlockPartitions Finset.univ ∧ IsFinMutualIndep X P δ := by
  rw [finDichotomicIndepSet_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _)
    (Finpartition.twoBlockPartitions Finset.univ) δ

/-- `Finpartition.partitionsOrderIso` maps `finDichotomicIndepSet X P` bijectively onto
`dichotomicIndepSet X P`. -/
theorem mem_finDichotomicIndepSet_iff_partitionsOrderIso [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) (δ : Finpartition (Finset.univ : Finset N)) :
    δ ∈ finDichotomicIndepSet X P ↔
      Finpartition.partitionsOrderIso δ ∈ dichotomicIndepSet X P := by
  rw [mem_finDichotomicIndepSet_iff, mem_dichotomicIndepSet_iff,
    ← Finpartition.isCoatom_iff_mem_twoBlockPartitions,
    ← Finpartition.partitionsOrderIso.isCoatom_iff, isFinMutualIndep_iff_isMutualIndep]

/-- The plug-in estimator $\hat{\mu}(X) = \bigwedge_{\delta \in \hat{\Delta}} \delta$ reconstructing
a partition of `N` from any candidate set $\hat{\Delta} \subseteq \Omega(N)$ of non-rejected
bipartitions (Equation (6), line 335). -/
noncomputable def inferredFinestMutualIndep (Δhat : Set (Setoid.Partitions N)) :
    Setoid.Partitions N :=
  sInf Δhat

/-- Definitional unfolding of `inferredFinestMutualIndep`. -/
theorem inferredFinestMutualIndep_def (Δhat : Set (Setoid.Partitions N)) :
    inferredFinestMutualIndep Δhat = sInf Δhat := by
  rfl

/-- Finite-index plug-in estimator $\hat{\mu}(X) = \bigwedge_{\delta \in \hat{\Delta}} \delta$ on
`Finpartition (Finset.univ : Finset N)` (Equation (6), line 335). -/
def finInferredFinestMutualIndep [Fintype N] [DecidableEq N]
    (Δhat : Finset (Finpartition (Finset.univ : Finset N))) :
    Finpartition (Finset.univ : Finset N) :=
  Δhat.inf id

/-- Definitional unfolding of `finInferredFinestMutualIndep`. -/
theorem finInferredFinestMutualIndep_def [Fintype N] [DecidableEq N]
    (Δhat : Finset (Finpartition (Finset.univ : Finset N))) :
    finInferredFinestMutualIndep Δhat = Δhat.inf id := by
  rfl

/-- `Finpartition.partitionsOrderIso` intertwines `finInferredFinestMutualIndep` with
`inferredFinestMutualIndep`. -/
theorem partitionsOrderIso_finInferredFinestMutualIndep [Fintype N] [DecidableEq N]
    (Δhat : Finset (Finpartition (Finset.univ : Finset N))) :
    Finpartition.partitionsOrderIso (finInferredFinestMutualIndep Δhat) =
      inferredFinestMutualIndep
        (Finpartition.partitionsOrderIso '' (Δhat : Set (Finpartition Finset.univ))) := by
  rw [finInferredFinestMutualIndep_def, inferredFinestMutualIndep_def, sInf_image]
  apply le_antisymm
  · refine le_iInf₂ fun δ hδ ↦ Finpartition.partitionsOrderIso.monotone (Finset.inf_le hδ)
  · rw [← (Finpartition.partitionsOrderIso (α := N)).symm_apply_le]
    refine Finset.le_inf fun δ hδ ↦ ?_
    rw [(Finpartition.partitionsOrderIso (α := N)).symm_apply_le]
    exact iInf₂_le δ hδ

end DichotomicIndependence

end Papers.arxiv_2306_12984
