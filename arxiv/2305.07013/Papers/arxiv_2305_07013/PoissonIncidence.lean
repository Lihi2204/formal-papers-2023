module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Combinatorial Generator Indices and Binary Incidence Matrices

This module formalizes the ordered index tuple families $\mathbb{A}_j^d$, incidence subsets
$\mathbb{B}_{jl}^d$, truncated generator index types `GenIdx d d'` and `HigherGenIdx d d'`, binary
incidence matrices $A = [A_1 \dots A_{d'}]$ and $A' = [A_2 \dots A_{d'}]$, column-sum identities,
and the generator fiber bijection $\mathcal{S}_{\mathbf{k}} \simeq C(\mathbf{k})$ from Section
II-A and Appendix B of Chaitanya Goswami, Amanda Merkley, and Pulkit Grover, *Computing
Unique Information for Poisson and Multinomial Systems* (`arXiv:2305.07013v1`). The multivariate
Poisson probability measure and closed-form PMF are formalized in
`Papers.arxiv_2305_07013.MultivariatePoisson`.

## Main declarations

* `Papers.arxiv_2305_07013.orderedTuples`, `Papers.arxiv_2305_07013.OrderedTuple`,
  `Papers.arxiv_2305_07013.StrictMonoTuple`,
  `Papers.arxiv_2305_07013.orderedTupleEquivStrictMono`:
  the index family $\mathbb{A}_j^d$ of $j$-element subsets of $[d]$ and its canonical equivalence
  with strictly increasing tuples $\mathrm{Fin}\ j \hookrightarrow_o \mathrm{Fin}\ d$.
* `Papers.arxiv_2305_07013.incidentTuples`: the subfamily $\mathbb{B}_{jl}^d \subseteq
  \mathbb{A}_j^d$ of $j$-tuples containing coordinate $l$.
* `Papers.arxiv_2305_07013.genFinset`, `Papers.arxiv_2305_07013.GenIdx`,
  `Papers.arxiv_2305_07013.higherGenFinset`, `Papers.arxiv_2305_07013.HigherGenIdx`:
  all generator index subsets $\alpha \subseteq [d]$ with $1 \le |\alpha| \le d'$ and the
  higher-order interaction subsets with $2 \le |\alpha| \le d'$.
* `Papers.arxiv_2305_07013.incidenceMatrix`, `Papers.arxiv_2305_07013.higherIncidenceMatrix`,
  `Papers.arxiv_2305_07013.applyIncidenceMatrix`,
  `Papers.arxiv_2305_07013.applyHigherIncidence`:
  the binary incidence matrix $A = [A_1 \dots A_{d'}]$ and higher-order submatrix
  $A' = [A_2 \dots A_{d'}]$, together with their linear actions
  $\mathbf{k}^g \mapsto A \mathbf{k}^g$ and $\mathbf{k}' \mapsto A' \mathbf{k}'$.
* `Papers.arxiv_2305_07013.singletonGenIdx`, `Papers.arxiv_2305_07013.coeHigherGenIdx`,
  `Papers.arxiv_2305_07013.genIdxEquivSum`,
  `Papers.arxiv_2305_07013.sum_applyIncidenceMatrix`:
  the main-effect / higher-order decomposition and the column-sum identity
  $\mathbf{1}^T A \mathbf{y}^g = \sum_{j=1}^{d'} \sum_{\alpha \in \mathbb{A}_j^d} j y_\alpha^g$.
* `Papers.arxiv_2305_07013.generatorFiberFinset`,
  `Papers.arxiv_2305_07013.higherConstraintFinset`,
  `Papers.arxiv_2305_07013.reconstructGenCount`,
  `Papers.arxiv_2305_07013.higherConstraintEquivGeneratorFiber`:
  the finite fiber $\mathcal{S}_{\mathbf{k}} = \{\mathbf{k}^g \mid A \mathbf{k}^g = \mathbf{k}\}$,
  the higher-order constraint set
  $C(\mathbf{k}) = \{\mathbf{k}' \mid A' \mathbf{k}' \le \mathbf{k}\}$,
  and the reconstruction bijection $\mathbf{k}_1^g = \mathbf{k} - A' \mathbf{k}'$.

## Source correspondence

* Section II-A:
  - Ordered tuple sets $\mathbb{A}_j^d$ (line 271) -> `orderedTuples`, `OrderedTuple`,
    `StrictMonoTuple`, `orderedTupleEquivStrictMono`.
  - General component decomposition and incidence sets $\mathbb{B}_{jl}^d$ (`\label{eq:K_l}`,
    lines 298–300) -> `incidentTuples`, `applyIncidenceMatrix_eq_sum_incidentTuples`.
  - Binary incidence matrix $A = [A_1 \dots A_{d'}]$ (`\label{eq:poisson:dependent_defn}`, line 316)
    -> `incidenceMatrix`, `applyIncidenceMatrix`.
* Appendix A-B:
  - Column-sum identity $\mathbf{1}^T A \mathbf{y}^g = \sum_\alpha |\alpha| y_\alpha^g$
    (`\label{eq:p(yg|X):3}`, lines 948–963) -> `sum_incidenceMatrix_col`,
    `sum_applyIncidenceMatrix`.
* Appendix B:
  - Main-effect elimination $\mathbf{k}_1^g = \mathbf{k} - A' \mathbf{k}'$ ->
    `applyIncidenceMatrix_eq_singleton_add_higher`, `reconstructGenCount`,
    `higherConstraintEquivGeneratorFiber`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2305_07013

/-! ### 1. Ordered index tuples $\mathbb{A}_j^d$ and incidence sets $\mathbb{B}_{jl}^d$ -/

/-- The finite family $\mathbb{A}_j^d$ of $j$-element coordinate subsets of $\mathrm{Fin}\ d$,
representing strictly increasing index tuples $(i_1, \dots, i_j)$ in $[d]^j$. -/
def orderedTuples (d j : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powersetCard j

theorem orderedTuples_def (d j : ℕ) :
    orderedTuples d j = (Finset.univ : Finset (Fin d)).powersetCard j := by
  rfl

@[simp, grind =]
theorem mem_orderedTuples_iff (d j : ℕ) (s : Finset (Fin d)) :
    s ∈ orderedTuples d j ↔ s.card = j := by
  simp [orderedTuples]

/-- The cardinality of $\mathbb{A}_j^d$ is $\binom{d}{j}$. -/
@[simp]
theorem card_orderedTuples (d j : ℕ) :
    (orderedTuples d j).card = d.choose j := by
  simp [orderedTuples]

/-- The subtype of $j$-element subsets of $\mathrm{Fin}\ d$, representing $\mathbb{A}_j^d$ as a
type. -/
@[expose] def OrderedTuple (d j : ℕ) : Type :=
  {s : Finset (Fin d) // s ∈ orderedTuples d j}

/-- Finite type instance on `OrderedTuple d j`. -/
instance instFintypeOrderedTuple (d j : ℕ) : Fintype (OrderedTuple d j) :=
  inferInstanceAs (Fintype {s : Finset (Fin d) // s ∈ orderedTuples d j})

/-- Decidable equality instance on `OrderedTuple d j`. -/
instance instDecidableEqOrderedTuple (d j : ℕ) : DecidableEq (OrderedTuple d j) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin d) // s ∈ orderedTuples d j})

@[ext]
theorem OrderedTuple.ext {d j : ℕ} {α β : OrderedTuple d j} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

@[simp]
theorem OrderedTuple.card_coe {d j : ℕ} (α : OrderedTuple d j) : α.1.card = j :=
  (mem_orderedTuples_iff d j α.1).mp α.2

@[simp]
theorem card_orderedTuple (d j : ℕ) :
    Fintype.card (OrderedTuple d j) = d.choose j := by
  change Fintype.card {s : Finset (Fin d) // s ∈ orderedTuples d j} = d.choose j
  rw [Fintype.card_coe, card_orderedTuples]

/-- The type of strictly increasing $j$-tuples in $\mathrm{Fin}\ d$, formalized as order embeddings
$\mathrm{Fin}\ j \hookrightarrow_o \mathrm{Fin}\ d$. -/
@[expose] def StrictMonoTuple (d j : ℕ) : Type :=
  Fin j ↪o Fin d

/-- The canonical bijection between $j$-element subsets of $\mathrm{Fin}\ d$ (`OrderedTuple d j`)
and strictly increasing tuples $\mathrm{Fin}\ j \hookrightarrow_o \mathrm{Fin}\ d$
(`StrictMonoTuple d j`), sorting each $j$-element subset in increasing order via
`Finset.orderEmbOfFin`. -/
def orderedTupleEquivStrictMono (d j : ℕ) : OrderedTuple d j ≃ StrictMonoTuple d j where
  toFun s := s.1.orderEmbOfFin ((mem_orderedTuples_iff d j s.1).mp s.2)
  invFun f :=
    ⟨(Finset.univ : Finset (Fin j)).map f.toEmbedding, by
      rw [mem_orderedTuples_iff, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  left_inv s := by
    ext x
    simp
  right_inv (f : Fin j ↪o Fin d) := by
    change ((Finset.univ : Finset (Fin j)).map f.toEmbedding).orderEmbOfFin _ = f
    rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
    rw [Finset.range_orderEmbOfFin, Finset.coe_map, Finset.coe_univ, Set.image_univ]
    rfl

@[simp]
theorem orderedTupleEquivStrictMono_apply (d j : ℕ) (s : OrderedTuple d j) :
    orderedTupleEquivStrictMono d j s =
      s.1.orderEmbOfFin ((mem_orderedTuples_iff d j s.1).mp s.2) := by
  rfl

@[simp]
theorem orderedTupleEquivStrictMono_symm_apply_coe (d j : ℕ) (f : StrictMonoTuple d j) :
    ((orderedTupleEquivStrictMono d j).symm f).1 =
      (Finset.univ : Finset (Fin j)).map f.toEmbedding := by
  rfl

/-- Finite type instance on `StrictMonoTuple d j` transferred from `OrderedTuple d j`. -/
instance instFintypeStrictMonoTuple (d j : ℕ) : Fintype (StrictMonoTuple d j) :=
  Fintype.ofEquiv (OrderedTuple d j) (orderedTupleEquivStrictMono d j)

/-- Decidable equality instance on `StrictMonoTuple d j` transferred via
`orderedTupleEquivStrictMono`. -/
instance instDecidableEqStrictMonoTuple (d j : ℕ) : DecidableEq (StrictMonoTuple d j) :=
  (orderedTupleEquivStrictMono d j).symm.injective.decidableEq

/-- The incidence subset $\mathbb{B}_{jl}^d = \{\alpha \in \mathbb{A}_j^d \mid l \in \alpha\}$ of
$j$-element index tuples containing coordinate $l$. -/
def incidentTuples (d j : ℕ) (l : Fin d) : Finset (Finset (Fin d)) :=
  (orderedTuples d j).filter (fun s ↦ l ∈ s)

theorem incidentTuples_def (d j : ℕ) (l : Fin d) :
    incidentTuples d j l = (orderedTuples d j).filter (fun s ↦ l ∈ s) := by
  rfl

@[simp, grind =]
theorem mem_incidentTuples_iff (d j : ℕ) (l : Fin d) (s : Finset (Fin d)) :
    s ∈ incidentTuples d j l ↔ s.card = j ∧ l ∈ s := by
  rw [incidentTuples, Finset.mem_filter, mem_orderedTuples_iff]

/-! ### 2. Truncated generator index sets and incidence matrix $A = [A_1 \dots A_{d'}]$ -/

/-- The finite set of all generator index subsets $\alpha \subseteq \mathrm{Fin}\ d$ of size
$1 \le |\alpha| \le d'$, indexing the vector $\mathbf{K}^g$ of mutually independent Poisson
generators truncated at $d'$-way covariance. -/
def genFinset (d d' : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ 1 ≤ s.card ∧ s.card ≤ d')

theorem genFinset_def (d d' : ℕ) :
    genFinset d d' =
      (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ 1 ≤ s.card ∧ s.card ≤ d') := by
  rfl

@[simp, grind =]
theorem mem_genFinset_iff (d d' : ℕ) (s : Finset (Fin d)) :
    s ∈ genFinset d d' ↔ 1 ≤ s.card ∧ s.card ≤ d' := by
  simp [genFinset]

/-- The generator index set `genFinset d d'` decomposes as the disjoint union over interaction
orders $j \in [1, d']$ of the $j$-tuple families $\mathbb{A}_j^d$. -/
theorem genFinset_eq_biUnion_orderedTuples (d d' : ℕ) :
    genFinset d d' = (Finset.Icc 1 d').biUnion (orderedTuples d) := by
  ext s
  simp only [mem_genFinset_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_orderedTuples_iff]
  exact ⟨fun h ↦ ⟨s.card, h, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ hcard ▸ hj⟩

/-- The type of generator indices $\alpha \subseteq \mathrm{Fin}\ d$ with
$1 \le |\alpha| \le d'$. -/
@[expose] def GenIdx (d d' : ℕ) : Type :=
  {s : Finset (Fin d) // s ∈ genFinset d d'}

/-- Finite type instance on `GenIdx d d'`. -/
instance instFintypeGenIdx (d d' : ℕ) : Fintype (GenIdx d d') :=
  inferInstanceAs (Fintype {s : Finset (Fin d) // s ∈ genFinset d d'})

/-- Decidable equality instance on `GenIdx d d'`. -/
instance instDecidableEqGenIdx (d d' : ℕ) : DecidableEq (GenIdx d d') :=
  inferInstanceAs (DecidableEq {s : Finset (Fin d) // s ∈ genFinset d d'})

@[ext]
theorem GenIdx.ext {d d' : ℕ} {α β : GenIdx d d'} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

theorem GenIdx.one_le_card {d d' : ℕ} (α : GenIdx d d') : 1 ≤ α.1.card :=
  ((mem_genFinset_iff d d' α.1).mp α.2).1

theorem GenIdx.card_le {d d' : ℕ} (α : GenIdx d d') : α.1.card ≤ d' :=
  ((mem_genFinset_iff d d' α.1).mp α.2).2

theorem GenIdx.nonempty {d d' : ℕ} (α : GenIdx d d') : α.1.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one α.one_le_card)

/-- The finite set of higher-order generator index subsets $\alpha \subseteq \mathrm{Fin}\ d$ of
size $2 \le |\alpha| \le d'$, indexing the interaction subvector $\mathbf{k}'$. -/
def higherGenFinset (d d' : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ 2 ≤ s.card ∧ s.card ≤ d')

theorem higherGenFinset_def (d d' : ℕ) :
    higherGenFinset d d' =
      (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ 2 ≤ s.card ∧ s.card ≤ d') := by
  rfl

@[simp, grind =]
theorem mem_higherGenFinset_iff (d d' : ℕ) (s : Finset (Fin d)) :
    s ∈ higherGenFinset d d' ↔ 2 ≤ s.card ∧ s.card ≤ d' := by
  simp [higherGenFinset]

/-- The type of higher-order generator indices $\alpha \subseteq \mathrm{Fin}\ d$ with
$2 \le |\alpha| \le d'$. -/
@[expose] def HigherGenIdx (d d' : ℕ) : Type :=
  {s : Finset (Fin d) // s ∈ higherGenFinset d d'}

/-- Finite type instance on `HigherGenIdx d d'`. -/
instance instFintypeHigherGenIdx (d d' : ℕ) : Fintype (HigherGenIdx d d') :=
  inferInstanceAs (Fintype {s : Finset (Fin d) // s ∈ higherGenFinset d d'})

/-- Decidable equality instance on `HigherGenIdx d d'`. -/
instance instDecidableEqHigherGenIdx (d d' : ℕ) : DecidableEq (HigherGenIdx d d') :=
  inferInstanceAs (DecidableEq {s : Finset (Fin d) // s ∈ higherGenFinset d d'})

@[ext]
theorem HigherGenIdx.ext {d d' : ℕ} {α β : HigherGenIdx d d'} (h : α.1 = β.1) : α = β :=
  Subtype.ext h

theorem HigherGenIdx.two_le_card {d d' : ℕ} (α : HigherGenIdx d d') : 2 ≤ α.1.card :=
  ((mem_higherGenFinset_iff d d' α.1).mp α.2).1

theorem HigherGenIdx.card_le {d d' : ℕ} (α : HigherGenIdx d d') : α.1.card ≤ d' :=
  ((mem_higherGenFinset_iff d d' α.1).mp α.2).2

theorem HigherGenIdx.nonempty {d d' : ℕ} (α : HigherGenIdx d d') : α.1.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two α.two_le_card)

/-- The binary incidence matrix $A = [A_1 \dots A_{d'}]$ of the truncated multivariate Poisson
distribution, with $(l, \alpha)$-entry equal to $1$ if $l \in \alpha$ and $0$ otherwise. -/
def incidenceMatrix (d d' : ℕ) (l : Fin d) (α : GenIdx d d') : ℕ :=
  if l ∈ α.1 then 1 else 0

theorem incidenceMatrix_def (d d' : ℕ) (l : Fin d) (α : GenIdx d d') :
    incidenceMatrix d d' l α = if l ∈ α.1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem incidenceMatrix_apply (d d' : ℕ) (l : Fin d) (α : GenIdx d d') :
    incidenceMatrix d d' l α = if l ∈ α.1 then 1 else 0 := by
  rfl

/-- The higher-order binary incidence submatrix $A' = [A_2 \dots A_{d'}]$ indexed by
$\alpha \in \mathrm{HigherGenIdx}\ d\ d'$. -/
def higherIncidenceMatrix (d d' : ℕ) (l : Fin d) (α : HigherGenIdx d d') : ℕ :=
  if l ∈ α.1 then 1 else 0

theorem higherIncidenceMatrix_def (d d' : ℕ) (l : Fin d) (α : HigherGenIdx d d') :
    higherIncidenceMatrix d d' l α = if l ∈ α.1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem higherIncidenceMatrix_apply (d d' : ℕ) (l : Fin d) (α : HigherGenIdx d d') :
    higherIncidenceMatrix d d' l α = if l ∈ α.1 then 1 else 0 := by
  rfl

/-- Matrix-vector multiplication $\mathbf{k}^g \mapsto A \mathbf{k}^g$ mapping a generator count
vector to the observed $d$-dimensional count vector $\mathbf{k}$. -/
def applyIncidenceMatrix (d d' : ℕ) (kg : GenIdx d d' → ℕ) (l : Fin d) : ℕ :=
  ∑ α : GenIdx d d', incidenceMatrix d d' l α * kg α

theorem applyIncidenceMatrix_def (d d' : ℕ) (kg : GenIdx d d' → ℕ) (l : Fin d) :
    applyIncidenceMatrix d d' kg l = ∑ α : GenIdx d d', incidenceMatrix d d' l α * kg α := by
  rfl

@[simp, grind =]
theorem applyIncidenceMatrix_apply (d d' : ℕ) (kg : GenIdx d d' → ℕ) (l : Fin d) :
    applyIncidenceMatrix d d' kg l = ∑ α : GenIdx d d', if l ∈ α.1 then kg α else 0 := by
  simp [applyIncidenceMatrix, incidenceMatrix]

/-- Matrix-vector multiplication $\mathbf{k}' \mapsto A' \mathbf{k}'$ for the higher-order
interaction counts. -/
def applyHigherIncidence (d d' : ℕ) (k' : HigherGenIdx d d' → ℕ) (l : Fin d) : ℕ :=
  ∑ α : HigherGenIdx d d', higherIncidenceMatrix d d' l α * k' α

theorem applyHigherIncidence_def (d d' : ℕ) (k' : HigherGenIdx d d' → ℕ) (l : Fin d) :
    applyHigherIncidence d d' k' l =
      ∑ α : HigherGenIdx d d', higherIncidenceMatrix d d' l α * k' α := by
  rfl

@[simp, grind =]
theorem applyHigherIncidence_apply (d d' : ℕ) (k' : HigherGenIdx d d' → ℕ) (l : Fin d) :
    applyHigherIncidence d d' k' l = ∑ α : HigherGenIdx d d', if l ∈ α.1 then k' α else 0 := by
  simp [applyHigherIncidence, higherIncidenceMatrix]

/-- Equivalence between the matrix product $(A \mathbf{k}^g)_l$ and the double sum over
interaction orders $j \in [1, d']$ and incident tuples $\alpha \in \mathbb{B}_{jl}^d$ in eq. (3). -/
theorem applyIncidenceMatrix_eq_sum_incidentTuples (d d' : ℕ)
    (f : Finset (Fin d) → ℕ) (l : Fin d) :
    applyIncidenceMatrix d d' (fun α ↦ f α.1) l =
      ∑ j ∈ Finset.Icc 1 d', ∑ s ∈ incidentTuples d j l, f s := by
  rw [applyIncidenceMatrix_apply]
  change (∑ α : {s : Finset (Fin d) // s ∈ genFinset d d'}, if l ∈ α.1 then f α.1 else 0) =
    ∑ j ∈ Finset.Icc 1 d', ∑ s ∈ incidentTuples d j l, f s
  rw [Finset.sum_coe_sort (genFinset d d') (fun s ↦ if l ∈ s then f s else 0),
    ← Finset.sum_filter, genFinset_eq_biUnion_orderedTuples, Finset.filter_biUnion]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.disjoint_left.mpr fun s hsi hsj ↦
        hij (((mem_orderedTuples_iff d i s).mp hsi).symm.trans
          ((mem_orderedTuples_iff d j s).mp hsj)))

/-- Each column $\alpha$ of the incidence matrix $A$ sums to $|\alpha|$, i.e., column $\alpha$ of
$A_j$ has exactly $j = |\alpha|$ ones. -/
theorem sum_incidenceMatrix_col {d d' : ℕ} (α : GenIdx d d') :
    ∑ l : Fin d, incidenceMatrix d d' l α = α.1.card := by
  simp [incidenceMatrix]

/-- Each column $\alpha$ of the higher-order incidence matrix $A'$ sums to $|\alpha|$. -/
theorem sum_higherIncidenceMatrix_col {d d' : ℕ} (α : HigherGenIdx d d') :
    ∑ l : Fin d, higherIncidenceMatrix d d' l α = α.1.card := by
  simp [higherIncidenceMatrix]

/-- The total sum of components of $A \mathbf{k}^g$ weights each generator count $k_\alpha^g$ by its
interaction order $|\alpha|$: $\mathbf{1}^T A \mathbf{k}^g = \sum_\alpha |\alpha| k_\alpha^g$. -/
theorem sum_applyIncidenceMatrix {d d' : ℕ} (kg : GenIdx d d' → ℕ) :
    ∑ l : Fin d, applyIncidenceMatrix d d' kg l = ∑ α : GenIdx d d', α.1.card * kg α := by
  simp only [applyIncidenceMatrix_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_mul, sum_incidenceMatrix_col]

/-- The total sum of components of $A' \mathbf{k}'$ weights each higher-order count $k'_\alpha$ by
$|\alpha|$. -/
theorem sum_applyHigherIncidence {d d' : ℕ} (k' : HigherGenIdx d d' → ℕ) :
    ∑ l : Fin d, applyHigherIncidence d d' k' l = ∑ α : HigherGenIdx d d', α.1.card * k' α := by
  simp only [applyHigherIncidence_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_mul, sum_higherIncidenceMatrix_col]

/-! ### 3. Main-effect / higher-order decomposition and generator fiber bijection -/

/-- The singleton generator index $\{i\} \in \mathrm{GenIdx}\ d\ d'$ representing the $i$-th
main-effect generator $K_i^g$ when $1 \le d'$. -/
def singletonGenIdx {d d' : ℕ} (hd' : 1 ≤ d') (i : Fin d) : GenIdx d d' :=
  ⟨{i}, by rw [mem_genFinset_iff, Finset.card_singleton]; exact ⟨le_rfl, hd'⟩⟩

theorem singletonGenIdx_def {d d' : ℕ} (hd' : 1 ≤ d') (i : Fin d) :
    singletonGenIdx hd' i =
      ⟨{i}, by rw [mem_genFinset_iff, Finset.card_singleton]; exact ⟨le_rfl, hd'⟩⟩ := by
  rfl

@[simp]
theorem singletonGenIdx_coe {d d' : ℕ} (hd' : 1 ≤ d') (i : Fin d) :
    (singletonGenIdx hd' i).1 = {i} := by
  rfl

theorem singletonGenIdx_injective {d d' : ℕ} (hd' : 1 ≤ d') :
    Function.Injective (singletonGenIdx (d := d) hd') := by
  intro i j hij
  exact Finset.singleton_injective (congrArg Subtype.val hij)

/-- Inclusion of a higher-order generator index $\alpha \in \mathrm{HigherGenIdx}\ d\ d'$
($2 \le |\alpha| \le d'$) into $\mathrm{GenIdx}\ d\ d'$ ($1 \le |\alpha| \le d'$). -/
def coeHigherGenIdx {d d' : ℕ} (α : HigherGenIdx d d') : GenIdx d d' :=
  ⟨α.1, by
    rw [mem_genFinset_iff]
    exact ⟨Nat.le_trans (Nat.le_succ 1) α.two_le_card, α.card_le⟩⟩

theorem coeHigherGenIdx_def {d d' : ℕ} (α : HigherGenIdx d d') :
    coeHigherGenIdx α =
      ⟨α.1, by
        rw [mem_genFinset_iff]
        exact ⟨Nat.le_trans (Nat.le_succ 1) α.two_le_card, α.card_le⟩⟩ := by
  rfl

@[simp]
theorem coeHigherGenIdx_coe {d d' : ℕ} (α : HigherGenIdx d d') :
    (coeHigherGenIdx α).1 = α.1 := by
  rfl

theorem coeHigherGenIdx_injective (d d' : ℕ) :
    Function.Injective (coeHigherGenIdx (d := d) (d' := d')) := by
  intro α β h
  exact HigherGenIdx.ext (congrArg (fun x : GenIdx d d' ↦ x.1) h)

private theorem eq_singleton_min'_of_card_eq_one {d : ℕ} {s : Finset (Fin d)}
    (hs : s.Nonempty) (hcard : s.card = 1) :
    s = {s.min' hs} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  simp

/-- When $1 \le d'$, the generator index type $\mathrm{GenIdx}\ d\ d'$ decomposes canonically as the
disjoint sum of main-effect indices $\mathrm{Fin}\ d$ (via `singletonGenIdx`) and higher-order
interaction indices $\mathrm{HigherGenIdx}\ d\ d'$ (via `coeHigherGenIdx`). -/
def genIdxEquivSum {d d' : ℕ} (hd' : 1 ≤ d') :
    Fin d ⊕ HigherGenIdx d d' ≃ GenIdx d d' where
  toFun
    | Sum.inl i => singletonGenIdx hd' i
    | Sum.inr α => coeHigherGenIdx α
  invFun β :=
    if h : 2 ≤ β.1.card then
      Sum.inr ⟨β.1, (mem_higherGenFinset_iff d d' β.1).mpr ⟨h, β.card_le⟩⟩
    else
      Sum.inl (β.1.min' β.nonempty)
  left_inv x := by
    rcases x with i | α
    · simp [singletonGenIdx]
    · have h : 2 ≤ α.1.card := α.two_le_card
      simp only [coeHigherGenIdx_coe, h, ↓reduceDIte]
      exact congrArg Sum.inr (HigherGenIdx.ext rfl)
  right_inv β := by
    dsimp only
    by_cases h : 2 ≤ β.1.card
    · simp only [h, ↓reduceDIte]
      exact GenIdx.ext rfl
    · simp only [h, ↓reduceDIte]
      have h1 : β.1.card = 1 := by
        have := β.one_le_card
        omega
      apply GenIdx.ext
      exact (eq_singleton_min'_of_card_eq_one β.nonempty h1).symm

@[simp]
theorem genIdxEquivSum_inl {d d' : ℕ} (hd' : 1 ≤ d') (i : Fin d) :
    genIdxEquivSum hd' (Sum.inl i) = singletonGenIdx hd' i := by
  rfl

@[simp]
theorem genIdxEquivSum_inr {d d' : ℕ} (hd' : 1 ≤ d') (α : HigherGenIdx d d') :
    genIdxEquivSum hd' (Sum.inr α) = coeHigherGenIdx α := by
  rfl

@[simp]
theorem genIdxEquivSum_symm_singleton {d d' : ℕ} (hd' : 1 ≤ d') (i : Fin d) :
    (genIdxEquivSum hd').symm (singletonGenIdx hd' i) = Sum.inl i :=
  (genIdxEquivSum hd').symm_apply_apply (Sum.inl i)

@[simp]
theorem genIdxEquivSum_symm_coeHigher {d d' : ℕ} (hd' : 1 ≤ d') (α : HigherGenIdx d d') :
    (genIdxEquivSum hd').symm (coeHigherGenIdx α) = Sum.inr α :=
  (genIdxEquivSum hd').symm_apply_apply (Sum.inr α)

/-- Splitting a sum over all generator indices $\alpha \in \mathrm{GenIdx}\ d\ d'$ into main-effect
singletons and higher-order interactions. -/
theorem sum_genIdx_eq_add {d d' : ℕ} {M : Type*} [AddCommMonoid M]
    (hd' : 1 ≤ d') (f : GenIdx d d' → M) :
    ∑ α : GenIdx d d', f α =
      (∑ i : Fin d, f (singletonGenIdx hd' i)) +
        (∑ α : HigherGenIdx d d', f (coeHigherGenIdx α)) := by
  rw [← (genIdxEquivSum hd').sum_comp, Fintype.sum_sum_type]
  rfl

/-- Splitting a product over all generator indices $\alpha \in \mathrm{GenIdx}\ d\ d'$ into
main-effect singletons and higher-order interactions. -/
theorem prod_genIdx_eq_mul {d d' : ℕ} {M : Type*} [CommMonoid M]
    (hd' : 1 ≤ d') (f : GenIdx d d' → M) :
    ∏ α : GenIdx d d', f α =
      (∏ i : Fin d, f (singletonGenIdx hd' i)) *
        (∏ α : HigherGenIdx d d', f (coeHigherGenIdx α)) := by
  rw [← (genIdxEquivSum hd').prod_comp, Fintype.prod_sum_type]
  rfl

/-- Block decomposition of the incidence matrix action $A \mathbf{k}^g = \mathbf{k}_1^g +
A' \mathbf{k}'$ using $A_1 = I_d$ (eq. (87)). -/
theorem applyIncidenceMatrix_eq_singleton_add_higher {d d' : ℕ} (hd' : 1 ≤ d')
    (kg : GenIdx d d' → ℕ) (i : Fin d) :
    applyIncidenceMatrix d d' kg i =
      kg (singletonGenIdx hd' i) +
        applyHigherIncidence d d' (fun α ↦ kg (coeHigherGenIdx α)) i := by
  rw [applyIncidenceMatrix_apply, sum_genIdx_eq_add hd', applyHigherIncidence_apply]
  congr 1
  simp [singletonGenIdx]

/-- Every generator count $k_\alpha^g$ is bounded above by $(A \mathbf{k}^g)_l$ for any coordinate
$l \in \alpha$. -/
theorem le_applyIncidenceMatrix_of_mem {d d' : ℕ} (kg : GenIdx d d' → ℕ)
    (α : GenIdx d d') {l : Fin d} (hl : l ∈ α.1) :
    kg α ≤ applyIncidenceMatrix d d' kg l := by
  rw [applyIncidenceMatrix_apply]
  have hle := Finset.single_le_sum (f := fun β : GenIdx d d' ↦ if l ∈ β.1 then kg β else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  simpa [hl] using hle

/-- Every generator count $k_\alpha^g$ is bounded by the total observed count
$\sum_{l=1}^d (A \mathbf{k}^g)_l$. -/
theorem le_sum_applyIncidenceMatrix {d d' : ℕ} (kg : GenIdx d d' → ℕ) (α : GenIdx d d') :
    kg α ≤ ∑ l : Fin d, applyIncidenceMatrix d d' kg l := by
  obtain ⟨l, hl⟩ := α.nonempty
  exact le_trans (le_applyIncidenceMatrix_of_mem kg α hl)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))

/-- Every higher-order generator count $k'_\alpha$ is bounded above by $(A' \mathbf{k}')_l$ for any
coordinate $l \in \alpha$. -/
theorem le_applyHigherIncidence_of_mem {d d' : ℕ} (k' : HigherGenIdx d d' → ℕ)
    (α : HigherGenIdx d d') {l : Fin d} (hl : l ∈ α.1) :
    k' α ≤ applyHigherIncidence d d' k' l := by
  rw [applyHigherIncidence_apply]
  have hle := Finset.single_le_sum (f := fun β : HigherGenIdx d d' ↦ if l ∈ β.1 then k' β else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  simpa [hl] using hle

/-- The finite fiber $\mathcal{S}_{\mathbf{k}} = \{\mathbf{k}^g \mid A \mathbf{k}^g = \mathbf{k}\}$
of generator count vectors realizing an observed count vector $\mathbf{k}$ (Appendix B, line 1326).
-/
def generatorFiberFinset (d d' : ℕ) (k : Fin d → ℕ) : Finset (GenIdx d d' → ℕ) :=
  (Fintype.piFinset (fun _ : GenIdx d d' ↦ Finset.Iic (∑ i : Fin d, k i))).filter
    (fun kg ↦ applyIncidenceMatrix d d' kg = k)

theorem generatorFiberFinset_def (d d' : ℕ) (k : Fin d → ℕ) :
    generatorFiberFinset d d' k =
      (Fintype.piFinset (fun _ : GenIdx d d' ↦ Finset.Iic (∑ i : Fin d, k i))).filter
        (fun kg ↦ applyIncidenceMatrix d d' kg = k) := by
  rfl

@[simp, grind =]
theorem mem_generatorFiberFinset_iff (d d' : ℕ) (k : Fin d → ℕ) (kg : GenIdx d d' → ℕ) :
    kg ∈ generatorFiberFinset d d' k ↔ applyIncidenceMatrix d d' kg = k := by
  rw [generatorFiberFinset, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic, and_iff_right_iff_imp]
  intro h α
  rw [← h]
  exact le_sum_applyIncidenceMatrix kg α

/-- The finite constraint set
$C(\mathbf{k}) = \mathcal{S}_{\mathbf{k}'} =
  \{\mathbf{k}' \mid \forall i, (A' \mathbf{k}')_i \le k_i\}$
of admissible higher-order interaction count vectors (line 345 and Appendix B, line 1352). -/
def higherConstraintFinset (d d' : ℕ) (k : Fin d → ℕ) : Finset (HigherGenIdx d d' → ℕ) :=
  (Fintype.piFinset (fun _ : HigherGenIdx d d' ↦ Finset.Iic (∑ i : Fin d, k i))).filter
    (fun k' ↦ ∀ i : Fin d, applyHigherIncidence d d' k' i ≤ k i)

theorem higherConstraintFinset_def (d d' : ℕ) (k : Fin d → ℕ) :
    higherConstraintFinset d d' k =
      (Fintype.piFinset (fun _ : HigherGenIdx d d' ↦ Finset.Iic (∑ i : Fin d, k i))).filter
        (fun k' ↦ ∀ i : Fin d, applyHigherIncidence d d' k' i ≤ k i) := by
  rfl

@[simp, grind =]
theorem mem_higherConstraintFinset_iff (d d' : ℕ) (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) :
    k' ∈ higherConstraintFinset d d' k ↔
      ∀ i : Fin d, applyHigherIncidence d d' k' i ≤ k i := by
  rw [higherConstraintFinset, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic, and_iff_right_iff_imp]
  intro h α
  obtain ⟨l, hl⟩ := α.nonempty
  exact le_trans (le_applyHigherIncidence_of_mem k' α hl)
    (le_trans (h l) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)))

/-- Reconstruction of the full generator count vector $\mathbf{k}^g$ from an observed count vector
$\mathbf{k}$ and higher-order interaction counts $\mathbf{k}'$, setting main-effect counts to
$k_i^g = k_i - (A' \mathbf{k}')_i$ and higher-order counts to $k'_\alpha$ (eq. (87)). -/
def reconstructGenCount {d d' : ℕ} (hd' : 1 ≤ d') (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) (α : GenIdx d d') : ℕ :=
  match (genIdxEquivSum hd').symm α with
  | Sum.inl i => k i - applyHigherIncidence d d' k' i
  | Sum.inr β => k' β

theorem reconstructGenCount_def {d d' : ℕ} (hd' : 1 ≤ d') (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) (α : GenIdx d d') :
    reconstructGenCount hd' k k' α =
      match (genIdxEquivSum hd').symm α with
      | Sum.inl i => k i - applyHigherIncidence d d' k' i
      | Sum.inr β => k' β := by
  rfl

@[simp, grind =]
theorem reconstructGenCount_singleton {d d' : ℕ} (hd' : 1 ≤ d') (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) (i : Fin d) :
    reconstructGenCount hd' k k' (singletonGenIdx hd' i) =
      k i - applyHigherIncidence d d' k' i := by
  simp [reconstructGenCount]

@[simp, grind =]
theorem reconstructGenCount_coeHigher {d d' : ℕ} (hd' : 1 ≤ d') (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) (α : HigherGenIdx d d') :
    reconstructGenCount hd' k k' (coeHigherGenIdx α) = k' α := by
  simp [reconstructGenCount]

/-- If $\mathbf{k}' \in C(\mathbf{k})$, the reconstructed generator vector satisfies
$A (\mathrm{reconstructGenCount}\ \mathbf{k}\ \mathbf{k}') = \mathbf{k}$. -/
theorem applyIncidenceMatrix_reconstructGenCount {d d' : ℕ} (hd' : 1 ≤ d')
    {k : Fin d → ℕ} {k' : HigherGenIdx d d' → ℕ}
    (hk' : k' ∈ higherConstraintFinset d d' k) :
    applyIncidenceMatrix d d' (reconstructGenCount hd' k k') = k := by
  ext i
  rw [applyIncidenceMatrix_eq_singleton_add_higher hd', reconstructGenCount_singleton]
  simp only [reconstructGenCount_coeHigher]
  exact Nat.sub_add_cancel ((mem_higherConstraintFinset_iff d d' k k').mp hk' i)

theorem reconstructGenCount_mem_generatorFiberFinset {d d' : ℕ} (hd' : 1 ≤ d')
    {k : Fin d → ℕ} {k' : HigherGenIdx d d' → ℕ}
    (hk' : k' ∈ higherConstraintFinset d d' k) :
    reconstructGenCount hd' k k' ∈ generatorFiberFinset d d' k := by
  rw [mem_generatorFiberFinset_iff]
  exact applyIncidenceMatrix_reconstructGenCount hd' hk'

theorem restrictHigher_mem_higherConstraintFinset {d d' : ℕ} (hd' : 1 ≤ d')
    {k : Fin d → ℕ} {kg : GenIdx d d' → ℕ}
    (hkg : kg ∈ generatorFiberFinset d d' k) :
    (fun α ↦ kg (coeHigherGenIdx α)) ∈ higherConstraintFinset d d' k := by
  rw [mem_higherConstraintFinset_iff]
  intro i
  have hi := congrFun ((mem_generatorFiberFinset_iff d d' k kg).mp hkg) i
  rw [applyIncidenceMatrix_eq_singleton_add_higher hd'] at hi
  omega

theorem reconstructGenCount_restrictHigher {d d' : ℕ} (hd' : 1 ≤ d')
    {k : Fin d → ℕ} {kg : GenIdx d d' → ℕ}
    (hkg : kg ∈ generatorFiberFinset d d' k) :
    reconstructGenCount hd' k (fun α ↦ kg (coeHigherGenIdx α)) = kg := by
  ext β
  obtain ⟨x, rfl⟩ := (genIdxEquivSum hd').surjective β
  rcases x with i | α
  · simp only [genIdxEquivSum_inl, reconstructGenCount_singleton]
    have hi := congrFun ((mem_generatorFiberFinset_iff d d' k kg).mp hkg) i
    rw [applyIncidenceMatrix_eq_singleton_add_higher hd'] at hi
    omega
  · simp

/-- The canonical bijection between the higher-order constraint set $C(\mathbf{k})$
(`higherConstraintFinset d d' k`) and the generator fiber $\mathcal{S}_{\mathbf{k}}$
(`generatorFiberFinset d d' k`) via $\mathbf{k}_1^g = \mathbf{k} - A' \mathbf{k}'$
(Appendix B, lines 1343–1353). -/
def higherConstraintEquivGeneratorFiber {d d' : ℕ} (hd' : 1 ≤ d') (k : Fin d → ℕ) :
    {k' // k' ∈ higherConstraintFinset d d' k} ≃
      {kg // kg ∈ generatorFiberFinset d d' k} where
  toFun k' :=
    ⟨reconstructGenCount hd' k k'.1, reconstructGenCount_mem_generatorFiberFinset hd' k'.2⟩
  invFun kg :=
    ⟨fun α ↦ kg.1 (coeHigherGenIdx α), restrictHigher_mem_higherConstraintFinset hd' kg.2⟩
  left_inv k' := by
    apply Subtype.ext
    ext α
    simp
  right_inv kg := by
    apply Subtype.ext
    exact reconstructGenCount_restrictHigher hd' kg.2

@[simp]
theorem higherConstraintEquivGeneratorFiber_apply_coe {d d' : ℕ} (hd' : 1 ≤ d')
    (k : Fin d → ℕ) (k' : {k' // k' ∈ higherConstraintFinset d d' k}) :
    (higherConstraintEquivGeneratorFiber hd' k k').1 = reconstructGenCount hd' k k'.1 := by
  rfl

@[simp]
theorem higherConstraintEquivGeneratorFiber_symm_apply_coe {d d' : ℕ} (hd' : 1 ≤ d')
    (k : Fin d → ℕ) (kg : {kg // kg ∈ generatorFiberFinset d d' k}) (α : HigherGenIdx d d') :
    ((higherConstraintEquivGeneratorFiber hd' k).symm kg).1 α = kg.1 (coeHigherGenIdx α) := by
  rfl

/-- Reindexing a sum over the generator fiber $\mathcal{S}_{\mathbf{k}}$ as a sum over the
higher-order constraint set $C(\mathbf{k})$ via `reconstructGenCount` (Appendix B, eq. (88)). -/
theorem sum_generatorFiberFinset_eq_sum_higherConstraintFinset {d d' : ℕ} {M : Type*}
    [AddCommMonoid M] (hd' : 1 ≤ d') (k : Fin d → ℕ) (f : (GenIdx d d' → ℕ) → M) :
    ∑ kg ∈ generatorFiberFinset d d' k, f kg =
      ∑ k' ∈ higherConstraintFinset d d' k, f (reconstructGenCount hd' k k') := by
  symm
  refine Finset.sum_bij (fun k' _ ↦ reconstructGenCount hd' k k') ?_ ?_ ?_ ?_
  · intro k' hk'
    exact reconstructGenCount_mem_generatorFiberFinset hd' hk'
  · intro k₁' _ k₂' _ h
    ext α
    have := congrFun h (coeHigherGenIdx α)
    simpa using this
  · intro kg hkg
    exact ⟨fun α ↦ kg (coeHigherGenIdx α),
      restrictHigher_mem_higherConstraintFinset hd' hkg,
      reconstructGenCount_restrictHigher hd' hkg⟩
  · intro _ _
    rfl

end Papers.arxiv_2305_07013
